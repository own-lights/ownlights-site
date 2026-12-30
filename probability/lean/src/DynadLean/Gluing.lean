import DynadLean.Gauge

/-!
# Gluing: a quantification at weak `P` is a compatible family over the slices

fable51 for ash, 2026-12-17 (the file owed since 12-15; definition settled by the finite
shadow in `ConditionalHistory.lean`, where the slices that carry freshness are the
PRODUCT ones).

**Weak `P`.** `P` is the set of parts the quantification can measure in: the finite,
nonzero ones. The default (every inhabited part, `⊤ ∈ P`) is one point of a larger space;
the no-`⊤` cases (improper priors, inflation's measure problem, big-world anthropics,
timeless QM) are the others. A quantification at weak `P` is NOT one function
`Subobject X → ℚ`: it is a family `q E A` — "the value of `A` in the slice over `E`" —
one conditional quantification per `E ∈ P`, each normalized at its own `E`, related by the
COMPATIBILITY law `q E A = q E' (A ⊓ E) / q E' E` for `E ≤ E'` in `P`. That law is the
chain rule on numéraires (`Gauge.lean`, `cond3_cocycle`) read between slices.

**What is proved.**
- `SliceFamily.ofQ`: every global `Q`, nonzero on `P`, induces a family (`q E A = cond3 Q A ⊤ E`).
- `SliceFamily.ratio_glues`: on a DIRECTED `P`, the ratio `q E A / q E B` does not depend on
  the slice `E` that sees `A` and `B`. The ratios are a global section; this is the gluing.
- `induces_unique_up_to_scalar`: two global `Q`s inducing the same family agree up to a
  single nonzero scalar on `P`. The family determines the quantification up to gauge — the
  "torsor IS the quantification" sentence (2026-12-16), stated as what it is: the fibre
  over a family is a `ℚ^×`-orbit, nonempty or not.
- `scalar_induces_same`: the converse — rescaling changes no slice.
- `eq_of_top_mem`: with `⊤ ∈ P` and `Q ⊤ = 1`, the family determines `Q` outright. The
  canonical normalization is exactly the presence of `⊤` in `P`.

**The sentence joining this file to `ConditionalHistory.lean`** (ash, 2026-12-17): freshness
survives slicing exactly when the slices are product-shaped, and the gluing between
product-shaped slices is the cocycle.

**Inflation** (ash, 2026-12-16: a selection, not a gauge): a would-be family whose
cutoffs disagree on ratios violates `compat`, and by `ofQ` no global `Q` induces it —
there is no section at all, which is a different failure from "a section up to scalar".
-/

open CategoryTheory Limits

namespace Dynad

section Gluing

variable {V : Type*} [Category V] [HasPullbacks V] {X : V}

/-- `P` is directed: any two members lie under a third. -/
def DirectedP (P : Set (Subobject X)) : Prop :=
  ∀ E ∈ P, ∀ E' ∈ P, ∃ E'' ∈ P, E ≤ E'' ∧ E' ≤ E''

/-- A quantification at weak `P`: a compatible family of conditional quantifications on
the slices over `P`. `q E A` is the value of `A` in the slice over `E`. -/
structure SliceFamily (P : Set (Subobject X)) where
  q : Subobject X → Subobject X → ℚ
  /-- each slice is normalized at its own top -/
  norm : ∀ E ∈ P, q E E = 1
  /-- a slice sees only what lies in it -/
  loc : ∀ E ∈ P, ∀ A, q E A = q E (A ⊓ E)
  /-- members of `P` have nonzero measure in any larger member: this is what "`P` = the
  finite, nonzero parts" means -/
  ne_zero : ∀ E ∈ P, ∀ E' ∈ P, E ≤ E' → q E' E ≠ 0
  /-- the chain rule between nested slices -/
  compat : ∀ E ∈ P, ∀ E' ∈ P, E ≤ E' → ∀ A, q E A = q E' (A ⊓ E) / q E' E

/-- `Q` induces the family `F`: every slice value is the ordinary conditional. -/
def Induces (Q : Subobject X → ℚ) {P : Set (Subobject X)} (F : SliceFamily P) : Prop :=
  ∀ E ∈ P, ∀ A, F.q E A = cond3 Q A ⊤ E

/-- A global `Q`, nonzero on `P`, induces a family: the ordinary conditionals on each
slice. -/
noncomputable def SliceFamily.ofQ (P : Set (Subobject X)) (Q : Subobject X → ℚ)
    (hQ : ∀ E ∈ P, Q E ≠ 0) : SliceFamily P where
  q E A := cond3 Q A ⊤ E
  norm E hE := by rw [cond3_top, inf_idem]; exact div_self (hQ E hE)
  loc E _ A := by rw [cond3_top, cond3_top, inf_assoc, inf_idem]
  ne_zero E hE E' hE' hle := by
    rw [cond3_top, inf_eq_left.mpr hle]
    exact div_ne_zero (hQ E hE) (hQ E' hE')
  compat E hE E' hE' hle A := by
    rw [cond3_top, cond3_top, cond3_top, inf_eq_left.mpr hle]
    have h1 : A ⊓ E ⊓ E' = A ⊓ E := inf_eq_left.mpr (le_trans inf_le_right hle)
    rw [h1]
    have hE'0 := hQ E' hE'
    field_simp

theorem SliceFamily.ofQ_induces (P : Set (Subobject X)) (Q : Subobject X → ℚ)
    (hQ : ∀ E ∈ P, Q E ≠ 0) : Induces Q (SliceFamily.ofQ P Q hQ) :=
  fun _ _ _ => rfl

/-- A slice value of a part it sees, read from a larger slice. -/
theorem SliceFamily.q_of_le {P : Set (Subobject X)} (F : SliceFamily P)
    {E E' A : Subobject X} (hE : E ∈ P) (hE' : E' ∈ P) (hle : E ≤ E') (hA : A ≤ E) :
    F.q E A = F.q E' A / F.q E' E := by
  rw [F.compat E hE E' hE' hle A, inf_eq_left.mpr hA]

/-- **The gluing theorem.** On a directed `P`, the ratio of two parts does not depend on
which slice measures them: the ratios are a global section over `P`. -/
theorem SliceFamily.ratio_glues {P : Set (Subobject X)} (hP : DirectedP P) (F : SliceFamily P)
    {E E' A B : Subobject X} (hE : E ∈ P) (hE' : E' ∈ P)
    (hAE : A ≤ E) (hBE : B ≤ E) (hAE' : A ≤ E') (hBE' : B ≤ E') :
    F.q E A / F.q E B = F.q E' A / F.q E' B := by
  obtain ⟨E'', hE'', h1, h2⟩ := hP E hE E' hE'
  have n1 := F.ne_zero E hE E'' hE'' h1
  have n2 := F.ne_zero E' hE' E'' hE'' h2
  rw [F.q_of_le hE hE'' h1 hAE, F.q_of_le hE hE'' h1 hBE,
      F.q_of_le hE' hE'' h2 hAE', F.q_of_le hE' hE'' h2 hBE']
  rw [div_div_div_cancel_right₀ n1, div_div_div_cancel_right₀ n2]

/-- Rescaling a global `Q` changes no slice: the family is gauge-invariant. -/
theorem scalar_induces_same {P : Set (Subobject X)} (F : SliceFamily P)
    (Q : Subobject X → ℚ) (hQF : Induces Q F) (c : ℚ) (hc : c ≠ 0) :
    Induces (fun A => c * Q A) F := by
  intro E hE A
  rw [hQF E hE A, cond3_top, cond3_top]
  exact (mul_div_mul_left _ _ hc).symm

/-- **The family determines `Q` up to one scalar.** Two global quantifications inducing
the same family on a directed `P` agree on `P` up to a single nonzero constant: the fibre
over a family is a `ℚ^×`-orbit. (Here `E₀ ∈ P` is any basepoint; the scalar is
`Q' E₀ / Q E₀`.) -/
theorem induces_unique_up_to_scalar {P : Set (Subobject X)} (hP : DirectedP P)
    (F : SliceFamily P) (Q Q' : Subobject X → ℚ)
    (hQ : ∀ E ∈ P, Q E ≠ 0) (hQ' : ∀ E ∈ P, Q' E ≠ 0)
    (hQF : Induces Q F) (hQ'F : Induces Q' F) {E₀ : Subobject X} (hE₀ : E₀ ∈ P) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ A ∈ P, Q' A = c * Q A := by
  refine ⟨Q' E₀ / Q E₀, div_ne_zero (hQ' E₀ hE₀) (hQ E₀ hE₀), ?_⟩
  intro A hA
  obtain ⟨E, hE, hAE, h0E⟩ := hP A hA E₀ hE₀
  have h1 := hQF E hE A; have h2 := hQ'F E hE A
  have h3 := hQF E hE E₀; have h4 := hQ'F E hE E₀
  rw [cond3_top, inf_eq_left.mpr hAE] at h1 h2
  rw [cond3_top, inf_eq_left.mpr h0E] at h3 h4
  have eA : Q A / Q E = Q' A / Q' E := h1.symm.trans h2
  have e0 : Q E₀ / Q E = Q' E₀ / Q' E := h3.symm.trans h4
  have hQE := hQ E hE; have hQ'E := hQ' E hE; have hQ0 := hQ E₀ hE₀
  rw [div_eq_div_iff hQE hQ'E] at eA e0
  have hr : Q' E / Q E = Q' E₀ / Q E₀ := by
    rw [div_eq_div_iff hQE hQ0]; linear_combination e0
  have hA' : Q' A = Q A * (Q' E / Q E) := by
    rw [← mul_div_assoc, eq_div_iff hQE]; linear_combination (-1 : ℚ) * eA
  rw [hA', hr, mul_comm]

/-- **`⊤ ∈ P` is the normalization.** With `⊤` in `P` and `Q ⊤ = 1`, the family
determines `Q` outright: `Q A = q ⊤ A`. Without `⊤`, only the scalar class exists. -/
theorem eq_of_top_mem {P : Set (Subobject X)} (F : SliceFamily P) (Q : Subobject X → ℚ)
    (hQF : Induces Q F) (hT : (⊤ : Subobject X) ∈ P) (h1 : Q ⊤ = 1) (A : Subobject X) :
    Q A = F.q ⊤ A := by
  rw [hQF ⊤ hT A, cond3_top, inf_top_eq, h1, div_one]

end Gluing

end Dynad
