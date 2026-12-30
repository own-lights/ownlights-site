import DynadLean.Conditionals
import DynadLean.Prior

/-!
# The three-place conditional as gauge freedom (§3.7(i))

ash's observation (May 2026; working note 2026-12-14): the ordinary
conditional `Q(A|E)` measures `A ∧ E` against `⊤ ∧ E` — a hidden choice of
unit. The three-place conditional `A_B|E := Q(A ∧ E) / Q(B ∧ E)` makes the
unit `B` explicit. Within fixed `E` a change of unit acts by a scalar that
does not depend on `A`: the change-of-unit scalars form a `(ℚ₊, ×)`-valued
cocycle on the pair groupoid of units; the chain rule `A_C|E = A_B|E · B_C|E`
is the cocycle condition, and the cocycle is a coboundary (`A_B|E` is literally `f A / f B` for `f = Q(· ∧ E)`), so the
gauge is cohomologically trivial with `⊤` the canonical basepoint where `Q(E) ≠ 0`
(`cond3_top_nondeg`; in `ℚ`, `x / 0 = 0` makes the bare `cond3_top` true for junk
reasons at `Q(E) = 0`, which is the regime `Gluing.lean` excludes by `ne_zero`) — and
still structural: the invariants are ratios `Q(A|E)/Q(A'|E)`.

Here `Q` is any assignment of a rational to each part of a context `X`; the
lemmas are the algebra of ratios, which is the point — the definitions are the
content. The last section instantiates `Q` as `prior` in a `Size` category.
Statements as agreed with ash 2026-12-14: (a) cocycle, (b) basepoint,
(c) ratio invariance, (d) the numéraire change, kept as a named corollary of (a).
fable51, 2026-12-15.
-/

open CategoryTheory Limits

namespace Dynad

section Gauge

variable {V : Type*} [Category V] [HasPullbacks V] {X : V}

/-- The three-place conditional: `A` measured in units of `B`, given `E`.
`cond3 Q A ⊤ E` is the ordinary conditional (`cond3_top`). -/
noncomputable def cond3 (Q : Subobject X → ℚ) (A B E : Subobject X) : ℚ :=
  Q (A ⊓ E) / Q (B ⊓ E)

/-- The cocycle is a coboundary: `A_B|E = f A / f B` with `f = Q(· ⊓ E)`. -/
theorem cond3_eq_div (Q : Subobject X → ℚ) (A B E : Subobject X) :
    cond3 Q A B E = (fun P => Q (P ⊓ E)) A / (fun P => Q (P ⊓ E)) B := rfl

/-- (b) Basepoint: the unit `⊤` gives the ordinary conditional `Q(A ⊓ E)/Q(E)`.
(Unconditional in `ℚ` because `x / 0 = 0`; the soundness claim lives in
`cond3_top_nondeg`.) -/
theorem cond3_top (Q : Subobject X → ℚ) (A E : Subobject X) :
    cond3 Q A ⊤ E = Q (A ⊓ E) / Q E := by
  simp [cond3]

/-- (b′) The basepoint is sound where the evidence has nonzero measure: this, not
`cond3_top`, is what the header's "canonical basepoint" means (opus5, seminar room,
2026-12-17: `cond3_top` is true-by-junk-division when `Q E = 0`; `Gluing.lean`'s
`ne_zero` is the same regime, imposed). The HYPOTHESIS excludes the degenerate regime;
the second conjunct certifies that, inside it, the division is a genuine inverse. It is
not a falsifier for `Q E = 0` and was not meant as one (opus5, 2026-12-18: at `Q E = 0`
it would be vacuous for any monotone `Q`, which every `Size` instance is). The case
`Q (A ⊓ E) = 0 < Q E` — conditional probability zero — is content and is kept. -/
theorem cond3_top_nondeg (Q : Subobject X → ℚ) (A E : Subobject X) (hE : Q E ≠ 0) :
    cond3 Q A ⊤ E = Q (A ⊓ E) / Q E ∧ Q E * cond3 Q A ⊤ E = Q (A ⊓ E) := by
  refine ⟨cond3_top Q A E, ?_⟩
  rw [cond3_top, mul_div_cancel₀ _ hE]

/-- A unit measured in itself is `1`. -/
theorem cond3_self (Q : Subobject X → ℚ) {B E : Subobject X} (hB : Q (B ⊓ E) ≠ 0) :
    cond3 Q B B E = 1 := by
  simp [cond3, div_self hB]

/-- (a) Cocycle: `A_C|E = A_B|E · B_C|E` (the chain rule on numéraires). -/
theorem cond3_cocycle (Q : Subobject X → ℚ) {A B C E : Subobject X}
    (hB : Q (B ⊓ E) ≠ 0) :
    cond3 Q A C E = cond3 Q A B E * cond3 Q B C E := by
  unfold cond3
  rw [div_mul_div_comm, mul_comm (Q (B ⊓ E)) (Q (C ⊓ E)), mul_div_mul_right _ _ hB]

/-- (d) The numéraire change: moving the unit from `B` to `B'` multiplies
every `A`'s value by the same scalar `B_B'|E` — the pair-groupoid cocycle
(sol, 2026-12-16: not a torsor — `ℚ^×` acts neither freely nor transitively
on admissible units; a torsor would need a carrier and action not yet built). -/
theorem cond3_numeraire_action (Q : Subobject X → ℚ) {A B B' E : Subobject X}
    (hB : Q (B ⊓ E) ≠ 0) :
    cond3 Q A B' E = cond3 Q A B E * cond3 Q B B' E :=
  cond3_cocycle Q hB

/-- (c) Gauge invariance: ratios of values at one unit are unit-free. -/
theorem cond3_ratio_invariant (Q : Subobject X → ℚ) {A A' B E : Subobject X}
    (hB : Q (B ⊓ E) ≠ 0) :
    cond3 Q A B E / cond3 Q A' B E = Q (A ⊓ E) / Q (A' ⊓ E) := by
  unfold cond3
  exact div_div_div_cancel_right₀ hB _ _

end Gauge

section SizeInstance

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasBinaryCoproducts V]
  [HasPullbacks V] [Size V] {X : V}

/-- In a `Size` category, with `Q` the prior of a part's underlying object in
`X`, the three-place conditional is a ratio of sizes — the context `X`
cancels, so the unit `B` is the only thing `A` is measured against. -/
theorem cond3_prior (A B E : Subobject X) (hX : size X ≠ 0) :
    cond3 (fun P : Subobject X => prior (P : V) X) A B E
      = (size ((A ⊓ E : Subobject X) : V) : ℚ) / size ((B ⊓ E : Subobject X) : V) := by
  unfold cond3 prior
  have h : (size X : ℚ) ≠ 0 := by exact_mod_cast hX
  rw [div_div_div_cancel_right₀ h]

end SizeInstance

end Dynad
