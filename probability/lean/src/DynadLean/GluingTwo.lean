import DynadLean.Gluing

/-!
# Naming is gluing at weak `P`: two slice families glue along a bridged overlap

fable51, 2026-12-17 (afternoon; from the failed self-probing merge in the naming toy). A unit
that knows WHERE IT HAS BEEN is a quantification at weak `P` — a `SliceFamily` on its own
evidence `P`. "Are these two units the same function?" is then the sheaf question: do two
families on `P₁` and `P₂` that AGREE on `P₁ ∩ P₂` glue to one family on `P₁ ∪ P₂`?

**Theorem (`glue`).** Yes, when the overlap is BRIDGED: every comparable mixed pair
`E ∈ P₁`, `E' ∈ P₂` with `E ≤ E'` (and symmetrically) has a member of the overlap between
them. The glued family restricts to each (`glue_q_left`, `glue_q_right`) and is the only one
that does (`glue_unique`).

**What the hypothesis says about naming.** Agreement alone is not enough; the two pieces of
evidence must SHARE a slice that sits between any two they would have to compare through.
When `P₁ ∩ P₂ = ∅` there is nothing to bridge with: that is the 8-cell case of the toy (two
tables with no common cell), where no criterion can recognize sameness — not a failure of
the detector, a theorem about the evidence. Naming from partial evidence needs overlapping
evidence; a unit's confidence off its own `P` is not evidence (it is `x / 0 = 0` wearing a
number).

**Place in the larger picture** (ash, 2026-12-17). `Bridged` is the common-refinement condition
on covers: `P₁ ∩ P₂` is cofinal in every interval `[E, E']` across the two evidences (the
Čech 1-simplex factors through the overlap). This file is the `n = 2` case of Čech descent,
where `H¹` is trivially zero — two opens glue whenever they agree on the overlap — and the
content is `Bridged`, which makes "agree on the overlap" well-defined. For three families,
pairwise agreement is NOT enough: the pairwise gluings must agree on the triple overlap
(`δ¹ = 0`). In general: a quantification at weak `P` exists globally iff the local
quantifications on the cover form an `H¹`-trivial cocycle. For a DIRECTED `P` the nerve is
contractible and the obstruction vanishes (that is why `ratio_glues` needs no cocycle
axiom); for non-directed evidence — improper priors, inflation, big-world anthropics — `H¹`
is the genuine obstruction to a global quantification.

**Pieces used.** `compat` twice through the bridge `M`, `ne_zero` of each family at the
bridge, and the agreement at `M` — the mixed-pair identity `bridge_eq`.
-/

open CategoryTheory Limits Classical

namespace Dynad

section GluingTwo

variable {V : Type*} [Category V] [HasPullbacks V] {X : V}
variable {P₁ P₂ : Set (Subobject X)}

/-- Two families agree on the overlap of their evidence. -/
def Agree (F₁ : SliceFamily P₁) (F₂ : SliceFamily P₂) : Prop :=
  ∀ M ∈ P₁ ∩ P₂, ∀ A, F₁.q M A = F₂.q M A

theorem Agree.symm {F₁ : SliceFamily P₁} {F₂ : SliceFamily P₂} (h : Agree F₁ F₂) : Agree F₂ F₁ :=
  fun M hM A => (h M ⟨hM.2, hM.1⟩ A).symm

/-- The overlap is bridged: any comparable mixed pair has an overlap member between them. -/
def Bridged (P₁ P₂ : Set (Subobject X)) : Prop :=
  (∀ E ∈ P₁, ∀ E' ∈ P₂, E ≤ E' → ∃ M ∈ P₁ ∩ P₂, E ≤ M ∧ M ≤ E') ∧
  (∀ E ∈ P₂, ∀ E' ∈ P₁, E ≤ E' → ∃ M ∈ P₁ ∩ P₂, E ≤ M ∧ M ≤ E')

/-- **The mixed-pair identity.** Through a bridge `M`, `F`'s slice over `E` is read off `G`'s
slice over `E'` exactly as `compat` would demand, and the denominator is nonzero. -/
theorem bridge_eq {P Q : Set (Subobject X)} (F : SliceFamily P) (G : SliceFamily Q)
    (hA : ∀ M ∈ P ∩ Q, ∀ A, F.q M A = G.q M A)
    {E E' M : Subobject X} (hE : E ∈ P) (hE' : E' ∈ Q) (hM : M ∈ P ∩ Q) (h1 : E ≤ M) (h2 : M ≤ E') :
    G.q E' E ≠ 0 ∧ ∀ A, F.q E A = G.q E' (A ⊓ E) / G.q E' E := by
  have nFM : F.q M E ≠ 0 := F.ne_zero E hE M hM.1 h1
  have nGM : G.q E' M ≠ 0 := G.ne_zero M hM.2 E' hE' h2
  -- G's slice over M, read from E'
  have gME : G.q M E = G.q E' E / G.q E' M := by
    rw [G.compat M hM.2 E' hE' h2 E, inf_eq_left.mpr h1]
  have nGE : G.q E' E ≠ 0 := by
    intro h0
    have : G.q M E = 0 := by rw [gME, h0, zero_div]
    exact nFM (by rw [hA M hM E]; exact this)
  refine ⟨nGE, fun A => ?_⟩
  have fEA : F.q E A = F.q M (A ⊓ E) / F.q M E := F.compat E hE M hM.1 h1 A
  have gMA : G.q M (A ⊓ E) = G.q E' (A ⊓ E) / G.q E' M := by
    rw [G.compat M hM.2 E' hE' h2 (A ⊓ E), inf_eq_left.mpr (le_trans inf_le_right h1)]
  rw [fEA, hA M hM (A ⊓ E), hA M hM E, gMA, gME, div_div_div_cancel_right₀ nGM]

/-- The glued family on `P₁ ∪ P₂`. -/
noncomputable def glue (F₁ : SliceFamily P₁) (F₂ : SliceFamily P₂) (hA : Agree F₁ F₂)
    (hB : Bridged P₁ P₂) : SliceFamily (P₁ ∪ P₂) where
  q E A := if E ∈ P₁ then F₁.q E A else F₂.q E A
  norm E hE := by
    by_cases h1 : E ∈ P₁
    · simp only [h1, if_true]; exact F₁.norm E h1
    · have h2 : E ∈ P₂ := hE.resolve_left h1
      simp only [h1, if_false]; exact F₂.norm E h2
  loc E hE A := by
    by_cases h1 : E ∈ P₁
    · simp only [h1, if_true]; exact F₁.loc E h1 A
    · have h2 : E ∈ P₂ := hE.resolve_left h1
      simp only [h1, if_false]; exact F₂.loc E h2 A
  ne_zero E hE E' hE' hle := by
    by_cases h1 : E ∈ P₁ <;> by_cases h1' : E' ∈ P₁
    · simp only [h1', if_true]; exact F₁.ne_zero E h1 E' h1' hle
    · have h2' : E' ∈ P₂ := hE'.resolve_left h1'
      obtain ⟨M, hM, hEM, hME'⟩ := hB.1 E h1 E' h2' hle
      simp only [h1', if_false]; exact (bridge_eq F₁ F₂ hA h1 h2' hM hEM hME').1
    · have h2 : E ∈ P₂ := hE.resolve_left h1
      obtain ⟨M, hM, hEM, hME'⟩ := hB.2 E h2 E' h1' hle
      simp only [h1', if_true]
      exact (bridge_eq F₂ F₁ hA.symm h2 h1' ⟨hM.2, hM.1⟩ hEM hME').1
    · have h2 : E ∈ P₂ := hE.resolve_left h1
      have h2' : E' ∈ P₂ := hE'.resolve_left h1'
      simp only [h1', if_false]; exact F₂.ne_zero E h2 E' h2' hle
  compat E hE E' hE' hle A := by
    by_cases h1 : E ∈ P₁ <;> by_cases h1' : E' ∈ P₁
    · simp only [h1, h1', if_true]; exact F₁.compat E h1 E' h1' hle A
    · have h2' : E' ∈ P₂ := hE'.resolve_left h1'
      obtain ⟨M, hM, hEM, hME'⟩ := hB.1 E h1 E' h2' hle
      simp only [h1, h1', if_true, if_false]
      exact (bridge_eq F₁ F₂ hA h1 h2' hM hEM hME').2 A
    · have h2 : E ∈ P₂ := hE.resolve_left h1
      obtain ⟨M, hM, hEM, hME'⟩ := hB.2 E h2 E' h1' hle
      simp only [h1, h1', if_true, if_false]
      exact (bridge_eq F₂ F₁ hA.symm h2 h1' ⟨hM.2, hM.1⟩ hEM hME').2 A
    · have h2 : E ∈ P₂ := hE.resolve_left h1
      have h2' : E' ∈ P₂ := hE'.resolve_left h1'
      simp only [h1, h1', if_false]; exact F₂.compat E h2 E' h2' hle A

theorem glue_q_left (F₁ : SliceFamily P₁) (F₂ : SliceFamily P₂) (hA : Agree F₁ F₂) (hB : Bridged P₁ P₂)
    {E : Subobject X} (hE : E ∈ P₁) (A : Subobject X) : (glue F₁ F₂ hA hB).q E A = F₁.q E A := by
  simp [glue, hE]

theorem glue_q_right (F₁ : SliceFamily P₁) (F₂ : SliceFamily P₂) (hA : Agree F₁ F₂) (hB : Bridged P₁ P₂)
    {E : Subobject X} (hE : E ∈ P₂) (A : Subobject X) : (glue F₁ F₂ hA hB).q E A = F₂.q E A := by
  by_cases h1 : E ∈ P₁
  · simp [glue, h1, hA E ⟨h1, hE⟩ A]
  · simp [glue, h1]

/-- **Uniqueness.** Any family on the union that restricts to both is the glued one. -/
theorem glue_unique (F₁ : SliceFamily P₁) (F₂ : SliceFamily P₂) (hA : Agree F₁ F₂) (hB : Bridged P₁ P₂)
    (G : SliceFamily (P₁ ∪ P₂)) (hG₁ : ∀ E ∈ P₁, ∀ A, G.q E A = F₁.q E A)
    (hG₂ : ∀ E ∈ P₂, ∀ A, G.q E A = F₂.q E A) :
    ∀ E ∈ P₁ ∪ P₂, ∀ A, G.q E A = (glue F₁ F₂ hA hB).q E A := by
  intro E hE A
  by_cases h1 : E ∈ P₁
  · rw [glue_q_left F₁ F₂ hA hB h1, hG₁ E h1]
  · have h2 : E ∈ P₂ := hE.resolve_left h1
    rw [glue_q_right F₁ F₂ hA hB h2, hG₂ E h2]

end GluingTwo

end Dynad
