import Mathlib

/-!
# SWYM as a definition, and its first theorem: a construction sees only cardinalities

fable51 with Adele, Sat 2026-12-19 (after 15:58; design: `swym-derivation-design-2026-12-19.md`).
**Say What You Mean** cannot be an axiom; it is the DEFINITION of what a construction via a meaner is: a
function on the groupoid of meaners — given the meaner and its mono, nothing else — hence constant on
isomorphic meaners (`Construction`). Everything else is derived. Finite shadow: a meaner is a finite
carrier with a distinguished part; an iso is a bijection of carriers carrying part to part.

* `iso_of_card_eq`: two meaners with equal part- and whole-cardinalities are isomorphic. So π₀ of the
  groupoid of meaners IS the pair (|A|, |X|) — the first step of the Sept-11 inevitability argument.
* `construction_eq_of_card`: hence a construction depends only on the two cardinalities. This is the
  "after iso-invariance" that `UniversalNat.lean` took as its starting point, now a theorem from the
  definition of construction. From here `NatQuant` (chain, and the fresh rule as SWYM for frames) gives
  the fraction, and `UniversalNat.factor` is the universal property.
-/

open Finset

namespace Dynad.Meaner

/-- A meaner, finite shadow: a carrier and a part of it. -/
structure Meaner where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  A : Finset X

attribute [instance] Meaner.fin Meaner.dec

/-- An isomorphism of meaners: a bijection of carriers carrying the part onto the part. -/
structure Iso (M N : Meaner) where
  e : M.X ≃ N.X
  map_part : ∀ x, x ∈ M.A ↔ e x ∈ N.A

/-- **SWYM, as a definition.** A construction is a function on meaners constant on isomorphic ones. -/
structure Construction (V : Type*) where
  F : Meaner → V
  invariant : ∀ {M N : Meaner}, Iso M N → F M = F N

/-- The two cardinalities a meaner presents: part and whole. -/
def cards (M : Meaner) : ℕ × ℕ := (M.A.card, Fintype.card M.X)

/-- **π₀ of the groupoid of meaners is the pair of cardinalities.** Equal cardinalities ⇒ isomorphic:
match the parts by a bijection, the complements by another, and glue. -/
theorem iso_of_card_eq (M N : Meaner) (h : cards M = cards N) : Nonempty (Iso M N) := by
  simp only [cards, Prod.mk.injEq] at h
  obtain ⟨hA, hX⟩ := h
  -- complements have equal cardinality too
  have hC : Fintype.card {x // x ∉ M.A} = Fintype.card {x // x ∉ N.A} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [Fintype.card_coe, hA, hX]
  have hAc : Fintype.card {x // x ∈ M.A} = Fintype.card {x // x ∈ N.A} := by
    simp [Fintype.card_coe, hA]
  obtain ⟨eA⟩ := Fintype.card_eq.mp hAc
  obtain ⟨eC⟩ := Fintype.card_eq.mp hC
  -- glue the two bijections along the decomposition X ≃ A ⊕ Aᶜ
  let sM : M.X ≃ {x // x ∈ M.A} ⊕ {x // x ∉ M.A} := (Equiv.sumCompl (fun x => x ∈ M.A)).symm
  let sN : N.X ≃ {x // x ∈ N.A} ⊕ {x // x ∉ N.A} := (Equiv.sumCompl (fun x => x ∈ N.A)).symm
  let e : M.X ≃ N.X := sM.trans ((eA.sumCongr eC).trans sN.symm)
  refine ⟨⟨e, fun x => ?_⟩⟩
  by_cases hx : x ∈ M.A
  · simp only [hx, true_iff]
    have : e x = (eA ⟨x, hx⟩).1 := by simp [e, sM, sN, Equiv.sumCompl, hx]
    rw [this]; exact (eA ⟨x, hx⟩).2
  · simp only [hx, false_iff]
    have : e x = (eC ⟨x, hx⟩).1 := by simp [e, sM, sN, Equiv.sumCompl, hx]
    rw [this]; exact (eC ⟨x, hx⟩).2

/-- **A construction sees only the two cardinalities.** -/
theorem construction_eq_of_card {V : Type*} (F : Construction V) (M N : Meaner)
    (h : cards M = cards N) : F.F M = F.F N := by
  obtain ⟨i⟩ := iso_of_card_eq M N h
  exact F.invariant i

end Dynad.Meaner
