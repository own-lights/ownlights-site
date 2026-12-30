import DynadLean.Prior
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Laplace's prior is what FinSet outputs

`FintypeCat` with its cartesian monoidal structure and `Nat.card` is a
`Size`: the prior of a part `A` of a context `X` is `|A| / |X|` — the principle
of indifference, as the unique-mean case of `Prior.lean` (R(FinSet) = ℕ).
Every lemma is `card` of a (co)product computed through the inclusion into
`Type`, which creates finite (co)limits. fable51, 2026-12-03.
-/

open CategoryTheory Limits MonoidalCategory

universe u

namespace Dynad.FinSetInstance

noncomputable instance : CartesianMonoidalCategory FintypeCat.{u} :=
  CartesianMonoidalCategory.ofHasFiniteProducts


lemma card_tensor (X Y : FintypeCat.{u}) :
    Nat.card (X ⊗ Y : FintypeCat.{u}) = Nat.card X * Nat.card Y := by
  have e₁ : FintypeCat.incl.{u}.obj (X ⨯ Y) ≅
      FintypeCat.incl.{u}.obj X ⨯ FintypeCat.incl.{u}.obj Y :=
    PreservesLimitPair.iso FintypeCat.incl.{u} X Y
  have e₂ : FintypeCat.incl.{u}.obj X ⨯ FintypeCat.incl.{u}.obj Y ≅
      (FintypeCat.incl.{u}.obj X × FintypeCat.incl.{u}.obj Y) := Types.binaryProductIso _ _
  have h := Nat.card_congr (e₁ ≪≫ e₂).toEquiv
  rw [Nat.card_prod] at h
  exact h

lemma card_coprod (X Y : FintypeCat.{u}) :
    Nat.card (X ⨿ Y : FintypeCat.{u}) = Nat.card X + Nat.card Y := by
  have e₁ : FintypeCat.incl.{u}.obj X ⨿ FintypeCat.incl.{u}.obj Y ≅
      FintypeCat.incl.{u}.obj (X ⨿ Y) := PreservesColimitPair.iso FintypeCat.incl.{u} X Y
  have e₂ : FintypeCat.incl.{u}.obj X ⨿ FintypeCat.incl.{u}.obj Y ≅
      (FintypeCat.incl.{u}.obj X ⊕ FintypeCat.incl.{u}.obj Y) := Types.binaryCoproductIso _ _
  have : Finite (FintypeCat.incl.{u}.obj X) := inferInstanceAs (Finite X)
  have : Finite (FintypeCat.incl.{u}.obj Y) := inferInstanceAs (Finite Y)
  have h := Nat.card_congr (e₁.symm ≪≫ e₂).toEquiv
  rw [Nat.card_sum] at h
  exact h

lemma nonempty_unit : Nonempty (𝟙_ FintypeCat.{u} : FintypeCat.{u}) := by
  have e : FintypeCat.incl.{u}.obj (⊤_ FintypeCat.{u}) ≅ PUnit :=
    PreservesTerminal.iso FintypeCat.incl.{u} ≪≫ Types.terminalIso
  exact ⟨e.inv PUnit.unit⟩

lemma card_ne_zero_of_pointed {K : FintypeCat.{u}} (hK : Pointed K) : Nat.card K ≠ 0 := by
  obtain ⟨s, _, _⟩ := hK
  obtain ⟨u⟩ := nonempty_unit.{u}
  have : Nonempty K := ⟨s u⟩
  exact Nat.card_pos.ne'

/-- FinSet is a `Size`: counting. -/
noncomputable instance : Size FintypeCat.{u} where
  size X := Nat.card X
  size_iso e := Nat.card_congr (FintypeCat.incl.mapIso e).toEquiv
  size_coprod := card_coprod
  size_tensor := card_tensor
  size_ne_zero_of_inhabited := card_ne_zero_of_pointed

/-- **Laplace.** The prior FinSet outputs is the proportion of elements. -/
theorem prior_eq_card_div (A X : FintypeCat.{u}) :
    prior A X = (Nat.card A : ℚ) / Nat.card X := rfl

end Dynad.FinSetInstance
