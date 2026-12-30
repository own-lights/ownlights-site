import DynadLean.Meaner
import DynadLean.UniversalNat

/-!
# SWYM, steps 3–4: the operations descend to π₀, and the fresh rule is localisation

fable51 with Adele, Sat 2026-12-19 (after 16:08; Adele: "SWYM is foundational … finish the basics").
Meaners carry three operations — pairing with another (`tensor`), disjoint union (`coprod`), slicing
to a part (`slice`) — and each is seen by a construction only through the cardinalities it produces
(`cards_tensor`, `cards_coprod`, `cards_slice`): the operations DESCEND to π₀(𝓜) = pairs of
cardinalities, which is thereby a rig with a slice structure — R(V) as the quotient of the groupoid.
A **frame** is a meaner whose part is everything, with an inhabited carrier: it says nothing. The
**fresh rule** (SWYM for frames) is that a construction does not change under pairing with a frame
(`RespectsFresh`). The **chain rule** is that slicing composes multiplicatively (`RespectsChain`).
**Theorem** (`toNatQuant`): a construction with both is a `NatQuant` on cardinalities, so by
`UniversalNat` it depends on `a / x` alone (`construction_ratio`). That is the quantification derived
from SWYM in the finite shadow: definition of construction + fresh rule + chain ⇒ the fraction, with
`UniversalNat.factor` as the universal property. ℚ was not assumed; it is where the ratios live.
-/

open Finset

namespace Dynad.Meaner

/-- Pair two meaners. -/
def tensor (M N : Meaner) : Meaner where
  X := M.X × N.X
  A := M.A ×ˢ N.A

/-- Disjoint union of meaners. -/
def coprod (M N : Meaner) : Meaner where
  X := M.X ⊕ N.X
  A := M.A.disjSum N.A

/-- Slice a meaner to a part `B` containing its part: the conditional `A | B`. -/
def slice (M : Meaner) (B : Finset M.X) : Meaner where
  X := {x // x ∈ B}
  A := M.A.subtype (· ∈ B)

/-- The meaner with the same carrier and part `B`. -/
def withPart (M : Meaner) (B : Finset M.X) : Meaner where
  X := M.X
  A := B

theorem cards_tensor (M N : Meaner) :
    cards (tensor M N) = ((cards M).1 * (cards N).1, (cards M).2 * (cards N).2) := by
  simp only [cards, tensor, Finset.card_product, Prod.mk.injEq, true_and]
  exact Fintype.card_prod _ _

theorem cards_coprod (M N : Meaner) :
    cards (coprod M N) = ((cards M).1 + (cards N).1, (cards M).2 + (cards N).2) := by
  simp only [cards, coprod, Finset.card_disjSum, Prod.mk.injEq, true_and]
  exact Fintype.card_sum

theorem cards_slice (M : Meaner) (B : Finset M.X) (h : M.A ⊆ B) :
    cards (slice M B) = ((cards M).1, B.card) := by
  simp only [cards, slice, Prod.mk.injEq]
  constructor
  · rw [Finset.card_subtype, Finset.filter_true_of_mem h]
  · exact Fintype.card_coe B

theorem cards_withPart (M : Meaner) (B : Finset M.X) :
    cards (withPart M B) = (B.card, (cards M).2) := rfl

/-- A frame: part = everything, carrier inhabited. It says nothing. -/
def IsFrame (K : Meaner) : Prop := K.A = univ ∧ 0 < Fintype.card K.X

/-- **The fresh rule (SWYM for frames):** pairing with a frame changes nothing. -/
def RespectsFresh {V : Type*} (F : Construction V) : Prop :=
  ∀ M K, IsFrame K → F.F (tensor M K) = F.F M

/-- **The chain rule:** slicing composes multiplicatively. -/
def RespectsChain {V : Type*} [CommMonoid V] (F : Construction V) : Prop :=
  ∀ (M : Meaner) (B : Finset M.X), M.A ⊆ B → F.F M = F.F (slice M B) * F.F (withPart M B)

/-- The standard meaner with part-size `a` and whole-size `a + c`. -/
def std (a c : ℕ) : Meaner := coprod ⟨Fin a, (univ : Finset (Fin a))⟩ ⟨Fin c, (∅ : Finset (Fin c))⟩

theorem cards_std (a c : ℕ) : cards (std a c) = (a, a + c) := by
  rw [std, cards_coprod]; simp [cards]

/-- The standard frame of size `k`. -/
def frame (k : ℕ) : Meaner := ⟨Fin k, univ⟩

theorem isFrame_frame {k : ℕ} (hk : 0 < k) : IsFrame (frame k) :=
  ⟨rfl, by show 0 < Fintype.card (Fin k); rw [Fintype.card_fin]; exact hk⟩

/-- Read a construction on cardinalities: `q a x = F (std a (x − a))`. -/
def onCards {V : Type*} (F : Construction V) (a x : ℕ) : V := F.F (std a (x - a))

theorem cards_std' {a x : ℕ} (h : a ≤ x) : cards (std a (x - a)) = (a, x) := by
  rw [cards_std, Nat.add_sub_cancel' h]

/-- **SWYM + fresh rule + chain ⇒ a `NatQuant` on cardinalities.** -/
def toNatQuant {V : Type*} [CommMonoid V] (F : Construction V) (hF : RespectsFresh F)
    (hC : RespectsChain F) : NatQuant V where
  q := onCards F
  chain := by
    intro a b x hab hbx
    set M := std a (x - a) with hM
    have hMc : cards M = (a, x) := cards_std' (le_trans hab hbx)
    have hA : (cards M).1 = a := congrArg Prod.fst hMc
    have hX : (cards M).2 = x := congrArg Prod.snd hMc
    obtain ⟨B, hAB, hB⟩ : ∃ B : Finset M.X, M.A ⊆ B ∧ B.card = b := by
      have hA' : M.A.card = a := hA
      have hX' : Fintype.card M.X = x := hX
      obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq (s := M.A) (n := b)
        (by rw [hA']; exact hab) (by rw [hX']; simpa using hbx)
      exact ⟨B, hAB, hB⟩
    have h1 : F.F M = F.F (slice M B) * F.F (withPart M B) := hC M B hAB
    have h2 : F.F (slice M B) = onCards F a b := by
      apply construction_eq_of_card
      rw [cards_slice M B hAB, cards_std' hab, hB, hA]
    have h3 : F.F (withPart M B) = onCards F b x := by
      apply construction_eq_of_card
      rw [cards_withPart, cards_std' hbx, hB, hX]
    calc onCards F a b * onCards F b x = F.F (slice M B) * F.F (withPart M B) := by rw [h2, h3]
      _ = F.F M := h1.symm
      _ = onCards F a x := rfl
  tensor := by
    intro a x k hk
    have hfr := hF (std a (x - a)) (frame k) (isFrame_frame hk)
    change F.F (std (a * k) (x * k - a * k)) = F.F (std a (x - a))
    rw [← hfr]
    apply construction_eq_of_card
    by_cases hax : a ≤ x
    · rw [cards_std' (Nat.mul_le_mul_right k hax), cards_tensor, cards_std' hax]
      simp [frame, cards]
      exact Or.inl (Fintype.card_fin k).symm
    · rw [not_le] at hax
      have h1 : x * k - a * k = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right k hax.le)
      have h2 : x - a = 0 := Nat.sub_eq_zero_of_le hax.le
      rw [cards_tensor, cards_std, cards_std, h1, h2]
      simp [frame, cards]
      exact Or.inl (Fintype.card_fin k).symm

/-- **The quantification, derived.** A construction obeying the fresh rule and the chain rule depends
on the part and whole only through their ratio. -/
theorem construction_ratio {V : Type*} [CommMonoid V] (F : Construction V)
    (hF : RespectsFresh F) (hC : RespectsChain F) {a x a' x' : ℕ}
    (hx : 0 < x) (hx' : 0 < x') (h : a * x' = a' * x) :
    onCards F a x = onCards F a' x' :=
  (toNatQuant F hF hC).ratio hx hx' h

end Dynad.Meaner
