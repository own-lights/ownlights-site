import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Set
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-!
# The mark family: one prior per subgroup on G-FinSet, and the torsor kills all but one

`Prior.lean` says: a dynad category outputs a prior once a `Size` is chosen —
iso-invariant, additive on `⨿`, multiplicative on `⊗`, nonzero on pointed
objects. On finite `G`-sets there is one for every subgroup `H ≤ G`: the
**mark** `|X^H|`, the number of `H`-fixed points (Burnside). This file proves
the four laws for marks at the level of `MulAction` (the categorical
packaging as a `Size (Action FintypeCat G)` is bookkeeping deferred).

* `mark_bot`: `H = ⊥` is counting.
* `mark_prod`, `mark_sum`, `mark_congr`: the three structural laws.
* `mark_ne_zero_of_fixed`: a `G`-fixed point (a POINTED `G`-set) makes every
  mark nonzero — so under the Pointed reading of `FlatExtension` every `H`
  gives a legitimate prior `|A^H| / |X^H|`: the Burnside ring's many means.
* `mark_regular_eq_zero`: on the torsor `G` (inhabited, not pointed) every mark
  with `H ≠ ⊥` is ZERO. So the Strong reading's clause "nonzero on inhabited"
  leaves exactly `H = ⊥`: counting, Jaynes' indifference. This is
  `GQuant.forget_action` in the language of priors.

fable51, 2026-12-03.
-/

namespace Dynad.Marks

open MulAction Pointwise

variable {G : Type*} [Group G]

/-- The mark of `H` on `X`: the number of `H`-fixed points. -/
noncomputable def mark (H : Subgroup G) (X : Type*) [MulAction G X] : ℕ :=
  Nat.card (fixedPoints H X)

variable (H : Subgroup G) (X Y : Type*) [MulAction G X] [MulAction G Y]

/-- The trivial subgroup's mark is the count. -/
theorem mark_bot : mark (⊥ : Subgroup G) X = Nat.card X := by
  unfold mark
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun x => ?_)
  rw [mem_fixedPoints]
  rintro ⟨m, hm⟩
  rw [Subgroup.mem_bot] at hm
  subst hm
  exact one_smul G x

/-- Fixed points of a product are the product of fixed points. -/
def fixedPointsProdEquiv : fixedPoints H (X × Y) ≃ fixedPoints H X × fixedPoints H Y where
  toFun p :=
    (⟨p.1.1, fun h => congrArg Prod.fst ((mem_fixedPoints.mp p.2) h)⟩,
     ⟨p.1.2, fun h => congrArg Prod.snd ((mem_fixedPoints.mp p.2) h)⟩)
  invFun q := ⟨(q.1.1, q.2.1), fun h => Prod.ext (q.1.2 h) (q.2.2 h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mark_prod : mark H (X × Y) = mark H X * mark H Y := by
  unfold mark
  rw [Nat.card_congr (fixedPointsProdEquiv H X Y), Nat.card_prod]

/-- Fixed points of a sum are the sum of fixed points. -/
def fixedPointsSumEquiv : fixedPoints H (X ⊕ Y) ≃ fixedPoints H X ⊕ fixedPoints H Y where
  toFun p :=
    match p with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, fun h => by
        have := (mem_fixedPoints.mp hx) h
        rw [Sum.smul_inl] at this
        exact Sum.inl_injective this⟩
    | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, fun h => by
        have := (mem_fixedPoints.mp hy) h
        rw [Sum.smul_inr] at this
        exact Sum.inr_injective this⟩
  invFun q :=
    match q with
    | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, fun h => by rw [Sum.smul_inl, hx h]⟩
    | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, fun h => by rw [Sum.smul_inr, hy h]⟩
  left_inv p := by rcases p with ⟨x | y, h⟩ <;> rfl
  right_inv q := by rcases q with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rfl

theorem mark_sum [Finite X] [Finite Y] : mark H (X ⊕ Y) = mark H X + mark H Y := by
  unfold mark
  rw [Nat.card_congr (fixedPointsSumEquiv H X Y), Nat.card_sum]

/-- Marks are invariant under equivariant bijections. -/
theorem mark_congr (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    mark H X = mark H Y := by
  unfold mark
  refine Nat.card_congr (Equiv.subtypeEquiv e fun x => ?_)
  simp only [mem_fixedPoints, Subgroup.smul_def, ← he, e.apply_eq_iff_eq]

/-- A `G`-fixed point (a pointed `G`-set) makes every mark nonzero. -/
theorem mark_ne_zero_of_fixed [Finite X] (x₀ : X) (h₀ : ∀ g : G, g • x₀ = x₀) :
    mark H X ≠ 0 := by
  unfold mark
  have : Nonempty (fixedPoints H X) := ⟨⟨x₀, fun h => by rw [Subgroup.smul_def, h₀]⟩⟩
  exact Nat.card_pos.ne'

/-- On the torsor — `G` acting on itself — no nontrivial subgroup fixes anything. -/
theorem fixedPoints_regular_eq_empty (hH : H ≠ ⊥) : fixedPoints H G = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false, mem_fixedPoints, not_forall]
  by_contra hall
  push Not at hall
  apply hH
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  have := hall ⟨h, hh⟩
  rw [Subgroup.smul_def, smul_eq_mul] at this
  exact mul_eq_right.mp this

/-- **The torsor kills every mark but counting.** For `H ≠ ⊥` the mark of the
regular `G`-set is `0`, although the regular `G`-set is inhabited. -/
theorem mark_regular_eq_zero (hH : H ≠ ⊥) : mark H G = 0 := by
  unfold mark
  rw [fixedPoints_regular_eq_empty H hH]
  simp

theorem mark_bot_regular : mark (⊥ : Subgroup G) G = Nat.card G := mark_bot G

/-- **Haar on a finite group.** The counting prior on parts of the torsor is
invariant under translation: `|g • A| = |A|`, so `|g • A| / |G| = |A| / |G|`.
Counting is forced by `mark_regular_eq_zero`; invariance is then Mathlib's. -/
theorem haar_invariant (A : Set G) (g : G) : (g • A).ncard = A.ncard :=
  Set.ncard_smul_set g A

end Dynad.Marks
