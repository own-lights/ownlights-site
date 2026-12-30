import DynadLean.Marks
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat

/-!
# Jaynes' transformation-group priors, finite form

Jaynes derives the location prior `dμ` and the scale prior `dσ/σ` by demanding
invariance under the group that the problem's symmetry names. In the dynad
framework the argument has two halves, and only the second was ever his:

1. **The prior on the torsor is counting.** `Marks.mark_regular_eq_zero`: on a
   group acting on itself, every mark but `H = ⊥` vanishes, so under the Strong
   reading the only size is the count, and the prior on parts of the torsor is
   `|A| / |G|` (`Marks.haar_invariant`). This step is FORCED, not assumed.
2. **The prior on the parameter is the pushforward.** A parametrisation is a
   bijection `e : G ≃ Θ`; the prior of a part `B ⊆ Θ` is `|e⁻¹ B| / |G|`
   (`prior_pushforward`, which is nothing but `Nat.card_congr`). For the cyclic
   location group read through the identity this is flat; for the cyclic scale
   group read through `k ↦ b^k` it is uniform in `log_b σ`
   (`prior_logscale`): Jaynes' `dσ/σ`, before the limit.

The density forms `dμ`, `dσ/σ` are the continuum limit of these finite
statements — a hyperfinite `n` and the standard-part map, outside this file
(Adele, 2026-12-03: finishing the argument with hyperfinites counts). What the
dynad adds to Jaynes is step 1: that uniform-on-the-group is a theorem about
the torsor being inhabited and not pointed, not a maximum-ignorance postulate.
fable51, 2026-12-03.
-/

namespace Dynad.TransformationGroup

/-- A parametrisation transports the counting prior: the part `B` of the
parameter space has as many elements as its preimage on the group. -/
theorem prior_pushforward {G Θ : Type*} (e : G ≃ Θ) (B : Set Θ) :
    Nat.card (e ⁻¹' B) = Nat.card B :=
  Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)

/-- The log-grid: `n` scales `b^0, b^1, …, b^(n-1)`. -/
def logGrid (b : ℚ) (n : ℕ) : Fin n → ℚ := fun k => b ^ (k : ℕ)

theorem logGrid_injective {b : ℚ} (hb : 1 < b) (n : ℕ) : Function.Injective (logGrid b n) := by
  intro j k h
  unfold logGrid at h
  exact Fin.ext (pow_right_injective₀ (zero_lt_one.trans hb) hb.ne' h)

/-- **Scale prior, finite form.** On the log-grid, the part "`σ ≤ b^m`" has
`m + 1` of the `n` points: uniform in `log_b σ`, i.e. Jaynes' `dσ/σ`. -/
theorem prior_logscale {b : ℚ} (hb : 1 < b) {n : ℕ} (m : Fin n) :
    Nat.card {k : Fin n // logGrid b n k ≤ b ^ (m : ℕ)} = (m : ℕ) + 1 := by
  have h : ∀ k : Fin n, logGrid b n k ≤ b ^ (m : ℕ) ↔ (k : ℕ) ≤ m := fun k => by
    unfold logGrid; exact pow_le_pow_iff_right₀ hb
  simp_rw [h]
  let e : {k : Fin n // (k : ℕ) ≤ m} ≃ Fin ((m : ℕ) + 1) :=
    { toFun := fun k => ⟨k, Nat.lt_succ_of_le k.2⟩
      invFun := fun j => ⟨⟨j, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) m.2⟩, Nat.le_of_lt_succ j.2⟩
      left_inv := fun k => rfl
      right_inv := fun j => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end Dynad.TransformationGroup
