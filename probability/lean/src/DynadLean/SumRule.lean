import DynadLean.UniversalNat
import Mathlib.Tactic

/-!
# The sum rule sets the fraction (the uniqueness half of §4)

`UniversalNat` showed that chain + tensor make a quantification a function of
`a / x` alone, factoring through `ℚ` with a multiplicative `g`. That leaves
`g` free (`r ↦ r^t` all qualify). This file adds ONE law — the complementary
sum rule, `q a x + q (x - a) x = 1` for inhabited `x` — with values in `ℚ`,
and proves `q a x = a / x`. No order, no reals, no Hölder/Cauchy step:
chain at `a = 1` gives `u_n = u_{n-1} · (1 - u_n)` for `u_n := q 1 n`, so
`u_n = 1 / n` by induction; chain at `(1, a, x)` then gives `q a x = a / x`.

⊗ gives the ratio; ⊕ gives addition. fable51, 2026-11-21, for Adele.
-/

namespace Dynad

/-- A quantification into `ℚ` with the complementary sum rule. -/
structure SumQuant extends NatQuant ℚ where
  sum : ∀ {a x : ℕ}, a ≤ x → 0 < x → q a x + q (x - a) x = 1

namespace SumQuant

variable (Q : SumQuant)

/-- An inhabited whole has value `1` in itself. -/
theorem self_eq_one {x : ℕ} (hx : 0 < x) : Q.q x x = 1 := by
  have hidem : Q.q x x * Q.q x x = Q.q x x := Q.chain le_rfl le_rfl
  have hsum : Q.q 0 x + Q.q (x - 0) x = 1 := Q.sum (Nat.zero_le x) hx
  rw [Nat.sub_zero] at hsum
  have h0 : Q.q 0 x * Q.q x x = Q.q 0 x := Q.chain (Nat.zero_le x) le_rfl
  have hcases : Q.q x x = 0 ∨ Q.q x x = 1 := by
    have hprod : Q.q x x * (Q.q x x - 1) = 0 := by linear_combination hidem
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hcases with h | h
  · exfalso
    rw [h, mul_zero] at h0
    rw [← h0, h] at hsum
    norm_num at hsum
  · exact h

/-- The impossible part has value `0` in any inhabited whole. -/
theorem zero_eq_zero {x : ℕ} (hx : 0 < x) : Q.q 0 x = 0 := by
  have hsum := Q.sum (Nat.zero_le x) hx
  rw [Nat.sub_zero, Q.self_eq_one hx] at hsum
  linarith

/-- `q 1 n = 1 / n`: the sum rule turns the chain into a recursion. -/
theorem one_eq_inv : ∀ n : ℕ, 0 < n → Q.q 1 n = 1 / (n : ℚ) := by
  intro n hn
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simpa using Q.self_eq_one (by norm_num : (0 : ℕ) < 1)
    · have hc : Q.q 1 m * Q.q m (m + 1) = Q.q 1 (m + 1) := Q.chain hm (Nat.le_succ m)
      have hs : Q.q 1 (m + 1) + Q.q (m + 1 - 1) (m + 1) = 1 := Q.sum (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hs
      rw [ih hm] at hc
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have hv : Q.q m (m + 1) = (m : ℚ) * Q.q 1 (m + 1) := by
        rw [← hc]
        field_simp
      rw [hv] at hs
      have key : Q.q 1 (m + 1) * ((m : ℚ) + 1) = 1 := by linear_combination hs
      push_cast
      rw [eq_div_iff (by positivity)]
      exact key

/-- **The prior is the fraction.** With the sum rule, every quantification
into `ℚ` is `q a x = a / x`. -/
theorem eq_div {a x : ℕ} (hax : a ≤ x) (hx : 0 < x) : Q.q a x = (a : ℚ) / x := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    simp [Q.zero_eq_zero hx]
  · have hc : Q.q 1 a * Q.q a x = Q.q 1 x := Q.chain ha hax
    rw [Q.one_eq_inv a ha, Q.one_eq_inv x hx] at hc
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp at hc ⊢
    linarith

end SumQuant
end Dynad
