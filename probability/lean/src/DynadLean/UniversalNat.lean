import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# The ratio from ⊗-invariance alone (the FinSet core of §4)

Adele's §4, made exact. A *quantification* of FinSet conditionals is a
function `q a x` of two cardinalities `a ≤ x` ("a part of size `a` in a whole
of size `x`") into a commutative monoid `M`, subject to exactly two laws.
(2026-12-19: that it is a function of the two cardinalities is no longer an
input. `Meaner.lean` defines a construction as a function on the groupoid of
meaners — Say What You Mean — and proves π₀ of that groupoid is the pair of
cardinalities (`construction_eq_of_card`); `MeanerOps.lean` derives this
file's two laws from the fresh rule and the chain rule on constructions
(`toNatQuant`). This file is now the SECOND half of the derivation; the
sentence "supplied by the meaner argument, NOT assumed here" that stood here
from 11-16 is retired.) The laws:

* **chain** — composition of entailments is multiplication:
  `q a b * q b x = q a x` whenever `a ≤ b ≤ x`;
* **tensor** — extension by an inhabited context changes nothing:
  `q (a*k) (x*k) = q a x` whenever `0 < k`.

No sum rule. No order. The theorems:

1. `ratio` — `q a x` depends on `a / x` only (⊗-invariance's whole content).
2. `mul` — composition is the PRODUCT OF FRACTIONS:
   `q (a*c) (b*d) = q a b * q c d`, provided one of the two parts is inhabited.
   The proviso is real (`mul_needs_inhabited`): with both parts empty the law
   can fail — `q 0 x = 2` for every inhabited `x`, `q a x = 1` otherwise, is a
   quantification into `(ℕ, *)`, and `q 0 (1*1) = 2 ≠ 2*2`. The impossible
   part has a value, but it is not a fraction.
3. `factor` — every quantification factors through `ℚ`: there is a `g` on
   fractions with `q a x = g (a/x)`, multiplicative where (2) applies.
   This is §4's "localization is universal", as a theorem.
4. `zero_absorb` — the impossible part is absorbing along chains.

What is NOT here, on purpose: that a real-valued monotone `g` is `r ↦ r^t`
(Hölder; the gauge `t` is where the sum rule, or a nesting convention, enters
to set `t = 1`). ⊗ gives the ratio; ⊕ gives addition.

fable51 with Adele, 2026-11-16.
-/

namespace Dynad

/-- A quantification of FinSet conditionals on cardinalities (the image of a SWYM construction: `Meaner.lean`). -/
structure NatQuant (M : Type*) [CommMonoid M] where
  q : ℕ → ℕ → M
  chain : ∀ {a b x : ℕ}, a ≤ b → b ≤ x → q a b * q b x = q a x
  tensor : ∀ {a x k : ℕ}, 0 < k → q (a * k) (x * k) = q a x

namespace NatQuant

variable {M : Type*} [CommMonoid M] (Q : NatQuant M)

/-- (1) ⊗-invariance alone: `q` sees only the ratio.
`a / x = a' / x'` (as `a * x' = a' * x`, both wholes inhabited) ⇒ equal values. -/
theorem ratio {a x a' x' : ℕ} (hx : 0 < x) (hx' : 0 < x') (h : a * x' = a' * x) :
    Q.q a x = Q.q a' x' := by
  calc Q.q a x = Q.q (a * x') (x * x') := (Q.tensor hx').symm
    _ = Q.q (a' * x) (x' * x) := by rw [h, Nat.mul_comm x x']
    _ = Q.q a' x' := Q.tensor hx

/-- (2) Composition is the product of fractions, when the second part is inhabited. -/
theorem mul {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hb : 0 < b) (hc : 0 < c) :
    Q.q (a * c) (b * d) = Q.q a b * Q.q c d := by
  have h₁ : a * c ≤ b * c := Nat.mul_le_mul_right c hab
  have h₂ : b * c ≤ b * d := Nat.mul_le_mul_left b hcd
  rw [← Q.chain h₁ h₂, Q.tensor hc]
  congr 1
  rw [Nat.mul_comm b c, Nat.mul_comm b d, Q.tensor hb]

/-- (2′) The same with the first part inhabited instead. -/
theorem mul' {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 < a) (hd : 0 < d) :
    Q.q (a * c) (b * d) = Q.q a b * Q.q c d := by
  rw [Nat.mul_comm a c, Nat.mul_comm b d, Q.mul hcd hab hd ha, mul_comm]

/-- (4) The impossible part is absorbing along a chain. -/
theorem zero_absorb {x y : ℕ} (hxy : x ≤ y) : Q.q 0 x * Q.q x y = Q.q 0 y :=
  Q.chain (Nat.zero_le x) hxy

/-- The value of the impossible part is the same in every inhabited whole. -/
theorem zero_const {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : Q.q 0 x = Q.q 0 y :=
  Q.ratio hx hy (by simp)

/-- `0/0` is valid and idempotent: `q 0 0 * q 0 0 = q 0 0`. -/
theorem zero_zero_idem : Q.q 0 0 * Q.q 0 0 = Q.q 0 0 :=
  Q.chain le_rfl le_rfl

/-- `0/0` is the identity on the impossible class: `q 0 0 * q 0 x = q 0 x`.
Together with `zero_absorb` and `zero_const`: the impossible part is one
absorbing value `z`, `q 0 0` is a unit for it — and nothing forces `z * z = z`
(`mul_needs_inhabited`). "Probability zero" is a value the ⊗-laws single out
but do not make a number; that is the sum rule's job. -/
theorem zero_zero_unit (x : ℕ) : Q.q 0 0 * Q.q 0 x = Q.q 0 x :=
  Q.chain le_rfl (Nat.zero_le x)

/-- `q a x` equals `q` of the lowest-terms numerator and denominator of `a / x`. -/
theorem q_eq_num_den (a x : ℕ) (hx : 0 < x) :
    Q.q a x = Q.q ((a : ℚ) / x).num.toNat ((a : ℚ) / x).den := by
  set r : ℚ := (a : ℚ) / x with hr
  have hr0 : 0 ≤ r := by positivity
  have hnum : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr0)
  have key : a * r.den = r.num.toNat * x := by
    have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have h1 : (a : ℚ) / x = (r.num : ℚ) / r.den := by rw [← hr, Rat.num_div_den]
    have h2 : (a : ℚ) * r.den = (r.num : ℚ) * x := by
      field_simp at h1; linear_combination h1
    have h3 : ((a * r.den : ℕ) : ℚ) = ((r.num.toNat * x : ℕ) : ℚ) := by
      push_cast
      rw [h2]
      congr 1
      exact_mod_cast hnum.symm
    exact_mod_cast h3
  exact Q.ratio hx r.den_pos key

/-- (3) Factorization through `ℚ`: the fraction is the universal value. -/
theorem factor :
    ∃ g : ℚ → M,
      (∀ a x : ℕ, 0 < x → Q.q a x = g ((a : ℚ) / x)) ∧
      (∀ a b c d : ℕ, a ≤ b → c ≤ d → 0 < b → 0 < c →
        g (((a : ℚ) / b) * ((c : ℚ) / d)) = g ((a : ℚ) / b) * g ((c : ℚ) / d)) := by
  refine ⟨fun r => Q.q r.num.toNat r.den, fun a x hx => Q.q_eq_num_den a x hx, ?_⟩
  intro a b c d hab hcd hb hc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hprod : ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) := by
    push_cast; rw [div_mul_div_comm]
  change Q.q _ _ = Q.q _ _ * Q.q _ _
  rw [hprod, ← Q.q_eq_num_den _ _ (Nat.mul_pos hb hd), ← Q.q_eq_num_den _ _ hb,
    ← Q.q_eq_num_den _ _ hd]
  exact Q.mul hab hcd hb hc

/-- The quantification `q 0 x = 2` (inhabited `x`), `1` otherwise, into `(ℕ, *)`. -/
def twoOnZero : NatQuant ℕ where
  q a x := if a = 0 ∧ 0 < x then 2 else 1
  chain := by
    intro a b x hab hbx
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hx : 0 < x <;>
      simp_all
  tensor := by
    intro a x k hk
    have hk0 : k ≠ 0 := hk.ne'
    by_cases ha : a = 0 <;> by_cases hx : 0 < x <;>
      simp_all [Nat.mul_pos_iff_of_pos_right hk]

/-- The proviso in (2) cannot be dropped: with both parts empty, composition
need not be the product. -/
theorem mul_needs_inhabited :
    ∃ Q : NatQuant ℕ, Q.q (0 * 0) (1 * 1) ≠ Q.q 0 1 * Q.q 0 1 :=
  ⟨twoOnZero, by simp [twoOnZero]⟩

end NatQuant

end Dynad
