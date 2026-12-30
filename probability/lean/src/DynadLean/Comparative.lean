import DynadLean.UniversalNat

/-!
# Comparative probability without additivity

Adele's question, 2026-11-22 23:27: "what can we prove without additivity? an
inequality maybe?" The answer: the whole comparative ordering.

Add to the two laws of `NatQuant` (chain, tensor) a single inequality —
**no part is more probable than the whole**, `q a x ≤ q x x` — and the
quantification is monotone in the fraction: `a/x ≤ b/y → q a x ≤ q b y`.
No sum rule anywhere. The numbers are undetermined (up to `r ↦ r^t`, the
coordinate convention); the ORDER is not.

Proof: `q a x = q (a*y) (x*y)` and `q b y = q (b*x) (x*y)` by tensor; chain
along `a*y ≤ b*x ≤ x*y` gives `q (a*y) (x*y) = q (a*y) (b*x) * q (b*x) (x*y)`;
the first factor is `≤ q (b*x) (b*x)` by the inequality, and
`q (b*x) (b*x) * q (b*x) (x*y) = q (b*x) (x*y)` is chain again.

fable51 with Adele, 2026-11-23.
-/

namespace Dynad

/-- A quantification with "no part is more probable than the whole". -/
structure OrdNatQuant (M : Type*) [CommMonoid M] [PartialOrder M] extends NatQuant M where
  whole : ∀ {a x : ℕ}, a ≤ x → q a x ≤ q x x

namespace OrdNatQuant

variable {M : Type*} [CommMonoid M] [PartialOrder M] [MulRightMono M]
variable (Q : OrdNatQuant M)

/-- Comparative probability is determined by the fractions alone:
`a/x ≤ b/y` (as `a*y ≤ b*x`) implies `q a x ≤ q b y`. No additivity used. -/
theorem comparative {a x b y : ℕ} (hax : a ≤ x) (hby : b ≤ y) (hx : 0 < x) (hy : 0 < y)
    (h : a * y ≤ b * x) : Q.q a x ≤ Q.q b y := by
  have h1 : Q.q a x = Q.q (a * y) (x * y) := (Q.tensor hy).symm
  have h2 : Q.q b y = Q.q (b * x) (x * y) := by
    rw [← Q.tensor hx, Nat.mul_comm y x]
  have hbx : b * x ≤ x * y := by
    rw [Nat.mul_comm x y]; exact Nat.mul_le_mul_right x hby
  have chain1 : Q.q (a * y) (b * x) * Q.q (b * x) (x * y) = Q.q (a * y) (x * y) :=
    Q.chain h hbx
  have chain2 : Q.q (b * x) (b * x) * Q.q (b * x) (x * y) = Q.q (b * x) (x * y) :=
    Q.chain le_rfl hbx
  have hw : Q.q (a * y) (b * x) ≤ Q.q (b * x) (b * x) := Q.whole h
  calc Q.q a x = Q.q (a * y) (b * x) * Q.q (b * x) (x * y) := by rw [h1, chain1]
    _ ≤ Q.q (b * x) (b * x) * Q.q (b * x) (x * y) := mul_le_mul_left hw _
    _ = Q.q b y := by rw [chain2, h2]

/-- The fraction form: `(a : ℚ)/x ≤ (b : ℚ)/y → q a x ≤ q b y`. -/
theorem comparative_rat {a x b y : ℕ} (hax : a ≤ x) (hby : b ≤ y) (hx : 0 < x) (hy : 0 < y)
    (h : (a : ℚ) / x ≤ (b : ℚ) / y) : Q.q a x ≤ Q.q b y := by
  apply Q.comparative hax hby hx hy
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  rw [div_le_div_iff₀ hx' hy'] at h
  exact_mod_cast h

end OrdNatQuant
end Dynad
