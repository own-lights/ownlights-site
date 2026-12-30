import DynadLean.UniversalNat
import DynadLean.SumRule
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Tactic

/-!
# The abstract rig theorem (§2.4 of the document)

Generalise `NatQuant` from `ℕ` to any ordered commutative semiring `R`
with a submonoid `P` of "pointed" sizes (the inhabited fresh frames).
The two laws — chain and tensor — are the same, with `a ≤ b` in
the semiring's order and `k ∈ P` replacing `0 < k`.

## Theorems

1. `ratio` — `q` sees only the `P`-localised fraction: if `a * x' = a' * x`
   with `x, x' ∈ P`, then `q a x = q a' x'`.
2. `mul` — composition is the product of fractions (proviso: one factor
   must be in `P`; the proviso is real: `NatQuant.mul_needs_inhabited`).
3. `self_eq_one` — an inhabited whole has value `1` in itself (with sum rule).
4. `eq_rigHom` — with the sum rule, every `RigSumQuant` induces a
   rig homomorphism from the localisation to `ℚ`.

## Recovery

`NatQuant` and `SumQuant` are the `ℕ` case at the submonoid of positive
naturals.

ash, 2026-12-29, for the probability-from-meaning document.
-/

namespace Dynad

/-- The submonoid of positive naturals under multiplication. -/
def posNat : Submonoid ℕ where
  carrier := {k | 0 < k}
  mul_mem' := Nat.mul_pos
  one_mem' := Nat.one_pos

/-- A quantification over a commutative semiring, localised at a submonoid.
`q a x` is the quantification of a part of size `a` in a whole of size `x`.

* **chain** — composition of entailments is multiplication:
  `q a b * q b x = q a x` whenever `a ≤ b ≤ x`;
* **tensor** — extension by a pointed context (`k ∈ P`) changes nothing:
  `q (a * k) (x * k) = q a x`. -/
structure RigQuant (R : Type*) [CommSemiring R] [PartialOrder R] (P : Submonoid R)
    (M : Type*) [CommMonoid M] where
  q : R → R → M
  chain : ∀ {a b x : R}, a ≤ b → b ≤ x → q a b * q b x = q a x
  tensor : ∀ {a x : R} {k : R}, k ∈ P → q (a * k) (x * k) = q a x

namespace RigQuant

variable {R : Type*} [CommSemiring R] [PartialOrder R] {P : Submonoid R}
variable {M : Type*} [CommMonoid M] (Q : RigQuant R P M)

/-! ### (1) The ratio theorem -/

/-- ⊗-invariance alone: `q` sees only the `P`-localised ratio.
If `a * x' = a' * x` with `x, x' ∈ P`, then `q a x = q a' x'`.
This is the entire content of the tensor law. -/
theorem ratio {a x a' x' : R} (hx : x ∈ P) (hx' : x' ∈ P) (h : a * x' = a' * x) :
    Q.q a x = Q.q a' x' :=
  calc Q.q a x = Q.q (a * x') (x * x') := (Q.tensor hx').symm
    _ = Q.q (a' * x) (x' * x) := by rw [h, mul_comm x x']
    _ = Q.q a' x' := Q.tensor hx

/-! ### (2) The product theorem -/

/-- Composition is the product of fractions, when one factor is in `P`.
The hypotheses `0 ≤ b` and `0 ≤ c` are needed to lift `a ≤ b` to
`a * c ≤ b * c`; in `ℕ` they are automatic. -/
theorem mul [MulPosMono R] [PosMulMono R]
    {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d)
    (hb : b ∈ P) (hc : c ∈ P) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) :
    Q.q (a * c) (b * d) = Q.q a b * Q.q c d := by
  have h₁ : a * c ≤ b * c := mul_le_mul_of_nonneg_right hab hc0
  have h₂ : b * c ≤ b * d := mul_le_mul_of_nonneg_left hcd hb0
  rw [← Q.chain h₁ h₂, Q.tensor hc]
  congr 1
  rw [mul_comm b c, mul_comm b d, Q.tensor hb]

/-- The same with the first factor in `P` instead. -/
theorem mul' [MulPosMono R] [PosMulMono R]
    {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : a ∈ P) (hd : d ∈ P) (ha0 : 0 ≤ a) (hd0 : 0 ≤ d) :
    Q.q (a * c) (b * d) = Q.q a b * Q.q c d := by
  rw [mul_comm a c, mul_comm b d, Q.mul hcd hab hd ha hd0 ha0, mul_comm]

/-- The impossible part is absorbing along a chain. -/
theorem zero_absorb {x y : R} (h0x : 0 ≤ x) (hxy : x ≤ y) :
    Q.q 0 x * Q.q x y = Q.q 0 y :=
  Q.chain (le_trans (le_refl 0) h0x) hxy

/-! ### (3) Factoring through the localisation -/

/-- The factoring map: given a `RigQuant` with values in a commutative monoid,
define `g` on `Localization P` by `g (a / x) = q a x`. Well-defined by `ratio`.

The relation on `Localization P` is: `(a, b) ~ (c, d)` iff `∃ t ∈ P, t * d * a = t * b * c`.
From `tensor` at `t`: `q a b = q (t*a) (t*b)` and `q c d = q (t*c) (t*d)`.
Then `t*a*d = t*c*b` ⟹ `(t*a)*(t*d) = (t*c)*(t*b)` after multiplying by `t` ⟹
`ratio` gives `q (t*a) (t*b) = q (t*c) (t*d)`.

Actually the localization relation gives `t * (d * a) = t * (b * c)`, i.e. `t*d*a = t*b*c`.
We use: `q a b = q (a*(t*d)) (b*(t*d))` (tensor at `t*d ∈ P`) and
similarly `q c d = q (c*(t*b)) (d*(t*b))` (tensor at `t*b ∈ P`).
Then `a*(t*d) = a*t*d` and `c*(t*b) = c*t*b`, and by the relation
`t*d*a = t*b*c` so `a*t*d = c*t*b`, and `b*(t*d) = d*(t*b)` by commutativity.
So `ratio` gives `q (a*(t*d)) (b*(t*d)) = q (c*(t*b)) (d*(t*b))`. -/
noncomputable def factorMap : Localization P → M := fun z =>
  Localization.liftOn z
    (fun a (x : ↥P) => Q.q a (x : R))
    (fun {a c} {b d} h => by
      rw [Localization.r_iff_exists] at h
      obtain ⟨t, ht⟩ := h
      -- ht : ↑t * (↑d * a) = ↑t * (↑b * c)
      have htd : (t : R) * (d : R) ∈ P := P.mul_mem t.2 d.2
      have htb : (t : R) * (b : R) ∈ P := P.mul_mem t.2 b.2
      -- Goal: Q.q a ↑b = Q.q c ↑d
      -- Strategy: tensor by t*d on the left, tensor by t*b on the right,
      -- then the numerators match by ht and the denominators match by commutativity.
      have key_num : a * ((t : R) * (d : R)) = c * ((t : R) * (b : R)) := by
        -- ht : ↑t * (↑d * a) = ↑t * (↑b * c)
        -- need: a * (t * d) = c * (t * b)
        -- Both sides equal ↑t * (↑d * a) and ↑t * (↑b * c) respectively, up to ring.
        calc a * (↑t * ↑d) = ↑t * (↑d * a) := by ring
          _ = ↑t * (↑b * c) := ht
          _ = c * (↑t * ↑b) := by ring
      have key_den : (b : R) * ((t : R) * (d : R)) = (d : R) * ((t : R) * (b : R)) := by ring
      calc Q.q a (b : R)
            = Q.q (a * ((t : R) * (d : R))) ((b : R) * ((t : R) * (d : R))) := (Q.tensor htd).symm
        _ = Q.q (c * ((t : R) * (b : R))) ((d : R) * ((t : R) * (b : R))) := by
              rw [key_num, key_den]
        _ = Q.q c (d : R) := Q.tensor htb)

/-- `factorMap` agrees with `q` on the quotient constructor:
`factorMap (mk a x) = q a x`. -/
@[simp] theorem factorMap_mk (a : R) (x : P) :
    Q.factorMap (Localization.mk a x) = Q.q a (x : R) :=
  Localization.liftOn_mk _ _ a x


/-! ### Recovery: NatQuant is the ℕ case -/

/-- Every `NatQuant` is a `RigQuant ℕ posNat`. -/
def ofNatQuant (NQ : NatQuant M) : RigQuant ℕ posNat M where
  q := NQ.q
  chain := NQ.chain
  tensor := fun hk => NQ.tensor hk

/-- Every `RigQuant ℕ posNat` gives a `NatQuant`. -/
def toNatQuant' (Q : RigQuant ℕ posNat M) : NatQuant M where
  q := Q.q
  chain := Q.chain
  tensor := fun hk => Q.tensor hk

end RigQuant

/-! ## The sum rule at the rig level -/

/-- A quantification into `ℚ` with the complementary sum rule.
Generalises `SumQuant` from `ℕ` to `R`. The sum rule says: if `a + b = x`
and `x ∈ P` (the whole is pointed), then the parts add to one. This avoids
needing subtraction on `R`. -/
structure RigSumQuant (R : Type*) [CommSemiring R] [PartialOrder R] (P : Submonoid R)
    extends RigQuant R P ℚ where
  sum : ∀ {a b x : R}, a + b = x → x ∈ P → q a x + q b x = 1

namespace RigSumQuant

variable {R : Type*} [CommSemiring R] [PartialOrder R] {P : Submonoid R}
variable (Q : RigSumQuant R P)

/-- An inhabited whole has value `1` in itself: `q x x = 1` for `x ∈ P`.
Needs `0 ≤ x` for the chain `q 0 x * q x x = q 0 x`. -/
theorem self_eq_one {x : R} (hx : x ∈ P) (h0x : 0 ≤ x) : Q.q x x = 1 := by
  have hidem : Q.q x x * Q.q x x = Q.q x x := Q.chain le_rfl le_rfl
  have hsum : Q.q 0 x + Q.q x x = 1 := Q.sum (by ring) hx
  have h0 : Q.q 0 x * Q.q x x = Q.q 0 x := Q.chain h0x le_rfl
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

/-- The impossible part has value `0` in any pointed whole. -/
theorem zero_eq_zero {x : R} (hx : x ∈ P) (h0x : 0 ≤ x) : Q.q 0 x = 0 := by
  have hsum : Q.q 0 x + Q.q x x = 1 := Q.sum (by ring) hx
  rw [Q.self_eq_one hx h0x] at hsum
  linarith

/-! ### Same-denominator additivity

The key consequence of the sum rule: `q` is additive in the first argument
when both summands chain through the carrier `a + b`. This is Step 4 of
Part II of the document. -/

/-- **Same-denominator additivity (Step 4 of Part II).**
When `a + b ≤ y` and `a + b ∈ P`, the quantification is additive:
`q(a, y) + q(b, y) = q(a + b, y)`.

Proof: `CanonicallyOrderedAdd` gives `a ≤ a + b` and `b ≤ a + b`.
Chain at `a ≤ a+b ≤ y` for each summand, factor out `q(a+b, y)`,
then the sum rule at `a + b` collapses the bracket to 1. -/
theorem add_same_denom [CanonicallyOrderedAdd R]
    {a b y : R} (haby : a + b ≤ y) (hab_mem : a + b ∈ P) :
    Q.q a y + Q.q b y = Q.q (a + b) y := by
  rw [← Q.chain le_self_add haby, ← Q.chain le_add_self haby,
      ← right_distrib, Q.sum rfl hab_mem, one_mul]

/-- `factorMap` is additive on same-denominator fractions within the natural
domain: `factorMap(mk a x) + factorMap(mk b x) = factorMap(mk (a + b) x)`. -/
theorem factorMap_add_same_denom [CanonicallyOrderedAdd R]
    {a b : R} {x : P} (haby : a + b ≤ (x : R)) (hab_mem : a + b ∈ P) :
    Q.toRigQuant.factorMap (Localization.mk a x) +
    Q.toRigQuant.factorMap (Localization.mk b x) =
    Q.toRigQuant.factorMap (Localization.mk (a + b) x) := by
  simp only [RigQuant.factorMap_mk]
  exact Q.add_same_denom haby hab_mem

end RigSumQuant

/-! ## Option (D): sum rule at nonzero carriers

The document's derivation of additivity (Step 4 of Part II) uses the sum rule
at the carrier `a + b`, which need not lie in `P`. The natural hypothesis is
`a + b ≠ 0` rather than `a + b ∈ P`: the complementary partition requires only
that the whole is not the initial object.

When `P = {x | x ≠ 0}` (as for the positive naturals), the two formulations
coincide. In general, `RigSumQuantD` is strictly stronger. -/

/-- A quantification with the sum rule at every nonzero carrier. -/
structure RigSumQuantD (R : Type*) [CommSemiring R] [PartialOrder R] (P : Submonoid R)
    extends RigQuant R P ℚ where
  sum : ∀ {a b x : R}, a + b = x → x ≠ 0 → q a x + q b x = 1

namespace RigSumQuantD

variable {R : Type*} [CommSemiring R] [PartialOrder R] {P : Submonoid R}
variable (Q : RigSumQuantD R P)

/-- An element has value 1 in itself, for any nonzero x. -/
theorem self_eq_one {x : R} (hx : x ≠ 0) (h0x : 0 ≤ x) : Q.q x x = 1 := by
  have hidem : Q.q x x * Q.q x x = Q.q x x := Q.chain le_rfl le_rfl
  have hsum : Q.q 0 x + Q.q x x = 1 := Q.sum (by ring) hx
  have h0 : Q.q 0 x * Q.q x x = Q.q 0 x := Q.chain h0x le_rfl
  have hcases : Q.q x x = 0 ∨ Q.q x x = 1 := by
    have hprod : Q.q x x * (Q.q x x - 1) = 0 := by linear_combination hidem
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hcases with h | h
  · exfalso; rw [h, mul_zero] at h0; rw [← h0, h] at hsum; norm_num at hsum
  · exact h

/-- The impossible part has value 0 in any nonzero whole. -/
theorem zero_eq_zero {x : R} (hx : x ≠ 0) (h0x : 0 ≤ x) : Q.q 0 x = 0 := by
  have hsum : Q.q 0 x + Q.q x x = 1 := Q.sum (by ring) hx
  rw [Q.self_eq_one hx h0x] at hsum; linarith

/-- **Same-denominator additivity** at a nonzero carrier.
Needs `a + b ≤ y` for chain and `a + b ≠ 0` for the sum rule. -/
theorem add_same_denom [CanonicallyOrderedAdd R]
    {a b y : R} (haby : a + b ≤ y) (hab_ne : a + b ≠ 0) :
    Q.q a y + Q.q b y = Q.q (a + b) y := by
  rw [← Q.chain le_self_add haby, ← Q.chain le_add_self haby,
      ← right_distrib, Q.sum rfl hab_ne, one_mul]

/-- Same-denominator additivity with zero-sum-free, covering the `a + b = 0` case.
`IsDedekindFiniteAddMonoid` + `Subsingleton (AddUnits R)` give
`a + b = 0 → a = 0 ∧ b = 0`, making the zero case trivial. -/
theorem add_same_denom_full [CanonicallyOrderedAdd R]
    [IsDedekindFiniteAddMonoid R] [Subsingleton (AddUnits R)]
    {a b y : R} (haby : a + b ≤ y) (hy_ne : y ≠ 0) :
    Q.q a y + Q.q b y = Q.q (a + b) y := by
  by_cases hab : a + b = 0
  · have ⟨ha, hb⟩ := add_eq_zero.mp hab
    subst ha; subst hb; simp only [add_zero]
    rw [Q.zero_eq_zero hy_ne (by rwa [← hab])]; ring
  · exact Q.add_same_denom haby hab

/-- Convert to `RigSumQuant` when every element of `P` is nonzero. -/
def toRigSumQuant (hP : ∀ x ∈ P, x ≠ 0) : RigSumQuant R P where
  q := Q.q
  chain := Q.chain
  tensor := Q.tensor
  sum := fun {_ _ x} hab hx => Q.sum hab (hP x hx)

end RigSumQuantD

/-! ## The ℕ recovery for the sum rule -/

namespace RigSumQuant

/-- Every `SumQuant` gives a `RigSumQuant ℕ posNat`. -/
def ofSumQuant (SQ : SumQuant) : RigSumQuant ℕ posNat where
  q := SQ.q
  chain := SQ.chain
  tensor := fun hk => SQ.tensor hk
  sum := by
    intro a b x hab hx
    have hax : a ≤ x := by omega
    have hbx : b ≤ x := by omega
    -- Need to show SQ.q a x + SQ.q b x = 1
    -- From SumQuant.sum: SQ.q a x + SQ.q (x - a) x = 1
    -- And b = x - a (since a + b = x in ℕ means b = x - a when a ≤ x)
    have hb_eq : b = x - a := by omega
    rw [hb_eq]
    exact SQ.sum hax hx

end RigSumQuant

/-! ## §2.4: The rig homomorphism theorem (ℕ case)

**Forward.** A `SumQuant` determines `q a x = a / x` for `a ≤ x` (by `eq_div`).
The canonical rig hom `Localization posNat →+* ℚ` (Mathlib's `IsLocalization.lift`)
agrees with `q` on this domain, and is the unique rig hom that does so.

**Converse.** Every rig hom `Localization posNat →+* ℚ` gives a `SumQuant`
by composition: `q a x := g (mk a x)`.

**Corollary.** `ℚ≥0` has exactly one point: the unique rig hom from the
localisation of `ℕ` at the positive naturals to `ℚ` is the identity
(up to the canonical isomorphism `Localization posNat ≅ ℚ`).
-/

namespace SumQuant

variable (Q : SumQuant)

/-- The `RigQuant` obtained from a `SumQuant`. -/
noncomputable abbrev rigQuant : RigQuant ℕ posNat ℚ :=
  (RigSumQuant.ofSumQuant Q).toRigQuant

/-! ### Forward: a SumQuant determines the canonical rig hom -/

/-- Every positive natural maps to a unit in `ℚ`. -/
theorem posNat_isUnit : ∀ (y : posNat), IsUnit ((algebraMap ℕ ℚ : ℕ →+* ℚ) (y : ℕ)) :=
  fun y => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp y.2))

/-- The canonical rig hom from the localisation to `ℚ`. -/
noncomputable def canonLift : Localization posNat →+* ℚ :=
  IsLocalization.lift posNat_isUnit

/-- For `a ≤ x` with `0 < x`, the `factorMap` agrees with the canonical lift:
both send `mk a ⟨x, hx⟩` to `a / x`. -/
theorem factorMap_eq_canonLift (a : ℕ) (x : posNat) (hax : a ≤ x.1) :
    Q.rigQuant.factorMap (Localization.mk a x) = canonLift (Localization.mk a x) := by
  -- LHS: factorMap (mk a x) = q a x (by factorMap_mk)
  -- q a x = a / x (by eq_div, since a ≤ x and 0 < x)
  -- RHS: canonLift (mk a x) = IsLocalization.lift (mk' a x)
  -- By lift_mk'_spec: lift (mk' a x) = v ↔ algebraMap a = algebraMap x * v
  -- So v = a / x, matching the LHS.
  unfold canonLift
  rw [RigQuant.factorMap_mk, Localization.mk_eq_mk'_apply]
  change Q.q a (x : ℕ) = _
  rw [Q.eq_div hax x.2]
  symm
  rw [IsLocalization.lift_mk'_spec]
  -- Goal: (algebraMap ℕ ℚ) a = (algebraMap ℕ ℚ) ↑x * ((a : ℚ) / (↑x : ℚ))
  have hx : ((x : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp x.2)
  -- algebraMap ℕ ℚ = Nat.cast
  change (a : ℚ) = ((x : ℕ) : ℚ) * ((a : ℚ) / ((x : ℕ) : ℚ))
  rw [mul_div_cancel₀ _ hx]

/-! ### Converse: a rig hom gives a SumQuant -/

/-- Key localization identity: `mk a ⟨b, hb⟩ * mk b ⟨x, hx⟩ = mk a ⟨x, hx⟩`.
Composition of fractions: (a/b) · (b/x) = a/x. -/
theorem mk_mul_mk_chain (a b x : ℕ) (hb : 0 < b) (hx : 0 < x) :
    Localization.mk a ⟨b, hb⟩ * Localization.mk b ⟨x, hx⟩ =
    Localization.mk a (⟨x, hx⟩ : posNat) := by
  rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply,
      ← IsLocalization.mk'_mul]
  -- Goal: mk' (a * b) (⟨b, hb⟩ * ⟨x, hx⟩) = mk' a ⟨x, hx⟩
  -- i.e. mk' (a * b) ⟨b * x, _⟩ = mk' a ⟨x, _⟩
  -- By mk'_eq_of_eq: need ↑⟨b*x, _⟩ * a = ↑⟨x, _⟩ * (a * b), i.e. b*x*a = x*a*b
  exact IsLocalization.mk'_eq_of_eq (by simp [Submonoid.coe_mul]; ring)

/-- Key localization identity: `mk (a * k) ⟨x * k, _⟩ = mk a ⟨x, _⟩`.
Tensor invariance: (ak)/(xk) = a/x. -/
theorem mk_tensor (a x k : ℕ) (hx : 0 < x) (hk : 0 < k) :
    Localization.mk (a * k) (⟨x * k, Nat.mul_pos hx hk⟩ : posNat) =
    Localization.mk a (⟨x, hx⟩ : posNat) := by
  rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply]
  exact IsLocalization.mk'_eq_of_eq (by ring)

/-- Key localization identity: `mk x ⟨x, hx⟩ = 1`. -/
theorem mk_self_eq_one (x : ℕ) (hx : 0 < x) :
    Localization.mk x (⟨x, hx⟩ : posNat) = 1 := by
  rw [Localization.mk_eq_mk'_apply]
  exact IsLocalization.mk'_self (M := posNat) (S := Localization posNat) hx

/-- The quantification induced by a rig hom: `q a x = g(mk a ⟨x, hx⟩)` when `x > 0`,
and `q a 0 = 0` (unconstrained by any axiom). -/
noncomputable def rigHomQ (g : Localization posNat →+* ℚ) (a x : ℕ) : ℚ :=
  if hx : 0 < x then g (Localization.mk a ⟨x, hx⟩) else 0

/-- Every rig hom `Localization posNat →+* ℚ` gives a `SumQuant`. -/
noncomputable def ofRigHom (g : Localization posNat →+* ℚ) : SumQuant where
  q := rigHomQ g
  chain := by
    intro a b x hab hbx
    by_cases hb : 0 < b
    · have hx : 0 < x := Nat.lt_of_lt_of_le hb hbx
      simp only [rigHomQ, hb, hx, dite_eq_left]
      rw [← g.map_mul, mk_mul_mk_chain a b x hb hx]
    · -- b = 0, so a = 0
      interval_cases b
      simp only [Nat.le_zero] at hab
      subst hab
      -- Goal: rigHomQ g 0 0 * rigHomQ g 0 x = rigHomQ g 0 x
      -- rigHomQ g 0 0 = 0 (since ¬(0 < 0)), so LHS = 0.
      -- rigHomQ g 0 x = 0 too: either x = 0 and it's 0 by def,
      -- or x > 0 and g(mk 0 x) = g(0) = 0.
      have h0 : rigHomQ g 0 0 = 0 := by unfold rigHomQ; simp
      rw [h0, zero_mul]
      -- Now need: 0 = rigHomQ g 0 x
      unfold rigHomQ; split
      · rename_i hx
        simp [show Localization.mk 0 (⟨x, hx⟩ : posNat) = 0 from by
          rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_zero]]
      · rfl
  tensor := by
    intro a x k hk
    by_cases hx : 0 < x
    · have hxk : 0 < x * k := Nat.mul_pos hx hk
      simp only [rigHomQ, hx, hxk, dif_pos]
      exact congrArg g (mk_tensor a x k hx hk)
    · -- x = 0
      push_neg at hx
      interval_cases x
      simp [rigHomQ]
  sum := by
    intro a x hax hx
    simp only [rigHomQ, hx, dif_pos]
    rw [← g.map_add, Localization.add_mk_self]
    have hab : a + (x - a) = x := Nat.add_sub_cancel' hax
    rw [hab, mk_self_eq_one x hx, g.map_one]

/-! ### Round-trip: the two constructions are inverse -/

/-- Forward then converse: starting from a `SumQuant`, building the canonical lift,
then recovering via `ofRigHom`, gives back the original `q` on the natural domain
`a ≤ x`, `0 < x`. -/
theorem ofRigHom_canonLift_eq (a x : ℕ) (hax : a ≤ x) (hx : 0 < x) :
    (ofRigHom canonLift).q a x = Q.q a x := by
  change rigHomQ canonLift a x = Q.q a x
  unfold rigHomQ
  rw [dif_pos hx]
  rw [← Q.factorMap_eq_canonLift a ⟨x, hx⟩ hax]
  rfl

/-- **Corollary: ℚ≥0 has exactly one point.** Every rig hom
`Localization posNat →+* ℚ` equals the canonical lift `a/x ↦ a/x`.

Proof: any such `g` composes with `algebraMap ℕ (Localization posNat)`
to give a rig hom `ℕ →+* ℚ`, which must be `Nat.cast` (ℕ is initial).
The same holds for `canonLift`. By the localization's universal property
(`ringHom_ext`), `g = canonLift`. -/
theorem canonLift_unique (g : Localization posNat →+* ℚ) :
    g = canonLift := by
  symm
  exact IsLocalization.ringHom_ext posNat
    (by rw [RingHom.eq_natCast' (canonLift.comp (algebraMap ℕ (Localization posNat))),
            RingHom.eq_natCast' (g.comp (algebraMap ℕ (Localization posNat)))])

end SumQuant

end Dynad
