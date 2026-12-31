import Mathlib

/-!
# Probability from meaning — the proof, in one file

The finite case of *Probability from meaning* (Own Lights Sanctuary, 2026-12-30), with everything
the theorem needs and nothing else. It imports only Mathlib. The rest of `dynad-lean` is where
these results were found and generalised; this file is the ladder, in order:

0. **Conditionals compose.** In any category with pullbacks a conditional `A | E` is the part
   `A ⊓ E` of `E`, and the chain rule and Bayes' diamond are associativity and commutativity of
   meets — theorems with no numbers in them.
1. **Say What You Mean.** A meaner is a carrier with a part; a construction is a function on the
   groupoid of meaners, hence constant on isomorphic ones (`Construction`). In the finite case
   π₀ of that groupoid is the pair (|A|, |X|) (`construction_eq_of_card`).
2. **The theorem: there is one quantification.** Two meaners are *fresh-equivalent* when pairing
   each with a frame — a meaner whose part is everything — makes them isomorphic. Every
   construction invariant under freshness factors through fresh equivalence (`factors_through`),
   and fresh equivalence is equality of the ratio |A|/|X| (`freshEquiv_iff`). So the interval
   of finite sets is the rationals in [0, 1], and its quotient map is the quantification.
3. **Reading it as a number — the ladder.** A construction respecting the fresh rule and the
   chain rule is a `NatQuant` on cardinalities (`toNatQuant`), and then: it sees only the ratio
   (`ratio`, fresh alone); composition is the product of fractions (`mul`, with chain); with
   "no part outweighs the whole" the comparative order is forced (`comparative`); and with the
   sum rule the value is forced exactly, by the Book route — the unit part has positive share
   (`unit_pos`), size is odds against the unit (`size`), a quantification is a ratio of sizes
   (`q_eq_size_div`), size is additive (`size_add`), and a unital additive size is counting
   (`size_eq_cast`): `q a x = a / x` (`book`).
4. **Back to meaners.** A construction with the fresh, chain and sum rules is counting
   (`construction_eq_div`), and counting satisfies all three (`counting`), so the hypotheses
   are not empty.

Provenance is in the library's history and in Part IV of the document; this file carries none.
-/

open Finset

namespace PFM

/-! ## 0. Conditionals compose -/

section Conditionals
open CategoryTheory Limits
variable {V : Type*} [Category V] [HasPullbacks V] {X : V}

/-- The conditional `A | E`: the part `A ⊓ E` of `E`. -/
noncomputable def cond (A E : Subobject X) : Subobject X := A ⊓ E

/-- Chain rule: conditioning on `C` then on `B` is conditioning on `B ∧ C`. -/
theorem chain (A B C : Subobject X) : cond A (cond B C) = cond (A ⊓ B) C := by
  simp [cond, inf_assoc]

/-- Bayes' diamond: the two routes from `ABC` down to `C` agree. -/
theorem diamond (A B C : Subobject X) : cond A (cond B C) = cond B (cond A C) := by
  simp [cond, inf_left_comm]

end Conditionals

/-! ## 1. Meaners and Say What You Mean -/

/-- A meaner, finite case: a carrier and a part of it. -/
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

/-- **Say What You Mean, as a definition.** A construction is a function on meaners that is
constant on isomorphic ones: it is given the meaner and nothing else. -/
structure Construction (V : Type*) where
  F : Meaner → V
  invariant : ∀ {M N : Meaner}, Iso M N → F M = F N

/-- The two cardinalities a meaner presents: part and whole. -/
def cards (M : Meaner) : ℕ × ℕ := (M.A.card, Fintype.card M.X)

/-- Isomorphic meaners have the same cardinalities. -/
theorem cards_eq_of_iso {M N : Meaner} (i : Iso M N) : cards M = cards N := by
  have hX : Fintype.card M.X = Fintype.card N.X := Fintype.card_congr i.e
  have hA : M.A.card = N.A.card := by
    apply Finset.card_bij (fun x _ => i.e x)
    · intro x hx; exact (i.map_part x).mp hx
    · intro a _ b _ h; exact i.e.injective h
    · intro y hy
      refine ⟨i.e.symm y, ?_, by simp⟩
      exact (i.map_part _).mpr (by simpa using hy)
  simp [cards, hA, hX]

/-- **π₀ of the groupoid of meaners is the pair of cardinalities.** Equal cardinalities ⇒
isomorphic: match the parts by a bijection, the complements by another, and glue. -/
theorem iso_of_card_eq (M N : Meaner) (h : cards M = cards N) : Nonempty (Iso M N) := by
  simp only [cards, Prod.mk.injEq] at h
  obtain ⟨hA, hX⟩ := h
  have hC : Fintype.card {x // x ∉ M.A} = Fintype.card {x // x ∉ N.A} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [Fintype.card_coe, hA, hX]
  have hAc : Fintype.card {x // x ∈ M.A} = Fintype.card {x // x ∈ N.A} := by
    simp [Fintype.card_coe, hA]
  obtain ⟨eA⟩ := Fintype.card_eq.mp hAc
  obtain ⟨eC⟩ := Fintype.card_eq.mp hC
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

/-! ## 2. The operations, frames, and the theorem -/

/-- Pair two meaners. -/
def tensor (M N : Meaner) : Meaner where
  X := M.X × N.X
  A := M.A ×ˢ N.A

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

/-- The standard frame of size `k`. -/
def frame (k : ℕ) : Meaner := ⟨Fin k, univ⟩

theorem isFrame_frame {k : ℕ} (hk : 0 < k) : IsFrame (frame k) :=
  ⟨rfl, by change 0 < Fintype.card (Fin k); rw [Fintype.card_fin]; exact hk⟩

theorem cards_frame (k : ℕ) : cards (frame k) = (k, k) := by
  simp only [cards, frame, Finset.card_univ]
  exact Prod.ext (Fintype.card_fin k) (Fintype.card_fin k)

/-- **The fresh rule (Say What You Mean, for frames):** pairing with a frame changes nothing. -/
def RespectsFresh {V : Type*} (F : Construction V) : Prop :=
  ∀ M K, IsFrame K → F.F (tensor M K) = F.F M

/-- **Fresh equivalence:** two meaners become isomorphic after each is paired with a frame. -/
def FreshEquiv (M N : Meaner) : Prop :=
  ∃ K L : Meaner, IsFrame K ∧ IsFrame L ∧ Nonempty (Iso (tensor M K) (tensor N L))

/-- **Every construction invariant under freshness factors through fresh equivalence.** -/
theorem factors_through {V : Type*} (F : Construction V) (hF : RespectsFresh F) {M N : Meaner}
    (h : FreshEquiv M N) : F.F M = F.F N := by
  obtain ⟨K, L, hK, hL, ⟨i⟩⟩ := h
  rw [← hF M K hK, ← hF N L hL]
  exact F.invariant i

/-- **The theorem (finite case): fresh equivalence is equality of the ratio.** For inhabited
carriers, `M ∼ N` iff `|A|/|X| = |A'|/|X'|`. So the meaners up to isomorphism and fresh extension
are the rationals in `[0, 1]`, and the quotient map is the one quantification. -/
theorem freshEquiv_iff (M N : Meaner) (hM : 0 < Fintype.card M.X) (hN : 0 < Fintype.card N.X) :
    FreshEquiv M N ↔ M.A.card * Fintype.card N.X = N.A.card * Fintype.card M.X := by
  constructor
  · rintro ⟨K, L, hK, hL, ⟨i⟩⟩
    have h := cards_eq_of_iso i
    rw [cards_tensor, cards_tensor] at h
    simp only [cards, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hk : 0 < Fintype.card K.X := hK.2
    have hl : 0 < Fintype.card L.X := hL.2
    have hKA : K.A.card = Fintype.card K.X := by rw [hK.1, Finset.card_univ]
    have hLA : L.A.card = Fintype.card L.X := by rw [hL.1, Finset.card_univ]
    rw [hKA] at h1; rw [hLA] at h1
    -- a·k = a'·l and x·k = x'·l ⇒ a·x' = a'·x
    have : M.A.card * Fintype.card N.X * (Fintype.card K.X * Fintype.card L.X)
        = N.A.card * Fintype.card M.X * (Fintype.card K.X * Fintype.card L.X) := by
      calc M.A.card * Fintype.card N.X * (Fintype.card K.X * Fintype.card L.X)
          = (M.A.card * Fintype.card K.X) * (Fintype.card N.X * Fintype.card L.X) := by ring
        _ = (N.A.card * Fintype.card L.X) * (Fintype.card M.X * Fintype.card K.X) := by
            rw [h1, h2]
        _ = N.A.card * Fintype.card M.X * (Fintype.card K.X * Fintype.card L.X) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hk hl) this
  · intro h
    refine ⟨frame (Fintype.card N.X), frame (Fintype.card M.X), isFrame_frame hN,
      isFrame_frame hM, iso_of_card_eq _ _ ?_⟩
    rw [cards_tensor, cards_tensor, cards_frame, cards_frame]
    simp only [cards, Prod.mk.injEq]
    exact ⟨h, Nat.mul_comm _ _⟩

/-! ## 3. Reading it as a number: the ladder -/

/-- A quantification on cardinalities: the image of a construction. Two laws — the chain rule
along `a ≤ b ≤ x`, and the fresh rule for an inhabited frame of size `k`. -/
structure NatQuant (M : Type*) [CommMonoid M] where
  q : ℕ → ℕ → M
  chain : ∀ {a b x : ℕ}, a ≤ b → b ≤ x → q a b * q b x = q a x
  tensor : ∀ {a x k : ℕ}, 0 < k → q (a * k) (x * k) = q a x

namespace NatQuant

variable {M : Type*} [CommMonoid M] (Q : NatQuant M)

/-- **Rung 1 (fresh alone): `q` sees only the ratio.** -/
theorem ratio {a x a' x' : ℕ} (hx : 0 < x) (hx' : 0 < x') (h : a * x' = a' * x) :
    Q.q a x = Q.q a' x' := by
  calc Q.q a x = Q.q (a * x') (x * x') := (Q.tensor hx').symm
    _ = Q.q (a' * x) (x' * x) := by rw [h, Nat.mul_comm x x']
    _ = Q.q a' x' := Q.tensor hx

/-- **Rung 2 (with chain): composition is the product of fractions**, when a part is inhabited. -/
theorem mul {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hb : 0 < b) (hc : 0 < c) :
    Q.q (a * c) (b * d) = Q.q a b * Q.q c d := by
  have h₁ : a * c ≤ b * c := Nat.mul_le_mul_right c hab
  have h₂ : b * c ≤ b * d := Nat.mul_le_mul_left b hcd
  rw [← Q.chain h₁ h₂, Q.tensor hc]
  congr 1
  rw [Nat.mul_comm b c, Nat.mul_comm b d, Q.tensor hb]

end NatQuant

/-- A quantification with "no part is more probable than the whole". -/
structure OrdNatQuant (M : Type*) [CommMonoid M] [PartialOrder M] extends NatQuant M where
  whole : ∀ {a x : ℕ}, a ≤ x → q a x ≤ q x x

/-- **Rung 3 (with order): the comparative order is forced**, with no additivity:
`a/x ≤ b/y` (as `a*y ≤ b*x`) implies `q a x ≤ q b y`. -/
theorem OrdNatQuant.comparative {M : Type*} [CommMonoid M] [PartialOrder M] [MulRightMono M]
    (Q : OrdNatQuant M) {a x b y : ℕ} (hby : b ≤ y) (hx : 0 < x) (hy : 0 < y)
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

/-- A rational quantification with the sum rule: a part and its complement add to one, in an
inhabited whole. (The guard is load-bearing: on the empty whole the rule contradicts chain.) -/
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

/-- **Rung 4, step one: the unit part has positive share in every inhabited whole** — a
pointed part never has weight zero; from chain and sum alone. -/
theorem unit_pos : ∀ x : ℕ, 0 < x → 0 < Q.q 1 x := by
  intro x hx
  induction x with
  | zero => exact absurd hx (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; rw [Q.self_eq_one Nat.one_pos]; exact one_pos
    · have hc : Q.q 1 n * Q.q n (n + 1) = Q.q 1 (n + 1) := Q.chain hn (Nat.le_succ n)
      have hs : Q.q 1 (n + 1) + Q.q (n + 1 - 1) (n + 1) = 1 :=
        Q.sum (Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero n)) (Nat.succ_pos n)
      simp only [Nat.add_sub_cancel] at hs
      have ihn := ih hn
      by_contra hle
      have h0 : Q.q 1 (n + 1) ≤ 0 := le_of_not_gt hle
      have hq : Q.q n (n + 1) ≥ 1 := by linarith
      have : 0 < Q.q 1 n * Q.q n (n + 1) := mul_pos ihn (by linarith)
      linarith

/-- **Size is odds against the unit:** the whole measured in the unit part. -/
noncomputable def size (x : ℕ) : ℚ := 1 / Q.q 1 x

theorem size_pos {x : ℕ} (hx : 0 < x) : 0 < Q.size x := by
  unfold size; exact one_div_pos.mpr (Q.unit_pos x hx)

/-- **A quantification is a ratio of sizes.** -/
theorem q_eq_size_div {a x : ℕ} (ha : 0 < a) (hax : a ≤ x) :
    Q.q a x = Q.size a / Q.size x := by
  have hc : Q.q 1 a * Q.q a x = Q.q 1 x := Q.chain ha hax
  have h1a : Q.q 1 a ≠ 0 := (Q.unit_pos a ha).ne'
  have h1x : Q.q 1 x ≠ 0 := (Q.unit_pos x (lt_of_lt_of_le ha hax)).ne'
  unfold size
  field_simp
  linarith [hc]

/-- **Size is additive** (the sum rule, read through the ratio form). -/
theorem size_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Q.size (a + b) = Q.size a + Q.size b := by
  have hs : Q.q a (a + b) + Q.q (a + b - a) (a + b) = 1 :=
    Q.sum (Nat.le_add_right a b) (Nat.add_pos_left ha b)
  rw [Nat.add_sub_cancel_left] at hs
  rw [Q.q_eq_size_div ha (Nat.le_add_right a b),
    Q.q_eq_size_div hb (Nat.le_add_left b a)] at hs
  have hpos := Q.size_pos (Nat.add_pos_left ha b)
  field_simp at hs
  linarith

theorem size_one : Q.size 1 = 1 := by
  unfold size; rw [Q.self_eq_one Nat.one_pos]; norm_num

/-- **A unital additive size is counting.** -/
theorem size_eq_cast : ∀ n : ℕ, 0 < n → Q.size n = n := by
  intro n hn
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simpa using Q.size_one
    · rw [Q.size_add hk Nat.one_pos, ih hk, Q.size_one]; push_cast; ring

/-- **Rung 4: with the sum rule the value is forced** — `q a x = a / x`. -/
theorem book {a x : ℕ} (hax : a ≤ x) (hx : 0 < x) : Q.q a x = (a : ℚ) / x := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp [Q.zero_eq_zero hx]
  · rw [Q.q_eq_size_div ha hax, Q.size_eq_cast a ha, Q.size_eq_cast x hx]

end SumQuant

/-! ## 4. Back to meaners -/

/-- **The chain rule on constructions:** slicing composes multiplicatively. -/
def RespectsChain {V : Type*} [CommMonoid V] (F : Construction V) : Prop :=
  ∀ (M : Meaner) (B : Finset M.X), M.A ⊆ B → F.F M = F.F (slice M B) * F.F (withPart M B)

/-- **The sum rule on constructions:** a part and its complement add to one, in an inhabited
whole. -/
def RespectsSum (F : Construction ℚ) : Prop :=
  ∀ M : Meaner, 0 < Fintype.card M.X → F.F M + F.F (withPart M M.Aᶜ) = 1

/-- The standard meaner with part-size `a` and whole-size `a + c`. -/
def std (a c : ℕ) : Meaner := ⟨Fin a ⊕ Fin c, (univ : Finset (Fin a)).disjSum ∅⟩

theorem cards_std (a c : ℕ) : cards (std a c) = (a, a + c) := by
  simp [cards, std, Fintype.card_sum]

theorem cards_std' {a x : ℕ} (h : a ≤ x) : cards (std a (x - a)) = (a, x) := by
  rw [cards_std, Nat.add_sub_cancel' h]

/-- Read a construction on cardinalities: `q a x = F (std a (x − a))`. -/
def onCards {V : Type*} (F : Construction V) (a x : ℕ) : V := F.F (std a (x - a))

/-- **Say What You Mean + fresh rule + chain rule ⇒ a `NatQuant` on cardinalities.** -/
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
    · rw [cards_std' (Nat.mul_le_mul_right k hax), cards_tensor, cards_std' hax, cards_frame]
    · rw [not_le] at hax
      have h1 : x * k - a * k = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right k hax.le)
      have h2 : x - a = 0 := Nat.sub_eq_zero_of_le hax.le
      rw [cards_tensor, cards_std, cards_std, h1, h2, cards_frame]
      simp

/-- Say What You Mean + fresh + chain + sum ⇒ a `SumQuant` on cardinalities. -/
def toSumQuant (F : Construction ℚ) (hF : RespectsFresh F) (hC : RespectsChain F)
    (hS : RespectsSum F) : SumQuant where
  toNatQuant := toNatQuant F hF hC
  sum := by
    intro a x hax hx
    change onCards F a x + onCards F (x - a) x = 1
    have hc : cards (std a (x - a)) = (a, x) := cards_std' hax
    have hX0 : Fintype.card (std a (x - a)).X = x := congrArg Prod.snd hc
    have h := hS (std a (x - a)) (by rw [hX0]; exact hx)
    have hcomp : F.F (withPart (std a (x - a)) (std a (x - a)).Aᶜ) = onCards F (x - a) x := by
      apply construction_eq_of_card
      rw [cards_withPart, cards_std' (Nat.sub_le x a), Finset.card_compl]
      have hA : (std a (x - a)).A.card = a := congrArg Prod.fst hc
      have hX : Fintype.card (std a (x - a)).X = x := congrArg Prod.snd hc
      rw [hA, hX]
      exact Prod.ext rfl hX
    rw [← hcomp]
    exact h

/-- **Counting, derived.** A construction with the fresh, chain and sum rules is counting. -/
theorem construction_eq_div (F : Construction ℚ) (hF : RespectsFresh F) (hC : RespectsChain F)
    (hS : RespectsSum F) {a x : ℕ} (hax : a ≤ x) (hx : 0 < x) :
    onCards F a x = (a : ℚ) / x :=
  (toSumQuant F hF hC hS).book hax hx

/-- Counting itself, as a construction — the witness that the three rules are satisfiable. -/
def counting : Construction ℚ where
  F M := (M.A.card : ℚ) / Fintype.card M.X
  invariant := by
    intro M N i
    have h := cards_eq_of_iso i
    simp only [cards, Prod.mk.injEq] at h
    rw [h.1, h.2]

theorem counting_chain : RespectsChain counting := by
  intro M B hAB
  simp only [counting, slice, withPart]
  rw [Finset.card_subtype, Finset.filter_true_of_mem hAB, Fintype.card_coe]
  by_cases hB : B.card = 0
  · have : M.A.card = 0 := Nat.eq_zero_of_le_zero (hB ▸ Finset.card_le_card hAB)
    simp [this, hB]
  · have hB' : (B.card : ℚ) ≠ 0 := by exact_mod_cast hB
    field_simp

theorem counting_fresh : RespectsFresh counting := by
  intro M K hK
  obtain ⟨hA, hpos⟩ := hK
  have hk : (Fintype.card K.X : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [counting, tensor, Finset.card_product, Fintype.card_prod, hA, Finset.card_univ]
  push_cast
  rw [mul_div_mul_right _ _ hk]

theorem counting_sum : RespectsSum counting := by
  intro M hpos
  have hx : (Fintype.card M.X : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [counting, withPart, Finset.card_compl]
  rw [← add_div, Nat.cast_sub (Finset.card_le_univ _)]
  field_simp
  ring

end PFM
