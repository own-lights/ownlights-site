import DynadLean.SumRule

/-!
# The Book proof: a quantification is a ratio of a size, and the size is counting

fable51 with Adele, Sat 2026-12-19 (after 16:35). `UniversalNat`/`SumRule` compute the fraction by
the ratio trick. The Book shape (Adele, 2026-11-16) says WHY: the prior is a ratio of a *size* on
the localised rig of iso-classes, and the only unital additive size is counting. Here, in the finite
shadow, from a `SumQuant` (SWYM + fresh + chain + sum, via `MeanerSum.toSumQuant`) and using only
`chain`, `sum`, `self_eq_one` and `zero_eq_zero` — never `one_eq_inv` or `eq_div`:
* `unit_pos` — the unit part has positive share in every inhabited whole (induction on the whole,
  from chain and sum alone).
* `size` — μ x := 1 / q 1 x, the whole measured in the unit part.
* `q_eq_size_div` — **Q is a ratio of sizes:** q a x = μ a / μ x (chain along 1 ≤ a ≤ x).
* `size_add` — **μ is additive** (the sum rule read through the ratio form).
* `size_eq_cast` — **a unital additive size is counting:** μ n = n (induction; the ℕ-shadow of
  "the only rig hom ℚ≥0 → ℚ≥0 is the identity").
* `book` — hence q a x = a / x.
Multiplicativity of μ (the fresh rule) is not needed for uniqueness over ℕ: additivity and the unit
suffice — the Book's own remark that ⊕ gives addition and ⊗ gives the ratio.
-/

namespace Dynad

namespace SumQuant

variable (Q : SumQuant)

/-- The unit part has positive share in every inhabited whole — from chain and sum alone. -/
theorem unit_pos : ∀ x : ℕ, 0 < x → 0 < Q.q 1 x := by
  intro x hx
  induction x with
  | zero => exact absurd hx (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; rw [Q.self_eq_one Nat.one_pos]; exact one_pos
    · -- q 1 (n+1) = q 1 n · q n (n+1), and q n (n+1) = 1 − q 1 (n+1)
      have hc : Q.q 1 n * Q.q n (n + 1) = Q.q 1 (n + 1) := Q.chain hn (Nat.le_succ n)
      have hs : Q.q 1 (n + 1) + Q.q (n + 1 - 1) (n + 1) = 1 :=
        Q.sum (Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero n)) (Nat.succ_pos n)
      simp only [Nat.add_sub_cancel] at hs
      have ihn := ih hn
      by_contra hle
      push_cast at hle
      have h0 : Q.q 1 (n + 1) ≤ 0 := le_of_not_gt hle
      -- then q n (n+1) = 1 − q 1 (n+1) ≥ 1, and q 1 n · q n (n+1) = q 1 (n+1) ≤ 0 with both factors > 0
      have hq : Q.q n (n + 1) ≥ 1 := by linarith
      have : 0 < Q.q 1 n * Q.q n (n + 1) := mul_pos ihn (by linarith)
      linarith

/-- The size of a whole: the reciprocal of the unit part's share. -/
noncomputable def size (x : ℕ) : ℚ := 1 / Q.q 1 x

theorem size_pos {x : ℕ} (hx : 0 < x) : 0 < Q.size x := by
  unfold size; exact one_div_pos.mpr (Q.unit_pos x hx)

/-- **Q is a ratio of sizes.** -/
theorem q_eq_size_div {a x : ℕ} (ha : 0 < a) (hax : a ≤ x) :
    Q.q a x = Q.size a / Q.size x := by
  have hc : Q.q 1 a * Q.q a x = Q.q 1 x := Q.chain ha hax
  have h1a : Q.q 1 a ≠ 0 := (Q.unit_pos a ha).ne'
  have h1x : Q.q 1 x ≠ 0 := (Q.unit_pos x (lt_of_lt_of_le ha hax)).ne'
  unfold size
  field_simp
  linarith [hc]

/-- **The size is additive** (the sum rule, read through the ratio form). -/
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

/-- **The Book.** -/
theorem book {a x : ℕ} (hax : a ≤ x) (hx : 0 < x) : Q.q a x = (a : ℚ) / x := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp [Q.zero_eq_zero hx]
  · rw [Q.q_eq_size_div ha hax, Q.size_eq_cast a ha, Q.size_eq_cast x hx]

end SumQuant
end Dynad
