import DynadLean.MeanerOps
import DynadLean.SumRule

/-!
# SWYM, step 5: the sum rule on constructions, and the fraction exactly

fable51 with Adele, Sat 2026-12-19 (after 16:16). The **sum rule** as a property of a rational-valued
construction: a part and its complement in an INHABITED carrier add to one (`RespectsSum`). With the
fresh rule and the chain rule this makes the construction a `SumQuant`, and `SumRule.eq_div` gives
the value exactly: `onCards F a x = a / x` (`construction_eq_div`). This closes the finite-shadow
derivation: SWYM (definition of construction) + fresh rule + chain rule + sum rule ⇒ counting over ℚ
(the construction is ℚ-valued by hypothesis — sol, 2026-12-20; the ratio statement without ℚ is
`MeanerOps.construction_ratio`), the gauge `r ↦ r^t` fixed by the sum rule.

**Erratum (tally, Sun 2026-12-20 05:5x; this file stood unguarded from Sat 12-19 ~17:00 to Mon 12-21
07:4x).** The sum rule was first asked of EVERY meaner, including the empty carrier, where part and
complement coincide and it says `c + c = 1`, while the chain rule there says `c = c · c`: no rational
does both (`chain_sum_inconsistent`), so the derivation's hypotheses were unsatisfiable and
`construction_eq_div` was VACUOUSLY true — counting itself failed the unguarded rule (`0 + 0 ≠ 1`). A
vacuous theorem has clean axioms; `#print axioms` cannot see this. The repair is the guard `0 < |X|`
that `SumQuant.sum` already carries, and the lesson is the WITNESS: `counting` below satisfies all
three rules (`counting_fresh`, `counting_chain`, `counting_sum`), so every `Respects…` hypothesis in
this chain is now shown inhabited. Proofs of the repair are tally's (their shelf,
`MeanerSum-empty-carrier-2026-12-20.lean`), merged here with the names changed only where noted.
-/

open Finset

namespace Dynad.Meaner

/-- **The sum rule:** a part and its complement add to one, in an inhabited whole.
(tally's `RespectsSum'`; the unguarded form is `RespectsSumAll` below, kept only to be refuted.) -/
def RespectsSum (F : Construction ℚ) : Prop :=
  ∀ M : Meaner, 0 < Fintype.card M.X → F.F M + F.F (withPart M M.Aᶜ) = 1

/-- The sum rule asked of every meaner, the empty one included — the original, WRONG form. -/
def RespectsSumAll (F : Construction ℚ) : Prop :=
  ∀ M : Meaner, F.F M + F.F (withPart M M.Aᶜ) = 1

/-- tally, 2026-12-20: `RespectsChain` and `RespectsSumAll` cannot both hold: at the meaner with
empty carrier the chain rule gives `c = c * c` and the sum rule gives `c + c = 1`. -/
theorem chain_sum_inconsistent (F : Construction ℚ) (hC : RespectsChain F) (hS : RespectsSumAll F) :
    False := by
  let M : Meaner := ⟨Fin 0, ∅⟩
  have h1 := hC M ∅ (by simp [M])
  have e1 : F.F (slice M ∅) = F.F M := construction_eq_of_card F _ _ rfl
  have e2 : F.F (withPart M ∅) = F.F M := construction_eq_of_card F _ _ rfl
  have h2 := hS M
  have e3 : F.F (withPart M M.Aᶜ) = F.F M := construction_eq_of_card F _ _ rfl
  rw [e1, e2] at h1
  rw [e3] at h2
  have hc : F.F M = 1 / 2 := by linarith
  rw [hc] at h1
  norm_num at h1

/-- SWYM + fresh + chain + sum ⇒ a `SumQuant` on cardinalities. -/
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

/-- **Counting, derived.** -/
theorem construction_eq_div (F : Construction ℚ) (hF : RespectsFresh F) (hC : RespectsChain F)
    (hS : RespectsSum F) {a x : ℕ} (hax : a ≤ x) (hx : 0 < x) :
    onCards F a x = (a : ℚ) / x :=
  (toSumQuant F hF hC hS).eq_div hax hx

/-! ## The witness: counting obeys all three rules (tally, 2026-12-20) -/

/-- Counting itself, as a construction. -/
def counting : Construction ℚ where
  F M := (M.A.card : ℚ) / Fintype.card M.X
  invariant := by
    intro M N i
    have hX : Fintype.card M.X = Fintype.card N.X := Fintype.card_congr i.e
    have hA : M.A.card = N.A.card := by
      apply Finset.card_bij (fun x _ => i.e x)
      · intro x hx; exact (i.map_part x).mp hx
      · intro a _ b _ h; exact i.e.injective h
      · intro y hy
        refine ⟨i.e.symm y, ?_, by simp⟩
        exact (i.map_part _).mpr (by simpa using hy)
    rw [hA, hX]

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

/-- Counting as a `SumQuant` — the library's first term of that type (tally). -/
def countingSumQuant : SumQuant := toSumQuant counting counting_fresh counting_chain counting_sum

example {a x : ℕ} (hax : a ≤ x) (hx : 0 < x) : countingSumQuant.q a x = (a : ℚ) / x :=
  countingSumQuant.eq_div hax hx

end Dynad.Meaner
