import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Conditionals, the chain rule, and Bayes' diamond (§2)

In a category with pullbacks, `Subobject X` is a meet-semilattice and the
conditional `A | E` is the part `A ⊓ E` of `E`. The chain rule and Bayes'
diamond are then identities of meets — associativity and commutativity —
which is exactly the draft's remark that the diamond is "utterly trivial":
in a thin category every diagram commutes. The content of Bayes arrives only
when meets are quantified (`UniversalNat`, `SumRule`). fable51, 2026-11-21.
-/

open CategoryTheory Limits

namespace Dynad

variable {V : Type*} [Category V] [HasPullbacks V] {X : V}

/-- The conditional `A | E`, as a part of `E`: the meet `A ⊓ E` inside `X`. -/
noncomputable def cond (A E : Subobject X) : Subobject X := A ⊓ E

/-- Chain rule: conditioning on `C` then on `B` is conditioning on `B ∧ C`.
`(A | BC) ∘ (B | C)` and `(AB | C)` are the same part of `C`. -/
theorem chain (A B C : Subobject X) : cond A (cond B C) = cond (A ⊓ B) C := by
  simp [cond, inf_assoc]

/-- Bayes' diamond commutes: the two routes from `ABC` down to `C` agree. -/
theorem diamond (A B C : Subobject X) : cond A (cond B C) = cond B (cond A C) := by
  simp [cond, inf_left_comm]

/-- Every conditional is a part of what it conditions on (`A | E ≤ E`). -/
theorem cond_le (A E : Subobject X) : cond A E ≤ E := inf_le_right

end Dynad
