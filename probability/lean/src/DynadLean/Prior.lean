import DynadLean.Level0
import DynadLean.Pointed
import DynadLean.FGModuleInstance
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# The prior a dynad category outputs (existence half)

"The prior is determined by the meaning." Mechanically: a dynad category V
determines a rig of sizes R(V) — iso classes under ⊕ and ⊗ — and a MEAN on
that rig gives `Q(A ⊆ X) = μ[A] / μ[X]`. When the mean is unique (R = ℕ:
FinSet, fdHilb) the prior is a single number; when it is not (G-FinSet,
R = the Burnside ring, means = marks) meaning alone does not pin a number,
and the dynad says so.

This file is the R = ℕ case: a `Size` structure — additive on parts,
multiplicative on contexts, iso-invariant, nonzero on inhabited objects —
and the derived `prior`, with the three desiderata as LEMMAS:
Aut-invariance, invariance under context extension (this is where
⊗-cancellation earns its place), and the sum rule on parts.

UNIQUENESS — that any Q satisfying the desiderata equals this one — is the
paper's main theorem and is NOT here.

Instances: `FGModuleCat 𝕜` with `finrank` (here); `FintypeCat` with `card`
(`FinSetInstance.lean`).
-/

open CategoryTheory MonoidalCategory Limits

universe v u

namespace Dynad

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasBinaryCoproducts V]

/-- An ℕ-valued size on a dynad category: the unique-mean case. Additive on
coproducts (the sum rule needs the category extensive, not additive: FinSet has
`⨿`, not `⊞`; in `FGModuleCat` the two agree). Refactored from biproducts
2026-12-03. -/
class Size (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasBinaryCoproducts V] where
  size : V → ℕ
  size_iso : ∀ {X Y : V}, (X ≅ Y) → size X = size Y
  size_coprod : ∀ X Y : V, size (X ⨿ Y) = size X + size Y
  size_tensor : ∀ X Y : V, size (X ⊗ Y) = size X * size Y
  size_ne_zero_of_inhabited : ∀ {K : V}, Pointed K → size K ≠ 0

export Size (size size_iso size_coprod size_tensor size_ne_zero_of_inhabited)

/-! **Not an axiom: monotonicity.** `A ≤ E` as subobjects does not give `size A ≤ size E`
from the four fields above — that needs `E ≅ A ⨿ (complement)`, which FinSet and
FGModuleCat have and an abstract `Size` category need not. Every instance we use is
monotone; the class does not say so. Add a `size_mono` field if a statement ever needs it
(opus5's question, 2026-12-18). -/

variable [Size V]

/-- The prior of a part `A` of a context `X`: `size A / size X`. The
morphism `A ↪ X` is irrelevant at this level — only the iso classes
enter — which is itself a statement about what a prior may depend on. -/
noncomputable def prior (A X : V) : ℚ := (size A : ℚ) / size X

/-- Aut-invariance (and more: any iso of contexts, any iso of parts). -/
theorem prior_iso {A A' X X' : V} (eA : A ≅ A') (eX : X ≅ X') :
    prior A X = prior A' X' := by
  unfold prior; rw [size_iso eA, size_iso eX]

/-- Invariance under context extension by an inhabited `K`: the desideratum.
`size K` cancels — this is ⊗-cancellation doing its one job. -/
theorem prior_tensor {A X K : V} (hK : Pointed K) :
    prior (A ⊗ K) (X ⊗ K) = prior A X := by
  unfold prior
  rw [size_tensor, size_tensor, Nat.cast_mul, Nat.cast_mul]
  have h : (size K : ℚ) ≠ 0 := by exact_mod_cast size_ne_zero_of_inhabited hK
  rw [mul_div_mul_right _ _ h]

/-- The sum rule on parts: if `X ≅ A ⨿ B` and `X` is inhabited, the two
parts' priors sum to one. -/
theorem prior_add {A B X : V} (e : X ≅ A ⨿ B) (hX : Pointed X) :
    prior A X + prior B X = 1 := by
  unfold prior
  have hne := size_ne_zero_of_inhabited hX
  rw [size_iso e, size_coprod] at hne
  have h : ((size A : ℚ) + size B) ≠ 0 := by exact_mod_cast hne
  rw [size_iso e, size_coprod, Nat.cast_add, ← add_div, div_self h]

/-- Sizes compose: the prior of `A` in `B` times that of `B` in `X` is that
of `A` in `X` — the chain rule's skeleton, at the level of sizes. -/
theorem prior_mul {A B X : V} (hB : size B ≠ 0) :
    prior A B * prior B X = prior A X := by
  unfold prior
  have h : (size B : ℚ) ≠ 0 := by exact_mod_cast hB
  field_simp

end Dynad

namespace Dynad.FGModuleInstance

open Module

variable {𝕜 : Type u} [Field 𝕜]

/-- The carrier of a biproduct in `FGModuleCat` has the product's finrank. -/
lemma finrank_biprod (X Y : FGModuleCat.{u} 𝕜) :
    finrank 𝕜 ((X ⊞ Y : FGModuleCat.{u} 𝕜) : Type u) = finrank 𝕜 X + finrank 𝕜 Y := by
  -- X ⊞ Y ≅ X ⨯ Y in FGModuleCat; forget₂ preserves the product; in ModuleCat the
  -- product is the module product; finrank_prod.
  let F := forget₂ (FGModuleCat.{u} 𝕜) (ModuleCat.{u} 𝕜)
  have e₁ : F.obj (X ⊞ Y) ≅ F.obj (X ⨯ Y) := F.mapIso (biprod.isoProd X Y)
  have e₂ : F.obj (X ⨯ Y) ≅ F.obj X ⨯ F.obj Y := PreservesLimitPair.iso F X Y
  have e₃ : F.obj X ⨯ F.obj Y ≅ ModuleCat.of 𝕜 (X × Y) :=
    (biprod.isoProd (F.obj X) (F.obj Y)).symm ≪≫ ModuleCat.biprodIsoProd (F.obj X) (F.obj Y)
  have := (e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at this
  exact this

noncomputable instance : Size (FGModuleCat.{u} 𝕜) where
  size X := finrank 𝕜 X
  size_iso e := (FGModuleCat.isoToLinearEquiv e).finrank_eq
  size_coprod X Y := by
    rw [← finrank_biprod]
    exact (FGModuleCat.isoToLinearEquiv (biprod.isoCoprod X Y)).finrank_eq.symm
  size_tensor := finrank_tensorObj
  size_ne_zero_of_inhabited hK :=
    finrank_ne_zero_of_inhabited' hK.inhabited'

end Dynad.FGModuleInstance
