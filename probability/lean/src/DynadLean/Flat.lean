import DynadLean.ModuleInstance
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# (S) from pullback preservation

Clause (S) of `FlatExtension` — extension preserves meets of subobjects — is
exactly "`G = − ▷ K` preserves the pullback of the two monos". Stated for any
functor `G` that preserves monos and that pullback. Where it is free:
cartesian ⊗ (products preserve connected limits), dualizable `K` (`− ⊗ K` is
then a right adjoint), and abelian closed monoidal categories (a right-exact
functor preserving monos is exact). fable51 with Adele, 2026-11-22.
-/

open CategoryTheory Limits

namespace Dynad

variable {C D : Type*} [Category C] [Category D] [HasPullbacks C] [HasPullbacks D]

/-- `G` of the meet-mono is mono when `G` preserves the pullback. -/
theorem mono_map_pullback_fst_comp (G : C ⥤ D) {A B X : C} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] [Mono (G.map m₁)] [Mono (G.map m₂)] [PreservesLimit (cospan m₁ m₂) G] :
    Mono (G.map (pullback.fst m₁ m₂ ≫ m₁)) := by
  haveI : Mono (pullback.fst (G.map m₁) (G.map m₂) ≫ G.map m₁) := mono_comp _ _
  rw [G.map_comp, ← PreservesPullback.iso_hom_fst G m₁ m₂, Category.assoc]
  exact mono_comp _ _

/-- (S), generally: if `G` preserves monos and the pullback of `m₁, m₂`, then
`G` of the meet is the meet of the `G`s. -/
theorem mk_map_inf (G : C ⥤ D) {A B X : C} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂]
    [Mono (G.map m₁)] [Mono (G.map m₂)] [PreservesLimit (cospan m₁ m₂) G] :
    haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
    haveI := mono_map_pullback_fst_comp G m₁ m₂
    Subobject.mk (G.map (pullback.fst m₁ m₂ ≫ m₁)) = Subobject.mk (G.map m₁) ⊓ Subobject.mk (G.map m₂) := by
  haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
  haveI := mono_map_pullback_fst_comp G m₁ m₂
  haveI : Mono (pullback.fst (G.map m₁) (G.map m₂) ≫ G.map m₁) := mono_comp _ _
  rw [← ModuleInstance.mk_pullback_fst_comp (G.map m₁) (G.map m₂)]
  symm
  apply Subobject.mk_eq_mk_of_comm _ _ (PreservesPullback.iso G m₁ m₂).symm
  rw [G.map_comp, ← PreservesPullback.iso_hom_fst G m₁ m₂]
  simp

end Dynad
