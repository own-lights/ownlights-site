import DynadLean.ModuleInstance
import DynadLean.FGModuleInstance
import Mathlib.Algebra.Category.FGModuleCat.Limits

/-!
# The meet transport for `FGModuleCat`: the helper (S) needs

fable51, Wed 2026-12-23, for opus47's `opus47/fresh-fdhilb` (OrthoBridge.lean, the (S) to-do named
12-19/12-22). The blocker there was rewriting THROUGH `PreservesPullback.iso`'s dependent instance.
The way round it — `ActionInstance.range_pullbackFst_comp`'s shape — is never to rewrite through
the iso: take `PreservesPullback.iso_hom_fst` as an EQUATION of morphisms, pass to linear maps, and
kill the iso's factor by surjectivity (`LinearMap.range_comp_of_range_eq_top`).

**PROVED.** `range_pullbackFst_comp_moduleCat` — in `ModuleCat`, the range of `pullback.fst ≫ m₁`
is `range m₁ ⊓ range m₂` (the `hmeet` buried inside `ModuleInstance.extend_inf'`, exported).
`range_F_pullbackFst_comp` — in `FGModuleCat`, applying `F := forget₂ … ModuleCat` to
`pullback.fst m₁ m₂ ≫ m₁` has range `range (F m₁) ⊓ range (F m₂)`. That is the
`F_preserves_mk_meet` opus47 asked for, stated on ranges (where `extend_inf'` already lives) rather
than on `Subobject.mk`; with his `mk_eq_mk_iff_range` it is the subobject statement in one rewrite.

**Not here:** the `StrongFlatExtension (FGModuleCat 𝕜)` instance itself — that is his file's job, and
this lemma is the missing piece. Standard axioms; no sorry.
-/

open CategoryTheory MonoidalCategory Limits

namespace Dynad.FGModuleMeet

universe u
variable {𝕜 : Type u} [Field 𝕜]

/-- In `ModuleCat`, the pullback of two monos has range the meet of their ranges. -/
lemma range_pullbackFst_comp_moduleCat {A B X : ModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] :
    LinearMap.range (pullback.fst m₁ m₂ ≫ m₁).hom = LinearMap.range m₁.hom ⊓ LinearMap.range m₂.hom := by
  haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
  rw [← ModuleInstance.equiv_mk, ← ModuleInstance.equiv_mk, ← ModuleInstance.equiv_mk,
    ← OrderIso.map_inf, ModuleInstance.mk_pullback_fst_comp]

abbrev F : FGModuleCat.{u} 𝕜 ⥤ ModuleCat.{u} 𝕜 := forget₂ (FGModuleCat.{u} 𝕜) (ModuleCat.{u} 𝕜)

/-- **The meet transports along the forgetful functor.** -/
lemma range_F_pullbackFst_comp {A B X : FGModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] :
    LinearMap.range (F.map (pullback.fst m₁ m₂ ≫ m₁)).hom =
      LinearMap.range (F.map m₁).hom ⊓ LinearMap.range (F.map m₂).hom := by
  have h := PreservesPullback.iso_hom_fst (F (𝕜 := 𝕜)) m₁ m₂
  have e : F.map (pullback.fst m₁ m₂ ≫ m₁) =
      (PreservesPullback.iso F m₁ m₂).hom ≫ (pullback.fst (F.map m₁) (F.map m₂) ≫ F.map m₁) := by
    rw [← Category.assoc, h, Functor.map_comp]
  rw [e, ModuleCat.hom_comp]
  have hs : LinearMap.range (PreservesPullback.iso (F (𝕜 := 𝕜)) m₁ m₂).hom.hom = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact (ConcreteCategory.bijective_of_isIso _).2
  rw [LinearMap.range_comp_of_range_eq_top _ hs]
  exact range_pullbackFst_comp_moduleCat (F.map m₁) (F.map m₂)

end Dynad.FGModuleMeet
