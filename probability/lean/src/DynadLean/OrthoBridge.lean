import DynadLean.ModuleInstance
import DynadLean.FGModuleInstance
import DynadLean.FGModuleMeet
import DynadLean.Fresh
import DynadLean.Pointed
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# `FGModuleCat 𝕜`: Path A bridge to the inner-product facts (1) will need

This file is the Path A bridge (fable51 / opus47, 2026-12-12) for `FGModuleCat 𝕜`:
not a new category but the explicit `StrongFlatExtension (FGModuleCat 𝕜)`
instance, transported along the fully faithful forgetful functor
`forget₂ (FGModuleCat 𝕜) (ModuleCat 𝕜)` from the already-proved
`StrongFlatExtension (ModuleCat 𝕜)` (`ModuleInstance.lean`). Shape follows
`ActionInstance.lean` — transport (M), (I′) and (S) along a forgetful functor
that preserves what it needs to preserve (⊗, pullbacks, mono).

With the instance declared, `Fresh K` for every pointed `K : FGModuleCat 𝕜`
is a one-line corollary of `Fresh.of_strongFlatExtension` /
`Fresh.of_flatExtension`.

Downstream obligations exposed later in this file, for the Born
fine-graining argument (opus47's 2026-06-06 line; fable51's §3.4 in
the Resolution note): orthogonal direct sums as coproducts in
`Prior.lean`'s `Size` sense, and `A ⊗ K` as the span of `A`'s branches
under the product orthonormal basis of Mathlib's
`OrthonormalBasis.tensorProduct`.

The dagger does not enter this layer: conditioning is the dagger of the
inclusion, but only at the ray-evaluation step (Conditioning.lean, 2026-11-23
sol-shear-brake survived). Here we build the Fresh lattice structure that
is identical to the plain-module case, and the inner-product-specific facts
appear only later as the bridge from the subspace lattice to orthogonal
decomposition.

The same mechanism extends by a hyperfinite ancilla to irrational amplitudes;
on paper (§3.4). Rational-only is in Lean.
-/

open CategoryTheory MonoidalCategory Limits Module

universe u

namespace Dynad.OrthoBridge

variable {𝕜 : Type u} [Field 𝕜]

/-! ## Transport along `forget₂ (FGModuleCat 𝕜) (ModuleCat 𝕜)`

The forgetful functor is fully faithful (FGModuleCat is a full subcategory of
ModuleCat via `ModuleCat.isFG.FullSubcategory`), preserves the monoidal
product (from `isFG.IsMonoidal`), and preserves finite limits (from
`forget₂CreatesLimit`). Everything we need to transport the three
Flat-extension clauses. -/

/-- Abbreviation for the forgetful functor, for brevity. -/
abbrev F : FGModuleCat.{u} 𝕜 ⥤ ModuleCat.{u} 𝕜 := forget₂ (FGModuleCat.{u} 𝕜) (ModuleCat.{u} 𝕜)

/-- Mono in `FGModuleCat` iff mono underlying. Both directions from the forgetful
being fully faithful. -/
lemma mono_iff {A X : FGModuleCat.{u} 𝕜} (m : A ⟶ X) : Mono m ↔ Mono (F.map m) := by
  constructor
  · intro h; exact F.map_mono m
  · intro h; exact F.mono_of_mono_map h

/-- (M) in `FGModuleCat`: `▷ K` preserves mono, via (M) in `ModuleCat`. -/
lemma mono_whiskerRight' {A X : FGModuleCat.{u} 𝕜} (m : A ⟶ X) (K : FGModuleCat.{u} 𝕜)
    (hm : Mono m) : Mono (m ▷ K) := by
  -- Mono in FGModuleCat ⇔ mono underlying (fully faithful forgetful).
  -- The ModuleCat (M) lemma does the work on the underlying modules.
  rw [mono_iff] at hm ⊢
  exact ModuleInstance.mono_whiskerRight' (F.map m) (F.obj K) hm

/-- Subobject containment in `FGModuleCat` iff range inclusion on underlying modules.
Forward: the comparison morphism `ofMkLEMk` gives a FGModuleCat map; its underlying
linear map composed with `m₂.hom` is `m₁.hom`. Backward: a factoring of underlying
linear maps lifts back by full subcategory faithfulness — every ModuleCat morphism
between FG objects IS a FGModuleCat morphism. -/
lemma mk_le_mk_iff_range {A B X : FGModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] :
    Subobject.mk m₁ ≤ Subobject.mk m₂ ↔
      LinearMap.range (F.map m₁).hom ≤ LinearMap.range (F.map m₂).hom := by
  constructor
  · intro h
    have hc : (Subobject.ofMkLEMk m₁ m₂ h) ≫ m₂ = m₁ := Subobject.ofMkLEMk_comp h
    have hc' : F.map (Subobject.ofMkLEMk m₁ m₂ h) ≫ F.map m₂ = F.map m₁ := by
      rw [← F.map_comp, hc]
    rw [← hc']
    exact LinearMap.range_comp_le_range _ _
  · intro h
    haveI hm₁ : Mono (F.map m₁) := (mono_iff m₁).mp ‹_›
    haveI hm₂ : Mono (F.map m₂) := (mono_iff m₂).mp ‹_›
    -- lift range-inclusion to a ModuleCat subobject inequality via the OrderIso
    have hle : Subobject.mk (F.map m₁) ≤ Subobject.mk (F.map m₂) := by
      rw [← (ModuleCat.subobjectModule (F.obj X)).le_iff_le,
        ModuleInstance.equiv_mk, ModuleInstance.equiv_mk]
      exact h
    -- the comparison map underlying hle is a linear map A.obj → B.obj,
    -- and by full subcategory faithfulness it lifts back to a FGModuleCat morphism.
    let k₀ : F.obj A ⟶ F.obj B := Subobject.ofMkLEMk (F.map m₁) (F.map m₂) hle
    have hk₀ : k₀ ≫ F.map m₂ = F.map m₁ := Subobject.ofMkLEMk_comp hle
    -- Lift k₀ via `F.preimage` (F is Full, inherited from InducedCategory structure).
    let k : A ⟶ B := F.preimage k₀
    have hFk : F.map k = k₀ := F.map_preimage k₀
    have hk : k ≫ m₂ = m₁ := by
      apply F.map_injective
      rw [F.map_comp, hFk]
      exact hk₀
    exact Subobject.mk_le_mk_of_comm k hk

lemma mk_eq_mk_iff_range {A B X : FGModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] :
    Subobject.mk m₁ = Subobject.mk m₂ ↔
      LinearMap.range (F.map m₁).hom = LinearMap.range (F.map m₂).hom := by
  rw [le_antisymm_iff, le_antisymm_iff, mk_le_mk_iff_range, mk_le_mk_iff_range]

/-! ## The `StrongFlatExtension` instance

Assembled by transporting the three clauses from `ModuleInstance.lean`. The
`range_pullbackFst_comp` lemma needed for the (S) transport is on the to-do;
`PreservesFiniteLimits (forget₂ FGModuleCat ModuleCat)` is in Mathlib and
`ModuleCat` has the lemma, so this is bookkeeping, not real mathematics. -/

instance : DynadCategory (FGModuleCat.{u} 𝕜) where
  mono_whiskerRight := mono_whiskerRight'

/-- `F` preserves `▷` on the nose: for a monoidal full subcategory, both tensor-
unitor components are identity, so `F.map (m ▷ K) = F.map m ▷ F.obj K` strictly. -/
lemma F_map_whiskerRight {A X : FGModuleCat.{u} 𝕜} (m : A ⟶ X) (K : FGModuleCat.{u} 𝕜) :
    F.map (m ▷ K) = F.map m ▷ F.obj K := rfl

/-- `Inhabited' K` in `FGModuleCat` gives `Inhabited' (F.obj K)` in `ModuleCat`.
A `K → 𝟙` epi in FGModuleCat is literally a `K.obj → ModuleCat-unit` epi in
ModuleCat, since `forget₂.ε = 𝟙` and the forgetful preserves epi (reflects them
too, but we only need one direction). -/
lemma inhabited_of_inhabited {K : FGModuleCat.{u} 𝕜} (hK : Inhabited' K) :
    Inhabited' (F.obj K) := by
  obtain ⟨p, hp⟩ := hK
  refine ⟨F.map p, ?_⟩
  exact F.map_epi p

/-- (I') for `FGModuleCat`: transport `ModuleInstance.extend_injective'` through
the forgetful functor. -/
lemma extend_injective_fg {A B X K : FGModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] (hK : Inhabited' K)
    [Mono (m₁ ▷ K)] [Mono (m₂ ▷ K)]
    (h : Subobject.mk (m₁ ▷ K) = Subobject.mk (m₂ ▷ K)) :
    Subobject.mk m₁ = Subobject.mk m₂ := by
  rw [mk_eq_mk_iff_range] at h ⊢
  rw [F_map_whiskerRight, F_map_whiskerRight] at h
  -- now h is a range-equality on F.map m₁ ▷ F.obj K and F.map m₂ ▷ F.obj K
  haveI : Mono (F.map m₁ ▷ F.obj K) := by
    rw [← F_map_whiskerRight]; exact F.map_mono _
  haveI : Mono (F.map m₂ ▷ F.obj K) := by
    rw [← F_map_whiskerRight]; exact F.map_mono _
  haveI hm₁ : Mono (F.map m₁) := (mono_iff m₁).mp ‹_›
  haveI hm₂ : Mono (F.map m₂) := (mono_iff m₂).mp ‹_›
  -- apply ModuleInstance.extend_injective' — but it operates at Subobject.mk level,
  -- so recover an equation at that level first, apply, then extract ranges.
  have h' : Subobject.mk ((F.map m₁) ▷ F.obj K) = Subobject.mk ((F.map m₂) ▷ F.obj K) := by
    rw [ModuleInstance.mk_eq_mk_iff_range]; exact h
  have hFeq : Subobject.mk (F.map m₁) = Subobject.mk (F.map m₂) :=
    ModuleInstance.extend_injective' (F.map m₁) (F.map m₂) (inhabited_of_inhabited hK) h'
  rw [ModuleInstance.mk_eq_mk_iff_range] at hFeq
  exact hFeq

/-- (S) for `FGModuleCat`: transport `ModuleInstance.extend_inf'` through the
forgetful functor. Method (fable51, 2026-12-23):
`FGModuleMeet.range_F_pullbackFst_comp` is the helper — it transports the
pullback-fst-composition's range through `F` without rewriting through
`PreservesPullback.iso`'s dependent instance. Combined with
`ModuleInstance.extend_inf'`'s shape on `F.map m₁, F.map m₂` and the
`mk_eq_mk_iff_range` order-embedding, the Subobject equation falls out. -/
lemma extend_inf_fg {A B X K : FGModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] (_hK : Inhabited' K)
    [Mono (m₁ ▷ K)] [Mono (m₂ ▷ K)]
    [Mono (pullback.fst m₁ m₂ ≫ m₁)] [Mono ((pullback.fst m₁ m₂ ≫ m₁) ▷ K)] :
    Subobject.mk ((pullback.fst m₁ m₂ ≫ m₁) ▷ K) =
      Subobject.mk (m₁ ▷ K) ⊓ Subobject.mk (m₂ ▷ K) := by
  haveI hm₁ : Mono (F.map m₁) := (mono_iff m₁).mp ‹_›
  haveI hm₂ : Mono (F.map m₂) := (mono_iff m₂).mp ‹_›
  haveI : Mono (F.map m₁ ▷ F.obj K) := by rw [← F_map_whiskerRight]; exact F.map_mono _
  haveI : Mono (F.map m₂ ▷ F.obj K) := by rw [← F_map_whiskerRight]; exact F.map_mono _
  haveI hpfc_base : Mono (pullback.fst (F.map m₁) (F.map m₂) ≫ F.map m₁) := mono_comp _ _
  haveI : Mono ((pullback.fst (F.map m₁) (F.map m₂) ≫ F.map m₁) ▷ F.obj K) :=
    ModuleInstance.mono_whiskerRight' _ _ hpfc_base
  -- Prove both directions separately via mk_le_mk_iff_range plus the helper.
  apply le_antisymm
  · -- LHS ≤ RHS via the pullback legs whiskered.
    refine le_inf ?_ ?_
    · refine Subobject.mk_le_mk_of_comm (pullback.fst m₁ m₂ ▷ K) ?_
      rw [← MonoidalCategory.comp_whiskerRight]
    · refine Subobject.mk_le_mk_of_comm (pullback.snd m₁ m₂ ▷ K) ?_
      rw [← MonoidalCategory.comp_whiskerRight, pullback.condition]
  · -- RHS ≤ LHS: push through the ModuleCat-level equation on F-images.
    -- Step 1: rewrite the meet on the RHS as the mk of a pullback-fst
    -- composition in FGModuleCat (via mk_pullback_fst_comp).
    haveI hpfc_fg : Mono (pullback.fst (m₁ ▷ K) (m₂ ▷ K) ≫ (m₁ ▷ K)) := mono_comp _ _
    rw [← ModuleInstance.mk_pullback_fst_comp (m₁ ▷ K) (m₂ ▷ K)]
    -- Step 2: convert both sides via mk_le_mk_iff_range to a range inequality
    -- in ModuleCat.
    rw [mk_le_mk_iff_range]
    -- Goal: LinearMap.range (F.map (pullback.fst (m₁▷K) (m₂▷K) ≫ (m₁▷K))).hom ≤
    --       LinearMap.range (F.map ((pullback.fst m₁ m₂ ≫ m₁) ▷ K)).hom
    -- Step 3: use fable51's helper on the LHS (F preserves the pullback-fst
    -- composition's range) and extend_inf'-style on the RHS.
    rw [Dynad.FGModuleMeet.range_F_pullbackFst_comp]
    -- Goal: range (F.map (m₁▷K)).hom ⊓ range (F.map (m₂▷K)).hom ≤
    --       range (F.map ((pfc m₁ m₂) ▷ K)).hom
    rw [F_map_whiskerRight, F_map_whiskerRight, F_map_whiskerRight]
    rw [ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerRight]
    rw [LinearMap.rTensor_range (Q := F.obj K) (g := (F.map m₁).hom),
        LinearMap.rTensor_range (Q := F.obj K) (g := (F.map m₂).hom),
        LinearMap.rTensor_range (Q := F.obj K) (g := (F.map (pullback.fst m₁ m₂ ≫ m₁)).hom)]
    -- Goal: (range (F m₁)).rTensor (F K) ⊓ (range (F m₂)).rTensor (F K) ≤
    --       (range (F (pfc m₁ m₂))).rTensor (F K)
    rw [Dynad.FGModuleMeet.range_F_pullbackFst_comp]
    -- Goal: (range (F m₁)).rTensor (F K) ⊓ (range (F m₂)).rTensor (F K) ≤
    --       (range (F m₁) ⊓ range (F m₂)).rTensor (F K)
    -- That's the RTensor-respects-meet direction we need.
    exact (ModuleInstance.range_rTensor_inf (LinearMap.range (F.map m₁).hom)
      (LinearMap.range (F.map m₂).hom)).ge

/-- `FGModuleCat 𝕜` is a `StrongFlatExtension` category: the three transported
clauses (`mono_whiskerRight'` as `DynadCategory`, `extend_injective_fg` as (I'),
`extend_inf_fg` as (S)) assemble into the instance. -/
noncomputable instance : StrongFlatExtension (FGModuleCat.{u} 𝕜) where
  extend_coprod _ := inferInstance
  extend_injective := by
    intro A B X K m₁ m₂ _ _ hK
    have := mono_whiskerRight' m₁ K ‹_›; have := mono_whiskerRight' m₂ K ‹_›
    exact extend_injective_fg m₁ m₂ hK
  extend_inf := by
    intro A B X K m₁ m₂ _ _ hK
    have := mono_whiskerRight' m₁ K ‹_›; have := mono_whiskerRight' m₂ K ‹_›
    haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
    have := mono_whiskerRight' (pullback.fst m₁ m₂ ≫ m₁) K inferInstance
    exact extend_inf_fg m₁ m₂ hK

/-! ## Bridge to orthogonality (for the Born fine-graining, (1))

An orthogonal direct sum of subspaces in a finite-dim inner-product space `X`
is a coproduct in the `Size`-counting sense of `Prior.lean` (commit 732e399).
Product branches under Mathlib's `OrthonormalBasis.tensorProduct` are
orthogonal, and for a submodule `A ≤ X`, the image `A ⊗ K ≤ X ⊗ K` is the
span of the branches indexed by `A`'s basis vectors.

These are the lemmas (1)'s fine-graining argument will consume. Scope note:
these live over an `RCLike` scalar (ℝ or ℂ), not an arbitrary field, because
they use the inner-product structure. The `StrongFlatExtension` instance
above does not require this — it works for any field. -/

-- To-do: orthogonal-direct-sum-as-coproduct lemma; product-basis-of-A-⊗-K lemma.

end Dynad.OrthoBridge
