import DynadLean.Level0
import DynadLean.Pointed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.CategoryTheory.Subobject.FactorThru
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
`ModuleCat 𝕜` over a field is a Level 0 dynad category: the three flatness
clauses hold for ALL vector spaces (Hilb-as-Vect and fdHilb agree at Level 0;
2026-10-06 restructure: these are the quantification-side flatness laws, true
without finite dimension — ⊗-cancellation is the separate finite-dimensional
fact). Subobject equalities are transported along `ModuleCat.subobjectModule`
to equalities of `LinearMap.range`.
-/

open CategoryTheory MonoidalCategory Limits Dynad

universe u

namespace Dynad.ModuleInstance

variable {𝕜 : Type u} [Field 𝕜]

/-- THE BRIDGE: `Subobject.mk m` as a submodule is the range of `m`. -/
lemma equiv_mk {A X : ModuleCat.{u} 𝕜} (m : A ⟶ X) [Mono m] :
    ModuleCat.subobjectModule X (Subobject.mk m) = LinearMap.range m.hom := by
  show LinearMap.range (Subobject.mk m).arrow.hom = _
  have h := Subobject.underlyingIso_arrow m
  conv_rhs => rw [← h]
  rw [ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.mpr (ConcreteCategory.bijective_of_isIso (Subobject.underlyingIso m).inv).2

lemma mk_eq_mk_iff_range {A B X : ModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂] :
    Subobject.mk m₁ = Subobject.mk m₂ ↔ LinearMap.range m₁.hom = LinearMap.range m₂.hom := by
  rw [← (ModuleCat.subobjectModule X).injective.eq_iff, equiv_mk, equiv_mk]

/-- (M): over a field every module is flat, so `▷ K` preserves injections. -/
lemma mono_whiskerRight' {A X : ModuleCat.{u} 𝕜} (m : A ⟶ X) (K : ModuleCat.{u} 𝕜) (hm : Mono m) :
    Mono (m ▷ K) := by
  rw [ModuleCat.mono_iff_injective] at hm ⊢
  change Function.Injective (m ▷ K).hom
  rw [ModuleCat.hom_whiskerRight]
  have : Module.Flat 𝕜 K := Module.Flat.of_free
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := K) m.hom hm

/-- A pure tensor with a nonzero second factor vanishes only if the first does
(over a field; via flatness of the first factor's module and `c ↦ c • k`). -/
lemma eq_zero_of_tmul_eq_zero {M K : Type u} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup K] [Module 𝕜 K]
    {x : M} {k : K} (hk : k ≠ 0) (h : x ⊗ₜ[𝕜] k = 0) : x = 0 := by
  have : Module.Flat 𝕜 M := Module.Flat.of_free
  have hφ : Function.Injective (LinearMap.toSpanSingleton 𝕜 K k) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_toSpanSingleton 𝕜 hk]
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := M) _ hφ
  have h1 : (LinearMap.toSpanSingleton 𝕜 K k).lTensor M (x ⊗ₜ (1 : 𝕜)) = 0 := by
    rw [LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul]; exact h
  have h2 : x ⊗ₜ[𝕜] (1 : 𝕜) = 0 := hinj (by rw [h1, map_zero])
  have := congrArg (TensorProduct.rid 𝕜 M) h2
  simpa using this

/-- The heart of (I′): extension by a nonzero `K` is injective on submodules. -/
lemma submodule_eq_of_range_rTensor_eq {X K : Type u} [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup K] [Module 𝕜 K] (A B : Submodule 𝕜 X) (hK : ∃ k : K, k ≠ 0)
    (h : LinearMap.range (A.subtype.rTensor K) = LinearMap.range (B.subtype.rTensor K)) :
    A = B := by
  have : Module.Flat 𝕜 K := Module.Flat.of_free
  obtain ⟨k, hk⟩ := hK
  -- one direction, reused symmetrically
  have key : ∀ (A B : Submodule 𝕜 X),
      LinearMap.range (A.subtype.rTensor K) ≤ LinearMap.range (B.subtype.rTensor K) → A ≤ B := by
    intro A B hle a ha
    have hmem : a ⊗ₜ[𝕜] k ∈ LinearMap.range (B.subtype.rTensor K) :=
      hle ⟨(⟨a, ha⟩ : A) ⊗ₜ k, by rw [LinearMap.rTensor_tmul]; rfl⟩
    obtain ⟨y, hy⟩ := hmem
    have hex : Function.Exact (B.subtype.rTensor K) (B.mkQ.rTensor K) :=
      Module.Flat.rTensor_exact K (LinearMap.exact_subtype_mkQ B)
    have h0 : B.mkQ.rTensor K (a ⊗ₜ k) = 0 := by
      rw [← hy]; exact hex.apply_apply_eq_zero y
    rw [LinearMap.rTensor_tmul] at h0
    exact (Submodule.Quotient.mk_eq_zero B).mp (eq_zero_of_tmul_eq_zero hk h0)
  exact le_antisymm (key A B h.le) (key B A h.ge)

/-- Inhabited (`K ⟶ 𝟙` epic, i.e. onto `𝕜`) gives a nonzero vector: the preimage of `1`. -/
lemma exists_ne_zero_of_inhabited {K : ModuleCat.{u} 𝕜} (hK : Inhabited' K) : ∃ k : K, k ≠ 0 := by
  obtain ⟨p, hp⟩ := hK
  rw [ModuleCat.epi_iff_surjective] at hp
  obtain ⟨k, hk⟩ := hp (1 : 𝕜)
  refine ⟨k, fun h0 => ?_⟩
  rw [h0, map_zero] at hk
  exact zero_ne_one hk

/-- (I′) at the subobject level. -/
lemma extend_injective' {A B X K : ModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂]
    (hK : Inhabited' K) [Mono (m₁ ▷ K)] [Mono (m₂ ▷ K)]
    (h : Subobject.mk (m₁ ▷ K) = Subobject.mk (m₂ ▷ K)) : Subobject.mk m₁ = Subobject.mk m₂ := by
  rw [mk_eq_mk_iff_range] at h ⊢
  rw [ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerRight,
    LinearMap.rTensor_range (Q := K) (g := m₁.hom), LinearMap.rTensor_range (Q := K) (g := m₂.hom)] at h
  exact submodule_eq_of_range_rTensor_eq _ _ (exists_ne_zero_of_inhabited hK) h

/-- GENERAL (any category with pullbacks): the pullback of two monos represents their meet.
With this, clause (S) in ANY instance is exactly "`▷ K` preserves pullbacks of monos" —
flatness in the literal sense. -/
lemma mk_pullback_fst_comp {C : Type*} [Category C] [HasPullbacks C] {A B X : C}
    (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂] :
    haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
    Subobject.mk (pullback.fst m₁ m₂ ≫ m₁) = Subobject.mk m₁ ⊓ Subobject.mk m₂ := by
  haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
  apply le_antisymm
  · exact le_inf (Subobject.mk_le_mk_of_comm (pullback.fst m₁ m₂) rfl)
      (Subobject.mk_le_mk_of_comm (pullback.snd m₁ m₂) pullback.condition.symm)
  · have h₁ := Subobject.inf_arrow_factors_left (Subobject.mk m₁) (Subobject.mk m₂)
    have h₂ := Subobject.inf_arrow_factors_right (Subobject.mk m₁) (Subobject.mk m₂)
    refine Subobject.le_mk_of_comm (pullback.lift
      (Subobject.factorThru _ _ h₁ ≫ (Subobject.underlyingIso m₁).hom)
      (Subobject.factorThru _ _ h₂ ≫ (Subobject.underlyingIso m₂).hom) ?_) ?_
    · rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow,
        Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]
    · rw [← Category.assoc, pullback.lift_fst, Category.assoc,
        Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]

/-- The heart of (S): over a field, `⊗ K` preserves intersections of submodules. -/
lemma range_rTensor_inf {X K : Type u} [AddCommGroup X] [Module 𝕜 X] [AddCommGroup K] [Module 𝕜 K]
    (A B : Submodule 𝕜 X) :
    LinearMap.range ((A ⊓ B).subtype.rTensor K) =
      LinearMap.range (A.subtype.rTensor K) ⊓ LinearMap.range (B.subtype.rTensor K) := by
  have : Module.Flat 𝕜 K := Module.Flat.of_free
  apply le_antisymm
  · refine le_inf ?_ ?_
    · rw [← Submodule.subtype_comp_inclusion _ _ (inf_le_left : A ⊓ B ≤ A), LinearMap.rTensor_comp]
      exact LinearMap.range_comp_le_range _ _
    · rw [← Submodule.subtype_comp_inclusion _ _ (inf_le_right : A ⊓ B ≤ B), LinearMap.rTensor_comp]
      exact LinearMap.range_comp_le_range _ _
  · rintro z ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    -- z dies in (X/A) ⊗ K, because it comes from A ⊗ K
    have hz : (A.mkQ.rTensor K) z = 0 := by
      rw [← hu]
      exact (Module.Flat.rTensor_exact K (LinearMap.exact_subtype_mkQ A)).apply_apply_eq_zero u
    -- so w ∈ B ⊗ K dies under g = (B → X/A) ⊗ K
    set g : B →ₗ[𝕜] X ⧸ A := A.mkQ ∘ₗ B.subtype with hg
    have hgw : (g.rTensor K) w = 0 := by
      rw [hg, LinearMap.rTensor_comp, LinearMap.comp_apply, hw]; exact hz
    -- exactness of ker g → B → X/A, tensored with the flat K
    have hex := Module.Flat.rTensor_exact K (LinearMap.exact_subtype_ker_map g)
    obtain ⟨v, hv⟩ := (hex w).mp hgw
    -- ker g embeds into A ⊓ B
    let φ : LinearMap.ker g →ₗ[𝕜] (A ⊓ B : Submodule 𝕜 X) :=
      LinearMap.codRestrict (A ⊓ B) (B.subtype ∘ₗ (LinearMap.ker g).subtype) (fun x =>
        ⟨(Submodule.Quotient.mk_eq_zero A).mp (LinearMap.mem_ker.mp x.2), x.1.2⟩)
    have hφ : (A ⊓ B).subtype ∘ₗ φ = B.subtype ∘ₗ (LinearMap.ker g).subtype :=
      LinearMap.subtype_comp_codRestrict _ _ _
    refine ⟨φ.rTensor K v, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hφ, LinearMap.rTensor_comp,
      LinearMap.comp_apply, hv, hw]

/-- (S) at the subobject level. -/
lemma extend_inf' {A B X K : ModuleCat.{u} 𝕜} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂]
    [Mono (m₁ ▷ K)] [Mono (m₂ ▷ K)] [Mono (pullback.fst m₁ m₂ ≫ m₁)]
    [Mono ((pullback.fst m₁ m₂ ≫ m₁) ▷ K)] :
    Subobject.mk ((pullback.fst m₁ m₂ ≫ m₁) ▷ K) = Subobject.mk (m₁ ▷ K) ⊓ Subobject.mk (m₂ ▷ K) := by
  apply (ModuleCat.subobjectModule _).injective
  rw [OrderIso.map_inf, equiv_mk, equiv_mk, equiv_mk, ModuleCat.hom_whiskerRight,
    ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerRight,
    LinearMap.rTensor_range (Q := K) (g := (pullback.fst m₁ m₂ ≫ m₁).hom),
    LinearMap.rTensor_range (Q := K) (g := m₁.hom), LinearMap.rTensor_range (Q := K) (g := m₂.hom)]
  have hmeet : LinearMap.range (pullback.fst m₁ m₂ ≫ m₁).hom = LinearMap.range m₁.hom ⊓ LinearMap.range m₂.hom := by
    rw [← equiv_mk, ← equiv_mk, ← equiv_mk, ← OrderIso.map_inf, mk_pullback_fst_comp]
  rw [hmeet]
  exact range_rTensor_inf _ _

noncomputable instance : StrongFlatExtension (ModuleCat.{u} 𝕜) where
  mono_whiskerRight := mono_whiskerRight'
  extend_coprod _ := inferInstance
  extend_injective := by
    intro A B X K m₁ m₂ _ _ hK
    have := mono_whiskerRight' m₁ K ‹_›; have := mono_whiskerRight' m₂ K ‹_›
    exact extend_injective' m₁ m₂ hK
  extend_inf := by
    intro A B X K m₁ m₂ _ _ _
    have := mono_whiskerRight' m₁ K ‹_›; have := mono_whiskerRight' m₂ K ‹_›
    have : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
    have := mono_whiskerRight' (pullback.fst m₁ m₂ ≫ m₁) K inferInstance
    exact extend_inf' m₁ m₂

end Dynad.ModuleInstance
