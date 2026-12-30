import DynadLean.Level0
import DynadLean.Pointed
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
`Type u` is a Level 0 dynad category (Set is: it fails only
quantifiability, which is not a Level 0 clause).  Every `Subobject.mk`
equality is transported along `Types.subobjectEquivSet` to an equality
of `Set.range`.
-/

open CategoryTheory MonoidalCategory Limits Dynad

universe u

namespace Dynad.TypeInstance

attribute [local instance] subtype_val_mono

/-- The inverse direction is definitional: a set `s` goes to `Subobject.mk Subtype.val`. -/
lemma equivSet_symm_apply {X : Type u} (s : Set X) :
    (Types.subobjectEquivSet X).symm s = Subobject.mk (↾(Subtype.val : s → X)) := by
  rfl

lemma equivSet_symm_range {A X : Type u} (m : A ⟶ X) [Mono m] :
    (Types.subobjectEquivSet X).symm (Set.range m) = Subobject.mk m := by
  rw [equivSet_symm_apply]
  have hm : Function.Injective m := (CategoryTheory.mono_iff_injective m).mp ‹_›
  exact Subobject.mk_eq_mk_of_comm _ _ (Equiv.ofInjective m hm).toIso.symm (by
    ext x
    simp [types_comp_apply, Equiv.apply_ofInjective_symm])

/-- THE BRIDGE: `Subobject.mk m` as a set is the range of `m`. -/
lemma equivSet_mk {A X : Type u} (m : A ⟶ X) [Mono m] :
    Types.subobjectEquivSet X (Subobject.mk m) = Set.range m := by
  rw [← equivSet_symm_range m, OrderIso.apply_symm_apply]

lemma mk_eq_mk_iff_range {A B X : Type u} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂] :
    Subobject.mk m₁ = Subobject.mk m₂ ↔ Set.range m₁ = Set.range m₂ := by
  rw [← (Types.subobjectEquivSet X).injective.eq_iff, equivSet_mk, equivSet_mk]

lemma equivSet_inf {X : Type u} (s t : Subobject X) :
    Types.subobjectEquivSet X (s ⊓ t) = Types.subobjectEquivSet X s ∩ Types.subobjectEquivSet X t :=
  (Types.subobjectEquivSet X).map_inf s t

lemma range_whiskerRight {A X : Type u} (m : A ⟶ X) (K : Type u) :
    Set.range (m ▷ K) = Set.range m ×ˢ (Set.univ : Set K) := by
  ext ⟨x, k⟩
  simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, and_true, whiskerRight_apply,
    types_tensorObj_def, Prod.ext_iff]
  constructor
  · rintro ⟨⟨a, k'⟩, h1, h2⟩; exact ⟨a, h1⟩
  · rintro ⟨a, ha⟩; exact ⟨⟨a, k⟩, ha, rfl⟩

lemma mono_whiskerRight' {A X : Type u} (m : A ⟶ X) (K : Type u) (hm : Mono m) : Mono (m ▷ K) := by
  rw [CategoryTheory.mono_iff_injective] at hm ⊢
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  simp only [whiskerRight_apply, types_tensorObj_def, Prod.ext_iff] at h
  exact Prod.ext (hm h.1) h.2

lemma inhabited_nonempty {K : Type u} (h : Inhabited' K) : Nonempty K := by
  obtain ⟨p, hp⟩ := h
  rw [CategoryTheory.epi_iff_surjective] at hp
  obtain ⟨k, -⟩ := hp PUnit.unit
  exact ⟨k⟩

lemma range_pullbackFst_comp {A B X : Type u} (m₁ : A ⟶ X) (m₂ : B ⟶ X) :
    Set.range (pullback.fst m₁ m₂ ≫ m₁) = Set.range m₁ ∩ Set.range m₂ := by
  rw [types_comp, Set.range_comp, Types.range_pullbackFst, Set.image_preimage_eq_range_inter]

noncomputable instance : StrongFlatExtension (Type u) where
  mono_whiskerRight := mono_whiskerRight'
  extend_coprod _ := inferInstance
  extend_injective := by
    intro A B X K m₁ m₂ _ _ hK
    have := mono_whiskerRight' m₁ K ‹_›; have := mono_whiskerRight' m₂ K ‹_›
    intro h
    rw [mk_eq_mk_iff_range] at h ⊢
    rw [range_whiskerRight, range_whiskerRight] at h
    obtain ⟨k⟩ := inhabited_nonempty hK
    ext x
    constructor
    · intro hx
      have : (x, k) ∈ Set.range m₂ ×ˢ (Set.univ : Set K) := h ▸ ⟨hx, trivial⟩
      exact this.1
    · intro hx
      have : (x, k) ∈ Set.range m₁ ×ˢ (Set.univ : Set K) := h.symm ▸ ⟨hx, trivial⟩
      exact this.1
  extend_inf := by
    intro A B X K m₁ m₂ _ _ hK
    have := mono_whiskerRight' m₁ K ‹_›; have := mono_whiskerRight' m₂ K ‹_›
    have : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
    have := mono_whiskerRight' (pullback.fst m₁ m₂ ≫ m₁) K inferInstance
    apply (Types.subobjectEquivSet _).injective
    rw [equivSet_inf, equivSet_mk, equivSet_mk, equivSet_mk, range_whiskerRight,
      range_whiskerRight, range_whiskerRight, range_pullbackFst_comp, Set.prod_inter_prod,
      Set.univ_inter]

end Dynad.TypeInstance
