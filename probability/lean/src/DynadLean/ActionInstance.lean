import DynadLean.TypeInstance
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
`Action (Type u) G` — `G`-sets — is a `StrongFlatExtension` category: every
inhabited `G`-set `K` is governed, the `G`-torsor included. This is the setting
where the Burnside collapse `t(t−2) = 0 ⇒ t = 2` and Jaynes' indifference are
supposed to become theorems rather than docstrings (2026-11-29 plan).

Method: everything is transported along `Action.forget`, which is faithful
(reflects monos) and preserves limits (preserves monos and pullbacks). A
subobject of a `G`-set is determined by the range of its underlying map, because
an inclusion of ranges lifts to an equivariant map (`mk_le_mk_iff_range`).
-/

open CategoryTheory MonoidalCategory Limits Dynad

universe u

namespace Dynad.ActionInstance

variable {G : Type u} [Monoid G]

/-- A general fact: the meet of two subobjects is represented by the pullback. -/
theorem _root_.CategoryTheory.Subobject.mk_pullbackFst_comp_eq_inf
    {C : Type*} [Category C] [HasPullbacks C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X)
    [Mono f] [Mono g] :
    haveI : Mono (pullback.fst f g ≫ f) := mono_comp _ _
    Subobject.mk (pullback.fst f g ≫ f) = Subobject.mk f ⊓ Subobject.mk g := by
  have : Mono (pullback.fst f g ≫ f) := mono_comp _ _
  apply le_antisymm
  · apply le_inf
    · exact Subobject.mk_le_mk_of_comm (pullback.fst f g) rfl
    · exact Subobject.mk_le_mk_of_comm (pullback.snd f g) pullback.condition.symm
  · set s := Subobject.mk f ⊓ Subobject.mk g
    have h₁ : s ≤ Subobject.mk f := inf_le_left
    have h₂ : s ≤ Subobject.mk g := inf_le_right
    refine Subobject.le_mk_of_comm
      (pullback.lift (Subobject.ofLEMk s f h₁) (Subobject.ofLEMk s g h₂) (by simp)) ?_
    rw [← Category.assoc, pullback.lift_fst, Subobject.ofLEMk_comp]

lemma mono_iff {A X : Action (Type u) G} (m : A ⟶ X) : Mono m ↔ Mono m.hom := by
  constructor
  · intro h; exact (Action.forget (Type u) G).map_mono m
  · intro h; exact (Action.forget (Type u) G).mono_of_mono_map h

lemma mk_le_mk_iff_range {A B X : Action (Type u) G} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] :
    Subobject.mk m₁ ≤ Subobject.mk m₂ ↔ Set.range m₁.hom ⊆ Set.range m₂.hom := by
  constructor
  · intro h
    have hc : (Subobject.ofMkLEMk m₁ m₂ h).hom ≫ m₂.hom = m₁.hom := by
      rw [← Action.comp_hom, Subobject.ofMkLEMk_comp]
    rw [← hc, types_comp, Set.range_comp]
    exact Set.image_subset_range _ _
  · intro h
    haveI hm₁ : Mono m₁.hom := (mono_iff m₁).mp ‹_›
    haveI hm₂ : Mono m₂.hom := (mono_iff m₂).mp ‹_›
    -- the inclusion of ranges is an inequality of subobjects in Type, whence a map k
    have hle : Subobject.mk m₁.hom ≤ Subobject.mk m₂.hom := by
      rw [← (Types.subobjectEquivSet X.V).le_iff_le, TypeInstance.equivSet_mk,
        TypeInstance.equivSet_mk]
      exact h
    let k : A.V ⟶ B.V := Subobject.ofMkLEMk m₁.hom m₂.hom hle
    have hk' : k ≫ m₂.hom = m₁.hom := Subobject.ofMkLEMk_comp hle
    refine Subobject.mk_le_mk_of_comm ⟨k, fun g => ?_⟩ (by ext; simp [hk'])
    -- equivariance of k, by cancelling the mono m₂.hom
    rw [← cancel_mono m₂.hom, Category.assoc, hk', Category.assoc, m₂.comm, ← Category.assoc,
      hk', m₁.comm]

lemma mk_eq_mk_iff_range {A B X : Action (Type u) G} (m₁ : A ⟶ X) (m₂ : B ⟶ X)
    [Mono m₁] [Mono m₂] :
    Subobject.mk m₁ = Subobject.mk m₂ ↔ Set.range m₁.hom = Set.range m₂.hom := by
  rw [le_antisymm_iff, Set.Subset.antisymm_iff, mk_le_mk_iff_range, mk_le_mk_iff_range]

lemma inhabited_nonempty {K : Action (Type u) G} (h : Inhabited' K) : Nonempty K.V := by
  obtain ⟨p, hp⟩ := h
  -- forget preserves colimits, hence epis; an epi in Type is surjective
  have hp' : Epi ((Action.forget (Type u) G).map p) := (Action.forget (Type u) G).map_epi p
  rw [CategoryTheory.epi_iff_surjective] at hp'
  have hu : Nonempty ((𝟙_ (Action (Type u) G)).V) := by
    rw [Action.tensorUnit_V]; exact ⟨PUnit.unit⟩
  obtain ⟨u⟩ := hu
  obtain ⟨k, -⟩ := hp' u
  exact ⟨k⟩

lemma range_pullbackFst_comp {A B X : Action (Type u) G} (m₁ : A ⟶ X) (m₂ : B ⟶ X) :
    Set.range (pullback.fst m₁ m₂ ≫ m₁).hom = Set.range m₁.hom ∩ Set.range m₂.hom := by
  have h := PreservesPullback.iso_hom_fst (Action.forget (Type u) G) m₁ m₂
  set F := Action.forget (Type u) G with hF
  have e : F.map (pullback.fst m₁ m₂ ≫ m₁) =
      (PreservesPullback.iso F m₁ m₂).hom ≫
        (pullback.fst (F.map m₁) (F.map m₂) ≫ F.map m₁) := by
    rw [← Category.assoc, h, Functor.map_comp]
  have e' : (pullback.fst m₁ m₂ ≫ m₁).hom =
      (PreservesPullback.iso F m₁ m₂).hom ≫ (pullback.fst m₁.hom m₂.hom ≫ m₁.hom) := e
  rw [e', types_comp, Set.range_comp, ← TypeInstance.range_pullbackFst_comp]
  have hs : Function.Surjective ((PreservesPullback.iso F m₁ m₂).hom) :=
    (CategoryTheory.epi_iff_surjective _).mp inferInstance
  rw [hs.range_eq, Set.image_univ]

lemma mono_whiskerRight' {A X : Action (Type u) G} (m : A ⟶ X) (K : Action (Type u) G)
    (hm : Mono m) : Mono (m ▷ K) := by
  rw [mono_iff] at hm ⊢
  exact TypeInstance.mono_whiskerRight' m.hom K.V hm

instance : DynadCategory (Action (Type u) G) where
  mono_whiskerRight := mono_whiskerRight'

noncomputable instance : StrongFlatExtension (Action (Type u) G) where
  mono_whiskerRight := mono_whiskerRight'
  extend_coprod {K} _ := by
    -- through the forgetful functor: it preserves and reflects binary coproducts,
    -- and `(− ⊗ K) ⋙ forget = forget ⋙ (− × K.V)` on the nose.
    haveI : PreservesColimitsOfShape (Discrete WalkingPair)
        (tensorRight K ⋙ Action.forget (Type u) G) :=
      preservesColimitsOfShape_of_natIso
        (F := Action.forget (Type u) G ⋙ tensorRight K.V) (Iso.refl _)
    exact preservesColimitsOfShape_of_reflects_of_preserves (tensorRight K) (Action.forget (Type u) G)
  extend_injective := by
    intro A B X K m₁ m₂ _ _ hK
    have := DynadCategory.mono_whiskerRight m₁ K ‹_›
    have := DynadCategory.mono_whiskerRight m₂ K ‹_›
    intro h
    rw [mk_eq_mk_iff_range] at h ⊢
    change Set.range (m₁.hom ▷ K.V) = Set.range (m₂.hom ▷ K.V) at h
    rw [TypeInstance.range_whiskerRight, TypeInstance.range_whiskerRight] at h
    obtain ⟨k⟩ := inhabited_nonempty hK
    ext x
    constructor
    · intro hx
      have : (x, k) ∈ Set.range m₂.hom ×ˢ (Set.univ : Set K.V) := h ▸ ⟨hx, trivial⟩
      exact this.1
    · intro hx
      have : (x, k) ∈ Set.range m₁.hom ×ˢ (Set.univ : Set K.V) := h.symm ▸ ⟨hx, trivial⟩
      exact this.1
  extend_inf := by
    intro A B X K m₁ m₂ _ _ hK
    have h₁ := DynadCategory.mono_whiskerRight m₁ K ‹_›
    have h₂ := DynadCategory.mono_whiskerRight m₂ K ‹_›
    have : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _
    have := DynadCategory.mono_whiskerRight (pullback.fst m₁ m₂ ≫ m₁) K inferInstance
    rw [← Subobject.mk_pullbackFst_comp_eq_inf, mk_eq_mk_iff_range]
    rw [range_pullbackFst_comp]
    change Set.range ((pullback.fst m₁ m₂ ≫ m₁).hom ▷ K.V) =
      Set.range (m₁.hom ▷ K.V) ∩ Set.range (m₂.hom ▷ K.V)
    rw [TypeInstance.range_whiskerRight, TypeInstance.range_whiskerRight,
      TypeInstance.range_whiskerRight, range_pullbackFst_comp, Set.prod_inter_prod,
      Set.univ_inter]

end Dynad.ActionInstance
