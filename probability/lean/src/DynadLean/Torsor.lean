import DynadLean.ActionInstance
import DynadLean.Fresh

/-!
The `G`-torsor — `G` acting on itself by left multiplication — is INHABITED (it
has a point, so the unique map to the unit is epi) but NOT POINTED for any
nontrivial `G` (a point of a `G`-set is a fixed point, and a torsor has none).

So the torsor is exactly where the two settings of the dial part:
`StrongFlatExtension` governs it (`torsor_fresh`); `FlatExtension` does not say.
This is the Lean form of the paragraph in `Fresh.lean`.
-/

open CategoryTheory MonoidalCategory Limits Dynad

universe u

namespace Dynad.ActionInstance

section Monoid
variable {G : Type u} [Monoid G]

/-- Elements of the unit `G`-set are all equal. -/
lemma unit_subsingleton (a b : (𝟙_ (Action (Type u) G)).V) : a = b := by
  revert a b
  rw [Action.tensorUnit_V]
  intro a b
  rfl

/-- The map to the unit. -/
def toUnit (K : Action (Type u) G) : K ⟶ 𝟙_ (Action (Type u) G) where
  hom := TypeCat.ofHom (fun _ => (PUnit.unit : (𝟙_ (Action (Type u) G)).V))
  comm := fun _ => rfl

/-- A `G`-set with an element is inhabited in the dynad sense. -/
lemma inhabited'_of_nonempty {K : Action (Type u) G} (h : Nonempty K.V) : Inhabited' K := by
  refine ⟨toUnit K, ?_⟩
  apply (Action.forget (Type u) G).epi_of_epi_map (f := toUnit K)
  rw [CategoryTheory.epi_iff_surjective]
  intro u
  obtain ⟨k⟩ := h
  exact ⟨k, unit_subsingleton (G := G) _ _⟩

/-- A pointed `G`-set has a fixed point. -/
lemma exists_fixed_of_pointed {K : Action (Type u) G} (h : Pointed K) :
    ∃ k : K.V, ∀ g : G, K.ρ g k = k := by
  obtain ⟨s, p, -⟩ := h
  have hu : Nonempty ((𝟙_ (Action (Type u) G)).V) := by
    rw [Action.tensorUnit_V]; exact ⟨PUnit.unit⟩
  obtain ⟨u⟩ := hu
  refine ⟨s.hom u, fun g => ?_⟩
  have := congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : _ → _)) (s.comm g)) u
  simp only [types_comp_apply] at this
  rw [← this, unit_subsingleton ((𝟙_ (Action (Type u) G)).ρ g u) u]

/-- Conversely, a fixed point makes a `G`-set pointed. -/
lemma pointed_of_fixed {K : Action (Type u) G} (k : K.V) (hk : ∀ g : G, K.ρ g k = k) :
    Pointed K := by
  refine ⟨⟨TypeCat.ofHom (fun _ => k), fun g => ?_⟩, toUnit K, ?_⟩
  · ext u; exact (hk g).symm
  · ext u; exact unit_subsingleton _ _

end Monoid

section Torsor

variable (G : Type u) [Group G]

theorem torsor_inhabited' : Inhabited' (Action.ofMulAction G G) :=
  inhabited'_of_nonempty ⟨(1 : G)⟩

theorem torsor_not_pointed [Nontrivial G] : ¬ Pointed (Action.ofMulAction G G) := by
  intro h
  obtain ⟨k, hk⟩ := exists_fixed_of_pointed h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  apply hg
  let k' : G := k
  have hk' : g * k' = k' := hk g
  exact mul_eq_right.mp hk'

/-- The torsor is fresh — under the Strong reading, by the axiom. -/
theorem torsor_fresh : Fresh (Action.ofMulAction G G) :=
  Fresh.of_strongFlatExtension (torsor_inhabited' G)

end Torsor

end Dynad.ActionInstance
