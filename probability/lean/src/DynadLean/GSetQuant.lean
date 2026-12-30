import DynadLean.Torsor

/-!
# Jaynes from the torsor: a `G`-set quantification forgets the action

A QUANTIFICATION of `G`-set conditionals is a value `q m` on monos `m : A ⟶ X`
of `G`-sets, invariant under isomorphism of arrows, and unchanged by extension
`K ◁ m` for every INHABITED context `K` — the tensor law of `UniversalNat`,
with "inhabited" read as `StrongFlatExtension` reads it (every inhabited `K`,
the torsor included).

THEOREM (`forget_action`): for `G` a group, `q m = q (trivial m)` — the value
depends only on the underlying injection of sets. Proof: extend by the torsor
`G`; Mathlib's `leftRegularTensorIso` says `G ⊗ X ≅ G ⊗ Xᵗʳⁱᵛ` naturally in `X`
(the map `(g, x) ↦ (g, g⁻¹ • x)`), so `G ◁ m ≅ G ◁ mᵗʳⁱᵛ` as arrows; apply the
tensor law on both sides. The torsor absorbs the action.

Consequence: the Burnside marks collapse to counting — Jaynes' indifference is
a THEOREM under the Strong law. Under the Pointed law (`FlatExtension`) the
torsor is not an admissible `K` (`torsor_not_pointed`), the argument does not
run, and the marks survive: there, indifference is a choice.

fable51, 2026-11-30, from the plan of 10:34.
-/

open CategoryTheory MonoidalCategory Limits Dynad

universe u

namespace Dynad.ActionInstance

section Monoid
variable {G : Type u} [Monoid G]

/-- A map of underlying sets is a map of trivial `G`-sets. -/
def trivialHom {A X : Type u} (f : A ⟶ X) : Action.trivial G A ⟶ Action.trivial G X where
  hom := f
  comm := fun _ => by
    change 𝟙 _ ≫ f = f ≫ 𝟙 _
    simp

lemma mono_trivialHom {A X : Type u} (f : A ⟶ X) (hf : Mono f) : Mono (trivialHom (G := G) f) :=
  (mono_iff _).mpr hf

lemma mono_whiskerLeft' (K : Action (Type u) G) {A X : Action (Type u) G} (m : A ⟶ X)
    (hm : Mono m) : Mono (K ◁ m) := by
  rw [mono_iff] at hm ⊢
  change Mono (K.V ◁ m.hom)
  rw [CategoryTheory.mono_iff_injective] at hm ⊢
  rintro ⟨k, a⟩ ⟨k', a'⟩ h
  simp only [whiskerLeft_apply, types_tensorObj_def, Prod.ext_iff] at h
  exact Prod.ext h.1 (hm h.2)

/-- A quantification of `G`-set conditionals: iso-invariant, and blind to
extension by any inhabited context. -/
structure GQuant (G : Type u) [Monoid G] (M : Type*) where
  q : ∀ {A X : Action (Type u) G} (m : A ⟶ X), Mono m → M
  iso : ∀ {A X A' X' : Action (Type u) G} (m : A ⟶ X) (m' : A' ⟶ X') (hm : Mono m)
    (hm' : Mono m') (eA : A ≅ A') (eX : X ≅ X'), eA.hom ≫ m' = m ≫ eX.hom → q m hm = q m' hm'
  tensor : ∀ {A X K : Action (Type u) G} (m : A ⟶ X) (hm : Mono m), Inhabited' K →
    q (K ◁ m) (mono_whiskerLeft' K m hm) = q m hm

end Monoid

section Group

variable {G : Type u} [Group G]

/-- `leftRegularTensorIso` is natural: the square with `G ◁ m` and `G ◁ mᵗʳⁱᵛ` commutes. -/
lemma leftRegularTensorIso_natural {A X : Action (Type u) G} (m : A ⟶ X) :
    (Action.leftRegularTensorIso G A).hom ≫ (Action.leftRegular G ◁ trivialHom m.hom) =
      (Action.leftRegular G ◁ m) ≫ (Action.leftRegularTensorIso G X).hom := by
  have hc : ∀ (g : G) (a : A.V), m.hom (A.ρ g⁻¹ a) = X.ρ g⁻¹ (m.hom a) := fun g a =>
    congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : _ → _)) (m.comm g⁻¹)) a
  ext ⟨g, a⟩
  simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.leftRegularTensorIso_hom_hom,
    trivialHom]
  exact Prod.ext rfl (hc g a)

/-- THE THEOREM: a quantification obeying the Strong tensor law forgets the action. -/
theorem GQuant.forget_action {M : Type*} (Q : GQuant G M) {A X : Action (Type u) G}
    (m : A ⟶ X) (hm : Mono m) :
    Q.q m hm = Q.q (trivialHom m.hom) (mono_trivialHom m.hom ((mono_iff m).mp hm)) := by
  have hG : Inhabited' (Action.leftRegular G) := torsor_inhabited' G
  rw [← Q.tensor m hm hG, ← Q.tensor (trivialHom m.hom) _ hG]
  exact Q.iso _ _ _ _ (Action.leftRegularTensorIso G A) (Action.leftRegularTensorIso G X)
    (leftRegularTensorIso_natural m)

end Group

end Dynad.ActionInstance
