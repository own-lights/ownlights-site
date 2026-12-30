import DynadLean.Level0
import Mathlib.Tactic

/-!
# Inhabited as "the unit is a retract" (freshness, made cheap)

The localization of `R(V)` at the inhabited objects needs them to form a
multiplicative set. With `Inhabited'` (epi onto the unit) that costs an axiom
(tensor of epis is epi). With `Pointed` (`𝟙` is a retract of `K`) it is a
theorem in any monoidal category: retracts are preserved by every functor.
`Pointed` implies `Inhabited'` (split epi ⇒ epi). The two part at `G`-sets:
nonempty vs. has a fixed point. fable51 with Adele, 2026-11-22.
-/

open CategoryTheory MonoidalCategory

namespace Dynad

variable {V : Type*} [Category V] [MonoidalCategory V]

-- `Pointed` itself now lives in `Level0.lean` (2026-11-27), where `FlatExtension` uses it.

theorem Pointed.unit : Pointed (𝟙_ V) := ⟨𝟙 _, 𝟙 _, by simp⟩

/-- Pointed objects are closed under `⊗` — no axiom, only the monoidal structure. -/
theorem Pointed.tensor {K K' : V} (h : Pointed K) (h' : Pointed K') : Pointed (K ⊗ K') := by
  obtain ⟨s, p, hs⟩ := h
  obtain ⟨s', p', hs'⟩ := h'
  refine ⟨(λ_ (𝟙_ V)).inv ≫ (s ⊗ₘ s'), (p ⊗ₘ p') ≫ (λ_ (𝟙_ V)).hom, ?_⟩
  rw [Category.assoc, ← Category.assoc (s ⊗ₘ s'), tensorHom_comp_tensorHom, hs, hs',
    id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- Pointed implies inhabited in the earlier sense: a split epi is an epi. -/
theorem Pointed.inhabited' {K : V} (h : Pointed K) : Inhabited' K := by
  obtain ⟨s, p, hs⟩ := h
  refine ⟨p, ⟨fun g g' hg => ?_⟩⟩
  have := congrArg (s ≫ ·) hg
  simpa [← Category.assoc, hs] using this

end Dynad

namespace Dynad

open Limits

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- (I′) is a theorem for pointed `K`: extension by `K` is injective on subobjects.
No pullbacks, no exactness — maps between monos over `X` are unique, and the
retraction `s ≫ p = 𝟙` supplies a map each way. -/
theorem Pointed.extend_injective {A B X K : V} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂]
    [Mono (m₁ ▷ K)] [Mono (m₂ ▷ K)] (hK : Pointed K)
    (h : Subobject.mk (m₁ ▷ K) = Subobject.mk (m₂ ▷ K)) : Subobject.mk m₁ = Subobject.mk m₂ := by
  obtain ⟨s, p, hs⟩ := hK
  -- one direction, packaged, then used twice
  have key : ∀ {A B : V} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂]
      [Mono (m₁ ▷ K)] [Mono (m₂ ▷ K)],
      Subobject.mk (m₁ ▷ K) ≤ Subobject.mk (m₂ ▷ K) → Subobject.mk m₁ ≤ Subobject.mk m₂ := by
    intro A B m₁ m₂ _ _ _ _ hle
    refine Subobject.mk_le_mk_of_comm
      ((ρ_ A).inv ≫ A ◁ s ≫ Subobject.ofMkLEMk _ _ hle ≫ B ◁ p ≫ (ρ_ B).hom) ?_
    simp only [Category.assoc]
    slice_lhs 5 6 => rw [← rightUnitor_naturality]
    slice_lhs 4 5 => rw [whisker_exchange]
    slice_lhs 3 4 => rw [Subobject.ofMkLEMk_comp]
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 3 4 => rw [← whiskerLeft_comp, hs, whiskerLeft_id]
    simp only [Category.id_comp, Category.comp_id]
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  exact le_antisymm (key m₁ m₂ h.le) (key m₂ m₁ h.ge)

end Dynad

namespace Dynad

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- Pulling back along the point recovers an extended subobject exactly: if
`t : T ⟶ X ⊗ 𝟙` lands in `A ⊗ K` after `X ◁ s`, then `t` lands in `A ⊗ 𝟙`.
(The converse is `A ◁ s`.) Hence `(X ◁ s)^* (m ▷ K) = m ▷ 𝟙 ≅ m`: a second proof
of (I′), and the statement that (S) can only fail away from global points. -/
theorem Pointed.factors_of_factors_point {A X K T : V} (m : A ⟶ X)
    (s : 𝟙_ V ⟶ K) (p : K ⟶ 𝟙_ V) (hs : s ≫ p = 𝟙 (𝟙_ V)) (t : T ⟶ X ⊗ 𝟙_ V)
    (h : ∃ u : T ⟶ A ⊗ K, u ≫ m ▷ K = t ≫ X ◁ s) :
    ∃ v : T ⟶ A ⊗ 𝟙_ V, v ≫ m ▷ 𝟙_ V = t := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u ≫ A ◁ p, ?_⟩
  have ht : t ≫ X ◁ s ≫ X ◁ p = t := by
    rw [← whiskerLeft_comp, hs, whiskerLeft_id, Category.comp_id]
  rw [Category.assoc, whisker_exchange, ← Category.assoc, hu, Category.assoc, ht]

end Dynad
