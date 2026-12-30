import DynadLean.Level0
import DynadLean.Pointed
import DynadLean.Flat

/-!
# Fresh objects: extension as a lattice embedding

**The definition (Adele with fable51, 2026-11-24).** `K` is *fresh* when, for every
`X`, extension `A ↦ A ⊗ K` is a lattice embedding `Sub(X) → Sub(X ⊗ K)`: it is
well-defined on subobjects (M), injective (I′), and meet-preserving (S). One word
for the three clauses that `FlatExtensionOn V P` asks of every `K` with `P K`.

Why a per-object notion. The conjecture "(M) for all `K` ⇒ (S)" is FALSE, twice:
unrestricted, in injection-preserving Set-endofunctors under reverse composition
with `K = T` (`T(X) = X ⊔ {∗}`, `T(∅) = ∅`), where (S) fails at the empty meet
and `T` is not inhabited; and for POINTED `K`, in mono-preserving endofunctors
of `Ab` with `K = Id ⊕ (−)/tors`, which forgets torsion
(`K(A) ∩ K(B) = (A∩B) ⊕ ℤ ⊋ (A∩B) ⊕ 2ℤ = K(A∩B)` on `ℤ ⊕ ℤ/2`). So (S) is
independent of Level 0 + pointed, and freshness is a property some objects have
and some lack. Quantifiable = fresh pointed; `FlatExtension` = every pointed
object is fresh (`Fresh.of_flatExtension`, `FlatExtension.of_fresh`). A
`G`-torsor `T` is fresh and INHABITED (`T → 𝟙` is surjective, so an epi) but not
POINTED (no global element `𝟙 → T`; `Pointed.lean`'s header names `G`-sets as
where the two part). BOTH READINGS ARE KEPT (2026-11-28): under
`StrongFlatExtension` (= the `FlatExtension` of 2026-09-05 … 11-26, every
inhabited `K` governed) the torsor is covered, extending by it gauge-fixes every
Burnside mark but counting, and Jaynes' indifference is a THEOREM
(`Fresh.of_strongFlatExtension` for the freshness; the collapse itself is
`GQuant.forget_action` in `GSetQuant.lean`, 2026-11-30: a quantification obeying
the inhabited-tensor law takes the same value on `m` and on its underlying
injection, because `G ◁ m ≅ G ◁ mᵗʳⁱᵛ` via `Action.leftRegularTensorIso`); under
`FlatExtension` (= pointed, the default since 2026-11-27) the torsor is not
governed (`torsor_not_pointed`, `Torsor.lean`), the argument does not run, the
Burnside ring survives, and indifference is a point of `C(R)` one may pick. The
freshness of the torsor itself (a fact about `G`-sets) is the same under both. (Erratum 2026-11-26: an earlier version of
this paragraph said "not inhabited"; fable51's errata sheet has the entry.)
Pointedness buys (I′) for free (`Fresh.of_pointed`), and the unit is fresh
(`Fresh.unit`).

Receipt for the `Ab` example: fable51 `home/tools/ab_fresh_receipt.py`.
-/

open CategoryTheory MonoidalCategory Limits

universe v u

namespace Dynad

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasPullbacks V]

/-- `K` is fresh: extension by `K` is a lattice embedding on subobjects, for every
base `X`. (M) monos go to monos, (I′) injective, (S) meets preserved. -/
structure Fresh (K : V) : Prop where
  /-- (M)_K: `m` mono ⇒ `m ▷ K` mono. -/
  mono_whiskerRight : ∀ {A X : V} (m : A ⟶ X), Mono m → Mono (m ▷ K)
  /-- (I′)_K: extension by `K` is injective on subobjects. -/
  extend_injective :
    ∀ {A B X : V} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂],
      haveI := mono_whiskerRight m₁ ‹_›; haveI := mono_whiskerRight m₂ ‹_›;
      Subobject.mk (m₁ ▷ K) = Subobject.mk (m₂ ▷ K) → Subobject.mk m₁ = Subobject.mk m₂
  /-- (S)_K: extension by `K` preserves meets of subobjects. -/
  extend_inf :
    ∀ {A B X : V} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂],
      haveI := mono_whiskerRight m₁ ‹_›; haveI := mono_whiskerRight m₂ ‹_›;
      haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _;
      haveI := mono_whiskerRight (pullback.fst m₁ m₂ ≫ m₁) inferInstance;
      Subobject.mk ((pullback.fst m₁ m₂ ≫ m₁) ▷ K) =
        Subobject.mk (m₁ ▷ K) ⊓ Subobject.mk (m₂ ▷ K)
  /-- (C)_K: extension by `K` preserves binary coproducts — `K` does not merge or
  split exclusive alternatives (the ⊞-clause, 2026-12-29). -/
  extend_coprod : PreservesColimitsOfShape (Discrete WalkingPair) (tensorRight K)

/-- In a `FlatExtensionOn V P` category every `K` with `P K` is fresh. -/
theorem Fresh.of_flatExtensionOn {P : V → Prop} [FlatExtensionOn V P] {K : V} (hK : P K) :
    Fresh K where
  mono_whiskerRight m hm := DynadCategory.mono_whiskerRight m K hm
  extend_injective m₁ m₂ _ _ := FlatExtensionOn.extend_injective m₁ m₂ hK
  extend_inf m₁ m₂ _ _ := FlatExtensionOn.extend_inf m₁ m₂ hK
  extend_coprod := FlatExtensionOn.extend_coprod hK

/-- Conversely: Level 0 plus "every `P`-object is fresh" is `FlatExtensionOn V P`. -/
theorem FlatExtensionOn.of_fresh [DynadCategory V] {P : V → Prop}
    (h : ∀ K : V, P K → Fresh K) : FlatExtensionOn V P where
  extend_injective m₁ m₂ _ _ hK := (h _ hK).extend_injective m₁ m₂
  extend_inf m₁ m₂ _ _ hK := (h _ hK).extend_inf m₁ m₂
  extend_coprod hK := (h _ hK).extend_coprod

/-- In a `FlatExtension` category every pointed object is fresh. (Until 2026-11-27:
every inhabited object; that reading is `Fresh.of_strongFlatExtension`.) -/
theorem Fresh.of_flatExtension [FlatExtension V] {K : V} (hK : Pointed K) : Fresh K :=
  Fresh.of_flatExtensionOn hK

/-- In a `StrongFlatExtension` category every inhabited object — a `G`-torsor
included — is fresh: the reading under which Jaynes falls out. -/
theorem Fresh.of_strongFlatExtension [StrongFlatExtension V] {K : V} (hK : Inhabited' K) :
    Fresh K :=
  Fresh.of_flatExtensionOn hK

/-- Conversely: Level 0 plus "every pointed object is fresh" is `FlatExtension`. -/
theorem FlatExtension.of_fresh [DynadCategory V] (h : ∀ K : V, Pointed K → Fresh K) :
    FlatExtension V :=
  FlatExtensionOn.of_fresh h

/-- A pointed `K` with (M)_K, (S)_K and (C)_K is fresh: (I′) is `Pointed.extend_injective`. -/
theorem Fresh.of_pointed {K : V} (hK : Pointed K)
    (hM : ∀ {A X : V} (m : A ⟶ X), Mono m → Mono (m ▷ K))
    (hC : PreservesColimitsOfShape (Discrete WalkingPair) (tensorRight K))
    (hS : ∀ {A B X : V} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂],
      haveI := hM m₁ ‹_›; haveI := hM m₂ ‹_›;
      haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _;
      haveI := hM (pullback.fst m₁ m₂ ≫ m₁) inferInstance;
      Subobject.mk ((pullback.fst m₁ m₂ ≫ m₁) ▷ K) =
        Subobject.mk (m₁ ▷ K) ⊓ Subobject.mk (m₂ ▷ K)) : Fresh K where
  mono_whiskerRight := hM
  extend_injective m₁ m₂ _ _ := by
    haveI := hM m₁ ‹_›; haveI := hM m₂ ‹_›
    exact Pointed.extend_injective m₁ m₂ hK
  extend_inf m₁ m₂ _ _ := hS m₁ m₂
  extend_coprod := hC

/-- `m ▷ 𝟙` is `m` conjugated by the right unitor, hence mono with `m`. -/
theorem mono_whiskerRight_unit {A X : V} (m : A ⟶ X) [Mono m] : Mono (m ▷ 𝟙_ V) := by
  have : m ▷ 𝟙_ V = (ρ_ A).hom ≫ m ≫ (ρ_ X).inv := by
    rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [this]; infer_instance

/-- `− ▷ 𝟙` preserves every limit, being naturally isomorphic to the identity. -/
instance preservesLimit_tensorRight_unit {J : Type*} [Category J] (F : J ⥤ V) :
    PreservesLimit F (tensorRight (𝟙_ V)) :=
  preservesLimit_of_natIso F (rightUnitorNatIso V).symm

/-- The unit is fresh. (I′) from `Pointed.unit`; (S) because `− ▷ 𝟙` preserves pullbacks. -/
theorem Fresh.unit : Fresh (𝟙_ V) where
  mono_whiskerRight m hm := by haveI := hm; exact mono_whiskerRight_unit m
  extend_injective m₁ m₂ _ _ := by
    haveI := mono_whiskerRight_unit m₁; haveI := mono_whiskerRight_unit m₂
    exact Pointed.extend_injective m₁ m₂ Pointed.unit
  extend_inf m₁ m₂ _ _ := by
    haveI := mono_whiskerRight_unit m₁; haveI := mono_whiskerRight_unit m₂
    haveI : Mono ((tensorRight (𝟙_ V)).map m₁) := mono_whiskerRight_unit m₁
    haveI : Mono ((tensorRight (𝟙_ V)).map m₂) := mono_whiskerRight_unit m₂
    exact mk_map_inf (tensorRight (𝟙_ V)) m₁ m₂
  extend_coprod := preservesColimitsOfShape_of_natIso (rightUnitorNatIso V).symm

end Dynad
