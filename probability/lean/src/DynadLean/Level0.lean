import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Dynad categories: Level 0 (meaning) and the flat-extension package (quantification)

**Level 0 — meaning.** A monoidal category with pullbacks of monos, plus one
clause, (M): `m` mono ⇒ `m ▷ K` mono. `Sub` is the hyperdoctrine of entailment,
conditioning is substitution (pullback); `⊗` enters only as SENTENCE-FORMATION —
(M) says "A, together with a K" is a sentence about `X ⊗ K`. No laws about what
extension DOES. Every topos, every regular category with `×`, Set, Hilb: Level 0.
In a cartesian category (M) is free (`A × K → X × K` is the pullback of `A → X`
along the projection); it is an axiom only where there is no projection (Hilb).

**Flat extension — the quantification side.** The laws that used to sit at
Level 0 are really the necessary conditions of ONE desideratum — *Q is a
function of meaning and invariant under context: Q(A⊗K ⊆ X⊗K) = Q(A ⊆ X) for
every pointed K* (`𝟙` a retract of `K`). (I′) extension injective on `Sub`: invariance
cannot be contradicted at the subobject level. (S) extension preserves meets:
invariance is compatible with conditioning; the chain rule survives extension.
Together with ⊗-cancellation on objects (not here — it is finite-dimensional,
see `FGModuleCat`) these say: for every pointed K, `−⊗K : V/X → V/(X⊗K)` is
faithful, meet-preserving and cancellative on slices. "Flat", literally: (S)
with `mk_pullback_fst_comp` is "`▷ K` preserves pullbacks of monos".

**Inhabited → Pointed (2026-11-27, Adele's direction: "don't force things into ℚ;
quantification should do that when things are sufficiently set-like").** The laws
were stated for `Inhabited'` K (`K ⟶ 𝟙` epic) from 2026-09-05 to 2026-11-26. The
rig side of the same laws is localization of `R(V)` at the classes `[K]`, and
localizing at a class that is not cancellable destroys structure the ontology
has: on `G`-sets, `K = G` is epi-inhabited with `t(t−2) = 0` in the Burnside
ring, so inverting it forces `t = 2` and the prior is uniform (Jaynes forced; found
2026-11-09); on Łukasiewicz fuzzy sets a degree-½ point is epi-inhabited and
nilpotent, so inverting it gives the ZERO rig (found 2026-11-27). With `Pointed`
only objects with a global point are inverted: those classes are cancellable
(`Pointed.extend_injective` is (I′) as a theorem, no class needed), the Burnside
ring survives (the marks are a space of points, not a forced number), and on fuzzy
sets the nilpotent part survives (vagueness as order of an infinitesimal). `Pointed`
implies `Inhabited'`, so every instance below still holds with the weaker demand;
what changes is what the theory FORCES: a `G`-torsor is inhabited but not pointed,
so `FlatExtension` no longer says it is fresh, and Jaynes' indifference is no longer
a theorem of the package but a choice of point in `C(R)`. Receipts:
fable51 home/tools/vague_rig_localize.py; dynad-levels page; ledger 2026-11-09.
(I′) is now derivable from `Pointed.extend_injective` and (M); the field is kept
so instances stay as they were.

Source: Adele/fable51, restructure of 2026-10-06 (supersedes "FINAL LEVEL 0" of
2026-09-05, whose three clauses were (M), (I′), (S)). Stated on representatives
(`Subobject.mk` of a whiskered mono) so no functor `Sub(X) ⥤ Sub(X ⊗ K)` has to
be constructed first.
-/

open CategoryTheory MonoidalCategory Limits

universe v u

namespace Dynad

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- `K` is inhabited when it maps epically onto the unit. (Kept for the record and
for `Pointed.inhabited'`; since 2026-11-27 the quantification laws are stated for
`Pointed` objects instead — see the module docstring.) -/
def Inhabited' (K : V) : Prop := ∃ p : K ⟶ 𝟙_ V, Epi p

/-- `K` is pointed when the unit is a retract of it: the meaner can pick a value.
Moved here from `Pointed.lean` on 2026-11-27 so that `FlatExtension` can use it. -/
def Pointed (K : V) : Prop := ∃ (s : 𝟙_ V ⟶ K) (p : K ⟶ 𝟙_ V), s ≫ p = 𝟙 (𝟙_ V)

/-- Level 0 dynad category: meaning only. Pullbacks (hence `Sub` as a
hyperdoctrine, conditioning as substitution) and (M), the one clause that
makes `A ⊗ K` a sentence. Symmetry is assumed through `SymmetricCategory` by
users who need it. -/
class DynadCategory (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasPullbacks V] :
    Prop where
  /-- (M) extension preserves monos, so `m ▷ K` represents a subobject of `X ⊗ K`. -/
  mono_whiskerRight : ∀ {A X : V} (m : A ⟶ X) (K : V), Mono m → Mono (m ▷ K)

/-- The flat-extension package, parametrized by WHICH frames `K` it governs: for
every `K` with `P K`, extension by `K` is injective (I′) and meet-preserving (S) on
`Sub`. Not part of meaning; the necessary conditions for a context-invariant "how
much". The two settings of the dial (2026-11-28, Adele: she liked that the torsor
result fell out, so both are kept as theorems rather than one chosen):

* `FlatExtension V := FlatExtensionOn V Pointed` — the honest rig: the Burnside
  marks and the nilpotent (vague) part survive localization; a `G`-torsor is not
  governed, so indifference across a symmetry the meaner cannot break is a CHOICE
  of point in `C(R)`.
* `StrongFlatExtension V := FlatExtensionOn V Inhabited'` — the ℚ-forcing stage:
  the torsor IS governed, so on `G`-sets `t(t−2) = 0` with `t` invertible gives
  `t = 2` and Jaynes' indifference is a THEOREM (2026-11-09); on Łukasiewicz fuzzy
  sets a degree-½ point is governed and nilpotent, and the localization is the
  zero rig (2026-11-27) — "no quantification respects vague frames".

`Strong` implies the pointed version (`FlatExtensionOn.of_imp`). Every instance
in this repo (`Type`, `ModuleCat`, `FGModuleCat`) is `Strong`, since in those
categories the two predicates coincide on the objects that matter. -/
class FlatExtensionOn (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasPullbacks V]
    (P : V → Prop) extends DynadCategory V : Prop where
  /-- (I') extension by a `K` with `P K` is injective on subobjects. -/
  extend_injective :
    ∀ {A B X K : V} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂], P K →
      haveI := mono_whiskerRight m₁ K ‹_›; haveI := mono_whiskerRight m₂ K ‹_›;
      Subobject.mk (m₁ ▷ K) = Subobject.mk (m₂ ▷ K) → Subobject.mk m₁ = Subobject.mk m₂
  /-- (S) extension by a `K` with `P K` preserves meets of subobjects. -/
  extend_inf :
    ∀ {A B X K : V} (m₁ : A ⟶ X) (m₂ : B ⟶ X) [Mono m₁] [Mono m₂], P K →
      haveI := mono_whiskerRight m₁ K ‹_›; haveI := mono_whiskerRight m₂ K ‹_›;
      haveI : Mono (pullback.fst m₁ m₂ ≫ m₁) := mono_comp _ _;
      haveI := mono_whiskerRight (pullback.fst m₁ m₂ ≫ m₁) K inferInstance;
      Subobject.mk ((pullback.fst m₁ m₂ ≫ m₁) ▷ K) =
        Subobject.mk (m₁ ▷ K) ⊓ Subobject.mk (m₂ ▷ K)
  /-- (C) extension by a `K` with `P K` preserves binary coproducts: a fresh frame
  does not merge or split exclusive alternatives. The ⊞-clause of freshness
  (Adele with fable51, 2026-12-29): the fragment of distributivity the rig
  theorem needs, placed inside the definition rather than beside it. -/
  extend_coprod : ∀ {K : V}, P K → PreservesColimitsOfShape (Discrete WalkingPair) (tensorRight K)

/-- Weakening the governed class: if `Q K → P K` then the `P`-package gives the
`Q`-package. -/
theorem FlatExtensionOn.of_imp {P Q : V → Prop} [HasPullbacks V] [FlatExtensionOn V P]
    (h : ∀ K, Q K → P K) : FlatExtensionOn V Q where
  extend_injective m₁ m₂ _ _ hK := FlatExtensionOn.extend_injective m₁ m₂ (h _ hK)
  extend_inf m₁ m₂ _ _ hK := FlatExtensionOn.extend_inf m₁ m₂ (h _ hK)
  extend_coprod hK := FlatExtensionOn.extend_coprod (h _ hK)

/-- The pointed package (the default `FlatExtension` since 2026-11-27). -/
abbrev FlatExtension (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasPullbacks V] :
    Prop := FlatExtensionOn V Pointed

/-- The inhabited package (the `FlatExtension` of 2026-09-05 … 11-26): ℚ-forcing. -/
abbrev StrongFlatExtension (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [HasPullbacks V] : Prop := FlatExtensionOn V Inhabited'

/-- A pointed object is inhabited: the section's retraction is a split epi. -/
theorem Pointed.inhabited'_of_level0 {K : V} (hK : Pointed K) : Inhabited' K := by
  obtain ⟨s, p, hsp⟩ := hK
  exact ⟨p, ⟨fun g h hgh => by
    have := congrArg (fun f => s ≫ f) hgh
    simpa [← Category.assoc, hsp] using this⟩⟩

/-- `Strong` implies the pointed package. -/
instance (priority := 100) FlatExtension.ofStrong [HasPullbacks V] [StrongFlatExtension V] :
    FlatExtension V :=
  FlatExtensionOn.of_imp fun _ hK => hK.inhabited'_of_level0

end Dynad
