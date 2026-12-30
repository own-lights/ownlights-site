import DynadLean.Level0
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# ⊗-cancellation in `FGModuleCat 𝕜` — the finite-dimensional fact

The third face of the quantification desideratum, and the one that is NOT a
flatness law: `X ⊗ K ≅ Y ⊗ K` with `K ≠ 0` forces `X ≅ Y`. It FAILS in
`ModuleCat 𝕜`: with `K` of countable dimension, `𝕜 ⊗ K ≅ K ≅ 𝕜² ⊗ K` while
`𝕜 ≇ 𝕜²` — the three-point example (`1 × ℕ ≅ 2 × ℕ` in Set) in vector-space
clothing. Cardinal arithmetic is not cancellative; natural-number arithmetic
is. So the flatness package (`ModuleInstance.lean`) holds for ALL vector
spaces and this clause only for finite-dimensional ones: finiteness enters
the dynad exactly here, and nowhere in meaning.

Proof: `finrank (X ⊗ K) = finrank X · finrank K`, cancel the nonzero natural,
then `LinearEquiv.ofFinrankEq`.
-/

open CategoryTheory MonoidalCategory Module

universe u

namespace Dynad.FGModuleInstance

variable {𝕜 : Type u} [Field 𝕜]

/-- The finrank of a tensor object in `FGModuleCat` is the product. -/
lemma finrank_tensorObj (X K : FGModuleCat.{u} 𝕜) :
    finrank 𝕜 ((X ⊗ K : FGModuleCat.{u} 𝕜) : Type u) = finrank 𝕜 X * finrank 𝕜 K := by
  change finrank 𝕜 (TensorProduct 𝕜 X K) = _
  exact Module.finrank_tensorProduct

/-- ⊗-cancellation: extension by a nonzero finite-dimensional `K` reflects
isomorphism of objects. -/
theorem iso_of_tensor_iso {X Y K : FGModuleCat.{u} 𝕜} (hK : finrank 𝕜 K ≠ 0)
    (i : X ⊗ K ≅ Y ⊗ K) : Nonempty (X ≅ Y) := by
  have h : finrank 𝕜 ((X ⊗ K : FGModuleCat.{u} 𝕜) : Type u)
      = finrank 𝕜 ((Y ⊗ K : FGModuleCat.{u} 𝕜) : Type u) :=
    (FGModuleCat.isoToLinearEquiv i).finrank_eq
  rw [finrank_tensorObj, finrank_tensorObj] at h
  have hXY : finrank 𝕜 X = finrank 𝕜 Y :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hK) h
  exact ⟨(LinearEquiv.ofFinrankEq X Y hXY).toFGModuleCatIso⟩

/-- A nonzero vector in `K` gives `finrank K ≠ 0`. -/
lemma finrank_ne_zero_of_exists_ne_zero {K : FGModuleCat.{u} 𝕜} (hk : ∃ k : K, k ≠ 0) :
    finrank 𝕜 K ≠ 0 := by
  obtain ⟨k, hk⟩ := hk
  have : Nontrivial K := ⟨⟨k, 0, hk⟩⟩
  exact Module.finrank_pos.ne'

/-- Inhabited (`K ⟶ 𝟙` epic) forces `finrank K ≠ 0`: a zero `K` has only the
zero map to `𝕜`, and that is epic only if `𝟙 = 0` on `𝕜`. -/
lemma finrank_ne_zero_of_inhabited' {K : FGModuleCat.{u} 𝕜} (hK : Inhabited' K) :
    finrank 𝕜 K ≠ 0 := by
  obtain ⟨p, hp⟩ := hK
  intro h0
  have hsub : Subsingleton K := Module.finrank_zero_iff.mp h0
  have hp0 : p = 0 := by
    ext k
    rw [Subsingleton.elim k 0, map_zero]; rfl
  have : (𝟙 (𝟙_ (FGModuleCat.{u} 𝕜))) = 0 := by
    apply (cancel_epi p).mp
    rw [hp0, Limits.zero_comp, Limits.zero_comp]
  have h1 := congrArg (fun f : 𝟙_ (FGModuleCat.{u} 𝕜) ⟶ 𝟙_ _ => f.hom.hom (1 : 𝕜)) this
  simp at h1

end Dynad.FGModuleInstance
