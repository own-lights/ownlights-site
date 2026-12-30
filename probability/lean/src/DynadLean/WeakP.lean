import DynadLean.Prior
import DynadLean.Gauge
import Mathlib.Data.ENat.Basic

/-!
# Weak `P`: quantification without a valued `⊤` (§2.4 at `P ∌ ⊤`)

Every instance so far sets `P` — the class of objects a quantification may
divide by — to all inhabited objects, so `⊤` is a unit and `Q(A|⊤)` is a
number. The no-`⊤` ontologies (improper priors, Haar on a non-compact group,
the inflation measure, big-world anthropics, timeless QM) have objects of
infinite size; a rig map to `ℚ` would kill them. The dial was always in the
definition: take `P` smaller.

Here sizes land in `ℕ∞`, `P := {X | size X ≠ ⊤}` (⊗-closed, contains `I`,
automatically downward-closed — ash, 2026-12-15: "⊗-closed + contains I is
enough"), and the prior is defined, and its four laws hold, exactly on `P`.
`UniversalNat`'s theorem already had finite denominators; the `⊤`-assumption
lived only in `Prior.lean`'s `Size : V → ℕ`, so the weakening is this file
and nothing upstream. `Q(A|⊤)` is simply not a question the quantification
answers; what survives globally are ratios at a unit — ash's gauge
(`Gauge.lean`), which on a no-`⊤` ontology is not a decoration on the
quantification but the quantification. The `ℝ≥0∞` (Lebesgue) case is a
separate extension by base change along `ℕ∞ → ℝ≥0∞`. fable51, 2026-12-15,
at Adele's ask, the definition agreed with ash.
-/

open CategoryTheory Limits MonoidalCategory

namespace Dynad

/-- Sizes in `ℕ∞`: a `Size` whose objects may be infinite. The laws are the
same as `Size`'s; `⊤ + n = ⊤` and `⊤ * n = ⊤` (`n ≠ 0`) are `ℕ∞`'s own. -/
class SizeTop (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasBinaryCoproducts V] where
  size : V → ℕ∞
  size_iso : ∀ {X Y : V}, (X ≅ Y) → size X = size Y
  size_coprod : ∀ X Y : V, size (X ⨿ Y) = size X + size Y
  size_tensor : ∀ X Y : V, size (X ⊗ Y) = size X * size Y
  size_ne_zero_of_inhabited : ∀ {K : V}, Pointed K → size K ≠ 0

namespace SizeTop

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasBinaryCoproducts V] [SizeTop V]

/-- `ℕ∞` bookkeeping: a nonzero finite value has nonzero `toNat`. -/
theorem toNat_ne_zero_of {n : ℕ∞} (h0 : n ≠ 0) (ht : n ≠ ⊤) : n.toNat ≠ 0 := by
  intro h
  rcases ENat.toNat_eq_zero.mp h with h | h
  · exact h0 h
  · exact ht h

/-- The units: objects of finite size. This is `P`. -/
def Finite (X : V) : Prop := size X ≠ ⊤

theorem finite_tensor {X K : V} (hX : Finite X) (hK : Finite K) : Finite (X ⊗ K) := by
  unfold Finite at *; rw [size_tensor]; exact WithTop.mul_ne_top hX hK

theorem finite_coprod_left {A B : V} (h : Finite (A ⨿ B)) : Finite A := by
  unfold Finite at *; rw [size_coprod] at h; exact fun hA => h (ENat.add_eq_top.mpr (Or.inl hA))

theorem finite_coprod_right {A B : V} (h : Finite (A ⨿ B)) : Finite B := by
  unfold Finite at *; rw [size_coprod] at h; exact fun hB => h (ENat.add_eq_top.mpr (Or.inr hB))

/-- The prior on `P`: `size A / size X` read in `ℚ` through `ENat.toNat`.
Off `P` (`size X = ⊤`) `toNat` gives `0` and the value is `0/0 = 0` — a
convention, not a claim; the theorems below all carry `Finite`. -/
noncomputable def priorT (A X : V) : ℚ := ((size A).toNat : ℚ) / (size X).toNat

theorem priorT_iso {A A' X X' : V} (eA : A ≅ A') (eX : X ≅ X') :
    priorT A X = priorT A' X' := by
  unfold priorT; rw [size_iso eA, size_iso eX]

/-- Invariance under fresh extension by an inhabited UNIT `K ∈ P`. -/
theorem priorT_tensor {A X K : V} (hK : Pointed K) (hKf : Finite K) (hAf : Finite A) (hXf : Finite X) :
    priorT (A ⊗ K) (X ⊗ K) = priorT A X := by
  unfold priorT
  rw [size_tensor, size_tensor, ENat.toNat_mul, ENat.toNat_mul, Nat.cast_mul, Nat.cast_mul]
  have h0 : size K ≠ 0 := size_ne_zero_of_inhabited hK
  have h : ((size K).toNat : ℚ) ≠ 0 := by
    exact_mod_cast toNat_ne_zero_of h0 hKf
  rw [mul_div_mul_right _ _ h]

/-- The sum rule on `P`: parts of a finite inhabited whole sum to one. -/
theorem priorT_add {A B X : V} (e : X ≅ A ⨿ B) (hX : Pointed X) (hXf : Finite X) :
    priorT A X + priorT B X = 1 := by
  unfold priorT
  have hAB : Finite (A ⨿ B) := by unfold Finite at *; rwa [← size_iso e]
  have hA := finite_coprod_left hAB
  have hB := finite_coprod_right hAB
  have hne : size X ≠ 0 := size_ne_zero_of_inhabited hX
  rw [size_iso e, size_coprod, ENat.toNat_add hA hB, Nat.cast_add, ← add_div]
  have h : ((size A).toNat : ℚ) + (size B).toNat ≠ 0 := by
    have : (size A + size B).toNat ≠ 0 := by
      rw [← size_coprod, ← size_iso e]; exact toNat_ne_zero_of hne hXf
    rw [ENat.toNat_add hA hB] at this; exact_mod_cast this
  exact div_self h

/-- Sizes compose on `P`: the chain rule's skeleton. -/
theorem priorT_mul {A B X : V} (hB : size B ≠ 0) (hBf : Finite B) :
    priorT A B * priorT B X = priorT A X := by
  unfold priorT
  have h : ((size B).toNat : ℚ) ≠ 0 := by exact_mod_cast toNat_ne_zero_of hB hBf
  field_simp

end SizeTop

/-- Every `Size` is a `SizeTop` with no infinite objects: `P` is everything. -/
instance (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasBinaryCoproducts V] [Size V] :
    SizeTop V where
  size X := (Size.size X : ℕ∞)
  size_iso e := by simp [Size.size_iso e]
  size_coprod X Y := by simp [Size.size_coprod]
  size_tensor X Y := by simp [Size.size_tensor]
  size_ne_zero_of_inhabited h := by simpa using Size.size_ne_zero_of_inhabited h

end Dynad
