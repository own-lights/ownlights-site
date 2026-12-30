import Mathlib

/-!
# Factored finite objects: history as tensor support, orthogonality ⇒ independence

Finite factored sets (Garrabrant 2021) in dynad vocabulary (fable51 with Adele,
2026-11-25). The object is `∀ i, B i` — a tensor (here cartesian) decomposition
`S ≅ ⊗ᵢ Bᵢ`. A VARIABLE is an arrow `X : S → V` (Lawvere: its sentences are the image
of substitution `X^*`). Its HISTORY is its minimal tensor support: the smallest `H` with
`X` factoring through the projection `S → ⊗_{i∈H} Bᵢ` (`FactorsThrough X H`, stated
pointwise). TIME is support inclusion; ORTHOGONALITY is disjoint supports. The theorem
here is the orthogonality half of Garrabrant's fundamental theorem: variables with
disjoint supports are independent under every product quantification — the unread-frame
principle `Q(A ⊗ K | X ⊗ K) = Q(A | X)` with the other factors as `K`.
Receipt (brute force, sizes (2,2,3)): fable51 `home/tools/ffs_receipt.py`.
-/

open Finset BigOperators

namespace Dynad.Factored

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → Type*}
  [∀ i, Fintype (B i)] [∀ i, Inhabited (B i)]

/-- `X` factors through the projection onto the coordinates in `H`: its history is
contained in `H`. -/
def FactorsThrough {V : Type*} (X : (∀ i, B i) → V) (H : Finset ι) : Prop :=
  ∀ s t : ∀ i, B i, (∀ i ∈ H, s i = t i) → X s = X t

theorem FactorsThrough.mono {V : Type*} {X : (∀ i, B i) → V} {H K : Finset ι}
    (h : FactorsThrough X H) (hHK : H ⊆ K) : FactorsThrough X K :=
  fun s t hst => h s t fun i hi => hst i (hHK hi)

/-- Disjoint supports. -/
def Orthogonal {V W : Type*} (X : (∀ i, B i) → V) (Y : (∀ i, B i) → W) : Prop :=
  ∃ H K : Finset ι, Disjoint H K ∧ FactorsThrough X H ∧ FactorsThrough Y K

/-- Product weights: a quantification that factors over the decomposition. -/
def pw (p : ∀ i, B i → ℝ) (s : ∀ i, B i) : ℝ := ∏ i, p i (s i)

/-- Expectation under the product weights. -/
def E (p : ∀ i, B i → ℝ) (f : (∀ i, B i) → ℝ) : ℝ := ∑ s, f s * pw p s

/-- Indicator of the sentence `X = x`. -/
def ind {V : Type*} [DecidableEq V] (X : (∀ i, B i) → V) (x : V) (s : ∀ i, B i) : ℝ :=
  if X s = x then 1 else 0

section split

variable (H : Finset ι)

/-- The splitting `S ≃ (H-coordinates) × (other coordinates)`. -/
noncomputable def split : (∀ i, B i) ≃ (∀ i : {x // x ∈ H}, B i) × (∀ i : {x // ¬ x ∈ H}, B i) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ H) B

theorem split_symm_apply_mem (a : ∀ i : {x // x ∈ H}, B i) (c : ∀ i : {x // ¬ x ∈ H}, B i)
    (i : ι) (hi : i ∈ H) : (split H).symm (a, c) i = a ⟨i, hi⟩ := by
  simp [split, Equiv.piEquivPiSubtypeProd, hi]

theorem split_symm_apply_not_mem (a : ∀ i : {x // x ∈ H}, B i) (c : ∀ i : {x // ¬ x ∈ H}, B i)
    (i : ι) (hi : ¬ i ∈ H) : (split H).symm (a, c) i = c ⟨i, hi⟩ := by
  simp [split, Equiv.piEquivPiSubtypeProd, hi]

/-- The product weight splits along the decomposition. -/
theorem pw_split (p : ∀ i, B i → ℝ) (a : ∀ i : {x // x ∈ H}, B i) (c : ∀ i : {x // ¬ x ∈ H}, B i) :
    pw p ((split H).symm (a, c)) =
      (∏ i : {x // x ∈ H}, p i (a i)) * ∏ i : {x // ¬ x ∈ H}, p i (c i) := by
  unfold pw
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ H)]
  have h1 : ∀ i : {x // x ∈ H}, p i ((split H).symm (a, c) i) = p i (a i) :=
    fun i => by rw [split_symm_apply_mem H a c i.1 i.2]
  have h2 : ∀ i : {x // ¬ x ∈ H}, p i ((split H).symm (a, c) i) = p i (c i) :=
    fun i => by rw [split_symm_apply_not_mem H a c i.1 i.2]
  simp only [h1, h2]
  first
  | rfl
  | (congr 1 <;> exact Finset.prod_congr (Subsingleton.elim _ _ ▸ rfl) fun _ _ => rfl)
  | convert rfl

/-- Normalization survives the split: the other coordinates sum to one. -/
theorem sum_prod_not_mem (p : ∀ i, B i → ℝ) (hp : ∀ i, ∑ b, p i b = 1) :
    ∑ c : ∀ i : {x // ¬ x ∈ H}, B i, ∏ i : {x // ¬ x ∈ H}, p i (c i) = 1 := by
  classical
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [hp]

/-- A function factoring through `H` depends only on the `H`-coordinates of the split. -/
theorem factors_split_fst {V : Type*} (f : (∀ i, B i) → V) (hf : FactorsThrough f H)
    (a : ∀ i : {x // x ∈ H}, B i) (c c' : ∀ i : {x // ¬ x ∈ H}, B i) :
    f ((split H).symm (a, c)) = f ((split H).symm (a, c')) := by
  apply hf
  intro i hi
  rw [split_symm_apply_mem H a c i hi, split_symm_apply_mem H a c' i hi]

theorem factors_split_snd {V : Type*} (g : (∀ i, B i) → V) (hg : FactorsThrough g Hᶜ)
    (a a' : ∀ i : {x // x ∈ H}, B i) (c : ∀ i : {x // ¬ x ∈ H}, B i) :
    g ((split H).symm (a, c)) = g ((split H).symm (a', c)) := by
  apply hg
  intro i hi
  have hi' : ¬ i ∈ H := Finset.mem_compl.mp hi
  rw [split_symm_apply_not_mem H a c i hi', split_symm_apply_not_mem H a' c i hi']

/-- Expectation of a product of functions supported on complementary coordinate sets. -/
theorem E_mul_of_factors (p : ∀ i, B i → ℝ) (hp : ∀ i, ∑ b, p i b = 1)
    (f g : (∀ i, B i) → ℝ) (hf : FactorsThrough f H) (hg : FactorsThrough g Hᶜ) :
    E p (fun s => f s * g s) = E p f * E p g := by
  classical
  -- canonical representatives
  set c₀ : ∀ i : {x // ¬ x ∈ H}, B i := fun _ => default
  set a₀ : ∀ i : {x // x ∈ H}, B i := fun _ => default
  set F : (∀ i : {x // x ∈ H}, B i) → ℝ := fun a => f ((split H).symm (a, c₀))
  set G : (∀ i : {x // ¬ x ∈ H}, B i) → ℝ := fun c => g ((split H).symm (a₀, c))
  set wA : (∀ i : {x // x ∈ H}, B i) → ℝ := fun a => ∏ i : {x // x ∈ H}, p i (a i)
  set wC : (∀ i : {x // ¬ x ∈ H}, B i) → ℝ := fun c => ∏ i : {x // ¬ x ∈ H}, p i (c i)
  have hF : ∀ a c, f ((split H).symm (a, c)) = F a := fun a c => factors_split_fst H f hf a c c₀
  have hG : ∀ a c, g ((split H).symm (a, c)) = G c := fun a c => factors_split_snd H g hg a a₀ c
  have hwC : ∑ c, wC c = 1 := sum_prod_not_mem H p hp
  -- rewrite each expectation through the split
  have key : ∀ φ : (∀ i, B i) → ℝ,
      E p φ = ∑ a, ∑ c, φ ((split H).symm (a, c)) * (wA a * wC c) := by
    intro φ
    unfold E
    rw [← (split H).symm.sum_comp, Fintype.sum_prod_type]
    simp only [pw_split]
    rfl
  rw [key, key f, key g]
  simp only [hF, hG]
  -- the sums factor
  have h1 : ∑ a, ∑ c, F a * G c * (wA a * wC c) = (∑ a, F a * wA a) * ∑ c, G c * wC c := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∑ a, ∑ c, F a * (wA a * wC c) = ∑ a, F a * wA a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hwC, mul_one]
  have h3 : ∑ a, ∑ c, G c * (wA a * wC c) = ∑ c, G c * wC c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hwA : ∑ a, wA a = 1 := by
      simp only [wA]; rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]; simp [hp]
    calc ∑ a, G c * (wA a * wC c) = G c * wC c * ∑ a, wA a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = G c * wC c := by rw [hwA, mul_one]
  rw [h1, h2, h3]

end split

/-- **Orthogonality ⇒ independence.** Variables with disjoint supports are independent
under every product quantification: `Q(X = x ∧ Y = y) = Q(X = x) · Q(Y = y)`. -/
theorem indep_of_orthogonal {V W : Type*} [DecidableEq V] [DecidableEq W]
    (p : ∀ i, B i → ℝ) (hp : ∀ i, ∑ b, p i b = 1)
    (X : (∀ i, B i) → V) (Y : (∀ i, B i) → W) (h : Orthogonal X Y) (x : V) (y : W) :
    E p (fun s => ind X x s * ind Y y s) = E p (ind X x) * E p (ind Y y) := by
  obtain ⟨H, K, hHK, hX, hY⟩ := h
  have hX' : FactorsThrough (ind X x) H := fun s t hst => by simp [ind, hX s t hst]
  have hY' : FactorsThrough (ind Y y) Hᶜ := by
    have : FactorsThrough Y Hᶜ := hY.mono (Finset.disjoint_left.mp hHK.symm |> fun h' => by
      intro i hi; exact Finset.mem_compl.mpr (h' hi))
    exact fun s t hst => by simp [ind, this s t hst]
  exact E_mul_of_factors H p hp _ _ hX' hY'

end Dynad.Factored
