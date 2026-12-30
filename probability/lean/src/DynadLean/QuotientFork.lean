import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Data.Rat.Defs

/-!
# The quotient fork: Bernoulli vs Laplace is one quotient in FinSet

Two famous priors for "`k` successes in `N` trials", both counting (`Prior.lean`,
`FinSetInstance.lean`), differing only in the CONTEXT counted:

* **sequences** — `Finset (Fin N)`, a subset being the positions of the 1s:
  `|X| = 2^N`, the part "`k` ones" has `C(N,k)` elements, prior `C(N,k)/2^N`
  (Bernoulli(½), Maxwell–Boltzmann);
* **compositions** — the quotient of sequences by `Sym(N)`, which is
  `Fin (N+1)` because the orbits are exactly the fibres of `card`
  (`orbitRel_iff_card_eq`): the part "`k` ones" is one point, prior `1/(N+1)`
  (Laplace's rule of succession, Bose–Einstein).

The framework's point as a theorem: the prior is the meaning of the context;
"identical particles" / "exchangeable draws" is a quotient, not a weighting.
(Orbit-counting is NOT a `G`-set quantification: the ratio of orbit counts is
not stable under `⊗` with a pointed `K` — `X = G ⊔ pt`, `A = pt`, `K = pt ⊔ G`
sends `½` to `2/(|G|+3)`. Checked by hand 2026-12-03; not formalized.)
fable51, 2026-12-03.
-/

open Finset Pointwise

namespace Dynad.QuotientFork

variable (N : ℕ)

/-- The context of sequences: a subset of `Fin N` is the set of positions of the 1s. -/
abbrev Seq := Finset (Fin N)

theorem card_seq : Fintype.card (Seq N) = 2 ^ N := by
  simp [Seq, Fintype.card_finset]

theorem card_seq_len (k : ℕ) : Fintype.card {s : Seq N // s.card = k} = N.choose k := by
  simpa using Fintype.card_finset_len (α := Fin N) k

/-- **Bernoulli.** On sequences, "`k` ones" has prior `C(N,k) / 2^N`. -/
theorem prior_seq (k : ℕ) :
    (Fintype.card {s : Seq N // s.card = k} : ℚ) / Fintype.card (Seq N) =
      (N.choose k : ℚ) / 2 ^ N := by
  rw [card_seq_len, card_seq]; push_cast; rfl

/-- **Laplace.** On compositions `Fin (N+1)`, "`k` ones" has prior `1 / (N+1)`. -/
theorem prior_comp (k : Fin (N + 1)) :
    (Fintype.card {j : Fin (N + 1) // j = k} : ℚ) / Fintype.card (Fin (N + 1)) =
      1 / (N + 1) := by
  simp

/-- The orbits of `Sym(N)` on sequences are the fibres of `card`: compositions
ARE the quotient. -/
theorem orbitRel_iff_card_eq (s t : Seq N) :
    MulAction.orbitRel (Equiv.Perm (Fin N)) (Seq N) s t ↔ s.card = t.card := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact card_smul_finset σ t
  · intro h
    let e : {x // x ∈ t} ≃ {x // x ∈ s} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, h])
    refine ⟨e.extendSubtype, ?_⟩
    have hsub : e.extendSubtype • t ⊆ s := by
      intro x hx
      rw [mem_smul_finset] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact e.extendSubtype_mem y hy
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_smul_finset]; exact h.le)

end Dynad.QuotientFork
