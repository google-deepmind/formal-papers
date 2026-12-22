module

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Near-Potential Games, Mixed Potential Extensions, and Approximate Equilibria

This module develops Candogan–Menache–Ozdaglar–Parrilo's theory of maximum pairwise difference
and near-potential games (`maxPairwiseDiff`, `IsNearPotential`), multilinear mixed potential
extensions (`mixedPotential`), and mixed $\varepsilon$-Nash equilibria
(`IsEpsMixedNashEquilibrium`) together with their deviation characterization
(`regretDeviationFunction`), compactness, nonemptiness, and upper hemicontinuity
(`upperHemicontinuous_setOf_isEpsMixedNashEquilibrium`) over finite strategic-form games:

- **Maximum pairwise difference**: pseudometric `maxPairwiseDiff` measuring the largest unilateral
  payoff-difference discrepancy between two games with the same player set `ι` and finite action
  spaces `A : ι → Type*`, together with nonnegativity, symmetry, triangle inequality, and zero
  characterization.
- **Near-potential games**: `IsNearPotential u δ`, monotonicity in `δ`, characterization of
  `IsNearPotential u 0` via `IsExactPotential`, and uniform unilateral deviation bounds.
- **Mixed potential and $\varepsilon$-mixed Nash equilibria**: multilinear potential
  `mixedPotential`, unilateral linearity, exact and near-potential permanence under mixed
  extensions, `IsEpsMixedNashEquilibrium`, pure-deviation characterization, continuous deviation
  functional `regretDeviationFunction`, compactness, nonemptiness for `0 ≤ ε`, and upper
  hemicontinuity of `ε ↦ {σ | IsEpsMixedNashEquilibrium u ε σ}`.
- **Two-player separation witnesses**: explicit `Fin 2` witnesses separating near-potential games
  from exact potential games and $\varepsilon$-mixed Nash equilibria from exact mixed Nash
  equilibria.

## Main declarations

- `GameTheory.maxPairwiseDiff`, `GameTheory.maxPairwiseDiff_nonneg`,
  `GameTheory.maxPairwiseDiff_self`, `GameTheory.maxPairwiseDiff_symm`,
  `GameTheory.maxPairwiseDiff_triangle`, `GameTheory.abs_unilateral_sub_le_maxPairwiseDiff`,
  `GameTheory.maxPairwiseDiff_le_iff`, `GameTheory.maxPairwiseDiff_eq_zero_iff`: maximum pairwise
  difference pseudometric between finite strategic-form games.
- `GameTheory.IsNearPotential`, `GameTheory.IsNearPotential.mono`,
  `GameTheory.isNearPotential_zero_iff_exists_isExactPotential`,
  `GameTheory.abs_unilateral_sub_potential_le`: near-potential games and unilateral payoff
  increment approximation.
- `GameTheory.mixedPotential`, `GameTheory.mixedPotential_single`,
  `GameTheory.mixedPotential_update_eq_sum`, `GameTheory.continuous_mixedPotential`,
  `GameTheory.IsExactPotential.isExactPotential_mixedPayoff`,
  `GameTheory.abs_mixed_unilateral_sub_potential_le`: multilinear potential extension and
  permanence under mixing.
- `GameTheory.IsEpsMixedNashEquilibrium`, `GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure`,
  `GameTheory.regretDeviationFunction`,
  `GameTheory.isEpsMixedNashEquilibrium_iff_regretDeviationFunction_ge_neg`,
  `GameTheory.continuous_regretDeviationFunction`,
  `GameTheory.isCompact_setOf_isEpsMixedNashEquilibrium`,
  `GameTheory.nonempty_setOf_isEpsMixedNashEquilibrium`,
  `GameTheory.upperHemicontinuous_setOf_isEpsMixedNashEquilibrium`: mixed $\varepsilon$-Nash
  equilibria and upper hemicontinuity of the equilibrium correspondence.

## References

* Sarper Aydın, Sina Arefizadeh, Ceyhun Eksin, *Decentralized Fictitious Play in Near-Potential
  Games with Time-Varying Communication Networks*, arXiv:2103.09845 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace GameTheory

section MaxPairwiseDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]
variable [Nonempty (Σ i : ι, (∀ j, A j) × A i)]

/-- Maximum pairwise difference $d(u, \hat{u})$ between two finite strategic-form games $u$ and
$\hat{u}$ sharing player index type $\iota$ and finite action types $A_i$: the supremum of
$|(u_i(a_{-i}, a'_i) - u_i(a)) - (\hat{u}_i(a_{-i}, a'_i) - \hat{u}_i(a))|$ over all players
$i \in \iota$, pure profiles $a \in \prod_j A_j$, and unilateral deviations $a'_i \in A_i$. -/
noncomputable def maxPairwiseDiff (u uHat : ι → (∀ j, A j) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Σ i : ι, (∀ j, A j) × A i ↦
    |(u p.1 (Function.update p.2.1 p.1 p.2.2) - u p.1 p.2.1) -
      (uHat p.1 (Function.update p.2.1 p.1 p.2.2) - uHat p.1 p.2.1)|

/-- Definitional formula for `GameTheory.maxPairwiseDiff`. -/
theorem maxPairwiseDiff_def (u uHat : ι → (∀ j, A j) → ℝ) :
    maxPairwiseDiff u uHat =
      Finset.univ.sup' Finset.univ_nonempty fun p : Σ i : ι, (∀ j, A j) × A i ↦
        |(u p.1 (Function.update p.2.1 p.1 p.2.2) - u p.1 p.2.1) -
          (uHat p.1 (Function.update p.2.1 p.1 p.2.2) - uHat p.1 p.2.1)| :=
  rfl

/-- Every unilateral payoff-difference discrepancy is bounded by `maxPairwiseDiff u uHat`. -/
theorem abs_unilateral_sub_le_maxPairwiseDiff (u uHat : ι → (∀ j, A j) → ℝ)
    (i : ι) (a : ∀ j, A j) (a' : A i) :
    |(u i (Function.update a i a') - u i a) -
      (uHat i (Function.update a i a') - uHat i a)| ≤ maxPairwiseDiff u uHat := by
  let p : Σ k : ι, (∀ j, A j) × A k := ⟨i, (a, a')⟩
  exact Finset.le_sup' (fun q : Σ k : ι, (∀ j, A j) × A k ↦
    |(u q.1 (Function.update q.2.1 q.1 q.2.2) - u q.1 q.2.1) -
      (uHat q.1 (Function.update q.2.1 q.1 q.2.2) - uHat q.1 q.2.1)|) (Finset.mem_univ p)

/-- Characterization of `maxPairwiseDiff u uHat ≤ δ` by pointwise unilateral bounds. -/
theorem maxPairwiseDiff_le_iff {u uHat : ι → (∀ j, A j) → ℝ} {δ : ℝ} :
    maxPairwiseDiff u uHat ≤ δ ↔
      ∀ (i : ι) (a : ∀ j, A j) (a' : A i),
        |(u i (Function.update a i a') - u i a) -
          (uHat i (Function.update a i a') - uHat i a)| ≤ δ := by
  refine ⟨fun h i a a' ↦ (abs_unilateral_sub_le_maxPairwiseDiff u uHat i a a').trans h, fun h ↦ ?_⟩
  rw [maxPairwiseDiff_def, Finset.sup'_le_iff]
  rintro ⟨i, a, a'⟩ _
  exact h i a a'

/-- `maxPairwiseDiff u uHat` is always nonnegative. -/
theorem maxPairwiseDiff_nonneg (u uHat : ι → (∀ j, A j) → ℝ) :
    0 ≤ maxPairwiseDiff u uHat := by
  obtain ⟨⟨i, a, a'⟩⟩ := ‹Nonempty (Σ i : ι, (∀ j, A j) × A i)›
  exact (abs_nonneg _).trans (abs_unilateral_sub_le_maxPairwiseDiff u uHat i a a')

/-- `maxPairwiseDiff u u = 0`. -/
@[simp]
theorem maxPairwiseDiff_self (u : ι → (∀ j, A j) → ℝ) :
    maxPairwiseDiff u u = 0 := by
  apply le_antisymm _ (maxPairwiseDiff_nonneg u u)
  rw [maxPairwiseDiff_le_iff]
  intro i a a'
  simp

/-- Symmetry of `maxPairwiseDiff`. -/
theorem maxPairwiseDiff_symm (u uHat : ι → (∀ j, A j) → ℝ) :
    maxPairwiseDiff u uHat = maxPairwiseDiff uHat u := by
  apply le_antisymm <;> rw [maxPairwiseDiff_le_iff] <;> intro i a a'
  · rw [abs_sub_comm]
    exact abs_unilateral_sub_le_maxPairwiseDiff uHat u i a a'
  · rw [abs_sub_comm]
    exact abs_unilateral_sub_le_maxPairwiseDiff u uHat i a a'

/-- Triangle inequality for `maxPairwiseDiff`. -/
theorem maxPairwiseDiff_triangle (u₁ u₂ u₃ : ι → (∀ j, A j) → ℝ) :
    maxPairwiseDiff u₁ u₃ ≤ maxPairwiseDiff u₁ u₂ + maxPairwiseDiff u₂ u₃ := by
  rw [maxPairwiseDiff_le_iff]
  intro i a a'
  have h1 := abs_unilateral_sub_le_maxPairwiseDiff u₁ u₂ i a a'
  have h2 := abs_unilateral_sub_le_maxPairwiseDiff u₂ u₃ i a a'
  calc
    |(u₁ i (Function.update a i a') - u₁ i a) -
        (u₃ i (Function.update a i a') - u₃ i a)|
      = |((u₁ i (Function.update a i a') - u₁ i a) -
            (u₂ i (Function.update a i a') - u₂ i a)) +
          ((u₂ i (Function.update a i a') - u₂ i a) -
            (u₃ i (Function.update a i a') - u₃ i a))| := by ring_nf
    _ ≤ |(u₁ i (Function.update a i a') - u₁ i a) -
            (u₂ i (Function.update a i a') - u₂ i a)| +
          |(u₂ i (Function.update a i a') - u₂ i a) -
            (u₃ i (Function.update a i a') - u₃ i a)| := abs_add_le _ _
    _ ≤ maxPairwiseDiff u₁ u₂ + maxPairwiseDiff u₂ u₃ := add_le_add h1 h2

/-- `maxPairwiseDiff u uHat = 0` if and only if $u$ and $\hat{u}$ have identical unilateral
payoff differences. -/
theorem maxPairwiseDiff_eq_zero_iff {u uHat : ι → (∀ j, A j) → ℝ} :
    maxPairwiseDiff u uHat = 0 ↔
      ∀ (i : ι) (a : ∀ j, A j) (a' : A i),
        u i (Function.update a i a') - u i a = uHat i (Function.update a i a') - uHat i a := by
  rw [le_antisymm_iff, maxPairwiseDiff_le_iff]
  refine ⟨fun ⟨h, _⟩ i a a' ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (h i a a')), fun h ↦ ⟨?_, ?_⟩⟩
  · intro i a a'
    simp [h i a a']
  · exact maxPairwiseDiff_nonneg u uHat

end MaxPairwiseDiff

section NearPotential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]
variable [Nonempty (Σ i : ι, (∀ j, A j) × A i)]

/-- Finite strategic-form game $u$ is a $\delta$-near-potential game if there exist a game
$\hat{u}$ and an exact potential $\Phi : (\prod_j A_j) \to \mathbb{R}$ for $\hat{u}$ such that
`maxPairwiseDiff u uHat ≤ δ`. -/
def IsNearPotential (u : ι → (∀ j, A j) → ℝ) (δ : ℝ) : Prop :=
  ∃ (uHat : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ),
    IsExactPotential uHat Φ ∧ maxPairwiseDiff u uHat ≤ δ

/-- Definitional equality for `GameTheory.IsNearPotential`. -/
theorem isNearPotential_def (u : ι → (∀ j, A j) → ℝ) (δ : ℝ) :
    IsNearPotential u δ =
      (∃ (uHat : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ),
        IsExactPotential uHat Φ ∧ maxPairwiseDiff u uHat ≤ δ) :=
  rfl

/-- Logical characterization of `GameTheory.IsNearPotential`. -/
@[grind =]
theorem isNearPotential_iff {u : ι → (∀ j, A j) → ℝ} {δ : ℝ} :
    IsNearPotential u δ ↔
      ∃ (uHat : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ),
        IsExactPotential uHat Φ ∧ maxPairwiseDiff u uHat ≤ δ :=
  Iff.rfl

/-- Monotonicity of `IsNearPotential` in the tolerance $\delta$. -/
theorem IsNearPotential.mono {u : ι → (∀ j, A j) → ℝ} {δ₁ δ₂ : ℝ}
    (h : IsNearPotential u δ₁) (hδ : δ₁ ≤ δ₂) : IsNearPotential u δ₂ := by
  rcases h with ⟨uHat, Φ, hpot, hdiff⟩
  exact ⟨uHat, Φ, hpot, hdiff.trans hδ⟩

/-- Every exact potential game is a $0$-near-potential game. -/
theorem IsExactPotential.isNearPotential_zero {u : ι → (∀ j, A j) → ℝ}
    {Φ : (∀ j, A j) → ℝ} (h : IsExactPotential u Φ) : IsNearPotential u 0 :=
  ⟨u, Φ, h, by simp⟩

/-- A finite game is a $0$-near-potential game if and only if it admits an exact potential. -/
theorem isNearPotential_zero_iff_exists_isExactPotential {u : ι → (∀ j, A j) → ℝ} :
    IsNearPotential u 0 ↔ ∃ Φ : (∀ j, A j) → ℝ, IsExactPotential u Φ := by
  refine ⟨?_, fun ⟨Φ, hΦ⟩ ↦ hΦ.isNearPotential_zero⟩
  rintro ⟨uHat, Φ, hpot, hdiff⟩
  refine ⟨Φ, fun a i a' ↦ ?_⟩
  have hzero : maxPairwiseDiff u uHat = 0 :=
    le_antisymm hdiff (maxPairwiseDiff_nonneg u uHat)
  rw [(maxPairwiseDiff_eq_zero_iff.mp hzero) i a a', hpot a i a']

/-- If $\hat{u}$ has exact potential $\Phi$ and `maxPairwiseDiff u uHat ≤ δ`, then every pure
unilateral payoff increment of $u$ is within $\delta$ of the corresponding increment of $\Phi$. -/
theorem abs_unilateral_sub_potential_le {u uHat : ι → (∀ j, A j) → ℝ}
    {Φ : (∀ j, A j) → ℝ} (hpot : IsExactPotential uHat Φ)
    {δ : ℝ} (hdiff : maxPairwiseDiff u uHat ≤ δ) (i : ι) (a : ∀ j, A j) (a' : A i) :
    |(u i (Function.update a i a') - u i a) - (Φ (Function.update a i a') - Φ a)| ≤ δ := by
  rw [← hpot a i a']
  exact (abs_unilateral_sub_le_maxPairwiseDiff u uHat i a a').trans hdiff

end NearPotential

section MixedPotentialAndEquilibria

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

private lemma stdSimplex_sum_weights {X : Type*} [Fintype X]
    (s : Convexity.StdSimplex ℝ X) : ∑ x : X, s.weights x = 1 := by
  simp

/-- Multilinear mixed extension of a pure-strategy potential function
$\Phi : (\prod_j A_j) \to \mathbb{R}$ to mixed-strategy profiles
$\sigma \in \prod_j \Delta(A_j)$. -/
noncomputable def mixedPotential (Φ : (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : ℝ :=
  ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * Φ a

/-- Definitional formula for `GameTheory.mixedPotential`. -/
theorem mixedPotential_def (Φ : (∀ j, A j) → ℝ) :
    mixedPotential Φ = fun σ : ∀ j, Convexity.StdSimplex ℝ (A j) ↦
      ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * Φ a :=
  rfl

/-- Pointwise evaluation formula for `GameTheory.mixedPotential`. -/
@[simp, grind =]
theorem mixedPotential_apply (Φ : (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    mixedPotential Φ σ = ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * Φ a :=
  rfl

/-- `mixedPotential Φ` coincides with `mixedPayoff (fun _ ↦ Φ) i` for any player `i`. -/
theorem mixedPotential_eq_mixedPayoff (Φ : (∀ j, A j) → ℝ) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    mixedPotential Φ σ = mixedPayoff (fun _ ↦ Φ) i σ := by
  rw [mixedPotential_apply, mixedPayoff_apply]

/-- Evaluating `mixedPotential Φ` on pure point masses recovers `Φ a`. -/
theorem mixedPotential_single (Φ : (∀ j, A j) → ℝ) (a : ∀ j, A j) :
    mixedPotential Φ (fun j ↦ Convexity.StdSimplex.single (a j)) = Φ a := by
  classical
  rw [mixedPotential_apply, Finset.sum_eq_single a]
  · simp [Convexity.StdSimplex.weights_single]
  · intro b _ hba
    rcases Function.ne_iff.mp hba with ⟨j, hj⟩
    have hj0 : (Convexity.StdSimplex.single (R := ℝ) (a j)).weights (b j) = 0 := by
      simp [Convexity.StdSimplex.weights_single, hj.symm]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Unilateral linearity of `mixedPotential` in player $i$'s mixed strategy $\tau \in \Delta(A_i)$.
-/
theorem mixedPotential_update_eq_sum (Φ : (∀ j, A j) → ℝ) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (τ : Convexity.StdSimplex ℝ (A i)) :
    mixedPotential Φ (Function.update σ i τ) =
      ∑ b : A i, τ.weights b * mixedPotential Φ (Function.update σ i (.single b)) := by
  simp_rw [mixedPotential_eq_mixedPayoff _ i]
  exact mixedPayoff_update_eq_sum (fun _ ↦ Φ) i σ τ

/-- Continuity of `mixedPotential Φ` on the product of standard simplices. -/
theorem continuous_mixedPotential (Φ : (∀ j, A j) → ℝ) :
    Continuous (mixedPotential Φ) := by
  unfold mixedPotential
  fun_prop

omit [∀ i, Fintype (A i)] in
private lemma prod_update_single_eq_ite (i : ι) [DecidableEq (A i)]
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (b : A i) (a : ∀ j, A j) :
    (∏ j, (Function.update σ i (Convexity.StdSimplex.single b) j).weights (a j)) =
      if a i = b then ∏ j ∈ Finset.univ.erase i, (σ j).weights (a j) else 0 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod :
      (∏ j ∈ Finset.univ.erase i,
        (Function.update σ i (Convexity.StdSimplex.single b) j).weights (a j)) =
      ∏ j ∈ Finset.univ.erase i, (σ j).weights (a j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hji]
  rw [hprod]
  simp only [Function.update_self, Convexity.StdSimplex.weights_single]
  by_cases hai : a i = b
  · subst hai
    simp
  · simp [hai]

private lemma mixedPayoff_single_eq_sum (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (b : A i) :
    mixedPayoff u i (Function.update σ i (.single b)) =
      ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * u i (Function.update a i b) := by
  classical
  rw [mixedPayoff_apply]
  simp_rw [prod_update_single_eq_ite, ite_mul, zero_mul, ← Finset.sum_filter]
  have hmaps : ∀ a ∈ (Finset.univ : Finset (∀ j, A j)),
      Function.update a i b ∈ Finset.univ.filter (fun a' : ∀ j, A j ↦ a' i = b) := by
    intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun a' ha' ↦ ?_
  have ha'i : a' i = b := (Finset.mem_filter.mp ha').2
  have hfib :
      (∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ Function.update a i b = a'),
        (∏ j, (σ j).weights (a j)) * u i (Function.update a i b)) =
      (∑ c : A i, (∏ j, (σ j).weights (Function.update a' i c j))) * u i a' := by
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_bij (M := ℝ)
      (s := (Finset.univ : Finset (A i)))
      (t := Finset.univ.filter (fun a : ∀ j, A j ↦ Function.update a i b = a'))
      (fun c _ ↦ Function.update a' i c)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha'i]⟩)
      (fun c₁ _ c₂ _ h ↦ ?_)
      (fun a ha ↦ ?_)
      (fun c _ ↦ ?_)
    · have := congr_fun h i
      simpa using this
    · refine ⟨a i, Finset.mem_univ _, ?_⟩
      have hupd : Function.update a i b = a' := (Finset.mem_filter.mp ha).2
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · have := congr_fun hupd j
        simpa [Function.update_of_ne hji] using this.symm
    · have hupd : Function.update (Function.update a' i c) i b = a' := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [ha'i]
        · simp [Function.update_of_ne hji]
      rw [hupd]
  rw [hfib]
  have hsum_c :
      (∑ c : A i, ∏ j, (σ j).weights (Function.update a' i c j)) =
      ∏ j ∈ Finset.univ.erase i, (σ j).weights (a' j) := by
    have hterm : ∀ c : A i,
        (∏ j, (σ j).weights (Function.update a' i c j)) =
        (σ i).weights c * ∏ j ∈ Finset.univ.erase i, (σ j).weights (a' j) := by
      intro c
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp_rw [hterm, ← Finset.sum_mul, stdSimplex_sum_weights, one_mul]
  rw [hsum_c]

private lemma mixedPayoff_single_sub_self_eq_sum (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (b : A i) :
    mixedPayoff u i (Function.update σ i (.single b)) - mixedPayoff u i σ =
      ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * (u i (Function.update a i b) - u i a) := by
  rw [mixedPayoff_single_eq_sum, mixedPayoff_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma mixedPotential_single_sub_self_eq_sum (Φ : (∀ j, A j) → ℝ) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (b : A i) :
    mixedPotential Φ (Function.update σ i (.single b)) - mixedPotential Φ σ =
      ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * (Φ (Function.update a i b) - Φ a) := by
  simp_rw [mixedPotential_eq_mixedPayoff _ i]
  exact mixedPayoff_single_sub_self_eq_sum (fun _ ↦ Φ) i σ b

/-- Exact potentiality passes from pure-strategy games to their multilinear mixed extensions. -/
theorem IsExactPotential.isExactPotential_mixedPayoff {u : ι → (∀ j, A j) → ℝ}
    {Φ : (∀ j, A j) → ℝ} (hpot : IsExactPotential u Φ) :
    IsExactPotential (mixedPayoff u) (mixedPotential Φ) := by
  intro σ i τ
  rw [mixedPayoff_update_eq_sum, mixedPotential_update_eq_sum]
  have h1 :
      (∑ b : A i, τ.weights b * mixedPayoff u i (Function.update σ i (.single b))) -
        mixedPayoff u i σ =
      ∑ b : A i, τ.weights b *
        (mixedPayoff u i (Function.update σ i (.single b)) - mixedPayoff u i σ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, stdSimplex_sum_weights, one_mul]
  have h2 :
      (∑ b : A i, τ.weights b * mixedPotential Φ (Function.update σ i (.single b))) -
        mixedPotential Φ σ =
      ∑ b : A i, τ.weights b *
        (mixedPotential Φ (Function.update σ i (.single b)) - mixedPotential Φ σ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, stdSimplex_sum_weights, one_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mixedPayoff_single_sub_self_eq_sum, mixedPotential_single_sub_self_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hpot a i b]

/-- Mixed-extension unilateral deviation bound for near-potential games: if $\hat{u}$ has exact
potential $\Phi$ and `maxPairwiseDiff u uHat ≤ δ`, then for any mixed profile $\sigma$ and any
mixed deviation $\tau \in \Delta(A_i)$, the unilateral payoff change of $u_i$ differs from the
change in `mixedPotential Φ` by at most $\delta$. -/
theorem abs_mixed_unilateral_sub_potential_le [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {u uHat : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} (hpot : IsExactPotential uHat Φ)
    {δ : ℝ} (hdiff : maxPairwiseDiff u uHat ≤ δ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (τ : Convexity.StdSimplex ℝ (A i)) :
    |(mixedPayoff u i (Function.update σ i τ) - mixedPayoff u i σ) -
      (mixedPotential Φ (Function.update σ i τ) - mixedPotential Φ σ)| ≤ δ := by
  rw [mixedPayoff_update_eq_sum, mixedPotential_update_eq_sum]
  have h1 :
      (∑ b : A i, τ.weights b * mixedPayoff u i (Function.update σ i (.single b))) -
        mixedPayoff u i σ =
      ∑ b : A i, τ.weights b *
        (mixedPayoff u i (Function.update σ i (.single b)) - mixedPayoff u i σ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, stdSimplex_sum_weights, one_mul]
  have h2 :
      (∑ b : A i, τ.weights b * mixedPotential Φ (Function.update σ i (.single b))) -
        mixedPotential Φ σ =
      ∑ b : A i, τ.weights b *
        (mixedPotential Φ (Function.update σ i (.single b)) - mixedPotential Φ σ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, stdSimplex_sum_weights, one_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ b : A i, τ.weights b *
        ((mixedPayoff u i (Function.update σ i (.single b)) - mixedPayoff u i σ) -
          (mixedPotential Φ (Function.update σ i (.single b)) - mixedPotential Φ σ))|
      ≤ ∑ b : A i, |τ.weights b *
          ((mixedPayoff u i (Function.update σ i (.single b)) - mixedPayoff u i σ) -
            (mixedPotential Φ (Function.update σ i (.single b)) - mixedPotential Φ σ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : A i, τ.weights b *
          |(mixedPayoff u i (Function.update σ i (.single b)) - mixedPayoff u i σ) -
            (mixedPotential Φ (Function.update σ i (.single b)) - mixedPotential Φ σ)| := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (τ.nonneg b)]
    _ ≤ ∑ b : A i, τ.weights b * δ := by
        refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (τ.nonneg b)
        rw [mixedPayoff_single_sub_self_eq_sum, mixedPotential_single_sub_self_eq_sum,
          ← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        calc
          |∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) *
              ((u i (Function.update a i b) - u i a) - (Φ (Function.update a i b) - Φ a))|
            ≤ ∑ a : ∀ j, A j, |(∏ j, (σ j).weights (a j)) *
                ((u i (Function.update a i b) - u i a) - (Φ (Function.update a i b) - Φ a))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) *
                |(u i (Function.update a i b) - u i a) - (Φ (Function.update a i b) - Φ a)| := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (σ j).nonneg (a j))]
          _ ≤ ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * δ := by
              refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
                (abs_unilateral_sub_potential_le hpot hdiff i a b)
                (Finset.prod_nonneg fun j _ ↦ (σ j).nonneg (a j))
          _ = (∑ a : ∀ j, A j, ∏ j, (σ j).weights (a j)) * δ := (Finset.sum_mul _ _ _).symm
          _ = δ := by
              rw [← Fintype.prod_sum, Finset.prod_eq_one (fun j _ ↦ stdSimplex_sum_weights (σ j)),
                one_mul]
    _ = (∑ b : A i, τ.weights b) * δ := (Finset.sum_mul _ _ _).symm
    _ = δ := by rw [stdSimplex_sum_weights, one_mul]

/-- Mixed-strategy profile $\sigma \in \prod_j \Delta(A_j)$ is an $\varepsilon$-mixed Nash
equilibrium of finite game $u$ if no player $i$ can gain more than $\varepsilon$ by unilaterally
deviating to any mixed strategy $\tau \in \Delta(A_i)$. -/
def IsEpsMixedNashEquilibrium (u : ι → (∀ j, A j) → ℝ) (ε : ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : Prop :=
  IsEpsNashEquilibriumOn (fun _ ↦ Set.univ) (mixedPayoff u) ε σ

/-- Definitional equality for `GameTheory.IsEpsMixedNashEquilibrium`. -/
theorem isEpsMixedNashEquilibrium_def (u : ι → (∀ j, A j) → ℝ) (ε : ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsEpsMixedNashEquilibrium u ε σ =
      IsEpsNashEquilibriumOn (fun _ ↦ Set.univ) (mixedPayoff u) ε σ :=
  rfl

/-- Logical characterization of `GameTheory.IsEpsMixedNashEquilibrium`. -/
@[grind =]
theorem isEpsMixedNashEquilibrium_iff {u : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsEpsMixedNashEquilibrium u ε σ ↔
      ∀ (i : ι) (τ : Convexity.StdSimplex ℝ (A i)),
        mixedPayoff u i (Function.update σ i τ) ≤ mixedPayoff u i σ + ε := by
  simp [IsEpsMixedNashEquilibrium, isEpsNashEquilibriumOn_iff]

/-- At $\varepsilon = 0$, `IsEpsMixedNashEquilibrium u 0 σ` coincides with
`IsMixedNashEquilibrium u σ`. -/
@[simp]
theorem isEpsMixedNashEquilibrium_zero_iff {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsEpsMixedNashEquilibrium u 0 σ ↔ IsMixedNashEquilibrium u σ := by
  simp [isEpsMixedNashEquilibrium_iff, isMixedNashEquilibrium_iff]

/-- Monotonicity of `IsEpsMixedNashEquilibrium` in $\varepsilon$. -/
theorem IsEpsMixedNashEquilibrium.mono {u : ι → (∀ j, A j) → ℝ} {ε₁ ε₂ : ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)}
    (h : IsEpsMixedNashEquilibrium u ε₁ σ) (hε : ε₁ ≤ ε₂) :
    IsEpsMixedNashEquilibrium u ε₂ σ :=
  IsEpsNashEquilibriumOn.mono_eps h hε

/-- Pure-strategy deviation characterization of `IsEpsMixedNashEquilibrium`: a mixed profile
$\sigma$ is an $\varepsilon$-mixed Nash equilibrium if and only if no pure deviation $b \in A_i$
yields more than $u_i(\sigma) + \varepsilon$. -/
theorem isEpsMixedNashEquilibrium_iff_forall_pure {u : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsEpsMixedNashEquilibrium u ε σ ↔
      ∀ (i : ι) (b : A i),
        mixedPayoff u i (Function.update σ i (.single b)) ≤ mixedPayoff u i σ + ε := by
  rw [isEpsMixedNashEquilibrium_iff]
  refine ⟨fun h i b ↦ h i (.single b), fun h i τ ↦ ?_⟩
  rw [mixedPayoff_update_eq_sum]
  calc
    ∑ b : A i, τ.weights b * mixedPayoff u i (Function.update σ i (.single b))
      ≤ ∑ b : A i, τ.weights b * (mixedPayoff u i σ + ε) :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h i b) (τ.nonneg b)
    _ = (∑ b : A i, τ.weights b) * (mixedPayoff u i σ + ε) := (Finset.sum_mul _ _ _).symm
    _ = mixedPayoff u i σ + ε := by rw [stdSimplex_sum_weights, one_mul]

/-- Negative maximum unilateral pure-deviation gain
$\psi(\sigma) := -\max_{i \in \iota,\, b \in A_i} (u_i(b, \sigma_{-i}) - u_i(\sigma))$
(or $0$ when the player-action index type is empty). -/
noncomputable def regretDeviationFunction (u : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : ℝ := by
  classical
  exact if _ : Nonempty (Σ i : ι, A i) then
    -Finset.univ.sup' Finset.univ_nonempty fun p : Σ i : ι, A i ↦
      mixedPayoff u p.1 (Function.update σ p.1 (.single p.2)) - mixedPayoff u p.1 σ
  else 0

/-- Definitional formula for `GameTheory.regretDeviationFunction`. -/
theorem regretDeviationFunction_def (u : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    regretDeviationFunction u σ = by
      classical
      exact if _ : Nonempty (Σ i : ι, A i) then
        -Finset.univ.sup' Finset.univ_nonempty fun p : Σ i : ι, A i ↦
          mixedPayoff u p.1 (Function.update σ p.1 (.single p.2)) - mixedPayoff u p.1 σ
      else 0 :=
  rfl

/-- Characterization of $\varepsilon$-mixed Nash equilibria via `regretDeviationFunction u σ ≥ -ε`
when `Nonempty (Σ i, A i)`. -/
theorem isEpsMixedNashEquilibrium_iff_regretDeviationFunction_ge_neg
    [Nonempty (Σ i : ι, A i)] {u : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsEpsMixedNashEquilibrium u ε σ ↔ -ε ≤ regretDeviationFunction u σ := by
  classical
  rw [isEpsMixedNashEquilibrium_iff_forall_pure, regretDeviationFunction_def]
  simp only [‹Nonempty (Σ i : ι, A i)›, ↓reduceDIte, neg_le_neg_iff, Finset.sup'_le_iff]
  refine ⟨fun h ⟨i, b⟩ _ ↦ sub_le_iff_le_add'.mpr (h i b), fun h i b ↦ ?_⟩
  exact sub_le_iff_le_add'.mp (h ⟨i, b⟩ (Finset.mem_univ _))

/-- Closedness of the set of $\varepsilon$-mixed Nash equilibria. -/
theorem isClosed_setOf_isEpsMixedNashEquilibrium (u : ι → (∀ j, A j) → ℝ) (ε : ℝ) :
    IsClosed {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsEpsMixedNashEquilibrium u ε σ} := by
  have heq :
      {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsEpsMixedNashEquilibrium u ε σ} =
      ⋂ (p : Σ i : ι, A i),
        {σ | mixedPayoff u p.1 (Function.update σ p.1 (.single p.2)) ≤
          mixedPayoff u p.1 σ + ε} := by
    ext σ
    simp only [Set.mem_ofPred_eq, isEpsMixedNashEquilibrium_iff_forall_pure, Set.mem_iInter]
    exact ⟨fun h ⟨i, b⟩ ↦ h i b, fun h i b ↦ h ⟨i, b⟩⟩
  rw [heq]
  refine isClosed_iInter fun p ↦
    isClosed_le ?_ ((continuous_mixedPayoff u p.1).add continuous_const)
  refine (continuous_mixedPayoff u p.1).comp (continuous_pi fun j ↦ ?_)
  by_cases hjp : j = p.1
  · subst hjp; simpa using continuous_const
  · simpa [Function.update_of_ne hjp] using continuous_apply j

private lemma isCompact_univ_stdSimplex {X : Type*} [Finite X] :
    IsCompact (Set.univ : Set (Convexity.StdSimplex ℝ X)) := by
  have := Fintype.ofFinite X
  let f : Convexity.StdSimplex ℝ X → (X → ℝ) := fun s ↦ (⇑s.weights : X → ℝ)
  have hemb : Topology.IsClosedEmbedding f :=
    Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ X
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (s.nonneg x)]
    calc
      s.weights x ≤ ∑ y : X, s.weights y :=
        Finset.single_le_sum (fun y _ ↦ s.nonneg y) (Finset.mem_univ x)
      _ = 1 := stdSimplex_sum_weights s
  have hcomp_range : IsCompact (Set.range f) :=
    Metric.isCompact_of_isClosed_isBounded hemb.isClosed_range hbdd
  have hpre : f ⁻¹' Set.range f = Set.univ := Set.preimage_range f
  rw [← hpre]
  exact hemb.isCompact_preimage hcomp_range

private lemma isCompact_univ_mixedProfile_finite {κ : Type*}
    {B : κ → Type*} [∀ i, Finite (B i)] :
    IsCompact (Set.univ : Set (∀ j, Convexity.StdSimplex ℝ (B j))) := by
  have hpi : (Set.univ : Set (∀ j, Convexity.StdSimplex ℝ (B j))) =
      Set.pi Set.univ fun _ ↦ Set.univ := by
    ext σ; simp
  rw [hpi]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_stdSimplex

/-- Compactness of the set of $\varepsilon$-mixed Nash equilibria. -/
theorem isCompact_setOf_isEpsMixedNashEquilibrium (u : ι → (∀ j, A j) → ℝ) (ε : ℝ) :
    IsCompact {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsEpsMixedNashEquilibrium u ε σ} :=
  isCompact_univ_mixedProfile_finite.of_isClosed_subset
    (isClosed_setOf_isEpsMixedNashEquilibrium u ε) (Set.subset_univ _)

/-- Nonemptiness of the set of $\varepsilon$-mixed Nash equilibria for every $\varepsilon \ge 0$
when every player has at least one pure action. -/
theorem nonempty_setOf_isEpsMixedNashEquilibrium [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsEpsMixedNashEquilibrium u ε σ}.Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_isMixedNashEquilibrium u
  exact ⟨σ, (isEpsMixedNashEquilibrium_zero_iff.mpr hσ).mono hε⟩

/-- Upper hemicontinuity of the $\varepsilon$-mixed Nash equilibrium correspondence
$\varepsilon \mapsto \{\sigma \in \prod_j \Delta(A_j) \mid
\text{IsEpsMixedNashEquilibrium } u\ \varepsilon\ \sigma\}$. -/
theorem upperHemicontinuous_setOf_isEpsMixedNashEquilibrium (u : ι → (∀ j, A j) → ℝ) :
    UpperHemicontinuous
      (fun ε : ℝ ↦
        {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsEpsMixedNashEquilibrium u ε σ}) := by
  have : CompactSpace (∀ j, Convexity.StdSimplex ℝ (A j)) :=
    isCompact_univ_iff.mp isCompact_univ_mixedProfile_finite
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro ε₀ U hU hsub
  let G : Set (ℝ × ∀ j, Convexity.StdSimplex ℝ (A j)) :=
    {p | IsEpsMixedNashEquilibrium u p.1 p.2}
  have hG_closed : IsClosed G := by
    have heq : G = ⋂ (q : Σ i : ι, A i),
        {p : ℝ × ∀ j, Convexity.StdSimplex ℝ (A j) |
          mixedPayoff u q.1 (Function.update p.2 q.1 (.single q.2)) ≤
            mixedPayoff u q.1 p.2 + p.1} := by
      ext ⟨ε, σ⟩
      simp only [G, Set.mem_ofPred_eq, isEpsMixedNashEquilibrium_iff_forall_pure, Set.mem_iInter]
      exact ⟨fun h ⟨i, b⟩ ↦ h i b, fun h i b ↦ h ⟨i, b⟩⟩
    rw [heq]
    refine isClosed_iInter fun q ↦ isClosed_le ?_ ?_
    · refine (continuous_mixedPayoff u q.1).comp (continuous_pi fun j ↦ ?_)
      by_cases hjq : j = q.1
      · subst hjq; simpa using continuous_const
      · have hcont : Continuous (fun p : ℝ × ∀ k, Convexity.StdSimplex ℝ (A k) ↦ p.2 j) :=
          (continuous_apply j).comp continuous_snd
        simpa [Function.update_of_ne hjq] using hcont
    · exact ((continuous_mixedPayoff u q.1).comp continuous_snd).add continuous_fst
  let K : Set (ℝ × ∀ j, Convexity.StdSimplex ℝ (A j)) := G ∩ (Set.univ ×ˢ Uᶜ)
  have hK_closed : IsClosed K := hG_closed.inter (isClosed_univ.prod hU.isClosed_compl)
  have hfst_closed : IsClosed (Prod.fst '' K) :=
    isClosedMap_fst_of_compactSpace K hK_closed
  have hnot_mem : ε₀ ∉ Prod.fst '' K := by
    rintro ⟨⟨ε, σ⟩, ⟨hmemG, _, hnotU⟩, rfl⟩
    exact hnotU (hsub hmemG)
  filter_upwards [hfst_closed.isOpen_compl.mem_nhds hnot_mem] with ε hε σ hσ
  by_contra hnotU
  exact hε ⟨(ε, σ), ⟨hσ, trivial, hnotU⟩, rfl⟩

private lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.sup' hs (fun a ↦ f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a s).sup' hs (fun b ↦ f b x)) =
          fun x ↦ f a x ⊔ s.sup' hs' (fun b ↦ f b x) := by
        ext x; exact Finset.sup'_insert (f := fun b ↦ f b x) hs'
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih hs' fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `regretDeviationFunction u` on $\prod_j \Delta(A_j)$. -/
theorem continuous_regretDeviationFunction (u : ι → (∀ j, A j) → ℝ) :
    Continuous (regretDeviationFunction u) := by
  classical
  unfold regretDeviationFunction
  by_cases hne : Nonempty (Σ i : ι, A i)
  · simp only [hne, ↓reduceDIte]
    apply Continuous.neg
    refine continuous_finset_sup' Finset.univ Finset.univ_nonempty _ fun p _ ↦ ?_
    apply Continuous.sub _ (continuous_mixedPayoff u p.1)
    refine (continuous_mixedPayoff u p.1).comp (continuous_pi fun j ↦ ?_)
    by_cases hjp : j = p.1
    · subst hjp; simpa using continuous_const
    · simpa [Function.update_of_ne hjp] using continuous_apply j
  · simp only [hne, ↓reduceDIte]
    exact continuous_const

end MixedPotentialAndEquilibria

section SeparationWitnesses

/-- Two-player, two-action witness separating `IsNearPotential` (for `δ = 2`) from exact
potential games (`IsExactPotential`): Matching Pennies is a `2`-near-potential game (approximated
by the zero game) while admitting no exact potential. -/
theorem exists_nontrivial_isNearPotential_not_exists_isExactPotential :
    ∃ (u : Fin 2 → (Fin 2 → Fin 2) → ℝ),
      IsNearPotential u 2 ∧ ¬ ∃ Φ : (Fin 2 → Fin 2) → ℝ, IsExactPotential u Φ := by
  refine ⟨matchingPenniesPayoff, ?_, not_exists_isExactPotential_matchingPennies⟩
  refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ by simp, ?_⟩
  rw [maxPairwiseDiff_le_iff]
  intro i a a'
  have ha0 : a 0 = 0 ∨ a 0 = 1 := by
    rcases a 0 with ⟨_ | _ | _, hlt⟩ <;> simp at hlt ⊢
  have ha1 : a 1 = 0 ∨ a 1 = 1 := by
    rcases a 1 with ⟨_ | _ | _, hlt⟩ <;> simp at hlt ⊢
  fin_cases i <;> fin_cases a' <;>
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;>
    simp [matchingPenniesPayoff_def, h0, h1] <;>
    norm_num

/-- Two-player, two-action witness separating `IsEpsMixedNashEquilibrium` from exact
`IsMixedNashEquilibrium`: in Matching Pennies, pure profile `(0, 0)` is a `2`-mixed Nash
equilibrium that is not an exact mixed Nash equilibrium. -/
theorem exists_nontrivial_isEpsMixedNashEquilibrium_not_isMixedNashEquilibrium :
    ∃ (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)),
      IsEpsMixedNashEquilibrium u 2 σ ∧ ¬ IsMixedNashEquilibrium u σ := by
  let σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) := fun _ ↦ Convexity.StdSimplex.single 0
  refine ⟨matchingPenniesPayoff, σ, ?_, not_isMixedNashEquilibrium_single_matchingPennies 0⟩
  rw [isEpsMixedNashEquilibrium_iff_forall_pure]
  intro i b
  have hupd : ∀ (k : Fin 2) (c : Fin 2),
      Function.update σ k (.single c) = fun j ↦
        Convexity.StdSimplex.single (Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) k c j) := by
    intro k c
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [σ]
    · simp [σ, Function.update_of_ne hjk]
  rw [hupd i b]
  change mixedPayoff matchingPenniesPayoff i
      (fun j ↦ Convexity.StdSimplex.single
        (Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) i b j)) ≤
    mixedPayoff matchingPenniesPayoff i (fun j ↦ Convexity.StdSimplex.single (0 : Fin 2)) + 2
  rw [mixedPayoff_single, mixedPayoff_single]
  fin_cases i <;> fin_cases b <;>
    simp [matchingPenniesPayoff_def] <;>
    norm_num

end SeparationWitnesses

end GameTheory
