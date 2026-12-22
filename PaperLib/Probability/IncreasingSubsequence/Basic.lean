module

public import PaperLib.Order.Monotone.ErdosSzekeres
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.Permuton.Empirical
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Longest Increasing Subsequences, Planar Sampling, and the Deuschel–Zeitouni Variational Constant

Standard Lean axioms for longest increasing subsequences of permutations and inhomogeneous planar
point configurations on $[0, 1]^2$:

1. **Permutation subsequences and Erdős–Szekeres duality**: canonical definitions `Equiv.Perm.lis`,
   `Equiv.Perm.lds`, and `Equiv.Perm.uniformExpectedLis` ($\ell_N$), inversion and reversal
   symmetries, the Erdős–Szekeres inequality $N \le \mathrm{LIS}(\sigma)\,\mathrm{LDS}(\sigma)$
   (deduced from `PaperLib.Order.Monotone.ErdosSzekeres`),
   the unconditional lower bound $\sqrt{N} \le \ell_N$, and exact small-$N$ values
   $\ell_0 = 0$, $\ell_1 = 1$, $\ell_2 = 3/2$.
2. **Planar increasing subsets and rank-permutation sampling**:
   `ProbabilityTheory.closedUnitSquare`, `ProbabilityTheory.finPointPerm`,
   `ProbabilityTheory.finPointLIS`, `ProbabilityTheory.unitSquareSamplePerm`, measurability, and
   coincidence of planar and permutation LIS under `ProbabilityTheory.IsDistinctCoords`.
3. **Smooth positive square densities and the variational functional**:
   `ProbabilityTheory.IsCb1PosSquareDensity`, `ProbabilityTheory.unitSquareDensityMeasure`, and
   `ProbabilityTheory.variationalSquareLISConst` ($K_\rho$), including atomless marginals,
   almost-sure distinctness of coordinates, two-sided bounds $2\sqrt{c} \le K_\rho \le 2\sqrt{M}$,
   strict positivity $K_\rho > 0$, exact evaluation $K_1 = 2$ for the unit density, and sharpness
   witnesses at $\rho \equiv 0$ ($K_0 = 0$) and at the diagonal singular measure
   `ProbabilityTheory.unitSquareDiagMeasure` (where `finPointLIS X = N` almost surely and no
   $\sqrt{N}$-rescaled convergence in probability holds).

## Main declarations

- `Equiv.Perm.lis`, `Equiv.Perm.lds`, `Equiv.Perm.le_lis_mul_lds`,
  `Equiv.Perm.uniformExpectedLis`, `Equiv.Perm.sqrt_le_uniformExpectedLis`,
  `Equiv.Perm.uniformExpectedLis_zero`, `Equiv.Perm.uniformExpectedLis_one`,
  `Equiv.Perm.uniformExpectedLis_two`.
- `ProbabilityTheory.closedUnitSquare`, `ProbabilityTheory.finPointPerm`,
  `ProbabilityTheory.IsPlanarIncreasingFinset`,
  `ProbabilityTheory.finPointLIS`, `ProbabilityTheory.lis_finPointPerm_eq_finPointLIS`,
  `ProbabilityTheory.unitSquareSamplePerm`.
- `ProbabilityTheory.IsCb1PosSquareDensity`, `ProbabilityTheory.unitSquareDensityMeasure`,
  `ProbabilityTheory.IsCb1PosSquareDensity.isProbabilityMeasure_unitSquareDensityMeasure`,
  `ProbabilityTheory.IsCb1PosSquareDensity.ae_isDistinctCoords`,
  `ProbabilityTheory.variationalSquareLISConst`,
  `ProbabilityTheory.IsCb1PosSquareDensity.two_mul_sqrt_le_variationalSquareLISConst`,
  `ProbabilityTheory.IsCb1PosSquareDensity.variationalSquareLISConst_pos`,
  `ProbabilityTheory.variationalSquareLISConst_one`,
  `ProbabilityTheory.variationalSquareLISConst_zero`,
  `ProbabilityTheory.unitSquareDiagMeasure`,
  `ProbabilityTheory.ae_finPointLIS_eq_of_unitSquareDiagMeasure`,
  `ProbabilityTheory.not_tendsto_measureReal_abs_finPointLIS_div_sqrt_sub_unitSquareDiagMeasure`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Equiv.Perm

section PermSubsequences

variable {N : ℕ}

/-- The length $\mathrm{LIS}(\sigma)$ of the longest increasing subsequence of
$\sigma \in \mathfrak{S}_N$. -/
def lis (σ : Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun s : Finset (Fin N) ↦ ∀ i ∈ s, ∀ j ∈ s, i < j → σ i < σ j).sup
    Finset.card

/-- The length $\mathrm{LDS}(\sigma)$ of the longest decreasing subsequence of
$\sigma \in \mathfrak{S}_N$. -/
def lds (σ : Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun s : Finset (Fin N) ↦ ∀ i ∈ s, ∀ j ∈ s, i < j → σ j < σ i).sup
    Finset.card

lemma lis_def (σ : Perm (Fin N)) :
    σ.lis = (Finset.univ.filter fun s : Finset (Fin N) ↦
      ∀ i ∈ s, ∀ j ∈ s, i < j → σ i < σ j).sup Finset.card := rfl

lemma lds_def (σ : Perm (Fin N)) :
    σ.lds = (Finset.univ.filter fun s : Finset (Fin N) ↦
      ∀ i ∈ s, ∀ j ∈ s, i < j → σ j < σ i).sup Finset.card := rfl

lemma card_le_lis {σ : Perm (Fin N)} {s : Finset (Fin N)}
    (hs : StrictMonoOn σ (s : Set (Fin N))) : s.card ≤ σ.lis :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi _ hj h ↦ hs hi hj h⟩)

lemma card_le_lds {σ : Perm (Fin N)} {s : Finset (Fin N)}
    (hs : StrictAntiOn σ (s : Set (Fin N))) : s.card ≤ σ.lds :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi _ hj h ↦ hs hi hj h⟩)

/-- Every $\sigma \in \mathfrak{S}_N$ admits a strictly increasing subset attaining `σ.lis`. -/
theorem exists_card_eq_lis (σ : Perm (Fin N)) :
    ∃ s : Finset (Fin N), StrictMonoOn σ (s : Set (Fin N)) ∧ s.card = σ.lis := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter fun s : Finset (Fin N) ↦ ∀ i ∈ s, ∀ j ∈ s, i < j → σ i < σ j)
    ⟨∅, by simp⟩ Finset.card
  exact ⟨s, fun _ hi _ hj h ↦ (Finset.mem_filter.mp hs).2 _ hi _ hj h, hcard.symm⟩

/-- Every $\sigma \in \mathfrak{S}_N$ admits a strictly decreasing subset attaining `σ.lds`. -/
theorem exists_card_eq_lds (σ : Perm (Fin N)) :
    ∃ s : Finset (Fin N), StrictAntiOn σ (s : Set (Fin N)) ∧ s.card = σ.lds := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter fun s : Finset (Fin N) ↦ ∀ i ∈ s, ∀ j ∈ s, i < j → σ j < σ i)
    ⟨∅, by simp⟩ Finset.card
  exact ⟨s, fun _ hi _ hj h ↦ (Finset.mem_filter.mp hs).2 _ hi _ hj h, hcard.symm⟩

lemma lis_le {σ : Perm (Fin N)} {k : ℕ}
    (h : ∀ s : Finset (Fin N), StrictMonoOn σ (s : Set (Fin N)) → s.card ≤ k) :
    σ.lis ≤ k := by
  obtain ⟨s, hs, hcard⟩ := σ.exists_card_eq_lis
  exact hcard ▸ h s hs

/-- For every $\sigma \in \mathfrak{S}_N$, $\mathrm{LIS}(\sigma) \le N$. -/
theorem lis_le_card (σ : Perm (Fin N)) : σ.lis ≤ N :=
  lis_le fun s _ ↦ s.card_le_univ.trans (by simp)

@[simp] theorem lis_zero (σ : Perm (Fin 0)) : σ.lis = 0 :=
  Nat.eq_zero_of_le_zero σ.lis_le_card

/-- For $N > 0$ and $\sigma \in \mathfrak{S}_N$, $\mathrm{LIS}(\sigma) > 0$. -/
theorem lis_pos (hN : 0 < N) (σ : Perm (Fin N)) : 0 < σ.lis :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one
    (by simpa using card_le_lis (σ := σ) (s := {⟨0, hN⟩}) (by simp))

@[simp] theorem lis_one_fin (σ : Perm (Fin 1)) : σ.lis = 1 :=
  le_antisymm σ.lis_le_card (lis_pos Nat.one_pos σ)

@[simp] theorem lis_one (N : ℕ) : (1 : Perm (Fin N)).lis = N :=
  le_antisymm (lis_le_card _) (by simpa using (card_le_lis (σ := (1 : Perm (Fin N)))
    (s := Finset.univ) fun _ _ _ _ hij ↦ hij))

/-- Group inversion preserves `Equiv.Perm.lis`. -/
@[simp]
theorem lis_inv (σ : Perm (Fin N)) : σ⁻¹.lis = σ.lis := by
  have hle : ∀ τ : Perm (Fin N), τ.lis ≤ τ⁻¹.lis := fun τ ↦ by
    obtain ⟨s, hs, hcard⟩ := τ.exists_card_eq_lis
    refine hcard ▸ (Finset.card_map τ.toEmbedding).symm.trans_le
      (card_le_lis fun a ha b hb hab ↦ ?_)
    rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩; rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
    change τ.symm (τ i) < τ.symm (τ j)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_contra hji
    exact (not_lt.mp hji).eq_or_lt.elim (fun h ↦ lt_irrefl _ (h ▸ hab))
      fun h ↦ lt_asymm hab (hs hj hi h)
  exact le_antisymm (by simpa using hle σ⁻¹) (hle σ)

/-- Precomposing $\sigma$ with `Fin.revPerm` exchanges `lds` and `lis`. -/
theorem lds_eq_lis_mul_revPerm (σ : Perm (Fin N)) :
    σ.lds = (σ * Fin.revPerm).lis := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hcard⟩ := σ.exists_card_eq_lds
    refine hcard ▸ (Finset.card_map Fin.revPerm.toEmbedding).symm.trans_le
      (card_le_lis fun a ha b hb hab ↦ ?_)
    rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩; rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
    simpa [Perm.mul_apply] using hs hj hi (Fin.rev_lt_rev.mp hab)
  · obtain ⟨s, hs, hcard⟩ := (σ * Fin.revPerm).exists_card_eq_lis
    refine hcard ▸ (Finset.card_map Fin.revPerm.toEmbedding).symm.trans_le
      (card_le_lds fun a ha b hb hab ↦ ?_)
    rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩; rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
    simpa [Perm.mul_apply] using hs hj hi (Fin.rev_lt_rev.mp hab)

/-- Equivalence between subset and sequence formulations of `Equiv.Perm.lis`:
$k \le \mathrm{LIS}(\sigma)$ iff there exist $i_1 < \dots < i_k$ in $\mathrm{Fin}\, N$ with
$\sigma(i_1) < \dots < \sigma(i_k)$. -/
theorem le_lis_iff_exists_strictMono (σ : Perm (Fin N)) (k : ℕ) :
    k ≤ σ.lis ↔ ∃ idx : Fin k → Fin N, StrictMono idx ∧ StrictMono (σ ∘ idx) := by
  constructor
  · intro hk
    obtain ⟨t, ht, hcard⟩ := σ.exists_card_eq_lis
    obtain ⟨s, hst, hsk⟩ := Finset.exists_subset_card_eq (hcard ▸ hk)
    let e := s.orderIsoOfFin hsk
    exact ⟨fun r ↦ (e r).val, fun _ _ hab ↦ e.strictMono hab,
      fun a b hab ↦ ht (hst (e a).property) (hst (e b).property) (e.strictMono hab)⟩
  · rintro ⟨idx, hidx, hσidx⟩
    have hle := card_le_lis (σ := σ) (s := Finset.univ.image idx) fun _ ha _ hb hab ↦ by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, rfl⟩; exact hσidx (hidx.lt_iff_lt.mp hab)
    rwa [Finset.card_image_of_injective _ hidx.injective, Finset.card_fin] at hle

/-- Erdős–Szekeres product inequality: $N \le \mathrm{LIS}(\sigma) \cdot \mathrm{LDS}(\sigma)$
for every $\sigma \in \mathfrak{S}_N$. -/
theorem le_lis_mul_lds (σ : Perm (Fin N)) : N ≤ σ.lis * σ.lds := by
  by_contra! hlt
  rcases exists_strictMono_or_strictAnti_succ_of_injective_of_le (Nat.succ_le_of_lt hlt)
      σ.injective with ⟨g, hg⟩ | ⟨h, hh⟩
  · have hle := card_le_lis (σ := σ) (s := Finset.univ.map g.toEmbedding) fun _ ha _ hb hab ↦ by
      rcases Finset.mem_map.mp ha with ⟨i, -, rfl⟩; rcases Finset.mem_map.mp hb with ⟨j, -, rfl⟩
      exact hg (g.lt_iff_lt.mp hab)
    simp at hle
  · have hle := card_le_lds (σ := σ) (s := Finset.univ.map h.toEmbedding) fun _ ha _ hb hab ↦ by
      rcases Finset.mem_map.mp ha with ⟨i, -, rfl⟩; rcases Finset.mem_map.mp hb with ⟨j, -, rfl⟩
      exact hh (h.lt_iff_lt.mp hab)
    simp at hle

/-- The expected length $\ell_N = \mathbb{E}[\mathrm{LIS}(\sigma_N)]$ of the longest increasing
subsequence of a uniformly random permutation $\sigma_N \in \mathfrak{S}_N$. -/
noncomputable def uniformExpectedLis (N : ℕ) : ℝ :=
  ∫ σ, (σ.lis : ℝ) ∂(@uniformMeasure (Fin N) ⊤)

lemma uniformExpectedLis_def (N : ℕ) :
    uniformExpectedLis N = ∫ σ, (σ.lis : ℝ) ∂(@uniformMeasure (Fin N) ⊤) := rfl

/-- Explicit finite-average formula $\ell_N = (N!)^{-1} \sum_{\sigma \in \mathfrak{S}_N}
\mathrm{LIS}(\sigma)$. -/
theorem uniformExpectedLis_eq_sum_div (N : ℕ) :
    uniformExpectedLis N = (∑ σ : Perm (Fin N), (σ.lis : ℝ)) / N.factorial := by
  let ms : MeasurableSpace (Perm (Fin N)) := ⊤
  have hsing : @MeasurableSingletonClass (Perm (Fin N)) ms := ⟨fun _ ↦ trivial⟩
  simpa [uniformExpectedLis, Fintype.card_fin, smul_eq_mul, div_eq_inv_mul] using
    @integral_uniformMeasure (Fin N) ℝ _ _ ms hsing _ _ _ (fun σ ↦ (σ.lis : ℝ))

/-- Agreement of `uniformExpectedLis N` with the integral over `Equiv.Perm.uniformMeasure (Fin N)`
for any measurable space structure on `Perm (Fin N)` having measurable singletons. -/
theorem integral_lis_uniformMeasure [MeasurableSpace (Perm (Fin N))]
    [MeasurableSingletonClass (Perm (Fin N))] :
    ∫ σ, (σ.lis : ℝ) ∂(uniformMeasure (Fin N)) = uniformExpectedLis N := by
  rw [integral_uniformMeasure, Fintype.card_fin, smul_eq_mul, uniformExpectedLis_eq_sum_div,
    div_eq_inv_mul]

/-- The expected Ulam length $\ell_N$ is nonnegative for every $N \in \mathbb{N}$. -/
theorem uniformExpectedLis_nonneg (N : ℕ) : 0 ≤ uniformExpectedLis N := by
  rw [uniformExpectedLis_eq_sum_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For every $N \in \mathbb{N}$, $\ell_N \le N$. -/
theorem uniformExpectedLis_le (N : ℕ) : uniformExpectedLis N ≤ N := by
  rw [uniformExpectedLis_eq_sum_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))]
  have hsum : ∑ σ : Perm (Fin N), (σ.lis : ℝ) ≤ ∑ _σ : Perm (Fin N), (N : ℝ) :=
    Finset.sum_le_sum fun σ _ ↦ Nat.cast_le.mpr σ.lis_le_card
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] using hsum

/-- Unconditional Ulam lower bound: $\sqrt{N} \le \ell_N$ for every $N \in \mathbb{N}$. -/
theorem sqrt_le_uniformExpectedLis (N : ℕ) : Real.sqrt (N : ℝ) ≤ uniformExpectedLis N := by
  have hpoint : ∀ σ : Perm (Fin N), 2 * Real.sqrt N ≤ (σ.lis : ℝ) + (σ.lds : ℝ) := fun σ ↦
    (abs_le_of_sq_le_sq' (by
      have hes : (N : ℝ) ≤ (σ.lis : ℝ) * (σ.lds : ℝ) := by exact_mod_cast σ.le_lis_mul_lds
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      nlinarith [sq_nonneg ((σ.lis : ℝ) - (σ.lds : ℝ))]) (by positivity)).2
  have hsum_lds : (∑ σ : Perm (Fin N), (σ.lds : ℝ)) = ∑ σ : Perm (Fin N), (σ.lis : ℝ) := by
    simp_rw [lds_eq_lis_mul_revPerm]
    exact Equiv.sum_comp (Equiv.mulRight Fin.revPerm) (fun σ ↦ (σ.lis : ℝ))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦ hpoint σ
  rw [Finset.sum_add_distrib, hsum_lds, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [uniformExpectedLis_eq_sum_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))]
  linarith

@[simp]
theorem uniformExpectedLis_zero : uniformExpectedLis 0 = 0 := by
  rw [uniformExpectedLis_eq_sum_div]; simp

@[simp]
theorem uniformExpectedLis_one : uniformExpectedLis 1 = 1 := by
  rw [uniformExpectedLis_eq_sum_div]; simp

/-- Exact small-$N$ evaluation $\ell_2 = 3/2$. -/
theorem uniformExpectedLis_two : uniformExpectedLis 2 = 3 / 2 := by
  have hrev_ne : (Fin.revPerm : Perm (Fin 2)) ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun σ : Perm (Fin 2) ↦ σ 0) h; revert h0; decide
  have huniv : (Finset.univ : Finset (Perm (Fin 2))) = {1, Fin.revPerm} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_pair hrev_ne.symm]
      decide)).symm
  have hrev_lis : (Fin.revPerm : Perm (Fin 2)).lis = 1 := by
    refine le_antisymm (lis_le fun s hs ↦ ?_) (lis_pos (by decide) _)
    by_contra hgt
    have hcard : s.card = 2 := le_antisymm (s.card_le_univ.trans (by simp)) (by omega)
    have hs_univ : s = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ s) (by simp [hcard])
    have h01 := hs (hs_univ ▸ Finset.mem_univ (0 : Fin 2))
      (hs_univ ▸ Finset.mem_univ (1 : Fin 2)) (by decide)
    revert h01; decide
  rw [uniformExpectedLis_eq_sum_div, huniv, Finset.sum_pair hrev_ne.symm, lis_one, hrev_lis]
  norm_num [Nat.factorial]

end PermSubsequences
end Equiv.Perm

namespace ProbabilityTheory

/-! ### Planar increasing subsets, rank permutations, and smooth positive square densities -/
section PlanarSampling
variable {N : ℕ}
/-- The closed unit square $[0, 1]^2 = [0, 1] \times [0, 1] \subset \mathbb{R}^2$. -/
def closedUnitSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

lemma closedUnitSquare_def : closedUnitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := rfl

@[simp]
lemma mem_closedUnitSquare {p : ℝ × ℝ} :
    p ∈ closedUnitSquare ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp only [closedUnitSquare, mem_prod, mem_Icc]

lemma isCompact_closedUnitSquare : IsCompact closedUnitSquare := isCompact_Icc.prod isCompact_Icc

lemma isClosed_closedUnitSquare : IsClosed closedUnitSquare := isCompact_closedUnitSquare.isClosed

lemma measurableSet_closedUnitSquare : MeasurableSet closedUnitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

@[simp]
lemma volume_closedUnitSquare : volume closedUnitSquare = 1 := by
  rw [closedUnitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num

/-- A finite subset $s \subseteq \iota$ is planar increasing for $X : \iota \to \mathbb{R}^2$ if
every pair of distinct indices in $s$ is strictly comparable in both coordinates. -/
def IsPlanarIncreasingFinset {ι : Type*} (X : ι → ℝ × ℝ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    ((X i).1 < (X j).1 ∧ (X i).2 < (X j).2) ∨ ((X j).1 < (X i).1 ∧ (X j).2 < (X i).2)

lemma isPlanarIncreasingFinset_def {ι : Type*} (X : ι → ℝ × ℝ) (s : Finset ι) :
    IsPlanarIncreasingFinset X s = ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ((X i).1 < (X j).1 ∧ (X i).2 < (X j).2) ∨ ((X j).1 < (X i).1 ∧ (X j).2 < (X i).2) :=
  rfl

@[simp]
lemma isPlanarIncreasingFinset_iff {ι : Type*} (X : ι → ℝ × ℝ) (s : Finset ι) :
    IsPlanarIncreasingFinset X s ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ((X i).1 < (X j).1 ∧ (X i).2 < (X j).2) ∨ ((X j).1 < (X i).1 ∧ (X j).2 < (X i).2) :=
  Iff.rfl

/-- The planar longest increasing subsequence length $\mathrm{LIS}_{\mathrm{pt}}(X_0, \dots,
X_{N-1})$. -/
noncomputable def finPointLIS (X : Fin N → ℝ × ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsPlanarIncreasingFinset X)).sup Finset.card

lemma finPointLIS_def (X : Fin N → ℝ × ℝ) :
    finPointLIS X = by
      classical
      exact (Finset.univ.filter (IsPlanarIncreasingFinset X)).sup Finset.card :=
  rfl

lemma card_le_finPointLIS {X : Fin N → ℝ × ℝ} {s : Finset (Fin N)}
    (hs : IsPlanarIncreasingFinset X s) : s.card ≤ finPointLIS X := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

lemma exists_planarIncreasingFinset_card_eq (X : Fin N → ℝ × ℝ) :
    ∃ s : Finset (Fin N), IsPlanarIncreasingFinset X s ∧ s.card = finPointLIS X := by
  classical
  obtain ⟨s, hs, hcard⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter (IsPlanarIncreasingFinset X))
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩ Finset.card
  exact ⟨s, (Finset.mem_filter.mp hs).2, hcard.symm⟩

lemma finPointLIS_le_card (X : Fin N → ℝ × ℝ) : finPointLIS X ≤ N := by
  obtain ⟨s, -, hcard⟩ := exists_planarIncreasingFinset_card_eq X
  exact hcard ▸ s.card_le_univ.trans (by simp)

/-- The planar rank permutation $\mathrm{Perm}(X_0, \dots, X_{N-1}) \in \mathfrak{S}_N$ mapping
each $x$-rank to its corresponding $y$-rank. -/
noncomputable def finPointPerm (X : Fin N → ℝ × ℝ) : Equiv.Perm (Fin N) :=
  (Tuple.sort (fun i ↦ (X i).2))⁻¹ * Tuple.sort (fun i ↦ (X i).1)

lemma finPointPerm_def (X : Fin N → ℝ × ℝ) :
    finPointPerm X = (Tuple.sort (fun i ↦ (X i).2))⁻¹ * Tuple.sort (fun i ↦ (X i).1) := rfl

@[simp]
lemma finPointPerm_apply (X : Fin N → ℝ × ℝ) (r : Fin N) :
    finPointPerm X r = (Tuple.sort (fun i ↦ (X i).2)).symm (Tuple.sort (fun i ↦ (X i).1) r) := rfl

/-- When $X$ has distinct $x$- and $y$-coordinates (`IsDistinctCoords X`), the permutation LIS of
`finPointPerm X` coincides with the planar LIS `finPointLIS X`. -/
theorem lis_finPointPerm_eq_finPointLIS {X : Fin N → ℝ × ℝ} (hX : IsDistinctCoords X) :
    (finPointPerm X).lis = finPointLIS X := by
  let α := Tuple.sort (fun i ↦ (X i).1)
  let β := Tuple.sort (fun i ↦ (X i).2)
  have hx : StrictMono ((fun i ↦ (X i).1) ∘ α) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hX.fst.comp α.injective)
  have hy : StrictMono ((fun i ↦ (X i).2) ∘ β) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hX.snd.comp β.injective)
  have hrel : ∀ r₁ r₂ : Fin N,
      ((X (α r₁)).1 < (X (α r₂)).1 ∧ (X (α r₁)).2 < (X (α r₂)).2) ↔
        r₁ < r₂ ∧ finPointPerm X r₁ < finPointPerm X r₂ := fun r₁ r₂ ↦ by
    rw [← hx.lt_iff_lt, ← hy.lt_iff_lt]
    simp [finPointPerm_apply, α, β]
  apply le_antisymm
  · obtain ⟨s, hs, hcard⟩ := (finPointPerm X).exists_card_eq_lis
    rw [← hcard, ← Finset.card_map α.toEmbedding]
    refine card_le_finPointLIS fun _ ha _ hb hab ↦ ?_
    rcases Finset.mem_map.mp ha with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨r₂, hr₂, rfl⟩
    rcases lt_or_gt_of_ne (α.injective.ne_iff.mp hab) with hlt | hlt
    · exact Or.inl ((hrel r₁ r₂).mpr ⟨hlt, hs hr₁ hr₂ hlt⟩)
    · exact Or.inr ((hrel r₂ r₁).mpr ⟨hlt, hs hr₂ hr₁ hlt⟩)
  · obtain ⟨t, ht, hcard⟩ := exists_planarIncreasingFinset_card_eq X
    rw [← hcard, ← Finset.card_map α.symm.toEmbedding]
    refine Equiv.Perm.card_le_lis fun _ ha _ hb hab ↦ ?_
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h ↦ hab.ne (congrArg α.symm h)
    rcases ht i hi j hj hij with h | h
    · have h' : (X (α (α.symm i))).1 < (X (α (α.symm j))).1 ∧
          (X (α (α.symm i))).2 < (X (α (α.symm j))).2 := by simpa using h
      exact ((hrel _ _).mp h').2
    · have h' : (X (α (α.symm j))).1 < (X (α (α.symm i))).1 ∧
          (X (α (α.symm j))).2 < (X (α (α.symm i))).2 := by simpa using h
      exact (lt_asymm hab ((hrel _ _).mp h').1).elim

private lemma measurableSet_le_finPointLIS (k : ℕ) :
    MeasurableSet {X : Fin N → ℝ × ℝ | k ≤ finPointLIS X} := by
  classical
  rw [show {X : Fin N → ℝ × ℝ | k ≤ finPointLIS X} =
      ⋃ s ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun s ↦ k ≤ s.card),
        {X : Fin N → ℝ × ℝ | IsPlanarIncreasingFinset X s} by
    ext X
    simp only [mem_ofPred, mem_iUnion, Finset.mem_filter, Finset.mem_powerset, exists_prop]
    exact ⟨fun hk ↦ let ⟨s, hs, hcard⟩ := exists_planarIncreasingFinset_card_eq X
      ⟨s, ⟨Finset.subset_univ s, hcard.symm ▸ hk⟩, hs⟩,
      fun ⟨_, ⟨_, hcard⟩, hs⟩ ↦ hcard.trans (card_le_finPointLIS hs)⟩]
  refine Finset.measurableSet_biUnion _ fun s _ ↦ ?_
  rw [show {X : Fin N → ℝ × ℝ | IsPlanarIncreasingFinset X s} =
      ⋂ i ∈ s, ⋂ j ∈ s, ({X : Fin N → ℝ × ℝ | i = j} ∪
        ({X : Fin N → ℝ × ℝ | (X i).1 < (X j).1} ∩ {X : Fin N → ℝ × ℝ | (X i).2 < (X j).2}) ∪
        ({X : Fin N → ℝ × ℝ | (X j).1 < (X i).1} ∩ {X : Fin N → ℝ × ℝ | (X j).2 < (X i).2})) by
    ext X; simp [isPlanarIncreasingFinset_iff, imp_iff_not_or, or_assoc]]
  refine Finset.measurableSet_biInter s fun i _ ↦ Finset.measurableSet_biInter s fun j _ ↦ ?_
  have hx : ∀ r, Measurable (fun X : Fin N → ℝ × ℝ ↦ (X r).1) :=
    fun r ↦ measurable_fst.comp (measurable_pi_apply r)
  have hy : ∀ r, Measurable (fun X : Fin N → ℝ × ℝ ↦ (X r).2) :=
    fun r ↦ measurable_snd.comp (measurable_pi_apply r)
  exact ((MeasurableSet.const (i = j)).union
    ((measurableSet_lt (hx i) (hx j)).inter (measurableSet_lt (hy i) (hy j)))).union
    ((measurableSet_lt (hx j) (hx i)).inter (measurableSet_lt (hy j) (hy i)))

/-- The planar longest increasing subsequence functional `finPointLIS` is Borel measurable. -/
theorem measurable_finPointLIS : Measurable (finPointLIS : (Fin N → ℝ × ℝ) → ℕ) := by
  intro s _; rw [← biUnion_of_singleton s, preimage_iUnion₂]
  refine MeasurableSet.biUnion (to_countable s) fun k _ ↦ ?_
  rw [show (finPointLIS : (Fin N → ℝ × ℝ) → ℕ) ⁻¹' ({k} : Set ℕ) =
      {X : Fin N → ℝ × ℝ | k ≤ finPointLIS X} \ {X : Fin N → ℝ × ℝ | k + 1 ≤ finPointLIS X} by
    ext X; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred]; omega]
  exact (measurableSet_le_finPointLIS k).diff (measurableSet_le_finPointLIS (k + 1))

/-- Real-cast measurability of `finPointLIS`. -/
theorem measurable_real_finPointLIS : Measurable (fun X : Fin N → ℝ × ℝ ↦ (finPointLIS X : ℝ)) :=
  Measurable.of_discrete.comp measurable_finPointLIS

private lemma measurable_tupleSort_fin [MeasurableSpace (Equiv.Perm (Fin N))] :
    Measurable (Tuple.sort : (Fin N → ℝ) → Equiv.Perm (Fin N)) := by
  intro s _; rw [← biUnion_of_singleton s, preimage_iUnion₂]
  refine MeasurableSet.biUnion (to_countable s) fun σ _ ↦ ?_
  rw [show Tuple.sort ⁻¹' ({σ} : Set (Equiv.Perm (Fin N))) =
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≤ j), {f : Fin N → ℝ | f (σ i) ≤ f (σ j)}) ∩
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≤ j),
        ({f : Fin N → ℝ | f (σ i) = f (σ j)}ᶜ ∪ {f : Fin N → ℝ | σ i ≤ σ j})) by
    ext f
    simp [eq_comm (a := Tuple.sort f), Tuple.eq_sort_iff, Monotone, IsStable, imp_iff_not_or]]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl.union
        (MeasurableSet.const _))

/-- For any measurable space structure on `Equiv.Perm (Fin N)`, `finPointPerm` is measurable. -/
theorem measurable_finPointPerm [MeasurableSpace (Equiv.Perm (Fin N))] :
    Measurable (finPointPerm : (Fin N → ℝ × ℝ) → Equiv.Perm (Fin N)) := by
  intro s _; rw [← biUnion_of_singleton s, preimage_iUnion₂]
  refine MeasurableSet.biUnion (to_countable s) fun σ _ ↦ ?_
  let ms : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  have h1 := @measurable_tupleSort_fin N ms
  rw [show (finPointPerm : (Fin N → ℝ × ℝ) → Equiv.Perm (Fin N)) ⁻¹' {σ} =
      ⋃ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N), ⋃ (_ : p.2⁻¹ * p.1 = σ),
        (((fun X : Fin N → ℝ × ℝ ↦ fun i ↦ (X i).1) ⁻¹' (Tuple.sort ⁻¹' {p.1})) ∩
         ((fun X : Fin N → ℝ × ℝ ↦ fun i ↦ (X i).2) ⁻¹' (Tuple.sort ⁻¹' {p.2}))) by
    ext X; simp [finPointPerm]]
  refine MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
    ((measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
      (@h1 {p.1} trivial)).inter
    ((measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
      (@h1 {p.2} trivial))

/-- The sampled permutation law $\mathrm{Sample}_N(\mu) = \mathrm{Perm}_*(\mu^{\otimes N})$ on
`Equiv.Perm (Fin N)`. -/
noncomputable def unitSquareSamplePerm (N : ℕ) (μ : Measure (ℝ × ℝ))
    [MeasurableSpace (Equiv.Perm (Fin N))] : Measure (Equiv.Perm (Fin N)) :=
  (Measure.pi fun _ : Fin N ↦ μ).map finPointPerm

lemma unitSquareSamplePerm_def (N : ℕ) (μ : Measure (ℝ × ℝ))
    [MeasurableSpace (Equiv.Perm (Fin N))] :
    unitSquareSamplePerm N μ = (Measure.pi fun _ : Fin N ↦ μ).map finPointPerm := rfl

/-- When $\mu$ is a probability measure, `unitSquareSamplePerm N μ` is a probability measure. -/
instance instIsProbabilityMeasureUnitSquareSamplePerm (N : ℕ) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [MeasurableSpace (Equiv.Perm (Fin N))] :
    IsProbabilityMeasure (unitSquareSamplePerm N μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_finPointPerm.aemeasurable).mpr inferInstance

end PlanarSampling

section DensityAndVariational

/-- A function $\rho : \mathbb{R}^2 \to \mathbb{R}$ is a $C_b^1$ bounded-below probability density
on $[0, 1]^2$ if $\rho$ is $C^1$ on $[0, 1]^2$, bounded below by a positive constant on $[0, 1]^2$,
and integrates to $1$ over $[0, 1]^2$. (Compactness of $[0, 1]^2$ automatically makes $\rho$ and its
first derivatives bounded on $[0, 1]^2$.) -/
def IsCb1PosSquareDensity (ρ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ρ closedUnitSquare ∧
    (∃ c > 0, ∀ p ∈ closedUnitSquare, c ≤ ρ p) ∧
    ∫ p in closedUnitSquare, ρ p = 1

lemma isCb1PosSquareDensity_def (ρ : ℝ × ℝ → ℝ) :
    IsCb1PosSquareDensity ρ ↔ ContDiffOn ℝ 1 ρ closedUnitSquare ∧
      (∃ c > 0, ∀ p ∈ closedUnitSquare, c ≤ ρ p) ∧
      ∫ p in closedUnitSquare, ρ p = 1 := Iff.rfl

@[simp] lemma isCb1PosSquareDensity_iff (ρ : ℝ × ℝ → ℝ) :
    IsCb1PosSquareDensity ρ ↔ ContDiffOn ℝ 1 ρ closedUnitSquare ∧
      (∃ c > 0, ∀ p ∈ closedUnitSquare, c ≤ ρ p) ∧
      ∫ p in closedUnitSquare, ρ p = 1 := Iff.rfl

lemma IsCb1PosSquareDensity.contDiffOn {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) :
    ContDiffOn ℝ 1 ρ closedUnitSquare := hρ.1

lemma IsCb1PosSquareDensity.continuousOn {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) :
    ContinuousOn ρ closedUnitSquare := hρ.contDiffOn.continuousOn

lemma IsCb1PosSquareDensity.integrableOn {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) :
    IntegrableOn ρ closedUnitSquare volume :=
  hρ.continuousOn.integrableOn_compact isCompact_closedUnitSquare

lemma IsCb1PosSquareDensity.nonneg_on {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ)
    {p : ℝ × ℝ} (hp : p ∈ closedUnitSquare) : 0 ≤ ρ p := by
  obtain ⟨c, hc, hle⟩ := hρ.2.1; exact hc.le.trans (hle p hp)

/-- The constant function $1$ is a $C_b^1$ bounded-below probability density on $[0, 1]^2$. -/
theorem isCb1PosSquareDensity_one : IsCb1PosSquareDensity (fun _ ↦ 1) :=
  ⟨contDiffOn_const, ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩, by simp [Measure.real]⟩

/-- The probability measure $\mu_\rho$ on $\mathbb{R}^2$ having density $\rho$ with respect to
Lebesgue measure restricted to $[0, 1]^2$. -/
noncomputable def unitSquareDensityMeasure (ρ : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict closedUnitSquare).withDensity (fun p ↦ ENNReal.ofReal (ρ p))

lemma unitSquareDensityMeasure_def (ρ : ℝ × ℝ → ℝ) :
    unitSquareDensityMeasure ρ =
      (volume.restrict closedUnitSquare).withDensity (fun p ↦ ENNReal.ofReal (ρ p)) := rfl

@[simp] theorem unitSquareDensityMeasure_one :
    unitSquareDensityMeasure (fun _ ↦ 1) = volume.restrict closedUnitSquare := by
  simp [unitSquareDensityMeasure_def]

/-- For every $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$,
`unitSquareDensityMeasure ρ` is a probability measure. -/
theorem IsCb1PosSquareDensity.isProbabilityMeasure_unitSquareDensityMeasure {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    IsProbabilityMeasure (unitSquareDensityMeasure ρ) := by
  refine ⟨?_⟩
  rw [unitSquareDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ.integrableOn, hρ.2.2, ENNReal.ofReal_one]
  exact (ae_restrict_mem measurableSet_closedUnitSquare).mono fun p hp ↦ hρ.nonneg_on hp

/-- `unitSquareDensityMeasure ρ` assigns measure $0$ to the complement of $[0, 1]^2$. -/
theorem unitSquareDensityMeasure_compl_closedUnitSquare (ρ : ℝ × ℝ → ℝ) :
    unitSquareDensityMeasure ρ closedUnitSquareᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply_eq_zero' measurableSet_closedUnitSquare.nullMeasurableSet,
      compl_inter_self, measure_empty])

private lemma nullSingletonClass_map_unitSquareDensityMeasure {π : ℝ × ℝ → ℝ}
    (hπ : Measurable π) (hvol : ∀ x, volume (π ⁻¹' {x}) = 0) (ρ : ℝ × ℝ → ℝ) :
    NullSingletonClass ((unitSquareDensityMeasure ρ).map π) :=
  ⟨fun x ↦ by
    rw [Measure.map_apply hπ (measurableSet_singleton x)]
    exact withDensity_absolutelyContinuous _ _
      (nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans (hvol x).le))⟩

/-- The first-coordinate marginal of `unitSquareDensityMeasure ρ` has no atoms. -/
theorem nullSingletonClass_fst_unitSquareDensityMeasure (ρ : ℝ × ℝ → ℝ) :
    NullSingletonClass ((unitSquareDensityMeasure ρ).map Prod.fst) :=
  nullSingletonClass_map_unitSquareDensityMeasure measurable_fst (fun x ↦ by
    rw [show Prod.fst ⁻¹' ({x} : Set ℝ) = {x} ×ˢ univ by ext; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]) ρ

/-- The second-coordinate marginal of `unitSquareDensityMeasure ρ` has no atoms. -/
theorem nullSingletonClass_snd_unitSquareDensityMeasure (ρ : ℝ × ℝ → ℝ) :
    NullSingletonClass ((unitSquareDensityMeasure ρ).map Prod.snd) :=
  nullSingletonClass_map_unitSquareDensityMeasure measurable_snd (fun y ↦ by
    rw [show Prod.snd ⁻¹' ({y} : Set ℝ) = univ ×ˢ {y} by ext; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]) ρ

private lemma measurePreserving_eval_pair_fin {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun X : Fin N → α ↦ (X i, X j))
      (Measure.pi fun _ : Fin N ↦ μ) (μ.prod μ) where
  measurable := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  map_eq := by
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hA.prod hB)]
    let E : Fin N → Set α := fun k ↦ if k = i then A else if k = j then B else univ
    have hpre : (fun X : Fin N → α ↦ (X i, X j)) ⁻¹' (A ×ˢ B) = univ.pi E := by
      ext X; simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, true_implies, E]
      refine ⟨fun h k ↦ ?_, fun h ↦ ⟨by simpa [E] using h i, by simpa [E, hij.symm] using h j⟩⟩
      split_ifs with hki hkj
      · exact hki ▸ h.1
      · exact hkj ▸ h.2
      · trivial
    rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.prod_eq_one fun k hk ↦ by simp only [Finset.mem_erase] at hk; simp [E, hk.2.1, hk.1]]
    simp [E, hij.symm]

private lemma ae_injective_comp_of_nullSingleton {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {π : α → ℝ} (hπ : Measurable π)
    (hno : NullSingletonClass (μ.map π)) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin N ↦ μ), Function.Injective (fun i ↦ π (X i)) := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ ↦ hij
  · rw [eventually_iff, mem_ae_iff]
    have hmp := (MeasurePreserving.prod ⟨hπ, rfl⟩ ⟨hπ, rfl⟩).comp
      (measurePreserving_eval_pair_fin μ hij)
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [show {X : Fin N → α | π (X i) = π (X j) → i = j}ᶜ =
        (Prod.map π π ∘ fun X : Fin N → α ↦ (X i, X j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} by
      ext X; simp [hij], hmp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_apply hmeas]
    simp_rw [show ∀ x : ℝ, (μ.map π) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 from fun x ↦ by
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm],
        measure_singleton], lintegral_zero]

/-- Under $\mu_\rho^{\otimes N}$ for any $C_b^1$ bounded-below probability density $\rho$,
$N$ independent points almost surely have pairwise distinct $x$- and $y$-coordinates. -/
theorem IsCb1PosSquareDensity.ae_isDistinctCoords {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) (N : ℕ) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ), IsDistinctCoords X := by
  have := hρ.isProbabilityMeasure_unitSquareDensityMeasure
  exact ((ae_injective_comp_of_nullSingleton (unitSquareDensityMeasure ρ) measurable_fst
    (nullSingletonClass_fst_unitSquareDensityMeasure ρ)).and
    (ae_injective_comp_of_nullSingleton (unitSquareDensityMeasure ρ) measurable_snd
      (nullSingletonClass_snd_unitSquareDensityMeasure ρ))).mono fun X hX ↦
      (isDistinctCoords_def X).mpr hX

private lemma eq_uniformMeasure_of_singleton_eq {N : ℕ} [MeasurableSpace (Equiv.Perm (Fin N))]
    [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (ν : Measure (Equiv.Perm (Fin N))) [IsProbabilityMeasure ν]
    (hν : ∀ σ : Equiv.Perm (Fin N), ν {σ} = ν {1}) :
    ν = Equiv.Perm.uniformMeasure (Fin N) := by
  have huniv : (N.factorial : ℝ≥0∞) * ν {1} = 1 := by
    simpa [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_apply, hν,
      Fintype.card_perm, Fintype.card_fin] using
      congrArg (fun μ : Measure (Equiv.Perm (Fin N)) ↦ μ univ) ν.sum_smul_dirac
  have h1 : ν {1} = (N.factorial : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
      (ENNReal.natCast_ne_top N.factorial) (b := ν {1}), huniv, mul_one]
  rw [← ν.sum_smul_dirac, ← (Equiv.Perm.uniformMeasure (Fin N)).sum_smul_dirac]
  simp_rw [hν, h1, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

private lemma map_tupleSort_eq_uniformMeasure {N : ℕ} [MeasurableSpace (Equiv.Perm (Fin N))]
    [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin N ↦ μ).map Tuple.sort = Equiv.Perm.uniformMeasure (Fin N) := by
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin N ↦ μ).map Tuple.sort) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_tupleSort_fin (N := N)).aemeasurable).mpr
      inferInstance
  refine eq_uniformMeasure_of_singleton_eq _ fun σ ↦ ?_
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) σ.symm
  rw [Measure.map_apply measurable_tupleSort_fin (measurableSet_singleton σ),
    Measure.map_apply measurable_tupleSort_fin (measurableSet_singleton 1),
    ← hmp.measure_preimage (measurable_tupleSort_fin (measurableSet_singleton 1)).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_injective_comp_of_nullSingleton μ measurable_id
    (by rw [Measure.map_id]; infer_instance)] with f hf
  have hsort : Tuple.sort (f ∘ σ) = (Tuple.sort f).trans σ.symm := by
    symm
    rw [Tuple.eq_sort_iff]
    have hmono : StrictMono ((f ∘ σ) ∘ ((Tuple.sort f).trans σ.symm)) := by
      rw [show (f ∘ σ) ∘ ((Tuple.sort f).trans σ.symm) = f ∘ Tuple.sort f by ext r; simp]
      exact (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
    exact ⟨hmono.monotone, fun _ _ _ hfeq ↦
      (congrArg (fun r ↦ ((Tuple.sort f).trans σ.symm) r) (hmono.injective hfeq)).le⟩
  have hpi : (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm) f = f ∘ σ := by
    ext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  simp only [mem_preimage, mem_singleton_iff, hpi, hsort]
  exact ⟨fun h ↦ by rw [h]; ext r; simp, fun h ↦ by
    ext r; simpa using congrArg (fun π : Equiv.Perm (Fin N) ↦ (σ (π r)).val) h⟩

/-- Sampling $N$ points from the uniform density $\rho \equiv 1$ on $[0, 1]^2$ yields the uniform
distribution on $\mathfrak{S}_N$. -/
theorem unitSquareSamplePerm_one (N : ℕ) [MeasurableSpace (Equiv.Perm (Fin N))]
    [MeasurableSingletonClass (Equiv.Perm (Fin N))] :
    unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) =
      Equiv.Perm.uniformMeasure (Fin N) := by
  let mu1 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob₁ : IsProbabilityMeasure mu1 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hprod : unitSquareDensityMeasure (fun _ ↦ 1) = mu1.prod mu1 := by
    rw [unitSquareDensityMeasure_one, closedUnitSquare_def, Measure.volume_eq_prod,
      Measure.prod_restrict]
  have := isCb1PosSquareDensity_one.isProbabilityMeasure_unitSquareDensityMeasure
  have hmp :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ ↦ mu1) (fun _ ↦ mu1)).symm
  have hval : ∀ σ : Equiv.Perm (Fin N),
      unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) {σ} =
        (N.factorial : ℝ≥0∞)⁻¹ := fun σ ↦ by
    have hmσ : MeasurableSet (finPointPerm ⁻¹' ({σ} : Set (Equiv.Perm (Fin N)))) :=
      measurable_finPointPerm (measurableSet_singleton σ)
    rw [unitSquareSamplePerm_def, hprod,
      Measure.map_apply measurable_finPointPerm (measurableSet_singleton σ),
      ← hmp.measure_preimage hmσ.nullMeasurableSet,
      Measure.prod_apply_symm (hmp.measurable hmσ)]
    simp_rw [show ∀ f₂ : Fin N → ℝ, (Measure.pi fun _ : Fin N ↦ mu1) ((fun f₁ ↦ (f₁, f₂)) ⁻¹'
        ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm ⁻¹'
          (finPointPerm ⁻¹' {σ}))) = (N.factorial : ℝ≥0∞)⁻¹ from fun f₂ ↦ by
      rw [show (fun f₁ ↦ (f₁, f₂)) ⁻¹'
          ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm ⁻¹'
            (finPointPerm ⁻¹' {σ})) = Tuple.sort ⁻¹' {Tuple.sort f₂ * σ} from by
          ext; exact inv_mul_eq_iff_eq_mul,
        ← Measure.map_apply measurable_tupleSort_fin (measurableSet_singleton _),
        map_tupleSort_eq_uniformMeasure mu1, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin],
      lintegral_const, measure_univ, mul_one]
  exact eq_uniformMeasure_of_singleton_eq _ fun σ ↦ by rw [hval σ, hval 1]

/-- Admissible $C^1$ monotone paths $\varphi : \mathbb{R} \to \mathbb{R}^2$ from $(0, 0)$ to
$(1, 1)$ in the Deuschel–Zeitouni variational problem. -/
def IsAdmissibleSquarePath (φ : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ φ 0 = (0, 0) ∧ φ 1 = (1, 1) ∧
    MonotoneOn (fun t ↦ (φ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (φ t).2) (Icc 0 1)

lemma isAdmissibleSquarePath_def (φ : ℝ → ℝ × ℝ) :
    IsAdmissibleSquarePath φ ↔ ContDiff ℝ 1 φ ∧ φ 0 = (0, 0) ∧ φ 1 = (1, 1) ∧
      MonotoneOn (fun t ↦ (φ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (φ t).2) (Icc 0 1) :=
  Iff.rfl

@[simp]
lemma isAdmissibleSquarePath_iff (φ : ℝ → ℝ × ℝ) :
    IsAdmissibleSquarePath φ ↔ ContDiff ℝ 1 φ ∧ φ 0 = (0, 0) ∧ φ 1 = (1, 1) ∧
      MonotoneOn (fun t ↦ (φ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (φ t).2) (Icc 0 1) :=
  Iff.rfl

/-- The Deuschel–Zeitouni variational constant
$K_\rho = \sup_{\varphi \in \mathcal{A}} 2 \int_0^1 \sqrt{\rho(\varphi(t))\,\varphi_1'(t)\,
\varphi_2'(t)}\,dt$. -/
noncomputable def variationalSquareLISConst (ρ : ℝ × ℝ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ φ : ℝ → ℝ × ℝ, IsAdmissibleSquarePath φ ∧
    v = 2 * ∫ t in (0 : ℝ)..1,
      Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)}

lemma variationalSquareLISConst_def (ρ : ℝ × ℝ → ℝ) :
    variationalSquareLISConst ρ =
      sSup {v : ℝ | ∃ φ : ℝ → ℝ × ℝ, IsAdmissibleSquarePath φ ∧
        v = 2 * ∫ t in (0 : ℝ)..1,
          Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)} :=
  rfl

lemma isAdmissibleSquarePath_diag : IsAdmissibleSquarePath (fun t : ℝ ↦ (t, t)) :=
  ⟨contDiff_id.prodMk contDiff_id, rfl, rfl, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h⟩

lemma IsAdmissibleSquarePath.mem_closedUnitSquare {φ : ℝ → ℝ × ℝ}
    (hφ : IsAdmissibleSquarePath φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    φ t ∈ closedUnitSquare := by
  rcases hφ with ⟨-, h0, h1, hm1, hm2⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  rw [ProbabilityTheory.mem_closedUnitSquare]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [h0] using hm1 h0_mem ht ht.1
  · simpa [h1] using hm1 ht h1_mem ht.2
  · simpa [h0] using hm2 h0_mem ht ht.1
  · simpa [h1] using hm2 ht h1_mem ht.2

private lemma deriv_nonneg_of_monotoneOn_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hm : MonotoneOn f (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ deriv f t := by
  have hdiff : DifferentiableAt ℝ f t := (hf.differentiable one_ne_zero) t
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact hm.derivWithin_nonneg

private lemma admissible_integral_le {ρ : ℝ × ℝ → ℝ} (hρ_cont : ContinuousOn ρ closedUnitSquare)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p ∈ closedUnitSquare, ρ p ≤ M) {φ : ℝ → ℝ × ℝ}
    (hφ : IsAdmissibleSquarePath φ) :
    2 * ∫ t in (0 : ℝ)..1,
      Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t) ≤
        2 * Real.sqrt M := by
  let φ₁ : ℝ → ℝ := fun s ↦ (φ s).1; let φ₂ : ℝ → ℝ := fun s ↦ (φ s).2
  have hc₁ : ContDiff ℝ 1 φ₁ := hφ.1.fst; have hc₂ : ContDiff ℝ 1 φ₂ := hφ.1.snd
  have hd₁ : Continuous (deriv φ₁) := hc₁.continuous_deriv_one
  have hd₂ : Continuous (deriv φ₂) := hc₂.continuous_deriv_one
  have hint_lhs : IntervalIntegrable
      (fun t ↦ Real.sqrt (ρ (φ t) * deriv φ₁ t * deriv φ₂ t)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact Real.continuous_sqrt.comp_continuousOn
      (((hρ_cont.comp hφ.1.continuous.continuousOn fun _ ht ↦
        hφ.mem_closedUnitSquare ht).mul hd₁.continuousOn).mul hd₂.continuousOn)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (ρ (φ t) * deriv φ₁ t * deriv φ₂ t) ≤
        Real.sqrt M / 2 * (deriv φ₁ t + deriv φ₂ t) := fun t ht ↦ by
    have hp₁ := deriv_nonneg_of_monotoneOn_Icc hc₁ hφ.2.2.2.1 ht
    have hp₂ := deriv_nonneg_of_monotoneOn_Icc hc₂ hφ.2.2.2.2 ht
    have hamgm : 2 * Real.sqrt (deriv φ₁ t * deriv φ₂ t) ≤ deriv φ₁ t + deriv φ₂ t := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hp₁ hp₂)]
      nlinarith [sq_nonneg (deriv φ₁ t - deriv φ₂ t)]
    calc Real.sqrt (ρ (φ t) * deriv φ₁ t * deriv φ₂ t)
        ≤ Real.sqrt (M * (deriv φ₁ t * deriv φ₂ t)) := Real.sqrt_le_sqrt (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM _ (hφ.mem_closedUnitSquare ht)) (mul_nonneg hp₁ hp₂))
      _ = Real.sqrt M * Real.sqrt (deriv φ₁ t * deriv φ₂ t) := Real.sqrt_mul hM0 _
      _ ≤ Real.sqrt M / 2 * (deriv φ₁ t + deriv φ₂ t) := by
          linarith [mul_le_mul_of_nonneg_left hamgm (Real.sqrt_nonneg M)]
  have hle : ∫ t in (0 : ℝ)..1, Real.sqrt (ρ (φ t) * deriv φ₁ t * deriv φ₂ t) ≤
      ∫ t in (0 : ℝ)..1, Real.sqrt M / 2 * (deriv φ₁ t + deriv φ₂ t) :=
    intervalIntegral.integral_mono_on zero_le_one hint_lhs
      ((continuous_const.mul (hd₁.add hd₂)).intervalIntegrable 0 1) hpt
  have hftc : ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → Continuous (deriv f) →
      f 0 = 0 → f 1 = 1 → ∫ t in (0 : ℝ)..1, deriv f t = 1 := fun hf hd hf0 hf1 ↦ by
    rw [intervalIntegral.integral_deriv_eq_sub' _ rfl
      (fun x _ ↦ (hf.differentiable one_ne_zero) x) hd.continuousOn, hf1, hf0, sub_zero]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hd₁.intervalIntegrable 0 1) (hd₂.intervalIntegrable 0 1),
    hftc hc₁ hd₁ (congrArg Prod.fst hφ.2.1) (congrArg Prod.fst hφ.2.2.1),
    hftc hc₂ hd₂ (congrArg Prod.snd hφ.2.1) (congrArg Prod.snd hφ.2.2.1)] at hle
  linarith

/-- If $\rho$ is a $C_b^1$ bounded-below probability density on $[0, 1]^2$ with $\rho \le M$ on
$[0, 1]^2$, then $K_\rho \le 2\sqrt{M}$. -/
theorem IsCb1PosSquareDensity.variationalSquareLISConst_le_two_mul_sqrt {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) {M : ℝ} (hM : ∀ p ∈ closedUnitSquare, ρ p ≤ M) :
    variationalSquareLISConst ρ ≤ 2 * Real.sqrt M := by
  have hM0 : 0 ≤ M := (hρ.nonneg_on (by simp)).trans (hM (0, 0) (by simp))
  refine csSup_le ⟨_, ⟨fun t ↦ (t, t), isAdmissibleSquarePath_diag, rfl⟩⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact admissible_integral_le hρ.continuousOn hM0 hM hφ

/-- If $\rho$ is a $C_b^1$ bounded-below probability density on $[0, 1]^2$ with $c \le \rho$ on
$[0, 1]^2$, then $2\sqrt{c} \le K_\rho$. -/
theorem IsCb1PosSquareDensity.two_mul_sqrt_le_variationalSquareLISConst {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) {c : ℝ} (hle : ∀ p ∈ closedUnitSquare, c ≤ ρ p) :
    2 * Real.sqrt c ≤ variationalSquareLISConst ρ := by
  obtain ⟨p₀, hp₀, hp₀_max⟩ := isCompact_closedUnitSquare.exists_isMaxOn
    ⟨(0, 0), by simp⟩ hρ.continuousOn
  have hM0 : 0 ≤ ρ p₀ := hρ.nonneg_on hp₀
  have hbdd : BddAbove {v : ℝ | ∃ φ : ℝ → ℝ × ℝ, IsAdmissibleSquarePath φ ∧
      v = 2 * ∫ t in (0 : ℝ)..1,
        Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)} :=
    ⟨2 * Real.sqrt (ρ p₀), by
      rintro _ ⟨φ, hφ, rfl⟩
      exact admissible_integral_le hρ.continuousOn hM0 (fun p hp ↦ hp₀_max hp) hφ⟩
  have hdiag_mem : (2 * ∫ t in (0 : ℝ)..1, Real.sqrt (ρ (t, t))) ∈
      {v : ℝ | ∃ φ : ℝ → ℝ × ℝ, IsAdmissibleSquarePath φ ∧
        v = 2 * ∫ t in (0 : ℝ)..1,
          Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)} :=
    ⟨fun t ↦ (t, t), isAdmissibleSquarePath_diag, by simp⟩
  have hdiag_int : IntervalIntegrable (fun t ↦ Real.sqrt (ρ (t, t))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact Real.continuous_sqrt.comp_continuousOn
      (hρ.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn fun t ht ↦
        isAdmissibleSquarePath_diag.mem_closedUnitSquare ht)
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := Real.sqrt c)) hdiag_int fun t ht ↦
      Real.sqrt_le_sqrt (hle (t, t) (isAdmissibleSquarePath_diag.mem_closedUnitSquare ht))
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
  exact (mul_le_mul_of_nonneg_left hmono zero_le_two).trans (le_csSup hbdd hdiag_mem)

/-- For every $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$, the variational
constant $K_\rho$ is strictly positive. -/
theorem IsCb1PosSquareDensity.variationalSquareLISConst_pos {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) : 0 < variationalSquareLISConst ρ := by
  obtain ⟨c, hc, hle⟩ := hρ.2.1
  exact (mul_pos zero_lt_two (Real.sqrt_pos.mpr hc)).trans_le
    (hρ.two_mul_sqrt_le_variationalSquareLISConst hle)

/-- For the constant unit density $\rho \equiv 1$ on $[0, 1]^2$, $K_1 = 2$. -/
@[simp]
theorem variationalSquareLISConst_one : variationalSquareLISConst (fun _ ↦ 1) = 2 := by
  apply le_antisymm
  · simpa using isCb1PosSquareDensity_one.variationalSquareLISConst_le_two_mul_sqrt
      (M := 1) fun _ _ ↦ le_rfl
  · simpa using isCb1PosSquareDensity_one.two_mul_sqrt_le_variationalSquareLISConst
      (c := 1) fun _ _ ↦ le_rfl

/-- Sharpness witness: for the degenerate zero density $\rho \equiv 0$, $K_0 = 0$ (positivity of
$K_\rho$ fails without a positive density). -/
@[simp]
theorem variationalSquareLISConst_zero : variationalSquareLISConst (fun _ ↦ 0) = 0 := by
  have hset : {v : ℝ | ∃ φ : ℝ → ℝ × ℝ, IsAdmissibleSquarePath φ ∧
      v = 2 * ∫ t in (0 : ℝ)..1,
        Real.sqrt ((0 : ℝ) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)} = {0} := by
    ext v
    simp only [mem_ofPred, zero_mul, Real.sqrt_zero, intervalIntegral.integral_zero, mul_zero,
      mem_singleton_iff]
    exact ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ⟨fun t ↦ (t, t), isAdmissibleSquarePath_diag, hv⟩⟩
  rw [variationalSquareLISConst, hset, csSup_singleton]

/-- The singular diagonal probability measure $\mu_{\mathrm{id}} = (u \mapsto (u, u))_*\lambda_1$
supported on $\{(u, u) : u \in [0, 1]\} \subset [0, 1]^2$, which lacks a bounded planar density. -/
noncomputable def unitSquareDiagMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).map (fun u ↦ (u, u))

lemma unitSquareDiagMeasure_def :
    unitSquareDiagMeasure = (volume.restrict (Icc (0 : ℝ) 1)).map (fun u ↦ (u, u)) := rfl

/-- `unitSquareDiagMeasure` is a probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureUnitSquareDiagMeasure :
    IsProbabilityMeasure unitSquareDiagMeasure := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_id.prodMk measurable_id).aemeasurable).mpr inferInstance

/-- Sharpness witness: under `unitSquareDiagMeasure`, $N$ independent points almost surely form a
single increasing chain of full length `finPointLIS X = N`. -/
theorem ae_finPointLIS_eq_of_unitSquareDiagMeasure (N : ℕ) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin N ↦ unitSquareDiagMeasure), finPointLIS X = N := by
  have hdiag_meas : Measurable (fun u : ℝ ↦ (u, u)) := measurable_id.prodMk measurable_id
  have hnull_fst : NullSingletonClass (unitSquareDiagMeasure.map Prod.fst) := ⟨fun x ↦ by
    rw [unitSquareDiagMeasure_def, Measure.map_map measurable_fst hdiag_meas,
      show Prod.fst ∘ (fun u : ℝ ↦ (u, u)) = id from rfl, Measure.map_id]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans Real.volume_singleton.le)⟩
  have hae_diag_one : ∀ᵐ p ∂unitSquareDiagMeasure, p.1 = p.2 := by
    rw [eventually_iff, mem_ae_iff, unitSquareDiagMeasure_def,
      Measure.map_apply hdiag_meas (measurableSet_eq_fun measurable_fst measurable_snd).compl]
    simp
  have hae_diag : ∀ᵐ X ∂(Measure.pi fun _ : Fin N ↦ unitSquareDiagMeasure),
      ∀ i : Fin N, (X i).1 = (X i).2 :=
    ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin N ↦ unitSquareDiagMeasure) i).ae hae_diag_one
  filter_upwards [ae_injective_comp_of_nullSingleton unitSquareDiagMeasure measurable_fst hnull_fst,
    hae_diag] with X hinj hdiag
  refine le_antisymm (finPointLIS_le_card X) ?_
  simpa using card_le_finPointLIS (X := X) (s := Finset.univ) fun i _ j _ hij ↦ by
    rcases lt_or_gt_of_ne (hinj.ne hij) with hlt | hlt
    · exact Or.inl ⟨hlt, hdiag i ▸ hdiag j ▸ hlt⟩
    · exact Or.inr ⟨hlt, hdiag j ▸ hdiag i ▸ hlt⟩

/-- Sharpness witness: for the singular diagonal measure `unitSquareDiagMeasure`, the
$\sqrt{N}$-rescaled planar LIS fails to converge in probability to any finite constant $L \in
\mathbb{R}$. -/
theorem not_tendsto_measureReal_abs_finPointLIS_div_sqrt_sub_unitSquareDiagMeasure (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ unitSquareDiagMeasure).real
      {X : Fin N → ℝ × ℝ | 1 ≤ |(finPointLIS X : ℝ) / Real.sqrt (N : ℝ) - L|}) atTop (𝓝 0) := by
  intro htend
  have hev : (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ unitSquareDiagMeasure).real
      {X : Fin N → ℝ × ℝ | 1 ≤ |(finPointLIS X : ℝ) / Real.sqrt (N : ℝ) - L|}) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((|L| + 1) ^ 2) + 1, fun N hN ↦ ?_⟩
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans (Nat.le_add_left 1 _) hN)
    have hsqrt_ge : |L| + 1 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ |L| + 1)]
      exact Real.sqrt_le_sqrt
        ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hN))
    have hdiv : (N : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
    have hae_univ : ({X : Fin N → ℝ × ℝ | 1 ≤ |(finPointLIS X : ℝ) / Real.sqrt (N : ℝ) - L|} :
        Set (Fin N → ℝ × ℝ)) =ᵐ[Measure.pi fun _ : Fin N ↦ unitSquareDiagMeasure] univ := by
      filter_upwards [ae_finPointLIS_eq_of_unitSquareDiagMeasure N] with X hX
      simpa [hX, hdiv] using (le_abs_self _).trans' (by linarith [le_abs_self L])
    dsimp only; rw [measureReal_congr hae_univ, probReal_univ]
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) htend)

end DensityAndVariational
end ProbabilityTheory
