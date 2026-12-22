module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Little
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Schwartz
public import TauCeti.Analysis.Sobolev.BesselPotential.Besov
public import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Banach Structure, Tempered Embeddings, Low-Pass Truncation, and Schwartz Density of Besov Spaces

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and `F` be
a complex Banach space. Relative to a smooth radial bump function `φ : ContDiffBump (0 : E)` and its
inhomogeneous Littlewood–Paley partition `(ψⱼ)_{j ≥ 0}`, the inhomogeneous Besov space
`TauCeti.BesovSpace F φ s p q` (`B^s_{p, q}(E; F)`, `s : ℝ`, `1 ≤ p, q ≤ ∞`) consists of tempered
distributions `u ∈ 𝓢'(E, F)` whose dyadic blocks `Δⱼ u` lie in `Lᵖ(E; F)` with weighted sequence
`(2^{j s} Δⱼ u)_{j ≥ 0}` in `ℓ^q(ℕ; Lᵖ(E; F))`.

This module develops factorizations, second-countability, low-pass truncations changing `(s, q)` to
`(t, r)`, and concrete non-vacuity/sharpness witnesses for `TauCeti.BesovSpace`:
- factorizations of the tempered embeddings `BesselPotentialSpace.toDistrCLM` and
  `TauCeti.BesovSpace.toDistrCLM`, together with `weightedBlocksₗᵢ_def` and
  `norm_weightedBlocksₗᵢ`;
- second-countability `TauCeti.BesovSpace.secondCountableTopology` when `F` is separable and
  `p < ∞`, `q < ∞`;
- boundedness of the low-pass Littlewood–Paley partial-sum operators
  `S_N u = ∑_{k < N} Δ_k u` (`TauCeti.BesovSpace.truncation`) between arbitrary smoothness orders
  and fine indices, uniform operator-norm boundedness on `B^s_{p, q}(E; F)` independent of `N`, `s`,
  and `q`, and norm convergence `S_N u → u` as `N → ∞` when `q < ∞`;
- factorizations and block formulas `SchwartzMap.toBesovSpaceCLM_def`,
  `SchwartzMap.coe_block_toBesovSpaceCLM`, and `SchwartzMap.block_toBesovSpaceCLM`;
- unconditional nontriviality of `TauCeti.BesovSpace F φ s p q` when `F` is nontrivial, an explicit
  concrete witness on `(ℝ, ℂ)`, and the constant-function distance bound
  `TauCeti.BesovSpace.one_le_norm_toBesovSpaceCLM_sub_constOneRealComplex` in `B^0_{∞, ∞}(ℝ; ℂ)`.

## Main declarations

- `BesselPotentialSpace.toDistrCLM_def`: factorization of `BesselPotentialSpace.toDistrCLM`.
- `TauCeti.BesovSpace.weightedBlocksₗᵢ_def`, `TauCeti.BesovSpace.norm_weightedBlocksₗᵢ`,
  `TauCeti.BesovSpace.toDistrCLM_def`.
- `TauCeti.BesovSpace.secondCountableTopology`: second-countability for finite exponents.
- `TauCeti.BesovSpace.truncation`, `TauCeti.BesovSpace.exists_norm_truncation_le`,
  `TauCeti.BesovSpace.tendsto_truncation`: low-pass dyadic partial-sum operators, uniform operator
  bound, and norm convergence for `q < ∞`.
- `SchwartzMap.toBesovSpaceCLM_def`, `SchwartzMap.coe_block_toBesovSpaceCLM`,
  `SchwartzMap.block_toBesovSpaceCLM`.
- `TauCeti.BesovSpace.instNontrivial`, `TauCeti.BesovSpace.exists_ne_zero_real_complex`,
  `TauCeti.BesovSpace.constOneRealComplex`: nontriviality and active concrete witnesses.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology Metric
open scoped ENNReal SchwartzMap BesselPotentialSpace

/-! ### Continuous embedding of Bessel-potential spaces into tempered distributions -/

namespace BesselPotentialSpace

section ToDistrCLM

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Defining factorization of `BesselPotentialSpace.toDistrCLM` via
`J^{-s} ∘ ι_{L^p} ∘ J^s`. -/
theorem toDistrCLM_def :
    toDistrCLM E F s p = besselPotential E F (-s) ∘L Lp.toTemperedDistributionCLM F volume p ∘L
      (toLpₗᵢ E F s p).toLinearIsometry.toContinuousLinearMap := by
  ext1 u; simp

end ToDistrCLM

end BesselPotentialSpace

/-! ### Weighted block isometry, tempered embedding, completeness, separability, and truncations -/

namespace TauCeti.BesovSpace

section EmbeddingsAndBanach

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section WeightedBlocksIsometry

variable (F) (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The underlying `ℂ`-linear map of `weightedBlocksₗᵢ` is `weightedBlocksₗ`. -/
theorem weightedBlocksₗᵢ_def :
    (weightedBlocksₗᵢ F φ s p q).toLinearMap = weightedBlocksₗ F φ s p q := by
  ext1 u; simp

variable {F φ s p q}

/-- The weighted block linear isometry preserves the Besov norm of every `u ∈ B^s_{p, q}(E; F)`. -/
theorem norm_weightedBlocksₗᵢ (u : BesovSpace F φ s p q) :
    ‖weightedBlocksₗᵢ F φ s p q u‖ = ‖u‖ :=
  (weightedBlocksₗᵢ F φ s p q).norm_map u

end WeightedBlocksIsometry

section ToDistrCLM

variable (F) (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Factorization of `TauCeti.BesovSpace.toDistrCLM` through `B^{s - 1}_{p, 1}(E; F)` and
`H^{s - 1, p}(E, F)`. -/
theorem toDistrCLM_def :
    toDistrCLM F φ s p q = BesselPotentialSpace.toDistrCLM E F (s - 1) p ∘L
      toBesselPotentialSpace (F := F) (φ := φ) (s := s - 1) (p := p) ∘L
        inclusionOfLT F φ p q 1 (sub_one_lt s) := by
  ext1 u; simp

end ToDistrCLM

section BanachAndSeparable

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- When `F` is separable and `p < ∞`, `q < ∞`, the Besov space `B^s_{p, q}(E; F)` has a
second-countable topology. -/
theorem secondCountableTopology [TopologicalSpace.SeparableSpace F] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    SecondCountableTopology (BesovSpace F φ s p q) := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  have : SecondCountableTopology (Lp F p (volume : Measure E)) := inferInstance
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q) :=
    lp.separableSpace hq
  have : SecondCountableTopology (lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q) :=
    UniformSpace.secondCountable_of_separable _
  exact (isometry_weightedBlocks (F := F) (φ := φ) (s := s) (p := p)
    (q := q)).isUniformInducing.isInducing.secondCountableTopology

end BanachAndSeparable

section TruncationHelpers

variable {φ : ContDiffBump (0 : E)} {s t : ℝ} {p q r : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem lp_eq_of_toDistr_eq {f g : Lp F p (volume : Measure E)}
    (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

/-- Every finite low-pass Littlewood–Paley partial sum `∑_{k < N} Δ_k u` of an element
`u ∈ B^s_{p, q}(E; F)` belongs to `B^t_{p, r}(E; F)` for arbitrary `t ∈ ℝ` and `r ∈ [0, ∞]`,
because only blocks of index `< N + L` can be nonzero by almost orthogonality. -/
private theorem memBesov_sum_littlewoodPaleyBlock_range (N : ℕ) (u : BesovSpace F φ s p q) :
    (∑ k ∈ Finset.range N, littlewoodPaleyBlock F φ k u.toDistr).MemBesov φ t p r := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  obtain ⟨C, hC⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  choose g hg _ using fun j k ↦ hC (p := p) j (u.block k)
  let f : ℕ → Lp F p (volume : Measure E) := fun j ↦
    if j < N + L then ∑ k ∈ Finset.range N, g j k else 0
  have hf_coe : ∀ j : ℕ,
      littlewoodPaleyBlock F φ j (∑ k ∈ Finset.range N, littlewoodPaleyBlock F φ k u.toDistr) =
        (f j : 𝓢'(E, F)) := fun j ↦ by
    rw [map_sum]
    by_cases hj : j < N + L
    · simp only [f, hj, ↓reduceIte, Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← coe_block u k, hg j k]
    · simp only [f, hj, ↓reduceIte, Lp.toTemperedDistribution_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.1 hk
      exact congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr) (hL k j (by omega)).2
  have hmem0 : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (t * j) * ‖f j‖) 0 := by
    refine memℓp_zero ((Set.finite_lt_nat (N + L)).subset fun j hj ↦ ?_)
    change j < N + L
    by_contra hjge
    exact hj (by simp [f, hjge])
  exact memBesov_iff.2 ⟨f, hf_coe, hmem0.of_exponent_ge bot_le⟩

end TruncationHelpers

section Truncation

variable (F) (φ : ContDiffBump (0 : E)) (s t : ℝ) (p q r : ℝ≥0∞)
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- The low-pass Littlewood–Paley partial-sum operator `S_N u = ∑_{k < N} Δ_k u`, mapping
`B^s_{p, q}(E; F)` continuously and linearly into `B^t_{p, r}(E; F)` for any target smoothness
`t ∈ ℝ`, any fine index `1 ≤ r ≤ ∞`, and any cutoff index `N ∈ ℕ`. -/
def truncation (N : ℕ) : BesovSpace F φ s p q →L[ℂ] BesovSpace F φ t p r :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := (memBesov_sum_littlewoodPaleyBlock_range (t := t) (r := r) N u).toBesovSpace
      map_add' u v := ext <| by simp [Finset.sum_add_distrib]
      map_smul' c u := ext <| by simp [Finset.smul_sum] } <| by
    obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
    obtain ⟨C, hC⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
    let K : ℝ := max C 0
    let S : ℝ := ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(s * k))
    let W : ℝ := ∑ j ∈ Finset.range (N + L), (2 : ℝ) ^ (t * j)
    refine ⟨W * (K * S), fun u ↦ ?_⟩
    let v : BesovSpace F φ t p r :=
      (memBesov_sum_littlewoodPaleyBlock_range (t := t) (r := r) N u).toBesovSpace
    have hv_distr : v.toDistr = ∑ k ∈ Finset.range N, littlewoodPaleyBlock F φ k u.toDistr :=
      MemBesov.toDistr_toBesovSpace _
    have hvb_zero : ∀ j : ℕ, N + L ≤ j → v.block j = 0 := fun j hj ↦ lp_eq_of_toDistr_eq <| by
      rw [coe_block, hv_distr, map_sum, Lp.toTemperedDistribution_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.1 hk
      exact congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr) (hL k j (by omega)).2
    have hvb_le : ∀ j : ℕ, ‖v.block j‖ ≤ K * S * ‖u‖ := fun j ↦ by
      choose g hg hgC using fun k ↦ hC (p := p) j (u.block k)
      have hvb_eq : v.block j = ∑ k ∈ Finset.range N, g k := lp_eq_of_toDistr_eq <| by
        rw [coe_block, hv_distr, map_sum, Lp.toTemperedDistribution_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← coe_block u k, hg k]
      rw [hvb_eq]
      calc ‖∑ k ∈ Finset.range N, g k‖
          ≤ ∑ k ∈ Finset.range N, ‖g k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, K * ((2 : ℝ) ^ (-(s * k)) * ‖u‖) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hgk : ‖g k‖ ≤ K * ‖u.block k‖ :=
                (hgC k).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
              have hub : ‖u.block k‖ ≤ (2 : ℝ) ^ (-(s * k)) * ‖u‖ := by
                rw [Real.rpow_neg zero_le_two, inv_mul_eq_div, le_div_iff₀' (by positivity)]
                exact rpow_mul_norm_block_le u k
              exact hgk.trans (mul_le_mul_of_nonneg_left hub (by positivity))
        _ = K * S * ‖u‖ := by simp only [S, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hvanish : ∀ j ∉ Finset.range (N + L), ‖v.weightedBlocks j‖ = 0 := fun j hj ↦ by
      have hj' : N + L ≤ j := not_lt.1 (Finset.mem_range.not.1 hj)
      simp [norm_weightedBlocks_apply, hvb_zero j hj']
    change ‖v‖ ≤ W * (K * S) * ‖u‖
    calc ‖v‖ = ‖v.weightedBlocks‖ := (norm_weightedBlocks v).symm
      _ ≤ ∑' j : ℕ, ‖v.weightedBlocks j‖ :=
          lp.norm_le_tsum_norm _ (summable_of_ne_finset_zero hvanish)
      _ = ∑ j ∈ Finset.range (N + L), ‖v.weightedBlocks j‖ := tsum_eq_sum hvanish
      _ ≤ ∑ j ∈ Finset.range (N + L), (2 : ℝ) ^ (t * j) * (K * S * ‖u‖) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [norm_weightedBlocks_apply]
            exact mul_le_mul_of_nonneg_left (hvb_le j) (by positivity)
      _ = W * (K * S) * ‖u‖ := by simp only [W, ← Finset.sum_mul]; ring

variable {F φ s t p q r}

/-- The underlying tempered distribution of `truncation F φ s t p q r N u` is the finite
Littlewood–Paley partial sum `∑_{k < N} Δ_k u`. -/
@[simp, grind =]
theorem toDistr_truncation (N : ℕ) (u : BesovSpace F φ s p q) :
    (truncation F φ s t p q r N u).toDistr =
      ∑ k ∈ Finset.range N, littlewoodPaleyBlock F φ k u.toDistr := by simp [truncation]

/-- The `0`-th low-pass Littlewood–Paley truncation operator vanishes identically. -/
@[simp]
theorem truncation_zero : truncation F φ s t p q r 0 = 0 := by
  ext1 u; exact ext (by simp)

end Truncation

section TruncationConvergence

variable (F) in
/-- Blockwise uniform bound for `S_N u`: by commutativity `Δⱼ Δₖ = Δₖ Δⱼ` and almost orthogonality,
each block `Δⱼ(S_N u)` is a sum of at most `2 L` terms `Δₖ(Δⱼ u)`, hence bounded in `Lᵖ` by
`C ‖Δⱼ u‖_p` with `C` depending only on `E`, `F`, and `φ`. -/
private theorem exists_norm_block_truncation_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (N j : ℕ)
      (u : BesovSpace F φ s p q),
      ‖(truncation F φ s s p q q N u).block j‖ ≤ C * ‖u.block j‖ := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  let K : ℝ := max C₀ 0
  refine ⟨2 * L * K, by positivity, fun {s p q} _ _ N j u ↦ ?_⟩
  let win : Finset ℕ := (Finset.Ico (j - L) (j + L)).filter (· < N)
  choose g hg hgC using fun k ↦ hC₀ (p := p) k (u.block j)
  have hblk_eq : (truncation F φ s s p q q N u).block j = ∑ k ∈ win, g k := by
    refine lp_eq_of_toDistr_eq ?_
    rw [coe_block, toDistr_truncation, map_sum, Lp.toTemperedDistribution_sum]
    have hcomm : ∑ k ∈ Finset.range N,
        littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u.toDistr) =
        ∑ k ∈ win, littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u.toDistr) := by
      calc ∑ k ∈ Finset.range N,
            littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u.toDistr)
          = ∑ k ∈ Finset.range N,
              littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u.toDistr) :=
            Finset.sum_congr rfl fun k _ ↦ littlewoodPaleyBlock_comm φ j k u.toDistr
        _ = ∑ k ∈ win, littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u.toDistr) := by
            refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
              fun k hk hnot ↦ ?_).symm
            have hkN : k < N := Finset.mem_range.1 hk
            have hnotIco : k ∉ Finset.Ico (j - L) (j + L) := fun hI ↦
              hnot (Finset.mem_filter.2 ⟨hI, hkN⟩)
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnotIco
            rcases hnotIco with hlt | hge
            · exact congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr)
                (hL k j (by omega)).1
            · exact congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr)
                (hL j k (by omega)).2
    rw [hcomm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← coe_block u j, hg k]
  have hcard : (win.card : ℝ) ≤ 2 * L := by
    have hsub : win.card ≤ (Finset.Ico (j - L) (j + L)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hIco : (Finset.Ico (j - L) (j + L)).card ≤ 2 * L := by rw [Nat.card_Ico]; omega
    exact_mod_cast hsub.trans hIco
  rw [hblk_eq]
  calc ‖∑ k ∈ win, g k‖
      ≤ ∑ k ∈ win, ‖g k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ win, K * ‖u.block j‖ := Finset.sum_le_sum fun k _ ↦
          (hgC k).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _))
    _ = (win.card : ℝ) * (K * ‖u.block j‖) := by simp
    _ ≤ (2 * L) * (K * ‖u.block j‖) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * L * K) * ‖u.block j‖ := by ring

variable (F) in
/-- **Uniform boundedness of low-pass dyadic truncations.** There exists a constant `C ≥ 0`,
depending only on `E`, `F`, and `φ` (independent of `s`, `p`, `q`, and `N`), such that
`‖S_N u‖_{B^s_{p, q}} ≤ C ‖u‖_{B^s_{p, q}}` for all `N ∈ ℕ` and all `u ∈ B^s_{p, q}(E; F)`. -/
theorem exists_norm_truncation_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (N : ℕ)
      (u : BesovSpace F φ s p q),
      ‖truncation F φ s s p q q N u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_block_truncation_le (E := E) F φ
  refine ⟨C, hC0, fun {s p q} _ _ N u ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [← norm_weightedBlocks, ← norm_weightedBlocks]
  calc ‖(truncation F φ s s p q q N u).weightedBlocks‖
      ≤ ‖(C : ℂ) • u.weightedBlocks‖ := lp.norm_mono hq0 fun j ↦ by
          rw [norm_weightedBlocks_apply, FunLike.coe_smul, Pi.smul_apply, norm_smul,
            Complex.norm_of_nonneg hC0, norm_weightedBlocks_apply]
          exact (mul_le_mul_of_nonneg_left (hC N j u) (by positivity)).trans_eq (by ring)
    _ = C * ‖u.weightedBlocks‖ := by rw [lp.norm_const_smul hq0, Complex.norm_of_nonneg hC0]

/-- **Norm convergence of low-pass dyadic truncations.** When `q < ∞`, the partial sums
`S_N u = truncation F φ s s p q q N u` converge to `u` in `B^s_{p, q}(E; F)` as `N → ∞`. -/
theorem tendsto_truncation {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq : q ≠ ∞) (u : BesovSpace F φ s p q) :
    Tendsto (fun N ↦ truncation F φ s s p q q N u) atTop (𝓝 u) := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  obtain ⟨C, hC0, hC⟩ := exists_norm_block_truncation_le (E := E) F φ
  have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hblk_zero : ∀ j N : ℕ, j + L ≤ N →
      (truncation F φ s s p q q N u - u).block j = 0 := fun j N hN ↦ by
    rw [block_sub, sub_eq_zero]
    refine lp_eq_of_toDistr_eq ?_
    rw [coe_block, coe_block, toDistr_truncation, map_sum]
    have hrec := ((littlewoodPaleyBlock F φ j).continuous.tendsto u.toDistr).comp
      (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)
    refine (tendsto_nhds_unique hrec (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [eventually_ge_atTop N] with M hM
    simp only [Function.comp_apply, map_sum]
    exact Finset.sum_subset (Finset.range_mono hM) fun k _ hkN ↦ by
      have hkj : j + L ≤ k := hN.trans (not_lt.1 (Finset.mem_range.not.1 hkN))
      exact congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr) (hL j k hkj).1
  let Fseq : ℕ → ℕ → ℝ := fun N j ↦
    (2 ^ (s * j) * ‖(truncation F φ s s p q q N u - u).block j‖) ^ q.toReal
  let bound : ℕ → ℝ := fun j ↦ ((C + 1) * (2 ^ (s * j) * ‖u.block j‖)) ^ q.toReal
  have hsum_u : Summable (fun j : ℕ ↦ (2 ^ (s * j) * ‖u.block j‖) ^ q.toReal) := by
    simpa [norm_weightedBlocks_apply] using (lp.memℓp u.weightedBlocks).summable hqr
  have hsum_bound : Summable bound := by
    have heq : bound = fun j : ℕ ↦ (C + 1) ^ q.toReal * (2 ^ (s * j) * ‖u.block j‖) ^ q.toReal :=
      funext fun j ↦ Real.mul_rpow (by positivity) (by positivity)
    exact heq ▸ hsum_u.mul_left _
  have hpoint : ∀ j : ℕ, Tendsto (fun N ↦ Fseq N j) atTop (𝓝 0) := fun j ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (j + L)] with N hN
    dsimp only [Fseq]
    rw [hblk_zero j N hN, norm_zero, mul_zero, Real.zero_rpow hqr.ne']
  have hdom : ∀ᶠ N in atTop, ∀ j : ℕ, ‖Fseq N j‖ ≤ bound j := Eventually.of_forall fun N j ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hqr.le
    have htri : ‖(truncation F φ s s p q q N u - u).block j‖ ≤ (C + 1) * ‖u.block j‖ := by
      rw [block_sub]
      calc ‖(truncation F φ s s p q q N u).block j - u.block j‖
          ≤ ‖(truncation F φ s s p q q N u).block j‖ + ‖u.block j‖ := norm_sub_le _ _
        _ ≤ C * ‖u.block j‖ + ‖u.block j‖ := add_le_add_left (hC N j u) _
        _ = (C + 1) * ‖u.block j‖ := by ring
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
  have htsum : Tendsto (fun N ↦ ∑' j : ℕ, Fseq N j) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_tsum_of_dominated_convergence hsum_bound hpoint hdom
    rwa [tsum_zero] at h
  have hrpow : Tendsto (fun N ↦ (∑' j : ℕ, Fseq N j) ^ (1 / q.toReal)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / q.toReal)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / q.toReal) (Or.inr (by positivity))
    have h := hcont.tendsto.comp htsum
    rwa [Function.comp_def, Real.zero_rpow (one_div_ne_zero hqr.ne')] at h
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (hrpow.congr fun N ↦ (norm_eq_tsum_rpow hq (truncation F φ s s p q q N u - u)).symm)

end TruncationConvergence

end EmbeddingsAndBanach

end TauCeti.BesovSpace

/-! ### Schwartz embedding, density, and operator uniqueness -/

namespace SchwartzMap

section SchwartzBesov

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section ToBesovSpaceCLM

variable (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Factorization of `SchwartzMap.toBesovSpaceCLM` through `H^{s + 1, p}(E, F)` and
`B^{s + 1}_{p, ∞}(E; F)`. -/
theorem toBesovSpaceCLM_def :
    toBesovSpaceCLM (E := E) F φ s p q =
      TauCeti.BesovSpace.inclusionOfLT F φ p ∞ q (lt_add_one s) ∘L
        BesselPotentialSpace.toBesovSpace φ ∘L toBesselPotentialSpaceCLM (s + 1) p := by
  ext1 f
  exact TauCeti.BesovSpace.ext (by simp)

variable {φ s p q}

/-- As a tempered distribution, the `j`-th Littlewood–Paley block of `toBesovSpaceCLM F φ s p q f`
equals the `j`-th inhomogeneous Littlewood–Paley Fourier multiplier applied to `f`. -/
theorem coe_block_toBesovSpaceCLM (f : 𝓢(E, F)) (j : ℕ) :
    ((toBesovSpaceCLM F φ s p q f).block j : 𝓢'(E, F)) =
      (fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f :
        𝓢'(E, F)) := by
  rw [TauCeti.BesovSpace.coe_block, toDistr_toBesovSpaceCLM,
    littlewoodPaleyBlock_toTemperedDistributionCLM_eq]

/-- The `j`-th Littlewood–Paley block of `toBesovSpaceCLM F φ s p q f` in `L^p(E; F)` is the `L^p`
class of the `j`-th inhomogeneous Littlewood–Paley Fourier multiplier applied to `f`. -/
theorem block_toBesovSpaceCLM (f : 𝓢(E, F)) (j : ℕ) :
    (toBesovSpaceCLM F φ s p q f).block j =
      (fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f).toLp p :=
  TauCeti.BesovSpace.block_toBesovSpaceCLM f j

end ToBesovSpaceCLM

end SchwartzBesov

end SchwartzMap

namespace TauCeti.BesovSpace

/-! ### Nontriviality and concrete witnesses -/

section SharpnessAndWitnesses

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem schwartz_eq_zero_of_toDistr_eq_zero {f : 𝓢(E, F)}
    (hf : (f : 𝓢'(E, F)) = 0) : f = 0 := by
  have hLp : f.toLp 1 (volume : Measure E) = 0 :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
      (μ := (volume : Measure E)) (p := 1)) <| by
        rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistribution_toLp_eq (p := 1), hf, map_zero]
  have hae : (f : E → F) =ᵐ[volume] 0 :=
    (f.coeFn_toLp (p := 1) one_ne_zero volume).symm.trans (hLp ▸ Lp.coeFn_zero F 1 volume)
  exact SchwartzMap.ext (congrFun ((f.continuous.ae_eq_iff_eq volume continuous_zero).1 hae))

/-- Whenever `F` is nontrivial, the inhomogeneous Besov space `B^s_{p, q}(E; F)` is nontrivial for
every `s ∈ ℝ`, `1 ≤ p ≤ ∞`, and `q ∈ [0, ∞]`, witnessed by the inverse Fourier transform of a
nonzero bump supported where `ψ₀ = 1`. -/
instance instNontrivial [Nontrivial F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] : Nontrivial (BesovSpace F φ s p q) := by
  open scoped ContDiff in
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let χ : ContDiffBump (0 : E) := ⟨φ.rIn / 2, φ.rIn, half_pos φ.rIn_pos, half_lt_self φ.rIn_pos⟩
  have hχc : HasCompactSupport (fun ξ : E ↦ χ ξ • v₀) := χ.hasCompactSupport.smul_right
  let g : 𝓢(E, F) := hχc.toSchwartzMap (χ.contDiff.smul contDiff_const)
  have hg_coe : (g : E → F) = fun ξ ↦ χ ξ • v₀ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hg0 : g 0 = v₀ := by
    rw [congrFun hg_coe 0, χ.one_of_mem_closedBall (mem_closedBall_self (half_pos φ.rIn_pos).le),
      one_smul]
  let f : 𝓢(E, F) := 𝓕⁻ g
  have hf_ne : (f : 𝓢'(E, F)) ≠ 0 := fun h0 ↦ by
    have hf0 : f = 0 := schwartz_eq_zero_of_toDistr_eq_zero h0
    have hg_zero : g = 0 := by
      calc g = 𝓕 f := (FourierTransform.fourier_fourierInv_eq g).symm
        _ = 𝓕 (0 : 𝓢(E, F)) := by rw [hf0]
        _ = 0 := map_zero _
    rw [hg_zero, zero_apply] at hg0
    exact hv₀ hg0.symm
  have hf_supp : ∀ ξ, 𝓕 f ξ ≠ 0 → ‖ξ‖ ≤ φ.rIn := fun ξ hξ ↦ by
    rw [show 𝓕 f = g from FourierTransform.fourier_fourierInv_eq g, congrFun hg_coe ξ] at hξ
    have hχξ : χ ξ ≠ 0 := fun hχ0 ↦ hξ (by rw [hχ0, zero_smul])
    by_contra hle
    exact hχξ (χ.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hle).le))
  have hf_lp : ∀ k ξ, 𝓕 f ξ ≠ 0 →
      φ.inhomogeneousLittlewoodPaley k ξ = if k = 0 then 1 else 0 := by
    rintro (_ | k) ξ hξ
    · simpa using φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hf_supp ξ hξ))
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le <| (hf_supp ξ hξ).trans <|
        le_mul_of_one_le_left φ.rIn_pos.le (one_le_pow₀ one_le_two)
  let u : BesovSpace F φ s p q :=
    ⟨f, lp.single q 0 ((((2 : ℝ) ^ (s * (0 : ℕ)) : ℝ) : ℂ) • f.toLp p), fun k ↦ by
      rw [littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite φ hf_lp]
      split_ifs with hk
      · subst hk
        rw [lp.single_apply_self, Lp.toTemperedDistribution_smul,
          Lp.toTemperedDistribution_toLp_eq]
      · rw [lp.single_apply_ne _ _ _ hk, smul_zero, Lp.toTemperedDistribution_zero]⟩
  exact ⟨⟨u, 0, fun hu ↦ hf_ne (congrArg BesovSpace.toDistr hu)⟩⟩

/-- Concrete non-vacuity witness on `(ℝ, ℂ)`: for every smooth bump `φ : ContDiffBump (0 : ℝ)`,
`s ∈ ℝ`, and `1 ≤ p, q ≤ ∞`, there exists a nonzero Schwartz function whose image in
`B^s_{p, q}(ℝ; ℂ)` has strictly positive Besov norm. -/
theorem exists_ne_zero_real_complex (φ : ContDiffBump (0 : ℝ)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ f : 𝓢(ℝ, ℂ), 0 < ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p q f‖ := by
  open scoped ContDiff in
  let χ : ContDiffBump (0 : ℝ) := ⟨φ.rIn / 2, φ.rIn, half_pos φ.rIn_pos, half_lt_self φ.rIn_pos⟩
  let g : 𝓢(ℝ, ℂ) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hg_coe : (g : ℝ → ℂ) = fun ξ ↦ (χ ξ : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hg0 : g 0 = 1 := by
    rw [congrFun hg_coe 0, χ.one_of_mem_closedBall (mem_closedBall_self (half_pos φ.rIn_pos).le),
      Complex.ofReal_one]
  let f : 𝓢(ℝ, ℂ) := 𝓕⁻ g
  refine ⟨f, norm_pos_iff.2 fun h0 ↦ ?_⟩
  have hf0 : f = 0 := schwartz_eq_zero_of_toDistr_eq_zero (by simpa using congrArg toDistr h0)
  have hg_zero : g = 0 := by
    calc g = 𝓕 f := (FourierTransform.fourier_fourierInv_eq g).symm
      _ = 𝓕 (0 : 𝓢(ℝ, ℂ)) := by rw [hf0]
      _ = 0 := map_zero _
  rw [hg_zero, zero_apply] at hg0
  exact one_ne_zero hg0.symm

/-- The constant function `1` on `ℝ` valued in `ℂ`, viewed as an element of the endpoint
Hölder–Zygmund Besov space `B^0_{∞, ∞}(ℝ; ℂ)` via `H^{0, ∞}(ℝ, ℂ) ↪ B^0_{∞, ∞}(ℝ; ℂ)`. -/
def constOneRealComplex (φ : ContDiffBump (0 : ℝ)) : BesovSpace ℂ φ 0 ∞ ∞ :=
  BesselPotentialSpace.toBesovSpace φ
    ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 ∞).symm ((memLp_top_const (1 : ℂ)).toLp _))

/-- The underlying tempered distribution of `constOneRealComplex φ` is the constant `1` class in
`L^∞(ℝ; ℂ)` viewed in `𝓢'(ℝ, ℂ)`. -/
@[simp]
theorem toDistr_constOneRealComplex (φ : ContDiffBump (0 : ℝ)) :
    (constOneRealComplex φ).toDistr =
      (((memLp_top_const (1 : ℂ)).toLp _ : Lp ℂ ∞ (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  simp [constOneRealComplex]

/-- The `0`-th Littlewood–Paley block of `constOneRealComplex φ` is the constant `1` class in
`L^∞(ℝ; ℂ)`, because `𝓕 1 = δ₀` and `ψ₀(0) = φ(0) = 1`. -/
@[simp]
theorem block_zero_constOneRealComplex (φ : ContDiffBump (0 : ℝ)) :
    (constOneRealComplex φ).block 0 = (memLp_top_const (1 : ℂ)).toLp _ := by
  let g : Lp ℂ ∞ (volume : Measure ℝ) := (memLp_top_const (1 : ℂ)).toLp _
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := (memLp_top_const (1 : ℂ)).coeFn_toLp
  have hint_zero : ∀ ψ : 𝓢(ℝ, ℂ), ∫ x : ℝ, (ψ : ℝ → ℂ) x = (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) 0 := fun ψ ↦ by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; simp
  have hFg : ∀ ψ : 𝓢(ℝ, ℂ), (𝓕 (g : 𝓢'(ℝ, ℂ))) ψ = ψ 0 := fun ψ ↦ by
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    have hae_int : (fun x : ℝ ↦ (𝓕 ψ : 𝓢(ℝ, ℂ)) x • (g : ℝ → ℂ) x) =ᵐ[volume]
        fun x ↦ ((𝓕 ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x := by
      filter_upwards [hg_ae] with x hx; simp [hx]
    rw [integral_congr_ae hae_int, hint_zero (𝓕 ψ), FourierTransform.fourierInv_fourier_eq]
  have hΔ0 : littlewoodPaleyBlock ℂ φ 0 (g : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) := by
    ext ψ
    rw [littlewoodPaleyBlock_apply, fourierMultiplierCLM_apply,
      TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply, hFg,
      SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley
        0)]
    have hφ0 : φ.inhomogeneousLittlewoodPaley 0 (0 : ℝ) = 1 := by
      simpa using φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
    rw [hφ0, Complex.ofReal_one, one_smul, Lp.toTemperedDistribution_apply]
    have hae2 : (fun x : ℝ ↦ ψ x • (g : ℝ → ℂ) x) =ᵐ[volume] fun x ↦ (ψ : ℝ → ℂ) x := by
      filter_upwards [hg_ae] with x hx; simp [hx]
    rw [integral_congr_ae hae2, hint_zero ψ]
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistributionCLM_apply, coe_block, toDistr_constOneRealComplex]
  exact hΔ0

/-- Every Schwartz function in `B^0_{∞, ∞}(ℝ; ℂ)` lies at Besov distance at least `1` from the
constant element `constOneRealComplex φ`. -/
theorem one_le_norm_toBesovSpaceCLM_sub_constOneRealComplex (φ : ContDiffBump (0 : ℝ))
    (f : 𝓢(ℝ, ℂ)) :
    1 ≤ ‖SchwartzMap.toBesovSpaceCLM ℂ φ 0 ∞ ∞ f - constOneRealComplex φ‖ := by
  let g : Lp ℂ ∞ (volume : Measure ℝ) := (memLp_top_const (1 : ℂ)).toLp _
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := (memLp_top_const (1 : ℂ)).coeFn_toLp
  let f₀ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) f
  have hf_block0 : (SchwartzMap.toBesovSpaceCLM ℂ φ 0 ∞ ∞ f).block 0 =
      f₀.toLp ∞ (volume : Measure ℝ) :=
    SchwartzMap.block_toBesovSpaceCLM f 0
  have hblk_le : ‖f₀.toLp ∞ (volume : Measure ℝ) - g‖ ≤
      ‖SchwartzMap.toBesovSpaceCLM ℂ φ 0 ∞ ∞ f - constOneRealComplex φ‖ := by
    calc ‖f₀.toLp ∞ (volume : Measure ℝ) - g‖
        = ‖(SchwartzMap.toBesovSpaceCLM ℂ φ 0 ∞ ∞ f - constOneRealComplex φ).block 0‖ := by
          rw [block_sub, hf_block0, block_zero_constOneRealComplex]
      _ ≤ ‖SchwartzMap.toBesovSpaceCLM ℂ φ 0 ∞ ∞ f - constOneRealComplex φ‖ := by
          simpa using rpow_mul_norm_block_le
            (SchwartzMap.toBesovSpaceCLM ℂ φ 0 ∞ ∞ f - constOneRealComplex φ) 0
  suffices h1 : 1 ≤ ‖f₀.toLp ∞ (volume : Measure ℝ) - g‖ from h1.trans hblk_le
  by_contra hlt
  push Not at hlt
  set c : ℝ := ‖f₀.toLp ∞ (volume : Measure ℝ) - g‖
  have hae_le : ∀ᵐ x ∂(volume : Measure ℝ), ‖f₀ x - 1‖ ≤ c := by
    filter_upwards [Lp.ae_norm_le_norm_top (f₀.toLp ∞ (volume : Measure ℝ) - g),
      Lp.coeFn_sub (f₀.toLp ∞ (volume : Measure ℝ)) g,
      f₀.coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume, hg_ae]
      with x htop hsub hf₀ hg1
    calc ‖f₀ x - 1‖ = ‖((f₀.toLp ∞ (volume : Measure ℝ) : ℝ → ℂ) - (g : ℝ → ℂ)) x‖ := by
          rw [Pi.sub_apply, hf₀, hg1]
      _ = ‖(f₀.toLp ∞ (volume : Measure ℝ) - g : Lp ℂ ∞ (volume : Measure ℝ)) x‖ := by rw [← hsub]
      _ ≤ c := htop
  have htend : Tendsto (fun x : ℝ ↦ ‖f₀ x‖) atTop (𝓝 0) := by
    have h := (continuous_norm.tendsto (0 : ℂ)).comp
      (f₀.tendsto_cocompact.mono_left atTop_le_cocompact)
    rwa [Function.comp_def, norm_zero] at h
  have hev_lt : ∀ᶠ x : ℝ in atTop, ‖f₀ x‖ < (1 - c) / 2 :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev_lt
  have hgt : ∀ x ∈ Set.Ioi R, c < ‖f₀ x - 1‖ := fun x hx ↦ by
    have hx' : ‖f₀ x‖ < (1 - c) / 2 := hR x hx.le
    have htri : (1 : ℝ) - ‖f₀ x‖ ≤ ‖f₀ x - 1‖ := by
      calc (1 : ℝ) - ‖f₀ x‖ = ‖(1 : ℂ)‖ - ‖f₀ x‖ := by simp
        _ ≤ ‖(1 : ℂ) - f₀ x‖ := norm_sub_norm_le _ _
        _ = ‖f₀ x - 1‖ := norm_sub_rev _ _
    linarith
  have hmeas0 : (volume : Measure ℝ) (Set.Ioi R) = 0 :=
    measure_mono_null (fun x hx ↦ not_le.2 (hgt x hx)) (ae_iff.1 hae_le)
  exact isOpen_Ioi.measure_ne_zero volume ⟨R + 1, by simp⟩ hmeas0

/-- The constant element `constOneRealComplex φ` in `B^0_{∞, ∞}(ℝ; ℂ)` has norm at least `1`. -/
theorem norm_constOneRealComplex_ge_one (φ : ContDiffBump (0 : ℝ)) :
    1 ≤ ‖constOneRealComplex φ‖ := by
  simpa using one_le_norm_toBesovSpaceCLM_sub_constOneRealComplex φ 0

end SharpnessAndWitnesses

end TauCeti.BesovSpace

namespace SchwartzMap

/-- **Endpoint failure of Schwartz density at `(p, q) = (∞, ∞)`.** On `E = ℝ` with values in `ℂ`,
the canonical embedding `SchwartzMap.toBesovSpaceCLM ℂ φ 0 ∞ ∞ : 𝓢(ℝ, ℂ) →L[ℂ] B^0_{∞, ∞}(ℝ; ℂ)`
does not have dense range, demonstrating the necessity of finiteness of exponents in
`SchwartzMap.denseRange_toBesovSpaceCLM`. -/
theorem not_denseRange_toBesovSpaceCLM_top_top (φ : ContDiffBump (0 : ℝ)) :
    ¬ DenseRange (toBesovSpaceCLM (E := ℝ) ℂ φ 0 ∞ ∞) := by
  intro hd
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ :=
    Metric.mem_closure_iff.1 (hd (TauCeti.BesovSpace.constOneRealComplex φ)) (1 / 2)
      (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hf
  linarith [TauCeti.BesovSpace.one_le_norm_toBesovSpaceCLM_sub_constOneRealComplex φ f]

end SchwartzMap
