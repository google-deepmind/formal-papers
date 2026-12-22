module

public import PaperLib.Probability.Ergodic.MarkovErgodic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Bounded Harmonic Functions, Universal Markov Strong Law, and Poisson-Equation CLT

Universal strong law of large numbers (`Kernel.HasUniversalSLLN`) from arbitrary initial
probability distributions on general measurable state spaces $(E, \mathcal{E})$, its equivalence
with constancy of bounded everywhere-harmonic observables (`Kernel.HasConstBoundedHarmonic`),
almost-sure finite visits to stationary null sets, random-index $L^2$ vanishing, and the universal
martingale and discrete Poisson-equation central limit theorems for homogeneous Markov chains.

## Main declarations

* `ProbabilityTheory.Kernel.HasUniversalSLLN`, `ProbabilityTheory.Kernel.IsBoundedHarmonic`,
  `ProbabilityTheory.Kernel.HasConstBoundedHarmonic`.
* `ProbabilityTheory.Kernel.HasUniversalSLLN.eq_of_invariant`,
  `ProbabilityTheory.Kernel.Invariant.hasUniversalSLLN_iff_hasConstBoundedHarmonic`.
* `ProbabilityTheory.Kernel.HasUniversalSLLN.ae_eventually_notMem_of_measure_eq_zero`,
  `ProbabilityTheory.Kernel.HasUniversalSLLN.ae_tendsto_sq_div_nat`,
  `ProbabilityTheory.Kernel.HasUniversalSLLN.tendstoInMeasure_eval_randomIndex_div_sqrt`.
* `ProbabilityTheory.Kernel.sum_range_sub_eq_sum_Icc_sub`,
  `ProbabilityTheory.Kernel.Invariant.integral_condVar_eq_sub`,
  `ProbabilityTheory.Kernel.Invariant.integral_condVar_eq_two_mul_sub`,
  `ProbabilityTheory.Kernel.HasUniversalSLLN.tendstoInDistribution_martingale_Icc`,
  `ProbabilityTheory.Kernel.HasUniversalSLLN.tendstoInDistribution_poisson`.
* `ProbabilityTheory.hasUniversalSLLN_swapBoolKernel_uniformBoolMeasure`,
  `ProbabilityTheory.not_hasUniversalSLLN_id_uniformBoolMeasure`,
  `ProbabilityTheory.exists_nontrivial_hasUniversalSLLN_and_not`.

## References

* Charly Andral, Randal Douc, Hugo Marival, Christian P. Robert, *The Importance Markov Chain*,
  arXiv:2207.08271 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Universal Markov SLLN and Bounded Everywhere-Harmonic Characterization -/

section Helpers

private lemma tendsto_add_one_div_nat :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

private lemma sum_range_succ_eq_add_sum_Icc (u : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), u k = u 0 + ∑ k ∈ Finset.Icc 1 n, u k := by
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma sum_range_add_one_eq_sum_Icc (u : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, u (k + 1) = ∑ k ∈ Finset.Icc 1 n, u k :=
  Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

private lemma tendsto_cesaro_Icc_iff_range {u : ℕ → ℝ} {L : ℝ} :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, u k) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k) atTop (𝓝 L) := by
  have hinv0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * u 0) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (u 0)
  constructor
  · intro hIcc
    have hlim : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ)⁻¹ * u 0) +
        (((m : ℝ) + 1) / (m : ℝ))⁻¹ * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, u k))
        atTop (𝓝 (0 + 1⁻¹ * L)) :=
      ((tendsto_add_atTop_iff_nat 1).mpr hinv0).add
        ((tendsto_add_one_div_nat.inv₀ one_ne_zero).mul hIcc)
    rw [inv_one, one_mul, zero_add] at hlim
    refine (tendsto_add_atTop_iff_nat 1).mp (hlim.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [sum_range_succ_eq_add_sum_Icc, Nat.cast_add, Nat.cast_one]; field_simp [hm0, hm1]
  · intro hrange
    have hshift : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), u k))
        atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr hrange
    have hlim : Tendsto (fun n : ℕ ↦
        (((n : ℝ) + 1) / (n : ℝ)) * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), u k) -
          (n : ℝ)⁻¹ * u 0) atTop (𝓝 (1 * L - 0)) :=
      (tendsto_add_one_div_nat.mul hshift).sub hinv0
    rw [one_mul, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [sum_range_succ_eq_add_sum_Icc, Nat.cast_add, Nat.cast_one]; field_simp [hn0, hn1]; ring

private lemma tendsto_div_nat_zero_of_tendsto_cesaro {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), u k))
      atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr h
  have hlim : Tendsto (fun n : ℕ ↦
      (((n : ℝ) + 1) / (n : ℝ)) * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), u k) -
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k)) atTop (𝓝 (1 * L - L)) :=
    (tendsto_add_one_div_nat.mul hshift).sub h
  rw [one_mul, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; field_simp [hn0, hn1]; ring

private lemma cesaro_abs_le {E : Type*} {g : E → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hbdd : ∀ x, |g x| ≤ M) (n : ℕ) (ω : ℕ → E) :
    |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)| ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hM0
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [abs_mul, abs_of_pos (inv_pos.mpr hnR)]
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, g (ω k)|
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |g (ω k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hnR.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hbdd _) (inv_nonneg.mpr hnR.le)
      _ = M := by simp [hnR.ne']

private lemma integrable_and_integral_coord {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] {ξ ρ : Measure E} {k : ℕ}
    (hmap : (markovChainLaw ξ κ).map (fun ω ↦ ω k) = ρ) {f : E → ℝ} (hf : Integrable f ρ) :
    Integrable (fun ω : ℕ → E ↦ f (ω k)) (markovChainLaw ξ κ) ∧
      ∫ ω, f (ω k) ∂markovChainLaw ξ κ = ∫ x, f x ∂ρ :=
  ⟨(integrable_map_measure (g := f) (f := fun ω : ℕ → E ↦ ω k)
      (hmap.symm ▸ hf.aestronglyMeasurable) (measurable_pi_apply k).aemeasurable).mp
      (hmap.symm ▸ hf),
    by rw [← integral_map (measurable_pi_apply k).aemeasurable
      (hmap.symm ▸ hf.aestronglyMeasurable), hmap]⟩

private lemma tendsto_measureReal_abs_sub_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using
    (tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae hX hae)) ε hε

private lemma tendstoInDistribution_of_ae_sub_tendsto_zero {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hdiff : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω - X n ω) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXZ
    (fun n ↦ (hY n).aemeasurable) fun ε hε ↦ ?_
  refine (tendsto_measureReal_abs_sub_of_ae_tendsto
    (fun n ↦ ((hY n).sub (hX n)).aestronglyMeasurable) hdiff ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp [Real.dist_eq]

private lemma sum_range_sub_of_tail_eq_zero {u v : ℕ → ℝ} {K n : ℕ} (hKn : K ≤ n)
    (htail : ∀ j, K ≤ j → j < n → u j = v j) :
    (∑ j ∈ Finset.range n, u j) - ∑ j ∈ Finset.range n, v j =
      ∑ j ∈ Finset.range K, (u j - v j) := by
  rw [← Finset.sum_sub_distrib, show n = K + (n - K) by omega, Finset.sum_range_add]
  have h0 : ∑ i ∈ Finset.range (n - K), (u (K + i) - v (K + i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ sub_eq_zero.mpr <|
      htail (K + i) (by omega) (by have := Finset.mem_range.mp hi; omega)
  rw [h0, add_zero]

private lemma norm_mul_indicator_one_le {α : Type*} {a : ℝ} (ha : 0 ≤ a) (s : Set α) (x : α) :
    ‖a * s.indicator (1 : α → ℝ) x‖ ≤ a := by
  by_cases hx : x ∈ s <;> simp [hx, Real.norm_of_nonneg ha, ha]

private lemma mul_indicator_one_le {α : Type*} {a : ℝ} (ha : 0 ≤ a) (s : Set α) (x : α) :
    a * s.indicator (1 : α → ℝ) x ≤ a := by
  by_cases hx : x ∈ s <;> simp [hx, ha]

end Helpers

section UniversalSLLNAndBoundedHarmonic

variable {E : Type*} [MeasurableSpace E]

/-- A Markov kernel `κ : Kernel E E` satisfies the **universal Strong Law of Large Numbers** with
respect to `μ : Measure E` if for every initial probability measure `ξ` on `E` and every measurable
observable `g : E → ℝ` with `Integrable g μ`, the Cesàro averages `(n : ℝ)⁻¹ * ∑ k < n, g (ω k)`
converge `markovChainLaw ξ κ`-almost surely to `∫ x, g x ∂μ`. -/
def HasUniversalSLLN (κ : Kernel E E) [IsMarkovKernel κ] (μ : Measure E) : Prop :=
  ∀ (ξ : Measure E) [IsProbabilityMeasure ξ] ⦃g : E → ℝ⦄,
    Measurable g → Integrable g μ →
    ∀ᵐ ω ∂markovChainLaw ξ κ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) atTop (𝓝 (∫ x, g x ∂μ))

/-- Definitional expansion of `Kernel.HasUniversalSLLN`. -/
lemma hasUniversalSLLN_def (κ : Kernel E E) [IsMarkovKernel κ] (μ : Measure E) :
    κ.HasUniversalSLLN μ = (∀ (ξ : Measure E) [IsProbabilityMeasure ξ] ⦃g : E → ℝ⦄,
      Measurable g → Integrable g μ → ∀ᵐ ω ∂markovChainLaw ξ κ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k))
          atTop (𝓝 (∫ x, g x ∂μ))) := by rfl

/-- Equivalence characterization of `Kernel.HasUniversalSLLN`. -/
@[simp, grind =] lemma hasUniversalSLLN_iff {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E} :
    κ.HasUniversalSLLN μ ↔ ∀ (ξ : Measure E) [IsProbabilityMeasure ξ] ⦃g : E → ℝ⦄,
      Measurable g → Integrable g μ → ∀ᵐ ω ∂markovChainLaw ξ κ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k))
          atTop (𝓝 (∫ x, g x ∂μ)) := by rfl

/-- Almost-sure 0-indexed Cesàro convergence under `Kernel.HasUniversalSLLN`. -/
theorem HasUniversalSLLN.ae_tendsto_cesaro {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E}
    (hlln : κ.HasUniversalSLLN μ) (ξ : Measure E) [IsProbabilityMeasure ξ] {g : E → ℝ}
    (hg : Measurable g) (hint : Integrable g μ) :
    ∀ᵐ ω ∂markovChainLaw ξ κ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k))
      atTop (𝓝 (∫ x, g x ∂μ)) := hlln ξ hg hint

/-- Almost-sure 1-indexed Cesàro convergence `(n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, g (ω k) → ∫ g ∂μ`
under `Kernel.HasUniversalSLLN`. -/
theorem HasUniversalSLLN.ae_tendsto_cesaro_Icc {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E}
    (hlln : κ.HasUniversalSLLN μ) (ξ : Measure E) [IsProbabilityMeasure ξ] {g : E → ℝ}
    (hg : Measurable g) (hint : Integrable g μ) :
    ∀ᵐ ω ∂markovChainLaw ξ κ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, g (ω k))
      atTop (𝓝 (∫ x, g x ∂μ)) :=
  (hlln.ae_tendsto_cesaro ξ hg hint).mono fun _ hω ↦ tendsto_cesaro_Icc_iff_range.mpr hω

/-- Characterization of `Kernel.HasUniversalSLLN` via 1-indexed Cesàro sums over
`Finset.Icc 1 n`. -/
theorem hasUniversalSLLN_iff_Icc {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E} :
    κ.HasUniversalSLLN μ ↔ ∀ (ξ : Measure E) [IsProbabilityMeasure ξ] ⦃g : E → ℝ⦄,
      Measurable g → Integrable g μ → ∀ᵐ ω ∂markovChainLaw ξ κ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, g (ω k))
          atTop (𝓝 (∫ x, g x ∂μ)) :=
  ⟨fun hlln ξ _ _ hg hint ↦ hlln.ae_tendsto_cesaro_Icc ξ hg hint,
   fun hIcc ξ _ _ hg hint ↦ (hIcc ξ hg hint).mono fun _ hω ↦ tendsto_cesaro_Icc_iff_range.mp hω⟩

/-- **Uniqueness of invariant probability measures under `HasUniversalSLLN`**: if `κ` satisfies
`HasUniversalSLLN μ` for a finite measure `μ` and `ν` is any `κ`-invariant probability measure,
then `ν = μ`. -/
theorem HasUniversalSLLN.eq_of_invariant {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsFiniteMeasure μ] (hlln : κ.HasUniversalSLLN μ)
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : κ.Invariant ν) : ν = μ := by
  ext A hA
  let g : E → ℝ := A.indicator 1
  have hg_meas : Measurable g := measurable_const.indicator hA
  have hg_bdd (x : E) : |g x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [g, hx]
  have hg_int_μ : Integrable g μ := (integrable_const (1 : ℝ)).indicator hA
  have hg_int_ν : Integrable g ν := (integrable_const (1 : ℝ)).indicator hA
  let P := markovChainLaw ν κ
  let A_avg : ℕ → (ℕ → E) → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)
  have hA_aesm (n : ℕ) : AEStronglyMeasurable (A_avg n) P :=
    (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      hg_meas.comp (measurable_pi_apply k))).aestronglyMeasurable
  have hdct : Tendsto (fun n : ℕ ↦ ∫ ω, A_avg n ω ∂P) atTop (𝓝 (∫ _ : ℕ → E, (∫ x, g x ∂μ) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hA_aesm (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using cesaro_abs_le zero_le_one hg_bdd n ω)
      (hlln.ae_tendsto_cesaro ν hg_meas hg_int_μ)
  rw [integral_const, probReal_univ, one_smul, integral_indicator_one hA] at hdct
  have hcoord (k : ℕ) : Integrable (fun ω : ℕ → E ↦ g (ω k)) P ∧ ∫ ω, g (ω k) ∂P = ν.real A := by
    have h := integrable_and_integral_coord κ
      ((Measure.markovChainLaw_map_eval ν κ k).trans (hν.pow_comp k)) hg_int_ν
    exact ⟨h.1, h.2.trans (integral_indicator_one hA)⟩
  have hev : (fun n : ℕ ↦ ∫ ω, A_avg n ω ∂P) =ᶠ[atTop] fun _ ↦ ν.real A := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [A_avg]; rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hcoord k).1]
    simp_rw [(hcoord _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul]
  have hreal_eq : ν.real A = μ.real A :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hdct
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν A) (measure_ne_top μ A)).mp hreal_eq

/-- A real observable `h : E → ℝ` is **bounded everywhere `κ`-harmonic** if `h` is measurable,
uniformly bounded (`∃ C, ∀ x, |h x| ≤ C`), and satisfies `∫ y, h y ∂(κ x) = h x` at every state
`x : E`. -/
def IsBoundedHarmonic (κ : Kernel E E) (h : E → ℝ) : Prop :=
  Measurable h ∧ (∃ C : ℝ, ∀ x, |h x| ≤ C) ∧ ∀ x, ∫ y, h y ∂(κ x) = h x

/-- Definitional expansion of `Kernel.IsBoundedHarmonic`. -/
lemma isBoundedHarmonic_def (κ : Kernel E E) (h : E → ℝ) : κ.IsBoundedHarmonic h =
    (Measurable h ∧ (∃ C : ℝ, ∀ x, |h x| ≤ C) ∧ ∀ x, ∫ y, h y ∂(κ x) = h x) := by rfl

/-- Equivalence characterization of `Kernel.IsBoundedHarmonic`. -/
@[simp, grind =] lemma isBoundedHarmonic_iff {κ : Kernel E E} {h : E → ℝ} :
    κ.IsBoundedHarmonic h ↔
      Measurable h ∧ (∃ C : ℝ, ∀ x, |h x| ≤ C) ∧ ∀ x, ∫ y, h y ∂(κ x) = h x := by rfl

/-- Measurability projection of `Kernel.IsBoundedHarmonic`. -/
lemma IsBoundedHarmonic.measurable {κ : Kernel E E} {h : E → ℝ} (hh : κ.IsBoundedHarmonic h) :
    Measurable h := hh.1

/-- Uniform boundedness projection of `Kernel.IsBoundedHarmonic`. -/
lemma IsBoundedHarmonic.bdd {κ : Kernel E E} {h : E → ℝ} (hh : κ.IsBoundedHarmonic h) :
    ∃ C : ℝ, ∀ x, |h x| ≤ C := hh.2.1

/-- Pointwise harmonicity projection of `Kernel.IsBoundedHarmonic`. -/
lemma IsBoundedHarmonic.integral_eq {κ : Kernel E E} {h : E → ℝ} (hh : κ.IsBoundedHarmonic h)
    (x : E) : ∫ y, h y ∂(κ x) = h x := hh.2.2 x

/-- Any bounded everywhere-harmonic observable is integrable against every finite measure. -/
theorem IsBoundedHarmonic.integrable {κ : Kernel E E} {h : E → ℝ} (hh : κ.IsBoundedHarmonic h)
    (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable h ρ := by
  obtain ⟨C, hC⟩ := hh.bdd
  exact Integrable.of_bound hh.measurable.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-- Every `IsBoundedHarmonic` observable for a Markov kernel `κ` is `ν`-almost everywhere harmonic
for any measure `ν`. -/
theorem IsBoundedHarmonic.isAEHarmonic {κ : Kernel E E} [IsMarkovKernel κ] {h : E → ℝ}
    (hh : κ.IsBoundedHarmonic h) (ν : Measure E) : κ.IsAEHarmonic ν h :=
  IsAEHarmonic.of_forall ν hh.measurable (fun x ↦ hh.integrable (κ x)) hh.integral_eq

/-- The zero observable is bounded everywhere `κ`-harmonic. -/
theorem isBoundedHarmonic_zero (κ : Kernel E E) : κ.IsBoundedHarmonic 0 :=
  ⟨measurable_zero, ⟨0, fun _ ↦ by simp⟩, fun _ ↦ integral_zero E ℝ⟩

/-- Every constant observable is bounded everywhere `κ`-harmonic for a Markov kernel `κ`. -/
theorem isBoundedHarmonic_const (κ : Kernel E E) [IsMarkovKernel κ] (c : ℝ) :
    κ.IsBoundedHarmonic (Function.const E c) :=
  ⟨measurable_const, ⟨|c|, fun _ ↦ le_rfl⟩, fun _ ↦ by simp [probReal_univ]⟩

/-- Closure of `IsBoundedHarmonic` under pointwise addition for a Markov kernel `κ`. -/
theorem IsBoundedHarmonic.add {κ : Kernel E E} [IsMarkovKernel κ] {h₁ h₂ : E → ℝ}
    (hh₁ : κ.IsBoundedHarmonic h₁) (hh₂ : κ.IsBoundedHarmonic h₂) :
    κ.IsBoundedHarmonic (h₁ + h₂) := by
  obtain ⟨C₁, hC₁⟩ := hh₁.bdd; obtain ⟨C₂, hC₂⟩ := hh₂.bdd
  refine ⟨hh₁.measurable.add hh₂.measurable,
    ⟨C₁ + C₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩, fun x ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hh₁.integrable (κ x)) (hh₂.integrable (κ x)),
    hh₁.integral_eq x, hh₂.integral_eq x]

/-- Closure of `IsBoundedHarmonic` under negation. -/
theorem IsBoundedHarmonic.neg {κ : Kernel E E} {h : E → ℝ} (hh : κ.IsBoundedHarmonic h) :
    κ.IsBoundedHarmonic (-h) := by
  obtain ⟨C, hC⟩ := hh.bdd
  exact ⟨hh.measurable.neg, ⟨C, fun x ↦ by simpa using hC x⟩,
    fun x ↦ by simp only [Pi.neg_apply, integral_neg, hh.integral_eq x]⟩

/-- Closure of `IsBoundedHarmonic` under subtraction for a Markov kernel `κ`. -/
theorem IsBoundedHarmonic.sub {κ : Kernel E E} [IsMarkovKernel κ] {h₁ h₂ : E → ℝ}
    (hh₁ : κ.IsBoundedHarmonic h₁) (hh₂ : κ.IsBoundedHarmonic h₂) :
    κ.IsBoundedHarmonic (h₁ - h₂) := by simpa only [sub_eq_add_neg] using hh₁.add hh₂.neg

/-- Closure of `IsBoundedHarmonic` under scalar multiplication. -/
theorem IsBoundedHarmonic.smul {κ : Kernel E E} {h : E → ℝ} (c : ℝ) (hh : κ.IsBoundedHarmonic h) :
    κ.IsBoundedHarmonic (c • h) := by
  obtain ⟨C, hC⟩ := hh.bdd
  exact ⟨hh.measurable.const_smul c, ⟨|c| * max C 0, fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 0)) (abs_nonneg c)⟩,
    fun x ↦ by simp [integral_const_mul, hh.integral_eq x]⟩

/-- For any measurable shift-invariant path event `S`, `κ.pathEventProb S` is bounded everywhere
`κ`-harmonic. -/
theorem isBoundedHarmonic_pathEventProb (κ : Kernel E E) [IsMarkovKernel κ] {S : Set (ℕ → E)}
    (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) :
    κ.IsBoundedHarmonic (κ.pathEventProb S) :=
  ⟨κ.measurable_pathEventProb hS, ⟨1, fun x ↦ by
      rw [abs_of_nonneg (κ.pathEventProb_nonneg S x)]; exact κ.pathEventProb_le_one S x⟩,
    κ.integral_kernel_pathEventProb_eq hS hinv⟩

/-- A kernel `κ : Kernel E E` has **only constant bounded everywhere-harmonic observables** if every
`h : E → ℝ` satisfying `κ.IsBoundedHarmonic h` is constant on `E`. -/
def HasConstBoundedHarmonic (κ : Kernel E E) : Prop :=
  ∀ h : E → ℝ, κ.IsBoundedHarmonic h → ∃ c : ℝ, ∀ x, h x = c

/-- Definitional expansion of `Kernel.HasConstBoundedHarmonic`. -/
lemma hasConstBoundedHarmonic_def (κ : Kernel E E) :
    κ.HasConstBoundedHarmonic = (∀ h : E → ℝ, κ.IsBoundedHarmonic h → ∃ c : ℝ, ∀ x, h x = c) :=
  by rfl

/-- Equivalence characterization of `Kernel.HasConstBoundedHarmonic`. -/
@[simp, grind =] lemma hasConstBoundedHarmonic_iff {κ : Kernel E E} :
    κ.HasConstBoundedHarmonic ↔ ∀ h : E → ℝ, κ.IsBoundedHarmonic h → ∃ c : ℝ, ∀ x, h x = c :=
  by rfl

/-- Elimination of `Kernel.HasConstBoundedHarmonic` on a bounded harmonic observable. -/
theorem HasConstBoundedHarmonic.exists_eq_const {κ : Kernel E E} (hc : κ.HasConstBoundedHarmonic)
    {h : E → ℝ} (hh : κ.IsBoundedHarmonic h) : ∃ c : ℝ, ∀ x, h x = c := hc h hh

private lemma integral_pow_eq_of_isBoundedHarmonic {κ : Kernel E E} [IsMarkovKernel κ] {h : E → ℝ}
    (hh : κ.IsBoundedHarmonic h) (k : ℕ) (x : E) :
    ∫ y, h y ∂((κ ^ k) x) = h x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_dirac' h x hh.measurable.stronglyMeasurable]
  | succ k ih =>
    have hpow : (κ ^ (k + 1) : Kernel E E) = (κ ^ k) ∘ₖ κ := by rw [Kernel.pow_add, pow_one]
    rw [hpow, Kernel.integral_comp (hh.integrable (((κ ^ k) ∘ₖ κ) x))]
    simp_rw [ih]; exact hh.integral_eq x

/-- Under `HasUniversalSLLN μ` (for finite `μ`), every bounded everywhere-harmonic observable `h`
equals `∫ z, h z ∂μ` at every state `x : E`. -/
theorem HasUniversalSLLN.eq_integral_of_isBoundedHarmonic {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsFiniteMeasure μ] (hlln : κ.HasUniversalSLLN μ) {h : E → ℝ}
    (hh : κ.IsBoundedHarmonic h) (x : E) :
    h x = ∫ z, h z ∂μ := by
  obtain ⟨C, hC⟩ := hh.bdd
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hbdd (y : E) : |h y| ≤ M := (hC y).trans (le_max_left C 0)
  let Px := markovChainLaw (Measure.dirac x) κ
  let A_avg : ℕ → (ℕ → E) → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, h (ω k)
  have hA_aesm (n : ℕ) : AEStronglyMeasurable (A_avg n) Px :=
    (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      hh.measurable.comp (measurable_pi_apply k))).aestronglyMeasurable
  have hdct : Tendsto (fun n : ℕ ↦ ∫ ω, A_avg n ω ∂Px) atTop (𝓝 (∫ _ : ℕ → E, (∫ z, h z ∂μ) ∂Px)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) hA_aesm (integrable_const M)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using cesaro_abs_le hM0 hbdd n ω)
      (hlln.ae_tendsto_cesaro (Measure.dirac x) hh.measurable (hh.integrable μ))
  rw [integral_const, probReal_univ, one_smul] at hdct
  have hcoord (k : ℕ) : Integrable (fun ω : ℕ → E ↦ h (ω k)) Px ∧ ∫ ω, h (ω k) ∂Px = h x := by
    have hmap : Px.map (fun ω ↦ ω k) = (κ ^ k) x := by
      rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ k).measurable]
    have h := integrable_and_integral_coord κ hmap (hh.integrable ((κ ^ k) x))
    exact ⟨h.1, h.2.trans (integral_pow_eq_of_isBoundedHarmonic hh k x)⟩
  have hev : (fun n : ℕ ↦ ∫ ω, A_avg n ω ∂Px) =ᶠ[atTop] fun _ ↦ h x := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [A_avg]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hcoord k).1]
    simp_rw [(hcoord _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hdct

/-- If `κ` satisfies `HasUniversalSLLN μ` for a finite measure `μ`, then every bounded
everywhere-harmonic observable for `κ` is constant. -/
theorem HasUniversalSLLN.hasConstBoundedHarmonic {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsFiniteMeasure μ] (hlln : κ.HasUniversalSLLN μ) :
    κ.HasConstBoundedHarmonic :=
  fun h hh ↦ ⟨∫ z, h z ∂μ, hlln.eq_integral_of_isBoundedHarmonic hh⟩

/-- **Shift-invariant path event transfer**: if `κ.HasConstBoundedHarmonic` holds and `S` is a
measurable shift-invariant path event holding `markovChainLaw μ κ`-almost everywhere for some
probability measure `μ`, then `S` holds `markovChainLaw ξ κ`-almost everywhere for every initial
probability measure `ξ`. -/
theorem HasConstBoundedHarmonic.ae_markovChainLaw_of_shift_invariant {κ : Kernel E E}
    [IsMarkovKernel κ] (hc : κ.HasConstBoundedHarmonic) {μ : Measure E} [IsProbabilityMeasure μ]
    {S : Set (ℕ → E)} (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S)
    (hS_ae : ∀ᵐ ω ∂markovChainLaw μ κ, ω ∈ S) (ξ : Measure E) [IsProbabilityMeasure ξ] :
    ∀ᵐ ω ∂markovChainLaw ξ κ, ω ∈ S := by
  obtain ⟨c, hconst⟩ := hc.exists_eq_const (κ.isBoundedHarmonic_pathEventProb hS hinv)
  have hPμ_one : (markovChainLaw μ κ).real S = 1 := by
    have h1 : markovChainLaw μ κ S = 1 := (prob_compl_eq_zero_iff hS).mp (ae_iff.mp hS_ae)
    simp [measureReal_def, h1]
  have hc_eq_one : c = 1 := by
    have hint := κ.integral_pathEventProb μ hS
    simp_rw [hconst, integral_const, probReal_univ, one_smul] at hint
    exact hint.trans hPμ_one
  have hPξ_one : (markovChainLaw ξ κ).real S = 1 := by
    rw [← κ.integral_pathEventProb ξ hS]
    simp_rw [hconst, hc_eq_one, integral_const, probReal_univ, one_smul]
  have hξ_prob : markovChainLaw ξ κ S = 1 := (ENNReal.toReal_eq_one_iff _).mp hPξ_one
  exact ae_iff.mpr ((prob_compl_eq_zero_iff hS).mpr hξ_prob)

/-- If `μ` is a `κ`-invariant probability measure and `κ.HasConstBoundedHarmonic` holds, then the
stationary path law `markovChainLaw μ κ` is shift-ergodic. -/
theorem Invariant.ergodic_shift_markovChainLaw_of_hasConstBoundedHarmonic {κ : Kernel E E}
    [IsMarkovKernel κ] {μ : Measure E} [IsProbabilityMeasure μ] (hμ : κ.Invariant μ)
    (hc : κ.HasConstBoundedHarmonic) :
    Ergodic (shift E) (markovChainLaw μ κ) := by
  refine Ergodic.of_preimage_eq hμ.measurePreserving_shift_markovChainLaw fun S hS hinv ↦ ?_
  obtain ⟨c, hconst⟩ := hc.exists_eq_const (κ.isBoundedHarmonic_pathEventProb hS hinv)
  obtain ⟨x₀, hx₀⟩ := (hμ.ae_pathEventProb_eq_zero_or_one hS hinv).exists
  rw [hconst x₀] at hx₀
  have hPS_real : (markovChainLaw μ κ).real S = c := by
    rw [← κ.integral_pathEventProb μ hS]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rcases hx₀ with rfl | rfl
  · have h0 : markovChainLaw μ κ S = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hPS_real).resolve_right (measure_ne_top _ _)
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using h0)))
  · have h1 : markovChainLaw μ κ S = 1 := (ENNReal.toReal_eq_one_iff _).mp hPS_real
    exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inl (ae_iff.mpr ((prob_compl_eq_zero_iff hS).mpr h1)))

/-- Sufficiency of `HasConstBoundedHarmonic` for `HasUniversalSLLN μ` under `κ.Invariant μ`. -/
theorem Invariant.hasUniversalSLLN_of_hasConstBoundedHarmonic {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : κ.Invariant μ)
    (hc : κ.HasConstBoundedHarmonic) :
    κ.HasUniversalSLLN μ := by
  have herg := hμ.ergodic_shift_markovChainLaw_of_hasConstBoundedHarmonic hc
  intro ξ _ g hg hint
  let Sg : Set (ℕ → E) := {ω | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k))
    atTop (𝓝 (∫ x, g x ∂μ))}
  have hSg_meas : MeasurableSet Sg :=
    measurableSet_tendsto (𝓝 (∫ x, g x ∂μ)) fun n ↦
      measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hg.comp (measurable_pi_apply k))
  have hSg_inv : shift E ⁻¹' Sg = Sg := by
    ext ω; simp only [Sg, mem_preimage, Set.mem_ofPred_eq, shift_apply]
    simp_rw [sum_range_add_one_eq_sum_Icc (fun k ↦ g (ω k))]
    exact tendsto_cesaro_Icc_iff_range
  obtain ⟨hF_int, hF_eq⟩ :=
    integrable_and_integral_coord κ (markovChainLaw_map_eval_zero μ κ) hint
  have hSg_μ : ∀ᵐ ω ∂markovChainLaw μ κ, ω ∈ Sg := by
    filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hF_int] with ω hω
    rw [hF_eq] at hω
    exact hω.congr fun n ↦ by simp [birkhoffAverage, birkhoffSum, shift_iterate_apply]
  exact hc.ae_markovChainLaw_of_shift_invariant hSg_meas hSg_inv hSg_μ ξ

/-- **Bounded everywhere-harmonic characterization of the universal Strong Law of Large Numbers**:
for a Markov kernel `κ` with an invariant probability measure `μ`, `κ` satisfies
`HasUniversalSLLN μ` if and only if every bounded everywhere-harmonic observable for `κ` is
constant. -/
theorem Invariant.hasUniversalSLLN_iff_hasConstBoundedHarmonic {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : κ.Invariant μ) :
    κ.HasUniversalSLLN μ ↔ κ.HasConstBoundedHarmonic :=
  ⟨HasUniversalSLLN.hasConstBoundedHarmonic, hμ.hasUniversalSLLN_of_hasConstBoundedHarmonic⟩

end UniversalSLLNAndBoundedHarmonic

/-! ### 2. Finite Visits to `μ`-Null Sets and Random-Index `L²` Vanishing -/

section NullVisitsAndRandomIndex

variable {E : Type*} [MeasurableSpace E]

/-- **Almost-sure finite visits to stationary null sets**: if `μ` is a `κ`-invariant probability
measure, `κ.HasUniversalSLLN μ` holds, and `N ⊆ E` is measurable with `μ N = 0`, then from every
initial probability measure `ξ`, `markovChainLaw ξ κ`-almost every path visits `N` at most finitely
many times (`∀ᶠ k in atTop, ω k ∉ N`). -/
theorem HasUniversalSLLN.ae_eventually_notMem_of_measure_eq_zero {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (hlln : κ.HasUniversalSLLN μ) (hμ : κ.Invariant μ)
    {N : Set E} (hN : MeasurableSet N) (hN0 : μ N = 0)
    (ξ : Measure E) [IsProbabilityMeasure ξ] :
    ∀ᵐ ω ∂markovChainLaw ξ κ, ∀ᶠ k in atTop, ω k ∉ N := by
  let S : Set (ℕ → E) := {ω | ∀ᶠ k in atTop, ω k ∉ N}
  have hS_eq : S = ⋃ m : ℕ, ⋂ k : {k : ℕ // m ≤ k}, (fun ω : ℕ → E ↦ ω k.val) ⁻¹' Nᶜ := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter, Subtype.forall,
      mem_preimage, mem_compl_iff]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun k ↦ hN.compl.preimage (measurable_pi_apply k.val)
  have hS_inv : shift E ⁻¹' S = S := by
    ext ω
    simp only [S, mem_preimage, Set.mem_ofPred_eq, shift_apply, eventually_atTop]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, fun k hk ↦ by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hm (k - 1) (by omega)⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, fun k hk ↦ hm (k + 1) (by omega)⟩⟩
  have hS_μ : ∀ᵐ ω ∂markovChainLaw μ κ, ω ∈ S := by
    have hall : ∀ k : ℕ, ∀ᵐ ω ∂markovChainLaw μ κ, ω k ∉ N := fun k ↦ by
      have hmap : (markovChainLaw μ κ).map (fun ω ↦ ω k) = μ := by
        rw [Measure.markovChainLaw_map_eval, hμ.pow_comp k]
      refine ae_iff.mpr ?_
      have hpre : {ω : ℕ → E | ¬ ω k ∉ N} = (fun ω : ℕ → E ↦ ω k) ⁻¹' N := by ext ω; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hN, hmap, hN0]
    exact (ae_all_iff.mpr hall).mono fun _ hω ↦ Eventually.of_forall hω
  exact hlln.hasConstBoundedHarmonic.ae_markovChainLaw_of_shift_invariant hS_meas hS_inv hS_μ ξ

/-- Under `HasUniversalSLLN μ`, for every measurable `g : E → ℝ` with `Integrable g μ` and every
initial probability measure `ξ`, `g (ω m) / m → 0` `markovChainLaw ξ κ`-almost surely. -/
theorem HasUniversalSLLN.ae_tendsto_div_nat {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E}
    (hlln : κ.HasUniversalSLLN μ) {g : E → ℝ} (hg : Measurable g) (hint : Integrable g μ)
    (ξ : Measure E) [IsProbabilityMeasure ξ] :
    ∀ᵐ ω ∂markovChainLaw ξ κ, Tendsto (fun m : ℕ ↦ g (ω m) / (m : ℝ)) atTop (𝓝 0) :=
  (hlln.ae_tendsto_cesaro ξ hg hint).mono fun _ hω ↦ tendsto_div_nat_zero_of_tendsto_cesaro hω

/-- Under `HasUniversalSLLN μ`, for every measurable `f : E → ℝ` with `MemLp f 2 μ` and every
initial probability measure `ξ`, `(f (ω m)) ^ 2 / m → 0` `markovChainLaw ξ κ`-almost surely. -/
theorem HasUniversalSLLN.ae_tendsto_sq_div_nat {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E}
    (hlln : κ.HasUniversalSLLN μ) {f : E → ℝ} (hf : Measurable f) (hLp : MemLp f 2 μ)
    (ξ : Measure E) [IsProbabilityMeasure ξ] :
    ∀ᵐ ω ∂markovChainLaw ξ κ, Tendsto (fun m : ℕ ↦ (f (ω m)) ^ 2 / (m : ℝ)) atTop (𝓝 0) :=
  hlln.ae_tendsto_div_nat (hf.pow_const 2) hLp.integrable_sq ξ

/-- Under `HasUniversalSLLN μ`, for every measurable `f : E → ℝ` with `MemLp f 2 μ` and every
initial probability measure `ξ`, `f (ω m) / √m → 0` `markovChainLaw ξ κ`-almost surely. -/
theorem HasUniversalSLLN.ae_tendsto_div_sqrt {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E}
    (hlln : κ.HasUniversalSLLN μ) {f : E → ℝ} (hf : Measurable f) (hLp : MemLp f 2 μ)
    (ξ : Measure E) [IsProbabilityMeasure ξ] :
    ∀ᵐ ω ∂markovChainLaw ξ κ, Tendsto (fun m : ℕ ↦ f (ω m) / √(m : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hlln.ae_tendsto_sq_div_nat hf hLp ξ] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun m : ℕ ↦ √((f (ω m)) ^ 2 / (m : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hω
  refine hsqrt.congr fun m ↦ ?_
  rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Random-index `L²` vanishing in probability**: if `κ` satisfies `HasUniversalSLLN μ`,
`f : E → ℝ` is measurable with `MemLp f 2 μ`, `0 < c`, and `τ : ℕ → (ℕ → E) → ℕ` is a sequence of
`markovChainLaw ξ κ`-almost everywhere measurable random indices with `τ n / n → c` in
`markovChainLaw ξ κ`-measure, then `f (ω (τ n ω)) / √n → 0` in `markovChainLaw ξ κ`-measure. -/
theorem HasUniversalSLLN.tendstoInMeasure_eval_randomIndex_div_sqrt {κ : Kernel E E}
    [IsMarkovKernel κ] {μ : Measure E} (hlln : κ.HasUniversalSLLN μ) {f : E → ℝ}
    (hf : Measurable f) (hLp : MemLp f 2 μ) {ξ : Measure E} [IsProbabilityMeasure ξ]
    {c : ℝ} (hc : 0 < c) {τ : ℕ → (ℕ → E) → ℕ}
    (hτ : ∀ n, AEMeasurable (τ n) (markovChainLaw ξ κ))
    (hτc : TendstoInMeasure (markovChainLaw ξ κ) (fun n ω ↦ (τ n ω : ℝ) / (n : ℝ))
      atTop (fun _ ↦ c)) :
    TendstoInMeasure (markovChainLaw ξ κ) (fun n ω ↦ f (ω (τ n ω)) / √(n : ℝ)) atTop 0 := by
  let P := markovChainLaw ξ κ
  have hF_aesm (n : ℕ) : AEStronglyMeasurable (fun ω : ℕ → E ↦ f (ω (τ n ω)) / √(n : ℝ)) P :=
    ((aemeasurable_eval_randomIndex
      (fun j ↦ (hf.comp (measurable_pi_apply j)).aemeasurable)
      (hτ n)).div_const _).aestronglyMeasurable
  rw [exists_seq_tendstoInMeasure_atTop_iff hF_aesm]
  intro ns hns
  obtain ⟨ns', hns', hτ_ae⟩ := (hτc.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  let k : ℕ → ℕ := ns ∘ ns'
  have hk_top : Tendsto k atTop atTop := (hns.comp hns').tendsto_atTop
  filter_upwards [hτ_ae, hlln.ae_tendsto_sq_div_nat hf hLp ξ] with ω hω_τ hω_sq
  change Tendsto (fun i ↦ (τ (k i) ω : ℝ) / (k i : ℝ)) atTop (𝓝 c) at hω_τ
  have hτ_top : Tendsto (fun i ↦ τ (k i) ω) atTop atTop := by
    refine tendsto_natCast_atTop_iff.mp <|
      tendsto_atTop_mono' atTop (f₁ := fun i ↦ (c / 2) * (k i : ℝ)) ?_
        (Tendsto.const_mul_atTop (half_pos hc) (tendsto_natCast_atTop_atTop.comp hk_top))
    filter_upwards [hω_τ.eventually (Ioi_mem_nhds (half_lt_self hc)),
      hk_top.eventually (eventually_ge_atTop 1)] with i hi hki
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr hki)).mp hi).le
  have hprod : Tendsto (fun i ↦
      ((f (ω (τ (k i) ω))) ^ 2 / (τ (k i) ω : ℝ)) * ((τ (k i) ω : ℝ) / (k i : ℝ)))
      atTop (𝓝 (0 * c)) := (hω_sq.comp hτ_top).mul hω_τ
  rw [zero_mul] at hprod
  have hsq_k : Tendsto (fun i ↦ (f (ω (τ (k i) ω))) ^ 2 / (k i : ℝ)) atTop (𝓝 0) :=
    hprod.congr' <| (hτ_top.eventually (eventually_ge_atTop 1)).mono fun i hi ↦ by
      have hτ0 : (τ (k i) ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hτ0]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun i ↦ √((f (ω (τ (k i) ω))) ^ 2 / (k i : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_k
  refine hsqrt.congr fun i ↦ ?_
  dsimp only [k, Function.comp_apply]
  rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

end NullVisitsAndRandomIndex

/-! ### 3. Poisson-Equation Martingale Decomposition and Universal Markov Chain CLT -/

section PoissonVarianceAndMartingaleCLT

variable {E : Type*} [MeasurableSpace E]

/-- **Pathwise Poisson telescoping identity**: if `J y - ∫ y', J y' ∂(κ y) = j y - c` for all
`y : E`, then for every horizon `n : ℕ` and trajectory `ω : ℕ → E`,
`∑ i ∈ Finset.range n, (j (ω i) - c) =
  (∑ i ∈ Finset.Icc 1 n, (J (ω i) - ∫ y', J y' ∂(κ (ω (i - 1))))) - J (ω n) + J (ω 0)`. -/
theorem sum_range_sub_eq_sum_Icc_sub (κ : Kernel E E) {J j : E → ℝ} {c : ℝ}
    (hpoiss : ∀ y, J y - ∫ y', J y' ∂(κ y) = j y - c) (n : ℕ) (ω : ℕ → E) :
    ∑ i ∈ Finset.range n, (j (ω i) - c) =
      (∑ i ∈ Finset.Icc 1 n, (J (ω i) - ∫ y', J y' ∂(κ (ω (i - 1))))) - J (ω n) + J (ω 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel,
      ← hpoiss (ω n)]
    ring

private lemma sum_Icc_diff_eq_sum_range_diff (κ : Kernel E E) (J : E → ℝ) (n : ℕ) (ω : ℕ → E) :
    ∑ i ∈ Finset.Icc 1 n, (J (ω i) - ∫ y', J y' ∂(κ (ω (i - 1)))) =
      ∑ j ∈ Finset.range n, (J (ω (j + 1)) - ∫ y', J y' ∂(κ (ω j))) := by
  symm
  exact Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ by simp)

private lemma condVar_eq_sub_of_memLp {κ : Kernel E E} [IsMarkovKernel κ] {J : E → ℝ} {x : E}
    (hJ_lp : MemLp J 2 (κ x)) :
    ∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x) =
      (∫ y, J y ^ 2 ∂(κ x)) - (∫ y, J y ∂(κ x)) ^ 2 := by
  let m : ℝ := ∫ y', J y' ∂(κ x)
  have hJ_int : Integrable J (κ x) := hJ_lp.integrable one_le_two
  have hJ2_int : Integrable (fun y ↦ J y ^ 2) (κ x) := hJ_lp.integrable_sq
  have hsub_int : Integrable (fun y ↦ J y ^ 2 - (2 * m) * J y) (κ x) :=
    hJ2_int.sub (hJ_int.const_mul _)
  rw [show (fun y ↦ (J y - m) ^ 2) =
      fun y ↦ (J y ^ 2 - (2 * m) * J y) + m ^ 2 by ext y; ring,
    integral_add hsub_int (integrable_const _), integral_sub hJ2_int (hJ_int.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  dsimp only [m]; ring

private lemma measurable_condVar (κ : Kernel E E) [IsMarkovKernel κ] {J : E → ℝ}
    (hJ : Measurable J) :
    Measurable fun x ↦ ∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x) := by
  have hm : Measurable fun x ↦ ∫ y', J y' ∂(κ x) :=
    hJ.stronglyMeasurable.integral_kernel.measurable
  exact (((hJ.comp measurable_snd).sub
    (hm.comp measurable_fst)).pow_const 2).stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- The stationary one-step conditional variance
`∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ` is always nonnegative. -/
theorem integral_condVar_nonneg (κ : Kernel E E) (μ : Measure E) (J : E → ℝ) :
    0 ≤ ∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Under `κ.Invariant μ` and `MemLp J 2 μ`, the one-step conditional variance
`x ↦ ∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)` is `μ`-integrable. -/
theorem Invariant.integrable_condVar {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E}
    (hμ : κ.Invariant μ) {J : E → ℝ} (hJ_lp : MemLp J 2 μ) :
    Integrable (fun x ↦ ∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) μ := by
  have hbind : MemLp J 2 (μ.bind κ) := by rwa [hμ.def]
  have hint_sq2 : Integrable (fun x ↦ ∫ y, J y ^ 2 ∂(κ x)) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      ((Measure.memLp_two_bind_iff κ.aemeasurable hbind.aestronglyMeasurable).mp hbind).2
  have hm_lp : MemLp (fun x ↦ ∫ y, J y ∂(κ x)) 2 μ :=
    Measure.memLp_integral_bind one_le_two (c := 1) κ.aemeasurable
      (Eventually.of_forall fun _ ↦ by simp) hbind
  refine (hint_sq2.sub hm_lp.integrable_sq).congr ?_
  filter_upwards [Measure.ae_memLp_bind κ.aemeasurable hbind] with x hx_lp
  exact (condVar_eq_sub_of_memLp hx_lp).symm

/-- **Stationary second-moment identity for the one-step conditional variance**: for a Markov
kernel `κ` with invariant measure `μ` and `J ∈ L²(μ)`,
`∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ =
  ∫ x, J x ^ 2 ∂μ - ∫ x, (∫ y, J y ∂(κ x)) ^ 2 ∂μ`. -/
theorem Invariant.integral_condVar_eq_sub {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E}
    (hμ : κ.Invariant μ) {J : E → ℝ} (hJ_lp : MemLp J 2 μ) :
    ∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ =
      ∫ x, J x ^ 2 ∂μ - ∫ x, (∫ y, J y ∂(κ x)) ^ 2 ∂μ := by
  have hbind : MemLp J 2 (μ.bind κ) := by rwa [hμ.def]
  have hint_sq2 : Integrable (fun x ↦ ∫ y, J y ^ 2 ∂(κ x)) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      ((Measure.memLp_two_bind_iff κ.aemeasurable hbind.aestronglyMeasurable).mp hbind).2
  have hint_m2 : Integrable (fun x ↦ (∫ y, J y ∂(κ x)) ^ 2) μ :=
    (Measure.memLp_integral_bind one_le_two (c := 1) κ.aemeasurable
      (Eventually.of_forall fun _ ↦ by simp) hbind).integrable_sq
  have hae : (fun x ↦ ∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) =ᵐ[μ]
      fun x ↦ (∫ y, J y ^ 2 ∂(κ x)) - (∫ y, J y ∂(κ x)) ^ 2 :=
    (Measure.ae_memLp_bind κ.aemeasurable hbind).mono fun _ hx ↦ condVar_eq_sub_of_memLp hx
  have hJ2_bind : ∫ x, (∫ y, J y ^ 2 ∂(κ x)) ∂μ = ∫ x, J x ^ 2 ∂μ := by
    have hb := Measure.integral_bind (μ := μ) (K := κ) κ.aemeasurable (f := fun y ↦ J y ^ 2)
      (by rw [hμ.def]; exact hJ_lp.integrable_sq)
    rw [hμ.def] at hb; exact hb.symm
  rw [integral_congr_ae hae, integral_sub hint_sq2 hint_m2, hJ2_bind]

/-- **Poisson inner-product variance formula**: if `J x - ∫ y, J y ∂(κ x) = g₀ x` for `μ`-almost
every `x`, then
`∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ =
  2 * ∫ x, g₀ x * J x ∂μ - ∫ x, g₀ x ^ 2 ∂μ`. -/
theorem Invariant.integral_condVar_eq_two_mul_sub {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} (hμ : κ.Invariant μ) {J g₀ : E → ℝ} (hJ_lp : MemLp J 2 μ)
    (hg₀ : ∀ᵐ x ∂μ, J x - ∫ y, J y ∂(κ x) = g₀ x) :
    ∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ =
      2 * ∫ x, g₀ x * J x ∂μ - ∫ x, g₀ x ^ 2 ∂μ := by
  have hm_lp : MemLp (fun x ↦ ∫ y, J y ∂(κ x)) 2 μ :=
    Measure.memLp_integral_bind one_le_two (c := 1) κ.aemeasurable
      (Eventually.of_forall fun _ ↦ by simp) (by rwa [hμ.def])
  have hg₀_lp : MemLp g₀ 2 μ := (hJ_lp.sub hm_lp).ae_eq hg₀
  have hprod_int : Integrable (fun x ↦ g₀ x * J x) μ := hg₀_lp.integrable_mul hJ_lp
  have hg₀2_int : Integrable (fun x ↦ g₀ x ^ 2) μ := hg₀_lp.integrable_sq
  rw [hμ.integral_condVar_eq_sub hJ_lp,
    ← integral_sub hJ_lp.integrable_sq hm_lp.integrable_sq]
  have hae : (fun x ↦ J x ^ 2 - (∫ y, J y ∂(κ x)) ^ 2) =ᵐ[μ]
      fun x ↦ 2 * (g₀ x * J x) - g₀ x ^ 2 := by
    filter_upwards [hg₀] with x hx
    have hm_eq : ∫ y, J y ∂(κ x) = J x - g₀ x := by linarith
    change J x ^ 2 - (∫ y, J y ∂(κ x)) ^ 2 = 2 * (g₀ x * J x) - g₀ x ^ 2
    rw [hm_eq]; ring
  rw [integral_congr_ae hae, integral_sub (hprod_int.const_mul 2) hg₀2_int, integral_const_mul]

/-- Nonnegativity `0 ≤ 2 * ∫ x, g₀ x * J x ∂μ - ∫ x, g₀ x ^ 2 ∂μ` for any `L²(μ)` solution `J` of
`J x - ∫ y, J y ∂(κ x) = g₀ x` `μ`-almost everywhere. -/
theorem Invariant.two_mul_integral_mul_sub_sq_nonneg {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} (hμ : κ.Invariant μ) {J g₀ : E → ℝ} (hJ_lp : MemLp J 2 μ)
    (hg₀ : ∀ᵐ x ∂μ, J x - ∫ y, J y ∂(κ x) = g₀ x) :
    0 ≤ 2 * ∫ x, g₀ x * J x ∂μ - ∫ x, g₀ x ^ 2 ∂μ :=
  (hμ.integral_condVar_eq_two_mul_sub hJ_lp hg₀) ▸ κ.integral_condVar_nonneg μ J

/-- One-step conditional expectation of `F (ω j, ω (j + 1))` given `Filtration.piLE j` under
`markovChainLaw ξ κ`. -/
private lemma condExp_pair_succ_markovChainLaw {ξ : Measure E} [IsFiniteMeasure ξ]
    (κ : Kernel E E) [IsMarkovKernel κ] (j : ℕ) {F : E × E → ℝ} (hF : Measurable F)
    (hF_int : Integrable (fun ω : ℕ → E ↦ F (ω j, ω (j + 1))) (markovChainLaw ξ κ)) :
    (markovChainLaw ξ κ)[fun ω ↦ F (ω j, ω (j + 1)) | Filtration.piLE j]
      =ᵐ[markovChainLaw ξ κ] fun ω ↦ ∫ y, F (ω j, y) ∂(κ (ω j)) := by
  let Q := markovChainLaw ξ κ
  let pre : (ℕ → E) → (Fin (j + 1) → E) := fun ω i ↦ ω i.val
  have hpre : Measurable pre := by fun_prop
  let lastEval : (Fin (j + 1) → E) → E := fun w ↦ w (Fin.last j)
  have hlast : Measurable lastEval := measurable_pi_apply (Fin.last j)
  let K : Kernel (Fin (j + 1) → E) E := κ.comap lastEval hlast
  let pairMap : (ℕ → E) → (Fin (j + 1) → E) × E := fun ω ↦ (pre ω, ω (j + 1))
  have hpair : Measurable pairMap := hpre.prodMk (measurable_pi_apply (j + 1))
  let Φ : (Fin (j + 1) → E) × E → ℝ := fun p ↦ F (lastEval p.1, p.2)
  have hΦ_meas : Measurable Φ := hF.comp ((hlast.comp measurable_fst).prodMk measurable_snd)
  have hjoint := markovChainLaw_map_prefix_succ_eq_compProd ξ κ j
  have hΦ_map : Integrable Φ (Q.map pairMap) :=
    (integrable_map_measure hΦ_meas.aestronglyMeasurable hpair.aemeasurable).mpr hF_int
  have hΦ_cp : Integrable Φ ((Q.map pre) ⊗ₘ K) := hjoint ▸ hΦ_map
  let gPre : (Fin (j + 1) → E) → ℝ := fun w ↦ ∫ y, Φ (w, y) ∂(K w)
  have hgPre_sm : StronglyMeasurable gPre :=
    hΦ_meas.stronglyMeasurable.integral_kernel_prod_right'
  have hgPre_int : Integrable gPre (Q.map pre) :=
    Integrable.mono ((Measure.integrable_compProd_iff hΦ_cp.aestronglyMeasurable).mp hΦ_cp).2
      hgPre_sm.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact norm_integral_le_integral_norm _)
  have hgQ_int : Integrable (fun ω ↦ gPre (pre ω)) Q :=
    (integrable_map_measure hgPre_sm.aestronglyMeasurable hpre.aemeasurable).mp hgPre_int
  have hgQ_eq : (fun ω : ℕ → E ↦ gPre (pre ω)) = fun ω ↦ ∫ y, F (ω j, y) ∂(κ (ω j)) := by
    ext ω; simp [gPre, Φ, K, lastEval, pre, Kernel.comap_apply]
  have hsm_piLE : StronglyMeasurable[Filtration.piLE j]
      (fun ω : ℕ → E ↦ ∫ y, F (ω j, y) ∂(κ (ω j))) :=
    (hF.stronglyMeasurable.integral_kernel_prod_right').comp_measurable (Filtration.adapted_piLE j)
  rw [← hgQ_eq]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ j) hF_int
    (fun _ _ _ ↦ hgQ_int.integrableOn) ?_ ?_).symm
  · intro s hs _
    rw [Filtration.piLE_eq_comap_prefix] at hs
    obtain ⟨A, hA, rfl⟩ := hs
    have hfib : pairMap ⁻¹' (A ×ˢ Set.univ) = pre ⁻¹' A := by ext ω; simp [pairMap]
    change ∫ ω in pre ⁻¹' A, gPre (pre ω) ∂Q = ∫ ω in pre ⁻¹' A, Φ (pairMap ω) ∂Q
    rw [← setIntegral_map hA hgPre_sm.aestronglyMeasurable hpre.aemeasurable, ← hfib,
      ← setIntegral_map (hA.prod .univ) hΦ_map.aestronglyMeasurable hpair.aemeasurable, hjoint,
      Measure.setIntegral_compProd hA .univ hΦ_cp.integrableOn]
    simp [gPre]
  · rw [hgQ_eq]; exact hsm_piLE.aestronglyMeasurable

/-- Tail conditional variance integrand for the conditional Lindeberg verification. -/
private noncomputable def condTailVar (κ : Kernel E E) (J : E → ℝ) (M : ℝ) (x : E) : ℝ :=
  ∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 *
    Set.indicator {y | M < |J y - ∫ y', J y' ∂(κ x)|} 1 y ∂(κ x)

private lemma measurable_condTailVar (κ : Kernel E E) [IsMarkovKernel κ] {J : E → ℝ}
    (hJ : Measurable J) (M : ℝ) : Measurable (condTailVar κ J M) := by
  let m : E → ℝ := fun x ↦ ∫ y', J y' ∂(κ x)
  have hm : Measurable m := hJ.stronglyMeasurable.integral_kernel.measurable
  have hdiff : Measurable fun p : E × E ↦ J p.2 - m p.1 :=
    (hJ.comp measurable_snd).sub (hm.comp measurable_fst)
  have hind : Measurable (Set.indicator {p : E × E | M < |J p.2 - m p.1|} (1 : E × E → ℝ)) :=
    measurable_const.indicator (measurableSet_lt measurable_const hdiff.norm)
  have heq : (fun p : E × E ↦ (J p.2 - m p.1) ^ 2 *
      Set.indicator {y | M < |J y - m p.1|} 1 p.2) =
      fun p ↦ (J p.2 - m p.1) ^ 2 *
        Set.indicator {q : E × E | M < |J q.2 - m q.1|} (1 : E × E → ℝ) p := by
    ext p; by_cases hp : M < |J p.2 - m p.1| <;> simp [hp]
  have hprod : StronglyMeasurable fun p : E × E ↦
      (J p.2 - m p.1) ^ 2 * Set.indicator {y | M < |J y - m p.1|} 1 p.2 := by
    rw [heq]; exact ((hdiff.pow_const 2).mul hind).stronglyMeasurable
  exact hprod.integral_kernel_prod_right'.measurable

private lemma exists_nat_integral_condTailVar_lt {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} (hμ : κ.Invariant μ) {J : E → ℝ}
    (hJ : Measurable J) (hJ_lp : MemLp J 2 μ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, Integrable ({x | MemLp J 2 (κ x)}.indicator (condTailVar κ J (M : ℝ))) μ ∧
      ∫ x, {x | MemLp J 2 (κ x)}.indicator (condTailVar κ J (M : ℝ)) x ∂μ < η := by
  let m : E → ℝ := fun x ↦ ∫ y', J y' ∂(κ x)
  let σ2 : E → ℝ := fun x ↦ ∫ y, (J y - m x) ^ 2 ∂(κ x)
  have hσ2_nn (x : E) : 0 ≤ σ2 x := integral_nonneg fun _ ↦ sq_nonneg _
  have hσ2_int : Integrable σ2 μ := hμ.integrable_condVar hJ_lp
  let Lset : Set E := {x | MemLp J 2 (κ x)}
  have hL_eq : Lset = {x | Integrable (fun y ↦ ‖J y‖ ^ 2) (κ x)} := by
    ext x; simp [Lset, memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable]
  have hL_meas : MeasurableSet Lset :=
    hL_eq ▸ ProbabilityTheory.measurableSet_integrable (hJ.norm.pow_const 2).stronglyMeasurable
  let ψ : ℕ → E → ℝ := fun M ↦ Lset.indicator (condTailVar κ J (M : ℝ))
  have hψ_meas (M : ℕ) : Measurable (ψ M) := (measurable_condTailVar κ hJ (M : ℝ)).indicator hL_meas
  have hψ_nn (M : ℕ) (x : E) : 0 ≤ ψ M x := by
    dsimp only [ψ]
    by_cases hx : x ∈ Lset
    · rw [Set.indicator_of_mem hx]
      exact integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    · simp [hx]
  have hψ_le (M : ℕ) (x : E) : ψ M x ≤ σ2 x := by
    dsimp only [ψ]
    by_cases hx : x ∈ Lset
    · rw [Set.indicator_of_mem hx]
      have hdom : Integrable (fun y ↦ (J y - m x) ^ 2) (κ x) :=
        (hx.sub (memLp_const _)).integrable_sq
      have hm_y : Measurable fun y ↦
          (J y - m x) ^ 2 * Set.indicator {y' | (M : ℝ) < |J y' - m x|} 1 y :=
        ((hJ.sub measurable_const).pow_const 2).mul
          (measurable_const.indicator (measurableSet_lt measurable_const
            (hJ.sub measurable_const).norm))
      exact integral_mono (Integrable.mono' hdom hm_y.aestronglyMeasurable
        (.of_forall fun y ↦ norm_mul_indicator_one_le (sq_nonneg _) _ y)) hdom
        fun y ↦ mul_indicator_one_le (sq_nonneg _) _ y
    · simp [hx, hσ2_nn x]
  have hψ_int (M : ℕ) : Integrable (ψ M) μ :=
    Integrable.mono' hσ2_int (hψ_meas M).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hψ_nn M x)]; exact hψ_le M x)
  have hψ_pt (x : E) : Tendsto (fun M : ℕ ↦ ψ M x) atTop (𝓝 0) := by
    dsimp only [ψ]
    by_cases hx : x ∈ Lset
    · simp_rw [Set.indicator_of_mem hx]
      rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂(κ x) by simp]
      have hdom : Integrable (fun y ↦ (J y - m x) ^ 2) (κ x) :=
        (hx.sub (memLp_const _)).integrable_sq
      refine tendsto_integral_of_dominated_convergence (fun y ↦ (J y - m x) ^ 2)
        (fun M ↦ (((hJ.sub measurable_const).pow_const 2).mul
          (measurable_const.indicator (measurableSet_lt measurable_const
            (hJ.sub measurable_const).norm))).aestronglyMeasurable)
        hdom (fun _ ↦ .of_forall fun y ↦ norm_mul_indicator_one_le (sq_nonneg _) _ y)
        (Eventually.of_forall fun y ↦ ?_)
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt |J y - m x|
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
      have hnot : ¬ ((M : ℝ) < |J y - m x|) := not_lt.mpr (hM₀.le.trans (Nat.cast_le.mpr hM))
      dsimp only [condTailVar]
      rw [Set.indicator_of_notMem (show y ∉ {y' | (M : ℝ) < |J y' - ∫ y', J y' ∂(κ x)|} from hnot),
        mul_zero]
    · simp [hx]
  have hψ_lim : Tendsto (fun M : ℕ ↦ ∫ x, ψ M x ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂μ by simp]
    exact tendsto_integral_of_dominated_convergence σ2 (fun M ↦ (hψ_meas M).aestronglyMeasurable)
      hσ2_int (fun M ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hψ_nn M x)]; exact hψ_le M x)
      (Eventually.of_forall hψ_pt)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hψ_lim.eventually (Iio_mem_nhds hη))
  exact ⟨M, hψ_int M, hM M le_rfl⟩

/-- **Universal Martingale Central Limit Theorem for Markov Chains (`Finset.Icc 1 n` form)**:
if `μ` is a `κ`-invariant probability measure, `κ.HasUniversalSLLN μ` holds, and `J : E → ℝ` is
measurable with `MemLp J 2 μ`, let `v := ∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ`.
Then for every initial probability measure `ξ` on `E` and any `Z` with law
`gaussianReal 0 v.toNNReal`, the normalized martingale sums
`(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (J (ω i) - ∫ y', J y' ∂(κ (ω (i - 1))))` converge in
distribution under `markovChainLaw ξ κ` to `Z`. -/
theorem HasUniversalSLLN.tendstoInDistribution_martingale_Icc {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (hlln : κ.HasUniversalSLLN μ) (hμ : κ.Invariant μ)
    {J : E → ℝ} (hJ : Measurable J) (hJ_lp : MemLp J 2 μ)
    (ξ : Measure E) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (J (ω i) - ∫ y', J y' ∂(κ (ω (i - 1)))))
      atTop Z (fun _ ↦ markovChainLaw ξ κ) P' := by
  let Q := markovChainLaw ξ κ
  let m : E → ℝ := fun x ↦ ∫ y', J y' ∂(κ x)
  have hm_meas : Measurable m := hJ.stronglyMeasurable.integral_kernel.measurable
  let σ2 : E → ℝ := fun x ↦ ∫ y, (J y - m x) ^ 2 ∂(κ x)
  have hσ2_meas : Measurable σ2 := measurable_condVar κ hJ
  have hσ2_nn (x : E) : 0 ≤ σ2 x := integral_nonneg fun _ ↦ sq_nonneg _
  have hσ2_int : Integrable σ2 μ := hμ.integrable_condVar hJ_lp
  let v : ℝ := ∫ x, σ2 x ∂μ
  let Lset : Set E := {x | MemLp J 2 (κ x)}
  have hL_meas : MeasurableSet Lset := by
    have hL_eq : Lset = {x | Integrable (fun y ↦ ‖J y‖ ^ 2) (κ x)} := by
      ext x; simp [Lset, memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable]
    exact hL_eq ▸ ProbabilityTheory.measurableSet_integrable
      (hJ.norm.pow_const 2).stronglyMeasurable
  let N : Set E := Lsetᶜ
  have hN_null : μ N = 0 :=
    ae_iff.mp (Measure.ae_memLp_bind κ.aemeasurable (by rwa [hμ.def]))
  let G : ℕ → Set E := fun n ↦ Lset ∩ {x | σ2 x ≤ (n : ℝ)}
  have hG_meas (n : ℕ) : MeasurableSet (G n) :=
    hL_meas.inter (measurableSet_le hσ2_meas measurable_const)
  let F_step : ℕ → E × E → ℝ := fun n p ↦
    (√(n : ℝ))⁻¹ * (G n).indicator (1 : E → ℝ) p.1 * (J p.2 - m p.1)
  have hF_meas (n : ℕ) : Measurable (F_step n) :=
    (measurable_const.mul ((measurable_const.indicator (hG_meas n)).comp measurable_fst)).mul
      ((hJ.comp measurable_snd).sub (hm_meas.comp measurable_fst))
  let ξ_arr : ℕ → ℕ → (ℕ → E) → ℝ := fun n j ω ↦ F_step n (ω j, ω (j + 1))
  let ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) := fun _ ↦ Filtration.piLE
  have hξ_mem (n j : ℕ) : MemLp (ξ_arr n j) 2 Q := by
    have hF_sq_cp : Integrable (fun p : E × E ↦ (F_step n p) ^ 2) ((Q.map fun ω ↦ ω j) ⊗ₘ κ) := by
      refine (Measure.integrable_compProd_iff
        ((hF_meas n).pow_const 2).aestronglyMeasurable).mpr ⟨.of_forall fun x ↦ ?_, ?_⟩
      · by_cases hx : x ∈ G n
        · exact (((hx.1.sub (memLp_const (m x))).const_mul (√(n : ℝ))⁻¹).integrable_sq).congr
            (Eventually.of_forall fun y ↦ by simp [F_step, hx])
        · simp [F_step, hx]
      · have hnorm_sm :=
          ((hF_meas n).pow_const 2).norm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        refine Integrable.of_bound hnorm_sm.aestronglyMeasurable
          (1 : ℝ) (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        by_cases hx : x ∈ G n
        · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp [F_step]
          · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
            have heq : (fun y ↦ ‖(F_step n (x, y)) ^ 2‖) = fun y ↦ (n : ℝ)⁻¹ * (J y - m x) ^ 2 := by
              ext y
              simp only [F_step, hx, indicator_of_mem, Pi.one_apply, mul_one, mul_pow, inv_pow,
                Real.sq_sqrt hnR.le]
              exact Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hnR.le) (sq_nonneg _))
            rw [heq, integral_const_mul]
            exact (mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hnR.le)).trans_eq
              (inv_mul_cancel₀ hnR.ne')
        · simp [F_step, hx]
    have hF_lp_map : MemLp (F_step n) 2 (Q.map fun ω ↦ (ω j, ω (j + 1))) := by
      rw [markovChainLaw_map_pair_succ ξ κ j]
      exact (memLp_two_iff_integrable_sq (hF_meas n).aestronglyMeasurable).mpr hF_sq_cp
    exact (memLp_map_measure_iff hF_lp_map.aestronglyMeasurable
      ((measurable_pi_apply j).prodMk (measurable_pi_apply (j + 1))).aemeasurable).mp hF_lp_map
  have hξ_mda : IsMartingaleDiffArray ξ_arr ℱ id (fun _ ↦ Q) := by
    rw [isMartingaleDiffArray_iff]; intro n j _
    have hj_le : Measurable[Filtration.piLE (j + 1)] (fun ω : ℕ → E ↦ ω j) :=
      (Filtration.adapted_piLE j).mono (Filtration.piLE.mono (Nat.le_succ j)) le_rfl
    have hsm := (hF_meas n).stronglyMeasurable.comp_measurable
      (hj_le.prodMk (Filtration.adapted_piLE (j + 1)))
    have hint := (hξ_mem n j).integrable one_le_two
    refine ⟨hsm, hξ_mem n j, hint, (condExp_pair_succ_markovChainLaw κ j (hF_meas n) hint).trans
      (Eventually.of_forall fun ω ↦ ?_)⟩
    dsimp only [F_step]
    by_cases hω : ω j ∈ G n
    · simp only [hω, indicator_of_mem, Pi.one_apply, mul_one, integral_const_mul]
      rw [integral_sub (hω.1.integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      dsimp only [m]; simp
    · simp [hω]
  have hstab_ae : ∀ᵐ ω ∂Q, ∃ K : ℕ, ∃ N₀ : ℕ, K ≤ N₀ ∧ ∀ n ≥ N₀,
      (∀ j, K ≤ j → j < n → ω j ∈ G n) ∧ (∀ j < K, ω j ∈ G n ↔ ω j ∉ N) := by
    filter_upwards [hlln.ae_eventually_notMem_of_measure_eq_zero hμ hL_meas.compl hN_null ξ,
      hlln.ae_tendsto_div_nat hσ2_meas hσ2_int ξ] with ω hω_N hω_σ
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω_N
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hω_σ.eventually (Iio_mem_nhds zero_lt_one))
    let K : ℕ := max (max K₁ K₂) 1
    let M_K : ℝ := ∑ j ∈ Finset.range K, σ2 (ω j)
    refine ⟨K, max K ⌈M_K⌉₊, le_max_left _ _, fun n hn ↦ ⟨fun j hKj hjn ↦ ?_, fun j hjK ↦ ?_⟩⟩
    · refine ⟨not_not.mp (hK₁ j ((le_trans (le_max_left K₁ K₂) (le_max_left _ 1)).trans hKj)), ?_⟩
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr ((le_max_right _ 1).trans hKj)
      have hdiv_lt := hK₂ j ((le_trans (le_max_right K₁ K₂) (le_max_left _ 1)).trans hKj)
      exact ((div_lt_one hj_pos).mp hdiv_lt).le.trans (Nat.cast_le.mpr hjn.le)
    · have hle_MK : σ2 (ω j) ≤ M_K :=
        Finset.single_le_sum (fun i _ ↦ hσ2_nn (ω i)) (Finset.mem_range.mpr hjK)
      have hMK_le_n : M_K ≤ (n : ℝ) :=
        (Nat.le_ceil M_K).trans (Nat.cast_le.mpr ((le_max_right K ⌈M_K⌉₊).trans hn))
      simp [G, N, hle_MK.trans hMK_le_n]
  have hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ Q.real {ω | ε ≤
      |rowPredictableQuadVar ξ_arr ℱ id (fun _ ↦ Q) n ω - (v.toNNReal : ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    let V_det : ℕ → (ℕ → E) → ℝ := fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (G n).indicator σ2 (ω j)
    have hV_ae_eq (n : ℕ) : rowPredictableQuadVar ξ_arr ℱ id (fun _ ↦ Q) n =ᵐ[Q] V_det n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact Eventually.of_forall fun ω ↦ by simp [V_det, rowPredictableQuadVar_def]
      · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hall : ∀ j : Fin n, ∀ᵐ ω ∂Q,
            (Q[fun ω' ↦ (ξ_arr n j.val ω') ^ 2 | Filtration.piLE j.val]) ω =
              (n : ℝ)⁻¹ * (G n).indicator σ2 (ω j.val) := fun j ↦ by
          refine (condExp_pair_succ_markovChainLaw κ j.val ((hF_meas n).pow_const 2)
            (hξ_mem n j.val).integrable_sq).trans (Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          by_cases hω : ω j.val ∈ G n
          · have heq : (fun y ↦ (F_step n (ω j.val, y)) ^ 2) =
                fun y ↦ (n : ℝ)⁻¹ * (J y - m (ω j.val)) ^ 2 := by
              ext y; simp [F_step, hω, mul_pow, inv_pow, Real.sq_sqrt hnR.le]
            rw [heq, integral_const_mul, indicator_of_mem hω]
          · simp [F_step, hω]
        filter_upwards [eventually_all.mpr hall] with ω hω
        dsimp only [V_det]; rw [rowPredictableQuadVar_def, id_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    have hVdet_meas (n : ℕ) : AEStronglyMeasurable (V_det n) Q :=
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        (hσ2_meas.indicator (hG_meas n)).comp (measurable_pi_apply j))).aestronglyMeasurable
    have hVdet_ae_lim : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ V_det n ω) atTop (𝓝 (v.toNNReal : ℝ)) := by
      rw [Real.coe_toNNReal v (κ.integral_condVar_nonneg μ J)]
      filter_upwards [hlln.ae_tendsto_cesaro ξ hσ2_meas hσ2_int, hstab_ae]
        with ω hω_ces ⟨K, N₀, hKN₀, hN₀⟩
      let C_ω : ℝ := ∑ j ∈ Finset.range K, N.indicator σ2 (ω j)
      have hrem : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C_ω) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C_ω
      have hdiff_lim := hω_ces.sub hrem; rw [sub_zero] at hdiff_lim
      refine hdiff_lim.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
      obtain ⟨h1, h2⟩ := hN₀ n hn
      dsimp only [V_det]
      have hsub := sum_range_sub_of_tail_eq_zero (hKN₀.trans hn)
        (u := fun j ↦ σ2 (ω j)) (v := fun j ↦ (G n).indicator σ2 (ω j))
        fun j hKj hjn ↦ (indicator_of_mem (h1 j hKj hjn) σ2).symm
      have hhead : ∑ j ∈ Finset.range K, (σ2 (ω j) - (G n).indicator σ2 (ω j)) = C_ω :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          by_cases hjN : ω j ∈ N
          · simp [hjN, show ω j ∉ G n from fun hg ↦ (h2 j hj').mp hg hjN]
          · simp [hjN, (h2 j hj').mpr hjN]
      rw [← mul_sub, show ∑ j ∈ Finset.range n, (G n).indicator σ2 (ω j) =
        (∑ k ∈ Finset.range n, σ2 (ω k)) - C_ω by linarith [hsub, hhead]]
    exact (tendsto_measureReal_abs_sub_of_ae_tendsto hVdet_meas hVdet_ae_lim ε hε).congr fun n ↦
      measureReal_congr ((hV_ae_eq n).mono fun _ hω ↦ by simp [hω])
  have hL : IsCondLindebergArray ξ_arr ℱ id (fun _ ↦ Q) := by
    rw [isCondLindebergArray_iff]; intro ε hε δ hδ
    obtain ⟨M, hψ_int, hM_int⟩ := exists_nat_integral_condTailVar_lt hμ hJ hJ_lp (half_pos hδ)
    let ψ : E → ℝ := Lset.indicator (condTailVar κ J (M : ℝ))
    have hψ_meas : Measurable ψ := (measurable_condTailVar κ hJ (M : ℝ)).indicator hL_meas
    have hψ_nn (x : E) : 0 ≤ ψ x := by
      dsimp only [ψ]; by_cases hx : x ∈ Lset
      · rw [Set.indicator_of_mem hx]
        exact integral_nonneg fun _ ↦
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      · simp [hx]
    let A_ψ : ℕ → (ℕ → E) → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ψ (ω j)
    have hAψ_aesm (n : ℕ) : AEStronglyMeasurable (A_ψ n) Q :=
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        hψ_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
    have hAψ_prob := tendsto_measureReal_abs_sub_of_ae_tendsto hAψ_aesm
      (hlln.ae_tendsto_cesaro ξ hψ_meas hψ_int) (δ / 2) (half_pos hδ)
    have hAψ_tail : Tendsto (fun n ↦ Q.real {ω | δ ≤ A_ψ n ω}) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact (le_abs_self _).trans' (by linarith [hM_int])) hAψ_prob
    have hε_sqrt : Tendsto (fun n : ℕ ↦ ε * √(n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hAψ_tail
    filter_upwards [eventually_ge_atTop 1,
      hε_sqrt.eventually (eventually_ge_atTop (M : ℝ))] with n hn1 hnM
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
    have hall : ∀ j : Fin n, ∀ᵐ ω ∂Q,
        (Q[fun ω' ↦ (ξ_arr n j.val ω') ^ 2 *
          Set.indicator {ω'' | ε < |ξ_arr n j.val ω''|} 1 ω' | Filtration.piLE j.val]) ω ≤
            (n : ℝ)⁻¹ * ψ (ω j.val) := fun j ↦ by
      let H_step : E × E → ℝ := fun p ↦ (F_step n p) ^ 2 * Set.indicator {q | ε < |F_step n q|} 1 p
      have hH_meas : Measurable H_step := ((hF_meas n).pow_const 2).mul
        (measurable_const.indicator (measurableSet_lt measurable_const (hF_meas n).norm))
      have hH_int : Integrable (fun ω' ↦ H_step (ω' j.val, ω' (j.val + 1))) Q :=
        Integrable.mono' (hξ_mem n j.val).integrable_sq
          (hH_meas.comp ((measurable_pi_apply j.val).prodMk
            (measurable_pi_apply (j.val + 1)))).aestronglyMeasurable
          (.of_forall fun _ ↦ norm_mul_indicator_one_le (sq_nonneg _) _ _)
      filter_upwards [condExp_pair_succ_markovChainLaw κ j.val hH_meas hH_int] with ω hce
      change (Q[fun ω' ↦ H_step (ω' j.val, ω' (j.val + 1)) | Filtration.piLE j.val]) ω ≤ _
      rw [hce]
      by_cases hωG : ω j.val ∈ G n
      · have hxL : ω j.val ∈ Lset := hωG.1
        have hdom : Integrable (fun y ↦ (J y - m (ω j.val)) ^ 2) (κ (ω j.val)) :=
          (hxL.sub (memLp_const _)).integrable_sq
        have hint1 : Integrable (fun y ↦ H_step (ω j.val, y)) (κ (ω j.val)) :=
          Integrable.mono' (hdom.const_mul (n : ℝ)⁻¹)
            (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (.of_forall fun y ↦ by
              dsimp only [H_step, F_step]
              simp only [hωG, indicator_of_mem, Pi.one_apply, mul_one, mul_pow, inv_pow,
                Real.sq_sqrt hnR.le]
              exact norm_mul_indicator_one_le
                (mul_nonneg (inv_nonneg.mpr hnR.le) (sq_nonneg _)) _ _)
        have hint2 : Integrable (fun y ↦ (n : ℝ)⁻¹ *
            ((J y - m (ω j.val)) ^ 2 * Set.indicator {y' | (M : ℝ) < |J y' - m (ω j.val)|} 1 y))
            (κ (ω j.val)) :=
          (Integrable.mono' hdom
            (((hJ.sub measurable_const).pow_const 2).mul
              (measurable_const.indicator (measurableSet_lt measurable_const
                (hJ.sub measurable_const).norm))).aestronglyMeasurable
            (.of_forall fun y ↦ norm_mul_indicator_one_le (sq_nonneg _) _ y)).const_mul (n : ℝ)⁻¹
        rw [show (n : ℝ)⁻¹ * ψ (ω j.val) = ∫ y, (n : ℝ)⁻¹ * ((J y - m (ω j.val)) ^ 2 *
            Set.indicator {y' | (M : ℝ) < |J y' - m (ω j.val)|} 1 y) ∂(κ (ω j.val)) by
          rw [integral_const_mul]; simp [ψ, hxL, condTailVar, m]]
        refine integral_mono hint1 hint2 fun y ↦ ?_
        dsimp only [H_step]
        have hF_sq : (F_step n (ω j.val, y)) ^ 2 = (n : ℝ)⁻¹ * (J y - m (ω j.val)) ^ 2 := by
          simp [F_step, hωG, mul_pow, inv_pow, Real.sq_sqrt hnR.le]
        rw [hF_sq, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          (inv_nonneg.mpr hnR.le)
        by_cases hgt : (ω j.val, y) ∈ {q : E × E | ε < |F_step n q|}
        · have hgt' : ε < (√(n : ℝ))⁻¹ * |J y - m (ω j.val)| := by
            simpa only [Set.mem_ofPred_eq, F_step, hωG, indicator_of_mem, Pi.one_apply, mul_one,
              abs_mul, abs_inv, abs_of_pos hsqrt_pos, abs_one] using hgt
          have hM_lt : y ∈ {y' : E | (M : ℝ) < |J y' - m (ω j.val)|} :=
            (mul_comm ε √(n : ℝ) ▸ hnM).trans_lt ((lt_inv_mul_iff₀ hsqrt_pos).mp hgt')
          rw [indicator_of_mem hgt, indicator_of_mem hM_lt, Pi.one_apply, Pi.one_apply]
        · rw [indicator_of_notMem hgt]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · have h0 : ∀ y, H_step (ω j.val, y) = 0 := fun y ↦ by simp [H_step, F_step, hωG]
        simp [h0, mul_nonneg (inv_nonneg.mpr hnR.le) (hψ_nn _)]
    have hsum_ae : ∀ᵐ ω ∂Q, ∑ j ∈ Finset.range (id n),
        (Q[fun ω' ↦ (ξ_arr n j ω') ^ 2 *
          Set.indicator {ω'' | ε < |ξ_arr n j ω''|} 1 ω' | Filtration.piLE j]) ω ≤ A_ψ n ω := by
      filter_upwards [eventually_all.mpr hall] with ω hω
      dsimp only [id_eq, A_ψ]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (hsum_ae.mono fun _ hle hge ↦ hge.trans hle))
  have hclt_tr := hξ_mda.tendstoInDistribution_sum_of_condLindeberg hV_prob hL hZ
  refine tendstoInDistribution_of_ae_sub_tendsto_zero hclt_tr
    (fun n ↦ Finset.measurable_sum _ fun j _ ↦
      (hF_meas n).comp ((measurable_pi_apply j).prodMk (measurable_pi_apply (j + 1))))
    (fun n ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hJ.comp (measurable_pi_apply i)).sub (hm_meas.comp (measurable_pi_apply (i - 1))))) ?_
  filter_upwards [hstab_ae] with ω ⟨K, N₀, hKN₀, hN₀⟩
  let C_ω : ℝ := ∑ j ∈ Finset.range K, N.indicator 1 (ω j) * (J (ω (j + 1)) - m (ω j))
  have hlim : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * C_ω) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const C_ω
  refine hlim.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
  obtain ⟨h1, h2⟩ := hN₀ n hn
  dsimp only [id_eq, ξ_arr, F_step]
  rw [sum_Icc_diff_eq_sum_range_diff κ J n ω]
  have hfactor : ∑ j ∈ Finset.range n,
      (√(n : ℝ))⁻¹ * (G n).indicator (1 : E → ℝ) (ω j) * (J (ω (j + 1)) - m (ω j)) =
      (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n,
        (G n).indicator (1 : E → ℝ) (ω j) * (J (ω (j + 1)) - m (ω j)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hfactor]
  change (√(n : ℝ))⁻¹ * C_ω =
    (√(n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, (J (ω (j + 1)) - m (ω j))) -
      (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n,
        (G n).indicator (1 : E → ℝ) (ω j) * (J (ω (j + 1)) - m (ω j))
  rw [← mul_sub]; congr 1
  have hsub := sum_range_sub_of_tail_eq_zero (hKN₀.trans hn)
    (u := fun j ↦ J (ω (j + 1)) - m (ω j))
    (v := fun j ↦ (G n).indicator (1 : E → ℝ) (ω j) * (J (ω (j + 1)) - m (ω j)))
    fun j hKj hjn ↦ by rw [indicator_of_mem (h1 j hKj hjn), Pi.one_apply, one_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  by_cases hjN : ω j ∈ N
  · simp [hjN, show ω j ∉ G n from fun hg ↦ (h2 j hj').mp hg hjN]
  · simp [hjN, (h2 j hj').mpr hjN]

/-- **Universal Martingale Central Limit Theorem (`Finset.range n` form)**: 0-indexed restatement
of `HasUniversalSLLN.tendstoInDistribution_martingale_Icc`. -/
theorem HasUniversalSLLN.tendstoInDistribution_martingale_range {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (hlln : κ.HasUniversalSLLN μ) (hμ : κ.Invariant μ)
    {J : E → ℝ} (hJ : Measurable J) (hJ_lp : MemLp J 2 μ)
    (ξ : Measure E) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) ↦
        (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (J (ω (j + 1)) - ∫ y', J y' ∂(κ (ω j))))
      atTop Z (fun _ ↦ markovChainLaw ξ κ) P' := by
  have h := hlln.tendstoInDistribution_martingale_Icc hμ hJ hJ_lp ξ hZ
  have heq : (fun (n : ℕ) (ω : ℕ → E) ↦
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (J (ω i) - ∫ y', J y' ∂(κ (ω (i - 1))))) =
      fun (n : ℕ) (ω : ℕ → E) ↦
        (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (J (ω (j + 1)) - ∫ y', J y' ∂(κ (ω j))) := by
    ext n ω; rw [sum_Icc_diff_eq_sum_range_diff]
  exact heq ▸ h

/-- **Universal Poisson-Equation Markov Chain CLT (`μ`-a.e. Poisson equation, 0-indexed)**: if `μ`
is a `κ`-invariant probability measure, `κ.HasUniversalSLLN μ` holds, `J : E → ℝ` is measurable
with `MemLp J 2 μ`, and `j : E → ℝ` is measurable satisfying
`J x - ∫ y, J y ∂(κ x) = j x - ∫ z, j z ∂μ` for `μ`-almost every `x`, then from every initial
probability measure `ξ`, `(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (j (ω i) - ∫ z, j z ∂μ)` converges
in distribution under `markovChainLaw ξ κ` to `gaussianReal 0 v.toNNReal` where
`v = ∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ`. -/
theorem HasUniversalSLLN.tendstoInDistribution_poisson_ae {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (hlln : κ.HasUniversalSLLN μ) (hμ : κ.Invariant μ)
    {J j : E → ℝ} (hJ : Measurable J) (hJ_lp : MemLp J 2 μ) (hj : Measurable j)
    (hpoiss : ∀ᵐ x ∂μ, J x - ∫ y, J y ∂(κ x) = j x - ∫ z, j z ∂μ)
    (ξ : Measure E) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (j (ω i) - ∫ z, j z ∂μ))
      atTop Z (fun _ ↦ markovChainLaw ξ κ) P' := by
  let c : ℝ := ∫ z, j z ∂μ
  let m : E → ℝ := fun x ↦ ∫ y, J y ∂(κ x)
  have hm_meas : Measurable m := hJ.stronglyMeasurable.integral_kernel.measurable
  refine tendstoInDistribution_of_ae_sub_tendsto_zero
    (hlln.tendstoInDistribution_martingale_Icc hμ hJ hJ_lp ξ hZ)
    (fun n ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hJ.comp (measurable_pi_apply i)).sub (hm_meas.comp (measurable_pi_apply (i - 1)))))
    (fun n ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hj.sub measurable_const).comp (measurable_pi_apply i))) ?_
  let Np : Set E := {x | J x - m x ≠ j x - c}
  have hNp_meas : MeasurableSet Np :=
    (measurableSet_eq_fun (hJ.sub hm_meas) (hj.sub measurable_const)).compl
  filter_upwards [hlln.ae_eventually_notMem_of_measure_eq_zero hμ hNp_meas (ae_iff.mp hpoiss) ξ,
    hlln.ae_tendsto_div_sqrt hJ hJ_lp ξ] with ω hω_Np hω_J
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω_Np
  let D_ω : ℝ := ∑ i ∈ Finset.range K, ((j (ω i) - c) - (J (ω i) - m (ω i))) + J (ω 0)
  have hD_lim : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * D_ω - J (ω n) / √(n : ℝ))
      atTop (𝓝 (0 - 0)) := by
    refine (?_ : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * D_ω) atTop (𝓝 0)).sub hω_J
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const D_ω
  rw [sub_zero] at hD_lim
  refine hD_lim.congr' ((eventually_ge_atTop K).mono fun n hn ↦ ?_)
  have htele := sum_range_sub_eq_sum_Icc_sub κ (j := fun y ↦ J y - m y) (c := 0)
    (fun _ ↦ by ring) n ω
  simp only [sub_zero] at htele
  have herr := sum_range_sub_of_tail_eq_zero hn
    (u := fun i ↦ j (ω i) - c) (v := fun i ↦ J (ω i) - m (ω i))
    fun i hKi _ ↦ (not_not.mp (hK i hKi)).symm
  change (√(n : ℝ))⁻¹ * D_ω - J (ω n) / √(n : ℝ) =
    (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, (j (ω i) - c)) -
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (J (ω i) - m (ω (i - 1)))
  have hcomb : (∑ i ∈ Finset.range n, (j (ω i) - c)) -
      (∑ i ∈ Finset.Icc 1 n, (J (ω i) - m (ω (i - 1)))) = D_ω - J (ω n) := by
    dsimp only [D_ω, m] at herr htele ⊢; linarith
  rw [← mul_sub, hcomb, div_eq_inv_mul]; ring

/-- **Universal Poisson-Equation Markov Chain CLT (pointwise Poisson equation, 0-indexed)**:
specialization of `HasUniversalSLLN.tendstoInDistribution_poisson_ae` when
`J x - ∫ y, J y ∂(κ x) = j x - ∫ z, j z ∂μ` holds for every `x : E`. -/
theorem HasUniversalSLLN.tendstoInDistribution_poisson {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (hlln : κ.HasUniversalSLLN μ) (hμ : κ.Invariant μ)
    {J j : E → ℝ} (hJ : Measurable J) (hJ_lp : MemLp J 2 μ) (hj : Measurable j)
    (hpoiss : ∀ x, J x - ∫ y, J y ∂(κ x) = j x - ∫ z, j z ∂μ)
    (ξ : Measure E) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (j (ω i) - ∫ z, j z ∂μ))
      atTop Z (fun _ ↦ markovChainLaw ξ κ) P' :=
  hlln.tendstoInDistribution_poisson_ae hμ hJ hJ_lp hj (Eventually.of_forall hpoiss) ξ hZ

/-- **Universal Poisson-Equation Markov Chain CLT (1-indexed `Finset.Icc 1 n` form)**:
under the hypotheses of `HasUniversalSLLN.tendstoInDistribution_poisson_ae`,
`(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (j (ω i) - ∫ z, j z ∂μ)` also converges in distribution
under `markovChainLaw ξ κ` to `Z`. -/
theorem HasUniversalSLLN.tendstoInDistribution_poisson_Icc {κ : Kernel E E} [IsMarkovKernel κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (hlln : κ.HasUniversalSLLN μ) (hμ : κ.Invariant μ)
    {J j : E → ℝ} (hJ : Measurable J) (hJ_lp : MemLp J 2 μ) (hj : Measurable j)
    (hpoiss : ∀ᵐ x ∂μ, J x - ∫ y, J y ∂(κ x) = j x - ∫ z, j z ∂μ)
    (ξ : Measure E) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (∫ x, (∫ y, (J y - ∫ y', J y' ∂(κ x)) ^ 2 ∂(κ x)) ∂μ).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (j (ω i) - ∫ z, j z ∂μ))
      atTop Z (fun _ ↦ markovChainLaw ξ κ) P' := by
  let c : ℝ := ∫ z, j z ∂μ
  have hsub_lp : MemLp (fun x ↦ j x - c) 2 μ :=
    (hJ_lp.sub (Measure.memLp_integral_bind one_le_two (c := 1) κ.aemeasurable
      (Eventually.of_forall fun _ ↦ by simp) (by rwa [hμ.def]))).ae_eq hpoiss
  refine tendstoInDistribution_of_ae_sub_tendsto_zero
    (hlln.tendstoInDistribution_poisson_ae hμ hJ hJ_lp hj hpoiss ξ hZ)
    (fun n ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hj.sub measurable_const).comp (measurable_pi_apply i)))
    (fun n ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hj.sub measurable_const).comp (measurable_pi_apply i))) ?_
  filter_upwards [hlln.ae_tendsto_div_sqrt (hj.sub measurable_const) hsub_lp ξ] with ω hω
  have h0_lim : Tendsto (fun n : ℕ ↦
      (j (ω n) - c) / √(n : ℝ) - (√(n : ℝ))⁻¹ * (j (ω 0) - c)) atTop (𝓝 (0 - 0)) := by
    refine hω.sub ?_
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (j (ω 0) - c)
  rw [sub_zero] at h0_lim
  refine h0_lim.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  have hdiff : (∑ i ∈ Finset.Icc 1 n, (j (ω i) - c)) -
      (∑ i ∈ Finset.range n, (j (ω i) - c)) = (j (ω n) - c) - (j (ω 0) - c) := by
    have h1 := sum_range_succ_eq_add_sum_Icc (fun i ↦ j (ω i) - c) n
    have h2 := Finset.sum_range_succ (fun i ↦ j (ω i) - c) n
    linarith
  change (j (ω n) - c) / √(n : ℝ) - (√(n : ℝ))⁻¹ * (j (ω 0) - c) =
    (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.Icc 1 n, (j (ω i) - c)) -
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (j (ω i) - c)
  rw [← mul_sub, hdiff, div_eq_inv_mul]; ring

end PoissonVarianceAndMartingaleCLT

end ProbabilityTheory.Kernel

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses on `Bool` -/

namespace ProbabilityTheory

section BoolWitnesses

open scoped ProbabilityTheory

/-- Every bounded everywhere-harmonic observable for `swapBoolKernel` on `Bool` is constant. -/
theorem hasConstBoundedHarmonic_swapBoolKernel : swapBoolKernel.HasConstBoundedHarmonic := by
  rw [Kernel.hasConstBoundedHarmonic_iff]; intro h hh
  refine ⟨h false, fun b ↦ ?_⟩
  cases b with
  | false => rfl
  | true =>
    have hstep := hh.integral_eq true; rw [swapBoolKernel_apply, integral_dirac] at hstep
    exact hstep.symm

/-- **Positive `[Nontrivial]` witness**: `swapBoolKernel` satisfies `HasUniversalSLLN` with respect
to `uniformBoolMeasure`. -/
theorem hasUniversalSLLN_swapBoolKernel_uniformBoolMeasure :
    swapBoolKernel.HasUniversalSLLN uniformBoolMeasure :=
  invariant_swapBoolKernel_uniformBoolMeasure.hasUniversalSLLN_iff_hasConstBoundedHarmonic.mpr
    hasConstBoundedHarmonic_swapBoolKernel

private lemma isBoundedHarmonic_id_indicator_true :
    (Kernel.id : Kernel Bool Bool).IsBoundedHarmonic (({true} : Set Bool).indicator 1) := by
  refine ⟨measurable_const.indicator (measurableSet_singleton true),
    ⟨1, fun b ↦ by cases b <;> simp⟩, fun b ↦ ?_⟩
  rw [Kernel.id_apply, integral_dirac]

private lemma not_isBoundedHarmonic_swapBoolKernel_indicator_true :
    ¬ swapBoolKernel.IsBoundedHarmonic (({true} : Set Bool).indicator 1) := by
  intro hh; have hstep := hh.integral_eq true
  rw [swapBoolKernel_apply, integral_dirac] at hstep; simp at hstep

/-- **Negative `[Nontrivial]` witness**: the identity kernel `Kernel.id` on `Bool` admits
non-constant bounded everywhere-harmonic observables. -/
theorem not_hasConstBoundedHarmonic_id_bool :
    ¬ (Kernel.id : Kernel Bool Bool).HasConstBoundedHarmonic := by
  intro hc; obtain ⟨c, hconst⟩ := hc.exists_eq_const isBoundedHarmonic_id_indicator_true
  have ht := hconst true; have hf := hconst false; simp at ht hf; linarith

/-- **Negative `[Nontrivial]` witness**: `Kernel.id` on `Bool` fails `HasUniversalSLLN` with
respect to `uniformBoolMeasure`. -/
theorem not_hasUniversalSLLN_id_uniformBoolMeasure :
    ¬ (Kernel.id : Kernel Bool Bool).HasUniversalSLLN uniformBoolMeasure :=
  fun hlln ↦ not_hasConstBoundedHarmonic_id_bool hlln.hasConstBoundedHarmonic

/-- `[Nontrivial]` positive and negative separation witness for `Kernel.IsBoundedHarmonic` on
`Bool`. -/
theorem exists_nontrivial_isBoundedHarmonic_and_not_isBoundedHarmonic :
    ∃ (κ : Kernel Bool Bool) (h₁ h₂ : Bool → ℝ),
      Nontrivial Bool ∧ IsMarkovKernel κ ∧ Measurable h₁ ∧ Measurable h₂ ∧
        κ.IsBoundedHarmonic h₁ ∧ ¬ κ.IsBoundedHarmonic h₂ :=
  ⟨swapBoolKernel, Function.const Bool 1, ({true} : Set Bool).indicator 1,
    inferInstance, inferInstance, measurable_const,
    measurable_const.indicator (measurableSet_singleton true),
    Kernel.isBoundedHarmonic_const swapBoolKernel 1,
    not_isBoundedHarmonic_swapBoolKernel_indicator_true⟩

/-- `[Nontrivial]` positive and negative separation witness for `Kernel.HasConstBoundedHarmonic`
on `Bool`. -/
theorem exists_nontrivial_hasConstBoundedHarmonic_and_not :
    ∃ (κ₁ κ₂ : Kernel Bool Bool),
      Nontrivial Bool ∧ IsMarkovKernel κ₁ ∧ IsMarkovKernel κ₂ ∧
        κ₁.HasConstBoundedHarmonic ∧ ¬ κ₂.HasConstBoundedHarmonic :=
  ⟨swapBoolKernel, Kernel.id, inferInstance, inferInstance, inferInstance,
    hasConstBoundedHarmonic_swapBoolKernel, not_hasConstBoundedHarmonic_id_bool⟩

/-- `[Nontrivial]` positive and negative separation witness for `Kernel.HasUniversalSLLN` on
`Bool`. -/
theorem exists_nontrivial_hasUniversalSLLN_and_not :
    ∃ (μ : Measure Bool) (κ₁ : Kernel Bool Bool) (hκ₁ : IsMarkovKernel κ₁)
      (κ₂ : Kernel Bool Bool) (hκ₂ : IsMarkovKernel κ₂),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ κ₁.Invariant μ ∧ κ₂.Invariant μ ∧
        @Kernel.HasUniversalSLLN Bool _ κ₁ hκ₁ μ ∧ ¬ @Kernel.HasUniversalSLLN Bool _ κ₂ hκ₂ μ :=
  ⟨uniformBoolMeasure, swapBoolKernel, inferInstance, Kernel.id, inferInstance,
    inferInstance, inferInstance, invariant_swapBoolKernel_uniformBoolMeasure,
    invariant_id_uniformBoolMeasure, hasUniversalSLLN_swapBoolKernel_uniformBoolMeasure,
    not_hasUniversalSLLN_id_uniformBoolMeasure⟩

end BoolWitnesses
end ProbabilityTheory
end
