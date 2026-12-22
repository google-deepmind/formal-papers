module

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Uniqueness
import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.PrefixSum
import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime

/-!
# Quadratic Variation, Dyadic Riemann–Itô Convergence, and One-Dimensional `C²` Itô Formulas

Continuous Brownian semimartingale calculus on raw filtrations `ℱ` (without right-continuity or
null-completion hypotheses):

1. **Ambient null augmentation and quadratic/cross-variation in probability**:
   `ambientNullAugmentation`, `tendstoInMeasure_covariationSum_indepMultiIto`,
   `tendstoInMeasure_covariationSum_itoIntegral`, and vanishing cross-variation
   `tendstoInMeasure_covariationSum_itoIntegral_zero` (`i ≠ j`).
2. **Dyadic Riemann–Itô convergence in `P`-measure**:
   `tendstoInMeasure_leftItoSum_localItoIntegral`,
   `tendstoInMeasure_dyadic_riemannIto_local`,
   `tendstoInMeasure_dyadic_riemannIto_predictable`, and
   `tendstoInMeasure_dyadic_riemannIto_multiLocal`.
3. **One-dimensional `C²` Itô formulas (`ContDiff ℝ 2 f` and open-domain `ContDiffOn ℝ 2 f U`)**:
   chain-rule local integrability (`locallyBrownianIntegrable_deriv_comp_mul`,
   `locallyBrownianIntegrable_deriv_comp_mul_on`), `ito_formula_contDiff`,
   `ito_formula_contDiff_predictable`, `ito_formula_contDiff_all_time`, and
   `ito_formula_contDiffOn`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian`: `ambientNullAugmentation`,
  `tendstoInMeasure_covariationSum_indepMultiIto`,
  `tendstoInMeasure_covariationSum_itoIntegral_zero`,
  `tendstoInMeasure_dyadic_riemannIto_multiLocal`.
* `TauCeti.Probability.IsFilteredPreBrownianReal`: `tendstoInMeasure_covariationSum_itoIntegral`,
  `tendstoInMeasure_leftItoSum_localItoIntegral`, `tendstoInMeasure_dyadic_riemannIto_local`,
  `tendstoInMeasure_dyadic_riemannIto_predictable`, `ito_formula_contDiff`,
  `ito_formula_contDiff_predictable`, `ito_formula_contDiff_all_time`, `ito_formula_contDiffOn`.
* `ProbabilityTheory`: `locallyBrownianIntegrable_deriv_comp_mul`,
  `locallyBrownianIntegrable_deriv_comp_mul_on`.

## References

* Chiara Amorino, Jacek Malecki, Radomyra Shevchenko, *Drift parameter estimation for
  interacting particle systems with singular repulsion*, arXiv:2610.20090 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Ambient null-augmentation and quadratic/cross-variation in probability -/

section QuadAndCrossVariation

/-- Ambient null augmentation (`MeasureTheory.Filtration.ambientNullAugmentation`) preserves
`ProbabilityTheory.IsFilteredIndepPreBrownian`. -/
theorem ProbabilityTheory.IsFilteredIndepPreBrownian.ambientNullAugmentation
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P) :
    IsFilteredIndepPreBrownian (ℱ.ambientNullAugmentation P) B P := by
  refine ⟨hB.isProbabilityMeasure, fun i ↦ hB.2.1 i,
    fun i t ↦ (hB.2.2.1 i t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t) le_rfl,
    fun s t hst ↦ ⟨(hB.2.2.2 hst).1, ?_⟩⟩
  rw [Indep_iff]; intro A E hA hE
  obtain ⟨_, C, hC, hEC⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P s E).mp hE
  rw [measure_congr (Filter.EventuallyEqSet.inter .rfl hEC), measure_congr hEC]
  exact (Indep_iff _ _ _).mp (hB.2.2.2 hst).2 A C hA hC

private lemma stopped_first_exit_ball_le {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) (h0 : X 0 ω = 0) (R : ℕ) (t : ℝ≥0) :
    |stoppedProcess X (fun ω' ↦ Function.hittingAfter (X · ω')
      (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0) t ω| ≤ (R : ℝ) + 1 := by
  let U : Set ℝ := Metric.ball 0 ((R : ℝ) + 1)
  let τ := fun ω' ↦ Function.hittingAfter (X · ω') Uᶜ 0
  by_cases ht : (t : WithTop ℝ≥0) < τ ω
  · rw [stoppedProcess_eq_of_le ht.le]
    have hlt : |X t ω| < (R : ℝ) + 1 := by
      simpa only [U, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
        (not_not.mp fun hc' ↦ not_le_of_gt ht (Function.hittingAfter_le_of_mem zero_le hc') :
          X t ω ∈ U)
    exact hlt.le
  · have hle : τ ω ≤ t := le_of_not_gt ht
    obtain ⟨v, hv_eq, -, _⟩ := (Metric.isOpen_ball (x := (0 : ℝ))
      (ε := (R : ℝ) + 1)).isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous
      hc.isRightContinuous (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    change |stoppedProcess X τ t ω| ≤ (R : ℝ) + 1
    have hv_τ : τ ω = v := hv_eq
    have hval : stoppedProcess X τ t ω = X v ω := by rw [stoppedProcess_eq_of_ge hle, hv_τ]; rfl
    rw [hval]; by_contra hgt; push Not at hgt
    let mid : ℝ := ((R : ℝ) + 1 + |X v ω|) / 2
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ v)
      (continuous_abs.comp hc).continuousOn
      ⟨(show |X 0 ω| < mid by simp only [h0, abs_zero, mid]; linarith).le,
       (show mid < |X v ω| by simp only [mid]; linarith).le⟩
    have hw_abs : |X w ω| = mid := hw_eq
    have hw_lt : (w : WithTop ℝ≥0) < τ ω := by
      rw [hv_τ, WithTop.coe_lt_coe]
      exact lt_of_le_of_ne hw_mem.2 fun hweq ↦ by
        rw [hweq] at hw_abs; simp [mid] at hw_abs; linarith
    exact not_le_of_gt hw_lt (Function.hittingAfter_le_of_mem hw_mem.1 fun hwU ↦ by
      have : |X w ω| < (R : ℝ) + 1 := by
        simpa only [U, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hwU
      linarith [hw_abs, show (R : ℝ) + 1 < mid by simp only [mid]; linarith])

private lemma covariationSum_self_min_node_mono {N : ℕ} (X : ℝ≥0 → ℝ) {g : Fin (N + 1) → ℝ≥0}
    (hg : Monotone g) {j₁ j₂ : Fin (N + 1)} (hj : j₁ ≤ j₂) :
    covariationSum X X (fun i ↦ min (g i) (g j₁)) ≤
      covariationSum X X (fun i ↦ min (g i) (g j₂)) := by
  simp only [covariationSum_self]; refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : i.succ ≤ j₁
  · have h1 : i.castSucc ≤ j₁ := (Fin.castSucc_le_succ i).trans hi
    rw [min_eq_left (hg hi), min_eq_left (hg h1),
      min_eq_left (hg (hi.trans hj)), min_eq_left (hg (h1.trans hj))]
  · have hge : j₁ ≤ i.castSucc := Fin.le_castSucc_iff.mpr (lt_of_not_ge hi)
    rw [min_eq_right (hg (hge.trans (Fin.castSucc_le_succ i))), min_eq_right (hg hge), sub_self,
      zero_pow two_ne_zero]
    exact sq_nonneg _

private lemma tendsto_eLpNorm_covariationSum_indepMultiIto_of_ae_bdd
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {σ : ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i, BrownianIntegrable ℱ P (σ i)) {K : ℝ} (hK : 0 ≤ K)
    (hM_bdd : ∀ᵐ ω ∂P, ∀ t, |indepMultiIto hB σ t ω| ≤ K)
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0} (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ covariationSum (fun s ↦ indepMultiIto hB σ s ω)
        (fun s ↦ indepMultiIto hB σ s ω) (π n) - multiItoQuadVar σ u ω) 2 P) atTop (𝓝 0) := by
  classical
  have := hB.isProbabilityMeasure
  let I := indepMultiIto hB σ
  let M (t : ℝ≥0) (ω : Ω) : ℝ := max (-K) (min K (I t ω))
  have hM_pred : IsStronglyPredictable ℱ M := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact stronglyMeasurable_const.sup
      (stronglyMeasurable_const.inf (hB.isStronglyPredictable_indepMultiIto hc hσ))
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) :=
    (hB.ae_continuous_indepMultiIto hc hσ).mono fun _ hω ↦
      continuous_const.max (continuous_const.min hω)
  have hM_indist : M ≡ᵐ[P] I := hM_bdd.mono fun ω hω t ↦ by
    have ht := abs_le.mp (hω t); dsimp only [M]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hM_abs (t : ℝ≥0) (ω : Ω) : |M t ω| ≤ K :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hMσ (i : ι) : BrownianIntegrable ℱ P (fun t ω ↦ M t ω * σ i t ω) :=
    ⟨hM_pred.mul (hσ i).isStronglyPredictable, fun S ↦ (((hσ i).memLp S).const_mul K).mono
      ((hM_pred.mul (hσ i).isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        change |M p.1 p.2 * σ i p.1 p.2| ≤ |K * σ i p.1 p.2|
        rw [abs_mul, abs_mul, abs_of_nonneg hK]
        exact mul_le_mul_of_nonneg_right (hM_abs p.1 p.2) (abs_nonneg _))⟩
  let J := indepMultiIto hB (fun i t ω ↦ M t ω * σ i t ω)
  let A (t : ℝ≥0) (ω : Ω) : ℝ := I t ω ^ 2 - 2 * J t ω
  have hcov_gen {v : ℝ≥0} {N' : ℕ → ℕ} {ρ : ∀ n, Fin (N' n + 1) → ℝ≥0}
      (hρ : ∀ n, IsGridPartition v (ρ n))
      (hmρ : Tendsto (fun n ↦ (partitionMesh (ρ n) : ℝ)) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ eLpNorm
        (fun ω ↦ covariationSum (fun s ↦ I s ω) (fun s ↦ I s ω) (ρ n) - A v ω) 2 P)
        atTop (𝓝 0) := by
    have hcoord (i : ι) :=
      (hB.coord_isFilteredPreBrownianReal i).tendsto_eLpNorm_leftItoSum_itoIntegral
        (hc i) hM_pred.stronglyAdapted hM_cont hK hM_abs (hσ i) (hMσ i) hρ hmρ
    have hsum_zero : ∀ s : Finset ι, Tendsto (fun n : ℕ ↦ ∑ i ∈ s, eLpNorm
        (fun ω ↦ leftItoSum (fun s ↦ M s ω)
          (fun s ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral (σ i) s ω) (ρ n) -
          (hB.coord_isFilteredPreBrownianReal i).itoIntegral
            (fun s ω' ↦ M s ω' * σ i s ω') v ω) 2 P) atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; simpa using (hcoord a).add ih
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using
        ENNReal.Tendsto.const_mul (hsum_zero Finset.univ) (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
      (fun _ ↦ zero_le) fun n ↦ ?_
    let fi (i : ι) (ω : Ω) : ℝ := leftItoSum (fun s ↦ M s ω)
      (fun s ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral (σ i) s ω) (ρ n) -
      (hB.coord_isFilteredPreBrownianReal i).itoIntegral (fun s ω' ↦ M s ω' * σ i s ω') v ω
    have hae : (fun ω ↦ covariationSum (fun s ↦ I s ω) (fun s ↦ I s ω) (ρ n) - A v ω) =ᵐ[P]
        ((-2 : ℝ) • ∑ i : ι, fi i) := by
      filter_upwards [hM_indist, hB.indepMultiIto_zero_time_ae_eq hc hσ] with ω hMI hI0
      have hsum_M : leftItoSum (fun s ↦ M s ω) (fun s ↦ I s ω) (ρ n) =
          leftItoSum (fun s ↦ I s ω) (fun s ↦ I s ω) (ρ n) := by
        simp only [leftItoSum_def]; exact sum_congr rfl fun k _ ↦ by rw [hMI _]
      have hsum_coord : (∑ i : ι, leftItoSum (fun s ↦ M s ω)
          (fun s ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral (σ i) s ω) (ρ n)) =
          leftItoSum (fun s ↦ M s ω) (fun s ↦ I s ω) (ρ n) := by
        simp only [leftItoSum_def, I, indepMultiIto_apply]; rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have hself := leftItoSum_self (fun s ↦ I s ω) (ρ n)
      rw [(hρ n).last_eq, (hρ n).zero_eq, show I 0 ω = 0 from hI0, zero_pow two_ne_zero,
        sub_zero] at hself
      simp only [A, J, indepMultiIto_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, fi,
        Finset.sum_sub_distrib, hsum_coord, hsum_M]; linarith
    rw [eLpNorm_congr_ae hae, eLpNorm_const_smul,
      show ‖(-2 : ℝ)‖ₑ = 2 by rw [eNorm_neg, Real.eNorm_eq_ofReal (by positivity)]; norm_num]
    exact mul_le_mul_right (eLpNorm_sum_le one_le_two) _
  have hdyadic_le (d k : ℕ) : ∀ᵐ ω ∂P,
      A ((k : ℝ≥0) / 2 ^ d) ω ≤ A (((k + 1 : ℕ) : ℝ≥0) / 2 ^ d) ω := by
    let m : ℕ := k + 1
    have hkm : k + 1 ≤ 2 ^ m := (Nat.lt_two_pow_self (n := k + 1)).le
    let s : ℝ≥0 := (k : ℝ≥0) / 2 ^ d
    let t : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / 2 ^ d
    let T₀ : ℝ≥0 := (2 : ℝ≥0) ^ m / 2 ^ d
    have hsT₀ : s ≤ T₀ := div_le_div_of_nonneg_right
      (by exact_mod_cast (Nat.le_succ k).trans hkm) zero_le
    have htT₀ : t ≤ T₀ := div_le_div_of_nonneg_right (by exact_mod_cast hkm) zero_le
    let grid0 (p : ℕ) := uniformNNRealGrid T₀ (m + p)
    have hg0 (p : ℕ) : IsGridPartition T₀ (grid0 p) := isGridPartition_uniformNNRealGrid T₀ (m + p)
    have hmg0 : Tendsto (fun p ↦ (partitionMesh (grid0 p) : ℝ)) atTop (𝓝 0) := by
      have hm := NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid T₀)
      simp only [NNReal.coe_zero] at hm
      exact hm.comp (tendsto_atTop_atTop.mpr fun K₀ ↦ ⟨K₀, fun p hp ↦ by omega⟩)
    have hmesh_min (v : ℝ≥0) :
        Tendsto (fun p ↦ (partitionMesh (fun i ↦ min (grid0 p i) v) : ℝ)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
        (fun p ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hg0 p).monotone v)) hmg0
    obtain ⟨φ₁, hφ₁, hae_s⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      (hcov_gen (fun p ↦ isGridPartition_min hsT₀ (hg0 p)) (hmesh_min s))).exists_seq_tendsto_ae
    obtain ⟨φ₂, hφ₂, hae_t⟩ := ((tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      (hcov_gen (fun p ↦ isGridPartition_min htT₀ (hg0 p)) (hmesh_min t))).comp
      hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hae_s, hae_t] with ω hω_s hω_t
    refine le_of_tendsto_of_tendsto (hω_s.comp hφ₂.tendsto_atTop) hω_t (.of_forall fun q ↦ ?_)
    let p := φ₁ (φ₂ q)
    let j₁ : Fin (2 ^ (m + p) + 1) := ⟨k * 2 ^ p, Nat.lt_succ_of_le (by
      rw [pow_add]; exact Nat.mul_le_mul_right (2 ^ p) ((Nat.le_succ k).trans hkm))⟩
    let j₂ : Fin (2 ^ (m + p) + 1) := ⟨(k + 1) * 2 ^ p,
      Nat.lt_succ_of_le (by rw [pow_add]; exact Nat.mul_le_mul_right (2 ^ p) hkm)⟩
    have hj1_eq : grid0 p j₁ = s := by
      dsimp only [grid0, uniformNNRealGrid_apply, T₀, j₁, s]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add 2 m p]; field_simp
    have hj2_eq : grid0 p j₂ = t := by
      dsimp only [grid0, uniformNNRealGrid_apply, T₀, j₂, t]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add 2 m p]; field_simp
    rw [← hj1_eq, ← hj2_eq]
    exact covariationSum_self_min_node_mono (fun r ↦ I r ω) (hg0 p).monotone
      (Fin.mk_le_mk.mpr (Nat.mul_le_mul_right (2 ^ p) (Nat.le_succ k)))
  have hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) := by
    filter_upwards [hB.ae_continuous_indepMultiIto hc hσ,
      hB.ae_continuous_indepMultiIto hc hMσ] with _ h1 h2
    exact (h1.pow 2).sub (continuous_const.mul h2)
  have hA_mono : ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω) := by
    filter_upwards [hA_cont, ae_all_iff.mpr fun d ↦ ae_all_iff.mpr (hdyadic_le d)] with ω hcont hdy
    have hdy_step (d : ℕ) {a b : ℕ} (hab : a ≤ b) :
        A ((a : ℝ≥0) / 2 ^ d) ω ≤ A ((b : ℝ≥0) / 2 ^ d) ω := by
      induction hab with | refl => exact le_rfl | @step b _ ih => exact ih.trans (hdy d b)
    intro x y hxy
    have hlim (z : ℝ≥0) : Tendsto (fun d : ℕ ↦ ((⌊(z : ℝ) * 2 ^ d⌋₊ : ℕ) : ℝ≥0) / 2 ^ d)
        atTop (𝓝 z) := by
      rw [← NNReal.tendsto_coe]
      have hlo : Tendsto (fun d : ℕ ↦ (z : ℝ) - (1 / 2 : ℝ) ^ d) atTop (𝓝 (z : ℝ)) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun d ↦ ?_) (fun d ↦ ?_)
      · push_cast; rw [one_div_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
        exact (Nat.lt_floor_add_one ((z : ℝ) * 2 ^ d)).le
      · push_cast; exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mpr
          (Nat.floor_le (by positivity))
    exact le_of_tendsto_of_tendsto ((hcont.tendsto x).comp (hlim x))
      ((hcont.tendsto y).comp (hlim y)) (.of_forall fun d ↦
        hdy_step d (Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hxy)
          (by positivity))))
  have hZ_mart : Martingale (A - multiItoQuadVar σ) ℱ P :=
    ((hB.martingale_sq_indepMultiIto_sub_quadVar hc hσ).sub
      ((hB.martingale_indepMultiIto hc hMσ).smul 2)).congr
      (fun t ↦ (((hB.martingale_indepMultiIto hc hσ).stronglyAdapted t |>.pow 2).sub
        ((hB.martingale_indepMultiIto hc hMσ).stronglyAdapted t |>.const_mul 2)).sub
        ((isStronglyPredictable_multiItoQuadVar
          fun i ↦ (hσ i).isStronglyPredictable).stronglyAdapted t))
      fun _ ↦ .of_forall fun _ ↦ by
        dsimp only [Pi.sub_apply, A, J, Pi.smul_apply, smul_eq_mul]; ring
  have hZ0 : (A - multiItoQuadVar σ) 0 =ᵐ[P] 0 := by
    filter_upwards [hB.indepMultiIto_zero_time_ae_eq hc hσ,
      hB.indepMultiIto_zero_time_ae_eq hc hMσ] with ω hI0 hJ0
    change (I 0 ω ^ 2 - 2 * J 0 ω) - multiItoQuadVar σ 0 ω = 0
    rw [show I 0 ω = 0 from hI0, show J 0 ω = 0 from hJ0, multiItoQuadVar_zero_time]; ring
  have hZ_path : ∀ᵐ ω ∂P, Continuous (fun t ↦ (A - multiItoQuadVar σ) t ω) ∧
      LocallyBoundedVariationOn (fun t ↦ (A - multiItoQuadVar σ) t ω) univ := by
    filter_upwards [hA_cont, hA_mono,
      ae_continuous_multiItoQuadVar fun i ↦ (hσ i).locallyBrownianIntegrable,
      ae_monotone_multiItoQuadVar fun i ↦ (hσ i).locallyBrownianIntegrable] with ω hcA hmA hcQ hmQ
    have hbv {f : ℝ≥0 → ℝ} (hf : Monotone f) (a b : ℝ≥0) :
        BoundedVariationOn f (univ ∩ Icc a b) := by
      rw [Set.univ_inter]
      exact (hf.monotoneOn _).boundedVariationOn (C := max |f a| |f b|) fun x hx ↦ abs_le.mpr
        ⟨by linarith [hf hx.1, neg_abs_le (f a), le_max_left |f a| |f b|],
         by linarith [hf hx.2, le_abs_self (f b), le_max_right |f a| |f b|]⟩
    exact ⟨hcA.sub hcQ, fun a b _ _ ↦ (hbv hmA a b).sub (hbv hmQ a b)⟩
  have hA_eq_Q : A ≡ᵐ[P] multiItoQuadVar σ :=
    (indist_zero_of_locally_martingale_of_locallyBoundedVariationOn
      (Locally.of_prop hZ_mart) hZ0 hZ_path).mono fun _ hω t ↦ by
        have ht := hω t; dsimp only [Pi.sub_apply, Pi.zero_apply] at ht; linarith
  exact (hcov_gen hπ hmesh).congr fun n ↦ eLpNorm_congr_ae
    ((hA_eq_Q.ae_eq_eval u).mono fun ω hω ↦ by rw [hω])

/-- Convergence in `P`-probability of quadratic variation sums for any `indepMultiIto` along any
vanishing-mesh sequence of `IsGridPartition u` grids `π n`. -/
theorem
    ProbabilityTheory.IsFilteredIndepPreBrownian.tendstoInMeasure_covariationSum_indepMultiIto
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {σ : ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i, BrownianIntegrable ℱ P (σ i))
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0} (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ covariationSum (fun s ↦ indepMultiIto hB σ s ω)
        (fun s ↦ indepMultiIto hB σ s ω) (π n))
      atTop (multiItoQuadVar σ u) := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hσ' (i : ι) :=
    brownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ) (hσ i)
  obtain ⟨Mc, hMc_ad, hMc_cont, hMc_ind⟩ := exists_continuous_adapted_ambientNullAugmentation
    (fun t ↦ (hB.martingale_indepMultiIto hc hσ).stronglyAdapted t |>.measurable)
    (hB.ae_continuous_indepMultiIto hc hσ)
  let U (R : ℕ) : Set ℝ := Metric.ball 0 ((R : ℝ) + 1)
  let τ (R : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (Mc · ω) (U R)ᶜ 0
  have hτ_st (R : ℕ) : IsStoppingTime 𝒢 (τ R) :=
    hMc_ad.isStoppingTime_hittingAfter_compl_of_isOpen hMc_cont Metric.isOpen_ball 0
  have hU_mono : Monotone U := fun _ _ hle ↦
    Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hle)
  let σR (R : ℕ) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ i s ω else 0
  have hσR (R : ℕ) (i : ι) : BrownianIntegrable 𝒢 P (σR R i) := (hσ' i).ite_le (hτ_st R)
  have hM_aug_ind : indepMultiIto hB' σ ≡ᵐ[P] indepMultiIto hB σ := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).itoIntegral_ambientNullAugmentation_indist
        (hc i) (hσ i)] with ω hω t
    simp only [indepMultiIto_apply]; exact Finset.sum_congr rfl fun i _ ↦ hω i t
  have hMR_bdd (R : ℕ) : ∀ᵐ ω ∂P, ∀ t, |indepMultiIto hB' (σR R) t ω| ≤ (R : ℝ) + 1 := by
    filter_upwards [ae_all_iff.mpr fun i ↦
        (hB'.coord_isFilteredPreBrownianReal i).itoIntegral_ite_le_indist (hc i) (hσ' i) (hτ_st R),
      hM_aug_ind, hB.indepMultiIto_zero_time_ae_eq hc hσ, hMc_ind]
      with ω hstop hMeq hM0 hMc_eq t
    have hsum_stop : indepMultiIto hB' (σR R) t ω = stoppedProcess Mc (τ R) t ω := by
      rw [indepMultiIto_apply, Finset.sum_congr rfl fun i _ ↦ hstop i t]
      dsimp only [stoppedProcess]; rw [← indepMultiIto_apply hB' σ]
      exact (hMeq _).trans (hMc_eq _).symm
    rw [hsum_stop]; exact stopped_first_exit_ball_le (hMc_cont ω) ((hMc_eq 0).trans hM0) R t
  let GR (R n : ℕ) (ω : Ω) : ℝ := covariationSum (fun s ↦ indepMultiIto hB' (σR R) s ω)
    (fun s ↦ indepMultiIto hB' (σR R) s ω) (π n) +
    (multiItoQuadVar σ u ω - multiItoQuadVar (σR R) u ω)
  have hGR (R : ℕ) : TendstoInMeasure P (GR R) atTop (multiItoQuadVar σ u) := by
    have hprob := tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      (tendsto_eLpNorm_covariationSum_indepMultiIto_of_ae_bdd hB' hc (hσR R)
        (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1) (hMR_bdd R) hπ hmesh)
    rw [tendstoInMeasure_iff_norm] at hprob ⊢; intro ε hε
    refine (hprob ε hε).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, show GR R n ω - multiItoQuadVar σ u ω =
      covariationSum (fun s ↦ indepMultiIto hB' (σR R) s ω)
        (fun s ↦ indepMultiIto hB' (σR R) s ω) (π n) - multiItoQuadVar (σR R) u ω by
      dsimp only [GR]; ring]
  refine tendstoInMeasure_of_increasing_events hGR
    (fun R ↦ 𝒢.le u _ ((hτ_st R).measurableSet_gt u))
    (.of_forall fun ω ↦ ((hMc_cont ω).eventually_lt_hittingAfter_compl (fun _ ↦ Metric.isOpen_ball)
      hU_mono (fun t ↦ let ⟨R, hR⟩ := exists_nat_gt ‖Mc t ω‖
        ⟨R, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩) u).exists)
    (fun _ _ hle ω (hω : (u : WithTop ℝ≥0) < _) ↦
      lt_of_lt_of_le hω (Function.hittingAfter_set_antitone (Mc · ω) 0
        (Set.compl_subset_compl.mpr (hU_mono hle))))
    fun R n ↦ ?_
  filter_upwards [ae_all_iff.mpr fun i ↦
      (hB'.coord_isFilteredPreBrownianReal i).itoIntegral_ite_le_indist (hc i) (hσ' i) (hτ_st R),
    hM_aug_ind, stoppedProcess_multiItoQuadVar_indist
      (fun i ↦ (hσ' i).locallyBrownianIntegrable) (τ R)] with ω hstop hMeq hQstop (hu_lt : _ < _)
  have hM_on (s : ℝ≥0) (hs : s ≤ u) :
      indepMultiIto hB σ s ω = indepMultiIto hB' (σR R) s ω := by
    rw [← hMeq s, indepMultiIto_apply, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hstop i s, stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hu_lt.le)]
  have hQ_eq : multiItoQuadVar (σR R) u ω = multiItoQuadVar σ u ω := by
    have hs := (hQstop u).symm; rwa [stoppedProcess_eq_of_le hu_lt.le] at hs
  dsimp only [GR]; rw [hQ_eq, sub_self, add_zero]; simp only [covariationSum_def]
  exact sum_congr rfl fun k _ ↦ by
    rw [hM_on _ ((hπ n).mem_Icc k.succ).2, hM_on _ ((hπ n).mem_Icc k.castSucc).2]

private lemma isFilteredIndepPreBrownian_unit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨this, fun _ ↦ hW.toIsPreBrownianReal, fun _ ↦ hW.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S f _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · simp
    · have hS : S = {()} := by ext u; cases u; simp [show () ∈ S by cases x; exact hx]
      subst hS; simp only [Finset.mem_singleton, Finset.prod_singleton]
      congr 1; ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h ↦ h () trivial, fun h u _ ↦ by cases u; exact h⟩
  · refine indep_of_indep_of_le_left (hW.indep_sub hst) fun A ⟨E, hE, hAE⟩ ↦ ?_
    exact ⟨(fun x _ ↦ x : ℝ → Unit → ℝ) ⁻¹' E,
      (Measurable.of_eval fun _ ↦ measurable_id) hE, hAE⟩

/-- Convergence in `P`-probability of quadratic variation sums for any `σ ∈ BrownianIntegrable ℱ P`
along any vanishing-mesh sequence of `IsGridPartition u` grids `π n`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_covariationSum_itoIntegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hσ : BrownianIntegrable ℱ P σ)
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0} (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ covariationSum
        (fun s ↦ hW.itoIntegral σ s ω) (fun s ↦ hW.itoIntegral σ s ω) (π n))
      atTop (itoQuadVar σ u) := by
  let hB := isFilteredIndepPreBrownian_unit hW
  have hI_eq (s : ℝ≥0) (ω : Ω) :
      indepMultiIto hB (fun _ ↦ σ) s ω = hW.itoIntegral σ s ω := by
    simp [indepMultiIto_apply]
  have hQ_eq : multiItoQuadVar (fun _ : Unit ↦ σ) u = itoQuadVar σ u := by
    ext ω; simp [multiItoQuadVar_apply]
  simpa only [hI_eq, hQ_eq] using
    hB.tendstoInMeasure_covariationSum_indepMultiIto (fun _ ↦ hc) (fun _ ↦ hσ) hπ hmesh

private lemma isFilteredIndepPreBrownian_pair {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j) :
    IsFilteredIndepPreBrownian ℱ (![B i, B j] : Fin 2 → ℝ≥0 → Ω → ℝ) P := by
  let idx : Fin 2 → ι := ![i, j]
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [idx, hij, hij.symm] at hab ⊢
  rw [show (![B i, B j] : Fin 2 → ℝ≥0 → Ω → ℝ) = fun k ↦ B (idx k) by
    ext k t ω; fin_cases k <;> rfl]
  refine ⟨hB.isProbabilityMeasure, fun k ↦ hB.2.1 (idx k), fun k ↦ hB.2.2.1 (idx k),
    fun s t hst ↦ ⟨(hB.2.2.2 hst).1.precomp hidx_inj,
      indep_of_indep_of_le_left (hB.2.2.2 hst).2 ?_⟩⟩
  have hcomp : (fun ω (k : Fin 2) ↦ B (idx k) t ω - B (idx k) s ω) =
      (fun (v : ι → ℝ) (k : Fin 2) ↦ v (idx k)) ∘ (fun ω r ↦ B r t ω - B r s ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.of_eval fun k ↦ measurable_pi_apply (idx k)).comap_le

private lemma tendstoInMeasure_sub_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g) (h₂ : TendstoInMeasure P f₂ atTop g) :
    TendstoInMeasure P (fun n ω ↦ (f₁ n ω - f₂ n ω) / 4) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h₁ (2 * ε) (by positivity)).add (h₂ (2 * ε) (by positivity)))
    (fun _ ↦ zero_le) fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  by_contra hnot; push Not at hnot
  have htri : |(f₁ n ω - f₂ n ω) / 4| ≤ (|f₁ n ω - g ω| + |f₂ n ω - g ω|) / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right
      ((show f₁ n ω - f₂ n ω = (f₁ n ω - g ω) - (f₂ n ω - g ω) by ring) ▸ abs_sub _ _)
      (by positivity)
  linarith [hnot.1, hnot.2]

/-- **Vanishing cross-variation in probability for distinct independent Brownian coordinates**:
for `i ≠ j` (with no `Fintype ι` assumption), `covariationSum (I_i(σX)) (I_j(σY)) (π n)` converges
in `P`-measure to `0` along any vanishing-mesh sequence of `IsGridPartition u` grids `π n`. -/
theorem
    ProbabilityTheory.IsFilteredIndepPreBrownian.tendstoInMeasure_covariationSum_itoIntegral_zero
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {σX σY : ℝ≥0 → Ω → ℝ} (hσX : BrownianIntegrable ℱ P σX) (hσY : BrownianIntegrable ℱ P σY)
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0} (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ covariationSum
        (fun s ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral σX s ω)
        (fun s ↦ (hB.coord_isFilteredPreBrownianReal j).itoIntegral σY s ω) (π n))
      atTop 0 := by
  have := hB.isProbabilityMeasure
  let hB2 := isFilteredIndepPreBrownian_pair hB hij
  have hc2 : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ (![B i, B j] : Fin 2 → _) k t ω)
    | 0 => hci | 1 => hcj
  let negσY : ℝ≥0 → Ω → ℝ := fun t ω ↦ (-1 : ℝ) * σY t ω
  let σ_plus : Fin 2 → ℝ≥0 → Ω → ℝ := ![σX, σY]
  let σ_minus : Fin 2 → ℝ≥0 → Ω → ℝ := ![σX, negσY]
  have hσ_plus : ∀ k : Fin 2, BrownianIntegrable ℱ P (σ_plus k) | 0 => hσX | 1 => hσY
  have hσ_minus : ∀ k : Fin 2, BrownianIntegrable ℱ P (σ_minus k)
    | 0 => hσX | 1 => hσY.const_mul (-1)
  have hlim_plus := hB2.tendstoInMeasure_covariationSum_indepMultiIto hc2 hσ_plus hπ hmesh
  have hlim_minus := hB2.tendstoInMeasure_covariationSum_indepMultiIto hc2 hσ_minus hπ hmesh
  let IX := (hB.coord_isFilteredPreBrownianReal i).itoIntegral σX
  let IY := (hB.coord_isFilteredPreBrownianReal j).itoIntegral σY
  have hM_plus (s : ℝ≥0) (ω : Ω) : indepMultiIto hB2 σ_plus s ω = IX s ω + IY s ω := by
    rw [indepMultiIto_apply, Fin.sum_univ_two]; rfl
  have hM_minus_ind : indepMultiIto hB2 σ_minus ≡ᵐ[P] IX - IY := by
    filter_upwards [(hB.coord_isFilteredPreBrownianReal j).itoIntegral_const_mul_indist
      hcj hσY (-1)] with ω hneg s
    rw [indepMultiIto_apply, Fin.sum_univ_two]
    change IX s ω + (hB.coord_isFilteredPreBrownianReal j).itoIntegral negσY s ω = IX s ω - IY s ω
    have hs : (hB.coord_isFilteredPreBrownianReal j).itoIntegral negσY s ω = (-1 : ℝ) * IY s ω :=
      hneg s
    rw [hs]; ring
  have hQ_eq : multiItoQuadVar σ_plus u = multiItoQuadVar σ_minus u := by
    ext ω; simp only [multiItoQuadVar_apply, Fin.sum_univ_two, σ_plus, σ_minus,
      Matrix.cons_val_zero, Matrix.cons_val_one, negσY, itoQuadVar_const_mul]; ring
  rw [← hQ_eq] at hlim_minus
  refine (tendstoInMeasure_sub_zero hlim_plus hlim_minus).congr_left fun n ↦ ?_
  filter_upwards [hM_minus_ind] with ω hminus
  have hcov_minus : covariationSum (fun s ↦ indepMultiIto hB2 σ_minus s ω)
      (fun s ↦ indepMultiIto hB2 σ_minus s ω) (π n) =
      covariationSum (fun s ↦ IX s ω - IY s ω) (fun s ↦ IX s ω - IY s ω) (π n) := by
    simp only [covariationSum_def]; exact sum_congr rfl fun k _ ↦ by rw [hminus _, hminus _]; rfl
  simp only [hM_plus, hcov_minus]
  exact (covariationSum_eq_polarization (fun s ↦ IX s ω) (fun s ↦ IY s ω) (π n)).symm

end QuadAndCrossVariation

/-! ### Section 2: Subsequence pathwise QV and dyadic Riemann–Itô convergence in `P`-measure -/

section SubseqQVAndDyadicConvergence

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

/-- Convergence in `P`-probability of left Riemann–Itô sums
`leftItoSum (G · ω) (localItoIntegral σ · ω) (π n)` along any vanishing-mesh sequence of
`IsGridPartition T` grids `π n`, for any `ℱ`-adapted, `P`-a.s. continuous `G` and
`σ ∈ LocallyBrownianIntegrable ℱ P` on a raw filtration `ℱ`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_leftItoSum_localItoIntegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W G σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hG_ad : Adapted ℱ G) (hG_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ G t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    {T : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0}
    (hπ : ∀ n, IsGridPartition T (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ leftItoSum (fun s ↦ G s ω) (fun s ↦ hW.localItoIntegral σ s ω) (π n))
      atTop (hW.localItoIntegral (fun s ω ↦ predictableLeftSample G s ω * σ s ω) T) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hW' := hW.ambientNullAugmentation
  have hle := (Filtration.ambientNullAugmentation P).le_closure ℱ
  have hσ' := locallyBrownianIntegrable_mono hle hσ
  have hGσ_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ predictableLeftSample G s ω * σ s ω) :=
    hσ.mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample fun t ↦ (hG_ad t).stronglyMeasurable)
      (hG_cont.mono fun _ hcω ↦ by
        simpa only [fun s ↦ predictableLeftSample_eq_of_continuous hcω s] using hcω)
  obtain ⟨Gc, hGc_ad, hGc_cont, hGc_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hG_ad hG_cont
  have hGc_pred : IsStronglyPredictable 𝒢 Gc :=
    (show StronglyAdapted 𝒢 Gc from fun t ↦ (hGc_ad t).stronglyMeasurable)
      |>.isStronglyPredictable_of_continuous hGc_cont
  obtain ⟨τ, hτ_loc, hτ_mono, -, hτ_bi⟩ := hσ'.exists_isLocalizingSequence_brownianIntegrable
  let U (R : ℕ) : Set ℝ := Metric.ball 0 ((R : ℝ) + 1)
  let ρ (R : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (Gc · ω) (U R)ᶜ 0
  have hρ_st (R : ℕ) : IsStoppingTime 𝒢 (ρ R) :=
    hGc_ad.isStoppingTime_hittingAfter_compl_of_isOpen hGc_cont Metric.isOpen_ball 0
  let ν (R : ℕ) : Ω → WithTop ℝ≥0 := τ R ⊓ ρ R
  have hν_st (R : ℕ) : IsStoppingTime 𝒢 (ν R) := (hτ_loc.isStoppingTime R).min (hρ_st R)
  have hU_mono : Monotone U := fun _ _ hr ↦
    Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hr)
  have hE_prob : ∀ᵐ ω ∂P, ∃ R, (T : WithTop ℝ≥0) < ν R ω := by
    filter_upwards [hτ_loc.tendsto_top] with ω htop
    obtain ⟨R, hR1, hR2⟩ := ((htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).and
      ((hGc_cont ω).eventually_lt_hittingAfter_compl (fun _ ↦ Metric.isOpen_ball) hU_mono
        (fun t ↦ let ⟨R, hR⟩ := exists_nat_gt ‖Gc t ω‖
          ⟨R, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩) T)).exists
    exact ⟨R, lt_inf_iff.mpr ⟨hR1, hR2⟩⟩
  let G_R (R : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := max (-((R : ℝ) + 1)) (min ((R : ℝ) + 1) (Gc s ω))
  have hGR_pred (R : ℕ) : IsStronglyPredictable 𝒢 (G_R R) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hGc_pred)
  have hGR_bdd (R : ℕ) (s : ℝ≥0) (ω : Ω) : |G_R R s ω| ≤ (R : ℝ) + 1 := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
  let σ_R (R : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ ν R ω then σ s ω else 0
  have hσR_bi (R : ℕ) : BrownianIntegrable 𝒢 P (σ_R R) := by
    rw [show σ_R R = fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ρ R ω then
        (if (s : WithTop ℝ≥0) ≤ τ R ω then σ s ω else 0) else 0 by
      ext s ω; dsimp only [σ_R, ν, Pi.inf_apply]; split_ifs <;> grind]
    exact (hτ_bi R).ite_le (hρ_st R)
  have hGσR_bi (R : ℕ) : BrownianIntegrable 𝒢 P (fun s ω ↦ G_R R s ω * σ_R R s ω) := by
    have hp := (hGR_pred R).mul (hσR_bi R).isStronglyPredictable
    refine ⟨hp, fun S ↦ (((hσR_bi R).memLp S).const_mul ((R : ℝ) + 1)).mono
      (hp.mono 𝒢.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    change |G_R R p.1 p.2 * σ_R R p.1 p.2| ≤ |((R : ℝ) + 1) * σ_R R p.1 p.2|
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right (hGR_bdd R p.1 p.2) (abs_nonneg _)
  let L := hW.localItoIntegral (fun s ω ↦ predictableLeftSample G s ω * σ s ω) T
  let FR (R n : ℕ) (ω : Ω) : ℝ :=
    leftItoSum (fun s ↦ G_R R s ω) (fun s ↦ hW'.itoIntegral (σ_R R) s ω) (π n) +
      (L ω - hW'.itoIntegral (fun s ω' ↦ G_R R s ω' * σ_R R s ω') T ω)
  have hFR (R : ℕ) : TendstoInMeasure P (FR R) atTop L := by
    have hprob := tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      (hW'.tendsto_eLpNorm_leftItoSum_itoIntegral hc (hGR_pred R).stronglyAdapted
        (.of_forall fun ω ↦ continuous_const.max (continuous_const.min (hGc_cont ω)))
        (by positivity) (hGR_bdd R) (hσR_bi R) (hGσR_bi R) hπ hmesh)
    rw [tendstoInMeasure_iff_norm] at hprob ⊢; intro ε hε
    refine (hprob ε hε).congr fun n ↦ congrArg P <| Set.ext fun ω ↦ by
      simp only [Set.mem_ofPred_eq, show FR R n ω - L ω =
        leftItoSum (fun s ↦ G_R R s ω) (fun s ↦ hW'.itoIntegral (σ_R R) s ω) (π n) -
          hW'.itoIntegral (fun s ω' ↦ G_R R s ω' * σ_R R s ω') T ω by dsimp only [FR]; ring]
  refine tendstoInMeasure_of_increasing_events hFR
    (fun R ↦ 𝒢.le T _ ((hν_st R).measurableSet_gt T)) hE_prob
    (fun _ _ hr ω hω ↦ lt_inf_iff.mpr ⟨(lt_inf_iff.mp hω).1.trans_le (hτ_mono hr ω),
      (lt_inf_iff.mp hω).2.trans_le (Function.hittingAfter_set_antitone (Gc · ω) 0
        (Set.compl_subset_compl.mpr (hU_mono hr)))⟩) fun R n ↦ ?_
  filter_upwards [hG_cont, hGc_ind, hW.localItoIntegral_ambientNullAugmentation_indist hc hσ,
    hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσ' (hν_st R) (hσR_bi R),
    (hW.localItoIntegral_ambientNullAugmentation_indist hc hGσ_loc).ae_eq_eval T,
    hW'.localItoIntegral_eq_itoIntegral_on_event_ae hc
      (locallyBrownianIntegrable_mono hle hGσ_loc) (hGσR_bi R) T]
    with ω hcG hGc_eq hloc_aug hstop hL_aug hL_ev hT_ν
  have hGR_eq (s : ℝ≥0) (hs : s ≤ T) : G_R R s ω = G s ω := by
    have hin : Gc s ω ∈ U R := not_not.mp fun hc' ↦ not_le_of_gt
      ((WithTop.coe_le_coe.mpr hs).trans_lt (lt_inf_iff.mp hT_ν).2)
      (Function.hittingAfter_le_of_mem zero_le hc')
    have hle_b := abs_le.mp (show |Gc s ω| < (R : ℝ) + 1 by
      simpa only [U, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hin).le
    dsimp only [G_R]; rw [min_eq_right hle_b.2, max_eq_right hle_b.1, hGc_eq s]
  have hI_eq (s : ℝ≥0) (hs : s ≤ T) : hW.localItoIntegral σ s ω = hW'.itoIntegral (σ_R R) s ω := by
    have hst := hstop s
    rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hT_ν.le)] at hst
    exact (hloc_aug s).symm.trans hst
  have hL_eq : L ω = hW'.itoIntegral (fun s ω' ↦ G_R R s ω' * σ_R R s ω') T ω :=
    hL_aug.symm.trans (hL_ev fun s hs ↦ by
      dsimp only [σ_R]
      rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hT_ν.le),
        hGR_eq s hs.2, predictableLeftSample_eq_of_continuous hcG s])
  dsimp only [FR]; rw [hL_eq, sub_self, add_zero]; simp only [leftItoSum_def]
  exact sum_congr rfl fun k _ ↦ by
    rw [hGR_eq _ ((hπ n).mem_Icc k.castSucc).2, hI_eq _ ((hπ n).mem_Icc k.succ).2,
      hI_eq _ ((hπ n).mem_Icc k.castSucc).2]

private lemma tendstoInMeasure_dyadic_drift_part {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {G Z M b : ℝ≥0 → Ω → ℝ}
    (hG_ad : Adapted ℱ G) (hG_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ G t ω))
    (hZ_ad : Adapted ℱ Z) (hM_pred : IsStronglyPredictable ℱ M)
    {T : ℝ≥0} (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = Z 0 ω + M t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    TendstoInMeasure P
      (fun m ω ↦ leftItoSum (fun s ↦ G s ω)
        (fun s ↦ if s ≤ T then Z s ω - Z 0 ω - M s ω else 0) (uniformNNRealGrid T m))
      atTop (fun ω ↦ ∫ s in Iic T, G s ω * b s ω ∂nnvolume) := by
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid T m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid T m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid T)
  let A_meas (s : ℝ≥0) (ω : Ω) : ℝ := if s ≤ T then Z s ω - Z 0 ω - M s ω else 0
  have hA_sm (s : ℝ≥0) : StronglyMeasurable (A_meas s) := by
    by_cases hs : s ≤ T
    · rw [show A_meas s = fun ω ↦ Z s ω - Z 0 ω - M s ω by ext ω; simp [A_meas, hs]]
      exact (((hZ_ad s).mono (ℱ.le s) le_rfl).stronglyMeasurable.sub
        ((hZ_ad 0).mono (ℱ.le 0) le_rfl).stronglyMeasurable).sub
        ((hM_pred.stronglyAdapted s).mono (ℱ.le s))
    · rw [show A_meas s = 0 by ext ω; simp [A_meas, hs]]; exact stronglyMeasurable_zero
  refine tendstoInMeasure_of_tendsto_ae (fun m ↦ by
    simp only [leftItoSum_def]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      ((hG_ad (uniformNNRealGrid T m k.castSucc)).mono (ℱ.le _) le_rfl).stronglyMeasurable.mul
        ((hA_sm (uniformNNRealGrid T m k.succ)).sub
          (hA_sm (uniformNNRealGrid T m k.castSucc)))).aestronglyMeasurable) ?_
  filter_upwards [hG_cont, hb, hZ] with ω hcG hbω hZω
  have hb_ioc : IntegrableOn (fun s ↦ b s ω) (Ioc 0 T) nnvolume :=
    (integrableOn_Iic_iff_Ioc T).mp hbω
  let A (s : ℝ≥0) (ω' : Ω) : ℝ := ∫ u in Ioc 0 (min s T), b u ω' ∂nnvolume
  have hA_on (s : ℝ≥0) (hs : s ∈ Icc 0 T) : A_meas s ω = A s ω := by
    dsimp only [A_meas, A]
    rw [ite_eq_left hs.2, hZω s hs.2, min_eq_left hs.2, integral_Iic_eq_Ioc]; ring
  have hAbv := continuousOn_and_boundedVariationOn_integral_Ioc hb_ioc
  have hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 T) := hAbv.1
  have hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T) := hAbv.2
  have hlim := tendsto_leftItoSum_stieltjesProcessIntegral (Y := G) (A := A) hcG.continuousOn
    hA_cont hA_bv (fun m ↦ (hπ m).monotone) (fun m ↦ (hπ m).zero_eq) (fun m ↦ (hπ m).last_eq)
    (fun m i ↦ coe_sub_coe_le_partitionMesh (hπ m).monotone i) hmesh
  rw [stieltjesProcessIntegral_eq_integral_mul G hb_ioc
    (fun u hu ↦ by dsimp only [A]; rw [min_eq_left hu.2]), ← integral_Iic_eq_Ioc] at hlim
  refine hlim.congr fun m ↦ ?_
  simp only [leftItoSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← hA_on _ ((hπ m).mem_Icc k.succ), ← hA_on _ ((hπ m).mem_Icc k.castSucc)]

/-- **Dyadic Riemann–Itô convergence in `P`-measure for multidimensional continuous Brownian
semimartingales** on a raw filtration `ℱ`. -/
theorem
    ProbabilityTheory.IsFilteredIndepPreBrownian.tendstoInMeasure_dyadic_riemannIto_multiLocal
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {G Z b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hG_ad : Adapted ℱ G) (hG_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ G t ω))
    (hZ_ad : Adapted ℱ Z) (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    {T : ℝ≥0} (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω = Z 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        G (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω *
          (Z ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω -
            Z (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω))
      atTop
      (fun ω ↦ multiLocalItoIntegral hB (fun i s ω' ↦ predictableLeftSample G s ω' * σ i s ω') T ω +
        ∫ s in Iic T, G s ω * b s ω ∂nnvolume) := by
  have := hB.isProbabilityMeasure
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid T m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid T m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid T)
  have hstoch := tendstoInMeasure_finset_sum_real Finset.univ fun i _ ↦
    (hB.coord_isFilteredPreBrownianReal i).tendstoInMeasure_leftItoSum_localItoIntegral
      (hc i) hG_ad hG_cont (hσ i) hπ hmesh
  have hdrift := tendstoInMeasure_dyadic_drift_part hG_ad hG_cont hZ_ad
    (hB.isStronglyPredictable_multiLocalItoIntegral σ) hb hZ
  refine ((tendstoInMeasure_add_real hstoch hdrift).congr_right
    (.of_forall fun _ ↦ by simp only [multiLocalItoIntegral_apply])).congr_left
    fun m ↦ .of_forall fun ω ↦ ?_
  dsimp only
  have hsum_coord : (∑ i : ι, leftItoSum (fun s ↦ G s ω)
      (fun s ↦ (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) s ω)
      (uniformNNRealGrid T m)) =
      leftItoSum (fun s ↦ G s ω) (fun s ↦ multiLocalItoIntegral hB σ s ω)
        (uniformNNRealGrid T m) := by
    simp only [leftItoSum_def, multiLocalItoIntegral_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hsum_coord, ← Fin.sum_univ_eq_sum_range]
  simp only [leftItoSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_left ((hπ m).mem_Icc k.succ).2, ite_eq_left ((hπ m).mem_Icc k.castSucc).2,
    uniformNNRealGrid_apply, uniformNNRealGrid_apply]
  simp only [Fin.val_succ, Fin.val_castSucc]; ring

/-- **Dyadic Riemann–Itô convergence in `P`-measure for 1D continuous Brownian semimartingales**
on a raw filtration `ℱ`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_dyadic_riemannIto_local
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W G Z σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hG_ad : Adapted ℱ G) (hG_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ G t ω))
    (hZ_ad : Adapted ℱ Z) (hσ : LocallyBrownianIntegrable ℱ P σ)
    {T : ℝ≥0} (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω = Z 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        G (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω *
          (Z ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω -
            Z (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω))
      atTop
      (fun ω ↦ hW.localItoIntegral (fun s ω' ↦ predictableLeftSample G s ω' * σ s ω') T ω +
        ∫ s in Iic T, G s ω * b s ω ∂nnvolume) := by
  let hB := isFilteredIndepPreBrownian_unit hW
  have hI (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
      multiLocalItoIntegral hB (fun _ : Unit ↦ H) t ω = hW.localItoIntegral H t ω := by
    simp [multiLocalItoIntegral_apply]
  simpa only [hI] using hB.tendstoInMeasure_dyadic_riemannIto_multiLocal (fun _ ↦ hc)
    hG_ad hG_cont hZ_ad (fun _ ↦ hσ) hb (by simpa only [hI] using hZ)

/-- Strongly predictable specialization of
`tendstoInMeasure_dyadic_riemannIto_local` where `G` appears directly in the stochastic
integral. -/
theorem
    TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_dyadic_riemannIto_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W G Z σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hG_pred : IsStronglyPredictable ℱ G) (hG_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ G t ω))
    (hZ_ad : Adapted ℱ Z) (hσ : LocallyBrownianIntegrable ℱ P σ)
    {T : ℝ≥0} (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω = Z 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        G (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω *
          (Z ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω -
            Z (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω))
      atTop
      (fun ω ↦ hW.localItoIntegral (fun s ω' ↦ G s ω' * σ s ω') T ω +
        ∫ s in Iic T, G s ω * b s ω ∂nnvolume) := by
  have hprod_pred : IsStronglyPredictable ℱ (fun s ω ↦ G s ω * σ s ω) :=
    hG_pred.mul hσ.isStronglyPredictable
  refine (hW.tendstoInMeasure_dyadic_riemannIto_local hc
    (fun t ↦ (hG_pred.stronglyAdapted t).measurable) hG_cont hZ_ad hσ hb hZ).congr_right ?_
  exact ((hW.localItoIntegral_congr_indist hc
    (hσ.mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample hG_pred.stronglyAdapted)
      (hG_cont.mono fun _ hcω ↦ by
        simpa only [fun s ↦ predictableLeftSample_eq_of_continuous hcω s] using hcω))
    hprod_pred
    (fun _ ↦ hG_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω s])).ae_eq_eval T).mono fun ω hω ↦
    congrArg (· + ∫ s in Iic T, G s ω * b s ω ∂nnvolume) hω

end SubseqQVAndDyadicConvergence

/-! ### Section 3: One-dimensional `C²` Itô formulas (`ContDiff ℝ 2` and `ContDiffOn ℝ 2`) -/

section OneDimItoFormula

private lemma ae_continuousOn_ito_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

/-- Chain-rule local Brownian integrability for `f ∈ C²(ℝ)` on a raw filtration `ℱ`. -/
theorem ProbabilityTheory.locallyBrownianIntegrable_deriv_comp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv f (predictableLeftSample X s ω) * σ s ω) := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hpred := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hdf_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv f (predictableLeftSample X s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hdf.stronglyMeasurable.comp_measurable hpred.measurable
  exact hσ.mul_continuous_predictable hdf_pred (hX_cont.mono fun _ hcω ↦
    (hdf.comp hcω).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcω s])

/-- Chain-rule local Brownian integrability on an open domain `U ⊆ ℝ` for `ContDiffOn ℝ 2 f U`
on a raw filtration `ℱ`. -/
theorem ProbabilityTheory.locallyBrownianIntegrable_deriv_comp_mul_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → ℝ} {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {T : ℝ≥0} (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ U.indicator (deriv f) (predictableLeftSample X s ω) * σ s ω) s) := by
  classical
  have hpred_X := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  let g (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Iic T).indicator (fun _ ↦ U.indicator (deriv f) (predictableLeftSample X s ω)) s
  have hg_pred : IsStronglyPredictable ℱ g := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hIic_set : MeasurableSet[ℱ.predictable] (Iic T ×ˢ (Set.univ : Set Ω)) := by
      have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
          ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
        ext ⟨s, ω⟩
        simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_Ioc]
        exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
          fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
      rw [heq]
      exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
        (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ U.indicator (deriv f) (predictableLeftSample X p.1 p.2)) :=
      (((measurable_deriv f).indicator hU.measurableSet).comp hpred_X.measurable).stronglyMeasurable
    have hg_eq : Function.uncurry g = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ U.indicator (deriv f) (predictableLeftSample X p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, g, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry g)
    rw [hg_eq]; exact hsm.indicator hIic_set
  have hprod_eq : (fun s ω ↦ (Iic T).indicator (fun _ ↦
      U.indicator (deriv f) (predictableLeftSample X s ω) * σ s ω) s) =
      fun s ω ↦ g s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [g, hs]
  rw [hprod_eq]; refine ⟨hg_pred.mul hσ.isStronglyPredictable, ?_⟩
  have hU_cont : ContinuousOn (deriv f) U := (hf.deriv_of_isOpen (m := 1) hU le_rfl).continuousOn
  filter_upwards [hX_cont, hX_mem, hσ.ae_memLp] with ω hcω hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hU_cont.comp hcω.continuousOn fun s hs ↦ hmemω s hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
      using hσlp S
  refine (hmem'.const_mul C).mono
    (((hg_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [g]; by_cases hs : s ≤ T
  · rw [indicator_of_mem (show s ∈ Iic T from hs), predictableLeftSample_eq_of_continuous hcω s,
      indicator_of_mem (hmemω s hs)]
    simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩
  · rw [indicator_of_notMem (show s ∉ Iic T from hs), abs_zero]; exact hC0

private lemma integrableOn_ito_1d_drift {g₁ g₂ b σ : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg₁ : ContinuousOn g₁ (Icc 0 t)) (hg₂ : ContinuousOn g₂ (Icc 0 t))
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ g₁ s * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * g₂ s * (σ s) ^ 2) (Iic t) nnvolume := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
  have hσt : IntegrableOn (fun s ↦ (σ s) ^ 2) (Iic t) nnvolume :=
    (integrableOn_Iic_iff_Ioc t).mpr hσ
  have hsm₁ : AEStronglyMeasurable g₁ (nnvolume.restrict (Iic t)) :=
    (hg₁.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  have hsm₂ : AEStronglyMeasurable g₂ (nnvolume.restrict (Iic t)) :=
    (hg₂.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  refine ⟨(hb.norm.const_mul C₁).mono' (hsm₁.mul hb.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC₁ s ⟨zero_le, hs⟩) (abs_nonneg _)),
    (hσt.const_mul ((1 / 2) * C₂)).mono'
      ((aestronglyMeasurable_const.mul hsm₂).mul hσt.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg (σ s))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hC₂ s ⟨zero_le, hs⟩) (by positivity))
          (sq_nonneg _))⟩

private lemma ito_formula_contDiff_fixed_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ≥0)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + hW.localItoIntegral σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ f (X t ω) - f (X 0 ω)) =ᵐ[P] fun ω ↦
      hW.localItoIntegral (fun s ω' ↦ deriv f (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW' := hW.ambientNullAugmentation
  have hσ' :=
    locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ) hσ
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc := locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont hσ
  have hS := hW.tendstoInMeasure_dyadic_riemannIto_local hc
    (G := fun s ω ↦ deriv f (X s ω))
    (fun s ↦ hdf_cont.measurable.comp (hX_ad s)) (hX_cont.mono fun _ h ↦ hdf_cont.comp h)
    hX_ad hσ hb hX
  have hG_pred_eq : hW.localItoIntegral
      (fun s ω' ↦ predictableLeftSample (fun u ω'' ↦ deriv f (X u ω'')) s ω' * σ s ω') ≡ᵐ[P]
      hW.localItoIntegral (fun s ω' ↦ deriv f (predictableLeftSample X s ω') * σ s ω') :=
    hW.localItoIntegral_congr_indist hc
      (hσ.mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ deriv f (X u ω))
          fun u ↦ (hdf_cont.measurable.comp (hX_ad u)).stronglyMeasurable)
        (hX_cont.mono fun ω hcω ↦ (hdf_cont.comp hcω).congr fun s ↦ by
          dsimp only [Function.comp_apply]
          exact (predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
            (hdf_cont.comp hcω) s).symm))
      hG_loc.isStronglyPredictable fun _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
          (hdf_cont.comp hcω) s, predictableLeftSample_eq_of_continuous hcω s]
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hσ'.exists_isLocalizingSequence_brownianIntegrable
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ R ω →
      f (X t ω) - f (X 0 ω) =
        hW.localItoIntegral (fun s ω' ↦ deriv f (predictableLeftSample X s ω') * σ s ω') t ω +
        ∫ s in Iic t, (deriv f (X s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
    let σR (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ s ω else 0
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ hW'.itoIntegral σR s ω)
          (fun s ↦ hW'.itoIntegral σR s ω) (fun i ↦ min (uniformNNRealGrid t m i) u))
        atTop (fun ω ↦ ∫ s in Ioc 0 u, (σR s ω) ^ 2 ∂nnvolume) := by
      simpa only [itoQuadVar_def] using
        hW'.tendstoInMeasure_covariationSum_itoIntegral hc (hτ_bi R)
          (fun m ↦ isGridPartition_min hu (hπ m))
          (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
            (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u)) hmesh)
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := hW'.itoIntegral σR) (g := fun s ω ↦ (σR s ω) ^ 2)
      (hW'.ae_continuous_itoIntegral hc (hτ_bi R)) (fun _ _ ↦ sq_nonneg _)
      (hτ_bi R).locallyBrownianIntegrable.ae_integrableOn_sq hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hX, hσ.ae_integrableOn_sq, hqv, hS_ae,
      hW.localItoIntegral_ambientNullAugmentation_indist hc hσ,
      hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσ'
        (hτ_loc.isStoppingTime R) (hτ_bi R), hG_pred_eq.ae_eq_eval t]
      with ω hcX hbω hXω hσsq ⟨hgω, hqvω⟩ hSω hloc_aug hstop hGeq htτ
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    have hqv_X : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω)
        (densityStieltjes (fun _ ↦ sq_nonneg _) hgω) 0 (t : ℝ) atTop
        (fun k i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn t.coe_nonneg
          hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hst := hstop r.toNNReal
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htτ.le)] at hst
      dsimp only [Pi.add_apply]
      rw [hXω r.toNNReal hr_le, ← hloc_aug r.toNNReal, hst, min_eq_left hr_le,
        integral_Iic_eq_Ioc]; ring
    have hpath := hqv_X.tendsto_leftItoSum_comp t.coe_nonneg hf
    rw [Real.toNNReal_coe, Real.toNNReal_zero, setIntegral_densityStieltjes_eq _ hgω t
      (h := fun r ↦ deriv (deriv f) (X r.toNNReal ω))
      ((hddf_cont.comp (hcX.comp continuous_real_toNNReal)).continuousOn)] at hpath
    have hSω' : Tendsto (fun k ↦ leftItoSum (deriv f ∘ fun r : ℝ ↦ X r.toNNReal ω)
        (fun r : ℝ ↦ X r.toNNReal ω) (fun i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ))) atTop
        (𝓝 (hW.localItoIntegral (fun s ω' ↦ deriv f (predictableLeftSample X s ω') * σ s ω') t ω +
          ∫ s in Iic t, deriv f (X s ω) * b s ω ∂nnvolume)) := by
      rw [← hGeq]; refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.comp_apply, Real.toNNReal_coe, uniformNNRealGrid_apply,
        Fin.val_castSucc, Fin.val_succ]
    have heq := tendsto_nhds_unique hSω' hpath
    have hsq_eq : ∫ s in Ioc 0 t, deriv (deriv f) (X s ω) * (σR s ω) ^ 2 ∂nnvolume =
        ∫ s in Iic t, deriv (deriv f) (X s ω) * (σ s ω) ^ 2 ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [σR]; rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htτ.le)]
    obtain ⟨hI1, hI2⟩ := integrableOn_ito_1d_drift (g₁ := fun s ↦ deriv f (X s ω))
      (g₂ := fun s ↦ deriv (deriv f) (X s ω))
      (hdf_cont.comp hcX).continuousOn (hddf_cont.comp hcX).continuousOn hbω (hσsq t)
    simp_rw [Real.toNNReal_coe] at heq; rw [hsq_eq] at heq
    rw [integral_add hI1 hI2, show ∫ s in Iic t,
      (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2 ∂nnvolume =
      (1 / 2) * ∫ s in Iic t, deriv (deriv f) (X s ω) * (σ s ω) ^ 2 ∂nnvolume by
      simp_rw [mul_assoc]; exact integral_const_mul _ _]
    linarith
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **1D `C²` Itô formula for continuous Brownian semimartingales on a raw filtration `ℱ`**:
simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.ito_formula_contDiff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ deriv f (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc := locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont hσ
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω +
      (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb, hσ.ae_integrableOn_sq] with ω hcX hbω hσsq
    have h := integrableOn_ito_1d_drift (hdf_cont.comp hcX).continuousOn
      (hddf_cont.comp hcX).continuousOn hbω (hσsq T)
    exact h.1.add h.2
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_contDiff_fixed_time hW hc hf t hX_ad hX_cont hσ
    (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ h ↦ ((hf.continuous.comp h).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_rhs (hW.ae_continuous_localItoIntegral hc hG_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff` where `deriv f (X s ω)` appears
directly inside `hW.localItoIntegral`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.ito_formula_contDiff_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ deriv f (X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
  have hdf_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv f (X s ω) * σ s ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((hf.continuous_deriv (by norm_num)).stronglyMeasurable.comp_measurable
      hX_pred.measurable).mul hσ.isStronglyPredictable
  have hcongr := hW.localItoIntegral_congr_indist hc
    (locallyBrownianIntegrable_deriv_comp_mul hf (fun t ↦ (hX_pred.stronglyAdapted t).measurable)
      hX_cont hσ) hdf_pred fun _ ↦ hX_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [hW.ito_formula_contDiff hc hf (fun t ↦ (hX_pred.stronglyAdapted t).measurable)
    hX_cont hσ hb hX, hcongr] with ω hito heq t ht
  rw [← heq t]; exact hito t ht

/-- Global all-time 1D `C²` Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`). -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.ito_formula_contDiff_all_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ deriv f (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hW.ito_formula_contDiff hc hf hX_ad hX_cont hσ
    (hb (N : ℝ≥0)) (hX.mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

/-- **Open-domain 1D `C²` Itô formula (`ContDiffOn ℝ 2 f U`, `IsOpen U`)** on a raw filtration
`ℱ`, simultaneous for all `t ≤ T`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.ito_formula_contDiffOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ s ω') s) t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
  have hHf := locallyBrownianIntegrable_deriv_comp_mul_on hU hf hX_ad hX_cont hX_mem hσ
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hU
    (isCompact_closure_openExhaustion U n) (closure_openExhaustion_subset hU n) hf
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hloc_eq (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, (∀ s ≤ T, X s ω ∈ W_n n) →
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ s ω') s) t ω =
      hW.localItoIntegral
        (fun s ω' ↦ deriv (g_n n) (predictableLeftSample X s ω') * σ s ω') t ω := by
    have hHg := locallyBrownianIntegrable_deriv_comp_mul (hgn_c2 n) hX_ad hX_cont hσ
    filter_upwards [hX_cont, (hW.localItoIntegral_sub_indist hc hHf hHg).ae_eq_eval t,
      hW.localItoIntegral_eq_zero_on_event_ae hc (hHf.sub hHg) t] with ω hcX hsub hzero hmemW
    have h0 : hW.localItoIntegral ((fun s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ s ω') s) -
        fun s ω' ↦ deriv (g_n n) (predictableLeftSample X s ω') * σ s ω') t ω = 0 :=
      hzero fun s hs ↦ by
        have hsT : s ∈ Iic T := hs.2.trans ht
        have hxW : X s ω ∈ W_n n := hmemW s hsT
        have hdg : deriv (g_n n) (X s ω) = deriv f (X s ω) :=
          Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem ((hWn_open n).mem_nhds hxW)
            fun y hy ↦ hgn_eq n y hy)
        simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s,
          indicator_of_mem hsT, indicator_of_mem (hWn_sub n hxW), hdg, sub_self]
    dsimp only [Pi.sub_apply] at hsub; linarith
  have hcont_f : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ f (X t ω) - f (X 0 ω)) (Icc 0 T) :=
    (hX_cont.and hX_mem).mono fun _ ⟨hcX, hmem⟩ ↦
      ((hf.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub
        continuousOn_const)
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω +
      (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) (Iic T) nnvolume := by
    have hdf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen (m := 1) hU le_rfl
    have hddf0 : ContDiffOn ℝ 0 (deriv (deriv f)) U := hdf1.deriv_of_isOpen (m := 0) hU le_rfl
    filter_upwards [hX_cont, hX_mem, hb, hσ.ae_integrableOn_sq] with ω hcX hmem hbω hσsq
    have h := integrableOn_ito_1d_drift
      (hdf1.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2)
      (hddf0.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2)
      hbω (hσsq T)
    exact h.1.add h.2
  have hpoint (t : ℝ≥0) (ht : t ≤ T) : (fun ω ↦ f (X t ω) - f (X 0 ω)) =ᵐ[P] fun ω ↦
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ s ω') s) t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
    filter_upwards [hX_cont, hX_mem, ae_all_iff.mpr fun n ↦
        hW.ito_formula_contDiff hc (hgn_c2 n) hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ hloc_eq n t ht] with ω hcX hmem hgn_ito hlocω
    have hK_cpct : IsCompact ((fun s ↦ X s ω) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn hcX.continuousOn
    obtain ⟨F, hF⟩ := hK_cpct.elim_finite_subcover (openExhaustion U) (isOpen_openExhaustion U)
      fun x ⟨s, hs, hxs⟩ ↦ Set.mem_iUnion.mpr (hxs ▸ mem_openExhaustion_eventually hU (hmem s hs.2))
    let n := F.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : X s ω ∈ W_n n := by
      obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hF ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion U (Finset.le_sup (f := id) hkF) hxk))
    have h1 := hgn_ito n t ht
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le), ← hlocω n hmemW] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    have hxW : X s ω ∈ W_n n := hmemW s (hs.trans ht)
    have hge_ev : g_n n =ᶠ[𝓝 (X s ω)] f :=
      Filter.eventually_of_mem ((hWn_open n).mem_nhds hxW) fun y hy ↦ hgn_eq n y hy
    have hdg_ev : deriv (g_n n) =ᶠ[𝓝 (X s ω)] deriv f := hge_ev.deriv
    rw [hdg_ev.self_of_nhds, hdg_ev.deriv_eq]
  exact ae_forall_Iic_of_rat_and_T hcont_f
    (ae_continuousOn_ito_rhs (hW.ae_continuous_localItoIntegral hc hHf) hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le) fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

end OneDimItoFormula

end
end
