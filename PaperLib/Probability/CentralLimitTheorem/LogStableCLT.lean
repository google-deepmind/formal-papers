module

public import PaperLib.Probability.Distributions.MultivariateStable

import PaperLib.Probability.CentralLimitTheorem.TriangularArrayCLT
import PaperLib.Probability.RegularVariation.LogTail
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Symmetric $(m \log m)^{1/\alpha}$ Stable Central Limit Theorem

This module establishes the non-classical symmetric $\alpha$-stable central limit theorem under
$(m \log m)^{1/\alpha}$ normalization for rowwise i.i.d. symmetric random variables whose tails
carry a logarithmic factor: if $\mu$ is a symmetric Borel probability measure on $\mathbb{R}$
satisfying
$(r^\alpha / \log r)\,\mu(\{y : |y| > r\}) \to \alpha \widetilde{C}_\alpha s^\alpha$
for some $\alpha \in (0, 2)$ and $s \ge 0$, where
$\widetilde{C}_\alpha = \text{ProbabilityTheory.twoSidedStableTailConst}\,\alpha$, then
$((m \log m)^{-1/\alpha} \sum_{i=1}^m Z_{m,i})$ converges in distribution to the symmetric
$\alpha$-stable law `TauCeti.Probability.stableMeasure α 0 s 0`.

The proof connects the 1D logarithmic tail regime to the triangular-array central limit theorem on
`EuclideanSpace ℝ (Fin 1)` (`ProbabilityTheory.tendstoInDistribution_sum_iid_array_iff`) via:
1. Identification of the 1D symmetric $\alpha$-stable infinitely divisible characteristics
   $(0, 0, s^\alpha \nu_{\alpha, 0})$ with `TauCeti.Probability.stableMeasure α 0 s 0`.
2. Vague convergence away from $0$ of the rescaled row jump measures via CDF convergence on every
   cutaway $\{|x| \ge r\}$ ($r > 0$).
3. Dominated convergence with a layer-cake representation on $\{|y| < a_m\}$ for the truncated
   covariance, together with exact vanishing of the truncated drift by symmetry.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_inv_rpow_mul_log_symm_stable`:
  symmetric $(m \log m)^{1/\alpha}$ stable CLT for any target random variable with law
  `TauCeti.Probability.stableMeasure α 0 s 0`.
- `ProbabilityTheory.tendstoInDistribution_inv_rpow_mul_log_symm_stable_zero`:
  degenerate $s = 0$ specialization converging in distribution to `Measure.dirac 0`.
- `ProbabilityTheory.tendstoInDistribution_inv_rpow_mul_log_symm_pareto_prod`:
  unconditional non-vacuity witness for i.i.d. draws from the symmetrized product of two unit
  Pareto laws ($\alpha = 1$, $s = \pi / 2$), invoking
  `MeasureTheory.Measure.tendsto_div_log_map_mul_Ioi_paretoMeasure_one`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Symmetric 1D Stable Characteristics and Tail Rescaling -/

private abbrev Euc1 := EuclideanSpace ℝ (Fin 1)

private def equivEuc1 : Euc1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)

private lemma equivEuc1_apply (x : Euc1) : equivEuc1 x = x 0 := rfl

private lemma equivEuc1_symm_apply (r : ℝ) :
    equivEuc1.symm r = WithLp.toLp 2 (fun _ : Fin 1 ↦ r) := rfl

private lemma norm_equivEuc1 (x : Euc1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma norm_equivEuc1_symm (r : ℝ) : ‖equivEuc1.symm r‖ = |r| := by
  rw [norm_equivEuc1, equivEuc1_symm_apply]

private lemma inner_equivEuc1_symm (u : Euc1) (r : ℝ) : ⟪u, equivEuc1.symm r⟫ = u 0 * r := by
  simp [PiLp.inner_apply, equivEuc1_symm_apply, mul_comm]

private lemma isFiniteMeasure_stableLevyMeasure_compl_ball (α : ℝ) :
    IsFiniteMeasure
      ((TauCeti.Probability.stableLevyMeasure α 0).restrict (Metric.ball (0 : ℝ) 1)ᶜ) := by
  have hsub : (Metric.ball (0 : ℝ) 1)ᶜ ⊆ {x : ℝ | (1 / 2 : ℝ) < |x|} := fun x hx ↦ by
    have hge : 1 ≤ |x| := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    change (1 / 2 : ℝ) < |x|; linarith only [hge]
  have hfin := TauCeti.Probability.isFiniteMeasure_stableLevyMeasure_restrict_abs_gt
    (α := α) (β := 0) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨lt_of_le_of_lt ?_ hfin.measure_univ_lt_top⟩
  simpa [Measure.restrict_apply_univ] using measure_mono hsub

private lemma integrable_min_sq_one_stableLevyMeasure (α : ℝ) :
    Integrable (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ))
      (TauCeti.Probability.stableLevyMeasure α 0) := by
  let ν := TauCeti.Probability.stableLevyMeasure α 0
  have hmeas : Measurable (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) :=
    (measurable_id.pow_const 2).min measurable_const
  have hball : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (Metric.ball 0 1) ν := by
    refine (TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 0 1).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (sq_nonneg r) zero_le_one)]; exact min_le_left (r ^ 2) 1
  let _ := isFiniteMeasure_stableLevyMeasure_compl_ball α
  have hcompl : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (Metric.ball 0 1)ᶜ ν := by
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (sq_nonneg r) zero_le_one)]; exact min_le_right (r ^ 2) 1
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
  exact hball.union hcompl

private def symmStableLevy1 (α : ℝ) (s : ℝ≥0) : Measure Euc1 :=
  ENNReal.ofReal ((s : ℝ) ^ α) •
    (TauCeti.Probability.stableLevyMeasure α 0).map equivEuc1.symm

private lemma isLevyMeasure_symmStableLevy1 (α : ℝ) (s : ℝ≥0) :
    IsLevyMeasure (symmStableLevy1 α s) := by
  let ν := TauCeti.Probability.stableLevyMeasure α 0
  have h0 : symmStableLevy1 α s {0} = 0 := by
    rw [symmStableLevy1, smul_apply,
      Measure.map_apply equivEuc1.symm.continuous.measurable (measurableSet_singleton 0)]
    have hpre : equivEuc1.symm ⁻¹' {(0 : Euc1)} = {(0 : ℝ)} := by ext r; simp
    rw [hpre, measure_singleton, smul_zero]
  have hint_push : Integrable (fun z : Euc1 ↦ min (‖z‖ ^ 2) (1 : ℝ))
      (ν.map equivEuc1.symm) := by
    refine (integrable_map_measure (by fun_prop) equivEuc1.symm.continuous.aemeasurable).mpr ?_
    refine (integrable_min_sq_one_stableLevyMeasure α).congr (ae_of_all _ fun r ↦ ?_)
    dsimp only [Function.comp_apply]; rw [norm_equivEuc1_symm, sq_abs]
  exact ⟨h0, (hint_push.smul_measure ENNReal.ofReal_ne_top).lintegral_lt_top⟩

private def symmStableChar1 (α : ℝ) (s : ℝ≥0) : InfDivCharacteristics 1 :=
  ⟨0, Matrix.PosSemidef.zero, 0, symmStableLevy1 α s, isLevyMeasure_symmStableLevy1 α s⟩

private lemma symmStableChar1_sphere_one (α : ℝ) (s : ℝ≥0) :
    (symmStableChar1 α s).levyMeasure {x : Euc1 | ‖x‖ = 1} = 0 := by
  change symmStableLevy1 α s {x : Euc1 | ‖x‖ = 1} = 0
  rw [symmStableLevy1, smul_apply, Measure.map_apply equivEuc1.symm.continuous.measurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  have hpre : equivEuc1.symm ⁻¹' {x : Euc1 | ‖x‖ = 1} = {1, -1} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_equivEuc1_symm, abs_eq zero_le_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hpre, Set.insert_eq, measure_union_null (measure_singleton 1) (measure_singleton (-1)),
    smul_zero]

private lemma stableCharacteristicExponent_symm {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (t : ℝ) :
    TauCeti.Probability.stableCharacteristicExponent α 0 t = -((|t| ^ α : ℝ) : ℂ) := by
  by_cases ht0 : t = 0
  · simp [ht0, Real.zero_rpow hα.1.ne']
  · by_cases hα1 : α = 1
    · subst hα1; rw [TauCeti.Probability.stableCharacteristicExponent_one]; simp
    · rw [TauCeti.Probability.stableCharacteristicExponent_of_ne_one_of_ne_zero hα1 0 ht0]; simp

private lemma symmStableChar1_infDivMeasure_eq {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (s : ℝ≥0) :
    infDivMeasure (symmStableChar1 α s) =
      (TauCeti.Probability.stableMeasure α 0 s 0).map equivEuc1.symm := by
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0)
    ⟨hα.1, hα.2.le⟩ (by norm_num) s 0
  let _ : IsProbabilityMeasure
      ((TauCeti.Probability.stableMeasure α 0 s 0).map equivEuc1.symm) :=
    (Measure.isProbabilityMeasure_map_iff equivEuc1.symm.continuous.aemeasurable).mpr inferInstance
  refine (infDivMeasure_eq_of_charFun fun u ↦ ?_).symm
  have hcf_lhs :
      charFun ((TauCeti.Probability.stableMeasure α 0 s 0).map equivEuc1.symm) u =
        Complex.exp (-((|((s : ℝ) * u 0)| ^ α : ℝ) : ℂ)) := by
    rw [charFun_apply, integral_map equivEuc1.symm.continuous.aemeasurable (by fun_prop)]
    have hinner : (fun y : ℝ ↦ Complex.exp (↑⟪equivEuc1.symm y, u⟫ * Complex.I)) =
        fun y : ℝ ↦ Complex.exp (↑⟪y, u 0⟫ * Complex.I) := by
      ext y; simp [real_inner_comm, inner_equivEuc1_symm, mul_comm]
    rw [hinner, ← charFun_apply, TauCeti.Probability.charFun_stableMeasure (β := 0)
      ⟨hα.1, hα.2.le⟩ (by norm_num) s 0 (u 0), stableCharacteristicExponent_symm hα]
    simp
  let ν := TauCeti.Probability.stableLevyMeasure α 0
  let d : ℝ → ℝ := fun y ↦ (if |y| ≤ 1 then y else 0) - Real.sin y
  have hd_meas : Measurable d :=
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).sub Real.continuous_sin.measurable
  have hd_int : Integrable d ν := by
    have hball : IntegrableOn d (Metric.ball 0 1) ν := by
      refine (TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 0 1).mono'
        hd_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ ?_)
      have hy1 : |y| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      dsimp only [d]; rw [ite_eq_left_iff.mpr fun h ↦ (h hy1.le).elim, Real.norm_eq_abs]
      have hcub : |y| ^ 3 ≤ |y| ^ 2 := by
        calc |y| ^ 3 = |y| ^ 2 * |y| := by ring
          _ ≤ |y| ^ 2 * 1 := mul_le_mul_of_nonneg_left hy1.le (sq_nonneg _)
          _ = |y| ^ 2 := mul_one _
      calc |y - Real.sin y| ≤ |y| ^ 3 / 6 := Real.abs_sub_sin_le y
        _ ≤ |y| ^ 2 := by nlinarith only [hcub, pow_nonneg (abs_nonneg y) 3]
        _ = y ^ 2 := sq_abs y
    let _ := isFiniteMeasure_stableLevyMeasure_compl_ball α
    have hcompl : IntegrableOn d (Metric.ball 0 1)ᶜ ν := by
      refine (integrable_const (2 : ℝ)).mono' hd_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [d]; split_ifs with hy
      · exact (abs_sub _ _).trans (by linarith only [hy, Real.abs_sin_le_one y])
      · rw [zero_sub, abs_neg]; exact (Real.abs_sin_le_one y).trans (by norm_num)
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
    exact hball.union hcompl
  have hd_zero : ∫ y, d y ∂ν = 0 := by
    have hneg_eq : ∫ y, d y ∂ν = -∫ y, d y ∂ν := by
      calc ∫ y, d y ∂ν = ∫ y, d y ∂(ν.map fun x ↦ -x) := by
            have hm := TauCeti.Probability.map_neg_stableLevyMeasure α 0
            rw [neg_zero] at hm; rw [hm]
        _ = ∫ y, d (-y) ∂ν := integral_map measurable_neg.aemeasurable hd_meas.aestronglyMeasurable
        _ = ∫ y, -d y ∂ν := integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only [d]; rw [abs_neg, Real.sin_neg]; split_ifs <;> ring)
        _ = -∫ y, d y ∂ν := integral_neg _
    linarith only [hneg_eq]
  have hsplit_eq : (fun y : ℝ ↦
      Complex.exp (Complex.I * (⟪u, equivEuc1.symm y⟫ : ℂ)) - 1 -
        Complex.I * (⟪u, equivEuc1.symm y⟫ : ℂ) *
          (if ‖equivEuc1.symm y‖ ≤ 1 then (1 : ℂ) else 0)) =
      fun y : ℝ ↦
        (Complex.exp ((u 0 * y : ℝ) * Complex.I) - 1 - (u 0 * Real.sin y : ℝ) * Complex.I) -
          ((u 0 * d y : ℝ) : ℂ) * Complex.I := by
    ext y
    rw [inner_equivEuc1_symm, norm_equivEuc1_symm, mul_comm Complex.I (↑(u 0 * y))]; dsimp only [d]
    split_ifs <;> simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_zero] <;> ring
  have hker_int : Integrable (fun z : Euc1 ↦
      Complex.exp (Complex.I * (⟪u, z⟫ : ℂ)) - 1 -
        Complex.I * (⟪u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0))
      (ν.map equivEuc1.symm) := by
    have hinner_m : Measurable (fun z : Euc1 ↦ Complex.I * (⟪u, z⟫ : ℂ)) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (continuous_const.inner continuous_id).measurable)
    have hker_m : Measurable (fun z : Euc1 ↦
        Complex.exp (Complex.I * (⟪u, z⟫ : ℂ)) - 1 -
          Complex.I * (⟪u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0)) :=
      ((Complex.continuous_exp.measurable.comp hinner_m).sub measurable_const).sub
        (hinner_m.mul (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
          measurable_const measurable_const))
    refine (integrable_map_measure hker_m.aestronglyMeasurable
      equivEuc1.symm.continuous.aemeasurable).mpr ?_
    have hbase := TauCeti.Probability.integrable_exp_sub_one_sub_sin_stableLevyMeasure α 0 (u 0)
    exact (hbase.sub ((hd_int.const_mul (u 0)).ofReal.mul_const Complex.I)).congr
      (ae_of_all _ fun y ↦ (congrFun hsplit_eq y).symm)
  have hinf : infDivExponent (symmStableChar1 α s) u = -((|((s : ℝ) * u 0)| ^ α : ℝ) : ℂ) := by
    rw [infDivExponent_def]
    change Complex.I * (⟪u, (0 : Euc1)⟫ : ℂ) -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ (0 : Matrix _ _ ℝ).mulVec u.ofLp : ℝ) : ℂ) +
        ∫ z, (Complex.exp (Complex.I * (⟪u, z⟫ : ℂ)) - 1 -
          Complex.I * (⟪u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0))
          ∂(symmStableLevy1 α s) = _
    have hsub_int : ∫ y : ℝ,
        (Complex.exp ((u 0 * y : ℝ) * Complex.I) - 1 - (u 0 * Real.sin y : ℝ) * Complex.I) -
          ((u 0 * d y : ℝ) : ℂ) * Complex.I ∂ν =
        (∫ y : ℝ, Complex.exp ((u 0 * y : ℝ) * Complex.I) - 1 -
          (u 0 * Real.sin y : ℝ) * Complex.I ∂ν) -
        ∫ y : ℝ, ((u 0 * d y : ℝ) : ℂ) * Complex.I ∂ν :=
      integral_sub (TauCeti.Probability.integrable_exp_sub_one_sub_sin_stableLevyMeasure α 0 (u 0))
        ((hd_int.const_mul (u 0)).ofReal.mul_const Complex.I)
    rw [inner_zero_right, Complex.ofReal_zero, mul_zero, Matrix.zero_mulVec, dotProduct_zero,
      Complex.ofReal_zero, mul_zero, sub_zero, zero_add, symmStableLevy1,
      integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg (NNReal.coe_nonneg s) α),
      integral_map equivEuc1.symm.continuous.aemeasurable hker_int.aestronglyMeasurable,
      hsplit_eq, hsub_int, TauCeti.Probability.integral_exp_sub_one_sub_sin_stableLevyMeasure
        (β := 0) hα (by norm_num) (u 0),
      integral_mul_const, integral_complex_ofReal, integral_const_mul, hd_zero, mul_zero,
      Complex.ofReal_zero, zero_mul, sub_zero, stableCharacteristicExponent_symm hα,
      Complex.real_smul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg s),
      Real.mul_rpow (NNReal.coe_nonneg s) (abs_nonneg _)]
    simp only [Complex.ofReal_mul]; ring
  rw [hcf_lhs, hinf]

private lemma measureReal_symm_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_symm : μ.map Neg.neg = μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Set.Ioi t) = (1 / 2 : ℝ) * μ.real {y : ℝ | t < |y|} := by
  have hneg : μ.real (Set.Iio (-t)) = μ.real (Set.Ioi t) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi t = Set.Iio (-t) := by ext y; simp
    conv_rhs => rw [← hμ_symm]
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi, hpre]
  have hset : {y : ℝ | t < |y|} = Set.Ioi t ∪ Set.Iio (-t) := by ext y; simp [lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi t) (Set.Iio (-t)) := by
    rw [Set.disjoint_left]; intro y hy1 hy2
    linarith only [Set.mem_Ioi.mp hy1, Set.mem_Iio.mp hy2, ht]
  rw [hset, measureReal_union hdisj measurableSet_Iio, hneg]; ring

private lemma measureReal_symm_Iic_neg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_symm : μ.map Neg.neg = μ) {t : ℝ} (ht : 0 < t) :
    μ.real (Set.Iic (-t)) = (1 / 2 : ℝ) * μ.real {y : ℝ | t ≤ |y|} := by
  have hneg : μ.real (Set.Iic (-t)) = μ.real (Set.Ici t) := by
    have hpre : Neg.neg ⁻¹' Set.Ici t = Set.Iic (-t) := by ext y; simp
    conv_rhs => rw [← hμ_symm]
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, hpre]
  have hset : {y : ℝ | t ≤ |y|} = Set.Ici t ∪ Set.Iic (-t) := by ext y; simp [le_abs, le_neg]
  have hdisj : Disjoint (Set.Ici t) (Set.Iic (-t)) := by
    rw [Set.disjoint_left]; intro y hy1 hy2
    linarith only [Set.mem_Ici.mp hy1, Set.mem_Iic.mp hy2, ht]
  rw [hset, measureReal_union hdisj measurableSet_Iic, ← hneg]; ring

private lemma log_nat_ge_one_of_three_le {m : ℕ} (hm : 3 ≤ m) : 1 ≤ Real.log m := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact (Real.le_log_iff_exp_le (by linarith only [hm3])).mpr
    (Real.exp_one_lt_d9.trans (by linarith only [hm3])).le

private lemma scale_pos_of_three_le (α : ℝ) {m : ℕ} (hm : 3 ≤ m) :
    0 < ((m : ℝ) * Real.log m) ^ (1 / α) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.rpow_pos_of_pos
    (mul_pos (by linarith only [hm3]) (Real.log_pos (by linarith only [hm3]))) _

private lemma scale_rpow_eq {α : ℝ} (hα : α ≠ 0) {m : ℕ} (hm : 3 ≤ m) :
    (((m : ℝ) * Real.log m) ^ (1 / α)) ^ α = (m : ℝ) * Real.log m := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) * Real.log m :=
    mul_pos (by linarith only [hm3]) (Real.log_pos (by linarith only [hm3]))
  rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hα, Real.rpow_one]

private lemma tendsto_log_scale_div_log {α : ℝ} (hα : 0 < α) :
    Tendsto (fun m : ℕ ↦ Real.log (((m : ℝ) * Real.log m) ^ (1 / α)) / Real.log m)
      atTop (𝓝 (1 / α)) := by
  have hlog_nat : Tendsto (fun m : ℕ ↦ Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun m : ℕ ↦ Real.log (Real.log m) / Real.log m) atTop (𝓝 0) := by
    have ho := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    simpa [Function.comp_def, Real.rpow_one] using ho.comp hlog_nat
  have hlim : Tendsto (fun m : ℕ ↦ (1 / α) * (1 + Real.log (Real.log m) / Real.log m))
      atTop (𝓝 (1 / α)) := by
    simpa using
      (tendsto_const_nhds (x := 1 / α)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hlog_div)
  refine hlim.congr' ((eventually_ge_atTop (3 : ℕ)).mono fun m hm ↦ ?_)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith only [hm3]
  have hlogm_ge1 : 1 ≤ Real.log m := log_nat_ge_one_of_three_le hm
  have hlogm_ne : Real.log m ≠ 0 := by linarith only [hlogm_ge1]
  dsimp only
  rw [Real.log_rpow (mul_pos hm_pos (by linarith only [hlogm_ge1])),
    Real.log_mul hm_pos.ne' hlogm_ne]
  field_simp [hlogm_ne]

private lemma tendsto_scale_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) * Real.log m) ^ (1 / α)) atTop atTop :=
  (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma tendsto_mul_tail_lt_abs {μ : Measure ℝ} {α c : ℝ} (hα : 0 < α)
    (htail : Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * μ.real {y : ℝ | r < |y|})
      atTop (𝓝 (α * c))) {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun m : ℕ ↦ (m : ℝ) * μ.real {y : ℝ | x * ((m : ℝ) * Real.log m) ^ (1 / α) < |y|})
      atTop (𝓝 (c * x ^ (-α))) := by
  let a : ℕ → ℝ := fun m ↦ ((m : ℝ) * Real.log m) ^ (1 / α)
  let r : ℕ → ℝ := fun m ↦ x * a m
  have ha_lim : Tendsto a atTop atTop := tendsto_scale_atTop hα
  have hr_lim : Tendsto r atTop atTop := ha_lim.const_mul_atTop hx
  have hlog_r : Tendsto (fun m : ℕ ↦ Real.log (r m) / Real.log m) atTop (𝓝 (1 / α)) := by
    have hlogx : Tendsto (fun m : ℕ ↦ Real.log x / Real.log m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum := hlogx.add (tendsto_log_scale_div_log hα)
    rw [zero_add] at hsum
    refine hsum.congr' ((eventually_ge_atTop (3 : ℕ)).mono fun m hm ↦ ?_)
    have ha_pos : 0 < a m := scale_pos_of_three_le α hm
    dsimp only [r]; rw [Real.log_mul hx.ne' ha_pos.ne', add_div]
  have hlim : Tendsto (fun m : ℕ ↦
      x ^ (-α) * (Real.log (r m) / Real.log m) *
        ((r m ^ α / Real.log (r m)) * μ.real {y : ℝ | r m < |y|}))
      atTop (𝓝 (x ^ (-α) * (1 / α) * (α * c))) :=
    (tendsto_const_nhds.mul hlog_r).mul (htail.comp hr_lim)
  rw [show x ^ (-α) * (1 / α) * (α * c) = c * x ^ (-α) by field_simp [hα.ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ), hr_lim.eventually (eventually_gt_atTop (1 : ℝ))]
    with m hm hr1
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith only [hm3])
  have ha_pos : 0 < a m := scale_pos_of_three_le α hm
  have hrpow_r : r m ^ α = x ^ α * ((m : ℝ) * Real.log m) := by
    dsimp only [r]; rw [Real.mul_rpow hx.le ha_pos.le, scale_rpow_eq hα.ne' hm]
  have hcoef : x ^ (-α) * (Real.log (r m) / Real.log m) * (r m ^ α / Real.log (r m)) = m := by
    rw [hrpow_r, Real.rpow_neg hx.le]
    field_simp [hlogm_pos.ne', (Real.log_pos hr1).ne', (Real.rpow_pos_of_pos hx α).ne']
  calc x ^ (-α) * (Real.log (r m) / Real.log m) *
        ((r m ^ α / Real.log (r m)) * μ.real {y : ℝ | r m < |y|})
      = (x ^ (-α) * (Real.log (r m) / Real.log m) * (r m ^ α / Real.log (r m))) *
          μ.real {y : ℝ | r m < |y|} := by ring
    _ = (m : ℝ) * μ.real {y : ℝ | r m < |y|} := by rw [hcoef]

private lemma tendsto_mul_tail_le_abs {μ : Measure ℝ} [IsFiniteMeasure μ] {α c : ℝ} (hα : 0 < α)
    (htail : Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * μ.real {y : ℝ | r < |y|})
      atTop (𝓝 (α * c))) {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun m : ℕ ↦ (m : ℝ) * μ.real {y : ℝ | x * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y|})
      atTop (𝓝 (c * x ^ (-α))) := by
  have hc_nn : 0 ≤ c := by
    have hmul : 0 ≤ α * c := ge_of_tendsto htail <|
      (eventually_gt_atTop (1 : ℝ)).mono fun r hr ↦
        mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith only [hr]) α)
          (Real.log_pos hr).le) measureReal_nonneg
    exact nonneg_of_mul_nonneg_right hmul hα
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun θ : ℝ ↦ θ ^ (-α) * (c * x ^ (-α))) 1 :=
    (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul continuousAt_const
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhds_nhds.mp hcont (ε / 2) (half_pos hε)
  let θ : ℝ := max (1 / 2) (1 - δ / 2)
  have hθ_lt : θ < 1 := max_lt (by norm_num) (by linarith only [hδ])
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ_dist : dist θ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hθ_lt), neg_sub]
    have hle : 1 - δ / 2 ≤ θ := le_max_right _ _
    linarith only [hle, hδ]
  have hθ_up : θ ^ (-α) * (c * x ^ (-α)) < c * x ^ (-α) + ε / 2 := by
    have hd := hδ_ball hθ_dist
    dsimp only at hd
    rw [Real.one_rpow, one_mul, Real.dist_eq, abs_lt] at hd
    linarith only [hd.2]
  have hlo := tendsto_mul_tail_lt_abs hα htail hx
  have hhi := tendsto_mul_tail_lt_abs hα htail (mul_pos hθ_pos hx)
  rw [Real.mul_rpow hθ_pos.le hx.le, ← mul_assoc, mul_comm c (θ ^ (-α)), mul_assoc] at hhi
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hlo.eventually (eventually_gt_nhds (by linarith only [hε] :
      c * x ^ (-α) - ε < c * x ^ (-α))),
    hhi.eventually (eventually_lt_nhds (by linarith only [hθ_up, hε] :
      θ ^ (-α) * (c * x ^ (-α)) < c * x ^ (-α) + ε))]
    with m hm hm_lo hm_hi
  have ha_pos : 0 < ((m : ℝ) * Real.log m) ^ (1 / α) := scale_pos_of_three_le α hm
  have hle_lt : (m : ℝ) * μ.real {y : ℝ | x * ((m : ℝ) * Real.log m) ^ (1 / α) < |y|} ≤
      (m : ℝ) * μ.real {y : ℝ | x * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y|} :=
    mul_le_mul_of_nonneg_left
      (measureReal_mono fun y (hy : _ < |y|) ↦ show _ ≤ |y| from hy.le) (by positivity)
  have hge_lt : (m : ℝ) * μ.real {y : ℝ | x * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y|} ≤
      (m : ℝ) * μ.real {y : ℝ | (θ * x) * ((m : ℝ) * Real.log m) ^ (1 / α) < |y|} := by
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun y hy ↦ ?_) (by positivity)
    exact (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left hx hθ_lt) ha_pos).trans_le hy
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hm_lo, hle_lt], by linarith only [hm_hi, hge_lt]⟩

/-! ### 2. Triangular Array Conditions: Vague Convergence, Covariance, and Drift -/

private lemma nullSingletonClass_restrict_equivEuc1 (α : ℝ) (s : ℝ≥0) (r : ℝ) :
    NullSingletonClass
      ((((symmStableChar1 α s).levyMeasure).restrict {x : Euc1 | r ≤ ‖x‖}).map equivEuc1) := by
  refine ⟨fun y ↦ ?_⟩
  change (((symmStableLevy1 α s).restrict {x : Euc1 | r ≤ ‖x‖}).map equivEuc1) {y} = 0
  rw [Measure.map_apply equivEuc1.continuous.measurable (measurableSet_singleton y),
    Measure.restrict_apply (equivEuc1.continuous.measurable (measurableSet_singleton y)),
    symmStableLevy1, smul_apply,
    Measure.map_apply equivEuc1.symm.continuous.measurable
      ((equivEuc1.continuous.measurable (measurableSet_singleton y)).inter
        (isClosed_le continuous_const continuous_norm).measurableSet)]
  have hpre : equivEuc1.symm ⁻¹' (equivEuc1 ⁻¹' {y} ∩ {x : Euc1 | r ≤ ‖x‖}) ⊆ {y} := fun t ht ↦ by
    simpa [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff] using ht.1
  rw [measure_mono_null hpre (measure_singleton y), smul_zero]

private lemma stableLevyMeasure_symm_Ioi_eq {α r : ℝ} (hα : α ∈ Set.Ioo 0 2) (hr : 0 < r) :
    (TauCeti.Probability.stableLevyMeasure α 0).real (Set.Ioi r) =
      TauCeti.Probability.stableTailConstant α * r ^ (-α) := by
  have h1 := TauCeti.Probability.rpow_mul_toReal_stableLevyMeasure_Ioi (β := 0) hα (by norm_num) hr
  simp only [add_zero, mul_one] at h1
  rw [measureReal_def, ← h1, Real.rpow_neg hr.le]
  field_simp [(Real.rpow_pos_of_pos hr α).ne']

private lemma stableLevyMeasure_symm_Iio_eq {α r : ℝ} (hα : α ∈ Set.Ioo 0 2) (hr : 0 < r) :
    (TauCeti.Probability.stableLevyMeasure α 0).real (Set.Iio (-r)) =
      TauCeti.Probability.stableTailConstant α * r ^ (-α) := by
  have h2 := TauCeti.Probability.rpow_mul_toReal_stableLevyMeasure_Iio (β := 0) hα (by norm_num) hr
  simp only [sub_zero, mul_one] at h2
  rw [measureReal_def, ← h2, Real.rpow_neg hr.le]
  field_simp [(Real.rpow_pos_of_pos hr α).ne']

private lemma stableLevyMeasure_symm_Iic_eq (α x : ℝ) :
    (TauCeti.Probability.stableLevyMeasure α 0).real (Set.Iic x) =
      (TauCeti.Probability.stableLevyMeasure α 0).real (Set.Iio x) := by
  refine measureReal_congr (ae_iff.mpr ?_)
  have hsub : {y : ℝ | ¬(y ∈ Set.Iic x ↔ y ∈ Set.Iio x)} ⊆ {x} := fun y hy ↦ by
    by_contra hne; exact hy ⟨fun h ↦ lt_of_le_of_ne h hne, fun h ↦ h.le⟩
  exact measure_mono_null hsub (measure_singleton x)

private lemma stableLevyMeasure_symm_abs_ge_ne_top {α r : ℝ} (hr : 0 < r) :
    (TauCeti.Probability.stableLevyMeasure α 0) {y : ℝ | r ≤ |y|} ≠ ⊤ :=
  ne_top_of_le_ne_top (TauCeti.Probability.stableLevyMeasure_abs_gt_ne_top (half_pos hr))
    (measure_mono fun _ hy ↦ lt_of_lt_of_le (half_lt_self hr) hy)

private lemma symmStableLevy1_real_abs_ge {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (s : ℝ≥0)
    {r : ℝ} (hr : 0 < r) :
    (symmStableLevy1 α s).real {x : Euc1 | r ≤ ‖x‖} =
      twoSidedStableTailConst α * (s : ℝ) ^ α * r ^ (-α) := by
  let S : Set Euc1 := {x : Euc1 | r ≤ ‖x‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  rw [show {x : Euc1 | r ≤ ‖x‖} = S from rfl, symmStableLevy1, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (NNReal.coe_nonneg s) α),
    map_measureReal_apply equivEuc1.symm.continuous.measurable hS_meas]
  have hpre : equivEuc1.symm ⁻¹' S = {y : ℝ | r ≤ |y|} := by ext y; simp [S, norm_equivEuc1_symm]
  have hcongr : ({y : ℝ | r ≤ |y|} : Set ℝ) =ᵐ[TauCeti.Probability.stableLevyMeasure α 0]
      (Set.Iio (-r) ∪ Set.Ioi r) := by
    refine ae_iff.mpr ?_
    have hsub : {y : ℝ | ¬(y ∈ {z : ℝ | r ≤ |z|} ↔ y ∈ Set.Iio (-r) ∪ Set.Ioi r)} ⊆
        {r, -r} := fun y hy ↦ by
      by_cases hm1 : y ∈ Set.Iio (-r) ∪ Set.Ioi r
      · have hm2 : y ∈ {z : ℝ | r ≤ |z|} := by
          rcases hm1 with h | h
          · exact le_trans (by linarith only [Set.mem_Iio.mp h]) (neg_le_abs y)
          · exact (Set.mem_Ioi.mp h).le.trans (le_abs_self y)
        exact False.elim (hy ⟨fun _ ↦ hm1, fun _ ↦ hm2⟩)
      · have hm2 : y ∈ {z : ℝ | r ≤ |z|} := by
          by_contra hm2; exact hy ⟨fun h ↦ (hm2 h).elim, fun h ↦ (hm1 h).elim⟩
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hm1
        rcases le_abs.mp (Set.mem_ofPred_eq.mp hm2) with h | h
        · exact Or.inl (le_antisymm hm1.2 h)
        · exact Or.inr (le_antisymm (le_neg.mp h) hm1.1)
    exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))
  have hdisj : Disjoint (Set.Iio (-r)) (Set.Ioi r) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith only [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2, hr]
  have hfin := stableLevyMeasure_symm_abs_ge_ne_top (α := α) hr
  have hne1 : (TauCeti.Probability.stableLevyMeasure α 0) (Set.Iio (-r)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun y (hy : y < -r) ↦
      le_trans (by linarith only [hy]) (neg_le_abs y))
  have hne2 : (TauCeti.Probability.stableLevyMeasure α 0) (Set.Ioi r) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun y (hy : r < y) ↦ hy.le.trans (le_abs_self y))
  rw [hpre, measureReal_congr hcongr, measureReal_union hdisj measurableSet_Ioi hne1 hne2,
    stableLevyMeasure_symm_Iio_eq hα hr, stableLevyMeasure_symm_Ioi_eq hα hr,
    twoSidedStableTailConst_def]
  ring

private lemma rescaled_measureReal_abs_ge (μ : Measure ℝ) {α r : ℝ} {m : ℕ} (hm : 3 ≤ m) :
    ((m : ℝ≥0∞) • μ.map (fun y : ℝ ↦
        equivEuc1.symm (((m : ℝ) * Real.log m) ^ (-(1 / α)) * y))).real {x : Euc1 | r ≤ ‖x‖} =
      (m : ℝ) * μ.real {y : ℝ | r * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y|} := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ha_pos : 0 < ((m : ℝ) * Real.log m) ^ (1 / α) := scale_pos_of_three_le α hm
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_natCast,
    map_measureReal_apply_of_aemeasurable (by fun_prop)
      (isClosed_le continuous_const continuous_norm).measurableSet]
  congr 2; ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_equivEuc1_symm,
    Real.rpow_neg (mul_pos (by linarith only [hm3]) (Real.log_pos (by linarith only [hm3]))).le,
    inv_mul_eq_div, abs_div, abs_of_pos ha_pos]
  exact le_div_iff₀ ha_pos

private lemma tendstoVague_symm_log_scale {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_symm : μ.map Neg.neg = μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (s : ℝ≥0)
    (htail : Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * μ.real {y : ℝ | r < |y|})
      atTop (𝓝 (α * twoSidedStableTailConst α * (s : ℝ) ^ α))) :
    let μs : ℕ → Measure Euc1 := fun m ↦
      μ.map (fun y : ℝ ↦ equivEuc1.symm (((m : ℝ) * Real.log m) ^ (-(1 / α)) * y))
    TendstoVagueAwayFromZero (fun m ↦ (m : ℝ≥0∞) • μs m) (symmStableChar1 α s).levyMeasure := by
  intro μs; rw [tendstoVagueAwayFromZero_iff]; intro f ⟨ε, hε, hf⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let S : Set Euc1 := {x : Euc1 | r ≤ ‖x‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hf_int : ∀ (ρ : Measure Euc1), ∫ x, f x ∂(ρ.restrict S) = ∫ x, f x ∂ρ := fun ρ ↦ by
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ S <;> [rw [Set.indicator_of_mem hx];
      rw [Set.indicator_of_notMem hx, hf x ((not_le.mp hx).trans (half_lt_self hε))]]
  let ρm : ℕ → Measure Euc1 := fun m ↦ ((m : ℝ≥0∞) • μs m).restrict S
  let ν₀ : Measure Euc1 := (symmStableChar1 α s).levyMeasure.restrict S
  have hρm_fin : ∀ m, IsFiniteMeasure (ρm m) := fun m ↦ by
    let _ : IsProbabilityMeasure (μs m) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    let _ : IsFiniteMeasure ((m : ℝ≥0∞) • μs m) := ⟨by simp⟩
    infer_instance
  let _ : IsFiniteMeasure ν₀ :=
    (symmStableChar1 α s).isLevyMeasure.isFiniteMeasure_restrict_norm_ge hr
  have htail' : Tendsto (fun t : ℝ ↦ (t ^ α / Real.log t) * μ.real {y : ℝ | t < |y|})
      atTop (𝓝 (α * (twoSidedStableTailConst α * (s : ℝ) ^ α))) := by
    simpa [mul_assoc] using htail
  have hν_univ_eq : ν₀.real Set.univ = twoSidedStableTailConst α * (s : ℝ) ^ α * r ^ (-α) := by
    rw [measureReal_restrict_apply_univ]; exact symmStableLevy1_real_abs_ge hα s hr
  have hmass_lim : Tendsto (fun m : ℕ ↦ (ρm m).real Set.univ) atTop (𝓝 (ν₀.real Set.univ)) := by
    rw [hν_univ_eq]
    refine (tendsto_mul_tail_le_abs hα.1 htail' hr).congr'
      ((eventually_ge_atTop (3 : ℕ)).mono fun m hm ↦ ?_)
    dsimp only; rw [measureReal_restrict_apply_univ]; exact (rescaled_measureReal_abs_ge μ hm).symm
  rw [← hf_int (symmStableChar1 α s).levyMeasure,
    show (fun m : ℕ ↦ ∫ x, f x ∂((m : ℝ≥0∞) • μs m)) = fun m ↦ ∫ x, f x ∂ρm m from
      funext fun m ↦ (hf_int _).symm]
  rcases eq_zero_or_pos s with rfl | hs_pos
  · have hν₀_zero : ν₀ = 0 := by
      dsimp only [ν₀, symmStableChar1, symmStableLevy1]
      rw [NNReal.coe_zero, Real.zero_rpow hα.1.ne', ENNReal.ofReal_zero, zero_smul,
        Measure.restrict_zero]
    have hmass_zero : Tendsto (fun m : ℕ ↦ (ρm m).real Set.univ) atTop (𝓝 0) := by
      simpa [hν₀_zero] using hmass_lim
    change Tendsto (fun m ↦ ∫ x, f x ∂ρm m) atTop (𝓝 (∫ x, f x ∂ν₀))
    rw [hν₀_zero, integral_zero_measure]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (norm_integral_le_integral_norm _).trans ((integral_mono (f.integrable _).norm
        (integrable_const _) fun x ↦ f.norm_coe_le_norm x).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm])))
      (by simpa using hmass_zero.const_mul ‖f‖))
  have hν_pos : 0 < ν₀.real Set.univ := by
    rw [hν_univ_eq]
    exact mul_pos (mul_pos (twoSidedStableTailConst_pos hα) (Real.rpow_pos_of_pos hs_pos α))
      (Real.rpow_pos_of_pos hr (-α))
  let φm : ℕ → FiniteMeasure ℝ := fun m ↦ ⟨(ρm m).map equivEuc1, inferInstance⟩
  let ψ : FiniteMeasure ℝ := ⟨ν₀.map equivEuc1, inferInstance⟩
  let _ : NullSingletonClass (ψ : Measure ℝ) := nullSingletonClass_restrict_equivEuc1 α s r
  have hψ_mass_pos : 0 < (ψ : Measure ℝ).real Set.univ := by
    change 0 < (ν₀.map equivEuc1).real Set.univ
    rw [map_measureReal_apply equivEuc1.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hν_pos
  have hψ_ne : ψ ≠ 0 := ψ.mass_ne_zero_iff.mp <| NNReal.coe_ne_zero.mp <| by
    rw [← ENNReal.coe_toReal, ψ.ennreal_mass, ← measureReal_def]; exact hψ_mass_pos.ne'
  let _ : NullSingletonClass ((ψ.normalize : ProbabilityMeasure ℝ) : Measure ℝ) := ⟨fun x ↦ by
    rw [ψ.toMeasure_normalize_eq_of_ne_zero hψ_ne, smul_apply, measure_singleton x, smul_zero]⟩
  have hφ_mass : Tendsto (fun m : ℕ ↦ (φm m).mass) atTop (𝓝 ψ.mass) := by
    rw [← NNReal.tendsto_coe]
    have hmass_eq : ∀ (F : FiniteMeasure ℝ) (ρ : Measure Euc1),
        (F : Measure ℝ) = ρ.map equivEuc1 → ρ.real Set.univ = (F.mass : ℝ) := fun F ρ hF ↦ by
      rw [← ENNReal.coe_toReal, F.ennreal_mass, ← measureReal_def, hF,
        map_measureReal_apply equivEuc1.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [hmass_eq ψ ν₀ rfl] at hmass_lim
    exact hmass_lim.congr fun m ↦ hmass_eq (φm m) (ρm m) rfl
  have hcdf_lim : ∀ x : ℝ,
      Tendsto (fun m : ℕ ↦ cdf ((φm m).normalize : Measure ℝ) x) atTop
        (𝓝 (cdf (ψ.normalize : Measure ℝ) x)) := by
    intro x
    have hφ_event_pos : ∀ᶠ m in atTop, 0 < ((φm m : Measure ℝ).real Set.univ) :=
      hφ_mass.eventually (Ioi_mem_nhds (by
        rw [measureReal_def, ← ψ.ennreal_mass, ENNReal.coe_toReal] at hψ_mass_pos
        exact NNReal.coe_pos.mp hψ_mass_pos))
    have hratio_eq : ∀ (F : FiniteMeasure ℝ) (_ : 0 < (F : Measure ℝ).real Set.univ),
        cdf (F.normalize : Measure ℝ) x =
          (F : Measure ℝ).real (Set.Iic x) / (F : Measure ℝ).real Set.univ := fun F hF ↦ by
      have hF_mass : (F.mass : ℝ) = (F : Measure ℝ).real Set.univ := by
        rw [measureReal_def, ← F.ennreal_mass, ENNReal.coe_toReal]
      have hF_ne : F ≠ 0 := F.mass_ne_zero_iff.mp (by
        rw [← hF_mass] at hF; exact (NNReal.coe_pos.mp hF).ne')
      rw [cdf_eq_real, F.toMeasure_normalize_eq_of_ne_zero hF_ne, measureReal_nnreal_smul_apply,
        NNReal.coe_inv, hF_mass, inv_mul_eq_div]
    have hφ_Iic_lim : Tendsto (fun m : ℕ ↦ (φm m : Measure ℝ).real (Set.Iic x)) atTop
        (𝓝 ((ψ : Measure ℝ).real (Set.Iic x))) := by
      have hφ_eq_fun (m : ℕ) (hm : 3 ≤ m) :
          (φm m : Measure ℝ).real (Set.Iic x) =
            (m : ℝ) * μ.real {y : ℝ |
              r * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y| ∧
                y ≤ x * ((m : ℝ) * Real.log m) ^ (1 / α)} := by
        have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
        have ha_pos : 0 < ((m : ℝ) * Real.log m) ^ (1 / α) := scale_pos_of_three_le α hm
        change ((ρm m).map equivEuc1).real (Set.Iic x) = _
        rw [map_measureReal_apply equivEuc1.continuous.measurable measurableSet_Iic,
          measureReal_restrict_apply (equivEuc1.continuous.measurable measurableSet_Iic),
          measureReal_ennreal_smul_apply, ENNReal.toReal_natCast]
        congr 1; dsimp only [μs]
        rw [map_measureReal_apply_of_aemeasurable (by fun_prop)
          ((equivEuc1.continuous.measurable measurableSet_Iic).inter hS_meas)]
        congr 1; ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Iic, S, Set.mem_ofPred_eq,
          equivEuc1_apply, norm_equivEuc1]
        change ((m : ℝ) * Real.log m) ^ (-(1 / α)) * y ≤ x ∧
            r ≤ |((m : ℝ) * Real.log m) ^ (-(1 / α)) * y| ↔
            r * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y| ∧
            y ≤ x * ((m : ℝ) * Real.log m) ^ (1 / α)
        rw [Real.rpow_neg (mul_pos (by linarith only [hm3])
            (Real.log_pos (by linarith only [hm3]))).le,
          inv_mul_eq_div, abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos, le_div_iff₀ ha_pos,
          and_comm]
      have hψ_eq : (ψ : Measure ℝ).real (Set.Iic x) =
          (s : ℝ) ^ α * (TauCeti.Probability.stableLevyMeasure α 0).real
            (Set.Iic x ∩ {y : ℝ | r ≤ |y|}) := by
        change (ν₀.map equivEuc1).real (Set.Iic x) = _
        rw [map_measureReal_apply equivEuc1.continuous.measurable measurableSet_Iic,
          measureReal_restrict_apply (equivEuc1.continuous.measurable measurableSet_Iic)]
        change (symmStableLevy1 α s).real (equivEuc1 ⁻¹' Set.Iic x ∩ S) = _
        rw [symmStableLevy1, measureReal_ennreal_smul_apply,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (NNReal.coe_nonneg s) α),
          map_measureReal_apply equivEuc1.symm.continuous.measurable
            ((equivEuc1.continuous.measurable measurableSet_Iic).inter hS_meas)]
        congr 2; ext y; simp [S, norm_equivEuc1_symm]
      rcases lt_or_ge x (-r) with hx_neg | hx_ge
      · have hxpos : 0 < -x := by linarith only [hr, hx_neg]
        have hψ_val : (ψ : Measure ℝ).real (Set.Iic x) =
            (1 / 2 : ℝ) * (twoSidedStableTailConst α * (s : ℝ) ^ α * (-x) ^ (-α)) := by
          rw [hψ_eq, show Set.Iic x ∩ {y : ℝ | r ≤ |y|} = Set.Iic x by
            ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq,
              and_iff_left_iff_imp]
            intro hy; exact le_trans (by linarith only [hx_neg, hy]) (neg_le_abs y)]
          have hneg_levy : (TauCeti.Probability.stableLevyMeasure α 0).real (Set.Iic x) =
              (TauCeti.Probability.stableLevyMeasure α 0).real (Set.Ioi (-x)) := by
            rw [stableLevyMeasure_symm_Iic_eq]
            have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (-x) = Set.Iio x := by ext y; simp
            have hm := TauCeti.Probability.map_neg_stableLevyMeasure α 0
            rw [neg_zero] at hm; conv_rhs => rw [← hm]
            rw [map_measureReal_apply measurable_neg measurableSet_Ioi, hpre]
          rw [hneg_levy, stableLevyMeasure_symm_Ioi_eq hα hxpos, twoSidedStableTailConst_def]; ring
        rw [hψ_val]
        refine ((tendsto_mul_tail_le_abs hα.1 htail' hxpos).const_mul (1 / 2 : ℝ)).congr'
          ((eventually_ge_atTop (3 : ℕ)).mono fun m hm ↦ ?_)
        dsimp only; rw [hφ_eq_fun m hm]
        have ha_pos : 0 < ((m : ℝ) * Real.log m) ^ (1 / α) := scale_pos_of_three_le α hm
        have hset : {y : ℝ | r * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y| ∧
            y ≤ x * ((m : ℝ) * Real.log m) ^ (1 / α)} =
            Set.Iic (-((-x) * ((m : ℝ) * Real.log m) ^ (1 / α))) := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_Iic, neg_mul, neg_neg,
            and_iff_right_iff_imp]
          intro hy
          exact (mul_le_mul_of_nonneg_right (by linarith only [hx_neg] : r ≤ -x) ha_pos.le).trans
            (by linarith only [hy, neg_le_abs y])
        rw [hset, measureReal_symm_Iic_neg hμ_symm (mul_pos hxpos ha_pos)]; ring
      · rcases lt_or_ge x r with hx_lt | hx_r
        · have hψ_val : (ψ : Measure ℝ).real (Set.Iic x) =
              (1 / 2 : ℝ) * (twoSidedStableTailConst α * (s : ℝ) ^ α * r ^ (-α)) := by
            rw [hψ_eq, show Set.Iic x ∩ {y : ℝ | r ≤ |y|} = Set.Iic (-r) by
              ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, le_abs]
              exact ⟨fun ⟨hy1, hy2⟩ ↦ by
                rcases hy2 with hy2 | hy2 <;> linarith only [hx_lt, hy1, hy2],
                fun hy ↦ ⟨by linarith only [hx_ge, hy], Or.inr (le_neg.mpr hy)⟩⟩]
            rw [stableLevyMeasure_symm_Iic_eq, stableLevyMeasure_symm_Iio_eq hα hr,
              twoSidedStableTailConst_def]; ring
          rw [hψ_val]
          refine ((tendsto_mul_tail_le_abs hα.1 htail' hr).const_mul (1 / 2 : ℝ)).congr'
            ((eventually_ge_atTop (3 : ℕ)).mono fun m hm ↦ ?_)
          dsimp only; rw [hφ_eq_fun m hm]
          have ha_pos : 0 < ((m : ℝ) * Real.log m) ^ (1 / α) := scale_pos_of_three_le α hm
          have hset : {y : ℝ | r * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y| ∧
              y ≤ x * ((m : ℝ) * Real.log m) ^ (1 / α)} =
              Set.Iic (-(r * ((m : ℝ) * Real.log m) ^ (1 / α))) := by
            ext y; simp only [Set.mem_ofPred_eq, Set.mem_Iic, le_abs]
            exact ⟨fun ⟨hy1, hy2⟩ ↦ by
              rcases hy1 with hy1 | hy1
              · exfalso; have hmul := mul_lt_mul_of_pos_right hx_lt ha_pos
                linarith only [hmul, hy1, hy2]
              · exact le_neg.mp hy1,
              fun hy ↦ ⟨Or.inr (le_neg.mpr hy),
                hy.trans (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right hx_ge ha_pos.le)⟩⟩
          rw [hset, measureReal_symm_Iic_neg hμ_symm (mul_pos hr ha_pos)]; ring
        · have hx_pos : 0 < x := hr.trans_le hx_r
          have hψ_val : (ψ : Measure ℝ).real (Set.Iic x) =
              ν₀.real Set.univ -
                (1 / 2 : ℝ) * (twoSidedStableTailConst α * (s : ℝ) ^ α * x ^ (-α)) := by
            have hset_diff : Set.Iic x ∩ {y : ℝ | r ≤ |y|} = {y : ℝ | r ≤ |y|} \ Set.Ioi x := by
              ext y; simp [and_comm]
            have hsub_oi : Set.Ioi x ⊆ {y : ℝ | r ≤ |y|} := fun y hy ↦
              hx_r.trans (le_trans hy.le (le_abs_self y))
            rw [hψ_eq, hset_diff,
              measureReal_sdiff hsub_oi measurableSet_Ioi (stableLevyMeasure_symm_abs_ge_ne_top hr),
              mul_sub]
            have hν_eq : ν₀.real Set.univ = (s : ℝ) ^ α *
                (TauCeti.Probability.stableLevyMeasure α 0).real {y : ℝ | r ≤ |y|} := by
              rw [measureReal_restrict_apply_univ]; change (symmStableLevy1 α s).real S = _
              rw [symmStableLevy1, measureReal_ennreal_smul_apply,
                ENNReal.toReal_ofReal (Real.rpow_nonneg (NNReal.coe_nonneg s) α),
                map_measureReal_apply equivEuc1.symm.continuous.measurable hS_meas]
              congr 2; ext y; simp [S, norm_equivEuc1_symm]
            rw [← hν_eq, stableLevyMeasure_symm_Ioi_eq hα hx_pos, twoSidedStableTailConst_def]; ring
          rw [hψ_val]
          refine (hmass_lim.sub ((tendsto_mul_tail_lt_abs hα.1 htail' hx_pos).const_mul
            (1 / 2 : ℝ))).congr' ((eventually_ge_atTop (3 : ℕ)).mono fun m hm ↦ ?_)
          dsimp only; rw [hφ_eq_fun m hm]
          have ha_pos : 0 < ((m : ℝ) * Real.log m) ^ (1 / α) := scale_pos_of_three_le α hm
          let A_m := {y : ℝ | r * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y|}
          let B_m := Set.Ioi (x * ((m : ℝ) * Real.log m) ^ (1 / α))
          have hsub_BA : B_m ⊆ A_m := fun y hy ↦
            (mul_le_mul_of_nonneg_right hx_r ha_pos.le).trans (le_trans hy.le (le_abs_self y))
          have hdiff_AB : {y : ℝ | r * ((m : ℝ) * Real.log m) ^ (1 / α) ≤ |y| ∧
              y ≤ x * ((m : ℝ) * Real.log m) ^ (1 / α)} = A_m \ B_m := by
            ext y; simp [A_m, B_m]
          have hρm_univ : (ρm m).real Set.univ = (m : ℝ) * μ.real A_m := by
            rw [measureReal_restrict_apply_univ]; exact rescaled_measureReal_abs_ge μ hm
          rw [hdiff_AB, measureReal_sdiff hsub_BA measurableSet_Ioi (measure_ne_top μ A_m),
            mul_sub, ← hρm_univ, measureReal_symm_Ioi hμ_symm (mul_pos hx_pos ha_pos).le]; ring
    have hdiv := hφ_Iic_lim.div (NNReal.tendsto_coe.mpr hφ_mass) hψ_mass_pos.ne'
    rw [hratio_eq ψ hψ_mass_pos]
    exact hdiv.congr' (hφ_event_pos.mono fun m hm ↦ (hratio_eq (φm m) hm).symm)
  have hnorm_lim : Tendsto (fun m : ℕ ↦ (φm m).normalize) atTop (𝓝 ψ.normalize) :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf).mpr hcdf_lim
  have hweak_R : Tendsto φm atTop (𝓝 ψ) :=
    FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hnorm_lim hφ_mass
  have htest := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak_R)
    (f.compContinuous ⟨equivEuc1.symm, equivEuc1.symm.continuous⟩)
  have hint_eq : ∀ ρ : Measure Euc1,
      ∫ y, (f.compContinuous ⟨equivEuc1.symm, equivEuc1.symm.continuous⟩) y ∂(ρ.map equivEuc1) =
        ∫ x, f x ∂ρ := fun ρ ↦ by
    change ∫ y, f (equivEuc1.symm y) ∂(ρ.map equivEuc1) = _
    rw [integral_map equivEuc1.continuous.aemeasurable (by fun_prop)]; simp
  change Tendsto (fun m ↦ ∫ y, (f.compContinuous ⟨equivEuc1.symm, equivEuc1.symm.continuous⟩) y
      ∂((ρm m).map equivEuc1))
    atTop (𝓝 (∫ y, (f.compContinuous ⟨equivEuc1.symm, equivEuc1.symm.continuous⟩) y
      ∂(ν₀.map equivEuc1))) at htest
  rw [hint_eq ν₀] at htest
  exact htest.congr fun m ↦ hint_eq (ρm m)

private lemma setIntegral_sq_ball_eq_layercake (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    ∫ y in {y : ℝ | |y| < a}, (y / a) ^ 2 ∂μ =
      ∫ t in Set.Ioo (0 : ℝ) 1, 2 * t * μ.real {y : ℝ | t * a < |y| ∧ |y| < a} := by
  let vS : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  have hvol_fin : volume (Set.Ioo (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  let _ : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨hvol_fin⟩
  let _ : IsFiniteMeasure vS := inferInstance
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 * a < |p.1| ∧ |p.1| < a then 2 * p.2 else 0
  have hK_meas : Measurable K := Measurable.ite ((measurableSet_lt (measurable_snd.mul
    measurable_const) (continuous_abs.measurable.comp measurable_fst)).inter (measurableSet_lt
    (continuous_abs.measurable.comp measurable_fst) measurable_const))
    (measurable_const.mul measurable_snd) measurable_const
  have hK_int : Integrable K (μ.prod vS) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 2 ?_
    refine (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)).mono
      fun ⟨y, t⟩ ht ↦ ?_
    dsimp only [K]; split_ifs
    · rw [Real.norm_of_nonneg (by linarith only [ht.1])]; linarith only [ht.2]
    · norm_num
  have hfub := integral_prod_symm K hK_int
  rw [integral_prod K hK_int] at hfub
  have hLHS : ∫ y, (∫ t, K (y, t) ∂vS) ∂μ = ∫ y in {y : ℝ | |y| < a}, (y / a) ^ 2 ∂μ := by
    have hinner : ∀ y : ℝ, ∫ t, K (y, t) ∂vS =
        ({y : ℝ | |y| < a}).indicator (fun y ↦ (y / a) ^ 2) y := fun y ↦ by
      by_cases hy : |y| < a
      · rw [Set.indicator_of_mem hy]
        have hcongr : (fun t : ℝ ↦ K (y, t)) = (Set.Iio (|y| / a)).indicator (fun t ↦ 2 * t) := by
          ext t; simp [K, hy, Set.indicator_apply, lt_div_iff₀ ha]
        have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio (|y| / a) = Set.Ioo 0 (|y| / a) := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans ((div_lt_one ha).mpr hy)⟩, h3⟩⟩
        rw [hcongr, integral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, Set.inter_comm (Set.Iio _), hset,
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (div_nonneg (abs_nonneg y) ha.le),
          intervalIntegral.integral_const_mul, integral_id]
        ring_nf; rw [sq_abs]; ring
      · rw [Set.indicator_of_notMem hy]
        have h0 : ∀ t : ℝ, K (y, t) = 0 := fun t ↦ by simp [K, hy]
        simp [h0]
    simp_rw [hinner]
    exact integral_indicator (isOpen_lt continuous_abs continuous_const).measurableSet
  have hRHS : ∫ t, (∫ y, K (y, t) ∂μ) ∂vS =
      ∫ t in Set.Ioo (0 : ℝ) 1, 2 * t * μ.real {y : ℝ | t * a < |y| ∧ |y| < a} := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hcongr : (fun y : ℝ ↦ K (y, t)) =
        ({y : ℝ | t * a < |y| ∧ |y| < a}).indicator (fun _ ↦ 2 * t) := by
      ext y; simp [K, Set.indicator_apply]
    have hmeas_set : MeasurableSet {y : ℝ | t * a < |y| ∧ |y| < a} :=
      (measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_lt continuous_abs.measurable measurable_const)
    dsimp only; rw [hcongr, integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_comm]
  linarith only [hfub, hLHS, hRHS]

private lemma modifiedCov_symmStableChar1_eval {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (s : ℝ≥0) :
    (modifiedCov (symmStableChar1 α s) 1) 0 0 =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        2 * t * ((twoSidedStableTailConst α * (s : ℝ) ^ α) * (t ^ (-α) - 1)) := by
  let c : ℝ := twoSidedStableTailConst α * (s : ℝ) ^ α
  change (modifiedCov (symmStableChar1 α s) 1) 0 0 =
    ∫ t in Set.Ioo (0 : ℝ) 1, 2 * t * (c * (t ^ (-α) - 1))
  rw [modifiedCov_def]
  change (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 +
      ∫ x in {x : Euc1 | ‖x‖ < 1}, x 0 * x 0 ∂(symmStableLevy1 α s) = _
  rw [Matrix.zero_apply, zero_add, symmStableLevy1, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (NNReal.coe_nonneg s) α), smul_eq_mul]
  have hset_int : ∫ x in {x : Euc1 | ‖x‖ < 1}, x 0 * x 0
      ∂((TauCeti.Probability.stableLevyMeasure α 0).map equivEuc1.symm) =
      ∫ y in Metric.ball (0 : ℝ) 1, y ^ 2 ∂(TauCeti.Probability.stableLevyMeasure α 0) := by
    have hball_meas : MeasurableSet {x : Euc1 | ‖x‖ < 1} :=
      (isOpen_lt continuous_norm continuous_const).measurableSet
    rw [← integral_indicator hball_meas, integral_map equivEuc1.symm.continuous.aemeasurable]
    · have hmem : ∀ y : ℝ,
          (equivEuc1.symm y ∈ {x : Euc1 | ‖x‖ < 1}) ↔ y ∈ Metric.ball (0 : ℝ) 1 :=
        fun y ↦ by simp [norm_equivEuc1_symm, Metric.mem_ball, dist_zero_right]
      have hpre : (fun y : ℝ ↦ ({x : Euc1 | ‖x‖ < 1}).indicator
            (fun x ↦ x 0 * x 0) (equivEuc1.symm y)) =
          (Metric.ball (0 : ℝ) 1).indicator (fun y ↦ y ^ 2) := by
        ext y; by_cases hy : y ∈ Metric.ball (0 : ℝ) 1
        · rw [Set.indicator_of_mem ((hmem y).mpr hy), Set.indicator_of_mem hy]
          change equivEuc1.symm y 0 * equivEuc1.symm y 0 = y ^ 2
          rw [equivEuc1_symm_apply]; change y * y = y ^ 2; ring
        · rw [Set.indicator_of_notMem (mt (hmem y).mp hy), Set.indicator_of_notMem hy]
      rw [hpre, integral_indicator measurableSet_ball]
    · refine (Measurable.ite hball_meas
        ((PiLp.continuous_apply 2 _ 0).measurable.mul (PiLp.continuous_apply 2 _ 0).measurable)
        measurable_const).aestronglyMeasurable
  have hlevy_ball := TauCeti.Probability.integral_sq_stableLevyMeasure_ball (β := 0)
    hα (by norm_num) zero_le_one
  rw [hset_int, hlevy_ball, Real.one_rpow, mul_one, add_comm 1 α, Real.Gamma_add_one hα.1.ne']
  have h2α : 2 - α ≠ 0 := by linarith only [hα.2]
  have hI_rhs : ∫ t in Set.Ioo (0 : ℝ) 1, 2 * t * (c * (t ^ (-α) - 1)) =
      2 * c * (1 / (2 - α) - 1 / 2) := by
    have hcongr : EqOn (fun t : ℝ ↦ 2 * t * (c * (t ^ (-α) - 1)))
        (fun t : ℝ ↦ (2 * c) * (t ^ (1 - α) - t)) (Set.Ioo 0 1) := fun t ht ↦ by
      calc 2 * t * (c * (t ^ (-α) - 1)) = 2 * c * (t * t ^ (-α) - t) := by ring
        _ = 2 * c * (t ^ (1 : ℝ) * t ^ (-α) - t) := by rw [Real.rpow_one]
        _ = (2 * c) * (t ^ (1 - α) - t) := by rw [← Real.rpow_add ht.1, ← sub_eq_add_neg]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (1 - α)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith only [hα.2])
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      (continuous_id : Continuous (fun t : ℝ ↦ t)).intervalIntegrable 0 1
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub h1 h2, integral_rpow (Or.inl (by linarith only [hα.2])),
      integral_id, Real.zero_rpow (by linarith only [hα.2]), Real.one_rpow,
      show (1 : ℝ) - α + 1 = 2 - α by ring]
    field_simp [h2α]; ring
  rw [hI_rhs, show c = twoSidedStableTailConst α * (s : ℝ) ^ α from rfl,
    twoSidedStableTailConst_def, TauCeti.Probability.stableTailConstant_def]
  field_simp [h2α, Real.pi_ne_zero]; ring

private lemma tendsto_truncatedCov_symm_log {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (s : ℝ≥0)
    (htail : Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * μ.real {y : ℝ | r < |y|})
      atTop (𝓝 (α * twoSidedStableTailConst α * (s : ℝ) ^ α))) :
    let μs : ℕ → Measure Euc1 := fun m ↦
      μ.map (fun y : ℝ ↦ equivEuc1.symm (((m : ℝ) * Real.log m) ^ (-(1 / α)) * y))
    Tendsto
      (fun m : ℕ ↦
        (m : ℝ) • Matrix.of fun i j : Fin 1 ↦ ∫ x in {x : Euc1 | ‖x‖ < 1}, x i * x j ∂(μs m))
      atTop (𝓝 (modifiedCov (symmStableChar1 α s) 1)) := by
  intro μs
  have hlim_cov : Tendsto
      (fun m : ℕ ↦ (m : ℝ) * ∫ x in {x : Euc1 | ‖x‖ < 1}, (x 0) ^ 2 ∂(μs m))
      atTop (𝓝 ((modifiedCov (symmStableChar1 α s) 1) 0 0)) := by
    let c : ℝ := twoSidedStableTailConst α * (s : ℝ) ^ α
    have htail' : Tendsto (fun t : ℝ ↦ (t ^ α / Real.log t) * μ.real {y : ℝ | t < |y|})
        atTop (𝓝 (α * c)) := by simpa [c, mul_assoc] using htail
    rw [modifiedCov_symmStableChar1_eval hα s]
    let M : ℝ := α * c + 1
    obtain ⟨U₀, hU₀_ge⟩ := eventually_atTop.mp
      (htail'.eventually (eventually_lt_nhds (lt_add_one (α * c))))
    let U : ℝ := max U₀ 2
    have hU2 : 2 ≤ U := le_max_right _ _
    have hU_pos : 0 < U := (by norm_num : (0 : ℝ) < 2).trans_le hU2
    have hU_bd : ∀ r ≥ U, r ^ α / Real.log r * μ.real {y : ℝ | r < |y|} ≤ M := fun r hr ↦
      (hU₀_ge r ((le_max_left _ _).trans hr)).le
    have hM_pos : 0 < M := by
      have hac : 0 ≤ α * c := mul_nonneg hα.1.le
        (mul_nonneg (twoSidedStableTailConst_pos hα).le (Real.rpow_nonneg (NNReal.coe_nonneg s) α))
      dsimp only [M]; linarith only [hac]
    let a : ℕ → ℝ := fun m ↦ ((m : ℝ) * Real.log m) ^ (1 / α)
    have ha_lim : Tendsto a atTop atTop := tendsto_scale_atTop hα.1
    have hlog_a : Tendsto (fun m : ℕ ↦ Real.log (a m) / Real.log m) atTop (𝓝 (1 / α)) :=
      tendsto_log_scale_div_log hα.1
    let Fm : ℕ → ℝ → ℝ := fun m t ↦ (m : ℝ) * μ.real {y : ℝ | t * a m < |y| ∧ |y| < a m}
    have hFm_le_m : ∀ m t, Fm m t ≤ m := fun m t ↦
      mul_le_of_le_one_right (Nat.cast_nonneg m) ((measureReal_mono (Set.subset_univ _)).trans_eq
        probReal_univ)
    have hF_meas : ∀ m, Measurable (Fm m) := fun m ↦ by
      refine measurable_const.mul (ENNReal.measurable_toReal.comp ?_)
      have hsub : Antitone (fun t : ℝ ↦ {y : ℝ | t * a m < |y| ∧ |y| < a m}) :=
        fun _ _ hxy y hy ↦ ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxy
          (Real.rpow_nonneg (by positivity) _)) hy.1, hy.2⟩
      exact Antitone.measurable fun _ _ hxy ↦ measure_mono (hsub hxy)
    have hprod_m : ∀ m, Measurable (fun t : ℝ ↦ 2 * t * Fm m t) := fun m ↦
      (measurable_const.mul measurable_id).mul (hF_meas m)
    let gm : ℕ → ℝ → ℝ := fun m t ↦ if U / a m < t then 2 * t * Fm m t else 0
    have hgm_meas : ∀ m, AEStronglyMeasurable (gm m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      fun m ↦ (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (hprod_m m) measurable_const).aestronglyMeasurable
    let rm : ℕ → ℝ → ℝ := fun m t ↦ if t ≤ U / a m then 2 * t * Fm m t else 0
    have hrm_meas : ∀ m, AEStronglyMeasurable (rm m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      fun m ↦ (Measurable.ite (measurableSet_le measurable_id measurable_const)
        (hprod_m m) measurable_const).aestronglyMeasurable
    let bound : ℝ → ℝ := fun t ↦ (4 * M / α) * t ^ (1 - α)
    have hbound_int : IntegrableOn bound (Set.Ioo (0 : ℝ) 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith only [hα.2])).const_mul
        (4 * M / α)).1.mono_set Set.Ioo_subset_Ioc_self
    have hgm_bound : ∀ᶠ m in atTop, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖gm m t‖ ≤ bound t := by
      filter_upwards [eventually_ge_atTop (3 : ℕ), ha_lim.eventually (eventually_gt_atTop U),
        hlog_a.eventually (eventually_le_nhds (div_lt_div_of_pos_right one_lt_two hα.1))]
        with m hm _ hlog_bd
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
      dsimp only [gm]; split_ifs with hUt
      · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
        have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith only [hm3])
        have ha_pos : 0 < a m := scale_pos_of_three_le α hm
        have hta_ge : U ≤ t * a m := (div_lt_iff₀ ha_pos).mp hUt |>.le
        have hlog_ta_pos : 0 < Real.log (t * a m) :=
          Real.log_pos (one_lt_two.trans_le (hU2.trans hta_ge))
        have hlog_ta_le : Real.log (t * a m) ≤ Real.log (a m) :=
          Real.log_le_log (hU_pos.trans_le hta_ge) (mul_le_of_le_one_left ha_pos.le ht.2.le)
        have hstep1 : μ.real {y : ℝ | t * a m < |y|} ≤
            M * Real.log (t * a m) / (t * a m) ^ α := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos ht.1 ha_pos) α)]
          calc μ.real {y : ℝ | t * a m < |y|} * (t * a m) ^ α
              = ((t * a m) ^ α / Real.log (t * a m) * μ.real {y : ℝ | t * a m < |y|}) *
                  Real.log (t * a m) := by field_simp [hlog_ta_pos.ne']
            _ ≤ M * Real.log (t * a m) :=
                mul_le_mul_of_nonneg_right (hU_bd (t * a m) hta_ge) hlog_ta_pos.le
        have hFm_le2 : Fm m t ≤ (2 * M / α) * t ^ (-α) := by
          have hta_rpow : (t * a m) ^ α = t ^ α * ((m : ℝ) * Real.log m) := by
            rw [Real.mul_rpow ht.1.le ha_pos.le, scale_rpow_eq hα.1.ne' hm]
          have hden_pos : 0 ≤ t ^ α * ((m : ℝ) * Real.log m) :=
            (mul_pos (Real.rpow_pos_of_pos ht.1 α) (mul_pos (by linarith only [hm3]) hlogm_pos)).le
          calc Fm m t ≤ (m : ℝ) * μ.real {y : ℝ | t * a m < |y|} :=
                mul_le_mul_of_nonneg_left (measureReal_mono fun _ hy ↦ hy.1) (by positivity)
            _ ≤ (m : ℝ) * (M * Real.log (t * a m) / (t * a m) ^ α) :=
                mul_le_mul_of_nonneg_left hstep1 (by positivity)
            _ ≤ (m : ℝ) * (M * Real.log (a m) / (t ^ α * ((m : ℝ) * Real.log m))) := by
                rw [hta_rpow]
                exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_ta_le hM_pos.le) hden_pos) (by positivity)
            _ = M * (Real.log (a m) / Real.log m) * t ^ (-α) := by
                rw [Real.rpow_neg ht.1.le]
                field_simp [(by linarith only [hm3] : (m : ℝ) ≠ 0), hlogm_pos.ne',
                  (Real.rpow_pos_of_pos ht.1 α).ne']
            _ ≤ M * (2 / α) * t ^ (-α) := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_bd hM_pos.le) (Real.rpow_nonneg ht.1.le _)
            _ = (2 * M / α) * t ^ (-α) := by ring
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith only [ht.1])
          (mul_nonneg (by positivity) measureReal_nonneg))]
        calc 2 * t * Fm m t ≤ 2 * t * ((2 * M / α) * t ^ (-α)) :=
              mul_le_mul_of_nonneg_left hFm_le2 (by linarith only [ht.1])
          _ = (4 * M / α) * (t ^ (1 : ℝ) * t ^ (-α)) := by rw [Real.rpow_one]; ring
          _ = bound t := by dsimp only [bound]; rw [← Real.rpow_add ht.1, sub_eq_add_neg]
      · rw [norm_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg zero_le_four hM_pos.le) hα.1.le)
          (Real.rpow_nonneg ht.1.le _)
    have hgm_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        Tendsto (fun m : ℕ ↦ gm m t) atTop (𝓝 (2 * t * (c * (t ^ (-α) - 1)))) := by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
      have hFm_lim : Tendsto (fun m : ℕ ↦ Fm m t) atTop (𝓝 (c * (t ^ (-α) - 1))) := by
        have hlt_lim := tendsto_mul_tail_lt_abs hα.1 htail' ht.1
        have hle_lim := tendsto_mul_tail_le_abs hα.1 htail' (one_pos : (0 : ℝ) < 1)
        rw [Real.one_rpow, mul_one] at hle_lim
        have hsub := hlt_lim.sub hle_lim
        rw [show c * t ^ (-α) - c = c * (t ^ (-α) - 1) by ring] at hsub
        refine hsub.congr' ((eventually_ge_atTop (3 : ℕ)).mono fun m hm ↦ ?_)
        have ha_pos : 0 < a m := scale_pos_of_three_le α hm
        have hsub_set : {y : ℝ | 1 * a m ≤ |y|} ⊆ {y : ℝ | t * a m < |y|} := fun y hy ↦
          lt_of_lt_of_le (mul_lt_mul_of_pos_right ht.2 ha_pos) hy
        have hdiff_set : {y : ℝ | t * a m < |y| ∧ |y| < a m} =
            {y : ℝ | t * a m < |y|} \ {y : ℝ | 1 * a m ≤ |y|} := by ext y; simp [not_le]
        dsimp only [Fm]
        rw [hdiff_set, measureReal_sdiff hsub_set
          (measurableSet_le measurable_const continuous_abs.measurable) (measure_ne_top μ _),
          mul_sub]
      have hmain := (tendsto_const_nhds (x := 2 * t)).mul hFm_lim
      have hev_Ut : ∀ᶠ m in atTop, U / a m < t :=
        (tendsto_const_nhds.div_atTop ha_lim).eventually (eventually_lt_nhds ht.1)
      refine hmain.congr' (hev_Ut.mono fun m hm ↦ ?_)
      dsimp only [gm]; rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    have hdct : Tendsto (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, gm m t)
        atTop (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, 2 * t * (c * (t ^ (-α) - 1)))) :=
      tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hgm_meas)
        hgm_bound hbound_int hgm_lim
    have hrem_lim : Tendsto (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, rm m t) atTop (𝓝 0) := by
      have hpow_lim : Tendsto (fun m : ℕ ↦ U ^ 2 * (m : ℝ) ^ (1 - 2 / α)) atTop (𝓝 0) := by
        have hpos_exp : 0 < 2 / α - 1 := by rw [sub_pos, one_lt_div hα.1]; exact hα.2
        have hp : Tendsto (fun x : ℝ ↦ x ^ (1 - 2 / α)) atTop (𝓝 0) := by
          simpa [neg_sub] using tendsto_rpow_neg_atTop hpos_exp
        simpa using (tendsto_const_nhds (x := U ^ 2)).mul (hp.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' ?_ ?_ hpow_lim
      · filter_upwards with m
        refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [rm]; split_ifs
        · exact mul_nonneg (by linarith only [ht.1]) (mul_nonneg (by positivity) measureReal_nonneg)
        · exact le_rfl
      · filter_upwards [eventually_ge_atTop (3 : ℕ), ha_lim.eventually (eventually_gt_atTop U)]
          with m hm hmU
        have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
        have hm_pos : (0 : ℝ) < m := by linarith only [hm3]
        have hm_rpow_le : (m : ℝ) ^ (1 / α) ≤ a m :=
          Real.rpow_le_rpow hm_pos.le (le_mul_of_one_le_right hm_pos.le
            (log_nat_ge_one_of_three_le hm)) (one_div_pos.mpr hα.1).le
        have ha_pos : 0 < a m := (Real.rpow_pos_of_pos hm_pos _).trans_le hm_rpow_le
        have hUa_lt : U / a m < 1 := (div_lt_one ha_pos).mpr hmU
        have hint_sub :
            IntegrableOn (fun t : ℝ ↦ 2 * t * Fm m t) (Set.Ioc 0 (U / a m)) volume := by
          refine (integrableOn_const (C := 2 * (m : ℝ))
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
            ((measurable_const.mul measurable_id).mul (hF_meas m)).aestronglyMeasurable ?_
          refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith only [ht.1])
            (mul_nonneg hm_pos.le measureReal_nonneg))]
          calc 2 * t * Fm m t ≤ 2 * 1 * m :=
                mul_le_mul (by linarith only [ht.2, hUa_lt]) (hFm_le_m m t)
                  (mul_nonneg hm_pos.le measureReal_nonneg) (by norm_num)
            _ = 2 * m := by ring
        have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (U / a m) = Set.Ioc 0 (U / a m) := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans_lt hUa_lt⟩, h3⟩⟩
        have hI_le : ∫ t in Set.Ioo (0 : ℝ) 1, rm m t ≤
            ∫ t in Set.Ioc (0 : ℝ) (U / a m), 2 * (m : ℝ) * t := by
          calc ∫ t in Set.Ioo (0 : ℝ) 1, rm m t
              = ∫ t in Set.Ioo (0 : ℝ) 1,
                  (Set.Iic (U / a m)).indicator (fun t ↦ 2 * t * Fm m t) t :=
                  setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
                    simp [rm, Set.indicator_apply]
            _ = ∫ t in Set.Ioc 0 (U / a m), 2 * t * Fm m t := by
                  rw [setIntegral_indicator measurableSet_Iic, hset]
            _ ≤ ∫ t in Set.Ioc 0 (U / a m), 2 * (m : ℝ) * t :=
                  setIntegral_mono_on hint_sub
                    (continuous_const.mul continuous_id).integrableOn_Ioc measurableSet_Ioc
                    fun t ht ↦ (mul_le_mul_of_nonneg_left (hFm_le_m m t)
                      (by linarith only [ht.1])).trans_eq (by ring)
        have hI_eval : ∫ t in Set.Ioc (0 : ℝ) (U / a m), 2 * (m : ℝ) * t =
            (m : ℝ) * (U / a m) ^ 2 := by
          rw [← intervalIntegral.integral_of_le (div_nonneg hU_pos.le ha_pos.le),
            intervalIntegral.integral_const_mul, integral_id]; ring
        calc ∫ t in Set.Ioo (0 : ℝ) 1, rm m t ≤ (m : ℝ) * (U / a m) ^ 2 := hI_le.trans_eq hI_eval
          _ ≤ (m : ℝ) * (U / (m : ℝ) ^ (1 / α)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hU_pos.le ha_pos.le)
                (div_le_div_of_nonneg_left hU_pos.le (Real.rpow_pos_of_pos hm_pos _) hm_rpow_le)
                2) hm_pos.le
          _ = U ^ 2 * ((m : ℝ) ^ (1 : ℝ) * ((m : ℝ) ^ (2 / α))⁻¹) := by
              rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / α)) 2,
                ← Real.rpow_mul hm_pos.le, Nat.cast_ofNat,
                show (1 / α) * 2 = 2 / α by ring, Real.rpow_one, div_eq_mul_inv]; ring
          _ = U ^ 2 * (m : ℝ) ^ (1 - 2 / α) := by
              rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos, sub_eq_add_neg]
    have hsum_lim := hdct.add hrem_lim
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ), hgm_bound] with m hm hgm_bd
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m := by linarith only [hm3]
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith only [hm3])
    have ha_pos : 0 < a m := scale_pos_of_three_le α hm
    have hint_gm : IntegrableOn (gm m) (Set.Ioo (0 : ℝ) 1) volume :=
      hbound_int.mono' (hgm_meas m) hgm_bd
    have hint_rm : IntegrableOn (rm m) (Set.Ioo (0 : ℝ) 1) volume := by
      refine (integrableOn_const (C := 2 * (m : ℝ))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' (hrm_meas m) ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
      dsimp only [rm]; split_ifs
      · rw [Real.norm_of_nonneg (mul_nonneg (by linarith only [ht.1])
          (mul_nonneg hm_pos.le measureReal_nonneg))]
        calc 2 * t * Fm m t ≤ 2 * 1 * m := mul_le_mul (by linarith only [ht.2])
              (hFm_le_m m t) (mul_nonneg hm_pos.le measureReal_nonneg) (by norm_num)
          _ = 2 * m := by ring
      · rw [norm_zero]; exact mul_nonneg zero_le_two hm_pos.le
    have hsplit_fn : (fun t : ℝ ↦ 2 * t * Fm m t) = fun t ↦ gm m t + rm m t := by
      ext t; by_cases htU : t ≤ U / a m
      · simp [gm, rm, htU, not_lt.mpr htU]
      · simp [gm, rm, htU, not_le.mp htU]
    have hball_eq : ∫ x in {x : Euc1 | ‖x‖ < 1}, (x 0) ^ 2 ∂(μs m) =
        ∫ y in {y : ℝ | |y| < a m}, (y / a m) ^ 2 ∂μ := by
      have hB_meas : MeasurableSet {x : Euc1 | ‖x‖ < 1} :=
        (isOpen_lt continuous_norm continuous_const).measurableSet
      have hmap_g : μs m = μ.map (fun y : ℝ ↦ equivEuc1.symm ((a m)⁻¹ * y)) := by
        dsimp only [μs, a]; congr 2; ext y; rw [Real.rpow_neg (mul_pos hm_pos hlogm_pos).le]
      rw [hmap_g, ← integral_indicator hB_meas, integral_map (by fun_prop)]
      · have hmem : ∀ y : ℝ,
            (equivEuc1.symm ((a m)⁻¹ * y) ∈ {x : Euc1 | ‖x‖ < 1}) ↔ y ∈ {y : ℝ | |y| < a m} :=
          fun y ↦ by simp only [Set.mem_ofPred_eq, norm_equivEuc1_symm, inv_mul_eq_div, abs_div,
            abs_of_pos ha_pos, div_lt_one ha_pos]
        have hpre : (fun y : ℝ ↦ ({x : Euc1 | ‖x‖ < 1}).indicator (fun x ↦ (x 0) ^ 2)
            (equivEuc1.symm ((a m)⁻¹ * y))) =
            ({y : ℝ | |y| < a m}).indicator (fun y ↦ (y / a m) ^ 2) := by
          ext y; by_cases hy : y ∈ {y : ℝ | |y| < a m}
          · rw [Set.indicator_of_mem ((hmem y).mpr hy), Set.indicator_of_mem hy]
            rw [equivEuc1_symm_apply]
            change ((a m)⁻¹ * y) ^ 2 = (y / a m) ^ 2; rw [inv_mul_eq_div]
          · rw [Set.indicator_of_notMem (mt (hmem y).mp hy), Set.indicator_of_notMem hy]
        rw [hpre, integral_indicator (isOpen_lt continuous_abs continuous_const).measurableSet]
      · exact (((PiLp.continuous_apply 2 _ 0).measurable.pow_const 2).indicator
          hB_meas).aestronglyMeasurable
    rw [hball_eq, setIntegral_sq_ball_eq_layercake μ ha_pos, ← integral_const_mul]
    have hmul_eq : (fun t : ℝ ↦ (m : ℝ) * (2 * t * μ.real {y : ℝ | t * a m < |y| ∧ |y| < a m})) =
        fun t ↦ gm m t + rm m t := by
      ext t; rw [← congrFun hsplit_fn t]; dsimp only [Fm]; ring
    rw [hmul_eq, integral_add hint_gm hint_rm]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0
  exact hlim_cov.congr fun m ↦ by simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sq]

private lemma tendsto_truncatedDrift_symm_log {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_symm : μ.map Neg.neg = μ) (α : ℝ) (s : ℝ≥0) :
    let μs : ℕ → Measure Euc1 := fun m ↦
      μ.map (fun y : ℝ ↦ equivEuc1.symm (((m : ℝ) * Real.log m) ^ (-(1 / α)) * y))
    Tendsto (fun m : ℕ ↦ (m : ℝ) • ∫ x in {x : Euc1 | ‖x‖ < 1}, x ∂(μs m))
      atTop (𝓝 (modifiedDrift (symmStableChar1 α s) 1)) := by
  intro μs
  rw [modifiedDrift_eq_self_of_one (symmStableChar1 α s) (symmStableChar1_sphere_one α s)]
  change Tendsto (fun m : ℕ ↦ (m : ℝ) • ∫ x in {x : Euc1 | ‖x‖ < 1}, x ∂(μs m)) atTop (𝓝 0)
  have hzero : ∀ m : ℕ, ∫ x in {x : Euc1 | ‖x‖ < 1}, x ∂(μs m) = 0 := fun m ↦ by
    let g : ℝ → Euc1 := fun y ↦ equivEuc1.symm (((m : ℝ) * Real.log m) ^ (-(1 / α)) * y)
    let _ : IsProbabilityMeasure (μs m) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hμs_symm : (μs m).map Neg.neg = μs m := by
      dsimp only [μs]; change (μ.map g).map Neg.neg = μ.map g
      rw [Measure.map_map measurable_neg (by fun_prop)]
      have hcomm : Neg.neg ∘ g = g ∘ Neg.neg := by ext y; simp [g, mul_neg]
      rw [hcomm, ← Measure.map_map (by fun_prop) measurable_neg, hμ_symm]
    let S : Set Euc1 := {x : Euc1 | ‖x‖ < 1}
    have hS_meas : MeasurableSet S := (isOpen_lt continuous_norm continuous_const).measurableSet
    let I : Euc1 := ∫ x in S, x ∂(μs m)
    have hneg_eq : I = -I := by
      calc I = ∫ x, S.indicator id x ∂(μs m) := (integral_indicator hS_meas).symm
        _ = ∫ x, S.indicator id x ∂((μs m).map Neg.neg) := by rw [hμs_symm]
        _ = ∫ x, S.indicator id (-x) ∂(μs m) := integral_map measurable_neg.aemeasurable
              (measurable_id.indicator hS_meas).aestronglyMeasurable
        _ = ∫ x, -S.indicator id x ∂(μs m) := integral_congr_ae (ae_of_all _ fun x ↦ by
              by_cases hx : ‖x‖ < 1 <;> simp [S, hx, norm_neg])
        _ = -∫ x, S.indicator id x ∂(μs m) := integral_neg _
        _ = -I := by rw [integral_indicator hS_meas]; rfl
    have h2 : (2 : ℝ) • I = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg_eq
    simpa using congr_arg ((2 : ℝ)⁻¹ • ·) h2
  simp_rw [hzero, smul_zero]; exact tendsto_const_nhds

/-! ### 3. Main Log-Scaled Stable CLT Theorems and Witness -/

/-- **Symmetric $(m \log m)^{1/\alpha}$ stable central limit theorem**: if
$(Z_{m,i})_{1 \le i \le m}$ is a rowwise i.i.d. array of real-valued random variables with common
symmetric probability law $\mu$ ($\mu(-\,\cdot\,) = \mu$) satisfying
$(r^\alpha / \log r)\,\mu(\{y : |y| > r\}) \to \alpha\,\widetilde{C}_\alpha s^\alpha$ for
$\alpha \in (0, 2)$ and $s \ge 0$, then $((m \log m)^{-1/\alpha} \sum_{i=1}^m Z_{m,i})$ converges
in distribution to any target random variable `W` with law
`TauCeti.Probability.stableMeasure α 0 s 0`. -/
theorem tendstoInDistribution_inv_rpow_mul_log_symm_stable
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Z : ∀ m : ℕ, Fin m → Ω m → ℝ}
    (hZ_indep : ∀ m, iIndepFun (Z m) (P m))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_symm : μ.map Neg.neg = μ)
    (hZ_law : ∀ m i, HasLaw (Z m i) μ (P m))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (s : ℝ≥0)
    (htail : Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * μ.real {y : ℝ | r < |y|})
      atTop (𝓝 (α * twoSidedStableTailConst α * (s : ℝ) ^ α)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.stableMeasure α 0 s 0) P') :
    TendstoInDistribution
      (fun (m : ℕ) (ω : Ω m) ↦
        ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ∑ i : Fin m, Z m i ω)
      atTop W P P' := by
  let g : ℕ → ℝ → Euc1 := fun m y ↦ equivEuc1.symm (((m : ℝ) * Real.log m) ^ (-(1 / α)) * y)
  let ξ : ∀ m : ℕ, Fin m → Ω m → Euc1 := fun m i ω ↦ g m (Z m i ω)
  let μs : ℕ → Measure Euc1 := fun m ↦ μ.map (g m)
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦
    equivEuc1.symm.continuous.measurable.comp (measurable_const.mul measurable_id)
  have hμs_prob : ∀ m, IsProbabilityMeasure (μs m) := fun m ↦
    (Measure.isProbabilityMeasure_map_iff (hg_meas m).aemeasurable).mpr inferInstance
  have hξ_meas : ∀ m i, AEMeasurable (ξ m i) (P m) := fun m i ↦
    (hg_meas m).comp_aemeasurable (hZ_law m i).aemeasurable
  have hξ_indep : ∀ m, iIndepFun (ξ m) (P m) := fun m ↦
    (hZ_indep m).comp (fun _ ↦ g m) (fun _ ↦ hg_meas m)
  have hξ_law : ∀ m i, (P m).map (ξ m i) = μs m := fun m i ↦ by
    change (P m).map (g m ∘ Z m i) = μs m
    rw [← (hg_meas m).aemeasurable.map_map_of_aemeasurable (hZ_law m i).aemeasurable,
      (hZ_law m i).map_eq]
  have harr := (tendstoInDistribution_sum_iid_array_iff tendsto_id hξ_meas hξ_indep μs hξ_law
    (symmStableChar1 α s) zero_lt_one (symmStableChar1_sphere_one α s)).mpr
    ⟨tendstoVague_symm_log_scale hμ_symm hα s htail,
      tendsto_truncatedCov_symm_log hα s htail, tendsto_truncatedDrift_symm_log hμ_symm α s⟩
  have hpush := harr.continuous_comp equivEuc1.continuous
  have hsum_meas : ∀ m, AEMeasurable
      (fun ω : Ω m ↦ ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ∑ i : Fin m, Z m i ω) (P m) :=
    fun m ↦ aemeasurable_const.mul
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hZ_law m i).aemeasurable)
  refine ⟨hsum_meas, hW.aemeasurable, ?_⟩
  have hmap_seq : ∀ m, (P m).map
      (fun ω : Ω m ↦ ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ∑ i : Fin m, Z m i ω) =
      (P m).map (equivEuc1 ∘ fun ω : Ω m ↦ ∑ i : Fin m, ξ m i ω) := fun m ↦ by
    congr 1; ext ω; dsimp only [Function.comp_apply, ξ, g]; rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (equivEuc1.apply_symm_apply _).symm
  have hmap_lim : P'.map W = (infDivMeasure (symmStableChar1 α s)).map (equivEuc1 ∘ id) := by
    rw [hW.map_eq, symmStableChar1_infDivMeasure_eq hα s, Function.comp_id,
      Measure.map_map equivEuc1.continuous.measurable equivEuc1.symm.continuous.measurable]
    have hcomp : (equivEuc1 ∘ equivEuc1.symm : ℝ → ℝ) = id := funext equivEuc1.apply_symm_apply
    rw [hcomp, Measure.map_id]
  have hseq_eq : (fun m : ℕ ↦
        ((P m).map (fun ω : Ω m ↦
          ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ∑ i : Fin m, Z m i ω)).toProbabilityMeasure) =
      (fun m : ℕ ↦
        ((P m).map (equivEuc1 ∘ fun ω : Ω m ↦ ∑ i : Fin m, ξ m i ω)).toProbabilityMeasure) :=
    funext fun m ↦ ProbabilityMeasure.toMeasure_injective (hmap_seq m)
  have hlim_eq :
      (P'.map W).toProbabilityMeasure =
      ((infDivMeasure (symmStableChar1 α s)).map (equivEuc1 ∘ id)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hmap_lim
  rw [hseq_eq, hlim_eq]; exact hpush.tendsto

/-- **Degenerate $s = 0$ specialization**: when $(r^\alpha / \log r)\,\mu(\{y : |y| > r\}) \to 0$,
the $(m \log m)^{-1/\alpha}$-normalized row sums converge in distribution to `Measure.dirac 0`. -/
theorem tendstoInDistribution_inv_rpow_mul_log_symm_stable_zero
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Z : ∀ m : ℕ, Fin m → Ω m → ℝ}
    (hZ_indep : ∀ m, iIndepFun (Z m) (P m))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_symm : μ.map Neg.neg = μ)
    (hZ_law : ∀ m i, HasLaw (Z m i) μ (P m))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (htail : Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * μ.real {y : ℝ | r < |y|})
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (m : ℕ) (ω : Ω m) ↦
        ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ∑ i : Fin m, Z m i ω)
      atTop id P (Measure.dirac 0) := by
  have htail0 : Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * μ.real {y : ℝ | r < |y|})
      atTop (𝓝 (α * twoSidedStableTailConst α * ((0 : ℝ≥0) : ℝ) ^ α)) := by
    simpa [Real.zero_rpow hα.1.ne'] using htail
  have hW : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.stableMeasure α 0 0 0) (Measure.dirac 0) :=
    ⟨aemeasurable_id, by
      rw [Measure.map_id, TauCeti.Probability.stableMeasure_zero_scale
        (β := 0) ⟨hα.1, hα.2.le⟩ (by norm_num) 0]⟩
  exact tendstoInDistribution_inv_rpow_mul_log_symm_stable hZ_indep hμ_symm hZ_law hα 0 htail0 hW

/-- **Unconditional symmetric Pareto-product witness ($\alpha = 1$, $s = \pi / 2$)**: for i.i.d.
draws from the symmetrized product law $\mu = \frac{1}{2}\nu + \frac{1}{2}\nu(-\,\cdot\,)$, where
$\nu = (\mathrm{Pareto}(1, 1) \otimes \mathrm{Pareto}(1, 1)) \circ ((x, y) \mapsto x y)^{-1}$,
the $(m \log m)^{-1}$-normalized row sums converge in distribution to the symmetric Cauchy law
`TauCeti.Probability.stableMeasure 1 0 ⟨Real.pi / 2, _⟩ 0`. -/
theorem tendstoInDistribution_inv_rpow_mul_log_symm_pareto_prod :
    ∃ (μ μ' : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure μ'),
      μ = (1 / 2 : ℝ≥0∞) • (((paretoMeasure 1 1).prod (paretoMeasure 1 1)).map
          (fun p : ℝ × ℝ ↦ p.1 * p.2)) +
        (1 / 2 : ℝ≥0∞) • ((((paretoMeasure 1 1).prod (paretoMeasure 1 1)).map
          (fun p : ℝ × ℝ ↦ p.1 * p.2)).map Neg.neg) ∧
      μ' = TauCeti.Probability.stableMeasure 1 0
        ⟨Real.pi / 2, (div_pos Real.pi_pos zero_lt_two).le⟩ 0 ∧
      TendstoInDistribution
        (fun (m : ℕ) (ω : Fin m → ℝ) ↦
          ((m : ℝ) * Real.log m) ^ (-(1 / (1 : ℝ))) * ∑ i : Fin m, ω i)
        atTop id (fun m ↦ Measure.pi (fun _ : Fin m ↦ μ)) μ' := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  let ν : Measure ℝ :=
    ((paretoMeasure 1 1).prod (paretoMeasure 1 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff continuous_mul.aemeasurable).mpr inferInstance
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • ν + (1 / 2 : ℝ≥0∞) • ν.map Neg.neg
  have hν_neg_prob : IsProbabilityMeasure (ν.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    norm_num [ENNReal.inv_two_add_inv_two]⟩
  have hα1 : (1 : ℝ) ∈ Set.Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  let s₀ : ℝ≥0 := ⟨Real.pi / 2, (div_pos Real.pi_pos zero_lt_two).le⟩
  let μ' : Measure ℝ := TauCeti.Probability.stableMeasure 1 0 s₀ 0
  have hμ'_prob : IsProbabilityMeasure μ' := TauCeti.Probability.isProbabilityMeasure_stableMeasure
    (β := 0) ⟨hα1.1, hα1.2.le⟩ (by norm_num) s₀ 0
  have hμ_symm : μ.map Neg.neg = μ := by
    dsimp only [μ]
    rw [Measure.map_add _ _ measurable_neg, Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_map measurable_neg measurable_neg,
      show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id from funext neg_neg, Measure.map_id, add_comm]
  have hν_nonneg : ν (Set.Iio 0) = 0 := by
    rw [Measure.map_apply continuous_mul.measurable measurableSet_Iio]
    have hae1 : ∀ᵐ x ∂(paretoMeasure 1 1), 0 ≤ x :=
      (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1).mono fun _ hx ↦ zero_le_one.trans hx
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂((paretoMeasure 1 1).prod (paretoMeasure 1 1)),
        0 ≤ p.1 ∧ 0 ≤ p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae hae1).and
        (Measure.quasiMeasurePreserving_snd.ae hae1)
    have hsub : ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Set.Iio 0) ⊆
        {p : ℝ × ℝ | ¬(0 ≤ p.1 ∧ 0 ≤ p.2)} :=
      fun _ (hp : _ < 0) hnn ↦ not_lt.mpr (mul_nonneg hnn.1 hnn.2) hp
    exact measure_mono_null hsub (ae_iff.mp hprod_ae)
  have hμ_tail : Tendsto
      (fun r : ℝ ↦ (r ^ (1 : ℝ) / Real.log r) * μ.real {y : ℝ | r < |y|})
      atTop (𝓝 (1 * twoSidedStableTailConst 1 * (s₀ : ℝ) ^ (1 : ℝ))) := by
    have hlim_const : 1 * twoSidedStableTailConst 1 * (s₀ : ℝ) ^ (1 : ℝ) = 1 := by
      rw [twoSidedStableTailConst_one, Real.rpow_one]
      change 1 * (2 / Real.pi) * (Real.pi / 2) = 1; field_simp [Real.pi_ne_zero]
    rw [hlim_const]
    refine Measure.tendsto_div_log_map_mul_Ioi_paretoMeasure_one.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    have hν_abs : ν.real {y : ℝ | r < |y|} = ν.real (Set.Ioi r) := by
      have hae : ∀ᵐ y ∂ν, 0 ≤ y := by
        rw [ae_iff, show {y : ℝ | ¬ (0 : ℝ) ≤ y} = Set.Iio 0 by ext y; simp]; exact hν_nonneg
      exact measureReal_congr (hae.mono fun y hy ↦ by simp [abs_of_nonneg hy])
    have hνneg_abs : (ν.map Neg.neg).real {y : ℝ | r < |y|} = ν.real {y : ℝ | r < |y|} := by
      rw [map_measureReal_apply measurable_neg
        (isOpen_lt continuous_const continuous_abs).measurableSet]
      congr 1; ext y; simp [abs_neg]
    have hμ_abs : μ.real {y : ℝ | r < |y|} = ν.real (Set.Ioi r) := by
      let _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • ν) := ⟨by simp [smul_apply]⟩
      let _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • ν.map Neg.neg) := ⟨by simp [smul_apply]⟩
      dsimp only [μ]
      rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
        measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply, hνneg_abs, hν_abs,
        show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num [ENNReal.toReal_div]]; ring
    dsimp only [ν] at hμ_abs; dsimp only; rw [Real.rpow_one, hμ_abs]
  have hZ_indep : ∀ m, iIndepFun (fun (i : Fin m) (ω : Fin m → ℝ) ↦ ω i)
      (Measure.pi (fun _ : Fin m ↦ μ)) := fun m ↦ iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hZ_law : ∀ m (i : Fin m), HasLaw (fun ω : Fin m → ℝ ↦ ω i) μ
      (Measure.pi (fun _ : Fin m ↦ μ)) := fun m i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq⟩
  have hW : HasLaw (id : ℝ → ℝ) μ' μ' := ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨μ, μ', hμ_prob, hμ'_prob, rfl, rfl,
    tendstoInDistribution_inv_rpow_mul_log_symm_stable hZ_indep hμ_symm hZ_law hα1 s₀ hμ_tail hW⟩

end ProbabilityTheory

end
