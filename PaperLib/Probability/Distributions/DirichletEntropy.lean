module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Dirichlet.Density

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Logarithmic Moments and Differential Entropy of the Dirichlet Distribution

This module establishes the coordinate-logarithmic moments of the Dirichlet distribution
`TauCeti.Probability.dirichletMeasure` and the closed-form differential entropy of both the
Dirichlet distribution (in a simplex chart) and the Beta distribution.

## Main definitions

* `ProbabilityTheory.mvBeta`: the multivariate Beta normalizing constant
  `B(a) = (∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i)`.
* `ProbabilityTheory.dirichletDiffEntropy`: the closed-form differential entropy of a Dirichlet
  distribution with positive shape parameters `a: ι → ℝ`.
* `ProbabilityTheory.betaDiffEntropy`: the closed-form differential entropy of a Beta
  distribution with positive shape parameters `α, β: ℝ`.

## Main results

* `ProbabilityTheory.integral_prod_rpow_mul_log_dirichletMeasure`: differentiation under the
  integral sign for mixed real-power moments of `TauCeti.Probability.dirichletMeasure`.
* `ProbabilityTheory.integral_log_eval_dirichletMeasure`: expectation of `Real.log (x i)` under a
  Dirichlet law, `Real.digamma (a i) - Real.digamma (∑ k, a k)`.
* `ProbabilityTheory.integral_eval_mul_log_eval_dirichletMeasure`: expectation of
  `x i * Real.log (x j)` under a Dirichlet law in terms of `mvBeta` and `Real.digamma`.
* `ProbabilityTheory.neg_integral_dirichletChartPDFReal_mul_log`: the differential entropy
  `-∫ x, dirichletChartPDFReal a i₀ x * Real.log (dirichletChartPDFReal a i₀ x)` in any simplex
  chart equals `dirichletDiffEntropy a`.
* `ProbabilityTheory.neg_integral_betaPDFReal_mul_log`: the differential entropy of
  `ProbabilityTheory.betaPDFReal α β` equals `betaDiffEntropy α β`.

## Source correspondence

* N. Ebrahimi, E. S. Soofi, and S. Zhao, *Information measures of Dirichlet distribution with
  applications*, Applied Stochastic Models in Business and Industry 27(2) (2011), 131–150
  (
 ).
* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Multivariate Distributions*, vol. 1,
  2nd ed., Wiley, 2000, Chapter 49.

## References

* Jae Oh Woo, *Analytic Mutual Information in Bayesian Neural Networks*, arXiv:2201.09815 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

section MultivariateBeta

variable {ι : Type*} [Fintype ι]

/-- The multivariate Beta function `B(a) = (∏ i, Γ(a i)) / Γ(∑ i, a i)`. -/
def mvBeta (a : ι → ℝ) : ℝ :=
  (∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i)

/-- Definitional unfolding of `mvBeta`. -/
theorem mvBeta_def (a : ι → ℝ) :
    mvBeta a = (∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i) := by
  unfold mvBeta; rfl

/-- On `Fin 2`, `mvBeta ![α, β]` reduces to `ProbabilityTheory.beta α β`. -/
@[simp]
theorem mvBeta_fin_two (α β : ℝ) :
    mvBeta (![α, β] : Fin 2 → ℝ) = beta α β := by
  rw [mvBeta_def, beta, Fin.prod_univ_two, Fin.sum_univ_two]
  rfl

/-- The multivariate Beta function is strictly positive for positive parameters. -/
theorem mvBeta_pos [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) : 0 < mvBeta a := by
  rw [mvBeta_def]
  exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i))
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty))

/-- The multivariate Beta function is nonzero for positive parameters. -/
theorem mvBeta_ne_zero [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) : mvBeta a ≠ 0 :=
  (mvBeta_pos ha).ne'

/-- Logarithm of the multivariate Beta function at positive parameters. -/
theorem log_mvBeta [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Real.log (mvBeta a) =
      (∑ i, Real.log (Real.Gamma (a i))) - Real.log (Real.Gamma (∑ i, a i)) := by
  have hprod : (∏ i, Real.Gamma (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
  have hsum : Real.Gamma (∑ i, a i) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)).ne'
  rw [mvBeta_def, Real.log_div hprod hsum,
    Real.log_prod fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne']

/-- Updating a single coordinate `a i` to `a i + 1` multiplies `mvBeta a` by `a i / ∑ k, a k`. -/
theorem mvBeta_update_add_one_div [DecidableEq ι] [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (i : ι) :
    mvBeta (Function.update a i (a i + 1)) / mvBeta a = a i / ∑ k, a k := by
  have hsum_pos : 0 < ∑ k, a k := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  have hprod_split : (∏ k, Real.Gamma (Function.update a i (a i + 1) k)) =
      a i * ∏ k, Real.Gamma (a k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, Real.Gamma_add_one (ha i).ne']
    have herase : (∏ k ∈ Finset.univ.erase i, Real.Gamma (Function.update a i (a i + 1) k)) =
        ∏ k ∈ Finset.univ.erase i, Real.Gamma (a k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase, mul_assoc]
  have hsum_upd : ∑ k, Function.update a i (a i + 1) k = (∑ k, a k) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have herase : ∑ k ∈ Finset.univ.erase i, Function.update a i (a i + 1) k =
        ∑ k ∈ Finset.univ.erase i, a k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]
    ring
  have hΓprod : (∏ k, Real.Gamma (a k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Real.Gamma_pos_of_pos (ha k)).ne'
  have hΓsum : Real.Gamma (∑ k, a k) ≠ 0 := (Real.Gamma_pos_of_pos hsum_pos).ne'
  rw [mvBeta_def, mvBeta_def, hprod_split, hsum_upd, Real.Gamma_add_one hsum_pos.ne']
  field_simp

end MultivariateBeta

section LogarithmicMoments

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma ae_mem_Ioo_zero_one_dirichletMeasure (j : ι) {a : ι → ℝ} :
    ∀ᵐ x ∂TauCeti.Probability.dirichletMeasure a, 0 < x j ∧ x j ≤ 1 := by
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with x hxpos hxsum
  refine ⟨hxpos j, ?_⟩
  have hle : x j ≤ ∑ k, x k :=
    Finset.single_le_sum (fun k _ ↦ (hxpos k).le) (Finset.mem_univ j)
  linarith

private lemma abs_log_le_inv_mul_rpow_neg {u ε : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hε : 0 < ε) :
    |Real.log u| ≤ ε⁻¹ * u ^ (-ε) := by
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  rw [abs_of_nonpos hlog_nonpos]
  have hpow_pos : 0 < u ^ (-ε) := Real.rpow_pos_of_pos hu0 (-ε)
  have hlog_pow : Real.log (u ^ (-ε)) = (-ε) * Real.log u := Real.log_rpow hu0 (-ε)
  have h1 : Real.log (u ^ (-ε)) ≤ u ^ (-ε) - 1 := Real.log_le_sub_one_of_pos hpow_pos
  have h2 : (-ε) * Real.log u ≤ u ^ (-ε) := by linarith
  calc -Real.log u = ε⁻¹ * ((-ε) * Real.log u) := by field_simp
    _ ≤ ε⁻¹ * u ^ (-ε) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)

private lemma hasDerivAt_const_rpow_aux {u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u ^ s) (u ^ t * Real.log u) t := by
  have heq : (fun s : ℝ ↦ u ^ s) = fun s : ℝ ↦ Real.exp (Real.log u * s) :=
    funext fun s ↦ Real.rpow_def_of_pos hu s
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.log u * s) (Real.log u) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.log u)
  simpa [Real.rpow_def_of_pos hu t, mul_comm] using hlin.exp

private lemma hasDerivAt_dirichlet_power_rhs [DecidableEq ι] {a q : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < a i + q i) (j : ι) :
    HasDerivAt
      (fun t : ℝ ↦
        Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + (∑ i, q i) + t) *
          ∏ i, Real.Gamma (Function.update q j (q j + t) i + a i) / Real.Gamma (a i))
      ((Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + ∑ i, q i) *
          ∏ i, Real.Gamma (a i + q i) / Real.Gamma (a i)) *
        (Real.digamma (a j + q j) - Real.digamma ((∑ i, a i) + ∑ i, q i)))
      0 := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hAQ : 0 < (∑ i, a i) + ∑ i, q i := by
    have : 0 < ∑ i, (a i + q i) := Finset.sum_pos (fun i _ ↦ hq i) Finset.univ_nonempty
    rwa [Finset.sum_add_distrib] at this
  have hreg_sum : ∀ m : ℕ, ((∑ i, a i) + ∑ i, q i) ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hreg_j : ∀ m : ℕ, a j + q j ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hq j]
  let C : ℝ := Real.Gamma (∑ i, a i) *
    (∏ i ∈ Finset.univ.erase j, Real.Gamma (a i + q i) / Real.Gamma (a i)) / Real.Gamma (a j)
  have hC_eq :
      (fun t : ℝ ↦
        Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + (∑ i, q i) + t) *
          ∏ i, Real.Gamma (Function.update q j (q j + t) i + a i) / Real.Gamma (a i)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦
        C * Real.exp (Real.log (Real.Gamma (a j + q j + t)) -
          Real.log (Real.Gamma ((∑ i, a i) + (∑ i, q i) + t)))) := by
    have hnhds : Ioi (-(a j + q j)) ∩ Ioi (-((∑ i, a i) + ∑ i, q i)) ∈ 𝓝 (0 : ℝ) :=
      Filter.inter_mem (Ioi_mem_nhds (by linarith [hq j])) (Ioi_mem_nhds (by linarith))
    filter_upwards [hnhds] with t ht
    rw [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioi] at ht
    have ht1 : 0 < a j + q j + t := by linarith [ht.1]
    have ht2 : 0 < (∑ i, a i) + (∑ i, q i) + t := by linarith [ht.2]
    rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos ht1),
      Real.exp_log (Real.Gamma_pos_of_pos ht2)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    have herase :
        (∏ i ∈ Finset.univ.erase j,
          Real.Gamma (Function.update q j (q j + t) i + a i) / Real.Gamma (a i)) =
        ∏ i ∈ Finset.univ.erase j, Real.Gamma (a i + q i) / Real.Gamma (a i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), add_comm (q i) (a i)]
    rw [herase, show q j + t + a j = a j + q j + t by ring]
    dsimp only [C]
    ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (a j + q j + t)))
      (Real.digamma (a j + q j)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ a j + q j + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (a j + q j)
    have hγ : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (a j + q j)) (a j + q j + 0) := by
      simpa only [add_zero] using Real.hasDerivAt_log_Gamma hreg_j
    simpa [Function.comp_def] using hγ.comp (0 : ℝ) hlin
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma ((∑ i, a i) + (∑ i, q i) + t)))
      (Real.digamma ((∑ i, a i) + ∑ i, q i)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (∑ i, a i) + (∑ i, q i) + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add ((∑ i, a i) + ∑ i, q i)
    have hγ : HasDerivAt (Real.log ∘ Real.Gamma)
        (Real.digamma ((∑ i, a i) + ∑ i, q i)) ((∑ i, a i) + ∑ i, q i + 0) := by
      simpa only [add_zero] using Real.hasDerivAt_log_Gamma hreg_sum
    simpa [Function.comp_def] using hγ.comp (0 : ℝ) hlin
  have hexp : HasDerivAt
      (fun t : ℝ ↦ C * Real.exp (Real.log (Real.Gamma (a j + q j + t)) -
        Real.log (Real.Gamma ((∑ i, a i) + (∑ i, q i) + t))))
      ((C * Real.exp (Real.log (Real.Gamma (a j + q j + 0)) -
        Real.log (Real.Gamma ((∑ i, a i) + (∑ i, q i) + 0)))) *
        (Real.digamma (a j + q j) - Real.digamma ((∑ i, a i) + ∑ i, q i))) 0 := by
    simpa [mul_assoc] using ((hd1.sub hd2).exp).const_mul C
  have hval0 :
      C * Real.exp (Real.log (Real.Gamma (a j + q j + 0)) -
        Real.log (Real.Gamma ((∑ i, a i) + (∑ i, q i) + 0))) =
      Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + ∑ i, q i) *
        ∏ i, Real.Gamma (a i + q i) / Real.Gamma (a i) := by
    have h0 :
        Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + (∑ i, q i) + 0) *
          ∏ i, Real.Gamma (Function.update q j (q j + 0) i + a i) / Real.Gamma (a i) =
        C * Real.exp (Real.log (Real.Gamma (a j + q j + 0)) -
          Real.log (Real.Gamma ((∑ i, a i) + (∑ i, q i) + 0))) := hC_eq.self_of_nhds
    rw [← h0, add_zero]
    simp only [add_zero, Function.update_eq_self]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_comm (a i)]
  rw [hval0] at hexp
  exact hexp.congr_of_eventuallyEq hC_eq

/-- **Weighted coordinate-logarithmic moment of a Dirichlet distribution**: for any shifted
positive exponent vector `q` (`0 < a i + q i` for all `i`), `(∏ i, x i ^ q i) * log (x j)` is
integrable under `TauCeti.Probability.dirichletMeasure a` and its expectation equals the
mixed power moment multiplied by `digamma (a j + q j) - digamma (∑ i, (a i + q i))`. -/
theorem integral_prod_rpow_mul_log_dirichletMeasure {a q : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < a i + q i) (j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (∏ i, x i ^ q i) * Real.log (x j))
        (TauCeti.Probability.dirichletMeasure a) ∧
      ∫ x : EuclideanSpace ℝ ι, (∏ i, x i ^ q i) * Real.log (x j)
          ∂TauCeti.Probability.dirichletMeasure a =
        (∫ x : EuclideanSpace ℝ ι, (∏ i, x i ^ q i) ∂TauCeti.Probability.dirichletMeasure a) *
          (Real.digamma (a j + q j) - Real.digamma ((∑ i, a i) + ∑ i, q i)) := by
  classical
  let μ := TauCeti.Probability.dirichletMeasure a
  let ε : ℝ := (a j + q j) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith [hq j]
  let F : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ (∏ i, x i ^ q i) * (x j ^ t)
  let F' : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦
    (∏ i, x i ^ q i) * (x j ^ t * Real.log (x j))
  let qBound : ι → ℝ := Function.update q j (q j - 2 * ε)
  let bound : EuclideanSpace ℝ ι → ℝ := fun x ↦ ε⁻¹ * ∏ i, x i ^ qBound i
  have hqBound : ∀ i, 0 < a i + qBound i := by
    intro i
    by_cases hi : i = j
    · subst hi
      simp only [qBound, Function.update_self]
      dsimp [ε]
      linarith [hq i]
    · simp only [qBound, Function.update_of_ne hi]
      exact hq i
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hm : Measurable (F t) := by
      dsimp [F]
      fun_prop
    exact hm.aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    have h0 : F 0 =ᵐ[μ] fun x ↦ ∏ i, x i ^ q i := by
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with x hx
      simp [F, Real.rpow_zero]
    exact (TauCeti.Probability.integrable_prod_rpow_dirichletMeasure hq).congr h0.symm
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have hm : Measurable (F' 0) := by
      dsimp [F']
      fun_prop
    exact hm.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) ε, ‖F' t x‖ ≤ bound x := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
      ae_mem_Ioo_zero_one_dirichletMeasure j] with x hxpos ⟨hxj0, hxj1⟩ t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    have hprod_nonneg : 0 ≤ ∏ i, x i ^ q i :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hxpos i).le _
    have hxt_pos : 0 < x j ^ t := Real.rpow_pos_of_pos hxj0 t
    have hxt_le : x j ^ t ≤ x j ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_ge hxj0 hxj1 (by linarith [ht.1])
    have hlog_le : |Real.log (x j)| ≤ ε⁻¹ * x j ^ (-ε) :=
      abs_log_le_inv_mul_rpow_neg hxj0 hxj1 hε
    have hprod_eq : (∏ i, x i ^ q i) * x j ^ (-2 * ε) = ∏ i, x i ^ qBound i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [qBound, Function.update_self]
      have herase : (∏ i ∈ Finset.univ.erase j, x i ^ q i) =
          ∏ i ∈ Finset.univ.erase j, x i ^ Function.update q j (q j - 2 * ε) i := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase]
      calc (x j ^ q j * ∏ i ∈ Finset.univ.erase j, x i ^ Function.update q j (q j - 2 * ε) i) *
              x j ^ (-2 * ε)
          = (x j ^ q j * x j ^ (-2 * ε)) *
              ∏ i ∈ Finset.univ.erase j, x i ^ Function.update q j (q j - 2 * ε) i := by ring
        _ = x j ^ (q j - 2 * ε) *
              ∏ i ∈ Finset.univ.erase j, x i ^ Function.update q j (q j - 2 * ε) i := by
            rw [← Real.rpow_add hxj0, show q j + -2 * ε = q j - 2 * ε by ring]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hprod_nonneg, abs_of_pos hxt_pos]
    calc (∏ i, x i ^ q i) * (x j ^ t * |Real.log (x j)|)
        ≤ (∏ i, x i ^ q i) * (x j ^ (-ε) * (ε⁻¹ * x j ^ (-ε))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hxt_le hlog_le (abs_nonneg _) (Real.rpow_nonneg hxj0.le _)) hprod_nonneg
      _ = ε⁻¹ * ((∏ i, x i ^ q i) * (x j ^ (-ε) * x j ^ (-ε))) := by ring
      _ = ε⁻¹ * ((∏ i, x i ^ q i) * x j ^ (-2 * ε)) := by
          rw [← Real.rpow_add hxj0, show -ε + -ε = -2 * ε by ring]
      _ = ε⁻¹ * ∏ i, x i ^ qBound i := by rw [hprod_eq]
  have hbound_int : Integrable bound μ :=
    (TauCeti.Probability.integrable_prod_rpow_dirichletMeasure hqBound).const_mul ε⁻¹
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) ε, HasDerivAt (F · x) (F' t x) t := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with x hxpos t _
    have hpow := hasDerivAt_const_rpow_aux (hxpos j) t
    simpa [F, F'] using hpow.const_mul (∏ i, x i ^ q i)
  obtain ⟨hF'0_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hε) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hF'0_eq : F' 0 =ᵐ[μ] fun x ↦ (∏ i, x i ^ q i) * Real.log (x j) := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with x hx
    simp [F', Real.rpow_zero]
  have h_int_eq_rhs :
      (fun t : ℝ ↦ ∫ x, F t x ∂μ) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦
        Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + (∑ i, q i) + t) *
          ∏ i, Real.Gamma (Function.update q j (q j + t) i + a i) / Real.Gamma (a i)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    have hqt : ∀ i, 0 < a i + Function.update q j (q j + t) i := by
      intro i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        dsimp [ε] at ht
        linarith [hq i, ht.1]
      · simp only [Function.update_of_ne hi]
        exact hq i
    have hFt_eq : F t =ᵐ[μ] fun x ↦ ∏ i, x i ^ Function.update q j (q j + t) i := by
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with x hx
      dsimp only [F]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      have herase : (∏ i ∈ Finset.univ.erase j, x i ^ q i) =
          ∏ i ∈ Finset.univ.erase j, x i ^ Function.update q j (q j + t) i := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase]
      calc (x j ^ q j * ∏ i ∈ Finset.univ.erase j, x i ^ Function.update q j (q j + t) i) *
              x j ^ t
          = (x j ^ q j * x j ^ t) *
              ∏ i ∈ Finset.univ.erase j, x i ^ Function.update q j (q j + t) i := by ring
        _ = x j ^ (q j + t) *
              ∏ i ∈ Finset.univ.erase j, x i ^ Function.update q j (q j + t) i := by
            rw [← Real.rpow_add (hx j)]
    rw [integral_congr_ae hFt_eq, TauCeti.Probability.integral_prod_rpow_dirichletMeasure ha hqt]
    have hsum_qt : (∑ i, a i) + ∑ i, Function.update q j (q j + t) i =
        (∑ i, a i) + (∑ i, q i) + t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      have herase : ∑ i ∈ Finset.univ.erase j, Function.update q j (q j + t) i =
          ∑ i ∈ Finset.univ.erase j, q i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase, ← Finset.add_sum_erase Finset.univ q (Finset.mem_univ j)]
      ring
    rw [hsum_qt]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_comm (a i)]
  have hderiv_rhs := (hasDerivAt_dirichlet_power_rhs ha hq j).congr_of_eventuallyEq h_int_eq_rhs
  have huniq := hderiv_int.unique hderiv_rhs
  refine ⟨hF'0_int.congr hF'0_eq, ?_⟩
  rw [← integral_congr_ae hF'0_eq, huniq,
    TauCeti.Probability.integral_prod_rpow_dirichletMeasure ha hq]

/-- Integrability of `log (x i)` under a Dirichlet law with positive shape parameters. -/
theorem integrable_log_eval_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (x i))
      (TauCeti.Probability.dirichletMeasure a) := by
  have h := (integral_prod_rpow_mul_log_dirichletMeasure ha (q := fun _ ↦ 0)
    (fun k ↦ by simpa using ha k) i).1
  simpa using h

/-- **Expected coordinate logarithm under a Dirichlet distribution**:
`∫ x, log (x i) dDirichlet(a) = digamma (a i) - digamma (∑ k, a k)`. -/
theorem integral_log_eval_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, Real.log (x i) ∂TauCeti.Probability.dirichletMeasure a =
      Real.digamma (a i) - Real.digamma (∑ k, a k) := by
  have h := (integral_prod_rpow_mul_log_dirichletMeasure ha (q := fun _ ↦ 0)
    (fun k ↦ by simpa using ha k) i).2
  simp only [Real.rpow_zero, Finset.prod_const_one, one_mul, add_zero,
    Finset.sum_const_zero] at h
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  rw [integral_const, probReal_univ, one_smul, one_mul] at h
  exact h

/-- Integrability of `x i * log (x j)` under a Dirichlet law with positive shape parameters. -/
theorem integrable_eval_mul_log_eval_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * Real.log (x j))
      (TauCeti.Probability.dirichletMeasure a) := by
  classical
  let q : ι → ℝ := Pi.single i 1
  have hq : ∀ k, 0 < a k + q k := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [q]; linarith [ha k]
    · simp [q, hk, ha k]
  have h := (integral_prod_rpow_mul_log_dirichletMeasure ha hq j).1
  have hae : (fun x : EuclideanSpace ℝ ι ↦ (∏ k, x k ^ q k) * Real.log (x j)) =ᵐ[
      TauCeti.Probability.dirichletMeasure a] fun x ↦ x i * Real.log (x j) := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with x hx
    have hprod : (∏ k, x k ^ q k) = x i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have herase : (∏ k ∈ Finset.univ.erase i, x k ^ q k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [q, Finset.ne_of_mem_erase hk]
      simp [q, herase]
    rw [hprod]
  exact h.congr hae

/-- **Weighted coordinate-logarithmic moment `𝔼[X_i log X_j]` under a Dirichlet distribution**:
expressed in terms of `mvBeta (Function.update a i (a i + 1)) / mvBeta a` and `Real.digamma`. -/
theorem integral_eval_mul_log_eval_dirichletMeasure [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * Real.log (x j) ∂TauCeti.Probability.dirichletMeasure a =
      if i = j then
        (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))
      else
        (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1)) := by
  let q : ι → ℝ := Pi.single i 1
  have hq : ∀ k, 0 < a k + q k := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [q]; linarith [ha k]
    · simp [q, hk, ha k]
  have h := (integral_prod_rpow_mul_log_dirichletMeasure ha hq j).2
  have hae : (fun x : EuclideanSpace ℝ ι ↦ (∏ k, x k ^ q k) * Real.log (x j)) =ᵐ[
      TauCeti.Probability.dirichletMeasure a] fun x ↦ x i * Real.log (x j) := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with x hx
    have hprod : (∏ k, x k ^ q k) = x i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have herase : (∏ k ∈ Finset.univ.erase i, x k ^ q k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [q, Finset.ne_of_mem_erase hk]
      simp [q, herase]
    rw [hprod]
  have hmom : (∫ x : EuclideanSpace ℝ ι, (∏ k, x k ^ q k) ∂TauCeti.Probability.dirichletMeasure a) =
      mvBeta (Function.update a i (a i + 1)) / mvBeta a := by
    rw [mvBeta_update_add_one_div ha i]
    have hae0 : (fun x : EuclideanSpace ℝ ι ↦ ∏ k, x k ^ q k) =ᵐ[
        TauCeti.Probability.dirichletMeasure a] fun x ↦ x i := by
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with x hx
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have herase : (∏ k ∈ Finset.univ.erase i, x k ^ q k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [q, Finset.ne_of_mem_erase hk]
      simp [q, herase]
    rw [integral_congr_ae hae0, TauCeti.Probability.integral_eval_dirichletMeasure ha i]
  have hsumq : ∑ k, q k = 1 := by simp [q]
  rw [← integral_congr_ae hae, h, hmom, hsumq]
  split_ifs with hij
  · subst hij; simp [q]
  · simp [q, Ne.symm hij]

/-- Simplified form of `integral_eval_mul_log_eval_dirichletMeasure` using
`mvBeta (Function.update a i (a i + 1)) / mvBeta a = a i / ∑ k, a k`. -/
theorem integral_eval_mul_log_eval_dirichletMeasure' [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * Real.log (x j) ∂TauCeti.Probability.dirichletMeasure a =
      if i = j then
        (a i / ∑ k, a k) * (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))
      else
        (a i / ∑ k, a k) * (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1)) := by
  rw [integral_eval_mul_log_eval_dirichletMeasure ha i j, mvBeta_update_add_one_div ha i]

end LogarithmicMoments

section DifferentialEntropy

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Differential entropy of the Dirichlet distribution**:
`h(Dir(a)) = log B(a) + (∑ k, a k - |ι|) * digamma (∑ k, a k) - ∑ i, (a i - 1) * digamma (a i)`. -/
def dirichletDiffEntropy (a : ι → ℝ) : ℝ :=
  Real.log (mvBeta a) + ((∑ k, a k) - Fintype.card ι) * Real.digamma (∑ k, a k) -
    ∑ i, (a i - 1) * Real.digamma (a i)

omit [Nonempty ι] in
/-- Definitional unfolding of `dirichletDiffEntropy`. -/
theorem dirichletDiffEntropy_def (a : ι → ℝ) :
    dirichletDiffEntropy a =
      Real.log (mvBeta a) + ((∑ k, a k) - Fintype.card ι) * Real.digamma (∑ k, a k) -
        ∑ i, (a i - 1) * Real.digamma (a i) := by
  unfold dirichletDiffEntropy; rfl

private lemma log_dirichletChartPDFReal_of_mem [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) {x : {i // i ≠ i₀} → ℝ}
    (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    Real.log (TauCeti.Probability.dirichletChartPDFReal a i₀ x) =
      -Real.log (mvBeta a) +
        ∑ i, (a i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i) := by
  have hB : 0 < mvBeta a := mvBeta_pos ha
  have hpdf_eq : TauCeti.Probability.dirichletChartPDFReal a i₀ x =
      (mvBeta a)⁻¹ * ∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a i - 1) := by
    rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a hx, mvBeta_def, inv_div]
    have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
      (fun i ↦ TauCeti.Probability.dirichletChart i₀ x i ^ (a i - 1)) i₀
    rw [hsplit]
    simp only [TauCeti.Probability.dirichletChart_apply_self,
      TauCeti.Probability.dirichletChart_apply_coe]
    ring
  have hprod_ne : (∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a i - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne'
  rw [hpdf_eq, Real.log_mul (inv_ne_zero hB.ne') hprod_ne, Real.log_inv,
    Real.log_prod fun i _ ↦
      (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne']
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_rpow (TauCeti.Probability.dirichletChart_pos hx i), mul_comm]

private lemma integrable_sum_mul_log_on_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (s : Finset ι) :
    Integrable
      (fun p : EuclideanSpace ℝ ι ↦ ∑ i ∈ s, (a i - 1) * Real.log (p i))
      (TauCeti.Probability.dirichletMeasure a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((integrable_log_eval_dirichletMeasure ha i).const_mul (a i - 1)).add ih

private lemma integral_sum_mul_log_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (∫ p : EuclideanSpace ℝ ι, ∑ i, (a i - 1) * Real.log (p i)
        ∂TauCeti.Probability.dirichletMeasure a) =
      ∑ i, (a i - 1) * (Real.digamma (a i) - Real.digamma (∑ k, a k)) := by
  classical
  suffices h : ∀ s : Finset ι,
      (∫ p : EuclideanSpace ℝ ι, ∑ i ∈ s, (a i - 1) * Real.log (p i)
          ∂TauCeti.Probability.dirichletMeasure a) =
        ∑ i ∈ s, (a i - 1) * (Real.digamma (a i) - Real.digamma (∑ k, a k)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : Integrable
        (fun p : EuclideanSpace ℝ ι ↦ (a i - 1) * Real.log (p i))
        (TauCeti.Probability.dirichletMeasure a) :=
      (integrable_log_eval_dirichletMeasure ha i).const_mul (a i - 1)
    have h2 : Integrable
        (fun p : EuclideanSpace ℝ ι ↦ ∑ j ∈ s, (a j - 1) * Real.log (p j))
        (TauCeti.Probability.dirichletMeasure a) :=
      integrable_sum_mul_log_on_dirichletMeasure ha s
    simp_rw [Finset.sum_insert hi]
    rw [integral_add h1 h2, integral_const_mul, integral_log_eval_dirichletMeasure ha i, ih]

private lemma integrable_log_dirichletChart_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Integrable
      (fun p : EuclideanSpace ℝ ι ↦
        -Real.log (mvBeta a) + ∑ i, (a i - 1) * Real.log (p i))
      (TauCeti.Probability.dirichletMeasure a) := by
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  exact (integrable_const _).add (integrable_sum_mul_log_on_dirichletMeasure ha Finset.univ)

/-- Integrability of `f(x) * log f(x)` for the Dirichlet chart density
`f = dirichletChartPDFReal a i₀`. -/
theorem integrable_dirichletChartPDFReal_mul_log [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) :
    Integrable
      (fun x : {i // i ≠ i₀} → ℝ ↦
        TauCeti.Probability.dirichletChartPDFReal a i₀ x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal a i₀ x))
      volume := by
  let g : EuclideanSpace ℝ ι → ℝ := fun p ↦
    -Real.log (mvBeta a) + ∑ i, (a i - 1) * Real.log (p i)
  have hg_meas : StronglyMeasurable g := by
    dsimp [g]
    fun_prop
  have hg_int_dir : Integrable g (TauCeti.Probability.dirichletMeasure a) :=
    integrable_log_dirichletChart_dirichletMeasure ha
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
    integrable_map_measure hg_meas.aestronglyMeasurable
      TauCeti.Probability.measurable_dirichletChart.aemeasurable] at hg_int_dir
  have hg_int_vol : Integrable
      (fun x ↦ TauCeti.Probability.dirichletChartPDFReal a i₀ x *
        g (TauCeti.Probability.dirichletChart i₀ x))
      volume := by
    have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
        TauCeti.Probability.dirichletChartPDF a i₀ x < ∞ :=
      ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ by
        rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top
    have hwd := (integrable_withDensity_iff
      (TauCeti.Probability.measurable_dirichletChartPDF a i₀) hlt).mp hg_int_dir
    refine hwd.congr (ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ ?_)
    simp [Function.comp_apply, TauCeti.Probability.dirichletChartPDF_eq_ofReal,
      ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x),
      mul_comm]
  refine hg_int_vol.congr (ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ ?_)
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · simp only [g, log_dirichletChartPDFReal_of_mem ha i₀ hx]
  · simp [TauCeti.Probability.dirichletChartPDFReal_of_notMem a hx]

/-- **Differential entropy of the Dirichlet distribution in a simplex chart**:
`-∫ x, dirichletChartPDFReal a i₀ x * Real.log (dirichletChartPDFReal a i₀ x)` equals
`dirichletDiffEntropy a`. -/
theorem neg_integral_dirichletChartPDFReal_mul_log [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) :
    -∫ x : {i // i ≠ i₀} → ℝ,
        TauCeti.Probability.dirichletChartPDFReal a i₀ x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal a i₀ x) =
      dirichletDiffEntropy a := by
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let g : EuclideanSpace ℝ ι → ℝ := fun p ↦
    -Real.log (mvBeta a) + ∑ i, (a i - 1) * Real.log (p i)
  have hg_meas : StronglyMeasurable g := by
    dsimp [g]
    fun_prop
  have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
      TauCeti.Probability.dirichletChartPDF a i₀ x < ∞ :=
    ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ by
      rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  have hchart_int :
      (∫ x : {i // i ≠ i₀} → ℝ,
        TauCeti.Probability.dirichletChartPDFReal a i₀ x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal a i₀ x)) =
      ∫ p : EuclideanSpace ℝ ι, g p ∂TauCeti.Probability.dirichletMeasure a := by
    have hcongr :
        (fun x : {i // i ≠ i₀} → ℝ ↦
          TauCeti.Probability.dirichletChartPDFReal a i₀ x *
            Real.log (TauCeti.Probability.dirichletChartPDFReal a i₀ x)) =
        fun x ↦ TauCeti.Probability.dirichletChartPDFReal a i₀ x *
          g (TauCeti.Probability.dirichletChart i₀ x) := by
      ext x
      by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
      · simp only [g, log_dirichletChartPDFReal_of_mem ha i₀ hx]
      · simp [TauCeti.Probability.dirichletChartPDFReal_of_notMem a hx]
    rw [hcongr, TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
      integral_map TauCeti.Probability.measurable_dirichletChart.aemeasurable
        hg_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_dirichletChartPDF a i₀) hlt]
    refine integral_congr_ae (ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ ?_)
    simp [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
      ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x),
      smul_eq_mul]
  rw [hchart_int]
  dsimp only [g]
  rw [integral_add (integrable_const _)
      (integrable_sum_mul_log_on_dirichletMeasure ha Finset.univ),
    integral_const, probReal_univ, one_smul, integral_sum_mul_log_dirichletMeasure ha]
  have hsum_coeff :
      (∑ i : ι, (a i - 1) * (Real.digamma (a i) - Real.digamma (∑ k, a k))) =
        (∑ i : ι, (a i - 1) * Real.digamma (a i)) -
          ((∑ k, a k) - Fintype.card ι) * Real.digamma (∑ k, a k) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum_coeff, dirichletDiffEntropy_def]
  ring

/-- **Differential entropy of the Beta distribution**:
`h(Beta(α, β)) = log B(α, β) - (α - 1) digamma α - (β - 1) digamma β`
`+ (α + β - 2) digamma (α + β)`. -/
def betaDiffEntropy (α β : ℝ) : ℝ :=
  Real.log (beta α β) - (α - 1) * Real.digamma α - (β - 1) * Real.digamma β +
    (α + β - 2) * Real.digamma (α + β)

/-- Definitional unfolding of `betaDiffEntropy`. -/
theorem betaDiffEntropy_def (α β : ℝ) :
    betaDiffEntropy α β =
      Real.log (beta α β) - (α - 1) * Real.digamma α - (β - 1) * Real.digamma β +
        (α + β - 2) * Real.digamma (α + β) := by
  unfold betaDiffEntropy; rfl

/-- The uniform `Beta(1, 1)` distribution has zero differential entropy. -/
@[simp]
theorem betaDiffEntropy_one_one : betaDiffEntropy 1 1 = 0 := by
  rw [betaDiffEntropy_def, beta, Real.Gamma_one]
  norm_num

/-- Two-coordinate `dirichletDiffEntropy` specializes to `betaDiffEntropy`. -/
@[simp]
theorem dirichletDiffEntropy_fin_two (α β : ℝ) :
    dirichletDiffEntropy (![α, β] : Fin 2 → ℝ) = betaDiffEntropy α β := by
  rw [dirichletDiffEntropy_def, betaDiffEntropy_def, mvBeta_fin_two, Fintype.card_fin,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

private def chartFinTwoEquiv : ({i : Fin 2 // i ≠ 1} → ℝ) ≃ᵐ ℝ where
  toFun x := x ⟨0, by decide⟩
  invFun t := fun _ ↦ t
  left_inv x := by
    ext ⟨i, hi⟩
    fin_cases i
    · rfl
    · exact absurd rfl hi
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_id

private lemma measurePreserving_chartFinTwoEquiv :
    MeasurePreserving chartFinTwoEquiv
      (volume : Measure ({i : Fin 2 // i ≠ 1} → ℝ)) (volume : Measure ℝ) := by
  let _ : Unique {i : Fin 2 // i ≠ 1} :=
    ⟨⟨⟨0, by decide⟩⟩, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi ⊢⟩
  have hpi : (volume : Measure ({i : Fin 2 // i ≠ 1} → ℝ)) =
      Measure.pi (fun _ : {i : Fin 2 // i ≠ 1} ↦ (volume : Measure ℝ)) := rfl
  rw [hpi]
  exact volume_preserving_piUnique (fun _ : {i : Fin 2 // i ≠ 1} ↦ ℝ)

private lemma dirichletChartPDFReal_fin_two (α β : ℝ) (x : {i : Fin 2 // i ≠ 1} → ℝ) :
    TauCeti.Probability.dirichletChartPDFReal (![α, β] : Fin 2 → ℝ) 1 x =
      betaPDFReal α β (chartFinTwoEquiv x) := by
  have huniv : (Finset.univ : Finset {i : Fin 2 // i ≠ 1}) = {⟨0, by decide⟩} := by
    ext ⟨i, hi⟩
    fin_cases i
    · simp
    · exact absurd rfl hi
  have hreg : (x ∈ TauCeti.Probability.dirichletChartRegion (1 : Fin 2)) ↔
      (0 < chartFinTwoEquiv x ∧ chartFinTwoEquiv x < 1) := by
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff, huniv, Finset.sum_singleton]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0 ⟨0, by decide⟩, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, h1⟩⟩
    fin_cases i
    · exact h0
    · exact absurd rfl hi
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion (1 : Fin 2)
  · rw [TauCeti.Probability.dirichletChartPDFReal_of_mem _ hx, betaPDFReal,
      ite_eq_left (hreg.mp hx), huniv, Finset.prod_singleton, Finset.sum_singleton,
      Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, chartFinTwoEquiv, Equiv.coe_fn_mk,
      MeasurableEquiv.coe_mk, beta]
    field_simp
  · rw [TauCeti.Probability.dirichletChartPDFReal_of_notMem _ hx, betaPDFReal,
      ite_eq_right (mt hreg.mpr hx)]

/-- Integrability of `betaPDFReal α β x * Real.log (betaPDFReal α β x)` for positive `α, β`. -/
theorem integrable_betaPDFReal_mul_log {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ betaPDFReal α β x * Real.log (betaPDFReal α β x)) volume := by
  have ha : ∀ i : Fin 2, 0 < (![α, β] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hint := integrable_dirichletChartPDFReal_mul_log ha (1 : Fin 2)
  have hmp := measurePreserving_chartFinTwoEquiv
  have hcongr :
      (fun x : {i : Fin 2 // i ≠ 1} → ℝ ↦
        TauCeti.Probability.dirichletChartPDFReal ![α, β] 1 x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal ![α, β] 1 x)) =
      (fun y : ℝ ↦ betaPDFReal α β y * Real.log (betaPDFReal α β y)) ∘ chartFinTwoEquiv := by
    ext x
    simp [dirichletChartPDFReal_fin_two]
  rw [hcongr] at hint
  exact (hmp.integrable_comp_emb chartFinTwoEquiv.measurableEmbedding).mp hint

/-- **Differential entropy of the Beta distribution**:
`-∫ x, betaPDFReal α β x * Real.log (betaPDFReal α β x) = betaDiffEntropy α β`. -/
theorem neg_integral_betaPDFReal_mul_log {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    -∫ x : ℝ, betaPDFReal α β x * Real.log (betaPDFReal α β x) = betaDiffEntropy α β := by
  have ha : ∀ i : Fin 2, 0 < (![α, β] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hdir := neg_integral_dirichletChartPDFReal_mul_log ha (1 : Fin 2)
  have hmp := measurePreserving_chartFinTwoEquiv
  have hcongr :
      (fun x : {i : Fin 2 // i ≠ 1} → ℝ ↦
        TauCeti.Probability.dirichletChartPDFReal ![α, β] 1 x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal ![α, β] 1 x)) =
      (fun y : ℝ ↦ betaPDFReal α β y * Real.log (betaPDFReal α β y)) ∘ chartFinTwoEquiv := by
    ext x
    simp [dirichletChartPDFReal_fin_two]
  rw [hcongr] at hdir
  have hcomp :
      (∫ x : {i : Fin 2 // i ≠ 1} → ℝ,
        ((fun y : ℝ ↦ betaPDFReal α β y * Real.log (betaPDFReal α β y)) ∘ chartFinTwoEquiv) x) =
      ∫ y : ℝ, betaPDFReal α β y * Real.log (betaPDFReal α β y) :=
    hmp.integral_comp' (fun y : ℝ ↦ betaPDFReal α β y * Real.log (betaPDFReal α β y))
  rw [hcomp, dirichletDiffEntropy_fin_two] at hdir
  exact hdir

end DifferentialEntropy

end ProbabilityTheory
