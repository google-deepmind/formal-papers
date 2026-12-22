module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.HyperplaneRounding
import PaperLib.Optimization.Conic.SemidefiniteCone
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Charikar–Wirth Quadratic Form SDP Rounding and Strong Duality

Formalization of the Charikar–Wirth (2004) semidefinite programming rounding bound for bounded
zero-diagonal quadratic forms over `{-1, 1}^ι` and its strong conic duality dual certificate under
standard Lean axioms.

## Main results

- `PaperLib.Optimization.gaussianReal_tail_sq_le`: Gaussian second-moment tail bound on
  `{|x| > T}`.
- `PaperLib.Optimization.trace_mul_le_of_posSemidef_diag_eq_one`: Charikar–Wirth primal SDP
  rounding upper bound `(Wᵀ * X).trace ≤ 28 * Real.log (Fintype.card ι) * (B + 2)`.
- `PaperLib.Optimization.exists_diag_ge_of_bounded_zeroDiag`: Charikar–Wirth dual diagonal
  domination certificate `Matrix.diagonal y - W ≽ 0`.

## References

* M. Charikar and A. Wirth, *Maximizing quadratic programs: extending Grothendieck's inequality*,
  45th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2004), pp. 54–60,
  doi:10.1109/FOCS.2004.39.
* E. Räty, B. Sudakov, and I. Tomon, *Positive discrepancy, MaxCut, and eigenvalues of graphs*,
  Trans. Amer. Math. Soc. 379 (2026), 2111–2140.
* Leyou Xu, Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*, arXiv:2610.02681
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Real RealInnerProductSpace Topology

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### 1. Gaussian Squared Tail Bound -/

/-- For $T \ge 1$, the second moment of a standard normal random variable restricted to
$\{|x| > T\}$ is bounded by $(T^2 + 2T + 2)\exp(-T^2 / 2)$. -/
theorem gaussianReal_tail_sq_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ x : ℝ, (if T < |x| then x ^ 2 else 0) ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      (T ^ 2 + 2 * T + 2) * Real.exp (-T ^ 2 / 2) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp (T - T ^ 2 / 2 - x)
  let F : ℝ → ℝ := fun x ↦ -(x ^ 2 + 2 * x + 2) * Real.exp (T - T ^ 2 / 2 - x)
  have hderiv : ∀ x ∈ Ici T, HasDerivAt F (f x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * t + 2)) (-(2 * x + 2)) x :=
      ((((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
        (hasDerivAt_const x 2)).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (T - T ^ 2 / 2 - t))
        (Real.exp (T - T ^ 2 / 2 - x) * (-1)) x :=
      (Real.hasDerivAt_exp _).comp x (((hasDerivAt_const x (T - T ^ 2 / 2)).sub
        (hasDerivAt_id x)).congr_deriv (by ring))
    exact (h1.mul h2).congr_deriv (by dsimp [f]; ring)
  have hf_nn : ∀ x ∈ Ioi T, 0 ≤ f x := fun x _ ↦ mul_nonneg (sq_nonneg x) (Real.exp_nonneg _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    rw [show F = fun x ↦ -(Real.exp (T - T ^ 2 / 2)) *
        (x ^ 2 * Real.exp (-x) + 2 * (x ^ 1 * Real.exp (-x)) + 2 * (x ^ 0 * Real.exp (-x))) by
      ext x; simp only [F, pow_one, pow_zero, one_mul,
        show T - T ^ 2 / 2 - x = (T - T ^ 2 / 2) + (-x) by ring, Real.exp_add]; ring]
    simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2)).const_mul
      (-(Real.exp (T - T ^ 2 / 2)))
  have hf_int : IntegrableOn f (Ioi T) := integrableOn_Ioi_deriv_of_nonneg' hderiv hf_nn hlim
  have hf_val : ∫ x in Ioi T, f x = (T ^ 2 + 2 * T + 2) * Real.exp (-T ^ 2 / 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf_nn hlim]
    simp only [F, zero_sub, show T - T ^ 2 / 2 - T = -T ^ 2 / 2 by ring]; ring
  let g : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x * x ^ 2
  have hg_cont : Continuous g := by
    simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]; fun_prop
  have hcoef : 2 * (√(2 * Real.pi))⁻¹ ≤ 1 := by
    rw [show (2 : ℝ) * (√(2 * Real.pi))⁻¹ = 2 / √(2 * Real.pi) by ring, div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hg_le : ∀ x ∈ Ioi T, 2 * g x ≤ f x := fun x hx ↦ by
    have hxT : T ≤ x := hx.out.le
    have hsq : 0 ≤ (x - T) * (x + T - 2) := mul_nonneg (sub_nonneg.mpr hxT) (by linarith [hxT, hT])
    have hexp : Real.exp (-x ^ 2 / 2) ≤ Real.exp (T - T ^ 2 / 2 - x) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [show 2 * g x = (2 * (√(2 * Real.pi))⁻¹) * (x ^ 2 * Real.exp (-x ^ 2 / 2)) by
      simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]; ring]
    calc (2 * (√(2 * Real.pi))⁻¹) * (x ^ 2 * Real.exp (-x ^ 2 / 2))
      _ ≤ 1 * (x ^ 2 * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))
      _ ≤ x ^ 2 * Real.exp (T - T ^ 2 / 2 - x) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp (sq_nonneg x)
  have h2g_int : IntegrableOn (fun x ↦ 2 * g x) (Ioi T) := by
    refine hf_int.mono' ((continuous_const.mul hg_cont).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg x)))]
    exact hg_le x hx
  have hg_int : IntegrableOn g (Ioi T) := by
    have hhalf := h2g_int.const_mul (1 / 2 : ℝ)
    rwa [show (fun x ↦ (1 / 2 : ℝ) * (2 * g x)) = g by ext x; ring] at hhalf
  let h : ℝ → ℝ := Set.indicator (Ioi T) g
  have hh_int : Integrable h := (integrable_indicator_iff measurableSet_Ioi).mpr hg_int
  have hsplit : ∀ x : ℝ,
      gaussianPDFReal 0 1 x * (if T < |x| then x ^ 2 else 0) = h x + h (-x) := fun x ↦ by
    have hpdf : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by simp [gaussianPDFReal_def]
    by_cases hxp : T < x
    · have hxn : ¬ (T < -x) := by linarith [hT]
      have hax : T < |x| := lt_of_lt_of_le hxp (le_abs_self x)
      simp [h, Set.indicator_of_mem, Set.indicator_of_notMem, hxp, hxn, hax, g]
    · by_cases hxn : T < -x
      · have hax : T < |x| := lt_of_lt_of_le hxn (neg_le_abs x)
        simp [h, Set.indicator_of_mem, Set.indicator_of_notMem, hxp, hxn, hax, g, hpdf]
      · have hax : ¬ (T < |x|) := not_lt.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
        simp [h, Set.indicator_of_notMem, hxp, hxn, hax]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp_rw [smul_eq_mul, hsplit]
  rw [integral_add hh_int hh_int.comp_neg, integral_neg_eq_self h volume, ← two_mul,
    integral_indicator measurableSet_Ioi, ← integral_const_mul]
  exact (setIntegral_mono_on h2g_int hf_int measurableSet_Ioi hg_le).trans_eq hf_val

/-! ### 2. Primal Charikar–Wirth SDP Rounding Bound -/

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := ProbabilityTheory.variance_eq_sub
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have hm : (gaussianReal 0 1)[(id : ℝ → ℝ)] = 0 := by
    simp [ProbabilityTheory.integral_id_gaussianReal]
  rw [ProbabilityTheory.variance_id_gaussianReal, hm] at hvar; simp at hvar; exact hvar.symm

private lemma continuous_dotProduct_ofLp {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    Continuous (fun r : EuclideanSpace ℝ κ ↦ dotProduct u r.ofLp) :=
  (show Continuous fun r : κ → ℝ ↦ dotProduct u r by
    simp only [dotProduct]; fun_prop).comp (PiLp.continuous_ofLp 2 _)

private lemma aemeasurable_dotProduct_stdGaussian {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    AEMeasurable (fun r : EuclideanSpace ℝ κ ↦ dotProduct u r.ofLp)
      (stdGaussian (EuclideanSpace ℝ κ)) :=
  (continuous_dotProduct_ofLp u).measurable.aemeasurable

private lemma integrable_sq_dotProduct_stdGaussian {κ : Type*} [Fintype κ] {u : κ → ℝ}
    (hu : dotProduct u u = 1) :
    Integrable (fun r : EuclideanSpace ℝ κ ↦ (dotProduct u r.ofLp) ^ 2)
      (stdGaussian (EuclideanSpace ℝ κ)) := by
  have hint := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [← stdGaussian_map_dotProduct hu] at hint
  exact (integrable_map_measure (by fun_prop) (aemeasurable_dotProduct_stdGaussian u)).mp hint

private lemma integral_sq_dotProduct_stdGaussian {κ : Type*} [Fintype κ] {u : κ → ℝ}
    (hu : dotProduct u u = 1) :
    ∫ r : EuclideanSpace ℝ κ, (dotProduct u r.ofLp) ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ κ)) = 1 := by
  have hint := integral_map (aemeasurable_dotProduct_stdGaussian u) (by fun_prop)
    (f := fun x : ℝ ↦ x ^ 2)
  rw [stdGaussian_map_dotProduct hu, integral_sq_gaussianReal_zero_one] at hint; exact hint.symm

private lemma integrable_dotProduct_mul_stdGaussian {κ : Type*} [Fintype κ]
    {u v : κ → ℝ} (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    Integrable (fun r : EuclideanSpace ℝ κ ↦ dotProduct u r.ofLp * dotProduct v r.ofLp)
      (stdGaussian (EuclideanSpace ℝ κ)) := by
  refine ((integrable_sq_dotProduct_stdGaussian hu).add
    (integrable_sq_dotProduct_stdGaussian hv)).mono'
    ((continuous_dotProduct_ofLp u).mul (continuous_dotProduct_ofLp v)).aestronglyMeasurable
    (ae_of_all _ fun r ↦ ?_)
  change ‖dotProduct u r.ofLp * dotProduct v r.ofLp‖ ≤
    (dotProduct u r.ofLp) ^ 2 + (dotProduct v r.ofLp) ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|dotProduct u r.ofLp| - |dotProduct v r.ofLp|),
    sq_abs (dotProduct u r.ofLp), sq_abs (dotProduct v r.ofLp)]

private lemma integral_dotProduct_mul_stdGaussian {κ : Type*} [Fintype κ]
    {u v : κ → ℝ} (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    ∫ r : EuclideanSpace ℝ κ, dotProduct u r.ofLp * dotProduct v r.ofLp
      ∂(stdGaussian (EuclideanSpace ℝ κ)) = dotProduct u v := by
  set c : ℝ := dotProduct u v; let w : κ → ℝ := fun k ↦ v k - c * u k
  have horth_w : dotProduct u w = 0 := by
    simp only [dotProduct, w, mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ k : κ, u k * (c * u k) = c * dotProduct u u by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hu, mul_one]; exact sub_self c
  have hdecomp : ∀ r : EuclideanSpace ℝ κ, dotProduct u r.ofLp * dotProduct v r.ofLp =
      c * (dotProduct u r.ofLp) ^ 2 + dotProduct u r.ofLp * dotProduct w r.ofLp := fun r ↦ by
    have hv_eq : dotProduct v r.ofLp = c * dotProduct u r.ofLp + dotProduct w r.ofLp := by
      simp only [dotProduct, w, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun k _ ↦ show c * (u k * r.ofLp k) = c * u k * r.ofLp k by ring]
      ring
    rw [hv_eq]; ring
  simp_rw [hdecomp]; have h1 := (integrable_sq_dotProduct_stdGaussian hu).const_mul c
  have hcross_eq : ∫ r : EuclideanSpace ℝ κ, dotProduct u r.ofLp * dotProduct w r.ofLp
      ∂(stdGaussian (EuclideanSpace ℝ κ)) = 0 := by
    by_cases hw0 : dotProduct w w = 0
    · have hw_zero : ∀ k : κ, w k = 0 := fun k ↦ sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ k)).trans_eq
          (by simpa [dotProduct, sq] using hw0)) (sq_nonneg (w k)))
      simp [show ∀ r : EuclideanSpace ℝ κ, dotProduct w r.ofLp = 0 from
        fun r ↦ by simp [dotProduct, hw_zero]]
    · have hw_pos : 0 < dotProduct w w := lt_of_le_of_ne
        (by simpa [dotProduct, sq] using Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k)) (Ne.symm hw0)
      let s : ℝ := √(dotProduct w w); have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_pos
      let e₂ : κ → ℝ := fun k ↦ s⁻¹ * w k
      have he₂ : dotProduct e₂ e₂ = 1 := by
        rw [show dotProduct e₂ e₂ = (s ^ 2)⁻¹ * dotProduct w w by
          simp only [dotProduct, e₂, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
      have horth : dotProduct u e₂ = 0 := by
        rw [show dotProduct u e₂ = s⁻¹ * dotProduct u w by
          simp only [dotProduct, e₂, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          horth_w, mul_zero]
      have hint_pair : ∫ r : EuclideanSpace ℝ κ, dotProduct u r.ofLp * dotProduct e₂ r.ofLp
          ∂(stdGaussian (EuclideanSpace ℝ κ)) = 0 := by
        have hprod := integral_map ((aemeasurable_dotProduct_stdGaussian u).prodMk
          (aemeasurable_dotProduct_stdGaussian e₂)) (f := fun p : ℝ × ℝ ↦ p.1 * p.2)
          (continuous_fst.mul continuous_snd).aestronglyMeasurable
        rw [stdGaussian_map_dotProduct_pair hu he₂ horth] at hprod
        have hsep := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1)
          (ν := gaussianReal 0 1) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
        simp only [ProbabilityTheory.integral_id_gaussianReal, mul_zero] at hsep
        exact hprod.symm.trans hsep
      have hw_scale : ∀ r : EuclideanSpace ℝ κ,
          dotProduct u r.ofLp * dotProduct w r.ofLp =
            s * (dotProduct u r.ofLp * dotProduct e₂ r.ofLp) := fun r ↦ by
        have hw_e2 : dotProduct w r.ofLp = s * dotProduct e₂ r.ofLp := by
          simp only [dotProduct, e₂, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc w k * r.ofLp k = (s * s⁻¹) * (w k * r.ofLp k) := by
                rw [mul_inv_cancel₀ hs_pos.ne', one_mul]
            _ = s * (s⁻¹ * w k * r.ofLp k) := by ring
        rw [hw_e2]; ring
      simp_rw [hw_scale, integral_const_mul, hint_pair, mul_zero]
  have h2 : Integrable (fun r : EuclideanSpace ℝ κ ↦ dotProduct u r.ofLp * dotProduct w r.ofLp)
      (stdGaussian (EuclideanSpace ℝ κ)) := by
    rw [show (fun r : EuclideanSpace ℝ κ ↦ dotProduct u r.ofLp * dotProduct w r.ofLp) =
      fun r ↦ dotProduct u r.ofLp * dotProduct v r.ofLp -
        c * (dotProduct u r.ofLp) ^ 2 by ext r; linarith [hdecomp r]]
    exact (integrable_dotProduct_mul_stdGaussian hu hv).sub h1
  rw [integral_add h1 h2, integral_const_mul, integral_sq_dotProduct_stdGaussian hu, hcross_eq]
  ring

private def clampUnit (t : ℝ) : ℝ := max (-1) (min 1 t)

private lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma abs_clampUnit_le_one (t : ℝ) : |clampUnit t| ≤ 1 := abs_le.mpr (clampUnit_mem_Icc t)

private lemma integrable_clampUnit_mul {κ : Type*} [Fintype κ] (u v : κ → ℝ) (T : ℝ) :
    Integrable (fun r : EuclideanSpace ℝ κ ↦
      clampUnit (dotProduct u r.ofLp / T) * clampUnit (dotProduct v r.ofLp / T))
      (stdGaussian (EuclideanSpace ℝ κ)) := by
  have hm : ∀ w : κ → ℝ,
      Measurable (fun r : EuclideanSpace ℝ κ ↦ clampUnit (dotProduct w r.ofLp / T)) := fun w ↦
    (continuous_const.max (continuous_const.min
      ((continuous_dotProduct_ofLp w).div_const T))).measurable
  refine Integrable.of_bound ((hm u).mul (hm v)).aestronglyMeasurable 1 (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_nonneg (clampUnit (dotProduct u r.ofLp / T)),
    abs_nonneg (clampUnit (dotProduct v r.ofLp / T)),
    abs_clampUnit_le_one (dotProduct u r.ofLp / T),
    abs_clampUnit_le_one (dotProduct v r.ofLp / T)]

private lemma clampUnit_sub_sq_le {T x : ℝ} (hT : 1 ≤ T) :
    (clampUnit (x / T) - x / T) ^ 2 ≤ if T < |x| then x ^ 2 else 0 := by
  have hTpos : 0 < T := by positivity
  split_ifs with hx
  · have hdiv : (x / T) ^ 2 ≤ x ^ 2 := by
      have habs : |x / T| ≤ |x| := by
        rw [abs_div, abs_of_pos hTpos]; exact div_le_self (abs_nonneg x) hT
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x / T)]) habs
    have hdiff : |clampUnit (x / T) - x / T| ≤ |x / T| := by
      rcases lt_or_ge (x / T) (-1) with hlt | hge
      · have hcl : clampUnit (x / T) = -1 := by
          simp [clampUnit, min_eq_right (by linarith : x / T ≤ 1), hlt.le]
        rw [hcl, abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; linarith
      · rcases le_or_gt (x / T) 1 with hle | hgt
        · simp [clampUnit, min_eq_right hle, hge]
        · have hcl : clampUnit (x / T) = 1 := by simp [clampUnit, min_eq_left hgt.le]
          rw [hcl, abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
    have hsq : (clampUnit (x / T) - x / T) ^ 2 ≤ (x / T) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (clampUnit (x / T) - x / T)]) hdiff
    exact hsq.trans hdiv
  · have habs : |x / T| ≤ 1 := by
      rw [abs_div, abs_of_pos hTpos, div_le_one hTpos]; exact not_lt.mp hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    have hcl : clampUnit (x / T) = x / T := by
      simp only [clampUnit, min_eq_right hhi, max_eq_right hlo]
    simp [hcl]

private lemma integrable_tail_sq_dotProduct_stdGaussian {κ : Type*} [Fintype κ] {u : κ → ℝ}
    (hu : dotProduct u u = 1) (T : ℝ) :
    Integrable
      (fun r : EuclideanSpace ℝ κ ↦
        if T < |dotProduct u r.ofLp| then (dotProduct u r.ofLp) ^ 2 else 0)
      (stdGaussian (EuclideanSpace ℝ κ)) := by
  refine (integrable_sq_dotProduct_stdGaussian hu).mono' ?_ (ae_of_all _ fun r ↦ ?_)
  · have hcont := continuous_dotProduct_ofLp u
    exact (Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hcont.measurable))
      (hcont.measurable.pow_const 2) measurable_const).aestronglyMeasurable
  · split_ifs
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
    · rw [norm_zero]; exact sq_nonneg _

private lemma integral_tail_sq_dotProduct_le {κ : Type*} [Fintype κ] {u : κ → ℝ}
    (hu : dotProduct u u = 1) {T : ℝ} (hT : 1 ≤ T) :
    ∫ r : EuclideanSpace ℝ κ, (if T < |dotProduct u r.ofLp| then (dotProduct u r.ofLp) ^ 2 else 0)
      ∂(stdGaussian (EuclideanSpace ℝ κ)) ≤
      (T ^ 2 + 2 * T + 2) * Real.exp (-T ^ 2 / 2) := by
  have hf_meas : Measurable (fun x : ℝ ↦ if T < |x| then x ^ 2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurable_id.pow_const 2) measurable_const
  have hint := integral_map (aemeasurable_dotProduct_stdGaussian u) hf_meas.aestronglyMeasurable
  rw [stdGaussian_map_dotProduct hu] at hint
  exact hint.symm.le.trans (gaussianReal_tail_sq_le hT)

private lemma abs_mul_le_weighted_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    |a * b| ≤ (c / 2) * a ^ 2 + (2 * c)⁻¹ * b ^ 2 := by
  have hdiv : 0 ≤ ((c * |a| - |b|) ^ 2) / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
  have halg : ((c * |a| - |b|) ^ 2) / (2 * c) =
      (c / 2) * a ^ 2 + (2 * c)⁻¹ * b ^ 2 - |a * b| := by
    rw [abs_mul, sub_sq, mul_pow, sq_abs, sq_abs]; have hc0 : c ≠ 0 := hc.ne'; field_simp; ring
  linarith

private lemma log_tail_poly_le {n : ℝ} (hn : 2 ≤ n) :
    let T := √(28 * Real.log n)
    1 ≤ T ∧ (T ^ 2 + 2 * T + 2) * Real.exp (-T ^ 2 / 2) ≤ (n ^ 6)⁻¹ := by
  intro T; have hn_pos : 0 < n := by positivity
  have hlog_n : (0.6931471803 : ℝ) < Real.log n :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) hn)
  have hT : 1 ≤ T := Real.one_le_sqrt.mpr (by linarith)
  have hT_sq : T ^ 2 = 28 * Real.log n := Real.sq_sqrt (by positivity)
  have hpoly : T ^ 2 + 2 * T + 2 ≤ n ^ 8 := by
    have hT_le_sq : T ≤ T ^ 2 := by nlinarith
    have hlog_le : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn_pos
    have hn7 : (85 : ℝ) ≤ n ^ 7 := by
      have hpow : (2 : ℝ) ^ 7 ≤ n ^ 7 := pow_le_pow_left₀ (by norm_num) hn 7
      norm_num at hpow; linarith
    have h85 : 85 * n ≤ n ^ 8 := (mul_le_mul_of_nonneg_right hn7 hn_pos.le).trans_eq (by ring)
    linarith
  have harg : -T ^ 2 / 2 = -(((14 : ℕ) : ℝ) * Real.log n) := by rw [hT_sq]; norm_num; ring
  rw [harg, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn_pos]
  exact ⟨hT, (mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq (by field_simp)⟩

private lemma abs_integral_clampUnit_mul_sub_le {κ : Type*} [Fintype κ] {u v : κ → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) {n : ℝ} (hn : 2 ≤ n) :
    let T := √(28 * Real.log n)
    |∫ r : EuclideanSpace ℝ κ, clampUnit (dotProduct u r.ofLp / T) *
      clampUnit (dotProduct v r.ofLp / T) ∂(stdGaussian (EuclideanSpace ℝ κ)) -
      dotProduct u v / T ^ 2| ≤ 2 * (n ^ 3)⁻¹ := by
  intro T; have hn_pos : 0 < n := by positivity
  obtain ⟨hT, htail_n⟩ := log_tail_poly_le hn
  let a : EuclideanSpace ℝ κ → ℝ := fun r ↦ clampUnit (dotProduct u r.ofLp / T)
  let b : EuclideanSpace ℝ κ → ℝ := fun r ↦ clampUnit (dotProduct v r.ofLp / T)
  let a₀ : EuclideanSpace ℝ κ → ℝ := fun r ↦ dotProduct u r.ofLp / T
  let b₀ : EuclideanSpace ℝ κ → ℝ := fun r ↦ dotProduct v r.ofLp / T
  have hab_int := integrable_clampUnit_mul u v T
  have ha0b0_pt : (fun r : EuclideanSpace ℝ κ ↦ a₀ r * b₀ r) =
      fun r ↦ (T ^ 2)⁻¹ * (dotProduct u r.ofLp * dotProduct v r.ofLp) := by
    ext r; simp only [a₀, b₀]; ring
  have ha0b0_int : Integrable (fun r : EuclideanSpace ℝ κ ↦ a₀ r * b₀ r)
      (stdGaussian (EuclideanSpace ℝ κ)) := by
    rw [ha0b0_pt]; exact (integrable_dotProduct_mul_stdGaussian hu hv).const_mul _
  have ha0b0_exp : ∫ r : EuclideanSpace ℝ κ, a₀ r * b₀ r ∂(stdGaussian (EuclideanSpace ℝ κ)) =
      dotProduct u v / T ^ 2 := by
    rw [ha0b0_pt, integral_const_mul, integral_dotProduct_mul_stdGaussian hu hv]; ring
  rw [← ha0b0_exp, ← integral_sub hab_int ha0b0_int]
  let tailU : EuclideanSpace ℝ κ → ℝ :=
    fun r ↦ if T < |dotProduct u r.ofLp| then (dotProduct u r.ofLp) ^ 2 else 0
  let tailV : EuclideanSpace ℝ κ → ℝ :=
    fun r ↦ if T < |dotProduct v r.ofLp| then (dotProduct v r.ofLp) ^ 2 else 0
  let bound : EuclideanSpace ℝ κ → ℝ := fun r ↦
    ((n ^ 3 / 2) * tailU r + (2 * n ^ 3)⁻¹) + ((n ^ 3 / 2) * tailV r + (2 * n ^ 3)⁻¹ * (a₀ r) ^ 2)
  have htu_int := integrable_tail_sq_dotProduct_stdGaussian hu T
  have htv_int := integrable_tail_sq_dotProduct_stdGaussian hv T
  have ha0_sq_pt : (fun r : EuclideanSpace ℝ κ ↦ (a₀ r) ^ 2) =
      fun r ↦ (T ^ 2)⁻¹ * (dotProduct u r.ofLp) ^ 2 := by
    ext r; simp only [a₀]; ring
  have ha0_sq_int : Integrable (fun r : EuclideanSpace ℝ κ ↦ (a₀ r) ^ 2)
      (stdGaussian (EuclideanSpace ℝ κ)) := by
    rw [ha0_sq_pt]; exact (integrable_sq_dotProduct_stdGaussian hu).const_mul _
  have hbound_int : Integrable bound (stdGaussian (EuclideanSpace ℝ κ)) :=
    ((htu_int.const_mul _).add (integrable_const _)).add
      ((htv_int.const_mul _).add (ha0_sq_int.const_mul _))
  have hpt_le : ∀ r : EuclideanSpace ℝ κ, |a r * b r - a₀ r * b₀ r| ≤ bound r := fun r ↦ by
    have hn3 : 0 < n ^ 3 := by positivity
    have h1 := abs_mul_le_weighted_sq hn3 (a r - a₀ r) (b r)
    have h2 : |a₀ r * (b r - b₀ r)| ≤
        (n ^ 3 / 2) * (b r - b₀ r) ^ 2 + (2 * n ^ 3)⁻¹ * (a₀ r) ^ 2 := by
      rw [mul_comm]; exact abs_mul_le_weighted_sq hn3 _ _
    have hsplit : a r * b r - a₀ r * b₀ r = (a r - a₀ r) * b r + a₀ r * (b r - b₀ r) := by ring
    have hb1 : |b r| ≤ 1 := abs_clampUnit_le_one (dotProduct v r.ofLp / T)
    have hbsq : (b r) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (b r), sq_abs (b r)]
    have h1w := mul_le_mul_of_nonneg_left (clampUnit_sub_sq_le hT (x := dotProduct u r.ofLp))
      (by positivity : 0 ≤ n ^ 3 / 2)
    have h2w := mul_le_mul_of_nonneg_left (clampUnit_sub_sq_le hT (x := dotProduct v r.ofLp))
      (by positivity : 0 ≤ n ^ 3 / 2)
    have hbw : (2 * n ^ 3)⁻¹ * (b r) ^ 2 ≤ (2 * n ^ 3)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_left hbsq (by positivity : 0 ≤ (2 * n ^ 3)⁻¹)
    calc |a r * b r - a₀ r * b₀ r|
      _ ≤ |(a r - a₀ r) * b r| + |a₀ r * (b r - b₀ r)| := by rw [hsplit]; exact abs_add_le _ _
      _ ≤ ((n ^ 3 / 2) * (a r - a₀ r) ^ 2 + (2 * n ^ 3)⁻¹ * (b r) ^ 2) +
          ((n ^ 3 / 2) * (b r - b₀ r) ^ 2 + (2 * n ^ 3)⁻¹ * (a₀ r) ^ 2) := add_le_add h1 h2
      _ ≤ bound r := by dsimp only [bound]; linarith
  have ha0_sq_val :
      ∫ r : EuclideanSpace ℝ κ, (a₀ r) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ κ)) ≤ 1 := by
    rw [ha0_sq_pt, integral_const_mul, integral_sq_dotProduct_stdGaussian hu, mul_one]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hint_le := integral_mono (hab_int.sub ha0b0_int).abs hbound_int hpt_le
  have hlhs : ∫ r : EuclideanSpace ℝ κ, (n ^ 3 / 2) * tailU r + (2 * n ^ 3)⁻¹
      ∂(stdGaussian (EuclideanSpace ℝ κ)) =
      (n ^ 3 / 2) * ∫ r : EuclideanSpace ℝ κ, tailU r ∂(stdGaussian (EuclideanSpace ℝ κ)) +
        (2 * n ^ 3)⁻¹ := by
    rw [integral_add (htu_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hrhs : ∫ r : EuclideanSpace ℝ κ, (n ^ 3 / 2) * tailV r + (2 * n ^ 3)⁻¹ * (a₀ r) ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ κ)) =
      (n ^ 3 / 2) * ∫ r : EuclideanSpace ℝ κ, tailV r ∂(stdGaussian (EuclideanSpace ℝ κ)) +
      (2 * n ^ 3)⁻¹ * ∫ r : EuclideanSpace ℝ κ, (a₀ r) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
    rw [integral_add (htv_int.const_mul _) (ha0_sq_int.const_mul _), integral_const_mul,
      integral_const_mul]
  have hlin : ∫ r : EuclideanSpace ℝ κ, bound r ∂(stdGaussian (EuclideanSpace ℝ κ)) =
      ((n ^ 3 / 2) * ∫ r : EuclideanSpace ℝ κ, tailU r ∂(stdGaussian (EuclideanSpace ℝ κ)) +
          (2 * n ^ 3)⁻¹) +
        ((n ^ 3 / 2) * ∫ r : EuclideanSpace ℝ κ, tailV r ∂(stdGaussian (EuclideanSpace ℝ κ)) +
          (2 * n ^ 3)⁻¹ * ∫ r : EuclideanSpace ℝ κ, (a₀ r) ^ 2
            ∂(stdGaussian (EuclideanSpace ℝ κ))) :=
    (integral_add (f := fun r ↦ (n ^ 3 / 2) * tailU r + (2 * n ^ 3)⁻¹)
      (g := fun r ↦ (n ^ 3 / 2) * tailV r + (2 * n ^ 3)⁻¹ * (a₀ r) ^ 2)
      ((htu_int.const_mul _).add (integrable_const _))
      ((htv_int.const_mul _).add (ha0_sq_int.const_mul _))).trans (by rw [hlhs, hrhs])
  have hcomb : ((n ^ 3 / 2) * (n ^ 6)⁻¹ + (2 * n ^ 3)⁻¹) +
      ((n ^ 3 / 2) * (n ^ 6)⁻¹ + (2 * n ^ 3)⁻¹ * 1) = 2 * (n ^ 3)⁻¹ := by field_simp; ring
  have hterm1 := mul_le_mul_of_nonneg_left
    ((integral_tail_sq_dotProduct_le hu hT).trans htail_n) (by positivity : 0 ≤ n ^ 3 / 2)
  have hterm2 := mul_le_mul_of_nonneg_left
    ((integral_tail_sq_dotProduct_le hv hT).trans htail_n) (by positivity : 0 ≤ n ^ 3 / 2)
  have hterm3 := mul_le_mul_of_nonneg_left ha0_sq_val (by positivity : 0 ≤ (2 * n ^ 3)⁻¹)
  exact abs_integral_le_integral_abs.trans (hint_le.trans (by linarith))

private lemma quad_dotProduct_eq_sum {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (W *ᵥ v) = ∑ i : ι, ∑ j : ι, W i j * (v i * v j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_mulVec_update_zeroDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hdiagW : ∀ i, W i i = 0) (x : ι → ℝ) (v : ι) (t : ℝ) :
    Function.update x v t ⬝ᵥ (W *ᵥ Function.update x v t) =
      ((1 - t) / 2) * (Function.update x v (-1) ⬝ᵥ (W *ᵥ Function.update x v (-1))) +
        ((1 + t) / 2) * (Function.update x v 1 ⬝ᵥ (W *ᵥ Function.update x v 1)) := by
  let x₀ := Function.update x v 0
  let e : ι → ℝ := Pi.single v 1
  have hxt : Function.update x v t = x₀ + t • e := by
    ext u; by_cases huv : u = v <;> simp [x₀, e, huv]
  have hxm : Function.update x v (-1) = x₀ + (-1 : ℝ) • e := by
    ext u; by_cases huv : u = v <;> simp [x₀, e, huv]
  have hxp : Function.update x v 1 = x₀ + (1 : ℝ) • e := by
    ext u; by_cases huv : u = v <;> simp [x₀, e, huv]
  have he : e ⬝ᵥ (W *ᵥ e) = 0 := by
    change Pi.single v (1 : ℝ) ⬝ᵥ (W *ᵥ Pi.single v 1) = 0
    rw [Matrix.mulVec_single_one]
    exact Finset.sum_eq_zero fun u _ ↦ by
      by_cases huv : u = v
      · subst huv; simp [hdiagW u]
      · simp [huv]
  rw [hxt, hxm, hxp]
  simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, he, mul_zero, add_zero]
  ring

private lemma dotProduct_mulVec_le_of_mem_Icc_subset_zeroDiag {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hdiagW : ∀ i, W i i = 0) {B : ℝ}
    (hcut : ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ (W *ᵥ σ) ≤ B) (s : Finset ι) :
    ∀ x : ι → ℝ, (∀ v ∈ s, x v ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ v ∉ s, x v = 1 ∨ x v = -1) → x ⬝ᵥ (W *ᵥ x) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hx1
    exact hcut x fun v ↦ hx1 v (Finset.notMem_empty v)
  | @insert v s hv ih =>
    intro x hxIcc hx1
    have hv_mem : x v ∈ Set.Icc (-1 : ℝ) 1 := hxIcc v (Finset.mem_insert_self v s)
    have hupd : ∀ t : ℝ, (t = 1 ∨ t = -1) →
        Function.update x v t ⬝ᵥ (W *ᵥ Function.update x v t) ≤ B := fun t ht ↦
      ih (Function.update x v t)
        (fun u hu ↦ by
          rw [Function.update_of_ne (by rintro rfl; exact hv hu)]
          exact hxIcc u (Finset.mem_insert_of_mem hu))
        (fun u hu ↦ by
          by_cases huv : u = v
          · subst huv; simpa using ht
          · rw [Function.update_of_ne huv]
            exact hx1 u (fun hm ↦ hu ((Finset.mem_insert.mp hm).resolve_left huv)))
    have hcalc : Function.update x v (x v) ⬝ᵥ (W *ᵥ Function.update x v (x v)) ≤ B := by
      rw [dotProduct_mulVec_update_zeroDiag hdiagW]
      have hm1 : 0 ≤ (1 - x v) / 2 := by linarith [hv_mem.2]
      have hp1 : 0 ≤ (1 + x v) / 2 := by linarith [hv_mem.1]
      calc ((1 - x v) / 2) * _ + ((1 + x v) / 2) * _
          ≤ ((1 - x v) / 2) * B + ((1 + x v) / 2) * B :=
            add_le_add (mul_le_mul_of_nonneg_left (hupd (-1) (Or.inr rfl)) hm1)
              (mul_le_mul_of_nonneg_left (hupd 1 (Or.inl rfl)) hp1)
        _ = B := by ring
    simpa [Function.update_eq_self] using hcalc

private lemma dotProduct_mulVec_le_of_mem_Icc_zeroDiag {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hdiagW : ∀ i, W i i = 0) {B : ℝ}
    (hcut : ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ (W *ᵥ σ) ≤ B)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    x ⬝ᵥ (W *ᵥ x) ≤ B :=
  dotProduct_mulVec_le_of_mem_Icc_subset_zeroDiag hdiagW hcut Finset.univ x (fun v _ ↦ hx v)
    (fun v hv ↦ absurd (Finset.mem_univ v) hv)

/-- **Charikar–Wirth Primal SDP Rounding Bound (2004)**: if `W` is a zero-diagonal matrix with
entries in `[-1, 1]` and binary quadratic form bounded above by `B` on `{-1, 1}^ι`, then every
positive semidefinite matrix `X` with unit diagonal satisfies
`(Wᵀ * X).trace ≤ 28 * Real.log (Fintype.card ι) * (B + 2)` (when `2 ≤ Fintype.card ι`). -/
theorem trace_mul_le_of_posSemidef_diag_eq_one {ι : Type*} [Fintype ι]
    (hn : 2 ≤ Fintype.card ι) {W X : Matrix ι ι ℝ}
    (hdiagW : ∀ i, W i i = 0) (hbd : ∀ i j, |W i j| ≤ 1) (hX : X.PosSemidef)
    (hdiagX : ∀ i, X i i = 1) {B : ℝ}
    (hcut : ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ (W *ᵥ σ) ≤ B) :
    (Wᵀ * X).trace ≤ 28 * Real.log (Fintype.card ι : ℝ) * (B + 2) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_real : 2 ≤ n := by change (2 : ℝ) ≤ (Fintype.card ι : ℝ); exact_mod_cast hn
  have hn_pos : 0 < n := by positivity
  obtain ⟨hT, _⟩ := log_tail_poly_le hn_real; set T : ℝ := √(28 * Real.log n)
  have hT_sq : T ^ 2 = 28 * Real.log n := Real.sq_sqrt (by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hn_real])
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hX
  have hA_tr : X = Aᵀ * A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  let u : ι → (ι → ℝ) := fun i k ↦ A k i
  have hu_dot : ∀ i j : ι, dotProduct (u i) (u j) = X i j := fun i j ↦ by
    rw [hA_tr]; simp [u, Matrix.mul_apply, dotProduct]
  have hu_unit : ∀ i : ι, dotProduct (u i) (u i) = 1 := fun i ↦ (hu_dot i i).trans (hdiagX i)
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  let y : EuclideanSpace ℝ ι → (ι → ℝ) := fun r i ↦ clampUnit (dotProduct (u i) r.ofLp / T)
  have hy_pair_int : ∀ i j : ι,
      Integrable (fun r : EuclideanSpace ℝ ι ↦ y r i * y r j) μ :=
    fun i j ↦ integrable_clampUnit_mul (u i) (u j) T
  have hquad_pt : (fun r : EuclideanSpace ℝ ι ↦ y r ⬝ᵥ (W *ᵥ y r)) =
      fun r ↦ ∑ i : ι, ∑ j : ι, W i j * (y r i * y r j) :=
    funext fun r ↦ quad_dotProduct_eq_sum W _
  have hquad_int : Integrable (fun r : EuclideanSpace ℝ ι ↦ y r ⬝ᵥ (W *ᵥ y r)) μ := by
    rw [hquad_pt]; exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hy_pair_int i j).const_mul (W i j)
  have hquad_exp : ∫ r : EuclideanSpace ℝ ι, y r ⬝ᵥ (W *ᵥ y r) ∂μ =
      ∑ i : ι, ∑ j : ι, W i j * ∫ r : EuclideanSpace ℝ ι, y r i * y r j ∂μ := by
    rw [hquad_pt, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hy_pair_int i j).const_mul (W i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hy_pair_int i j).const_mul (W i j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (W i j) _
  have hquad_le_B : ∫ r : EuclideanSpace ℝ ι, y r ⬝ᵥ (W *ᵥ y r) ∂μ ≤ B :=
    (integral_mono hquad_int (integrable_const B) fun r ↦
      dotProduct_mulVec_le_of_mem_Icc_zeroDiag hdiagW hcut fun i ↦ clampUnit_mem_Icc _).trans_eq
      (by simp [μ])
  have htrace_eq : (Wᵀ * X).trace / T ^ 2 = ∑ i : ι, ∑ j : ι, W i j * (X i j / T ^ 2) := by
    rw [show (Wᵀ * X).trace = ∑ i : ι, ∑ j : ι, W i j * X i j by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm], Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hgap : |(Wᵀ * X).trace / T ^ 2 - ∫ r : EuclideanSpace ℝ ι, y r ⬝ᵥ (W *ᵥ y r) ∂μ| ≤ 2 := by
    rw [htrace_eq, hquad_exp, show (∑ i : ι, ∑ j : ι, W i j * (X i j / T ^ 2)) -
        ∑ i : ι, ∑ j : ι, W i j * ∫ r : EuclideanSpace ℝ ι, y r i * y r j ∂μ =
        ∑ i : ι, ∑ j : ι,
          W i j * (X i j / T ^ 2 - ∫ r : EuclideanSpace ℝ ι, y r i * y r j ∂μ) by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    calc |∑ i : ι, ∑ j : ι, W i j * (X i j / T ^ 2 - ∫ r : EuclideanSpace ℝ ι, y r i * y r j ∂μ)|
      _ ≤ ∑ i : ι, |∑ j : ι,
            W i j * (X i j / T ^ 2 - ∫ r : EuclideanSpace ℝ ι, y r i * y r j ∂μ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι,
            |W i j * (X i j / T ^ 2 - ∫ r : EuclideanSpace ℝ ι, y r i * y r j ∂μ)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, 1 * (2 * (n ^ 3)⁻¹) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hdiff := abs_integral_clampUnit_mul_sub_le (hu_unit i) (hu_unit j) hn_real
          rw [hu_dot i j] at hdiff; rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hbd i j) hdiff (abs_nonneg _) (by positivity)
      _ = n ^ 2 * (2 * (n ^ 3)⁻¹) := by
          simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change n * (n * (2 * (n ^ 3)⁻¹)) = _; ring
      _ ≤ 2 := by rw [show n ^ 2 * (2 * (n ^ 3)⁻¹) =
        2 / n by field_simp, div_le_iff₀ hn_pos]; linarith
  have htrace_div : (Wᵀ * X).trace / T ^ 2 ≤ B + 2 := by linarith [(abs_le.mp hgap).2]
  have hfin : (Wᵀ * X).trace ≤ T ^ 2 * (B + 2) := by
    rw [div_le_iff₀ (by positivity)] at htrace_div; linarith
  rwa [hT_sq] at hfin

/-! ### 3. Dual Charikar–Wirth SDP Certificate via Slater Strong Duality -/

private noncomputable def diagLinearCLM (ι : Type*) [Fintype ι] :
    Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ι :=
  let L : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun X ↦ WithLp.toLp 2 fun i ↦ X.toMatrix i i
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  { toLinearMap := L, cont := L.continuous_of_finiteDimensional }

private lemma diagLinearCLM_apply {ι : Type*} [Fintype ι]
    (X : Matrix.SymmFrobenius ι) (i : ι) : (diagLinearCLM ι X).ofLp i = X.toMatrix i i := rfl

private lemma adjoint_diagLinearCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : EuclideanSpace ℝ ι) :
    (diagLinearCLM ι).adjoint y =
      Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal y.ofLp) (Matrix.isSymm_diagonal y.ofLp) := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, Matrix.SymmFrobenius.inner_eq_trace_mul,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  have hlhs : inner ℝ (diagLinearCLM ι X) y = ∑ i : ι, X.toMatrix i i * y.ofLp i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [diagLinearCLM_apply, RCLike.inner_apply, mul_comm]
  have hrhs : (X.toMatrix * Matrix.diagonal y.ofLp).trace =
      ∑ i : ι, X.toMatrix i i * y.ofLp i := by simp [Matrix.trace, Matrix.mul_diagonal]
  exact hlhs.trans hrhs.symm

private lemma toMatrix_neg_sub_adjoint_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (y : EuclideanSpace ℝ ι) :
    (-Matrix.SymmFrobenius.ofIsSymm W hW - (diagLinearCLM ι).adjoint y).toMatrix =
      Matrix.diagonal (-y.ofLp) - W := by
  rw [map_sub, map_neg, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    adjoint_diagLinearCLM, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply, Pi.neg_apply]
  split_ifs <;> ring

private lemma posDef_diagonal_sub_of_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (hbd : ∀ i j, |W i j| ≤ 1) :
    (Matrix.diagonal (fun _ : ι ↦ (Fintype.card ι : ℝ) + 1) - W).PosDef := by
  have hsymm : (Matrix.diagonal (fun _ : ι ↦ (Fintype.card ι : ℝ) + 1) - W).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_diagonal _).sub (Matrix.isHermitian_iff_isSymm.mp hW))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hsum_pos : 0 < ∑ i : ι, x i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hquad : x ⬝ᵥ ((Matrix.diagonal (fun _ : ι ↦ (Fintype.card ι : ℝ) + 1) - W) *ᵥ x) =
      ((Fintype.card ι : ℝ) + 1) * ∑ i : ι, x i ^ 2 - x ⬝ᵥ (W *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : x ⬝ᵥ (W *ᵥ x) ≤ (∑ i : ι, |x i|) ^ 2 := calc
    x ⬝ᵥ (W *ᵥ x) = ∑ i : ι, ∑ j : ι, W i j * (x i * x j) := quad_dotProduct_eq_sum W x
    _ ≤ ∑ i : ι, ∑ j : ι, |W i j| * (|x i| * |x j|) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ ∑ i : ι, ∑ j : ι, 1 * (|x i| * |x j|) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hbd i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ i : ι, |x i|) ^ 2 := by
        simp only [one_mul, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : (∑ i : ι, |x i|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2 := by
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (|x ·|)
  rw [star_trivial, hquad]; linarith

/-- **Charikar–Wirth Dual SDP Certificate (2004)**: if `W` is a symmetric zero-diagonal matrix
with entries in `[-1, 1]` and binary quadratic form bounded above by `B` on `{-1, 1}^ι`, then
there exists `y : ι → ℝ` such that `Matrix.diagonal y - W` is positive semidefinite and
`∑ i, y i ≤ 28 * Real.log (Fintype.card ι) * (B + 2)` (when `2 ≤ Fintype.card ι`). -/
theorem exists_diag_ge_of_bounded_zeroDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hdiagW : ∀ i, W i i = 0) (hbd : ∀ i j, |W i j| ≤ 1) {B : ℝ}
    (hcut : ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ (W *ᵥ σ) ≤ B) :
    ∃ y : ι → ℝ, (Matrix.diagonal y - W).PosSemidef ∧
      ∑ i, y i ≤ 28 * Real.log (Fintype.card ι : ℝ) * (B + 2) := by
  let K := ProperCone.psdCone ι; let A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ι :=
    diagLinearCLM ι
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let c := -(Matrix.SymmFrobenius.ofIsSymm W (Matrix.isHermitian_iff_isSymm.mp hW))
  have hP : K.HasPrimalSlater A b := by
    refine ⟨Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one, ?_, ?_⟩
    · rw [ProperCone.mem_interior_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact Matrix.PosDef.one
    · apply PiLp.ext; intro i; change (diagLinearCLM ι _).ofLp i =
      b.ofLp i; simp [diagLinearCLM_apply, b]
  have hD : K.HasDualSlater A c := by
    let y₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ -((Fintype.card ι : ℝ) + 1)
    refine ⟨y₀, ?_⟩
    rw [ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff,
      toMatrix_neg_sub_adjoint_diag,
      show -y₀.ofLp = fun _ : ι ↦ (Fintype.card ι : ℝ) + 1 by ext i; simp [y₀]]
    exact posDef_diagonal_sub_of_abs_le_one hW hbd
  obtain ⟨_, _, _, x, y, hxOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  have hx_mem := (ProperCone.isPrimalOptimal_iff.mp hxOpt).1
  have hy_mem := (ProperCone.isDualOptimal_iff.mp hyOpt).1
  let X : Matrix ι ι ℝ := x.toMatrix; let z : ι → ℝ := -y.ofLp
  have hX : X.PosSemidef := ProperCone.mem_psdCone_iff.mp hx_mem.1
  have hdiagX : ∀ i : ι, X i i = 1 := fun i ↦ by
    simpa [A, diagLinearCLM_apply, b,
      X] using congrArg (fun u : EuclideanSpace ℝ ι ↦ u.ofLp i) hx_mem.2
  have hslack : (c - A.adjoint y).toMatrix = Matrix.diagonal z - W :=
    toMatrix_neg_sub_adjoint_diag (Matrix.isHermitian_iff_isSymm.mp hW) y
  have hz_psd : (Matrix.diagonal z - W).PosSemidef := by
    rw [← hslack]
    exact ProperCone.mem_psdCone_iff.mp (by
      simpa only [K, ProperCone.innerDual_psdCone] using ProperCone.mem_dualFeasible_iff.mp hy_mem)
  have htr : (X * (Matrix.diagonal z - W)).trace = 0 := by
    rw [← hslack, ← Matrix.SymmFrobenius.inner_eq_trace_mul]; exact hcompl
  have hsum_eq : ∑ i : ι, z i = (Wᵀ * X).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at htr
    have hdiag_tr : (X * Matrix.diagonal z).trace = ∑ i : ι, z i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, hdiagX, one_mul]
    have hW_tr : (X * W).trace = (Wᵀ * X).trace := by
      rw [Matrix.trace_mul_comm, Matrix.isHermitian_iff_isSymm.mp hW]
    linarith
  exact ⟨z, hz_psd,
    hsum_eq ▸ trace_mul_le_of_posSemidef_diag_eq_one hn hdiagW hbd hX hdiagX hcut⟩

end PaperLib.Optimization
