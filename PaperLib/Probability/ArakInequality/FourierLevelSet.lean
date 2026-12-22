module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.ArakInequality.Concentration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier Level-Set Extraction and Multidimensional Fejér Packing

Provides reusable Euclidean Fourier, Esseen–Jensen–Fubini, level-set extraction, quadratic
torus-distance subadditivity, and multidimensional Fejér packing bounds on
`EuclideanSpace ℝ (Fin d)`, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.concFunc_weightedSumLaw_le_integral_torusDist`: Esseen–Jensen–Fubini bound
  controlling `concFunc (weightedSumLaw μ a) 1` by the ball integral of
  `exp (-(4 * C₃) * ∑ k, torusDist ⟨u, a k⟩ ^ 2)`.
* `ProbabilityTheory.exists_levelSet_and_good_indices`: level-set extraction and Markov index
  selection from a lower bound on the torus-distance Laplace integral.
* `ProbabilityTheory.avg_torusDist_sq_sum_le`: quadratic subadditivity of the `S`-averaged squared
  torus distance for sums of vectors.
* `ProbabilityTheory.card_separated_le_of_avg_torusDist_sq_le`: multidimensional Fejér packing
  upper bound on `1`-separated finite sets whose pairwise differences have small `S`-averaged
  squared torus distance.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Elementary Trigonometric, Torus-Distance, and Scaling Helpers -/

section Helpers

private lemma setIntegral_closedBall_smul {d : ℕ} {s r : ℝ} (hs : s ≠ 0) (f : Euc d → ℝ) :
    ∫ t in Metric.closedBall (0 : Euc d) r, f (s • t) =
      (|s|⁻¹) ^ d * ∫ u in Metric.closedBall (0 : Euc d) (|s| * r), f u := by
  have hs_abs : 0 < |s| := abs_pos.mpr hs
  have h1 := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Euc d))
    ((Metric.closedBall (0 : Euc d) (|s| * r)).indicator f) s
  simp only [finrank_euclideanSpace_fin, abs_inv, abs_pow, smul_eq_mul] at h1
  have hind_eq : (fun x : Euc d ↦
      (Metric.closedBall (0 : Euc d) (|s| * r)).indicator f (s • x)) =
      (Metric.closedBall (0 : Euc d) r).indicator (fun x ↦ f (s • x)) := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : Euc d) r
    · have hsx : s • x ∈ Metric.closedBall (0 : Euc d) (|s| * r) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hx hs_abs.le
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hsx]
    · have hsx : s • x ∉ Metric.closedBall (0 : Euc d) (|s| * r) := by
        intro h
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] at h
        exact hx (Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]; exact le_of_mul_le_mul_left h hs_abs))
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hsx]
  rw [hind_eq, integral_indicator Metric.isClosed_closedBall.measurableSet,
    integral_indicator Metric.isClosed_closedBall.measurableSet] at h1
  simpa [inv_pow] using h1

private lemma norm_charFun_weightedSumLaw_le {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) (t : Euc d) :
    ‖charFun (weightedSumLaw μ a) t‖ ≤
      Real.exp (-(1 / 2 : ℝ) *
        ∫ z : ℝ, (∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k)))) ∂(symmLaw μ)) := by
  rw [charFun_weightedSumLaw, norm_prod]
  have hterm : ∀ k : Fin n, ‖charFun μ (inner ℝ (a k) t)‖ ≤
      Real.exp (-(1 / 2 : ℝ) *
        ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ)) := by
    intro k
    have hsq : ‖charFun μ (inner ℝ (a k) t)‖ ^ 2 =
        ∫ z : ℝ, Real.cos (inner ℝ (a k) t * z) ∂(symmLaw μ) := by
      have h1 := charFun_symmLaw μ (inner ℝ (a k) t)
      have h2 := charFun_symmLaw_eq_integral_cos μ (inner ℝ (a k) t)
      exact_mod_cast h1.symm.trans h2
    have hcos_eq : ∫ z : ℝ, Real.cos (inner ℝ (a k) t * z) ∂(symmLaw μ) =
        1 - ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ) := by
      have hint_cos : Integrable (fun z : ℝ ↦ Real.cos (inner ℝ (z • t) (a k))) (symmLaw μ) :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      rw [integral_sub (integrable_const 1) hint_cos, integral_const, probReal_univ, one_smul]
      have hcongr : ∫ z : ℝ, Real.cos (inner ℝ (a k) t * z) ∂(symmLaw μ) =
          ∫ z : ℝ, Real.cos (inner ℝ (z • t) (a k)) ∂(symmLaw μ) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [real_inner_smul_left, real_inner_comm t (a k), mul_comm]
      linarith
    have hexp_sq : ‖charFun μ (inner ℝ (a k) t)‖ ^ 2 ≤
        Real.exp (-∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ)) := by
      rw [hsq, hcos_eq]
      linarith [Real.add_one_le_exp
        (-∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ))]
    have hsqrt := Real.sqrt_le_sqrt hexp_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, ← Real.exp_mul] at hsqrt
    exact hsqrt.trans_eq (by congr 1; ring)
  calc ∏ k : Fin n, ‖charFun μ (inner ℝ (a k) t)‖
      ≤ ∏ k : Fin n, Real.exp (-(1 / 2 : ℝ) *
          ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hterm k
    _ = Real.exp (-(1 / 2 : ℝ) *
          ∑ k : Fin n, ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ = Real.exp (-(1 / 2 : ℝ) *
          ∫ z : ℝ, (∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k)))) ∂(symmLaw μ)) := by
        congr 2
        refine (integral_finsetSum Finset.univ fun k _ ↦ ?_).symm
        exact (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one (inner ℝ (z • t) (a k))])]
          linarith [Real.neg_one_le_cos (inner ℝ (z • t) (a k))])

private lemma one_sub_cos_two_pi_eq_two_sin_sq (r : ℝ) :
    1 - Real.cos (2 * Real.pi * r) = 2 * Real.sin (Real.pi * (r - round r)) ^ 2 := by
  set x : ℝ := r - round r
  have hr : 2 * Real.pi * r = 2 * Real.pi * x + (round r : ℤ) * (2 * Real.pi) := by
    simp only [x]; ring
  rw [hr, Real.cos_add_int_mul_two_pi]
  have h2 : Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 - 1 := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]

private lemma eight_mul_torusDist_sq_le_one_sub_cos (r : ℝ) :
    8 * torusDist r ^ 2 ≤ 1 - Real.cos (2 * Real.pi * r) := by
  rw [one_sub_cos_two_pi_eq_two_sin_sq, torusDist_def]
  set x : ℝ := r - round r
  have hx_le : |x| ≤ 1 / 2 := abs_sub_round r
  have hθ_nn : 0 ≤ Real.pi * |x| := mul_nonneg Real.pi_pos.le (abs_nonneg x)
  have hθ_le : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_ge : 2 * |x| ≤ Real.sin (Real.pi * |x|) := by
    have h := Real.mul_le_sin hθ_nn hθ_le
    rwa [show 2 / Real.pi * (Real.pi * |x|) = 2 * |x| by field_simp [Real.pi_ne_zero]] at h
  have hsin_sq : Real.sin (Real.pi * |x|) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have hsq : (2 * |x|) ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    rw [← hsin_sq]; exact pow_le_pow_left₀ (by positivity) hsin_ge 2
  have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith

private lemma one_sub_cos_le_twenty_mul_torusDist_sq (r : ℝ) :
    1 - Real.cos (2 * Real.pi * r) ≤ 20 * torusDist r ^ 2 := by
  rw [one_sub_cos_two_pi_eq_two_sin_sq, torusDist_def]
  set x : ℝ := r - round r
  have hsq : Real.sin (Real.pi * x) ^ 2 ≤ (Real.pi * x) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := Real.pi * x)) 2
    rwa [sq_abs, sq_abs] at h
  have hpi : 2 * Real.pi ^ 2 ≤ 20 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hx_sq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg x]

private lemma torusDist_sum_le {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    torusDist (∑ i ∈ s, r i) ≤ ∑ i ∈ s, torusDist (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusDist_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [torusDist_add_le (r a) (∑ i ∈ s, r i)]

private lemma sinc_ge_two_div_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc θ := by
  by_cases h0 : θ = 0
  · subst h0; rw [Real.sinc_zero, div_le_one Real.pi_pos]; exact Real.two_le_pi
  · have habs_pos : 0 < |θ| := abs_pos.mpr h0
    have hsinc : Real.sinc θ = Real.sin |θ| / |θ| := by
      rw [Real.sinc_of_ne_zero h0]
      rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, Real.sin_neg, neg_div_neg_eq]
    rw [hsinc, le_div_iff₀ habs_pos]
    exact Real.mul_le_sin habs_pos.le hθ

private lemma mEuclideanFejerKernel_ge_on_ball {d : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    (hR : 0 < R) (hδR : δ ≤ 1 / (2 * R)) {u : Euc d} (hu : ‖u‖ ≤ R) :
    (4 * δ / Real.pi ^ 2) ^ d ≤
      PaperLib.Real.mEuclideanFejerKernel (fun _ : Fin d ↦ δ) (WithLp.ofLp u) := by
  rw [PaperLib.Real.mEuclideanFejerKernel_def]
  have hcoord : ∀ j : Fin d, 4 * δ / Real.pi ^ 2 ≤
      PaperLib.Real.euclideanFejerKernel δ ((WithLp.ofLp u) j) := fun j ↦ by
    rw [PaperLib.Real.euclideanFejerKernel_of_pos hδ]
    have huj : |(WithLp.ofLp u) j| ≤ R :=
      calc |(WithLp.ofLp u) j| = ‖u j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := PiLp.norm_apply_le u j
        _ ≤ R := hu
    have harg : |Real.pi * δ * (WithLp.ofLp u) j| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hδ]
      calc Real.pi * δ * |(WithLp.ofLp u) j|
          ≤ Real.pi * (1 / (2 * R)) * R :=
            mul_le_mul (mul_le_mul_of_nonneg_left hδR Real.pi_pos.le) huj (abs_nonneg _)
              (by positivity)
        _ = Real.pi / 2 := by field_simp [hR.ne']
    have hsq : (2 / Real.pi) ^ 2 ≤ Real.sinc (Real.pi * δ * (WithLp.ofLp u) j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (sinc_ge_two_div_pi harg) 2
    calc 4 * δ / Real.pi ^ 2 = δ * (2 / Real.pi) ^ 2 := by ring
      _ ≤ δ * Real.sinc (Real.pi * δ * (WithLp.ofLp u) j) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hδ.le
  calc (4 * δ / Real.pi ^ 2) ^ d = ∏ _j : Fin d, (4 * δ / Real.pi ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j : Fin d, PaperLib.Real.euclideanFejerKernel δ ((WithLp.ofLp u) j) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hcoord j

end Helpers

/-! ### 2. Esseen–Jensen–Fubini Torus-Distance Bound -/

section EsseenTorus

private lemma concFunc_one_le_integral_charFun {d : ℕ} (hd : 1 ≤ d)
    (F : Measure (Euc d)) [IsProbabilityMeasure F] :
    concFunc F 1 ≤ (4 * max 1 (Real.sqrt d)) ^ d *
      ∫ t in Metric.closedBall (0 : Euc d) 1, ‖charFun F t‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  set δ : ℝ := 1 / (2 * Real.pi * Real.sqrt d)
  have hδ_pos : 0 < δ := by positivity
  let T : Fin d → ℝ := fun _ ↦ δ
  have hT_pos : ∀ i, 0 < T i := fun _ ↦ hδ_pos
  set c : ℝ := (4 * δ / Real.pi ^ 2) ^ d
  have hc_pos : 0 < c := by positivity
  let K : Euc d → ℝ := fun v ↦ PaperLib.Real.mEuclideanFejerKernel T (WithLp.ofLp v)
  have hK_nn : ∀ v, 0 ≤ K v :=
    fun v ↦ PaperLib.Real.mEuclideanFejerKernel_nonneg T (WithLp.ofLp v)
  have hK_le : ∀ v, K v ≤ δ ^ d := fun v ↦ by
    simpa [K, T, Finset.prod_const] using
      PaperLib.Real.mEuclideanFejerKernel_le (fun _ ↦ hδ_pos.le) (WithLp.ofLp v)
  have hK_cont : Continuous K :=
    (PaperLib.Real.continuous_mEuclideanFejerKernel T).comp
      (EuclideanSpace.equiv (Fin d) ℝ).continuous
  refine concFunc_le_of_forall fun x ↦ ?_
  have hKy_int : Integrable (fun y : Euc d ↦ K (y - x)) F :=
    (integrable_const (δ ^ d)).mono'
      (hK_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hK_nn _)]; exact hK_le _)
  have hc_ball : c * F.real (Metric.closedBall x (1 / 2 : ℝ)) ≤ ∫ y : Euc d, K (y - x) ∂F := by
    have hδ_le_half : δ ≤ 1 / (2 * (1 : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : 1 ≤ Real.pi * Real.sqrt d := by nlinarith [Real.two_le_pi]
      linarith
    calc c * F.real (Metric.closedBall x (1 / 2 : ℝ))
        = ∫ _y in Metric.closedBall x (1 / 2 : ℝ), c ∂F := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Metric.closedBall x (1 / 2 : ℝ), K (y - x) ∂F :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top F _)) hKy_int.integrableOn
            Metric.isClosed_closedBall.measurableSet fun y hy ↦ by
              rw [Metric.mem_closedBall, dist_eq_norm] at hy
              exact mEuclideanFejerKernel_ge_on_ball hδ_pos zero_lt_one hδ_le_half (by linarith)
      _ ≤ ∫ y : Euc d, K (y - x) ∂F :=
          setIntegral_le_integral hKy_int (ae_of_all _ fun y ↦ hK_nn (y - x))
  let Φ : Euc d → (Fin d → ℝ) → ℂ := fun y ξ ↦
    (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, ((ξ j * (WithLp.ofLp (y - x)) j : ℝ) : ℂ))
  have hΦ_int : Integrable (Function.uncurry Φ) (F.prod volume) := by
    have hcont : Continuous (Function.uncurry Φ) := by
      have h1 : Continuous (fun p : Euc d × (Fin d → ℝ) ↦
          (PaperLib.Real.mEuclideanBartlettWeight T p.2 : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((PaperLib.Real.continuous_mEuclideanBartlettWeight T).comp continuous_snd)
      have h2 : Continuous (fun p : Euc d × (Fin d → ℝ) ↦
          ∑ j : Fin d, ((p.2 j * (WithLp.ofLp (p.1 - x)) j : ℝ) : ℂ)) := by
        refine continuous_finsetSum _ fun j _ ↦ Complex.continuous_ofReal.comp ?_
        exact ((continuous_apply j).comp continuous_snd).mul
          ((continuous_apply j).comp ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
            (continuous_fst.sub continuous_const)))
      exact h1.mul (Complex.continuous_exp.comp (continuous_const.mul h2))
    have hdom : Integrable
        (fun p : Euc d × (Fin d → ℝ) ↦ PaperLib.Real.mEuclideanBartlettWeight T p.2)
        (F.prod volume) :=
      ((integrable_const (1 : ℝ)).mul_prod
        (PaperLib.Real.integrable_mEuclideanBartlettWeight T)).congr
        (ae_of_all _ fun _ ↦ one_mul _)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have harg : 2 * Real.pi * Complex.I *
          ∑ j : Fin d, ((p.2 j * (WithLp.ofLp (p.1 - x)) j : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ j : Fin d, p.2 j * (WithLp.ofLp (p.1 - x)) j : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [Function.uncurry, Φ]
    rw [harg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T p.2)]
  have hfub : ((∫ y : Euc d, K (y - x) ∂F : ℝ) : ℂ) =
      ∫ ξ : Fin d → ℝ, (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
        Complex.exp (-(2 * Real.pi * ∑ j : Fin d, ξ j * (WithLp.ofLp x) j : ℝ) * Complex.I) *
        charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ) := by
    have hof : ((∫ y : Euc d, K (y - x) ∂F : ℝ) : ℂ) = ∫ y : Euc d, (K (y - x) : ℂ) ∂F :=
      (Complex.ofRealCLM.integral_comp_comm hKy_int).symm
    rw [hof]
    have hK_eq : ∀ y : Euc d, ((K (y - x) : ℝ) : ℂ) = ∫ ξ : Fin d → ℝ, Φ y ξ := fun y ↦ by
      have h :=
        (PaperLib.Real.integral_mEuclideanBartlettWeight_mul_cexp hT_pos
          (WithLp.ofLp (y - x))).symm
      simpa [K, Φ, Complex.ofReal_mul] using h
    simp_rw [hK_eq]
    rw [integral_integral_swap hΦ_int]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hsep : ∀ y : Euc d, Φ y ξ =
        ((PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
          Complex.exp (-(2 * Real.pi * ∑ j : Fin d, ξ j * (WithLp.ofLp x) j : ℝ) * Complex.I)) *
          Complex.exp ((inner ℝ y ((2 * Real.pi) • WithLp.toLp 2 ξ) : ℝ) * Complex.I) := fun y ↦ by
      have hinner : inner ℝ y ((2 * Real.pi) • WithLp.toLp 2 ξ) =
          2 * Real.pi * ∑ j : Fin d, ξ j * (WithLp.ofLp y) j := by
        rw [real_inner_smul_right, PiLp.inner_apply]; rfl
      simp only [Φ, mul_assoc]
      congr 1
      rw [← Complex.exp_add, hinner]
      congr 1
      have hsum : ∑ j : Fin d, ((ξ j * (WithLp.ofLp (y - x)) j : ℝ) : ℂ) =
          (∑ j : Fin d, ((ξ j * (WithLp.ofLp y) j : ℝ) : ℂ)) -
            ∑ j : Fin d, ((ξ j * (WithLp.ofLp x) j : ℝ) : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [PiLp.sub_apply, mul_sub, Complex.ofReal_sub]
      rw [hsum]; push_cast; ring
    simp_rw [hsep, integral_const_mul, charFun_apply]
  have hint_K_le : ∫ y : Euc d, K (y - x) ∂F ≤
      ∫ ξ : Fin d → ℝ,
        PaperLib.Real.mEuclideanBartlettWeight T ξ *
          ‖charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ := by
    have hnn : 0 ≤ ∫ y : Euc d, K (y - x) ∂F := integral_nonneg fun y ↦ hK_nn (y - x)
    calc ∫ y : Euc d, K (y - x) ∂F
        = ‖((∫ y : Euc d, K (y - x) ∂F : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∫ ξ : Fin d → ℝ, (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
            Complex.exp (-(2 * Real.pi * ∑ j : Fin d, ξ j * (WithLp.ofLp x) j : ℝ) * Complex.I) *
            charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ := by rw [hfub]
      _ ≤ ∫ ξ : Fin d → ℝ, ‖(PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
            Complex.exp (-(2 * Real.pi * ∑ j : Fin d, ξ j * (WithLp.ofLp x) j : ℝ) * Complex.I) *
            charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ : Fin d → ℝ,
            PaperLib.Real.mEuclideanBartlettWeight T ξ *
              ‖charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ := by
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T ξ),
            show -(2 * Real.pi * ∑ j : Fin d, ξ j * (WithLp.ofLp x) j : ℝ) * Complex.I =
              ((-(2 * Real.pi * ∑ j : Fin d, ξ j * (WithLp.ofLp x) j) : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp : ∫ ξ : Fin d → ℝ,
        PaperLib.Real.mEuclideanBartlettWeight T ξ *
          ‖charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ =
      ∫ u : Euc d,
        PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp u) *
          ‖charFun F ((2 * Real.pi) • u)‖ :=
    (hmp.integral_comp' (g := fun ξ : Fin d → ℝ ↦
      PaperLib.Real.mEuclideanBartlettWeight T ξ *
        ‖charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖)).symm
  have hball_small_int : Integrable
      ((Metric.closedBall (0 : Euc d) (1 / (2 * Real.pi))).indicator
        (fun u : Euc d ↦ ‖charFun F ((2 * Real.pi) • u)‖)) volume := by
    have hcont : Continuous (fun u : Euc d ↦ ‖charFun F ((2 * Real.pi) • u)‖) :=
      continuous_norm.comp
        ((continuous_charFun (μ := F)).comp (continuous_const_smul (2 * Real.pi)))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hbw_cf_int : Integrable
      (fun u : Euc d ↦
        PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp u) *
          ‖charFun F ((2 * Real.pi) • u)‖)
      volume := by
    have hbw_int : Integrable
        (fun u : Euc d ↦ PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp u))
        volume := by
      have hfun : (fun u : Euc d ↦ PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp u)) =
          PaperLib.Real.mEuclideanBartlettWeight T ∘
            (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm := by
        ext u; rfl
      rw [hfun]
      exact (hmp.integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
        (PaperLib.Real.integrable_mEuclideanBartlettWeight T)
    have hcont : Continuous (fun u : Euc d ↦
        PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp u) *
          ‖charFun F ((2 * Real.pi) • u)‖) :=
      ((PaperLib.Real.continuous_mEuclideanBartlettWeight T).comp
        (EuclideanSpace.equiv (Fin d) ℝ).continuous).mul
        (continuous_norm.comp
          ((continuous_charFun (μ := F)).comp (continuous_const_smul (2 * Real.pi))))
    refine hbw_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg _ _) (norm_nonneg _))]
    exact mul_le_of_le_one_right
      (PaperLib.Real.mEuclideanBartlettWeight_nonneg _ _) (norm_charFun_le_one _)
  have hpt_ind : ∀ u : Euc d,
      PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp u) *
          ‖charFun F ((2 * Real.pi) • u)‖ ≤
        (Metric.closedBall (0 : Euc d) (1 / (2 * Real.pi))).indicator
          (fun u : Euc d ↦ ‖charFun F ((2 * Real.pi) • u)‖) u := by
    intro u
    by_cases hall : ∀ j : Fin d, |(WithLp.ofLp u) j| ≤ δ
    · have hu_mem : u ∈ Metric.closedBall (0 : Euc d) (1 / (2 * Real.pi)) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖u‖ ^ 2 ≤ (1 / (2 * Real.pi)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin d, ‖u j‖ ^ 2
              ≤ ∑ _j : Fin d, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall j) 2
            _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const]
            _ = (1 / (2 * Real.pi)) ^ 2 := by
                simp only [δ, div_pow, one_pow, mul_pow, Real.sq_sqrt hd_pos.le]
                field_simp [hd_pos.ne', Real.pi_ne_zero]
        exact le_of_sq_le_sq hsq (by positivity)
      rw [Set.indicator_of_mem hu_mem]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (PaperLib.Real.mEuclideanBartlettWeight_le_one T _)
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hbw0 : PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp u) = 0 := by
        rw [PaperLib.Real.mEuclideanBartlettWeight_def]
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (PaperLib.Real.euclideanBartlettWeight_of_le_abs hj.le)
      rw [hbw0, zero_mul]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) u
  have hscaled : ∫ u : Euc d,
        PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp u) *
          ‖charFun F ((2 * Real.pi) • u)‖ ≤
      (2 * Real.pi)⁻¹ ^ d * ∫ t in Metric.closedBall (0 : Euc d) 1, ‖charFun F t‖ := by
    have h1 := integral_mono hbw_cf_int hball_small_int hpt_ind
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet] at h1
    have h2 := setIntegral_closedBall_smul (s := 2 * Real.pi) (r := 1 / (2 * Real.pi))
      (by positivity) (fun t : Euc d ↦ ‖charFun F t‖)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      mul_one_div_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at h2
    exact h1.trans_eq h2
  have hdiv : F.real (Metric.closedBall x (1 / 2 : ℝ)) ≤
      ((2 * Real.pi)⁻¹ ^ d / c) * ∫ t in Metric.closedBall (0 : Euc d) 1, ‖charFun F t‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hc_pos]
    exact hc_ball.trans (hint_K_le.trans (hcomp.le.trans hscaled))
  have hcoeff : (2 * Real.pi)⁻¹ ^ d / c ≤ (4 * max 1 (Real.sqrt d)) ^ d := by
    rw [max_eq_right hsqrt_ge_one]
    simp only [c, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have heq : (2 * Real.pi)⁻¹ / (4 * δ / Real.pi ^ 2) = (Real.pi ^ 2 / 4) * Real.sqrt d := by
      simp only [δ]; field_simp [Real.pi_ne_zero, hsqrt_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_lt_d2, Real.pi_pos]) hsqrt_pos.le
  exact hdiv.trans (mul_le_mul_of_nonneg_right hcoeff
    (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun _ _ ↦ norm_nonneg _))

/-- Esseen–Jensen–Fubini torus-distance upper bound for the concentration function of a weighted
sum of i.i.d. real random variables: if the symmetrized law places mass at least `C₃ > 0` on
`{x | C₁ < |x| ∧ |x| < C₂}`, then `concFunc (weightedSumLaw μ a) 1` is controlled by the integral
of `exp (-(4 * C₃) * ∑ k, torusDist ⟨u, a k⟩ ^ 2)` over `closedBall 0 (C₂ / (2 * π))`. -/
theorem concFunc_weightedSumLaw_le_integral_torusDist {d n : ℕ} (hd : 1 ≤ d)
    {C₁ C₂ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₃ : 0 < C₃)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : C₃ ≤ (symmLaw μ).real {x : ℝ | C₁ < |x| ∧ |x| < C₂})
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    concFunc (weightedSumLaw μ a) 1 ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (2 * Real.pi / C₁) ^ d *
        ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (C₂ / (2 * Real.pi)),
          Real.exp (-(4 * C₃) * ∑ k : Fin n, torusDist (inner ℝ u (a k)) ^ 2) := by
  let G : Measure ℝ := symmLaw μ
  let I : Set ℝ := {x : ℝ | C₁ < |x| ∧ |x| < C₂}
  have hI_meas : MeasurableSet I :=
    ((isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_abs continuous_const)).measurableSet
  have hp_pos : 0 < G.real I := lt_of_lt_of_le hC₃ hμ
  have hGI_ne_top : G I ≠ ⊤ := measure_ne_top G I
  have hGI_ne_zero : G I ≠ 0 := fun h0 ↦ by
    have : G.real I = 0 := by simp [Measure.real, h0]
    linarith
  let ν : Measure ℝ := (G I)⁻¹ • G.restrict I
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hGI_ne_zero hGI_ne_top⟩
  have hν_compl : ν Iᶜ = 0 := by
    simp only [ν, smul_apply, Measure.restrict_apply hI_meas.compl, Set.compl_inter_self,
      measure_empty, smul_eq_mul, mul_zero]
  let F : Euc d → ℝ → ℝ := fun t z ↦
    Real.exp (-(C₃ / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k))))
  have hF_cont : Continuous (Function.uncurry F) := by fun_prop
  have hF_nn : ∀ t z, 0 ≤ F t z := fun _ _ ↦ (Real.exp_pos _).le
  have hF_le_one : ∀ t z, F t z ≤ 1 := fun t z ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun k _ ↦ by linarith [Real.cos_le_one (inner ℝ (z • t) (a k))]))
  have hpt : ∀ t : Euc d, ‖charFun (weightedSumLaw μ a) t‖ ≤ ∫ z : ℝ, F t z ∂ν := by
    intro t
    let g : ℝ → ℝ := fun z ↦ ∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k)))
    have hg_cont : Continuous g := by fun_prop
    have hg_nn : ∀ z, 0 ≤ g z := fun z ↦
      Finset.sum_nonneg fun k _ ↦ by linarith [Real.cos_le_one (inner ℝ (z • t) (a k))]
    have hg_le : ∀ z, g z ≤ 2 * (n : ℝ) := fun z ↦ by
      calc g z ≤ ∑ _k : Fin n, (2 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [Real.neg_one_le_cos (inner ℝ (z • t) (a k))]
        _ = 2 * (n : ℝ) := by simp [mul_comm]
    have hg_int_G : Integrable g G :=
      (integrable_const (2 * (n : ℝ))).mono' hg_cont.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hg_nn z)]; exact hg_le z)
    have hg_int_ν : Integrable (fun z ↦ -(C₃ / 2) * g z) ν :=
      (integrable_const ((C₃ / 2) * (2 * (n : ℝ)))).mono'
        (continuous_const.mul hg_cont).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith),
            abs_of_nonneg (hg_nn z)]
          exact mul_le_mul_of_nonneg_left (hg_le z) (by linarith))
    have hF_int_ν : Integrable (fun z ↦ F t z) ν :=
      (integrable_const (1 : ℝ)).mono'
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hF_nn t z)]; exact hF_le_one t z)
    have hν_int_g : ∫ z : ℝ, g z ∂ν = (G.real I)⁻¹ * ∫ z in I, g z ∂G := by
      simp only [ν, integral_smul_measure, ENNReal.toReal_inv, Measure.real, smul_eq_mul]
    have hG_ge : C₃ * ∫ z : ℝ, g z ∂ν ≤ ∫ z : ℝ, g z ∂G := by
      calc C₃ * ∫ z : ℝ, g z ∂ν
          ≤ G.real I * ∫ z : ℝ, g z ∂ν :=
            mul_le_mul_of_nonneg_right hμ (integral_nonneg hg_nn)
        _ = ∫ z in I, g z ∂G := by
            rw [hν_int_g, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
        _ ≤ ∫ z : ℝ, g z ∂G := setIntegral_le_integral hg_int_G (ae_of_all _ hg_nn)
    have hjensen := convexOn_exp.map_integral_le continuousOn_exp isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hg_int_ν hF_int_ν
    calc ‖charFun (weightedSumLaw μ a) t‖
        ≤ Real.exp (-(1 / 2 : ℝ) * ∫ z : ℝ, g z ∂G) := norm_charFun_weightedSumLaw_le μ a t
      _ ≤ Real.exp (-(C₃ / 2) * ∫ z : ℝ, g z ∂ν) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (∫ z : ℝ, -(C₃ / 2) * g z ∂ν) := by rw [integral_const_mul]
      _ ≤ ∫ z : ℝ, F t z ∂ν := hjensen
  let B : Set (Euc d) := Metric.closedBall (0 : Euc d) 1
  have hB_fin : volume B < ⊤ := (isCompact_closedBall (0 : Euc d) 1).measure_lt_top
  let νB : Measure (Euc d) := volume.restrict B
  have : IsFiniteMeasure νB := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
  have hF_prod_int : Integrable (Function.uncurry F) (νB.prod ν) :=
    (integrable_const (1 : ℝ)).mono' hF_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (hF_nn p.1 p.2)]; exact hF_le_one p.1 p.2)
  have hcf_int : Integrable (fun t : Euc d ↦ ‖charFun (weightedSumLaw μ a) t‖) νB :=
    (integrable_const (1 : ℝ)).mono'
      (continuous_norm.comp (continuous_charFun (μ := weightedSumLaw μ a))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_charFun_le_one t)
  set L : ℝ := ∫ t in B, ‖charFun (weightedSumLaw μ a) t‖
  have hL_le : L ≤ ∫ z : ℝ, (∫ t in B, F t z) ∂ν :=
    (integral_mono hcf_int hF_prod_int.integral_prod_left hpt).trans_eq
      (integral_integral_swap hF_prod_int)
  have hinner_int : Integrable (fun z : ℝ ↦ ∫ t in B, F t z) ν :=
    hF_prod_int.integral_prod_right
  have hex_z₀ : ∃ z₀ ∈ I, L ≤ ∫ t in B, F t z₀ := by
    by_contra hnone
    push Not at hnone
    have hdiff_int : Integrable (fun z : ℝ ↦ L - ∫ t in B, F t z) ν :=
      (integrable_const L).sub hinner_int
    have hdiff_pos_ae : ∀ᵐ z ∂ν, 0 < L - ∫ t in B, F t z := by
      have hmem : ∀ᵐ z ∂ν, z ∈ I := by
        rw [ae_iff]; exact hν_compl
      filter_upwards [hmem] with z hz
      linarith [hnone z hz]
    have hsupp_pos : 0 < ν (Function.support (fun z : ℝ ↦ L - ∫ t in B, F t z)) := by
      have hνI : ν I = 1 := by
        simp only [ν, smul_apply, Measure.restrict_apply hI_meas, Set.inter_self, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hGI_ne_zero hGI_ne_top
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = ν I := hνI.symm
        _ ≤ ν (Function.support (fun z : ℝ ↦ L - ∫ t in B, F t z)) :=
            measure_mono fun z hz ↦ ne_of_gt (by linarith [hnone z hz])
    have hint_pos : 0 < ∫ z : ℝ, (L - ∫ t in B, F t z) ∂ν :=
      (integral_pos_iff_support_of_nonneg_ae (hdiff_pos_ae.mono fun _ h ↦ h.le) hdiff_int).mpr
        hsupp_pos
    rw [integral_sub (integrable_const L) hinner_int, integral_const, probReal_univ, one_smul]
      at hint_pos
    linarith
  obtain ⟨z₀, ⟨hC₁_lt, hlt_C₂⟩, hL_z₀⟩ := hex_z₀
  have hz₀_ne : z₀ ≠ 0 := abs_pos.mp (lt_trans hC₁ hC₁_lt)
  set s : ℝ := z₀ / (2 * Real.pi)
  have hs_ne : s ≠ 0 := div_ne_zero hz₀_ne (by positivity)
  have hs_abs : |s| = |z₀| / (2 * Real.pi) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  let Φ : Euc d → ℝ := fun u ↦
    Real.exp (-(C₃ / 2) * ∑ k : Fin n, (1 - Real.cos (2 * Real.pi * inner ℝ u (a k))))
  let Ψ : Euc d → ℝ := fun u ↦
    Real.exp (-(4 * C₃) * ∑ k : Fin n, torusDist (inner ℝ u (a k)) ^ 2)
  have hchg : ∫ t in B, F t z₀ =
      (|s|⁻¹) ^ d * ∫ u in Metric.closedBall (0 : Euc d) |s|, Φ u := by
    have heq : ∫ t in B, F t z₀ = ∫ t in Metric.closedBall (0 : Euc d) 1, Φ (s • t) := by
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun t _ ↦ ?_
      simp only [F, Φ]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2; rw [real_inner_smul_left, real_inner_smul_left]
      simp only [s]; field_simp [Real.pi_ne_zero]
    rw [heq, setIntegral_closedBall_smul hs_ne Φ, mul_one]
  have hΦ_le_Ψ : ∀ u : Euc d, Φ u ≤ Ψ u := fun u ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hsum : 8 * ∑ k : Fin n, torusDist (inner ℝ u (a k)) ^ 2 ≤
        ∑ k : Fin n, (1 - Real.cos (2 * Real.pi * inner ℝ u (a k))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ eight_mul_torusDist_sq_le_one_sub_cos _
    nlinarith
  have hΨ_cont : Continuous Ψ := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_torusDist.comp (continuous_id.inner continuous_const)).pow 2
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΨ_int_big : IntegrableOn Ψ (Metric.closedBall (0 : Euc d) (C₂ / (2 * Real.pi))) volume :=
    hΨ_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hΦ_int_small : IntegrableOn Φ (Metric.closedBall (0 : Euc d) |s|) volume :=
    hΦ_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hsub : Metric.closedBall (0 : Euc d) |s| ⊆
      Metric.closedBall (0 : Euc d) (C₂ / (2 * Real.pi)) := by
    refine Metric.closedBall_subset_closedBall ?_
    rw [hs_abs]; exact div_le_div_of_nonneg_right hlt_C₂.le (by positivity)
  have hint_le : ∫ u in Metric.closedBall (0 : Euc d) |s|, Φ u ≤
      ∫ u in Metric.closedBall (0 : Euc d) (C₂ / (2 * Real.pi)), Ψ u :=
    (setIntegral_mono_on hΦ_int_small (hΨ_int_big.mono_set hsub)
      Metric.isClosed_closedBall.measurableSet fun u _ ↦ hΦ_le_Ψ u).trans
      (setIntegral_mono_set hΨ_int_big (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hsub))
  have hjac_le : (|s|⁻¹) ^ d ≤ (2 * Real.pi / C₁) ^ d := by
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [hs_abs, inv_div]; exact div_le_div_of_nonneg_left (by positivity) hC₁ hC₁_lt.le
  calc concFunc (weightedSumLaw μ a) 1
      ≤ (4 * max 1 (Real.sqrt d)) ^ d * L :=
        concFunc_one_le_integral_charFun hd (weightedSumLaw μ a)
    _ ≤ (4 * max 1 (Real.sqrt d)) ^ d *
          ((|s|⁻¹) ^ d * ∫ u in Metric.closedBall (0 : Euc d) |s|, Φ u) := by
        rw [← hchg]; exact mul_le_mul_of_nonneg_left hL_z₀ (by positivity)
    _ ≤ (4 * max 1 (Real.sqrt d)) ^ d *
          ((2 * Real.pi / C₁) ^ d *
            ∫ u in Metric.closedBall (0 : Euc d) (C₂ / (2 * Real.pi)), Ψ u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hjac_le hint_le
            (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun _ _ ↦
              (Real.exp_pos _).le)
            (by positivity))
          (by positivity)
    _ = (4 * max 1 (Real.sqrt d)) ^ d * (2 * Real.pi / C₁) ^ d *
          ∫ u in Metric.closedBall (0 : Euc d) (C₂ / (2 * Real.pi)), Ψ u := by ring

end EsseenTorus

/-! ### 3. Level-Set Extraction and Markov Selection -/

section LevelSet

/-- Level-set extraction and Markov selection: from a lower bound on the Laplace-type torus
distance integral over `closedBall 0 R₀`, extract an integer level `1 ≤ m ≤ M₀` whose sublevel
set `S` has exponentially large volume and a large subset `V ⊆ Fin n` of size at least `n - n'`
whose coordinates have `S`-averaged squared torus distance at most `m / n'`. -/
theorem exists_levelSet_and_good_indices {d n : ℕ} {R₀ c₀ C_ess q n' : ℝ}
    (hR₀ : 0 < R₀) (hc₀ : 0 < c₀) (hC_ess : 0 < C_ess) (hq : 0 < q) (hn' : 0 < n')
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (hint : q ≤ C_ess * ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
      Real.exp (-c₀ * ∑ k : Fin n, torusDist (inner ℝ u (a k)) ^ 2)) :
    ∃ (m : ℕ) (V : Finset (Fin n)),
      1 ≤ m ∧
      m ≤ Nat.ceil ((1 / c₀) * max 0 (Real.log (2 * C_ess *
        MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀) / q))) + 1 ∧
      let S : Set (EuclideanSpace ℝ (Fin d)) :=
        {u ∈ Metric.closedBall 0 R₀ | ∑ k : Fin n, torusDist (inner ℝ u (a k)) ^ 2 ≤ (m : ℝ)}
      MeasurableSet S ∧
      (1 - Real.exp (-(c₀ / 2))) * Real.exp (-(c₀ / 2)) / (2 * C_ess) * q *
        Real.exp ((c₀ / 2) * (m : ℝ)) ≤ MeasureTheory.volume.real S ∧
      (n : ℝ) - n' ≤ (V.card : ℝ) ∧
      ∀ k ∈ V, (MeasureTheory.volume.real S)⁻¹ *
        ∫ u in S, torusDist (inner ℝ u (a k)) ^ 2 ≤ (m : ℝ) / n' := by
  let B : Set (Euc d) := Metric.closedBall (0 : Euc d) R₀
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_comp : IsCompact B := isCompact_closedBall 0 R₀
  have hB_fin : volume B < ⊤ := hB_comp.measure_lt_top
  have hB_vol_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hR₀)
      (measure_mono Metric.ball_subset_closedBall))) hB_fin.ne
  let f : Euc d → ℝ := fun u ↦ ∑ k : Fin n, torusDist (inner ℝ u (a k)) ^ 2
  have hf_cont : Continuous f :=
    continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_torusDist.comp (continuous_id.inner continuous_const)).pow 2
  have hf_nn : ∀ u, 0 ≤ f u := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let S : ℕ → Set (Euc d) := fun m ↦ {u ∈ B | f u ≤ (m : ℝ)}
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦
    hB_meas.inter (isClosed_le hf_cont continuous_const).measurableSet
  have hS_sub : ∀ m, S m ⊆ B := fun _ _ hu ↦ hu.1
  set M₀ : ℕ := Nat.ceil ((1 / c₀) * max 0 (Real.log (2 * C_ess * volume.real B / q))) + 1
  have htail : C_ess * (Real.exp (-c₀ * (M₀ : ℝ)) * volume.real B) ≤ q / 2 := by
    have harg_pos : 0 < 2 * C_ess * volume.real B / q := by positivity
    have hM₀_ge : (1 / c₀) * Real.log (2 * C_ess * volume.real B / q) ≤ (M₀ : ℝ) := by
      have h1 : (1 / c₀) * Real.log (2 * C_ess * volume.real B / q) ≤
          (1 / c₀) * max 0 (Real.log (2 * C_ess * volume.real B / q)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have h2 := Nat.le_ceil ((1 / c₀) * max 0 (Real.log (2 * C_ess * volume.real B / q)))
      have h3 : (Nat.ceil ((1 / c₀) *
          max 0 (Real.log (2 * C_ess * volume.real B / q))) : ℝ) ≤ (M₀ : ℝ) := by
        simp only [M₀, Nat.cast_add, Nat.cast_one]; linarith
      exact h1.trans (h2.trans h3)
    have hcM : Real.log (2 * C_ess * volume.real B / q) ≤ c₀ * (M₀ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hM₀_ge hc₀.le
      rwa [← mul_assoc, mul_one_div_cancel hc₀.ne', one_mul] at h
    have hexp : 2 * C_ess * volume.real B / q ≤ Real.exp (c₀ * (M₀ : ℝ)) := by
      rw [← Real.exp_log harg_pos]; exact Real.exp_le_exp.mpr hcM
    rw [show -c₀ * (M₀ : ℝ) = -(c₀ * (M₀ : ℝ)) by ring, Real.exp_neg]
    have hpos_e : 0 < Real.exp (c₀ * (M₀ : ℝ)) := Real.exp_pos _
    have h1 : 2 * C_ess * volume.real B ≤ Real.exp (c₀ * (M₀ : ℝ)) * q := (div_le_iff₀ hq).mp hexp
    have h2 : C_ess * ((Real.exp (c₀ * (M₀ : ℝ)))⁻¹ * volume.real B) *
        Real.exp (c₀ * (M₀ : ℝ)) ≤ (q / 2) * Real.exp (c₀ * (M₀ : ℝ)) := by
      have hlhs : C_ess * ((Real.exp (c₀ * (M₀ : ℝ)))⁻¹ * volume.real B) *
          Real.exp (c₀ * (M₀ : ℝ)) = C_ess * volume.real B := by field_simp [hpos_e.ne']
      rw [hlhs]; linarith
    exact le_of_mul_le_mul_right h2 hpos_e
  have hpt_B : ∀ u ∈ B, Real.exp (-c₀ * f u) ≤
      (∑ j ∈ Finset.range M₀, (S (j + 1)).indicator (fun _ ↦ Real.exp (-c₀ * (j : ℝ))) u) +
        Real.exp (-c₀ * (M₀ : ℝ)) := by
    intro u huB
    by_cases hge : (M₀ : ℝ) ≤ f u
    · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range M₀,
          (S (j + 1)).indicator (fun _ ↦ Real.exp (-c₀ * (j : ℝ))) u :=
        Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u
      have hexp_le : Real.exp (-c₀ * f u) ≤ Real.exp (-c₀ * (M₀ : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    · push Not at hge
      set j : ℕ := ⌊f u⌋₊
      have hj_mem : j ∈ Finset.range M₀ := Finset.mem_range.mpr ((Nat.floor_lt (hf_nn u)).mpr hge)
      have hj_le : (j : ℝ) ≤ f u := Nat.floor_le (hf_nn u)
      have huS : u ∈ S (j + 1) := ⟨huB, by
        simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (f u)).le⟩
      have hterm : Real.exp (-c₀ * f u) ≤
          (S (j + 1)).indicator (fun _ ↦ Real.exp (-c₀ * (j : ℝ))) u := by
        rw [Set.indicator_of_mem huS]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hsingle := Finset.single_le_sum
        (f := fun i : ℕ ↦ (S (i + 1)).indicator (fun _ ↦ Real.exp (-c₀ * (i : ℝ))) u)
        (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u) hj_mem
      linarith [Real.exp_pos (-c₀ * (M₀ : ℝ))]
  have hint_lhs : IntegrableOn (fun u ↦ Real.exp (-c₀ * f u)) B volume :=
    (Real.continuous_exp.comp (continuous_const.mul hf_cont)).continuousOn.integrableOn_compact
      hB_comp
  have hint_ind : ∀ j : ℕ, IntegrableOn
      ((S (j + 1)).indicator (fun _ : Euc d ↦ Real.exp (-c₀ * (j : ℝ)))) B volume := fun j ↦
    (integrableOn_const hB_fin.ne).indicator (hS_meas (j + 1))
  have hint_sum : IntegrableOn (fun u ↦
      ∑ j ∈ Finset.range M₀, (S (j + 1)).indicator (fun _ ↦ Real.exp (-c₀ * (j : ℝ))) u)
      B volume :=
    integrable_finsetSum _ fun j _ ↦ hint_ind j
  have hB_int_le : ∫ u in B, Real.exp (-c₀ * f u) ≤
      (∑ j ∈ Finset.range M₀, Real.exp (-c₀ * (j : ℝ)) * volume.real (S (j + 1))) +
        Real.exp (-c₀ * (M₀ : ℝ)) * volume.real B := by
    have h1 := setIntegral_mono_on hint_lhs (hint_sum.add (integrableOn_const hB_fin.ne))
      hB_meas hpt_B
    dsimp only [Pi.add_apply] at h1
    rw [integral_add hint_sum (integrableOn_const hB_fin.ne),
      integral_finsetSum _ fun j _ ↦ hint_ind j,
      setIntegral_const, smul_eq_mul, mul_comm (volume.real B)] at h1
    refine h1.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_indicator (hS_meas (j + 1)), Set.inter_eq_right.mpr (hS_sub (j + 1)),
      setIntegral_const, smul_eq_mul, mul_comm]
  have hsum_ge : q / (2 * C_ess) ≤
      ∑ j ∈ Finset.range M₀, Real.exp (-c₀ * (j : ℝ)) * volume.real (S (j + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hB_int_le hC_ess.le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C_ess)]
    linarith
  set r : ℝ := Real.exp (-(c₀ / 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr_pos : 0 < 1 - r := by linarith
  have hex_j : ∃ j ∈ Finset.range M₀,
      (1 - r) * r / (2 * C_ess) * q * Real.exp ((c₀ / 2) * ((j + 1 : ℕ) : ℝ)) ≤
        volume.real (S (j + 1)) := by
    by_contra hnone
    push Not at hnone
    have hstrict : ∑ j ∈ Finset.range M₀, Real.exp (-c₀ * (j : ℝ)) * volume.real (S (j + 1)) <
        ∑ j ∈ Finset.range M₀, Real.exp (-c₀ * (j : ℝ)) *
          ((1 - r) * r / (2 * C_ess) * q * Real.exp ((c₀ / 2) * ((j + 1 : ℕ) : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j hj ↦
        mul_lt_mul_of_pos_left (hnone j hj) (Real.exp_pos _)
    have hterm_eq : ∀ j : ℕ, Real.exp (-c₀ * (j : ℝ)) *
        ((1 - r) * r / (2 * C_ess) * q * Real.exp ((c₀ / 2) * ((j + 1 : ℕ) : ℝ))) =
        (1 - r) / (2 * C_ess) * q * r ^ j := fun j ↦ by
      have hexp_comb : Real.exp (-c₀ * (j : ℝ)) * r *
          Real.exp ((c₀ / 2) * ((j + 1 : ℕ) : ℝ)) = r ^ j := by
        simp only [r, ← exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      calc Real.exp (-c₀ * (j : ℝ)) *
            ((1 - r) * r / (2 * C_ess) * q * Real.exp ((c₀ / 2) * ((j + 1 : ℕ) : ℝ)))
          = (1 - r) / (2 * C_ess) * q *
              (Real.exp (-c₀ * (j : ℝ)) * r * Real.exp ((c₀ / 2) * ((j + 1 : ℕ) : ℝ))) := by ring
        _ = (1 - r) / (2 * C_ess) * q * r ^ j := by rw [hexp_comb]
    have hgeom : ∑ j ∈ Finset.range M₀, r ^ j ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt_one.ne, show r ^ M₀ - 1 = -(1 - r ^ M₀) by ring,
        show r - 1 = -(1 - r) by ring, neg_div_neg_eq, div_eq_mul_inv]
      calc (1 - r ^ M₀) * (1 - r)⁻¹ ≤ 1 * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hr_pos.le M₀])
              (inv_nonneg.mpr h1mr_pos.le)
        _ = (1 - r)⁻¹ := one_mul _
    have hrhs_le : ∑ j ∈ Finset.range M₀, Real.exp (-c₀ * (j : ℝ)) *
        ((1 - r) * r / (2 * C_ess) * q * Real.exp ((c₀ / 2) * ((j + 1 : ℕ) : ℝ))) ≤
        q / (2 * C_ess) := by
      simp_rw [hterm_eq, ← Finset.mul_sum]
      calc (1 - r) / (2 * C_ess) * q * ∑ j ∈ Finset.range M₀, r ^ j
          ≤ (1 - r) / (2 * C_ess) * q * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = q / (2 * C_ess) := by field_simp [h1mr_pos.ne']
    linarith
  obtain ⟨j, hj_mem, hj_vol⟩ := hex_j
  set m : ℕ := j + 1
  have hm_ge : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le j)
  have hm_le : m ≤ M₀ := Finset.mem_range.mp hj_mem
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSm_vol_pos : 0 < volume.real (S m) :=
    lt_of_lt_of_le (by positivity) hj_vol
  have hSm_fin : volume (S m) < ⊤ := lt_of_le_of_lt (measure_mono (hS_sub m)) hB_fin
  let avg : Fin n → ℝ := fun k ↦
    (volume.real (S m))⁻¹ * ∫ u in S m, torusDist (inner ℝ u (a k)) ^ 2
  have havg_nn : ∀ k, 0 ≤ avg k := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hSm_vol_pos.le)
      (setIntegral_nonneg (hS_meas m) fun _ _ ↦ sq_nonneg _)
  have hint_coord : ∀ k : Fin n,
      IntegrableOn (fun u : Euc d ↦ torusDist (inner ℝ u (a k)) ^ 2) (S m) volume := fun k ↦
    (((continuous_torusDist.comp (continuous_id.inner continuous_const)).pow 2).continuousOn
      |>.integrableOn_compact hB_comp).mono_set (hS_sub m)
  have hsum_avg_le : ∑ k : Fin n, avg k ≤ (m : ℝ) := by
    have hint_f : ∫ u in S m, f u ≤ (m : ℝ) * volume.real (S m) := by
      have h1 := setIntegral_mono_on (integrable_finsetSum Finset.univ fun k _ ↦ hint_coord k)
        (integrableOn_const hSm_fin.ne) (hS_meas m) fun _ hu ↦ hu.2
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
    have heq : ∑ k : Fin n, avg k = (volume.real (S m))⁻¹ * ∫ u in S m, f u := by
      simp only [avg, ← Finset.mul_sum, f]
      rw [integral_finsetSum Finset.univ fun k _ ↦ hint_coord k]
    rw [heq]
    calc (volume.real (S m))⁻¹ * ∫ u in S m, f u
        ≤ (volume.real (S m))⁻¹ * ((m : ℝ) * volume.real (S m)) :=
          mul_le_mul_of_nonneg_left hint_f (inv_nonneg.mpr hSm_vol_pos.le)
      _ = (m : ℝ) := by field_simp [hSm_vol_pos.ne']
  classical
  let V : Finset (Fin n) := Finset.univ.filter fun k ↦ avg k ≤ (m : ℝ) / n'
  let W : Finset (Fin n) := Finset.univ.filter fun k ↦ ¬ (avg k ≤ (m : ℝ) / n')
  have hW_card_le : (W.card : ℝ) ≤ n' := by
    have hmul : (W.card : ℝ) * ((m : ℝ) / n') ≤ (m : ℝ) :=
      calc (W.card : ℝ) * ((m : ℝ) / n') = ∑ _k ∈ W, ((m : ℝ) / n') := by simp
        _ ≤ ∑ k ∈ W, avg k := Finset.sum_le_sum fun k hk ↦ by
            have := (Finset.mem_filter.mp hk).2; linarith
        _ ≤ ∑ k : Fin n, avg k := Finset.sum_le_univ_sum_of_nonneg havg_nn
        _ ≤ (m : ℝ) := hsum_avg_le
    have h1 : (W.card : ℝ) ≤ (m : ℝ) / ((m : ℝ) / n') :=
      (le_div_iff₀ (div_pos hm_pos hn')).mpr hmul
    rwa [show (m : ℝ) / ((m : ℝ) / n') = n' by field_simp [hm_pos.ne', hn'.ne']] at h1
  have hVW_card : V.card + W.card = n := by
    simpa [V, W] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun k ↦ avg k ≤ (m : ℝ) / n')
  refine ⟨m, V, hm_ge, hm_le, hS_meas m, hj_vol, ?_, fun k hk ↦ (Finset.mem_filter.mp hk).2⟩
  have hcast : (V.card : ℝ) + (W.card : ℝ) = (n : ℝ) := by exact_mod_cast hVW_card
  linarith

end LevelSet

/-! ### 4. Quadratic Torus-Distance Subadditivity for Sums -/

section Subadditivity

/-- Quadratic subadditivity of the `S`-averaged squared torus distance for finite sums of vectors
in `EuclideanSpace ℝ (Fin d)`. -/
theorem avg_torusDist_sq_sum_le {d k : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hS_pos : 0 < MeasureTheory.volume.real S)
    (hS_fin : MeasureTheory.volume S ≠ ⊤) {B : ℝ} (hB : 0 ≤ B)
    {x : Fin k → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, (MeasureTheory.volume.real S)⁻¹ * ∫ u in S, torusDist (inner ℝ u (x i)) ^ 2 ≤ B) :
    (MeasureTheory.volume.real S)⁻¹ * ∫ u in S, torusDist (inner ℝ u (∑ i, x i)) ^ 2 ≤
      (k : ℝ) ^ 2 * B := by
  by_cases hk : k = 0
  · subst hk
    simp only [Finset.univ_eq_empty, Finset.sum_empty, inner_zero_right, torusDist_zero,
      zero_pow (by decide : 2 ≠ 0), integral_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) hB
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hS_fin⟩
  have hint_sq : ∀ v : Euc d,
      IntegrableOn (fun u : Euc d ↦ torusDist (inner ℝ u v) ^ 2) S volume := fun v ↦ by
    have hcont : Continuous (fun u : Euc d ↦ torusDist (inner ℝ u v) ^ 2) :=
      (continuous_torusDist.comp (continuous_id.inner continuous_const)).pow 2
    refine (integrable_const ((1 / 2 : ℝ) ^ 2)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_le_half _) 2
  have hpt : ∀ u : Euc d,
      torusDist (inner ℝ u (∑ i : Fin k, x i)) ^ 2 ≤
        (k : ℝ) * ∑ i : Fin k, torusDist (inner ℝ u (x i)) ^ 2 := fun u ↦ by
    rw [inner_sum]
    have hsq1 : torusDist (∑ i : Fin k, inner ℝ u (x i)) ^ 2 ≤
        (∑ i : Fin k, torusDist (inner ℝ u (x i))) ^ 2 :=
      pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_sum_le Finset.univ _) 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun i ↦ torusDist (inner ℝ u (x i)))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    exact hsq1.trans hcs
  have hint_rhs : IntegrableOn
      (fun u : Euc d ↦ (k : ℝ) * ∑ i : Fin k, torusDist (inner ℝ u (x i)) ^ 2) S volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_sq (x i)).const_mul (k : ℝ)
  have hint_le : ∫ u in S, torusDist (inner ℝ u (∑ i, x i)) ^ 2 ≤
      (k : ℝ) * ∑ i : Fin k, ∫ u in S, torusDist (inner ℝ u (x i)) ^ 2 := by
    calc ∫ u in S, torusDist (inner ℝ u (∑ i, x i)) ^ 2
        ≤ ∫ u in S, (k : ℝ) * ∑ i : Fin k, torusDist (inner ℝ u (x i)) ^ 2 :=
          setIntegral_mono_on (hint_sq _) hint_rhs hS fun u _ ↦ hpt u
      _ = (k : ℝ) * ∫ u in S, ∑ i : Fin k, torusDist (inner ℝ u (x i)) ^ 2 :=
          integral_const_mul _ _
      _ = (k : ℝ) * ∑ i : Fin k, ∫ u in S, torusDist (inner ℝ u (x i)) ^ 2 := by
          rw [integral_finsetSum Finset.univ fun i _ ↦ hint_sq (x i)]
  calc (volume.real S)⁻¹ * ∫ u in S, torusDist (inner ℝ u (∑ i, x i)) ^ 2
      ≤ (volume.real S)⁻¹ * ((k : ℝ) * ∑ i : Fin k, ∫ u in S, torusDist (inner ℝ u (x i)) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hS_pos.le)
    _ = (k : ℝ) * ∑ i : Fin k,
          ((volume.real S)⁻¹ * ∫ u in S, torusDist (inner ℝ u (x i)) ^ 2) := by
        rw [← mul_assoc, mul_comm (volume.real S)⁻¹, mul_assoc, Finset.mul_sum]
    _ ≤ (k : ℝ) * ∑ _i : Fin k, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hx i) (Nat.cast_nonneg k)
    _ = (k : ℝ) ^ 2 * B := by simp [sq, mul_assoc]

end Subadditivity

/-! ### 5. Multidimensional Fejér Packing Bound -/

section FejerPacking

private lemma norm_sum_cexp_sq_eq_sum_cos {d : ℕ} (Y : Finset (Euc d)) (u : Euc d) :
    ‖∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ u y : ℂ))‖ ^ 2 =
      ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, Real.cos (2 * Real.pi * inner ℝ u (y₁ - y₂)) := by
  let Z : ℂ := ∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ u y : ℂ))
  have hZ_sq : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * starRingEnd ℂ Z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj_exp : ∀ y : Euc d,
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ u y : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (inner ℝ u y : ℂ))) := fun y ↦ by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hprod : Z * starRingEnd ℂ Z =
      ∑ y₁ ∈ Y, ∑ y₂ ∈ Y,
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ u (y₁ - y₂) : ℂ)) := by
    simp only [Z, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [hconj_exp y₂, ← Complex.exp_add, inner_sub_right]
    congr 1; push_cast; ring
  have hre := congrArg Complex.re (hZ_sq.trans hprod)
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [show 2 * Real.pi * Complex.I * (inner ℝ u (y₁ - y₂) : ℂ) =
      ((2 * Real.pi * inner ℝ u (y₁ - y₂) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma integral_mEuclideanFejerKernel_mul_cos {d : ℕ} {T : Fin d → ℝ}
    (hT : ∀ i, 0 < T i) (v : Euc d) :
    ∫ u : Euc d, PaperLib.Real.mEuclideanFejerKernel T (WithLp.ofLp u) *
        Real.cos (2 * Real.pi * inner ℝ u v) =
      PaperLib.Real.mEuclideanBartlettWeight T (WithLp.ofLp v) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hinner_eq : ∀ u : Euc d,
      inner ℝ u v = ∑ i : Fin d, (WithLp.ofLp v) i * (WithLp.ofLp u) i := fun u ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hcomp : ∫ u : Euc d, PaperLib.Real.mEuclideanFejerKernel T (WithLp.ofLp u) *
        Real.cos (2 * Real.pi * inner ℝ u v) =
      ∫ x : Fin d → ℝ, PaperLib.Real.mEuclideanFejerKernel T x *
        Real.cos (2 * Real.pi * ∑ i : Fin d, (WithLp.ofLp v) i * x i) := by
    simp_rw [hinner_eq]
    exact hmp.integral_comp' (g := fun x : Fin d → ℝ ↦
      PaperLib.Real.mEuclideanFejerKernel T x *
        Real.cos (2 * Real.pi * ∑ i : Fin d, (WithLp.ofLp v) i * x i))
  rw [hcomp]
  have hint_c : Integrable (fun x : Fin d → ℝ ↦
      (PaperLib.Real.mEuclideanFejerKernel T x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin d, (WithLp.ofLp v) i * x i : ℝ) : ℂ)))
      volume := by
    have hcont : Continuous (fun x : Fin d → ℝ ↦
        (PaperLib.Real.mEuclideanFejerKernel T x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin d, (WithLp.ofLp v) i * x i : ℝ) : ℂ))) := by
      refine (Complex.continuous_ofReal.comp
        (PaperLib.Real.continuous_mEuclideanFejerKernel T)).mul ?_
      refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
    refine (PaperLib.Real.integrable_mEuclideanFejerKernel T).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [show 2 * Real.pi * Complex.I * ((∑ i : Fin d, (WithLp.ofLp v) i * x i : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ i : Fin d, (WithLp.ofLp v) i * x i : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (PaperLib.Real.mEuclideanFejerKernel_nonneg T x)]
  have hre_eq : ∀ x : Fin d → ℝ,
      ((PaperLib.Real.mEuclideanFejerKernel T x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin d, (WithLp.ofLp v) i * x i : ℝ) : ℂ))).re =
      PaperLib.Real.mEuclideanFejerKernel T x *
        Real.cos (2 * Real.pi * ∑ i : Fin d, (WithLp.ofLp v) i * x i) := fun x ↦ by
    rw [show 2 * Real.pi * Complex.I * ((∑ i : Fin d, (WithLp.ofLp v) i * x i : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ i : Fin d, (WithLp.ofLp v) i * x i : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hre_int := congrArg Complex.reCLM
    (PaperLib.Real.integral_mEuclideanFejerKernel_mul_cexp_pos hT (WithLp.ofLp v))
  rw [← Complex.reCLM.integral_comp_comm hint_c] at hre_int
  simp_rw [Complex.reCLM_apply, hre_eq, Complex.ofReal_re] at hre_int
  exact hre_int

private lemma mEuclideanBartlettWeight_eq_zero_of_one_le_norm {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} {v : Euc d} (hδ_le : δ ≤ 1 / (2 * Real.sqrt d)) (hv : 1 ≤ ‖v‖) :
    PaperLib.Real.mEuclideanBartlettWeight (fun _ : Fin d ↦ δ) (WithLp.ofLp v) = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hex_j : ∃ j : Fin d, 1 / Real.sqrt d ≤ |(WithLp.ofLp v) j| := by
    by_contra hnone
    push Not at hnone
    have hsq_lt : ∀ j : Fin d, ((WithLp.ofLp v) j) ^ 2 < 1 / (d : ℝ) := fun j ↦ by
      have h1 := pow_lt_pow_left₀ (hnone j) (abs_nonneg _) (by decide : 2 ≠ 0)
      rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt hd_pos.le] at h1
    have hsum_lt : ∑ j : Fin d, ((WithLp.ofLp v) j) ^ 2 < ∑ _j : Fin d, (1 / (d : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        fun j _ ↦ hsq_lt j
    have hnorm_sq : ‖v‖ ^ 2 = ∑ j : Fin d, ((WithLp.ofLp v) j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
    have hrhs : ∑ _j : Fin d, (1 / (d : ℝ)) = 1 := by simp [Finset.sum_const, hd_pos.ne']
    nlinarith
  obtain ⟨j, hj⟩ := hex_j
  have hle : δ ≤ |(WithLp.ofLp v) j| :=
    hδ_le.trans ((one_div_le_one_div_of_le hsqrt_pos (by linarith)).trans hj)
  rw [PaperLib.Real.mEuclideanBartlettWeight_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (PaperLib.Real.euclideanBartlettWeight_of_le_abs hle)

/-- Multidimensional Fejér packing bound: if `S ⊆ closedBall 0 R₀` has positive volume and
`Y ⊆ EuclideanSpace ℝ (Fin d)` is a finite `1`-separated set whose pairwise differences have
`S`-averaged squared torus distance at most `1 / 400`, then `Y.card` is bounded by
`2 * (π ^ 2 / (4 * δ)) ^ d / volume.real S`, where
`δ = min (1 / (2 * √d)) (1 / (2 * max 1 R₀))`. -/
theorem card_separated_le_of_avg_torusDist_sq_le {d : ℕ} (hd : 1 ≤ d) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)
    (hS_pos : 0 < MeasureTheory.volume.real S)
    {Y : Finset (EuclideanSpace ℝ (Fin d))}
    (hY_sep : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ ‖y₁ - y₂‖)
    (hY_avg : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      (MeasureTheory.volume.real S)⁻¹ * ∫ u in S, torusDist (inner ℝ u (y₁ - y₂)) ^ 2 ≤ 1 / 400) :
    (Y.card : ℝ) ≤
      2 * (Real.pi ^ 2 / (4 * min (1 / (2 * Real.sqrt d)) (1 / (2 * max 1 R₀)))) ^ d /
        MeasureTheory.volume.real S := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hmax_pos : 0 < max 1 R₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  set δ : ℝ := min (1 / (2 * Real.sqrt d)) (1 / (2 * max 1 R₀))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_sqrt : δ ≤ 1 / (2 * Real.sqrt d) := min_le_left _ _
  have hδ_le_R₀ : δ ≤ 1 / (2 * R₀) :=
    (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity)
      (by linarith [le_max_right (1 : ℝ) R₀]))
  let T : Fin d → ℝ := fun _ ↦ δ
  have hT_pos : ∀ i, 0 < T i := fun _ ↦ hδ_pos
  set c_g : ℝ := (4 * δ / Real.pi ^ 2) ^ d
  have hcg_pos : 0 < c_g := by positivity
  let K : Euc d → ℝ := fun u ↦ PaperLib.Real.mEuclideanFejerKernel T (WithLp.ofLp u)
  have hK_nn : ∀ u, 0 ≤ K u :=
    fun u ↦ PaperLib.Real.mEuclideanFejerKernel_nonneg T (WithLp.ofLp u)
  have hK_ge_on_S : ∀ u ∈ S, c_g ≤ K u := fun u huS ↦
    mEuclideanFejerKernel_ge_on_ball hδ_pos hR₀ hδ_le_R₀
      (by have h := hS_sub huS; rwa [Metric.mem_closedBall, dist_zero_right] at h)
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hS_sub) (isCompact_closedBall (0 : Euc d) R₀).measure_lt_top
  have hint_cos_S : ∀ v : Euc d,
      IntegrableOn (fun u : Euc d ↦ Real.cos (2 * Real.pi * inner ℝ u v)) S volume := fun v ↦
    ((Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 R₀)).mono_set hS_sub
  have hint_td_S : ∀ v : Euc d,
      IntegrableOn (fun u : Euc d ↦ torusDist (inner ℝ u v) ^ 2) S volume := fun v ↦
    (((continuous_torusDist.comp
      (continuous_id.inner continuous_const)).pow 2).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 R₀)).mono_set hS_sub
  have hcos_pair : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      (1 / 2 : ℝ) * volume.real S ≤
        ∫ u in S, Real.cos (2 * Real.pi * inner ℝ u (y₁ - y₂)) := by
    intro y₁ hy₁ y₂ hy₂
    have h1 := setIntegral_mono_on
      ((integrableOn_const (C := (1 : ℝ)) hS_fin.ne).sub ((hint_td_S (y₁ - y₂)).const_mul 20))
      (hint_cos_S (y₁ - y₂)) hS_meas fun u _ ↦ by
        dsimp only [Pi.sub_apply]
        linarith [one_sub_cos_le_twenty_mul_torusDist_sq (inner ℝ u (y₁ - y₂))]
    dsimp only [Pi.sub_apply] at h1
    rw [integral_sub (integrableOn_const (C := (1 : ℝ)) hS_fin.ne)
        ((hint_td_S (y₁ - y₂)).const_mul 20),
      setIntegral_const, smul_eq_mul, mul_one, integral_const_mul] at h1
    have htd_le : ∫ u in S, torusDist (inner ℝ u (y₁ - y₂)) ^ 2 ≤
        (1 / 400 : ℝ) * volume.real S := by
      have h := mul_le_mul_of_nonneg_left (hY_avg y₁ hy₁ y₂ hy₂) hS_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul, mul_comm] at h
    linarith
  let Zsq : Euc d → ℝ := fun u ↦
    ‖∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ u y : ℂ))‖ ^ 2
  have hZsq_eq : ∀ u, Zsq u =
      ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, Real.cos (2 * Real.pi * inner ℝ u (y₁ - y₂)) :=
    norm_sum_cexp_sq_eq_sum_cos Y
  have hK_int : Integrable K volume := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hfun : K =
        PaperLib.Real.mEuclideanFejerKernel T ∘
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm := by
      ext u; rfl
    rw [hfun]
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
      (PaperLib.Real.integrable_mEuclideanFejerKernel T)
  have hK_cos_int : ∀ v : Euc d,
      Integrable (fun u : Euc d ↦ K u * Real.cos (2 * Real.pi * inner ℝ u v)) volume := fun v ↦ by
    have hcont : Continuous (fun u : Euc d ↦ K u * Real.cos (2 * Real.pi * inner ℝ u v)) :=
      ((PaperLib.Real.continuous_mEuclideanFejerKernel T).comp
        (EuclideanSpace.equiv (Fin d) ℝ).continuous).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const)))
    refine hK_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn u)]
    exact mul_le_of_le_one_right (hK_nn u) (Real.abs_cos_le_one _)
  have hKZsq_eq : (fun u : Euc d ↦ K u * Zsq u) =
      fun u ↦ ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, K u * Real.cos (2 * Real.pi * inner ℝ u (y₁ - y₂)) := by
    ext u; rw [hZsq_eq u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hKZsq_int : Integrable (fun u : Euc d ↦ K u * Zsq u) volume := by
    rw [hKZsq_eq]
    exact integrable_finsetSum Y fun y₁ _ ↦ integrable_finsetSum Y fun y₂ _ ↦ hK_cos_int (y₁ - y₂)
  have hZsq_int_S : IntegrableOn Zsq S volume := by
    rw [show Zsq = fun u ↦ ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, Real.cos (2 * Real.pi * inner ℝ u (y₁ - y₂)) from
      funext hZsq_eq]
    exact integrable_finsetSum Y fun y₁ _ ↦ integrable_finsetSum Y fun y₂ _ ↦ hint_cos_S (y₁ - y₂)
  have hlower : (Y.card : ℝ) ^ 2 * ((1 / 2 : ℝ) * volume.real S) * c_g ≤
      ∫ u : Euc d, K u * Zsq u := by
    have h1 : (Y.card : ℝ) ^ 2 * ((1 / 2 : ℝ) * volume.real S) ≤ ∫ u in S, Zsq u :=
      calc (Y.card : ℝ) ^ 2 * ((1 / 2 : ℝ) * volume.real S)
          = ∑ _y₁ ∈ Y, ∑ _y₂ ∈ Y, ((1 / 2 : ℝ) * volume.real S) := by
            simp [Finset.sum_const, sq, mul_assoc]
        _ ≤ ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, ∫ u in S, Real.cos (2 * Real.pi * inner ℝ u (y₁ - y₂)) :=
            Finset.sum_le_sum fun y₁ hy₁ ↦
              Finset.sum_le_sum fun y₂ hy₂ ↦ hcos_pair y₁ hy₁ y₂ hy₂
        _ = ∫ u in S, Zsq u := by
            simp_rw [hZsq_eq]
            rw [integral_finsetSum Y fun y₁ _ ↦
              integrable_finsetSum Y fun y₂ _ ↦ hint_cos_S (y₁ - y₂)]
            exact Finset.sum_congr rfl fun y₁ _ ↦
              (integral_finsetSum Y fun y₂ _ ↦ hint_cos_S (y₁ - y₂)).symm
    calc (Y.card : ℝ) ^ 2 * ((1 / 2 : ℝ) * volume.real S) * c_g
        = c_g * ((Y.card : ℝ) ^ 2 * ((1 / 2 : ℝ) * volume.real S)) := by ring
      _ ≤ c_g * ∫ u in S, Zsq u := mul_le_mul_of_nonneg_left h1 hcg_pos.le
      _ = ∫ u in S, c_g * Zsq u := (integral_const_mul c_g _).symm
      _ ≤ ∫ u in S, K u * Zsq u :=
          setIntegral_mono_on (hZsq_int_S.const_mul c_g) hKZsq_int.integrableOn hS_meas
            fun u hu ↦ mul_le_mul_of_nonneg_right (hK_ge_on_S u hu) (sq_nonneg _)
      _ ≤ ∫ u : Euc d, K u * Zsq u :=
          setIntegral_le_integral hKZsq_int (ae_of_all _ fun u ↦ mul_nonneg (hK_nn u) (sq_nonneg _))
  have hupper : ∫ u : Euc d, K u * Zsq u = (Y.card : ℝ) := by
    rw [hKZsq_eq, integral_finsetSum Y fun y₁ _ ↦
      integrable_finsetSum Y fun y₂ _ ↦ hK_cos_int (y₁ - y₂)]
    have hinner : ∀ y₁ ∈ Y,
        ∫ u : Euc d, (∑ y₂ ∈ Y, K u * Real.cos (2 * Real.pi * inner ℝ u (y₁ - y₂))) = 1 := by
      intro y₁ hy₁
      rw [integral_finsetSum Y fun y₂ _ ↦ hK_cos_int (y₁ - y₂)]
      simp_rw [K, integral_mEuclideanFejerKernel_mul_cos hT_pos]
      rw [Finset.sum_eq_single y₁]
      · rw [sub_self, show WithLp.ofLp (0 : Euc d) = 0 from rfl,
          PaperLib.Real.mEuclideanBartlettWeight_zero_right hT_pos]
      · intro y₂ hy₂ hne
        exact mEuclideanBartlettWeight_eq_zero_of_one_le_norm hd hδ_le_sqrt
          (hY_sep y₁ hy₁ y₂ hy₂ hne.symm)
      · intro hnot; exact absurd hy₁ hnot
    calc ∑ y₁ ∈ Y, ∫ u : Euc d,
            (∑ y₂ ∈ Y, K u * Real.cos (2 * Real.pi * inner ℝ u (y₁ - y₂)))
        = ∑ _y₁ ∈ Y, (1 : ℝ) := Finset.sum_congr rfl hinner
      _ = (Y.card : ℝ) := by simp
  have hmain : (Y.card : ℝ) ^ 2 * ((1 / 2 : ℝ) * volume.real S) * c_g ≤ (Y.card : ℝ) :=
    hlower.trans_eq hupper
  by_cases hY0 : Y.card = 0
  · rw [hY0, Nat.cast_zero]; positivity
  · have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY0)
    have hlin : (Y.card : ℝ) * ((1 / 2 : ℝ) * volume.real S * c_g) ≤ 1 :=
      le_of_mul_le_mul_left (by linarith) hY_pos
    have hden_pos : 0 < (1 / 2 : ℝ) * volume.real S * c_g := by positivity
    have hbound : (Y.card : ℝ) ≤ 1 / ((1 / 2 : ℝ) * volume.real S * c_g) :=
      (le_div_iff₀ hden_pos).mpr hlin
    refine hbound.trans_eq ?_
    simp only [c_g, one_div, mul_inv, ← inv_pow, inv_div]
    field_simp [hS_pos.ne', hδ_pos.ne', Real.pi_ne_zero]

end FejerPacking

end ProbabilityTheory
