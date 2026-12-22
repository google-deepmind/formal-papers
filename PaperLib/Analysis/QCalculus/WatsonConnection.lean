module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QThetaSeries
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Watson's Connection Formula for Non-Terminating and Confluent ${}_{N+1}\phi_N$ Series

Contour-integration proof of Watson's general connection formula expressing a non-terminating
(or confluent, with $N - M$ trailing zero lower parameters) basic hypergeometric series
${}_{N+1}\phi_N(a_0, \dots, a_N; b_1, \dots, b_M, 0, \dots, 0; q, x)$ as an explicit $q$-theta
product combination of $N + 1$ ${}_{M+1}\phi_N$ series (Gasper--Rahman 2004, eq. (4.5.2)),
building on `QCalculus.qThetaSeries`, `QCalculus.basicHypergeom`, and `TauCeti.qPochhammerInf`:

1. **Rectangular residue calculus**: `integral_boundary_rect_div_eq_sum_res` for quotients of entire
   functions with simple poles in the interior of a rectangle.
2. **Watson's $1$-periodic meromorphic kernel**: holomorphy of numerator and denominator, exact
   pole classification into upper ($w = q^n$) and lower ($w = a_j^{-1} q^{-m}$) simple poles,
   derivative and residue identification with `QCalculus.basicHypergeomTerm`, horizontal edge
   decay as $K \to \infty$ (geometric for $M = N$, quadratic $q$-Gaussian for $M < N$), and
   vertical edge cancellation.
3. **Public theorems and non-vacuity witnesses**: `QCalculus.watson_connection_formula_confluent`
   (arbitrary $M \le N$) and `QCalculus.watson_connection_formula` ($M = N$), together with
   explicit non-vacuity instantiations at $(N, M) = (0, 0)$, $(1, 1)$, and $(1, 0)$.

## Main declarations

* `QCalculus.watson_connection_formula_confluent`
* `QCalculus.watson_connection_formula`
* `QCalculus.watson_connection_witness_zero`
* `QCalculus.watson_connection_witness_one`
* `QCalculus.watson_connection_witness_confluent`

## References

* G. Shibukawa, S. Tsuchimi, *A generalization of Zwegers' multivariable $μ$-function*,
  arXiv:2503.11955 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

open Complex Filter MeasureTheory Set Topology
open scoped Real Interval

section ContourEngine

private lemma integral_boundary_rect_div_eq_sum_res
    {N D : ℂ → ℂ} {a b c d : ℝ} {S : Finset ℂ}
    (hab : a < b) (hcd : c < d) (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (hS_re : ∀ p ∈ S, a < p.re ∧ p.re < b) (hS_im : ∀ p ∈ S, c < p.im ∧ p.im < d)
    (hD_zero : ∀ z ∈ Icc a b ×ℂ Icc c d, D z = 0 → z ∈ S)
    (hS_deriv : ∀ p ∈ S, D p = 0 ∧ deriv D p ≠ 0) :
    (∫ x : ℝ in a..b, N (↑x + ↑c * I) / D (↑x + ↑c * I)) -
      (∫ x : ℝ in a..b, N (↑x + ↑d * I) / D (↑x + ↑d * I)) +
      I * (∫ y : ℝ in c..d, N (↑b + ↑y * I) / D (↑b + ↑y * I)) -
      I * (∫ y : ℝ in c..d, N (↑a + ↑y * I) / D (↑a + ↑y * I)) =
      2 * (Real.pi : ℂ) * I * ∑ p ∈ S, N p / deriv D p := by
  classical
  let F : ℂ → ℂ → ℂ := fun p w ↦ N w / dslope D p w
  let g : ℂ → ℂ := fun z ↦
    if z ∈ S then dslope (F z) z z - ∑ q ∈ S.erase z, N q / (deriv D q * (z - q))
    else N z / D z - ∑ q ∈ S, N q / (deriv D q * (z - q))
  have hg_diff_off : ∀ z ∈ Icc a b ×ℂ Icc c d, z ∉ S → DifferentiableAt ℂ g z := fun z hz hznS ↦ by
    have hDz : D z ≠ 0 := fun h0 ↦ hznS (hD_zero z hz h0)
    have hdiff : DifferentiableAt ℂ
        (fun w ↦ N w / D w - ∑ q ∈ S, N q / (deriv D q * (w - q))) z :=
      ((hN z).div (hD z) hDz).sub (DifferentiableAt.fun_sum fun q hq ↦
        (differentiableAt_const (N q)).div ((differentiableAt_const (deriv D q)).mul
          (differentiableAt_id.sub_const q))
          (mul_ne_zero (hS_deriv q hq).2 (sub_ne_zero.mpr fun (h : z = q) ↦ hznS (h ▸ hq))))
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [(S.finite_toSet.isClosed.isOpen_compl.inter
      (isClosed_singleton.preimage hD.continuous).isOpen_compl).mem_nhds ⟨hznS, hDz⟩] with w hw
    simp only [g, show w ∉ S from hw.1, ↓reduceIte]
  have hg_cont : ContinuousOn g ([[a, b]] ×ℂ [[c, d]]) := by
    rw [uIcc_of_le hab.le, uIcc_of_le hcd.le]; intro z hz
    by_cases hzS : z ∈ S
    · have hdslope_ne : dslope D z z ≠ 0 := by rw [dslope_same]; exact (hS_deriv z hzS).2
      have hloc : g =ᶠ[𝓝 z] fun w ↦
          dslope (F z) z w - ∑ q ∈ S.erase z, N q / (deriv D q * (w - q)) := by
        filter_upwards [(S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp),
          ((hD.analyticAt z).dslope z).continuousAt.eventually_ne hdslope_ne] with w hw1 hw2
        by_cases hwz : w = z
        · subst hwz; simp only [g, hzS, ↓reduceIte]
        · have hwnS : w ∉ S := fun h ↦ hw1 (Finset.mem_erase.mpr ⟨hwz, h⟩)
          have hDw : D w = (w - z) * dslope D z w := by
            rw [dslope_of_ne _ hwz, slope_def_field, (hS_deriv z hzS).1, sub_zero]
            field_simp [sub_ne_zero.mpr hwz]
          simp only [g, hwnS, ↓reduceIte]
          rw [← Finset.add_sum_erase S _ hzS,
            show dslope (F z) z w = N w / D w - N z / (deriv D z * (w - z)) by
              rw [dslope_of_ne _ hwz, slope_def_field]; simp only [F, dslope_same, hDw]
              field_simp [sub_ne_zero.mpr hwz, (hS_deriv z hzS).2, hw2] ]
          ring
      exact (((((hN.analyticAt z).div ((hD.analyticAt z).dslope z) hdslope_ne).dslope
          z).continuousAt.sub (tendsto_finsetSum _ fun q hq ↦
          (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
            (mul_ne_zero (hS_deriv q (Finset.erase_subset _ _ hq)).2
              (sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm))).tendsto)).congr
        hloc.symm).continuousWithinAt
    · exact (hg_diff_off z hz hzS).continuousAt.continuousWithinAt
  have hg_diff : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) \ (S : Set ℂ),
      DifferentiableAt ℂ g z := fun z ⟨hz, hznS⟩ ↦ by
    rw [min_eq_left hab.le, max_eq_right hab.le, min_eq_left hcd.le, max_eq_right hcd.le] at hz
    exact hg_diff_off z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩ hznS
  have hzero := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g ⟨a, c⟩ ⟨b, d⟩ S S.countable_toSet hg_cont hg_diff
  have hsplit : ∀ {u v : ℝ} (huv : u ≤ v) (φ : ℝ → ℂ), Continuous φ →
      (∀ t ∈ Icc u v, φ t ∈ Icc a b ×ℂ Icc c d) → (∀ q ∈ S, ∀ t ∈ Icc u v, φ t ≠ q) →
      ∫ t : ℝ in u..v, g (φ t) = (∫ t : ℝ in u..v, N (φ t) / D (φ t)) -
        ∑ q ∈ S, (N q / deriv D q) * ∫ t : ℝ in u..v, (φ t - q)⁻¹ := by
    intro u v huv φ hφ hmem hnS
    have hcongr : Set.EqOn (fun t : ℝ ↦ g (φ t))
        (fun t : ℝ ↦ N (φ t) / D (φ t) - ∑ q ∈ S, (N q / deriv D q) * (φ t - q)⁻¹) ([[u, v]]) := by
      intro t ht; rw [uIcc_of_le huv] at ht
      simp only [g, show φ t ∉ S from fun h ↦ hnS _ h t ht rfl, ↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun q _ ↦ by rw [div_mul_eq_div_div, div_eq_mul_inv]
    have hcont1 : ContinuousOn (fun t : ℝ ↦ N (φ t) / D (φ t)) ([[u, v]]) := by
      rw [uIcc_of_le huv]; intro t ht
      exact (((hN.continuous.comp hφ).continuousAt (x := t)).div
        ((hD.continuous.comp hφ).continuousAt (x := t))
        fun h0 ↦ hnS _ (hD_zero _ (hmem t ht) h0) t ht rfl).continuousWithinAt
    have hcont2 : ∀ q ∈ S, ContinuousOn (fun t ↦ (N q / deriv D q) * (φ t - q)⁻¹) ([[u, v]]) :=
      fun q hq t ht ↦ (continuousAt_const.mul ((hφ.continuousAt.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr (hnS q hq t (by rwa [uIcc_of_le huv] at ht))))).continuousWithinAt
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
        hcont1.intervalIntegrable (continuousOn_finsetSum S hcont2).intervalIntegrable,
      intervalIntegral.integral_finsetSum fun q hq ↦ (hcont2 q hq).intervalIntegrable]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ intervalIntegral.integral_const_mul _ _
  have hmh : ∀ y₀ : ℝ, Continuous (fun t : ℝ ↦ (t : ℂ) + ↑y₀ * I) :=
    fun _ ↦ continuous_ofReal.add continuous_const
  have hmv : ∀ x₀ : ℝ, Continuous (fun t : ℝ ↦ (↑x₀ : ℂ) + (t : ℂ) * I) :=
    fun _ ↦ continuous_const.add (continuous_ofReal.mul continuous_const)
  simp only [smul_eq_mul] at hzero
  rw [hsplit hab.le _ (hmh c)
        (fun t ht ↦ ⟨by simpa using ht, by simpa using left_mem_Icc.mpr hcd.le⟩)
        (fun p hp _ _ h ↦ (hS_im p hp).1.ne (by simpa using congrArg Complex.im h)),
      hsplit hab.le _ (hmh d)
        (fun t ht ↦ ⟨by simpa using ht, by simpa using right_mem_Icc.mpr hcd.le⟩)
        (fun p hp _ _ h ↦ (hS_im p hp).2.ne' (by simpa using congrArg Complex.im h)),
      hsplit hcd.le _ (hmv b)
        (fun t ht ↦ ⟨by simpa using right_mem_Icc.mpr hab.le, by simpa using ht⟩)
        (fun p hp _ _ h ↦ (hS_re p hp).2.ne' (by simpa using congrArg Complex.re h)),
      hsplit hcd.le _ (hmv a)
        (fun t ht ↦ ⟨by simpa using left_mem_Icc.mpr hab.le, by simpa using ht⟩)
        (fun p hp _ _ h ↦ (hS_re p hp).1.ne (by simpa using congrArg Complex.re h))] at hzero
  have hpole_sum : (∑ q ∈ S, N q / deriv D q * ∫ x in a..b, (↑x + ↑c * I - q)⁻¹) -
      (∑ q ∈ S, N q / deriv D q * ∫ x in a..b, (↑x + ↑d * I - q)⁻¹) +
      I * (∑ q ∈ S, N q / deriv D q * ∫ y in c..d, (↑b + ↑y * I - q)⁻¹) -
      I * (∑ q ∈ S, N q / deriv D q * ∫ y in c..d, (↑a + ↑y * I - q)⁻¹) =
      2 * (Real.pi : ℂ) * I * ∑ q ∈ S, N q / deriv D q := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q hq ↦ by
      linear_combination (N q / deriv D q) * Complex.integral_boundary_rect_inv_sub
        (hS_re q hq).1 (hS_re q hq).2 (hS_im q hq).1 (hS_im q hq).2
  linear_combination hzero + hpole_sum

end ContourEngine

section WatsonProof

private noncomputable def wExp (u : ℂ) : ℂ := cexp (2 * π * I * u)

private lemma wExp_ne_zero (u : ℂ) : wExp u ≠ 0 := Complex.exp_ne_zero _

private lemma wExp_add_int (u : ℂ) (k : ℤ) : wExp (u + (k : ℂ)) = wExp u := by
  simp only [wExp, mul_add, Complex.exp_add, show 2 * π * I * (k : ℂ) = (k : ℂ) * (2 * π * I)
    by ring, exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma wExp_add_zsmul {q τ : ℂ} (hqτ : cexp (2 * π * I * τ) = q) (u : ℂ) (k : ℤ) :
    wExp (u + (k : ℂ) * τ) = wExp u * q ^ k := by
  simp only [wExp, mul_add, Complex.exp_add, show 2 * π * I * ((k : ℂ) * τ) =
    (k : ℂ) * (2 * π * I * τ) by ring, exp_intCast_mul, hqτ]

private lemma wExp_eq_wExp_iff (u v : ℂ) : wExp u = wExp v ↔ ∃ k : ℤ, u = v + k := by
  simp only [wExp]
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, Complex.exp_eq_one_iff]
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ h2pi (by linear_combination hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩⟩

private lemma exists_tau_cexp_eq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ cexp (2 * π * I * τ) = q := by
  let τ : ℂ := ((Complex.arg q / (2 * π) : ℝ) : ℂ) + ((-Real.log ‖q‖ / (2 * π) : ℝ) : ℂ) * I
  refine ⟨τ, by
    dsimp only [τ]; rw [add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_im, I_re]
    simpa using div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hq0) hq)) (by positivity), ?_⟩
  rw [show 2 * π * I * τ = Complex.log q by
    rw [← Complex.re_add_im (Complex.log q), Complex.log_re, Complex.log_im]
    dsimp only [τ]; push_cast; field_simp [Real.pi_ne_zero]; ring_nf; rw [I_sq]; ring,
    Complex.exp_log hq0]

private lemma exists_wExp_eq {z : ℂ} (hz : z ≠ 0) : ∃ u : ℂ, wExp u = z :=
  ⟨Complex.log z / (2 * π * I), by simp only [wExp, mul_div_cancel₀ _
    (by simp [Real.pi_ne_zero, I_ne_zero] : (2 * π * I : ℂ) ≠ 0), Complex.exp_log hz]⟩

private lemma norm_wExp_eq (u : ℂ) : ‖wExp u‖ = Real.exp (-2 * π * u.im) := by
  rw [wExp, Complex.norm_exp]; congr 1
  rw [show 2 * (π : ℂ) * I * u = ((2 * π : ℝ) : ℂ) * (I * u) by push_cast; ring]
  simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, sub_zero, one_mul]; ring

private noncomputable def watsonNum {M : ℕ} (b : Fin M → ℂ) (q x u : ℂ) : ℂ :=
  -(wExp u)⁻¹ * (∏ k : Fin M, TauCeti.qPochhammerInf (b k * wExp u) q) *
    qThetaSeries q (-wExp u / x)

private noncomputable def watsonDen {N : ℕ} (a : Fin (N + 1) → ℂ) (q u : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (wExp u)⁻¹ q *
    ∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r * wExp u) q

private noncomputable def watsonKernel {N M : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ)
    (q x u : ℂ) : ℂ := watsonNum b q x u / watsonDen a q u

private lemma watsonKernel_periodic {N M : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ)
    (q x : ℂ) : Function.Periodic (watsonKernel a b q x) 1 := fun u ↦ by
  simp only [watsonKernel, watsonNum, watsonDen,
    show wExp (u + 1) = wExp u by simpa using wExp_add_int u 1]

private lemma hasDerivAt_wExp (u : ℂ) : HasDerivAt wExp (2 * π * I * wExp u) u := by
  change HasDerivAt (fun x ↦ cexp (2 * π * I * x)) (2 * π * I * cexp (2 * π * I * u)) u
  exact (((hasDerivAt_id u).const_mul (2 * π * I)).cexp).congr_deriv (by simp [mul_comm])

private lemma differentiable_wExp : Differentiable ℂ wExp :=
  fun u ↦ (hasDerivAt_wExp u).differentiableAt

private lemma differentiable_watsonNum {M : ℕ} (b : Fin M → ℂ) {q x : ℂ}
    (hq : ‖q‖ < 1) (hx0 : x ≠ 0) : Differentiable ℂ (watsonNum b q x) :=
  (((differentiable_wExp.inv wExp_ne_zero).neg).mul (Differentiable.fun_finsetProd fun _ _ ↦
    (TauCeti.differentiable_qPochhammerInf_left hq).comp
      ((differentiable_const _).mul differentiable_wExp))).mul fun u ↦
    ((differentiableOn_qThetaSeries hq).differentiableAt (isOpen_compl_singleton.mem_nhds
      (div_ne_zero (neg_ne_zero.mpr (wExp_ne_zero u)) hx0))).comp u
      ((differentiable_wExp u).neg.div_const x)

private lemma differentiable_watsonDen {N : ℕ} (a : Fin (N + 1) → ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) : Differentiable ℂ (watsonDen a q) :=
  ((differentiable_const _).mul ((TauCeti.differentiable_qPochhammerInf_left hq).comp
    (differentiable_wExp.inv wExp_ne_zero))).mul (Differentiable.fun_finsetProd fun r _ ↦
      (TauCeti.differentiable_qPochhammerInf_left hq).comp
        ((differentiable_const (a r)).mul differentiable_wExp))

private lemma qPochhammerInf_eq_zero_iff' {a q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q = 0 ↔ ∃ k : ℕ, a * q ^ k = 1 :=
  ⟨fun h0 ↦ by by_contra hne; push Not at hne; exact TauCeti.qPochhammerInf_ne_zero hq hne h0,
    fun ⟨k, hk⟩ ↦ by rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a (k + 1),
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨k, Nat.lt_succ_self k, hk⟩, zero_mul]⟩

private lemma qPochhammer_ne_zero_of_qPochhammerInf_ne_zero {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (n : ℕ) : TauCeti.qPochhammer a q n ≠ 0 := fun h0 ↦
  ha (by rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n, h0, zero_mul])

private lemma mul_pow_ne_one_of_qPochhammerInf_ne_zero {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (k : ℕ) : a * q ^ k ≠ 1 := fun h1 ↦
  ha ((qPochhammerInf_eq_zero_iff' hq).mpr ⟨k, h1⟩)

private lemma watsonDen_eq_zero_iff {N : ℕ} (a : Fin (N + 1) → ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (u : ℂ) : watsonDen a q u = 0 ↔
      (∃ n : ℕ, wExp u = q ^ n) ∨ (∃ r : Fin (N + 1), ∃ m : ℕ, a r * wExp u * q ^ m = 1) := by
  rw [watsonDen, mul_eq_zero, mul_eq_zero,
    or_iff_right (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, qPochhammerInf_eq_zero_iff' hq]
  exact ⟨fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ .inl ⟨n, inv_inj.mp (eq_inv_of_mul_eq_one_left hn)⟩) .inr,
    fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ .inl ⟨n, by rw [hn, inv_mul_cancel₀ (pow_ne_zero n hq0)]⟩) .inr⟩

private lemma prod_fin_ite_lt_qPochhammer {N M : ℕ} (hMN : M ≤ N) (b : Fin M → ℂ) (q : ℂ)
    (n : ℕ) : (∏ k : Fin N, TauCeti.qPochhammer (if h : (k : ℕ) < M then b ⟨k, h⟩ else 0) q n) =
      ∏ k : Fin M, TauCeti.qPochhammer (b k) q n := by
  let f : Fin N → ℂ := fun k ↦ TauCeti.qPochhammer (if h : (k : ℕ) < M then b ⟨k, h⟩ else 0) q n
  change ∏ k : Fin N, f k = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N ↦ (k : ℕ) < M) f,
    Finset.prod_eq_one (s := Finset.univ.filter (fun k : Fin N ↦ ¬(k : ℕ) < M))
      fun k hk ↦ by simp [f, (Finset.mem_filter.mp hk).2], mul_one]
  exact Finset.prod_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin M))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun j _ ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    (fun k hk ↦ by simp only [f, (Finset.mem_filter.mp hk).2, ↓reduceDIte])

private lemma two_mul_choose_two (K : ℕ) :
    (((K + 1).choose 2 : ℕ) : ℤ) * 2 = (K : ℤ) * ((K : ℤ) + 1) := by
  have h2 : (K + 1).choose 2 * 2 = K * (K + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (K + 1) K]
    exact Nat.div_mul_cancel (Nat.even_mul_succ_self K).two_dvd
  exact_mod_cast h2

private lemma choose_two_int_pos (K : ℕ) :
    (((K + 1).choose 2 : ℕ) : ℤ) = (K : ℤ) + (K : ℤ) * ((K : ℤ) - 1) / 2 := by
  linarith [two_mul_choose_two K, Int.ediv_mul_cancel (Int.even_mul_pred_self (K : ℤ)).two_dvd]

private lemma choose_two_int_neg (K : ℕ) :
    (((K + 1).choose 2 : ℕ) : ℤ) = (-(K : ℤ)) * (-(K : ℤ) - 1) / 2 := by
  linarith [two_mul_choose_two K, Int.ediv_mul_cancel (Int.even_mul_pred_self (-(K : ℤ))).two_dvd]

private lemma hm1_inv_eq (K : ℕ) : ((-1 : ℂ) ^ K)⁻¹ = (-1 : ℂ) ^ K :=
  inv_eq_of_mul_eq_one_right <| by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma qThetaSeries_neg_inv {q y : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0) :
    qThetaSeries q (-1 / y) = -y⁻¹ * TauCeti.qPochhammerInf q q *
      (TauCeti.qPochhammerInf y q * TauCeti.qPochhammerInf (q / y) q) := by
  have hi := qThetaSeries_inv hq (neg_ne_zero.mpr hy)
  rw [inv_neg, qThetaSeries_eq_tripleProduct hq (neg_ne_zero.mpr hy), neg_neg,
    show -q / -y = q / y by ring] at hi
  rw [show (-1 : ℂ) / y = -(y⁻¹) by ring, show qThetaSeries q (-y⁻¹) =
    (-y)⁻¹ * ((-y) * qThetaSeries q (-y⁻¹)) by field_simp [hy], ← hi]; ring

private lemma qThetaSeries_neg_div_mul_pow {q z x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hz : z ≠ 0) (hx : x ≠ 0) (K : ℕ) : qThetaSeries q (-(z * q ^ K) / x) =
      (-1 : ℂ) ^ K * z⁻¹ ^ K * x ^ K * q ^ K * (q ^ ((K + 1).choose 2))⁻¹ *
        qThetaSeries q (-z / x) := by
  have h1 := qThetaSeries_mul_zpow hq hq0 (div_ne_zero (neg_ne_zero.mpr hz) hx) (K : ℤ)
  rw [show (-z / x) * q ^ (K : ℤ) = -(z * q ^ K) / x by rw [zpow_natCast]; ring] at h1
  have hq_inv : (q ^ ((K : ℤ) * ((K : ℤ) - 1) / 2))⁻¹ = q ^ K * (q ^ ((K + 1).choose 2))⁻¹ := by
    rw [← zpow_natCast q K, ← zpow_natCast q ((K + 1).choose 2), ← zpow_neg, ← zpow_neg,
      ← zpow_add₀ hq0]
    exact congrArg (q ^ ·) (by linarith [choose_two_int_pos K])
  rw [h1, zpow_neg, zpow_neg, zpow_natCast, div_pow, inv_div, neg_eq_neg_one_mul z, mul_pow,
    div_eq_mul_inv, mul_inv, hm1_inv_eq K, hq_inv]; ring

private lemma qThetaSeries_neg_div_mul_inv_pow {q z x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hz : z ≠ 0) (hx : x ≠ 0) (K : ℕ) : qThetaSeries q (-(z * (q ^ K)⁻¹) / x) =
      (-1 : ℂ) ^ K * z ^ K * (x ^ K)⁻¹ * (q ^ ((K + 1).choose 2))⁻¹ *
        qThetaSeries q (-z / x) := by
  have h1 := qThetaSeries_mul_zpow hq hq0 (div_ne_zero (neg_ne_zero.mpr hz) hx) (-(K : ℤ))
  rw [show (-z / x) * q ^ (-(K : ℤ)) = -(z * (q ^ K)⁻¹) / x by
    rw [zpow_neg, zpow_natCast]; ring] at h1
  rw [h1, neg_neg, zpow_natCast, div_pow, neg_eq_neg_one_mul z, mul_pow, show q ^
    (-((-(K : ℤ)) * ((-(K : ℤ)) - 1) / 2)) = (q ^ ((K + 1).choose 2))⁻¹ by
      rw [← zpow_natCast, ← zpow_neg, ← choose_two_int_neg K] ]; ring

private lemma qPochhammerInf_mul_inv_pow_eq {c q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hc : c ≠ 0) (K : ℕ) : TauCeti.qPochhammerInf (c * (q ^ K)⁻¹) q =
      (-1 : ℂ) ^ K * c ^ K * (q ^ ((K + 1).choose 2))⁻¹ *
        TauCeti.qPochhammer (q / c) q K * TauCeti.qPochhammerInf c q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq _ K, show c * (q ^ K)⁻¹ * q ^ K = c by
    field_simp [pow_ne_zero K hq0], qPochhammer_mul_inv_pow_eq hq0 hc K]

private lemma prod_qPochhammerInf_mul_inv_pow {K : ℕ} (c : Fin K → ℂ) {a₀ q w : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha₀ : a₀ ≠ 0) (hc : ∀ i, c i ≠ 0) {m : ℕ}
    (hw : w = a₀⁻¹ * q ^ (-(m : ℤ))) :
    (∏ i : Fin K, TauCeti.qPochhammerInf (c i * w) q) =
      ((-1 : ℂ) ^ m) ^ K * ((∏ i : Fin K, c i) / a₀ ^ K) ^ m * ((q ^ ((m + 1).choose 2))⁻¹) ^ K *
        (∏ i : Fin K, TauCeti.qPochhammer (a₀ * q / c i) q m) *
        ∏ i : Fin K, TauCeti.qPochhammerInf (c i / a₀) q := by
  have hsh : ∀ i : Fin K, TauCeti.qPochhammerInf (c i * w) q = (-1 : ℂ) ^ m * c i ^ m *
      (a₀ ^ m)⁻¹ * (q ^ ((m + 1).choose 2))⁻¹ * TauCeti.qPochhammer (a₀ * q / c i) q m *
      TauCeti.qPochhammerInf (c i / a₀) q := fun i ↦ by
    rw [show c i * w = (c i / a₀) * (q ^ m)⁻¹ by rw [hw, zpow_neg, zpow_natCast]; ring,
      qPochhammerInf_mul_inv_pow_eq hq hq0 (div_ne_zero (hc i) ha₀) m,
      show q / (c i / a₀) = a₀ * q / c i by field_simp [ha₀, hc i], div_pow, div_eq_mul_inv]; ring
  simp only [hsh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [Finset.prod_pow, div_pow]; ring

private lemma prod_qPochhammerInf_mul_w_mul_inv_pow {K : ℕ} (c : Fin K → ℂ) {w q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) (hc : ∀ i, c i ≠ 0) (M : ℕ) :
    (∏ i : Fin K, TauCeti.qPochhammerInf (c i * (w * (q ^ M)⁻¹)) q) =
      ((-1 : ℂ) ^ M) ^ K * ((∏ i : Fin K, c i) * w ^ K) ^ M * ((q ^ ((M + 1).choose 2))⁻¹) ^ K *
        (∏ i : Fin K, TauCeti.qPochhammer (q / (c i * w)) q M *
          TauCeti.qPochhammerInf (c i * w) q) := by
  have hsh : ∀ i : Fin K, TauCeti.qPochhammerInf (c i * (w * (q ^ M)⁻¹)) q =
      (-1 : ℂ) ^ M * c i ^ M * w ^ M * (q ^ ((M + 1).choose 2))⁻¹ *
        (TauCeti.qPochhammer (q / (c i * w)) q M * TauCeti.qPochhammerInf (c i * w) q) := fun i ↦ by
    rw [← mul_assoc, qPochhammerInf_mul_inv_pow_eq hq hq0 (mul_ne_zero (hc i) hw) M, mul_pow]; ring
  simp only [hsh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [Finset.prod_pow, mul_pow]; ring

private lemma qPochhammerInf_div_qPochhammer {c q : ℂ} (hq : ‖q‖ < 1) (n : ℕ)
    (hc : TauCeti.qPochhammer c q n ≠ 0) :
    TauCeti.qPochhammerInf (c * q ^ n) q = TauCeti.qPochhammerInf c q / TauCeti.qPochhammer c q n :=
  eq_div_of_mul_eq hc (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq])

private lemma qPochhammer_eq_div_qPochhammerInf {c q : ℂ} (hq : ‖q‖ < 1) (n : ℕ)
    (hc : TauCeti.qPochhammerInf (c * q ^ n) q ≠ 0) :
    TauCeti.qPochhammer c q n = TauCeti.qPochhammerInf c q / TauCeti.qPochhammerInf (c * q ^ n) q :=
  eq_div_of_mul_eq hc (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n).symm

private lemma qPochhammerInf_ne_zero_of_ne_zpow {c q : ℂ} (hq : ‖q‖ < 1)
    (hc : ∀ m : ℤ, c ≠ q ^ m) : TauCeti.qPochhammerInf c q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ hc (-(k : ℤ))
    (by rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hk)

private lemma qPochhammer_ne_zero_of_ne_zpow {c q : ℂ} (hc : ∀ m : ℤ, c ≠ q ^ m) (n : ℕ) :
    TauCeti.qPochhammer c q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _ hk
  exact hc (-(k : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hk)

private lemma tprod_one_sub_pow_mul_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (m + 1) * 1)) = TauCeti.qPochhammerInf q q := by
  simpa only [mul_one, TauCeti.qPochhammerInf_def] using TauCeti.tprod_one_sub_pow_mul_eq hq 1

private lemma differentiable_qPochhammerInf_mul_wExp (c q : ℂ) (hq : ‖q‖ < 1) :
    Differentiable ℂ (fun u ↦ TauCeti.qPochhammerInf (c * wExp u) q) :=
  (TauCeti.differentiable_qPochhammerInf_left hq).comp ((differentiable_const c).mul
    differentiable_wExp)

private lemma pow_succ_div_pow_succ {z : ℂ} (hz : z ≠ 0) {M N : ℕ} (hMN : M ≤ N) :
    z ^ (M + 1) / z ^ (N + 1) = (z⁻¹) ^ (N - M) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz,
    show ((M + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) = -((N - M : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, inv_pow]

private lemma watsonNum_div_deriv_upper {N M : ℕ} (hMN : M ≤ N)
    (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) {q x u₀ : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (ha_one : ∀ r, ∀ m : ℤ, a r ≠ q ^ m) (hb_inf : ∀ k, TauCeti.qPochhammerInf (b k) q ≠ 0)
    {n : ℕ} (hwu : wExp u₀ = q ^ n) :
    watsonDen a q u₀ = 0 ∧ deriv (watsonDen a q) u₀ ≠ 0 ∧
      watsonNum b q x u₀ / deriv (watsonDen a q) u₀ =
        ((2 * π * I * TauCeti.qPochhammerInf q q *
            ∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r) q)⁻¹ *
          (x⁻¹ * TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q *
            ∏ k : Fin M, TauCeti.qPochhammerInf (b k) q)) *
          basicHypergeomTerm a
            (fun k : Fin N ↦ if h : (k : ℕ) < M then b ⟨k, h⟩ else 0) q x n := by
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  let G : ℂ → ℂ := fun u ↦ TauCeti.qPochhammerInf q q * TauCeti.qPochhammer (wExp u)⁻¹ q n *
    (∏' m : ℕ, (1 - q ^ (m + 1) * ((wExp u)⁻¹ * q ^ n))) *
    ∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r * wExp u) q
  have hfac : watsonDen a q = fun u ↦ (1 - (wExp u)⁻¹ * q ^ n) * G u := by
    ext u; simp only [watsonDen, G]
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (wExp u)⁻¹ n,
      TauCeti.qPochhammerInf_def ((wExp u)⁻¹ * q ^ n) q]; ring
  have hG_diff : DifferentiableAt ℂ G u₀ := by
    have hqP : Differentiable ℂ (fun u ↦ TauCeti.qPochhammer (wExp u)⁻¹ q n) := by
      simp_rw [TauCeti.qPochhammer_def]; exact Differentiable.fun_finsetProd fun _ _ ↦
        (differentiable_const 1).sub ((differentiable_wExp.inv wExp_ne_zero).mul_const _)
    exact ((((differentiable_const _).mul hqP).mul (differentiableOn_univ.mp <|
      TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_univ (differentiableOn_const q)
        (fun _ _ ↦ hq) ((differentiable_wExp.inv wExp_ne_zero).mul_const _).differentiableOn)).mul
      (Differentiable.fun_finsetProd fun r _ ↦ differentiable_qPochhammerInf_mul_wExp _ q hq)) u₀
  have hderiv_eq : deriv (watsonDen a q) u₀ = 2 * π * I * G u₀ := by
    have hlin : HasDerivAt (fun u ↦ 1 - (wExp u)⁻¹ * q ^ n) (2 * π * I) u₀ :=
      ((((hasDerivAt_wExp u₀).inv (wExp_ne_zero u₀)).mul_const (q ^ n)).const_sub
        (1 : ℂ)).congr_deriv (by rw [hwu]; field_simp [hqn])
    have hm := hlin.mul hG_diff.hasDerivAt
    rw [hwu, inv_mul_cancel₀ hqn, sub_self, zero_mul, add_zero] at hm; exact hfac ▸ hm.deriv
  have htprod1 : (∏' m : ℕ, (1 - q ^ (m + 1) * ((q ^ n)⁻¹ * q ^ n))) =
      TauCeti.qPochhammerInf q q := by rw [inv_mul_cancel₀ hqn]; exact tprod_one_sub_pow_mul_one hq
  have hqP_inv : TauCeti.qPochhammer (q ^ n)⁻¹ q n =
      (-1 : ℂ) ^ n * (q ^ ((n + 1).choose 2))⁻¹ * TauCeti.qPochhammer q q n := by
    simpa only [one_mul, one_pow, mul_one, div_one] using
      qPochhammer_mul_inv_pow_eq (q := q) (t := (1 : ℂ)) hq0 one_ne_zero n
  have ha_ne : ∀ r, TauCeti.qPochhammer (a r) q n ≠ 0 :=
    fun r ↦ qPochhammer_ne_zero_of_ne_zpow (ha_one r) n
  have hG_eq : G u₀ = TauCeti.qPochhammerInf q q ^ 2 *
      ((-1 : ℂ) ^ n * (q ^ ((n + 1).choose 2))⁻¹ * TauCeti.qPochhammer q q n) *
      ((∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r) q) /
        ∏ r : Fin (N + 1), TauCeti.qPochhammer (a r) q n) := by
    simp only [G, hwu, htprod1, hqP_inv, fun r ↦ qPochhammerInf_div_qPochhammer hq n (ha_ne r),
      Finset.prod_div_distrib]; ring
  have hqinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hqch_ne : (q ^ ((n + 1).choose 2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
  have hqq_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hap_ne : (∏ r : Fin (N + 1), TauCeti.qPochhammer (a r) q n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha_ne r
  have ha_inf_prod_ne : (∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ qPochhammerInf_ne_zero_of_ne_zpow hq (ha_one r)
  have hm1_ne : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hG_ne : G u₀ ≠ 0 := by rw [hG_eq]; simp [hq0, hqinf_ne, hqq_ne, ha_inf_prod_ne, hap_ne]
  refine ⟨(watsonDen_eq_zero_iff a hq hq0 u₀).mpr (.inl ⟨n, hwu⟩),
    by rw [hderiv_eq]; exact mul_ne_zero h2pi_ne hG_ne, ?_⟩
  have hb_ne : ∀ k, TauCeti.qPochhammer (b k) q n ≠ 0 :=
    fun k ↦ qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq (hb_inf k) n
  have hbp_ne : (∏ k : Fin M, TauCeti.qPochhammer (b k) q n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb_ne k
  have hθ_eq : qThetaSeries q (-q ^ n / x) = (-1 : ℂ) ^ n * x ^ n * q ^ n *
      (q ^ ((n + 1).choose 2))⁻¹ * (-x⁻¹ * TauCeti.qPochhammerInf q q *
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q)) := by
    have h := qThetaSeries_neg_div_mul_pow hq hq0 one_ne_zero hx0 n
    rwa [one_mul, inv_one, one_pow, mul_one, qThetaSeries_neg_inv hq hx0] at h
  rw [hderiv_eq, hG_eq, basicHypergeomTerm_def, prod_fin_ite_lt_qPochhammer hMN,
    show ((1 : ℤ) + (N : ℤ) - ((N + 1 : ℕ) : ℤ)) = 0 by omega, zpow_zero, mul_one]
  simp only [watsonNum, hwu, hθ_eq, fun k ↦ qPochhammerInf_div_qPochhammer hq n (hb_ne k),
    Finset.prod_div_distrib]
  field_simp [hq0, hqn, hqch_ne, hm1_ne, hqq_ne, hbp_ne, hap_ne, ha_inf_prod_ne, hqinf_ne,
    h2pi_ne, hx0]

private lemma watsonNum_div_deriv_lower {N M : ℕ} (hMN : M ≤ N)
    (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) {q x u₀ : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (ha0 : ∀ r, a r ≠ 0) (hb0 : ∀ k, b k ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℤ, a r ≠ a j * q ^ m) (ha_one : ∀ r, ∀ m : ℤ, a r ≠ q ^ m)
    (j : Fin (N + 1)) {m : ℕ} (hwu : wExp u₀ = (a j)⁻¹ * q ^ (-(m : ℤ))) :
    watsonDen a q u₀ = 0 ∧ deriv (watsonDen a q) u₀ ≠ 0 ∧
      watsonNum b q x u₀ / deriv (watsonDen a q) u₀ =
        (-(2 * π * I * x * TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a j) q *
            ∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q)⁻¹ *
          (TauCeti.qPochhammerInf (a j * x) q * TauCeti.qPochhammerInf (q / (a j * x)) q *
            ∏ k : Fin M, TauCeti.qPochhammerInf (b k / a j) q)) *
          basicHypergeomTerm (Fin.cons (a j) (fun k : Fin M ↦ a j * q / b k))
            (fun i : Fin N ↦ a j * q / a (j.succAbove i)) q
            ((a j * q) ^ (N - M) * q * (∏ k : Fin M, b k) /
              (x * ∏ r : Fin (N + 1), a r)) m := by
  have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
  have haj : a j ≠ 0 := ha0 j
  have haw_eq : a j * wExp u₀ * q ^ m = 1 := by
    rw [hwu, zpow_neg, zpow_natCast]; field_simp [haj, hqm]
  have hwu_inv : (wExp u₀)⁻¹ = a j * q ^ m := by
    rw [hwu, mul_inv, inv_inv, zpow_neg, zpow_natCast, inv_inv]
  let G : ℂ → ℂ := fun u ↦ TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (wExp u)⁻¹ q *
    TauCeti.qPochhammer (a j * wExp u) q m *
    (∏' p : ℕ, (1 - q ^ (p + 1) * (a j * q ^ m * wExp u))) *
    ∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) * wExp u) q
  have hfac : watsonDen a q = fun u ↦ (1 - a j * wExp u * q ^ m) * G u := by
    ext u; simp only [watsonDen, G]
    rw [Fin.prod_univ_succAbove (fun r ↦ TauCeti.qPochhammerInf (a r * wExp u) q) j,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a j * wExp u) m,
      TauCeti.qPochhammerInf_def (a j * wExp u * q ^ m) q]
    simp_rw [show ∀ p : ℕ, 1 - q ^ (p + 1) * (a j * wExp u * q ^ m) =
      1 - q ^ (p + 1) * (a j * q ^ m * wExp u) by intro p; ring]; ring
  have hG_diff : DifferentiableAt ℂ G u₀ := by
    have h2 : Differentiable ℂ (fun u ↦ TauCeti.qPochhammer (a j * wExp u) q m) := by
      simp_rw [TauCeti.qPochhammer_def]; exact Differentiable.fun_finsetProd fun _ _ ↦
        (differentiable_const 1).sub
          (((differentiable_const (a j)).mul differentiable_wExp).mul_const _)
    exact (((((differentiable_const _).mul ((TauCeti.differentiable_qPochhammerInf_left hq).comp
      (differentiable_wExp.inv wExp_ne_zero))).mul h2).mul (differentiableOn_univ.mp <|
        TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_univ (differentiableOn_const q)
          (fun _ _ ↦ hq) ((differentiable_const _).mul differentiable_wExp).differentiableOn)).mul
      (Differentiable.fun_finsetProd fun i _ ↦ differentiable_qPochhammerInf_mul_wExp _ q hq)) u₀
  have hderiv_eq : deriv (watsonDen a q) u₀ = -(2 * π * I) * G u₀ := by
    have hlin : HasDerivAt (fun u ↦ 1 - a j * wExp u * q ^ m) (-(2 * π * I)) u₀ :=
      ((((hasDerivAt_wExp u₀).const_mul (a j)).mul_const (q ^ m)).const_sub
        (1 : ℂ)).congr_deriv (by linear_combination -(2 * π * I) * haw_eq)
    have hm := hlin.mul hG_diff.hasDerivAt
    rw [haw_eq, sub_self, zero_mul, add_zero] at hm; exact hfac ▸ hm.deriv
  have htprod1 : (∏' p : ℕ, (1 - q ^ (p + 1) * (a j * q ^ m * wExp u₀))) =
      TauCeti.qPochhammerInf q q := by
    rw [show a j * q ^ m * wExp u₀ = 1 by linear_combination haw_eq]
    exact tprod_one_sub_pow_mul_one hq
  have haj_ne : TauCeti.qPochhammer (a j) q m ≠ 0 := qPochhammer_ne_zero_of_ne_zpow (ha_one j) m
  have hqP_one : TauCeti.qPochhammer (a j * wExp u₀) q m =
      (-1 : ℂ) ^ m * (q ^ ((m + 1).choose 2))⁻¹ * TauCeti.qPochhammer q q m := by
    rw [show a j * wExp u₀ = (q ^ m)⁻¹ by
      rw [hwu, zpow_neg, zpow_natCast, mul_inv_cancel_left₀ haj] ]
    simpa only [one_mul, one_pow, mul_one, div_one] using
      qPochhammer_mul_inv_pow_eq (q := q) (t := (1 : ℂ)) hq0 one_ne_zero m
  have har_prod := prod_qPochhammerInf_mul_inv_pow (fun i : Fin N ↦ a (j.succAbove i))
    hq hq0 haj (fun i ↦ ha0 _) hwu
  rw [show (∏ i : Fin N, a (j.succAbove i)) / a j ^ N = (∏ r : Fin (N + 1), a r) / a j ^ (N + 1) by
    rw [Fin.prod_univ_succAbove a j, pow_succ']; field_simp [haj] ] at har_prod
  have hG_eq : G u₀ = TauCeti.qPochhammerInf q q ^ 2 *
      (TauCeti.qPochhammerInf (a j) q / TauCeti.qPochhammer (a j) q m) *
      ((-1 : ℂ) ^ m * (q ^ ((m + 1).choose 2))⁻¹ * TauCeti.qPochhammer q q m) *
      (((-1 : ℂ) ^ m) ^ N * ((∏ r : Fin (N + 1), a r) / a j ^ (N + 1)) ^ m *
        ((q ^ ((m + 1).choose 2))⁻¹) ^ N *
        (∏ i : Fin N, TauCeti.qPochhammer (a j * q / a (j.succAbove i)) q m) *
        ∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q) := by
    simp only [G, hwu_inv, htprod1, qPochhammerInf_div_qPochhammer hq m haj_ne, hqP_one, har_prod]
    ring
  have hqinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have haj_inf_ne := qPochhammerInf_ne_zero_of_ne_zpow hq (ha_one j)
  have hm1_ne : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  have hqch_ne : (q ^ ((m + 1).choose 2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
  have ha_prod_ne : (∏ r : Fin (N + 1), a r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha0 r
  have har_qP_ne : (∏ i : Fin N, TauCeti.qPochhammer (a j * q / a (j.succAbove i)) q m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro p _ hp
      apply ha_sep (j.succAbove i) j (Fin.succAbove_ne j i) ((p : ℤ) + 1)
      field_simp [ha0 _] at hp
      rw [show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ', ← mul_assoc]
      exact hp.symm
  have ha_div_inf_ne : (∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ qPochhammerInf_ne_zero_of_ne_zpow hq fun p hp ↦
      ha_sep (j.succAbove i) j (Fin.succAbove_ne j i) p (by rwa [div_eq_iff haj, mul_comm] at hp)
  have hqq_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hG_ne : G u₀ ≠ 0 := by rw [hG_eq]; simp [hq0, hqinf_ne, haj_inf_ne, haj_ne, hm1_ne,
    hqch_ne, hqq_ne, ha_prod_ne, haj, har_qP_ne, ha_div_inf_ne]
  refine ⟨(watsonDen_eq_zero_iff a hq hq0 u₀).mpr (.inr ⟨j, m, haw_eq⟩),
    by rw [hderiv_eq]; exact mul_ne_zero (neg_ne_zero.mpr h2pi_ne) hG_ne, ?_⟩
  have hbk_prod := prod_qPochhammerInf_mul_inv_pow b hq hq0 haj hb0 hwu
  have hθ_eq : qThetaSeries q (-wExp u₀ / x) = (-1 : ℂ) ^ m * ((a j * x) ^ m)⁻¹ *
      (q ^ ((m + 1).choose 2))⁻¹ * (-(a j * x)⁻¹ * TauCeti.qPochhammerInf q q *
        (TauCeti.qPochhammerInf (a j * x) q * TauCeti.qPochhammerInf (q / (a j * x)) q)) := by
    have hajx : a j * x ≠ 0 := mul_ne_zero haj hx0
    have h := qThetaSeries_neg_div_mul_inv_pow hq hq0 one_ne_zero hajx m
    rwa [one_mul, one_pow, mul_one, qThetaSeries_neg_inv hq hajx,
      ← show -wExp u₀ / x = -(q ^ m)⁻¹ / (a j * x) by rw [hwu, zpow_neg, zpow_natCast]; ring] at h
  have hbh : basicHypergeomTerm (Fin.cons (a j) (fun k : Fin M ↦ a j * q / b k))
      (fun i : Fin N ↦ a j * q / a (j.succAbove i)) q
      ((a j * q) ^ (N - M) * q * (∏ k : Fin M, b k) / (x * ∏ r : Fin (N + 1), a r)) m =
      ((TauCeti.qPochhammer (a j) q m * ∏ k : Fin M, TauCeti.qPochhammer (a j * q / b k) q m) /
        (TauCeti.qPochhammer q q m *
          ∏ i : Fin N, TauCeti.qPochhammer (a j * q / a (j.succAbove i)) q m)) *
        ((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ (N - M) *
        ((a j * q) ^ (N - M) * q * (∏ k : Fin M, b k) / (x * ∏ r : Fin (N + 1), a r)) ^ m := by
    rw [basicHypergeomTerm_def, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    rw [show ((1 : ℤ) + (N : ℤ) - ((M + 1 : ℕ) : ℤ)) = ((N - M : ℕ) : ℤ) by omega, zpow_natCast]
  have hq_nm_ne : (q ^ (N - M)) ^ m ≠ 0 := pow_ne_zero m (pow_ne_zero (N - M) hq0)
  rw [hderiv_eq, hG_eq, hbh]; simp only [watsonNum, hwu_inv, hbk_prod, hθ_eq, div_pow, mul_pow]
  rw [show (a j ^ m * x ^ m)⁻¹ = (a j ^ m)⁻¹ * (x ^ m)⁻¹ by rw [mul_inv],
    ← show ((-1 : ℂ) ^ m) ^ (M + 1) / ((-1 : ℂ) ^ m) ^ (N + 1) = ((-1 : ℂ) ^ m) ^ (N - M) by
      rw [pow_succ_div_pow_succ hm1_ne hMN, hm1_inv_eq m],
    eq_div_of_mul_eq hq_nm_ne (show ((q ^ ((m + 1).choose 2))⁻¹) ^ (M + 1) /
        ((q ^ ((m + 1).choose 2))⁻¹) ^ (N + 1) = (q ^ (m.choose 2)) ^ (N - M) *
          (q ^ (N - M)) ^ m by
      rw [pow_succ_div_pow_succ hqch_ne hMN, inv_inv, show (m + 1).choose 2 = m.choose 2 + m by
        rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm], pow_add, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm (m.choose 2), mul_comm m]; rw [pow_mul, pow_mul]).symm,
    ← show (a j ^ (N + 1)) ^ m / ((a j ^ M) ^ m * a j ^ m) = (a j ^ (N - M)) ^ m by
      rw [show N + 1 = (M + 1) + (N - M) by omega, pow_add, mul_pow, pow_succ', mul_pow]
      field_simp [haj] ]
  field_simp [haj, hx0, hqm, hm1_ne, hqch_ne, hqq_ne, haj_ne, haj_inf_ne,
    h2pi_ne, hqinf_ne, ha_prod_ne, har_qP_ne, ha_div_inf_ne, hq0, hq_nm_ne]
  ring

private lemma exists_delta_half_le_norm_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ ρ > (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ ρ → (1 / 2 : ℝ) ≤ ‖TauCeti.qPochhammerInf z q‖ := by
  have hlim : Tendsto (fun z : ℂ ↦ ‖TauCeti.qPochhammerInf z q‖) (nhds 0) (nhds 1) := by
    simpa only [norm_one, id_eq] using
      (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (𝕜 := ℂ) hq tendsto_id).norm
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  exact ⟨ε / 2, half_pos hε, fun z hz ↦ (hεb (by rw [dist_zero_right]; linarith)).le⟩

private lemma exists_contour_shifts {N : ℕ} (a : Fin (N + 1) → ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (ha0 : ∀ r, a r ≠ 0) :
    ∃ (α : Fin (N + 1) → ℂ) (x₀ δ : ℝ),
      (∀ r, wExp (α r) = a r) ∧ (∀ n : ℕ, ∀ k : ℤ, x₀ ≠ (n : ℝ) * τ.re + k) ∧
      (∀ r : Fin (N + 1), ∀ m : ℕ, ∀ k : ℤ, x₀ ≠ -(α r).re - (m : ℝ) * τ.re + k) ∧
      0 < δ ∧ δ < τ.im ∧ (∀ r : Fin (N + 1), ∀ k : ℤ, δ ≠ -(α r).im + (k : ℝ) * τ.im) := by
  let α : Fin (N + 1) → ℂ := fun r ↦ Classical.choose (exists_wExp_eq (ha0 r))
  have hE_re : ((⋃ (n : ℕ) (k : ℤ), {(n : ℝ) * τ.re + k}) ∪
      (⋃ (r : Fin (N + 1)) (m : ℕ) (k : ℤ), {-(α r).re - (m : ℝ) * τ.re + k})).Countable :=
    (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
      (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
        Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
  obtain ⟨x₀, -, hx₀⟩ :=
    (hE_re.dense_compl (𝕜 := ℝ)).inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨δ, hδ_ioo, hδ_im⟩ := ((Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
    Set.countable_singleton _ :
      (⋃ (r : Fin (N + 1)) (k : ℤ), {-(α r).im + (k : ℝ) * τ.im}).Countable).dense_compl
      (𝕜 := ℝ)).inter_open_nonempty (Ioo 0 τ.im) isOpen_Ioo (nonempty_Ioo.mpr hτ)
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff, not_or, not_exists] at hx₀ hδ_im
  exact ⟨α, x₀, δ, fun r ↦ Classical.choose_spec (exists_wExp_eq (ha0 r)),
    hx₀.1, hx₀.2, hδ_ioo.1, hδ_ioo.2, hδ_im⟩

private lemma shift_mem_Ioo {x₀ t : ℝ} (hne : ∀ k : ℤ, x₀ ≠ t + k) :
    t + ((⌊x₀ - t⌋ + 1 : ℤ) : ℝ) ∈ Ioo x₀ (x₀ + 1) ∧
      ∀ k' : ℤ, t + k' ∈ Icc x₀ (x₀ + 1) → k' = ⌊x₀ - t⌋ + 1 := by
  refine ⟨⟨by have := Int.lt_floor_add_one (x₀ - t); push_cast; linarith,
    lt_of_le_of_ne (by have := Int.floor_le (x₀ - t); push_cast; linarith)
      fun h ↦ hne ⌊x₀ - t⌋ (by push_cast at h ⊢; linarith)⟩, fun k' hk' ↦ ?_⟩
  have hk1 : (⌊x₀ - t⌋ : ℝ) < k' := (Int.floor_le (x₀ - t)).trans_lt
    (lt_of_le_of_ne (by linarith [hk'.1]) fun h ↦ hne k' (by linarith))
  have hk2 : (k' : ℝ) < (⌊x₀ - t⌋ : ℝ) + 2 := by linarith [hk'.2, Int.lt_floor_add_one (x₀ - t)]
  have h1 : ⌊x₀ - t⌋ < k' := by exact_mod_cast hk1
  have h2 : k' < ⌊x₀ - t⌋ + 2 := by exact_mod_cast hk2
  omega

private lemma tendsto_sum_filter_of_summable {g : ℕ → ℂ} (hg : Summable g)
    {A : ℕ → Finset ℕ} (hA : ∀ m : ℕ, ∀ᶠ K in atTop, m ∈ A K) :
    Tendsto (fun K ↦ ∑ m ∈ A K, g m) atTop (nhds (∑' m : ℕ, g m)) := by
  refine hg.hasSum.comp (tendsto_atTop_atTop.mpr fun s ↦ ?_)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((Filter.eventually_all_finset s).mpr fun m _ ↦ hA m)
  exact ⟨K₀, fun K hK m hm ↦ hK₀ K hK m hm⟩

private lemma tendsto_pow_choose_two_mul_pow_zero {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hC : 0 ≤ C) : Tendsto (fun K : ℕ ↦ r ^ ((K + 1).choose 2) * C ^ K) atTop (nhds 0) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (((by simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C :
      Tendsto (fun M : ℕ ↦ r ^ M * C) atTop (nhds 0))).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (2 * M₀)] with K hK
  have hle_cho : M₀ * K ≤ (K + 1).choose 2 := by
    have hcho2 : 2 * (K + 1).choose 2 = K * (K + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (K + 1) K]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self K).two_dvd
    nlinarith
  calc r ^ ((K + 1).choose 2) * C ^ K ≤ (r ^ M₀ * C) ^ K := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hle_cho) (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) (hM₀ M₀ le_rfl).le K

private lemma integral_periodic_shift_im {F : ℂ → ℂ} (hF : Function.Periodic F 1)
    (x₀ δ : ℝ) (z : ℂ) :
    ∫ t : ℝ in x₀..x₀ + 1, F (↑t + ↑(δ + z.im) * I) =
      ∫ s : ℝ in (0 : ℝ)..1, F (↑s + ↑δ * I + z) := by
  let g : ℝ → ℂ := fun s ↦ F (↑s + ↑δ * I + z)
  have hg : Function.Periodic g 1 := fun s ↦ by
    dsimp only [g]
    rw [show (↑(s + 1) : ℂ) + ↑δ * I + z = (↑s + ↑δ * I + z) + 1 by push_cast; ring]; exact hF _
  simp_rw [show ∀ t : ℝ, F (↑t + ↑(δ + z.im) * I) = g (t - z.re) by
    intro t; dsimp only [g]; congr 1; apply Complex.ext <;> simp, sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_add_right g (-z.re), show x₀ + 1 + -z.re = (x₀ + -z.re) + 1
    by ring]; simpa only [zero_add] using hg.intervalIntegral_add_eq (x₀ + -z.re) 0

private lemma integral_watsonKernel_vertical_sub {N M : ℕ} (a : Fin (N + 1) → ℂ)
    (b : Fin M → ℂ) (q x : ℂ) (x₀ c d : ℝ) :
    I * (∫ y : ℝ in c..d, watsonKernel a b q x (↑(x₀ + 1) + ↑y * I)) -
      I * (∫ y : ℝ in c..d, watsonKernel a b q x (↑x₀ + ↑y * I)) = 0 := by
  have hper : ∀ y : ℝ, watsonKernel a b q x (↑(x₀ + 1) + ↑y * I) =
      watsonKernel a b q x (↑x₀ + ↑y * I) := fun y ↦ by
    rw [show (↑(x₀ + 1) : ℂ) + ↑y * I = (↑x₀ + ↑y * I) + 1 by push_cast; ring]
    exact watsonKernel_periodic a b q x _
  simp_rw [hper, sub_self]

private lemma exists_pos_le_norm_on_Icc {g : ℝ → ℂ} (hcont : Continuous g)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0) : ∃ η > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, η ≤ ‖g s‖ := by
  obtain ⟨s₀, hs₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hcont.norm.continuousOn
  exact ⟨‖g s₀‖, norm_pos_iff.mpr (hne s₀ hs₀), fun _ hs ↦ hmin hs⟩

private lemma exists_num_bound_on_Icc {q x : ℂ} (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (δ : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ‖-(wExp (↑s + ↑δ * I))⁻¹ * qThetaSeries q (-wExp (↑s + ↑δ * I) / x)‖ ≤ C₁ := by
  have hw₀ : Continuous (fun s : ℝ ↦ wExp (↑s + ↑δ * I)) :=
    differentiable_wExp.continuous.comp (continuous_ofReal.add continuous_const)
  have hθ : Continuous (fun s : ℝ ↦ qThetaSeries q (-wExp (↑s + ↑δ * I) / x)) :=
    (differentiableOn_qThetaSeries hq).continuousOn.comp_continuous (hw₀.neg.div_const x)
      fun _ ↦ div_ne_zero (neg_ne_zero.mpr (wExp_ne_zero _)) hx0
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    ((hw₀.inv₀ (fun _ ↦ wExp_ne_zero _)).neg.mul hθ).norm.continuousOn
  exact ⟨_, norm_nonneg _, fun _ hs ↦ hmax hs⟩

private lemma norm_wExp_add_im (s δ : ℝ) : ‖wExp (↑s + ↑δ * I)‖ = Real.exp (-2 * π * δ) := by
  rw [norm_wExp_eq]; simp

private lemma norm_q_lt_w0_lt_one {q τ : ℂ} (hqτ : cexp (2 * π * I * τ) = q) {δ : ℝ}
    (hδ0 : 0 < δ) (hδτ : δ < τ.im) (s : ℝ) :
    ‖q‖ < ‖wExp (↑s + ↑δ * I)‖ ∧ ‖wExp (↑s + ↑δ * I)‖ < 1 := by
  rw [norm_wExp_add_im, ← hqτ, show cexp (2 * π * I * τ) = wExp τ from rfl, norm_wExp_eq]
  exact ⟨Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos]),
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])⟩

private lemma qPochhammerInf_inv_w0_ne_zero {q τ : ℂ} (hq : ‖q‖ < 1)
    (hqτ : cexp (2 * π * I * τ) = q) {δ : ℝ} (hδ0 : 0 < δ) (hδτ : δ < τ.im) (s : ℝ)
    (m : ℕ) : (wExp (↑s + ↑δ * I))⁻¹ * q ^ m ≠ 1 := by
  obtain ⟨hq_lt, hw_lt⟩ := norm_q_lt_w0_lt_one hqτ hδ0 hδτ s
  intro h1; have hn1 : ‖wExp (↑s + ↑δ * I)‖⁻¹ * ‖q‖ ^ m = 1 := by
    simpa [norm_mul, norm_inv, norm_pow] using congrArg norm h1
  cases m with
  | zero => rw [pow_zero, mul_one, inv_eq_one] at hn1; exact hw_lt.ne hn1
  | succ k =>
    have hq_le : ‖q‖ ^ (k + 1) ≤ ‖q‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos k)
    exact ((inv_mul_lt_iff₀ (norm_pos_iff.mpr (wExp_ne_zero _))).mpr
      (by simpa using hq_le.trans_lt hq_lt)).ne hn1

private lemma norm_qPochhammerInf_le_of_norm_le {q a : ℂ} (hq : ‖q‖ < 1) {R : ℝ} (hR : ‖a‖ ≤ R) :
    ‖TauCeti.qPochhammerInf a q‖ ≤ (1 + R) * Real.exp (‖q‖ * R / (1 - ‖q‖)) :=
  (TauCeti.norm_qPochhammerInf_le hq a).trans <| mul_le_mul
    ((norm_sub_le (1 : ℂ) a).trans (by simpa using add_le_add_left hR 1))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR (norm_nonneg q)) (sub_nonneg.mpr hq.le)))
    (Real.exp_pos _).le (by have := (norm_nonneg a).trans hR; positivity)

private lemma watson_horiz_top_tendsto {N M : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ)
    {q x τ : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1)
    (hqτ : cexp (2 * π * I * τ) = q) (x₀ δ : ℝ) (hδ0 : 0 < δ) (hδτ : δ < τ.im) :
    Tendsto (fun K : ℕ ↦
        ∫ t : ℝ in x₀..x₀ + 1, watsonKernel a b q x (↑t + ↑(δ + (K : ℝ) * τ.im) * I))
      atTop (nhds 0) := by
  let w₀ : ℝ → ℂ := fun s ↦ wExp (↑s + ↑δ * I)
  have hw₀_cont : Continuous w₀ :=
    differentiable_wExp.continuous.comp (continuous_ofReal.add continuous_const)
  have hw₀_lt1 : ∀ s : ℝ, ‖w₀ s‖ < 1 := fun s ↦ (norm_q_lt_w0_lt_one hqτ hδ0 hδτ s).2
  obtain ⟨C₁, hC₁, hC₁_le⟩ := exists_num_bound_on_Icc hq hx0 δ
  let gden : ℝ → ℂ := fun s ↦ TauCeti.qPochhammerInf q q *
    TauCeti.qPochhammerInf (q * w₀ s) q * TauCeti.qPochhammerInf (w₀ s)⁻¹ q
  have hqw₀_lt1 : ∀ s : ℝ, ‖q * w₀ s‖ < 1 := fun s ↦ by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg q) (hw₀_lt1 s).le).trans_lt hq
  have hgden_ne : ∀ s ∈ Icc (0 : ℝ) 1, gden s ≠ 0 := fun s _ ↦
    mul_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (hqw₀_lt1 s)))
      (TauCeti.qPochhammerInf_ne_zero hq (qPochhammerInf_inv_w0_ne_zero hq hqτ hδ0 hδτ s))
  obtain ⟨η, hη, hη_le⟩ := exists_pos_le_norm_on_Icc (((continuous_const.mul
    ((TauCeti.continuous_qPochhammerInf_left hq).comp (continuous_const.mul hw₀_cont))).mul
    ((TauCeti.continuous_qPochhammerInf_left hq).comp
      (hw₀_cont.inv₀ fun _ ↦ wExp_ne_zero _)))) hgden_ne
  obtain ⟨ρ, hρ, hρ_bound⟩ := exists_delta_half_le_norm_qPochhammerInf hq
  let C_top : ℝ := C₁ * (2 * Real.exp (‖q‖ / (1 - ‖q‖))) *
    (∏ k : Fin M, (1 + ‖b k‖) * Real.exp (‖q‖ * ‖b k‖ / (1 - ‖q‖))) * (η⁻¹ * (2 : ℝ) ^ (N + 1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx1).const_mul C_top)
  have hev_a : ∀ᶠ K : ℕ in atTop, ∀ r : Fin (N + 1), ‖a r‖ * Real.exp (-2 * π * δ) * ‖q‖ ^ K ≤ ρ :=
    ((Filter.eventually_all_finset Finset.univ).mpr fun r _ ↦
      ((by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg q) hq).const_mul (‖a r‖ * Real.exp (-2 * π * δ)) :
        Tendsto (fun K : ℕ ↦ ‖a r‖ * Real.exp (-2 * π * δ) * ‖q‖ ^ K) atTop (nhds 0)).eventually
        (gt_mem_nhds hρ)).mono fun _ h ↦ h.le).mono fun _ h r ↦ h r (Finset.mem_univ r)
  filter_upwards [hev_a] with K hK
  rw [show (∫ t : ℝ in x₀..x₀ + 1, watsonKernel a b q x (↑t + ↑(δ + (K : ℝ) * τ.im) * I)) =
      ∫ s : ℝ in (0 : ℝ)..1, watsonKernel a b q x (↑s + ↑δ * I + (K : ℂ) * τ) by
    simpa [mul_im, ofReal_re, ofReal_im, natCast_im, natCast_re] using
      integral_periodic_shift_im (watsonKernel_periodic a b q x) x₀ δ ((K : ℂ) * τ) ]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_top * ‖x‖ ^ K)
    fun s hs ↦ ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hs
  have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  have hw_eq : wExp (↑s + ↑δ * I + (K : ℂ) * τ) = w₀ s * q ^ K := by
    simpa [w₀, zpow_natCast] using wExp_add_zsmul hqτ (↑s + ↑δ * I) K
  have hw0_ne : w₀ s ≠ 0 := wExp_ne_zero _
  have hθ_sh := qThetaSeries_neg_div_mul_pow hq hq0 hw0_ne hx0 K
  have hinv_inf : TauCeti.qPochhammerInf (w₀ s * q ^ K)⁻¹ q =
      (-1 : ℂ) ^ K * (w₀ s)⁻¹ ^ K * (q ^ ((K + 1).choose 2))⁻¹ *
        TauCeti.qPochhammer (q * w₀ s) q K * TauCeti.qPochhammerInf (w₀ s)⁻¹ q := by
    rw [mul_inv, qPochhammerInf_mul_inv_pow_eq hq hq0 (inv_ne_zero hw0_ne) K, div_inv_eq_mul]
  have hqK1_lt1 : ‖q ^ (K + 1) * w₀ s‖ < 1 := by
    rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _)
      (hw₀_lt1 s).le).trans_lt (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero K))
  have hqK1_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqK1_lt1
  have hqw0_shift : TauCeti.qPochhammer (q * w₀ s) q K =
      TauCeti.qPochhammerInf (q * w₀ s) q / TauCeti.qPochhammerInf (q ^ (K + 1) * w₀ s) q := by
    have hsh : q * w₀ s * q ^ K = q ^ (K + 1) * w₀ s := by rw [pow_succ']; ring
    have h := qPochhammer_eq_div_qPochhammerInf hq K (by rw [hsh]; exact hqK1_ne); rwa [hsh] at h
  have ha_ge : ∀ r : Fin (N + 1),
      (1 / 2 : ℝ) ≤ ‖TauCeti.qPochhammerInf (a r * (w₀ s * q ^ K)) q‖ := fun r ↦
    hρ_bound _ (by rw [norm_mul, norm_mul, norm_wExp_add_im s δ, norm_pow, ← mul_assoc]; exact hK r)
  have ha_prod_ne : (∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r * (w₀ s * q ^ K)) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ h0 ↦
      by have hle := ha_ge r; rw [h0, norm_zero] at hle; linarith
  have hker_eq : watsonKernel a b q x (↑s + ↑δ * I + (K : ℂ) * τ) =
      x ^ K * ((-(w₀ s)⁻¹ * qThetaSeries q (-w₀ s / x)) *
        TauCeti.qPochhammerInf (q ^ (K + 1) * w₀ s) q *
        (∏ k : Fin M, TauCeti.qPochhammerInf (b k * (w₀ s * q ^ K)) q) /
        (gden s * ∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r * (w₀ s * q ^ K)) q)) := by
    simp only [watsonKernel, watsonNum, watsonDen, hw_eq, hθ_sh, hinv_inf, hqw0_shift, gden]
    have hg := hgden_ne s hs_icc; dsimp only [gden] at hg; rw [mul_inv]
    field_simp [pow_ne_zero K hq0, pow_ne_zero K (by norm_num : (-1 : ℂ) ≠ 0), hw0_ne,
      inv_ne_zero (pow_ne_zero ((K + 1).choose 2) hq0), hqK1_ne, hg, ha_prod_ne,
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq,
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (hqw₀_lt1 s)]
  rw [hker_eq, norm_mul, norm_pow, mul_comm (‖x‖ ^ K)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg x) K)
  rw [norm_div, div_eq_mul_inv]
  have hnum3 : ‖∏ k : Fin M, TauCeti.qPochhammerInf (b k * (w₀ s * q ^ K)) q‖ ≤
      ∏ k : Fin M, (1 + ‖b k‖) * Real.exp (‖q‖ * ‖b k‖ / (1 - ‖q‖)) := by
    rw [norm_prod]; gcongr with k; refine norm_qPochhammerInf_le_of_norm_le hq ?_
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left (by positivity)
      (hw₀_lt1 s).le).trans (pow_le_one₀ (norm_nonneg q) hq.le))
  have hden_ge : η * (1 / 2 : ℝ) ^ (N + 1) ≤
      ‖gden s * ∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r * (w₀ s * q ^ K)) q‖ := by
    rw [norm_mul, norm_prod]; refine mul_le_mul (hη_le s hs_icc) ?_ (by positivity) (norm_nonneg _)
    calc (1 / 2 : ℝ) ^ (N + 1) = ∏ _ : Fin (N + 1), (1 / 2 : ℝ) := by simp
      _ ≤ _ := by gcongr with r; exact ha_ge r
  exact mul_le_mul
    (by
      rw [norm_mul, norm_mul]
      refine mul_le_mul (mul_le_mul (hC₁_le s hs_icc) ?_ (norm_nonneg _) hC₁)
        hnum3 (norm_nonneg _) (by positivity)
      simpa [one_add_one_eq_two, mul_one] using norm_qPochhammerInf_le_of_norm_le hq hqK1_lt1.le)
    ((inv_anti₀ (by positivity) hden_ge).trans_eq (by rw [mul_inv, ← inv_pow]; norm_num))
    (inv_nonneg.mpr (norm_nonneg _)) (by positivity)

private lemma watson_horiz_bot_tendsto {N M : ℕ} (hMN : M ≤ N)
    (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) {q x τ : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hconv : M = N → ‖q * (∏ k : Fin M, b k) / ((∏ r : Fin (N + 1), a r) * x)‖ < 1)
    (ha0 : ∀ r, a r ≠ 0) (hb0 : ∀ k, b k ≠ 0) (hqτ : cexp (2 * π * I * τ) = q)
    (α : Fin (N + 1) → ℂ) (hα : ∀ r, wExp (α r) = a r) (x₀ δ : ℝ) (hδ0 : 0 < δ) (hδτ : δ < τ.im)
    (hδ_im : ∀ r : Fin (N + 1), ∀ k : ℤ, δ ≠ -(α r).im + (k : ℝ) * τ.im) :
    Tendsto (fun K : ℕ ↦
        ∫ t : ℝ in x₀..x₀ + 1, watsonKernel a b q x (↑t + ↑(δ - (K : ℝ) * τ.im) * I))
      atTop (nhds 0) := by
  let w₀ : ℝ → ℂ := fun s ↦ wExp (↑s + ↑δ * I)
  let R_w : ℝ := Real.exp (-2 * π * δ)
  have hw₀_cont : Continuous w₀ :=
    differentiable_wExp.continuous.comp (continuous_ofReal.add continuous_const)
  have hw₀_norm : ∀ s : ℝ, ‖w₀ s‖ = R_w := fun s ↦ norm_wExp_add_im s δ
  have ha_w0_ne : ∀ s : ℝ, ∀ r : Fin (N + 1), ∀ m : ℤ, a r * w₀ s * q ^ m ≠ 1 := fun s r m h1 ↦ by
    have hnorm := congrArg norm h1
    rw [norm_one, norm_mul, norm_mul, ← hα r, show q ^ m = wExp ((m : ℂ) * τ) by
        simpa [wExp] using (wExp_add_zsmul hqτ 0 m).symm,
      norm_wExp_eq, norm_wExp_eq, norm_wExp_eq, ← Real.exp_add, ← Real.exp_add] at hnorm
    have harg := Real.exp_injective (hnorm.trans Real.exp_zero.symm)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
      add_zero, intCast_im, intCast_re] at harg
    exact hδ_im r (-m) (by push_cast; nlinarith [Real.pi_pos])
  obtain ⟨C₁, hC₁, hC₁_le⟩ := exists_num_bound_on_Icc hq hx0 δ
  let gden : ℝ → ℂ := fun s ↦ TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w₀ s)⁻¹ q *
    ∏ r : Fin (N + 1),
      (TauCeti.qPochhammerInf (a r * w₀ s) q * TauCeti.qPochhammerInf (q / (a r * w₀ s)) q)
  have hgden_ne : ∀ s ∈ Icc (0 : ℝ) 1, gden s ≠ 0 := fun s _ ↦
    mul_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (TauCeti.qPochhammerInf_ne_zero hq (qPochhammerInf_inv_w0_ne_zero hq hqτ hδ0 hδτ s))) <|
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero hq fun m hm ↦
        ha_w0_ne s r m (by simpa [zpow_natCast] using hm))
      (TauCeti.qPochhammerInf_ne_zero hq fun m hm ↦ by
        apply ha_w0_ne s r (-((m + 1 : ℕ) : ℤ)); rw [zpow_neg, zpow_natCast, pow_succ']
        have hm' : q * q ^ m = a r * w₀ s := by
          have := congrArg (· * (a r * w₀ s)) hm
          rwa [one_mul, mul_right_comm,
            div_mul_cancel₀ _ (mul_ne_zero (ha0 r) (wExp_ne_zero _))] at this
        rw [← hm', mul_inv_cancel₀ (mul_ne_zero hq0 (pow_ne_zero m hq0))])
  obtain ⟨η, hη, hη_le⟩ := exists_pos_le_norm_on_Icc ((continuous_const.mul
    ((TauCeti.continuous_qPochhammerInf_left hq).comp (hw₀_cont.inv₀ fun _ ↦ wExp_ne_zero _))).mul
    (continuous_finsetProd Finset.univ fun r _ ↦
      ((TauCeti.continuous_qPochhammerInf_left hq).comp (continuous_const.mul hw₀_cont)).mul
        ((TauCeti.continuous_qPochhammerInf_left hq).comp (continuous_const.div
          (continuous_const.mul hw₀_cont) fun _ ↦ mul_ne_zero (ha0 r) (wExp_ne_zero _))))) hgden_ne
  let C_b : ℝ := ∏ k : Fin M, Real.exp ((‖q‖ / (‖b k‖ * R_w)) / (1 - ‖q‖)) *
    ((1 + ‖b k‖ * R_w) * Real.exp (‖q‖ * (‖b k‖ * R_w) / (1 - ‖q‖)))
  let C_a : ℝ := ∏ r : Fin (N + 1),
    (1 + 1 / (‖a r‖ * R_w)) * Real.exp (‖q‖ * (1 / (‖a r‖ * R_w)) / (1 - ‖q‖))
  let C_bot : ℝ := C₁ * Real.exp (R_w⁻¹ / (1 - ‖q‖)) * C_b * C_a * η⁻¹
  let z_ratio : ℂ := q * (∏ k : Fin M, b k) / ((∏ r : Fin (N + 1), a r) * x)
  have htail : Tendsto (fun K : ℕ ↦
      C_bot * (‖q‖ ^ ((K + 1).choose 2)) ^ (N - M) * (‖z_ratio‖ * (R_w⁻¹) ^ (N - M)) ^ K)
      atTop (nhds 0) := by
    by_cases hEq : M = N
    · simp only [show N - M = 0 by omega, pow_zero, mul_one]; dsimp only [z_ratio]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (hconv hEq)).const_mul C_bot
    · refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun K ↦ ?_) (by simpa only [mul_zero] using
          (tendsto_pow_choose_two_mul_pow_zero (norm_nonneg q) hq
            (by positivity : 0 ≤ ‖z_ratio‖ * (R_w⁻¹) ^ (N - M))).const_mul C_bot)
      rw [mul_assoc C_bot]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
        simpa using pow_le_pow_of_le_one (pow_nonneg (norm_nonneg q) _)
          (pow_le_one₀ (norm_nonneg q) hq.le) (by omega : 1 ≤ N - M)) (by positivity))
        (by positivity)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun K ↦ ?_) htail
  rw [show (∫ t : ℝ in x₀..x₀ + 1, watsonKernel a b q x (↑t + ↑(δ - (K : ℝ) * τ.im) * I)) =
      ∫ s : ℝ in (0 : ℝ)..1, watsonKernel a b q x (↑s + ↑δ * I - (K : ℂ) * τ) by
    simpa [sub_eq_add_neg, neg_im, mul_im, ofReal_re, ofReal_im, natCast_im, natCast_re] using
      integral_periodic_shift_im (watsonKernel_periodic a b q x) x₀ δ (-((K : ℂ) * τ)) ]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C_bot * (‖q‖ ^ ((K + 1).choose 2)) ^ (N - M) * (‖z_ratio‖ * R_w⁻¹ ^ (N - M)) ^ K)
    fun s hs ↦ ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hs
  have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  have hw_eq : wExp (↑s + ↑δ * I - (K : ℂ) * τ) = w₀ s * (q ^ K)⁻¹ := by
    rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_natCast K, ← Int.cast_neg]
    simpa [w₀, zpow_neg, zpow_natCast] using wExp_add_zsmul hqτ (↑s + ↑δ * I) (-(K : ℤ))
  have hw0_ne : w₀ s ≠ 0 := wExp_ne_zero _
  have hqK_ne : q ^ K ≠ 0 := pow_ne_zero K hq0
  have hθ_sh := qThetaSeries_neg_div_mul_inv_pow hq hq0 hw0_ne hx0 K
  have hqP_inv_ne : TauCeti.qPochhammer (w₀ s)⁻¹ q K ≠ 0 := fun h0 ↦ hgden_ne s hs_icc <| by
    simp [gden, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (w₀ s)⁻¹ K, h0]
  have hinv_inf : TauCeti.qPochhammerInf (w₀ s * (q ^ K)⁻¹)⁻¹ q =
      TauCeti.qPochhammerInf (w₀ s)⁻¹ q / TauCeti.qPochhammer (w₀ s)⁻¹ q K := by
    rw [mul_inv, inv_inv]; exact qPochhammerInf_div_qPochhammer hq K hqP_inv_ne
  have ha_qK_ne : ∀ r, TauCeti.qPochhammerInf (q ^ (K + 1) / (a r * w₀ s)) q ≠ 0 := fun r ↦
    qPochhammerInf_ne_zero_of_ne_zpow hq fun m hm ↦ ha_w0_ne s r (-((K + 1 : ℕ) : ℤ) + m) <| by
      rw [zpow_add₀ hq0, zpow_neg, zpow_natCast, mul_left_comm, show a r * w₀ s * q ^ m =
        q ^ (K + 1) by rw [← hm, mul_div_cancel₀ _ (mul_ne_zero (ha0 r) hw0_ne)],
        inv_mul_cancel₀ (pow_ne_zero _ hq0)]
  have hb_prod := prod_qPochhammerInf_mul_w_mul_inv_pow b hq hq0 hw0_ne hb0 K
  have ha_prod : (∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r * (w₀ s * (q ^ K)⁻¹)) q) =
      ((-1 : ℂ) ^ K) ^ (N + 1) * ((∏ r : Fin (N + 1), a r) * (w₀ s) ^ (N + 1)) ^ K *
        ((q ^ ((K + 1).choose 2))⁻¹) ^ (N + 1) *
        ((∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r * w₀ s) q *
          TauCeti.qPochhammerInf (q / (a r * w₀ s)) q) /
          ∏ r : Fin (N + 1), TauCeti.qPochhammerInf (q ^ (K + 1) / (a r * w₀ s)) q) := by
    rw [prod_qPochhammerInf_mul_w_mul_inv_pow a hq hq0 hw0_ne ha0 K]
    have hqP_eq : ∀ r : Fin (N + 1), TauCeti.qPochhammer (q / (a r * w₀ s)) q K =
        TauCeti.qPochhammerInf (q / (a r * w₀ s)) q /
          TauCeti.qPochhammerInf (q ^ (K + 1) / (a r * w₀ s)) q := fun r ↦ by
      have hqsh : q / (a r * w₀ s) * q ^ K = q ^ (K + 1) / (a r * w₀ s) := by rw [pow_succ']; ring
      exact (qPochhammer_eq_div_qPochhammerInf hq K (hqsh ▸ ha_qK_ne r)).trans (by rw [hqsh])
    simp_rw [hqP_eq, div_mul_eq_mul_div, Finset.prod_div_distrib,
      mul_comm (TauCeti.qPochhammerInf (q / _) q)]
  have hm1_ne : ((-1 : ℂ) ^ K) ≠ 0 := pow_ne_zero K (by norm_num)
  have hqch_ne : (q ^ ((K + 1).choose 2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
  have hPaInf_ne : (∏ r : Fin (N + 1), TauCeti.qPochhammerInf (q ^ (K + 1) / (a r * w₀ s)) q) ≠
      0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha_qK_ne r
  have ha_prod_ne : (∏ r : Fin (N + 1), a r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha0 r
  set Pb := ∏ k : Fin M, TauCeti.qPochhammer (q / (b k * w₀ s)) q K *
    TauCeti.qPochhammerInf (b k * w₀ s) q
  set PaInf := ∏ r : Fin (N + 1), TauCeti.qPochhammerInf (q ^ (K + 1) / (a r * w₀ s)) q
  have hPaDen_ne : (∏ r : Fin (N + 1), TauCeti.qPochhammerInf (a r * w₀ s) q *
      TauCeti.qPochhammerInf (q / (a r * w₀ s)) q) ≠ 0 :=
    fun h0 ↦ hgden_ne s hs_icc (by simp [gden, h0])
  have hker_eq : watsonKernel a b q x (↑s + ↑δ * I - (K : ℂ) * τ) =
      (((-1 : ℂ) ^ K) ^ (N - M) * (q ^ ((K + 1).choose 2)) ^ (N - M) *
        (z_ratio * ((w₀ s)⁻¹) ^ (N - M)) ^ K) *
      ((-(w₀ s)⁻¹ * qThetaSeries q (-w₀ s / x)) * TauCeti.qPochhammer (w₀ s)⁻¹ q K *
        Pb * PaInf / gden s) := by
    simp only [watsonKernel, watsonNum, watsonDen, hw_eq, hθ_sh, hinv_inf, hb_prod, ha_prod, gden]
    rw [mul_inv, inv_inv]; simp only [z_ratio, div_pow, mul_pow]
    rw [← show ((-1 : ℂ) ^ K) ^ (M + 1) / ((-1 : ℂ) ^ K) ^ (N + 1) = ((-1 : ℂ) ^ K) ^ (N - M) by
        rw [pow_succ_div_pow_succ hm1_ne hMN, hm1_inv_eq K],
      ← show ((q ^ ((K + 1).choose 2))⁻¹) ^ (M + 1) / ((q ^ ((K + 1).choose 2))⁻¹) ^ (N + 1) =
          (q ^ ((K + 1).choose 2)) ^ (N - M) by rw [pow_succ_div_pow_succ hqch_ne hMN, inv_inv],
      ← show (w₀ s) ^ K * ((w₀ s) ^ M) ^ K / ((w₀ s) ^ (N + 1)) ^ K =
          ((w₀ s)⁻¹ ^ (N - M)) ^ K by
        rw [← mul_pow, show w₀ s * w₀ s ^ M = w₀ s ^ (M + 1) by ring, ← div_pow,
          pow_succ_div_pow_succ hw0_ne hMN] ]
    set θ₀ := qThetaSeries q (-w₀ s / x); set wInf := TauCeti.qPochhammerInf (w₀ s)⁻¹ q
    set PaDen := ∏ r : Fin (N + 1),
      TauCeti.qPochhammerInf (a r * w₀ s) q * TauCeti.qPochhammerInf (q / (a r * w₀ s)) q
    field_simp [hq0, pow_ne_zero ((K + 1).choose 2) hq0, hw0_ne, hqK_ne, hm1_ne, hqch_ne,
      hqP_inv_ne, hPaInf_ne, (hPaDen_ne : PaDen ≠ 0), ha_prod_ne, hx0,
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq,
      TauCeti.qPochhammerInf_ne_zero hq (qPochhammerInf_inv_w0_ne_zero hq hqτ hδ0 hδτ s)]
    linear_combination (-(∏ i, b i) ^ K * q⁻¹ ^ (M * (K + 1).choose 2) * Pb * θ₀ *
      wInf⁻¹ * (-1) ^ K * (-1) ^ (K * M)) * (show q ^ ((K + 1).choose 2) *
        q⁻¹ ^ ((K + 1).choose 2) = 1 by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]).symm
  have hpre : ‖(((-1 : ℂ) ^ K) ^ (N - M) * (q ^ ((K + 1).choose 2)) ^ (N - M) *
      (z_ratio * ((w₀ s)⁻¹) ^ (N - M)) ^ K)‖ =
      (‖q‖ ^ ((K + 1).choose 2)) ^ (N - M) * (‖z_ratio‖ * R_w⁻¹ ^ (N - M)) ^ K := by
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, hw₀_norm s]
  rw [hker_eq, norm_mul, hpre, mul_comm ((‖q‖ ^ ((K + 1).choose 2)) ^ (N - M) * _)]
  have h1 : ‖(-(w₀ s)⁻¹ * qThetaSeries q (-w₀ s / x)) * TauCeti.qPochhammer (w₀ s)⁻¹ q K *
      Pb * PaInf / gden s‖ ≤ C_bot := by
    rw [norm_div, div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
    have hPb_le : ‖Pb‖ ≤ C_b := by
      rw [norm_prod]; dsimp only [C_b]; gcongr with k; rw [norm_mul]
      refine mul_le_mul ?_ (norm_qPochhammerInf_le_of_norm_le hq (by rw [norm_mul, hw₀_norm s]))
        (norm_nonneg _) (Real.exp_pos _).le
      simpa [norm_div, norm_mul, hw₀_norm s] using norm_qPochhammer_le_exp (q / (b k * w₀ s)) hq K
    have hPa_le : ‖PaInf‖ ≤ C_a := by
      rw [norm_prod]; dsimp only [C_a]; gcongr with r
      refine norm_qPochhammerInf_le_of_norm_le hq ?_; rw [norm_div, norm_mul, norm_pow, hw₀_norm s]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity)
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (hC₁_le s hs_icc) (by
        simpa [norm_inv, hw₀_norm s] using norm_qPochhammer_le_exp (w₀ s)⁻¹ hq K)
      (norm_nonneg _) hC₁) hPb_le (norm_nonneg _) (by positivity)) hPa_le
      (norm_nonneg _) (by positivity)) (inv_anti₀ hη (hη_le s hs_icc))
      (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)

end WatsonProof

section PublicTheorems

/-- **Watson's connection formula** in confluent generality (`M ≤ N`), expressing a
non-terminating or confluent basic hypergeometric series
${}_{N+1}\phi_N(a_0, \dots, a_N; b_1, \dots, b_M, 0, \dots, 0; q, x)$ (with $N - M$ trailing zero
lower parameters) as an explicit $q$-theta combination of $N + 1$ basic hypergeometric series
${}_{M+1}\phi_N$ (Gasper--Rahman 2004, eq. (4.5.2)). -/
theorem watson_connection_formula_confluent {N M : ℕ} (hMN : M ≤ N)
    (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) {q x : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1)
    (hconv : M = N → ‖q * (∏ k : Fin M, b k) / ((∏ r : Fin (N + 1), a r) * x)‖ < 1)
    (ha0 : ∀ r, a r ≠ 0) (hb0 : ∀ k, b k ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℤ, a r ≠ a j * q ^ m)
    (ha_one : ∀ r, ∀ m : ℤ, a r ≠ q ^ m)
    (hb_inf : ∀ k, TauCeti.qPochhammerInf (b k) q ≠ 0)
    (hx_pole : ∀ m : ℤ, x ≠ q ^ m) :
    basicHypergeom a (fun k : Fin N ↦ if h : (k : ℕ) < M then b ⟨k, h⟩ else 0) q x =
      ∑ j : Fin (N + 1),
        (((∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i)) q) *
            TauCeti.qPochhammerInf (a j * x) q * TauCeti.qPochhammerInf (q / (a j * x)) q *
            ∏ k : Fin M, TauCeti.qPochhammerInf (b k / a j) q) /
          (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q *
            (∏ k : Fin M, TauCeti.qPochhammerInf (b k) q) *
            ∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q)) *
          basicHypergeom (Fin.cons (a j) (fun k : Fin M ↦ a j * q / b k))
            (fun i : Fin N ↦ a j * q / a (j.succAbove i)) q
            ((a j * q) ^ (N - M) * q * (∏ k : Fin M, b k) / (x * ∏ r : Fin (N + 1), a r)) := by
  obtain ⟨τ, hτ, hqτ⟩ := exists_tau_cexp_eq hq hq0
  obtain ⟨α, x₀, δ, hα, hx₀_up, hx₀_low, hδ0, hδτ, hδ_im⟩ := exists_contour_shifts a hτ ha0
  let supM : ℕ := Finset.univ.sup fun r : Fin (N + 1) ↦ Nat.ceil (|-(α r).im - δ| / τ.im)
  let M₀ : ℕ := supM + 1
  let A : Fin (N + 1) → ℕ → Finset ℕ := fun r K ↦ (Finset.range (K + M₀)).filter fun m ↦
    δ - (K : ℝ) * τ.im < -(α r).im - (m : ℝ) * τ.im ∧
      -(α r).im - (m : ℝ) * τ.im < δ + (K : ℝ) * τ.im
  let u_up : ℕ → ℂ := fun n ↦ (n : ℂ) * τ + ((⌊x₀ - (n : ℝ) * τ.re⌋ + 1 : ℤ) : ℂ)
  let u_low : Fin (N + 1) → ℕ → ℂ := fun r m ↦
    -α r - (m : ℂ) * τ + ((⌊x₀ - (-(α r).re - (m : ℝ) * τ.re)⌋ + 1 : ℤ) : ℂ)
  let S : ℕ → Finset ℂ := fun K ↦ (Finset.range (K + 1)).image u_up ∪
    Finset.univ.biUnion fun r : Fin (N + 1) ↦ (A r K).image (u_low r)
  have hw_up : ∀ n : ℕ, wExp (u_up n) = q ^ n := fun n ↦ by
    dsimp only [u_up]; rw [wExp_add_int]; simpa [wExp] using wExp_add_zsmul hqτ 0 n
  have hw_low : ∀ (r : Fin (N + 1)) (m : ℕ), wExp (u_low r m) = (a r)⁻¹ * q ^ (-(m : ℤ)) :=
    fun r m ↦ by dsimp only [u_low]; rw [wExp_add_int, show -α r - (m : ℂ) * τ =
      -α r + ((-(m : ℤ) : ℤ) : ℂ) * τ by push_cast; ring, wExp_add_zsmul hqτ,
      show wExp (-α r) = (wExp (α r))⁻¹ by simp [wExp, Complex.exp_neg], hα r]
  have hre_up : ∀ n, (u_up n).re ∈ Ioo x₀ (x₀ + 1) :=
    fun n ↦ by simpa [u_up] using (shift_mem_Ioo (hx₀_up n)).1
  have hre_low : ∀ r m, (u_low r m).re ∈ Ioo x₀ (x₀ + 1) :=
    fun r m ↦ by simpa [u_low] using (shift_mem_Ioo (hx₀_low r m)).1
  have hup_inj : Function.Injective u_up := fun n₁ n₂ h ↦ by
    exact_mod_cast mul_right_cancel₀ hτ.ne'
      (by simpa [u_up] using congrArg Complex.im h : (n₁ : ℝ) * τ.im = (n₂ : ℝ) * τ.im)
  have hlow_inj : ∀ r, Function.Injective (u_low r) := fun r m₁ m₂ h ↦ by
    have him : -(α r).im - (m₁ : ℝ) * τ.im = -(α r).im - (m₂ : ℝ) * τ.im := by
      simpa [u_low] using congrArg Complex.im h
    exact_mod_cast mul_right_cancel₀ hτ.ne' (by linarith : (m₁ : ℝ) * τ.im = (m₂ : ℝ) * τ.im)
  have hlow_disj : ∀ (K : ℕ) {r₁ r₂ : Fin (N + 1)}, r₁ ≠ r₂ →
      Disjoint ((A r₁ K).image (u_low r₁)) ((A r₂ K).image (u_low r₂)) := fun K r₁ r₂ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨m₁, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨m₂, -, hEq⟩ := Finset.mem_image.mp h2
      have hw := congrArg wExp hEq
      rw [hw_low, hw_low, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hw
      refine ha_sep r₂ r₁ hne.symm ((m₁ : ℤ) - (m₂ : ℤ)) ?_
      rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
      field_simp [ha0 r₁, ha0 r₂, pow_ne_zero m₁ hq0, pow_ne_zero m₂ hq0] at hw ⊢; exact hw.symm
  have hup_low_disj : ∀ K : ℕ, Disjoint ((Finset.range (K + 1)).image u_up)
      (Finset.univ.biUnion fun r : Fin (N + 1) ↦ (A r K).image (u_low r)) := fun K ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp h2; obtain ⟨m, -, hEq⟩ := Finset.mem_image.mp hr
      have hw := congrArg wExp hEq; rw [hw_up, hw_low, zpow_neg, zpow_natCast] at hw
      refine ha_one r (-(m : ℤ) - (n : ℤ)) ?_
      rw [zpow_sub₀ hq0, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp [ha0 r, pow_ne_zero m hq0, pow_ne_zero n hq0] at hw ⊢; exact hw.symm
  let C_up : ℂ := (2 * π * I * TauCeti.qPochhammerInf q q * ∏ r, TauCeti.qPochhammerInf (a r) q)⁻¹ *
    (x⁻¹ * TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q *
      ∏ k, TauCeti.qPochhammerInf (b k) q)
  let C_low : Fin (N + 1) → ℂ := fun j ↦
    -(2 * π * I * x * TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a j) q *
        ∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q)⁻¹ *
      (TauCeti.qPochhammerInf (a j * x) q * TauCeti.qPochhammerInf (q / (a j * x)) q *
        ∏ k, TauCeti.qPochhammerInf (b k / a j) q)
  let b_pad : Fin N → ℂ := fun k ↦ if h : (k : ℕ) < M then b ⟨k, h⟩ else 0
  let a'_fn : Fin (N + 1) → Fin (M + 1) → ℂ :=
    fun j ↦ Fin.cons (a j) (fun k : Fin M ↦ a j * q / b k)
  let b'_fn : Fin (N + 1) → Fin N → ℂ := fun j i ↦ a j * q / a (j.succAbove i)
  let z_rhs : Fin (N + 1) → ℂ :=
    fun j ↦ (a j * q) ^ (N - M) * q * (∏ k : Fin M, b k) / (x * ∏ r : Fin (N + 1), a r)
  have hsum_eq : ∀ K : ℕ, ∑ p ∈ S K, watsonNum b q x p / deriv (watsonDen a q) p =
      (∑ n ∈ Finset.range (K + 1), C_up * basicHypergeomTerm a b_pad q x n) +
        ∑ j : Fin (N + 1), ∑ m ∈ A j K,
          C_low j * basicHypergeomTerm (a'_fn j) (b'_fn j) q (z_rhs j) m := fun K ↦ by
    rw [Finset.sum_union (hup_low_disj K), Finset.sum_image (fun _ _ _ _ h ↦ hup_inj h),
      Finset.sum_biUnion (fun _ _ _ _ h ↦ hlow_disj K h)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦
        (watsonNum_div_deriv_upper hMN a b hq hq0 hx0 ha_one hb_inf (hw_up n)).2.2)
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hlow_inj j h)]; exact Finset.sum_congr rfl fun m _ ↦
          (watsonNum_div_deriv_lower hMN a b hq hq0 hx0 ha0 hb0 ha_sep ha_one j (hw_low j m)).2.2)
  have hrect_zero : ∀ K : ℕ, 1 ≤ K →
      2 * (Real.pi : ℂ) * I * ∑ p ∈ S K, watsonNum b q x p / deriv (watsonDen a q) p =
        (∫ t : ℝ in x₀..x₀ + 1, watsonKernel a b q x (↑t + ↑(δ - (K : ℝ) * τ.im) * I)) -
          (∫ t : ℝ in x₀..x₀ + 1, watsonKernel a b q x (↑t + ↑(δ + (K : ℝ) * τ.im) * I)) := by
    intro K hK; have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hS_re : ∀ p ∈ S K, x₀ < p.re ∧ p.re < x₀ + 1 := fun p hp ↦ by
      rcases Finset.mem_union.mp hp with h1 | h2
      · obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp h1; exact hre_up n
      · obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp h2; obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hr
        exact hre_low r m
    have hS_im : ∀ p ∈ S K, δ - (K : ℝ) * τ.im < p.im ∧ p.im < δ + (K : ℝ) * τ.im := fun p hp ↦ by
      rcases Finset.mem_union.mp hp with h1 | h2
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h1
        have hn' : (n : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [show (u_up n).im = (n : ℝ) * τ.im by simp [u_up] ]; constructor <;> nlinarith
      · obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp h2; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
        rw [show (u_low r m).im = -(α r).im - (m : ℝ) * τ.im by simp [u_low] ]
        exact (Finset.mem_filter.mp hm).2
    have hD_zero : ∀ z ∈ Icc x₀ (x₀ + 1) ×ℂ Icc (δ - (K : ℝ) * τ.im) (δ + (K : ℝ) * τ.im),
        watsonDen a q z = 0 → z ∈ S K := fun z ⟨hz_re, hz_im⟩ hDz ↦ by
      rcases (watsonDen_eq_zero_iff a hq hq0 z).mp hDz with ⟨n, hn⟩ | ⟨r, m, hrm⟩
      · obtain ⟨k, rfl⟩ := (wExp_eq_wExp_iff z ((n : ℂ) * τ)).mp <|
          hn.trans (by simpa [wExp] using (wExp_add_zsmul hqτ 0 n).symm)
        have hn_lt : n < K + 1 := by
          have himz : ((n : ℂ) * τ + ↑k).im = (n : ℝ) * τ.im := by simp
          exact_mod_cast lt_of_mul_lt_mul_right (by push_cast; linarith [hz_im.2, himz] :
            (n : ℝ) * τ.im < ((K + 1 : ℕ) : ℝ) * τ.im) hτ.le
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn_lt, by
          dsimp only [u_up]; rw [(shift_mem_Ioo (hx₀_up n)).2 k (by simpa using hz_re)]⟩)
      · have hw1 : wExp (z + α r + (m : ℂ) * τ) = wExp 0 := by
          simp only [wExp, mul_add, Complex.exp_add, mul_zero, Complex.exp_zero]
          have h3 : cexp (2 * π * I * ((m : ℂ) * τ)) = q ^ m := by
            simpa [wExp] using (wExp_add_zsmul hqτ 0 m).trans (by simp [wExp, zpow_natCast])
          rw [show cexp (2 * π * I * z) = wExp z from rfl,
            show cexp (2 * π * I * α r) = a r from hα r, h3]; linear_combination hrm
        obtain ⟨k, hk⟩ := (wExp_eq_wExp_iff _ 0).mp hw1
        have hz_eq : z = -α r - (m : ℂ) * τ + k := by linear_combination hk
        have himz : z.im = -(α r).im - (m : ℝ) * τ.im := by rw [hz_eq]; simp
        have hm_bound : m < K + M₀ := by
          have hle_ceil : |-(α r).im - δ| / τ.im ≤ (supM : ℝ) := (Nat.le_ceil _).trans <|
            Nat.cast_le.mpr (Finset.le_sup (f := fun r ↦ Nat.ceil (|-(α r).im - δ| / τ.im))
              (Finset.mem_univ r))
          have h2 : |-(α r).im - δ| < (M₀ : ℝ) * τ.im :=
            (div_lt_iff₀ hτ).mp (hle_ceil.trans_lt (by dsimp only [M₀]; push_cast; linarith))
          have hmR : (m : ℝ) * τ.im < ((K + M₀ : ℕ) : ℝ) * τ.im := by
            push_cast; linarith [hz_im.1, himz, le_abs_self (-(α r).im - δ)]
          exact_mod_cast lt_of_mul_lt_mul_right hmR hτ.le
        have hm_A : m ∈ A r K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_bound,
          ⟨lt_of_le_of_ne (by linarith [hz_im.1, himz])
              fun h ↦ hδ_im r ((K : ℤ) - m) (by push_cast; linarith),
            lt_of_le_of_ne (by linarith [hz_im.2, himz])
              fun h ↦ hδ_im r (-(K : ℤ) - m) (by push_cast; linarith)⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_image.mpr ⟨m, hm_A, by
            dsimp only [u_low]
            rw [← (shift_mem_Ioo (hx₀_low r m)).2 k (by simpa [hz_eq] using hz_re), ← hz_eq]⟩⟩)
    have hS_deriv : ∀ p ∈ S K, watsonDen a q p = 0 ∧ deriv (watsonDen a q) p ≠ 0 := fun p hp ↦ by
      rcases Finset.mem_union.mp hp with h1 | h2
      · obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp h1
        exact (fun h ↦ ⟨h.1, h.2.1⟩)
          (watsonNum_div_deriv_upper hMN a b hq hq0 hx0 ha_one hb_inf (hw_up n))
      · obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp h2; obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hr
        exact (fun h ↦ ⟨h.1, h.2.1⟩)
          (watsonNum_div_deriv_lower hMN a b hq hq0 hx0 ha0 hb0 ha_sep ha_one r (hw_low r m))
    have hint := integral_boundary_rect_div_eq_sum_res (by linarith : x₀ < x₀ + 1)
      (by nlinarith : δ - (K : ℝ) * τ.im < δ + (K : ℝ) * τ.im)
      (differentiable_watsonNum b hq hx0) (differentiable_watsonDen a hq) hS_re hS_im
      hD_zero hS_deriv
    have hvis := integral_watsonKernel_vertical_sub a b q x x₀
      (δ - (K : ℝ) * τ.im) (δ + (K : ℝ) * τ.im)
    change (∫ t in x₀..x₀ + 1, watsonKernel a b q x _) -
      (∫ t in x₀..x₀ + 1, watsonKernel a b q x _) + (I * ∫ y in _.._, watsonKernel a b q x _) -
      I * ∫ y in _.._, watsonKernel a b q x _ = _ at hint
    linear_combination -hint + hvis
  have hlim_up : Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.range (K + 1), C_up * basicHypergeomTerm a b_pad q x n)
      atTop (nhds (C_up * basicHypergeom a b_pad q x)) := by
    rw [basicHypergeom_def, ← tsum_mul_left]
    exact tendsto_sum_filter_of_summable
      ((summable_basicHypergeomTerm_of_eq_succ rfl a hq hx1 fun k n ↦ by
        dsimp only [b_pad]; split_ifs with hk
        · exact mul_pow_ne_one_of_qPochhammerInf_ne_zero hq (hb_inf ⟨k, hk⟩) n
        · simp).mul_left C_up)
      fun m ↦ eventually_atTop.mpr ⟨m, fun K hK ↦ Finset.mem_range.mpr (by omega)⟩
  have hlim_low : ∀ j : Fin (N + 1), Tendsto
      (fun K : ℕ ↦ ∑ m ∈ A j K, C_low j * basicHypergeomTerm (a'_fn j) (b'_fn j) q (z_rhs j) m)
      atTop (nhds (C_low j * basicHypergeom (a'_fn j) (b'_fn j) q (z_rhs j))) := fun j ↦ by
    have hb'_ne : ∀ i : Fin N, ∀ m : ℕ, b'_fn j i * q ^ m ≠ 1 := fun i m hm ↦ by
      apply ha_sep (j.succAbove i) j (Fin.succAbove_ne j i) ((m + 1 : ℕ) : ℤ)
      dsimp only [b'_fn] at hm; field_simp [ha0 _] at hm
      rw [zpow_natCast, pow_succ']; linear_combination -hm
    have hsum_j : Summable (basicHypergeomTerm (a'_fn j) (b'_fn j) q (z_rhs j)) := by
      by_cases hEq : M = N
      · refine summable_basicHypergeomTerm_of_eq_succ (by omega) (a'_fn j) hq ?_ hb'_ne
        dsimp only [z_rhs]; rw [show N - M = 0 by omega, pow_zero, one_mul, mul_comm x]
        exact hconv hEq
      · exact summable_basicHypergeomTerm_of_le (by omega) (a'_fn j) hq hb'_ne (z_rhs j)
    rw [basicHypergeom_def, ← tsum_mul_left]
    refine tendsto_sum_filter_of_summable (hsum_j.mul_left (C_low j)) fun m ↦
      eventually_atTop.mpr ⟨m + 1 + Nat.ceil ((|-(α j).im - δ| + (m : ℝ) * τ.im + 1) / τ.im),
        fun K hK ↦ ?_⟩
    have hKτ : |-(α j).im - δ| + (m : ℝ) * τ.im + 1 ≤ (K : ℝ) * τ.im :=
      (div_le_iff₀ hτ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨by linarith [neg_abs_le (-(α j).im - δ)],
        by linarith [le_abs_self (-(α j).im - δ), mul_nonneg (Nat.cast_nonneg m) hτ.le]⟩⟩
  have hlim_lhs : Tendsto
      (fun K : ℕ ↦ 2 * (Real.pi : ℂ) * I * ∑ p ∈ S K, watsonNum b q x p / deriv (watsonDen a q) p)
      atTop (nhds (2 * (Real.pi : ℂ) * I * (C_up * basicHypergeom a b_pad q x +
        ∑ j : Fin (N + 1), C_low j * basicHypergeom (a'_fn j) (b'_fn j) q (z_rhs j)))) := by
    simp_rw [hsum_eq]
    exact (hlim_up.add (tendsto_finsetSum Finset.univ fun j _ ↦ hlim_low j)).const_mul _
  have hlim_zero : Tendsto (fun K : ℕ ↦ 2 * (Real.pi : ℂ) * I *
      ∑ p ∈ S K, watsonNum b q x p / deriv (watsonDen a q) p) atTop (nhds 0) := by
    have hsub := (watson_horiz_bot_tendsto hMN a b hq hq0 hx0 hconv ha0 hb0 hqτ α hα x₀ δ hδ0 hδτ
      hδ_im).sub (watson_horiz_top_tendsto a b hq hq0 hx0 hx1 hqτ x₀ δ hδ0 hδτ)
    rw [sub_zero] at hsub
    exact hsub.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ (hrect_zero K hK).symm⟩)
  have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hzero_sum : C_up * basicHypergeom a b_pad q x +
      ∑ j : Fin (N + 1), C_low j * basicHypergeom (a'_fn j) (b'_fn j) q (z_rhs j) = 0 :=
    mul_left_cancel₀ h2pi_ne <| (tendsto_nhds_unique hlim_lhs hlim_zero).trans (mul_zero _).symm
  have hqinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have ha_inf_ne : ∀ r, TauCeti.qPochhammerInf (a r) q ≠ 0 :=
    fun r ↦ qPochhammerInf_ne_zero_of_ne_zpow hq (ha_one r)
  have hx_inf_ne : TauCeti.qPochhammerInf x q ≠ 0 := qPochhammerInf_ne_zero_of_ne_zpow hq hx_pole
  have hqx_inf_ne : TauCeti.qPochhammerInf (q / x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ hx_pole ((k + 1 : ℕ) : ℤ) <| by
      field_simp [hx0] at hk; rw [zpow_natCast, pow_succ']; linear_combination -hk
  have hb_inf_prod_ne : (∏ k : Fin M, TauCeti.qPochhammerInf (b k) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb_inf k
  have hCup_ne : C_up ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero h2pi_ne hqinf_ne)
      (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha_inf_ne r)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hx0) hx_inf_ne) hqx_inf_ne) hb_inf_prod_ne)
  have hsol : basicHypergeom a b_pad q x =
      ∑ j : Fin (N + 1), (-C_low j / C_up) * basicHypergeom (a'_fn j) (b'_fn j) q (z_rhs j) := by
    have hmul : basicHypergeom a b_pad q x * C_up =
        ∑ j : Fin (N + 1), (-C_low j) * basicHypergeom (a'_fn j) (b'_fn j) q (z_rhs j) := by
      simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]; linear_combination hzero_sum
    rw [eq_div_of_mul_eq hCup_ne hmul, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsol]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hadiv_ne : (∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ qPochhammerInf_ne_zero_of_ne_zpow hq fun m hm ↦
      ha_sep (j.succAbove i) j (Fin.succAbove_ne j i) m
        (by rwa [div_eq_iff (ha0 j), mul_comm] at hm)
  dsimp only [C_low, C_up]
  rw [Fin.prod_univ_succAbove (fun r ↦ TauCeti.qPochhammerInf (a r) q) j]
  field_simp [h2pi_ne, hqinf_ne, ha_inf_ne j, hadiv_ne, hx0, hx_inf_ne, hqx_inf_ne, hb_inf_prod_ne]

/-- **Watson's connection formula** (Gasper--Rahman 2004, eq. (4.5.2)) expressing a non-terminating
${}_{N+1}\phi_N(a_0, \dots, a_N; b_0, \dots, b_{N-1}; q, x)$ series as an explicit $q$-theta
product combination of $N + 1$ ${}_{N+1}\phi_N$ series. -/
theorem watson_connection_formula {N : ℕ} (a : Fin (N + 1) → ℂ) (b : Fin N → ℂ) {q x : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1)
    (hconv : ‖q * (∏ k : Fin N, b k) / ((∏ r : Fin (N + 1), a r) * x)‖ < 1)
    (ha0 : ∀ r, a r ≠ 0) (hb0 : ∀ k, b k ≠ 0)
    (ha_sep : ∀ r j, r ≠ j → ∀ m : ℤ, a r ≠ a j * q ^ m)
    (ha_one : ∀ r, ∀ m : ℤ, a r ≠ q ^ m)
    (hb_inf : ∀ k, TauCeti.qPochhammerInf (b k) q ≠ 0)
    (hx_pole : ∀ m : ℤ, x ≠ q ^ m) :
    basicHypergeom a b q x =
      ∑ j : Fin (N + 1),
        (((∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i)) q) *
            TauCeti.qPochhammerInf (a j * x) q * TauCeti.qPochhammerInf (q / (a j * x)) q *
            ∏ k : Fin N, TauCeti.qPochhammerInf (b k / a j) q) /
          (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q *
            (∏ k : Fin N, TauCeti.qPochhammerInf (b k) q) *
            ∏ i : Fin N, TauCeti.qPochhammerInf (a (j.succAbove i) / a j) q)) *
          basicHypergeom (Fin.cons (a j) (fun k : Fin N ↦ a j * q / b k))
            (fun i : Fin N ↦ a j * q / a (j.succAbove i)) q
            (q * (∏ k : Fin N, b k) / (x * ∏ r : Fin (N + 1), a r)) := by
  have hb_eq : (fun k : Fin N ↦ if h : (k : ℕ) < N then b ⟨k, h⟩ else 0) = b := by
    ext k; simp only [k.isLt, ↓reduceDIte]
  simpa only [hb_eq, Nat.sub_self, pow_zero, one_mul] using
    watson_connection_formula_confluent (le_refl N) a b hq hq0 hx0 hx1 (fun _ ↦ hconv)
      ha0 hb0 ha_sep ha_one hb_inf hx_pole

private lemma ne_half_zpow_of_mem_Ioo (t : ℝ) (ht1 : 1 / 2 < t) (ht2 : t < 1) (m : ℤ) :
    (t : ℂ) ≠ (1 / 2 : ℂ) ^ m := by
  intro h; have hn := congrArg norm h
  rw [norm_real, Real.norm_of_nonneg (by linarith), norm_zpow,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hn
  rcases le_or_gt m 0 with hm | hm
  · have := one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 0 ≤ -m)
    rw [one_div, inv_zpow, ← zpow_neg] at hn; linarith
  · rw [← Int.toNat_of_nonneg hm.le, zpow_natCast] at hn
    have hle : (1 / 2 : ℝ) ^ m.toNat ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num) (by omega : 1 ≤ m.toNat)
    linarith

private lemma basicHypergeom_pos_ne_zero {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ)
    {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (ha : ∀ r, 0 ≤ a r ∧ a r < 1) (hb : ∀ k, 0 ≤ b k ∧ b k < 1) :
    basicHypergeom (fun r ↦ (a r : ℂ)) (fun k ↦ (b k : ℂ)) (q : ℂ) (x : ℂ) ≠ 0 := by
  have hb_ne : ∀ k : Fin N, ∀ n : ℕ, (b k : ℂ) * (q : ℂ) ^ n ≠ 1 := fun k n h ↦ by
    have hr := congrArg Complex.re h
    simp only [← ofReal_pow, ← ofReal_mul, ofReal_re, one_re] at hr
    nlinarith [pow_le_one₀ hq0 hq1.le (n := n), (hb k).1, (hb k).2]
  have hs := summable_basicHypergeomTerm_of_eq_succ (r := N + 1) (s := N) rfl
    (fun r ↦ (a r : ℂ)) (by rw [norm_real, Real.norm_of_nonneg hq0]; exact hq1)
    (by rw [norm_real, Real.norm_of_nonneg hx0]; exact hx1) hb_ne
  let termR : ℕ → ℝ := fun n ↦ ((∏ r, TauCeti.qPochhammer (a r) q n) /
    (TauCeti.qPochhammer q q n * ∏ k, TauCeti.qPochhammer (b k) q n)) * x ^ n
  have ht_eq : ∀ n, basicHypergeomTerm (fun r ↦ (a r : ℂ)) (fun k ↦ (b k : ℂ)) q x n =
      (termR n : ℂ) := fun n ↦ by
    rw [basicHypergeomTerm_def, show ((1 : ℤ) + (N : ℤ) - ((N + 1 : ℕ) : ℤ)) = 0 by omega,
      zpow_zero, mul_one]; simp only [termR, TauCeti.qPochhammer_def]; push_cast; rfl
  have hqP_pos : ∀ c : ℝ, 0 ≤ c → c < 1 → ∀ n, 0 ≤ TauCeti.qPochhammer c q n :=
    fun _ _ hc1 n ↦ (TauCeti.qPochhammer_pos hc1 hq0 hq1.le n).le
  have ht_nonneg : ∀ n, 0 ≤ termR n := fun n ↦ mul_nonneg (div_nonneg
    (Finset.prod_nonneg fun r _ ↦ hqP_pos _ (ha r).1 (ha r).2 n)
    (mul_nonneg (hqP_pos q hq0 hq1 n)
      (Finset.prod_nonneg fun k _ ↦ hqP_pos _ (hb k).1 (hb k).2 n))) (pow_nonneg hx0 n)
  have h1 : (1 : ℝ) ≤ (basicHypergeom (fun r ↦ (a r : ℂ))
      (fun k ↦ (b k : ℂ)) (q : ℂ) (x : ℂ)).re := by
    rw [basicHypergeom_def]; simpa [termR] using
      le_hasSum ((Complex.reCLM.hasSum hs.hasSum).congr_fun fun n ↦ by simp [ht_eq n]) 0
        fun n _ ↦ ht_nonneg n
  intro h0; linarith [show (1 : ℝ) ≤ 0 by simpa [h0] using h1]

private lemma witness_pair_props :
    (∀ r : Fin 2, ![(3 / 4 : ℂ), 5 / 6] r ≠ 0) ∧
    (∀ r j : Fin 2, r ≠ j → ∀ m : ℤ, ![(3 / 4 : ℂ), 5 / 6] r ≠
      ![(3 / 4 : ℂ), 5 / 6] j * (1 / 2 : ℂ) ^ m) ∧
    (∀ r : Fin 2, ∀ m : ℤ, ![(3 / 4 : ℂ), 5 / 6] r ≠ (1 / 2 : ℂ) ^ m) ∧
    (∀ m : ℤ, (7 / 8 : ℂ) ≠ (1 / 2 : ℂ) ^ m) := by
  refine ⟨fun r ↦ by fin_cases r <;> norm_num, fun r j hrj m hm ↦ ?_, fun r m ↦ by
    fin_cases r
    · simpa using ne_half_zpow_of_mem_Ioo (3 / 4) (by norm_num) (by norm_num) m
    · simpa using ne_half_zpow_of_mem_Ioo (5 / 6) (by norm_num) (by norm_num) m,
    fun m ↦ by simpa using ne_half_zpow_of_mem_Ioo (7 / 8) (by norm_num) (by norm_num) m⟩
  fin_cases r <;> fin_cases j <;> try exact absurd rfl hrj
  · change (3 / 4 : ℂ) = (5 / 6 : ℂ) * (1 / 2 : ℂ) ^ m at hm
    exact ne_half_zpow_of_mem_Ioo (9 / 10) (by norm_num) (by norm_num) m
      (by push_cast; linear_combination (6 / 5 : ℂ) * hm)
  · change (5 / 6 : ℂ) = (3 / 4 : ℂ) * (1 / 2 : ℂ) ^ m at hm
    refine ne_half_zpow_of_mem_Ioo (9 / 10) (by norm_num) (by norm_num) (-m) ?_
    rw [zpow_neg]; push_cast; field_simp [zpow_ne_zero m (by norm_num : (1 / 2 : ℂ) ≠ 0)]
    linear_combination -(12 : ℂ) * hm

private lemma witness_pair_lhs_ne_zero {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb1 : b₀ < 1) :
    basicHypergeom ![(3 / 4 : ℂ), 5 / 6] ![(b₀ : ℂ)] (1 / 2) (7 / 8) ≠ 0 := by
  have ha : (fun r : Fin 2 ↦ ((![(3 / 4 : ℝ), 5 / 6] r : ℝ) : ℂ)) = ![(3 / 4 : ℂ), 5 / 6] := by
    ext r; fin_cases r <;> simp
  have hb : (fun k : Fin 1 ↦ ((![b₀] k : ℝ) : ℂ)) = ![(b₀ : ℂ)] := by ext k; fin_cases k; simp
  simpa only [ha, hb, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num,
    show ((7 / 8 : ℝ) : ℂ) = 7 / 8 by norm_num] using basicHypergeom_pos_ne_zero ![3 / 4, 5 / 6]
    ![b₀] (q := 1 / 2) (x := 7 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r ↦ by fin_cases r <;> constructor <;> norm_num) (fun k ↦ by fin_cases k; exact ⟨hb0, hb1⟩)

/-- Non-vacuity witness at $(N, M) = (0, 0)$ for Watson's connection formula: all hypotheses hold
simultaneously at $q = 1 / 2$, $x = 7 / 8$, $a_0 = 3 / 4$, and the left-hand side ${}_1\phi_0$ is
nonzero. -/
theorem watson_connection_witness_zero :
    basicHypergeom ![(3 / 4 : ℂ)] ![] (1 / 2) (7 / 8) =
      (TauCeti.qPochhammerInf (21 / 32 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf (16 / 21 : ℂ) (1 / 2) /
        (TauCeti.qPochhammerInf (7 / 8 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf (4 / 7 : ℂ) (1 / 2))) *
        basicHypergeom ![(3 / 4 : ℂ)] ![] (1 / 2) (16 / 21) ∧
      basicHypergeom ![(3 / 4 : ℂ)] ![] (1 / 2) (7 / 8) ≠ 0 := by
  have h := watson_connection_formula ![(3 / 4 : ℂ)] ![] (q := 1 / 2) (x := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun k ↦ Fin.elim0 k)
    (fun r j hrj _ ↦ False.elim (hrj (Fin.ext (by omega))))
    (fun _ m ↦ by simpa using ne_half_zpow_of_mem_Ioo (3 / 4) (by norm_num) (by norm_num) m)
    (fun k ↦ Fin.elim0 k)
    (fun m ↦ by simpa using ne_half_zpow_of_mem_Ioo (7 / 8) (by norm_num) (by norm_num) m)
  norm_num [Fin.sum_univ_one] at h; refine ⟨h, ?_⟩
  rw [basicHypergeom_one_zero _ (by norm_num) (by norm_num)]
  exact div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num))

/-- Non-vacuity witness at $(N, M) = (1, 1)$ for Watson's connection formula: all hypotheses hold
simultaneously at $q = 1 / 2$, $x = 7 / 8$, $a = (3 / 4, 5 / 6)$, $b = (1 / 3)$, and the
left-hand side ${}_2\phi_1$ is nonzero. -/
theorem watson_connection_witness_one :
    basicHypergeom ![(3 / 4 : ℂ), 5 / 6] ![(1 / 3 : ℂ)] (1 / 2) (7 / 8) =
      ∑ j : Fin 2,
        (((∏ i : Fin 1, TauCeti.qPochhammerInf (![(3 / 4 : ℂ), 5 / 6] (j.succAbove i)) (1 / 2)) *
            TauCeti.qPochhammerInf (![(3 / 4 : ℂ), 5 / 6] j * (7 / 8)) (1 / 2) *
            TauCeti.qPochhammerInf ((1 / 2) / (![(3 / 4 : ℂ), 5 / 6] j * (7 / 8))) (1 / 2) *
            TauCeti.qPochhammerInf ((1 / 3 : ℂ) / ![(3 / 4 : ℂ), 5 / 6] j) (1 / 2)) /
          (TauCeti.qPochhammerInf (7 / 8 : ℂ) (1 / 2) *
            TauCeti.qPochhammerInf (4 / 7 : ℂ) (1 / 2) *
            TauCeti.qPochhammerInf (1 / 3 : ℂ) (1 / 2) *
            ∏ i : Fin 1, TauCeti.qPochhammerInf
              (![(3 / 4 : ℂ), 5 / 6] (j.succAbove i) / ![(3 / 4 : ℂ), 5 / 6] j) (1 / 2))) *
          basicHypergeom (Fin.cons (![(3 / 4 : ℂ), 5 / 6] j)
            (fun _ : Fin 1 ↦ ![(3 / 4 : ℂ), 5 / 6] j * (1 / 2) / (1 / 3)))
            (fun i : Fin 1 ↦ ![(3 / 4 : ℂ), 5 / 6] j * (1 / 2) /
              ![(3 / 4 : ℂ), 5 / 6] (j.succAbove i))
            (1 / 2) (32 / 105) ∧
      basicHypergeom ![(3 / 4 : ℂ), 5 / 6] ![(1 / 3 : ℂ)] (1 / 2) (7 / 8) ≠ 0 := by
  obtain ⟨ha0, ha_sep, ha_one, hx_pole⟩ := witness_pair_props
  have h := watson_connection_formula ![(3 / 4 : ℂ), 5 / 6] ![(1 / 3 : ℂ)]
    (q := 1 / 2) (x := 7 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [Fin.prod_univ_two]; norm_num) ha0 (fun _ ↦ by norm_num) ha_sep ha_one
    (fun _ ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)) hx_pole
  simp_rw [show (1 / 2 : ℂ) * (∏ k : Fin 1, ![(1 / 3 : ℂ)] k) /
      ((7 / 8) * ∏ r : Fin 2, ![(3 / 4 : ℂ), 5 / 6] r) = 32 / 105 by
      simp [Fin.prod_univ_two]; norm_num,
    show (1 / 2 : ℂ) / (7 / 8 : ℂ) = 4 / 7 by norm_num,
    show ∀ k : Fin 1, ![(1 / 3 : ℂ)] k = 1 / 3 from fun k ↦ by fin_cases k; rfl,
    Finset.prod_const, Finset.card_fin, pow_one] at h
  exact ⟨h, by simpa only [show ((1 / 3 : ℝ) : ℂ) = 1 / 3 by norm_num] using
    witness_pair_lhs_ne_zero (b₀ := 1 / 3) (by norm_num) (by norm_num)⟩

/-- Non-vacuity confluent witness at $(N, M) = (1, 0)$ for Watson's connection formula: all
hypotheses hold simultaneously at $q = 1 / 2$, $x = 7 / 8$, $a = (3 / 4, 5 / 6)$ with padded zero
lower parameter `![0]`, and the left-hand side ${}_2\phi_1$ is nonzero. -/
theorem watson_connection_witness_confluent :
    basicHypergeom ![(3 / 4 : ℂ), 5 / 6] ![(0 : ℂ)] (1 / 2) (7 / 8) =
      ∑ j : Fin 2,
        (((∏ i : Fin 1, TauCeti.qPochhammerInf (![(3 / 4 : ℂ), 5 / 6] (j.succAbove i)) (1 / 2)) *
            TauCeti.qPochhammerInf (![(3 / 4 : ℂ), 5 / 6] j * (7 / 8)) (1 / 2) *
            TauCeti.qPochhammerInf ((1 / 2) / (![(3 / 4 : ℂ), 5 / 6] j * (7 / 8))) (1 / 2)) /
          (TauCeti.qPochhammerInf (7 / 8 : ℂ) (1 / 2) *
            TauCeti.qPochhammerInf (4 / 7 : ℂ) (1 / 2) *
            ∏ i : Fin 1, TauCeti.qPochhammerInf
              (![(3 / 4 : ℂ), 5 / 6] (j.succAbove i) / ![(3 / 4 : ℂ), 5 / 6] j) (1 / 2))) *
          basicHypergeom ![ ![(3 / 4 : ℂ), 5 / 6] j ]
            (fun i : Fin 1 ↦ ![(3 / 4 : ℂ), 5 / 6] j * (1 / 2) /
              ![(3 / 4 : ℂ), 5 / 6] (j.succAbove i))
            (1 / 2) (![(3 / 4 : ℂ), 5 / 6] j * (16 / 35)) ∧
      basicHypergeom ![(3 / 4 : ℂ), 5 / 6] ![(0 : ℂ)] (1 / 2) (7 / 8) ≠ 0 := by
  obtain ⟨ha0, ha_sep, ha_one, hx_pole⟩ := witness_pair_props
  have h := watson_connection_formula_confluent (Nat.zero_le 1) ![(3 / 4 : ℂ), 5 / 6] ![]
    (q := 1 / 2) (x := 7 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h01 ↦ by omega) ha0 (fun k ↦ Fin.elim0 k) ha_sep ha_one (fun k ↦ Fin.elim0 k) hx_pole
  rw [show (fun k : Fin 1 ↦ if h : (k : ℕ) < 0 then (![] : Fin 0 → ℂ) ⟨k, h⟩ else 0) =
      ![(0 : ℂ)] by ext k; fin_cases k; simp] at h
  simp_rw [show ∀ c : ℂ, Fin.cons c (fun k : Fin 0 ↦ c * (1 / 2) / ![] k) = ![c] from
      fun c ↦ by ext k; fin_cases k; simp,
    show ∀ j : Fin 2, (![(3 / 4 : ℂ), 5 / 6] j * (1 / 2)) ^ (1 - 0) * (1 / 2) *
      (∏ k : Fin 0, (![] : Fin 0 → ℂ) k) / ((7 / 8) * ∏ r : Fin 2, ![(3 / 4 : ℂ), 5 / 6] r) =
      ![(3 / 4 : ℂ), 5 / 6] j * (16 / 35) from
      fun j ↦ by fin_cases j <;> simp [Fin.prod_univ_two] <;> norm_num,
    show (1 / 2 : ℂ) / (7 / 8 : ℂ) = 4 / 7 by norm_num, Fin.prod_univ_zero, mul_one] at h
  exact ⟨h, by simpa only [ofReal_zero] using witness_pair_lhs_ne_zero (b₀ := 0) le_rfl zero_lt_one⟩

end PublicTheorems

end QCalculus
