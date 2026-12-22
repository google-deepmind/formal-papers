module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Even Gaussian Poincaré Inequality

This module establishes the sharp factor-`1 / 2` Poincaré inequality for even functions under the
standard Gaussian law on any finite-dimensional real inner product space `E`:

1. **Multivariate Hermite expansion proof (smooth bounded case)**: for any `C¹` bounded even
   function `f : E → ℝ` (`∀ x, f (-x) = f x`) with bounded Fréchet derivative, every odd-degree
   multivariate Hermite coefficient vanishes and coordinatewise Gaussian integration by parts gives
   `(∂_i g)̂(a) = √(a_i + 1) · ĝ(a + e_i)`. Hence every nonzero term in Parseval's identity has
   total degree `∑ i, a i ≥ 2`, yielding
   `variance f (stdGaussian E) ≤ (1 / 2) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E`.
2. **Even Lipschitz case**: symmetrized smooth approximation `(g_n x + g_n (-x)) / 2` composed with
   an odd `1`-Lipschitz smooth saturation extends the bound to every even `K`-Lipschitz function
   `f : E → ℝ`, giving `variance f (stdGaussian E) ≤ (1 / 2) * (K : ℝ) ^ 2`.
3. **Sharpness witness**: `f x = x ^ 2` attains equality under `gaussianReal 0 1`, with
   `Var(X²) = 2 = (1 / 2) * E[(2 X)²]`.

## Main declarations

* `ProbabilityTheory.variance_le_half_integral_fderiv_sq_of_even_stdGaussian`: sharp even Gaussian
  Poincaré inequality for `C¹` bounded even functions with bounded Fréchet derivative.
* `ProbabilityTheory.variance_le_half_sq_of_even_lipschitzWith_stdGaussian`: sharp even Gaussian
  Poincaré variance bound `(1 / 2) * K ^ 2` for even `K`-Lipschitz functions.
* `ProbabilityTheory.variance_sq_eq_half_integral_deriv_sq_gaussianReal`: sharpness witness
  `f x = x ^ 2` attaining `2 = (1 / 2) * 4`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

section EvenGaussianPoincare

/-- Smooth `1`-Lipschitz odd saturation (`= t` on `[-1, 1]`, `|·| ≤ 2`). -/
private def evenSatBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private def evenSmoothSat (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, evenSatBump u

private lemma contDiff_evenSatBump : ContDiff ℝ ∞ evenSatBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_evenSmoothSat (t : ℝ) : HasDerivAt evenSmoothSat (evenSatBump t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_evenSatBump.continuous.intervalIntegrable 0 t)
    (contDiff_evenSatBump.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_evenSatBump.continuous.continuousAt

private lemma contDiff_evenSmoothSat : ContDiff ℝ ∞ evenSmoothSat :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_evenSmoothSat t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_evenSmoothSat t).deriv] using contDiff_evenSatBump⟩

private lemma evenSatBump_nonneg (u : ℝ) : 0 ≤ evenSatBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma evenSatBump_le_one (u : ℝ) : evenSatBump u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma evenSmoothSat_odd (t : ℝ) : evenSmoothSat (-t) = -evenSmoothSat t := by
  have hev (u : ℝ) : evenSatBump (-u) = evenSatBump u := by
    simp only [evenSatBump, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
  have hcomp := intervalIntegral.integral_comp_neg (f := evenSatBump) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, hev] at hcomp
  rw [evenSmoothSat, hcomp, intervalIntegral.integral_symm]; rfl

private lemma abs_evenSmoothSat_le (t : ℝ) : |evenSmoothSat t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ evenSmoothSat s ∧ evenSmoothSat s ≤ min s 2 := by
    refine ⟨intervalIntegral.integral_nonneg hs fun u _ ↦ evenSatBump_nonneg u, le_min ?_ ?_⟩
    · exact (intervalIntegral.integral_mono_on hs
        (contDiff_evenSatBump.continuous.intervalIntegrable 0 s)
        intervalIntegrable_const fun u _ ↦ evenSatBump_le_one u).trans_eq (by simp)
    · rcases le_or_gt s 2 with hs2 | hs2
      · exact ((intervalIntegral.integral_mono_on hs
          (contDiff_evenSatBump.continuous.intervalIntegrable 0 s)
          intervalIntegrable_const fun u _ ↦ evenSatBump_le_one u).trans_eq (by simp)).trans hs2
      · have hzero : ∫ u in (2 : ℝ)..s, evenSatBump u = 0 := by
          rw [intervalIntegral.integral_of_le hs2.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
            simp [evenSatBump,
              Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
        calc evenSmoothSat s
              = (∫ u in (0 : ℝ)..2, evenSatBump u) + ∫ u in (2 : ℝ)..s, evenSatBump u :=
                (intervalIntegral.integral_add_adjacent_intervals
                  (contDiff_evenSatBump.continuous.intervalIntegrable (μ := volume) 0 2)
                  (contDiff_evenSatBump.continuous.intervalIntegrable (μ := volume) 2 s)).symm
          _ = evenSmoothSat 2 := by rw [hzero, add_zero]; rfl
          _ ≤ 2 := (intervalIntegral.integral_mono_on zero_le_two
              (contDiff_evenSatBump.continuous.intervalIntegrable 0 2)
              intervalIntegrable_const fun u _ ↦ evenSatBump_le_one u).trans_eq (by simp)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · rw [show evenSmoothSat t = -evenSmoothSat (-t) by rw [evenSmoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma evenSmoothSat_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    evenSmoothSat t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : evenSmoothSat s = s := by
    rw [evenSmoothSat, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu; rw [uIcc_of_le hs0] at hu
      have hu1 : u ≤ 1 := hu.2.trans (abs_le.mp hs1).2
      simp [evenSatBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [evenSmoothSat_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

/-- 1D Gaussian IBP for Hermite polynomials:
`∫ H_{k+1}(x) g(x) dγ(x) = ∫ H_k(x) g'(x) dγ(x)` for `C¹` bounded `g` with bounded `g'`. -/
private lemma integral_hermite_succ_mul_eq_gaussianReal (k : ℕ) {g : ℝ → ℝ} {A B : ℝ}
    (hg : ContDiff ℝ 1 g) (hA : ∀ x, |g x| ≤ A) (hB : ∀ x, |deriv g x| ≤ B) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * g x ∂gaussianReal 0 1 =
      ∫ x, Polynomial.aeval x (Polynomial.hermite k) * deriv g x ∂gaussianReal 0 1 := by
  let Hk : ℝ → ℝ := fun x ↦ Polynomial.aeval x (Polynomial.hermite k)
  let Hk' : ℝ → ℝ := fun x ↦ Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k))
  have hHk_d (x : ℝ) : HasDerivAt Hk (Hk' x) x := by
    have hp := (Polynomial.hermite k |>.map (algebraMap ℤ ℝ)).hasDerivAt x
    simpa [Hk, Hk', Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map]
      using hp
  have hmem_poly (p : Polynomial ℤ) : Integrable (fun x : ℝ ↦ Polynomial.aeval x p)
      (gaussianReal 0 1) := by
    have hm := TauCeti.memLp_eval_gaussianReal 0 1 (p.map (algebraMap ℤ ℝ)) (p := 2) (by norm_num)
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hm.integrable one_le_two
  have hmul_int (p : Polynomial ℤ) {u : ℝ → ℝ} (hu : Continuous u) {C : ℝ} (hC : ∀ x, |u x| ≤ C) :
      Integrable (fun x : ℝ ↦ Polynomial.aeval x p * u x) (gaussianReal 0 1) := by
    refine ((hmem_poly p).norm.const_mul C).mono'
      ((p.continuous_aeval.mul hu).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  have hxf : Integrable (fun x ↦ x * (Hk x * g x)) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ x * (Hk x * g x)) =
        fun x ↦ Polynomial.aeval x (Polynomial.X * Polynomial.hermite k) * g x := by
      ext x; simp [Hk, mul_assoc]
    rw [heq]; exact hmul_int _ hg.continuous hA
  have hderiv_eq (x : ℝ) : deriv (fun z ↦ Hk z * g z) x = Hk' x * g x + Hk x * deriv g x :=
    ((hHk_d x).mul (hg.differentiable one_ne_zero x).hasDerivAt).deriv
  have hdf : Integrable (deriv fun z ↦ Hk z * g z) (gaussianReal 0 1) := by
    rw [show deriv (fun z ↦ Hk z * g z) = fun x ↦ Hk' x * g x + Hk x * deriv g x from
      funext hderiv_eq]
    exact (hmul_int _ hg.continuous hA).add (hmul_int _ (hg.continuous_deriv le_rfl) hB)
  have hibp := integral_mul_eq_integral_deriv_gaussianReal (fun z ↦ Hk z * g z)
    (fun x ↦ ((hHk_d x).mul (hg.differentiable one_ne_zero x).hasDerivAt).differentiableAt) hxf hdf
  rw [show deriv (fun z ↦ Hk z * g z) = fun x ↦ Hk' x * g x + Hk x * deriv g x from
    funext hderiv_eq, integral_add (hmul_int _ hg.continuous hA)
      (hmul_int _ (hg.continuous_deriv le_rfl) hB)] at hibp
  have hsucc : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (k + 1)) * g x) =
      fun x ↦ x * (Hk x * g x) - Hk' x * g x := by
    ext x; simp [Hk, Hk', Polynomial.hermite_succ]; ring
  rw [hsucc, integral_sub hxf (hmul_int _ hg.continuous hA), hibp]; ring

/-- Parseval identity and summability for a square-integrable function in the multivariate
Gaussian Hermite basis. -/
private lemma tsum_hermite_sq_eq_pi {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ℝ}
    (hu : MemLp u 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    (∑' a : ι → ℕ, (∫ x, (∏ j, Polynomial.aeval (x j) (Polynomial.hermite (a j)) /
        √((a j).factorial : ℝ)) * u x ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) ^ 2 =
      ∫ x, u x ^ 2 ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) ∧
    Summable fun a : ι → ℕ ↦ (∫ x, (∏ j, Polynomial.aeval (x j) (Polynomial.hermite (a j)) /
        √((a j).factorial : ℝ)) * u x ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) ^ 2 := by
  let μπ := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hterm (a : ι → ℕ) :
      ‖∫ x, (∏ j, Polynomial.aeval (x j) (Polynomial.hermite (a j)) / √((a j).factorial : ℝ)) *
        (hu.toLp u) x ∂μπ‖ ^ 2 =
      (∫ x, (∏ j, Polynomial.aeval (x j) (Polynomial.hermite (a j)) / √((a j).factorial : ℝ)) *
        u x ∂μπ) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx; simp [hx]
  have hnorm : ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μπ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, (TauCeti.summable_norm_sq_integral_prod_hermite_mul_pi_gaussianReal (hu.toLp u)).congr
    hterm⟩
  rw [← hnorm, ← TauCeti.tsum_norm_sq_integral_prod_hermite_mul_pi_gaussianReal (hu.toLp u)]
  exact tsum_congr fun a ↦ (hterm a).symm

/-- **Even Gaussian Poincaré inequality on `ι → ℝ`** via the multivariate Gaussian Hermite basis:
if `g : (ι → ℝ) → ℝ` is `C¹` bounded, even (`∀ x, g (-x) = g x`), with bounded partial derivatives,
then `variance g (Measure.pi (gaussianReal 0 1)) ≤ (1 / 2) * ∑ i, ∫ (∂_i g)²`. -/
private lemma variance_le_half_sum_integral_fderiv_sq_of_even_pi {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : (ι → ℝ) → ℝ} {A B : ℝ} (hg : ContDiff ℝ 1 g)
    (heven : ∀ x, g (-x) = g x) (hA : ∀ x, |g x| ≤ A)
    (hB : ∀ x i, |fderiv ℝ g x (Pi.single i 1)| ≤ B) :
    variance g (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (1 / 2 : ℝ) * ∑ i, ∫ x, fderiv ℝ g x (Pi.single i 1) ^ 2
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μπ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let H : (ι → ℕ) → (ι → ℝ) → ℝ := fun a x ↦
    ∏ j, Polynomial.aeval (x j) (Polynomial.hermite (a j)) / √((a j).factorial : ℝ)
  let c : (ι → ℕ) → ℝ := fun a ↦ ∫ x, H a x * g x ∂μπ
  let dg : ι → (ι → ℝ) → ℝ := fun i x ↦ fderiv ℝ g x (Pi.single i 1)
  have hg_mem : MemLp g 2 μπ := MemLp.of_bound hg.continuous.aestronglyMeasurable A
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hA _)
  have hdg_mem (i : ι) : MemLp (dg i) 2 μπ := MemLp.of_bound
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable) B
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hB _ i)
  obtain ⟨hparseval_g, hsum_c⟩ := tsum_hermite_sq_eq_pi hg_mem
  have hcoeff_dg (i : ι) (a : ι → ℕ) :
      ∫ x, H a x * dg i x ∂μπ = √((a i : ℝ) + 1) * c (Function.update a i (a i + 1)) := by
    let a' : ι → ℕ := Function.update a i (a i + 1)
    have hInt1 : Integrable (fun x ↦ H a x * dg i x) μπ :=
      (TauCeti.integrable_prod_hermite_div_sqrt_factorial_mul_pi_gaussianReal
        ((hdg_mem i).toLp (dg i)) a).congr
        (by filter_upwards [(hdg_mem i).coeFn_toLp] with x hx; simp [H, hx])
    have hInt2 : Integrable (fun x ↦ H a' x * g x) μπ :=
      (TauCeti.integrable_prod_hermite_div_sqrt_factorial_mul_pi_gaussianReal
        (hg_mem.toLp g) a').congr
        (by filter_upwards [hg_mem.coeFn_toLp] with x hx; simp [H, hx])
    rw [← TauCeti.integral_integral_update_pi (fun _ : ι ↦ gaussianReal 0 1) i hInt1,
      show c a' = ∫ x, H a' x * g x ∂μπ from rfl,
      ← TauCeti.integral_integral_update_pi (fun _ : ι ↦ gaussianReal 0 1) i hInt2,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    let rest : ℝ := ∏ j ∈ Finset.univ.erase i,
      Polynomial.aeval (x j) (Polynomial.hermite (a j)) / √((a j).factorial : ℝ)
    have hHa (y : ℝ) : H a (Function.update x i y) =
        rest * (Polynomial.aeval y (Polynomial.hermite (a i)) / √((a i).factorial : ℝ)) := by
      dsimp [H, rest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hHa' (y : ℝ) : H a' (Function.update x i y) =
        rest *
          (Polynomial.aeval y (Polynomial.hermite (a i + 1)) / √((a i + 1).factorial : ℝ)) := by
      dsimp [H, rest, a']
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm, Function.update_self,
        Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
          Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hslice_c1 : ContDiff ℝ 1 (fun y : ℝ ↦ g (Function.update x i y)) :=
      hg.comp (contDiff_update 1 x i)
    have hslice_d (y : ℝ) :
        deriv (fun s ↦ g (Function.update x i s)) y = dg i (Function.update x i y) :=
      ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_update x i y)).deriv
    have hibp := integral_hermite_succ_mul_eq_gaussianReal (a i) hslice_c1 (fun _ ↦ hA _)
      (fun y ↦ by rw [hslice_d y]; exact hB _ i)
    simp_rw [hslice_d] at hibp
    have hfac : √((a i + 1).factorial : ℝ) = √((a i : ℝ) + 1) * √((a i).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul (by positivity)]
    have h1 : (fun y : ℝ ↦ H a (Function.update x i y) * dg i (Function.update x i y)) =
        fun y ↦ (rest / √((a i).factorial : ℝ)) *
          (Polynomial.aeval y (Polynomial.hermite (a i)) * dg i (Function.update x i y)) :=
      funext fun y ↦ by rw [hHa y]; ring
    have h2 : (fun y : ℝ ↦ H a' (Function.update x i y) * g (Function.update x i y)) =
        fun y ↦ (rest / √((a i + 1).factorial : ℝ)) *
          (Polynomial.aeval y (Polynomial.hermite (a i + 1)) * g (Function.update x i y)) :=
      funext fun y ↦ by rw [hHa' y]; ring
    dsimp only
    rw [h1, h2, integral_const_mul, integral_const_mul, hibp, hfac]
    have hne : √((a i : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  have hodd_zero {a : ι → ℕ} (hodd : Odd (∑ i, a i)) : c a = 0 := by
    have hneg_mp : MeasurePreserving (fun x : ι → ℝ ↦ -x) μπ μπ := by
      refine ⟨measurable_neg, ?_⟩
      change (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x : ι → ℝ ↦ fun i ↦ -x i) =
        Measure.pi fun _ : ι ↦ gaussianReal 0 1
      rw [Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable]; simp
    have hH_neg (x : ι → ℝ) : H a (-x) * g (-x) = -(H a x * g x) := by
      rw [heven x]
      have hprod : H a (-x) = (-1 : ℝ) ^ (∑ i, a i) * H a x := by
        dsimp [H]
        trans ∏ j, ((-1 : ℝ) ^ a j *
            (Polynomial.aeval (x j) (Polynomial.hermite (a j)) / √((a j).factorial : ℝ)))
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Polynomial.hermite_aeval_neg, mul_div_assoc]
        · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod, hodd.neg_one_pow]; ring
    have hH_cont : Continuous (H a) := by
      dsimp [H]
      have hterm (i : ι) : Continuous fun x : ι → ℝ ↦
          Polynomial.aeval (x i) (Polynomial.hermite (a i)) / √((a i).factorial : ℝ) :=
        ((Polynomial.hermite (a i)).continuous_aeval.comp (continuous_apply i)).div_const _
      fun_prop
    have heq : c a = -c a := by
      calc c a = ∫ x, H a x * g x ∂(μπ.map fun x : ι → ℝ ↦ -x) := by rw [hneg_mp.map_eq]
        _ = ∫ x, H a (-x) * g (-x) ∂μπ :=
            integral_map measurable_neg.aemeasurable
              (hH_cont.mul hg.continuous).aestronglyMeasurable
        _ = ∫ x, -(H a x * g x) ∂μπ := integral_congr_ae (.of_forall hH_neg)
        _ = -c a := integral_neg _
    linarith
  have hstep_and_sum (i : ι) :
      ∫ x, dg i x ^ 2 ∂μπ = (∑' a : ι → ℕ, (a i : ℝ) * c a ^ 2) ∧
        Summable fun a : ι → ℕ ↦ (a i : ℝ) * c a ^ 2 := by
    obtain ⟨hparseval_dg, hsum_dg⟩ := tsum_hermite_sq_eq_pi (hdg_mem i)
    let inc : (ι → ℕ) → (ι → ℕ) := fun a ↦ Function.update a i (a i + 1)
    let S : Set (ι → ℕ) := {b : ι → ℕ | b i ≠ 0}
    let e : (ι → ℕ) ≃ S :=
      { toFun := fun a ↦ ⟨inc a, by simp [S, inc]⟩
        invFun := fun b ↦ Function.update b.val i (b.val i - 1)
        left_inv := fun a ↦ by ext j; by_cases hji : j = i <;> simp [inc, hji]
        right_inv := fun b ↦ Subtype.ext <| by
          ext j; by_cases hji : j = i
          · subst hji; simp only [inc, Function.update_self]; have :=
            b.property; dsimp [S] at this; omega
          · simp [inc, hji] }
    have hshift : (fun a : ι → ℕ ↦ (∫ x, H a x * dg i x ∂μπ) ^ 2) =
        fun a ↦ ((e a).val i : ℝ) * c (e a).val ^ 2 := by
      ext a; rw [hcoeff_dg i a, mul_pow, Real.sq_sqrt (by positivity)]; simp [e, inc]
    have hcomp_sum : Summable fun b : S ↦ (b.val i : ℝ) * c b.val ^ 2 :=
      e.summable_iff.mp (hsum_dg.congr fun a ↦ congr_fun hshift a)
    have hind_eq : (Set.indicator S fun b : ι → ℕ ↦ (b i : ℝ) * c b ^ 2) =
        fun b ↦ (b i : ℝ) * c b ^ 2 := funext fun b ↦ by
      by_cases hbi : b i = 0 <;> simp [S, Set.indicator, hbi]
    have hsum_i : Summable fun a : ι → ℕ ↦ (a i : ℝ) * c a ^ 2 :=
      hind_eq ▸ (summable_subtype_iff_indicator (s := S)).mp hcomp_sum
    refine ⟨?_, hsum_i⟩
    rw [← hparseval_dg, hshift, e.tsum_eq (fun b : S ↦ (b.val i : ℝ) * c b.val ^ 2),
      tsum_subtype S (fun b ↦ (b i : ℝ) * c b ^ 2), hind_eq]
  have hsum_deg (i : ι) : Summable fun a : ι → ℕ ↦ (a i : ℝ) * c a ^ 2 := (hstep_and_sum i).2
  have hsum_total : Summable fun a : ι → ℕ ↦ (∑ i, (a i : ℝ)) * c a ^ 2 := by
    simp_rw [Finset.sum_mul]; exact summable_sum fun i _ ↦ hsum_deg i
  have henergy : ∑ i, ∫ x, dg i x ^ 2 ∂μπ = ∑' a : ι → ℕ, (∑ i, (a i : ℝ)) * c a ^ 2 := by
    simp_rw [(hstep_and_sum _).1, Finset.sum_mul]
    exact (Summable.tsum_finsetSum fun i _ ↦ hsum_deg i).symm
  have hc0 : c 0 = ∫ x, g x ∂μπ := by simp [c, H]
  have hvar : variance g μπ = ∑' a : ι → ℕ, if a = 0 then 0 else c a ^ 2 := by
    rw [variance_eq_sub hg_mem]; simp only [Pi.pow_apply]
    rw [← hparseval_g, ← hc0, hsum_c.tsum_eq_add_tsum_ite 0]; ring
  rw [hvar, henergy, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun a ↦ ?_)
    (Summable.of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity)
      (fun a ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum_c)
    (hsum_total.mul_left (1 / 2 : ℝ))
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    have hpos : 0 < ∑ i, a i := by
      by_contra h0; push Not at h0; apply ha; ext i
      exact (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)) i (Finset.mem_univ i)
    rcases Nat.even_or_odd (∑ i, a i) with hev | hodd
    · have hge2 : (2 : ℝ) ≤ ∑ i, (a i : ℝ) := by
        have hnat : 2 ≤ ∑ i, a i := by obtain ⟨k, hk⟩ := hev; omega
        have hcast : ((2 : ℕ) : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        simpa [Nat.cast_sum] using hcast
      nlinarith [sq_nonneg (c a)]
    · rw [hodd_zero hodd]; simp

/-- **Even Gaussian Poincaré inequality (smooth bounded case)**: for any `C¹` bounded even function
`f : E → ℝ` (`∀ x, f (-x) = f x`) with bounded Fréchet derivative on a finite-dimensional real
inner product space `E`,
`variance f (stdGaussian E) ≤ (1 / 2) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E`. -/
theorem variance_le_half_integral_fderiv_sq_of_even_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (heven : ∀ x, f (-x) = f x)
    (hfb : ∃ A, ∀ x, |f x| ≤ A) (hdb : ∃ B, ∀ x, ‖fderiv ℝ f x‖ ≤ B) :
    variance f (stdGaussian E) ≤ (1 / 2 : ℝ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hdb
  let b := stdOrthonormalBasis ℝ E
  let d := Module.finrank ℝ E
  let μπ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let ΦL : (Fin d → ℝ) →L[ℝ] E :=
    b.repr.symm.toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
  have hΦ_mp : MeasurePreserving ΦL μπ (stdGaussian E) := by
    refine ⟨ΦL.continuous.measurable, ?_⟩
    change (μπ.map (b.repr.symm ∘ WithLp.toLp 2)) = stdGaussian E
    rw [← Measure.map_map b.repr.symm.continuous.measurable (WithLp.measurable_toLp 2 _),
      map_pi_eq_stdGaussian, stdGaussian_map]
  let g : (Fin d → ℝ) → ℝ := f ∘ ΦL
  have hg_part (u : Fin d → ℝ) (i : Fin d) :
      fderiv ℝ g u (Pi.single i 1) = inner ℝ (gradient f (ΦL u)) (b i) := by
    have hcomp := ((hf.differentiable one_ne_zero (ΦL u)).hasFDerivAt.comp u ΦL.hasFDerivAt).fderiv
    change fderiv ℝ (f ∘ ΦL) u (Pi.single i 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
    have hbi : ΦL (Pi.single i 1) = b i := by
      apply b.repr.injective; ext j
      simp [ΦL, PiLp.single_apply, OrthonormalBasis.repr_self]
    rw [hbi]
  have hg_bdd (u : Fin d → ℝ) (i : Fin d) : |fderiv ℝ g u (Pi.single i 1)| ≤ B := by
    rw [hg_part u i]
    calc |inner ℝ (gradient f (ΦL u)) (b i)| ≤ ‖gradient f (ΦL u)‖ * ‖b i‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖fderiv ℝ f (ΦL u)‖ * 1 := by
          rw [TauCeti.norm_gradient_eq_norm_fderiv, b.orthonormal.1 i]
      _ ≤ B := by rw [mul_one]; exact hB (ΦL u)
  have hpoinc := variance_le_half_sum_integral_fderiv_sq_of_even_pi (hf.comp ΦL.contDiff)
    (fun u ↦ by simp [map_neg, heven]) (fun u ↦ hA (ΦL u)) hg_bdd
  have hvar_eq : variance g μπ = variance f (stdGaussian E) := by
    have h := variance_map (μ := μπ) (X := f) (Y := ΦL) hf.continuous.aemeasurable
      hΦ_mp.measurable.aemeasurable
    rw [hΦ_mp.map_eq] at h; exact h.symm
  have hsum_eq : ∑ i : Fin d, ∫ u, fderiv ℝ g u (Pi.single i 1) ^ 2 ∂μπ =
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
    have hint (i : Fin d) : Integrable (fun u ↦ fderiv ℝ g u (Pi.single i 1) ^ 2) μπ :=
      Integrable.of_bound
        ((((hf.comp ΦL.contDiff).continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
          |>.aestronglyMeasurable) (B ^ 2) (.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd u i) 2)
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
    have hpt (u : Fin d → ℝ) :
        ∑ i : Fin d, fderiv ℝ g u (Pi.single i 1) ^ 2 = ‖fderiv ℝ f (ΦL u)‖ ^ 2 := by
      have hsq := b.sum_sq_inner_right (gradient f (ΦL u))
      rw [TauCeti.norm_gradient_eq_norm_fderiv] at hsq
      rw [← hsq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hg_part u i, real_inner_comm]
    simp_rw [hpt]
    have hmap := integral_map (μ := μπ) (φ := ΦL) hΦ_mp.measurable.aemeasurable
      (f := fun x : E ↦ ‖fderiv ℝ f x‖ ^ 2)
      (((hf.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
    rw [hΦ_mp.map_eq] at hmap; exact hmap.symm
  rwa [hvar_eq, hsum_eq] at hpoinc

/-- **Even Gaussian Poincaré inequality (Lipschitz case)**: for any even `K`-Lipschitz function
`f : E → ℝ` (`∀ x, f (-x) = f x`) on a finite-dimensional real inner product space `E`,
`variance f (stdGaussian E) ≤ (1 / 2) * (K : ℝ) ^ 2`. -/
theorem variance_le_half_sq_of_even_lipschitzWith_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) (heven : ∀ x, f (-x) = f x) :
    variance f (stdGaussian E) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ 2 := by
  let γE := stdGaussian E
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose g hg_s hg_K hg_dist using fun n ↦ hf.exists_contDiff_lipschitzWith_dist_lt (hε n)
  let ge : ℕ → E → ℝ := fun n x ↦ (g n x + g n (-x)) / 2
  let gs : ℕ → E → ℝ := fun n x ↦ ((n : ℝ) + 1) * evenSmoothSat (ge n x / ((n : ℝ) + 1))
  have hge_ev (n : ℕ) (x : E) : ge n (-x) = ge n x := by simp [ge, add_comm]
  have hge_dist (n : ℕ) (x : E) : |ge n x - f x| ≤ 1 / ((n : ℝ) + 1) := by
    have h1 := (hg_dist n x).le; have h2 := (hg_dist n (-x)).le
    rw [Real.dist_eq] at h1 h2; rw [heven x] at h2
    rw [show ge n x - f x = ((g n x - f x) + (g n (-x) - f x)) / 2 by dsimp [ge]; ring,
      abs_div, abs_two]
    linarith [abs_add_le (g n x - f x) (g n (-x) - f x)]
  have hge_s (n : ℕ) : ContDiff ℝ ∞ (ge n) :=
    ((hg_s n).add ((hg_s n).comp contDiff_neg)).div_const 2
  have hge_K (n : ℕ) : LipschitzWith K (ge n) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, show ge n x - ge n y = ((g n x - g n y) + (g n (-x) - g n (-y))) / 2 by
      dsimp [ge]; ring, abs_div, abs_two]
    have h1 := (hg_K n).dist_le_mul x y
    have h2 : dist (g n (-x)) (g n (-y)) ≤ K * dist x y := by
      simpa [dist_neg_neg] using (hg_K n).dist_le_mul (-x) (-y)
    rw [Real.dist_eq] at h1 h2
    linarith [abs_add_le (g n x - g n y) (g n (-x) - g n (-y))]
  have hgs_c1 (n : ℕ) : ContDiff ℝ 1 (gs n) :=
    (contDiff_const.mul (contDiff_evenSmoothSat.comp ((hge_s n).div_const _))).of_le (by simp)
  have hgs_ev (n : ℕ) (x : E) : gs n (-x) = gs n x := by simp [gs, hge_ev n x]
  have hgs_bdd (n : ℕ) (x : E) : |gs n x| ≤ 2 * ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [gs]; rw [abs_mul, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_evenSmoothSat_le _).trans (min_le_right _ _)) hn.le
  have hgs_fd_le (n : ℕ) (x : E) : ‖fderiv ℝ (gs n) x‖ ≤ (K : ℝ) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hge_fd : HasFDerivAt (fun z ↦ ge n z / ((n : ℝ) + 1))
        (((n : ℝ) + 1)⁻¹ • fderiv ℝ (ge n) x) x := by
      simpa [div_eq_inv_mul] using ((hge_s n).differentiable (by simp) x).hasFDerivAt.const_mul _
    have hcomp :=
      (((hasDerivAt_evenSmoothSat _).hasFDerivAt.comp x hge_fd).const_mul ((n : ℝ) + 1))
    have hfd_eq : fderiv ℝ (gs n) x = evenSatBump (ge n x / ((n : ℝ) + 1)) • fderiv ℝ (ge n) x := by
      have hfn : (fun y ↦ ((n : ℝ) + 1) * (evenSmoothSat ∘ fun z ↦ ge n z / ((n : ℝ) + 1)) y) =
          gs n := rfl
      rw [hfn] at hcomp; rw [hcomp.fderiv]; ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hn.ne']
    rw [hfd_eq, norm_smul, Real.norm_of_nonneg (evenSatBump_nonneg _)]
    exact (mul_le_mul (evenSatBump_le_one _) (norm_fderiv_le_of_lipschitz ℝ (hge_K n))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hf_abs (x : E) : |f x| ≤ |f 0| + K * ‖x‖ := by
    have hlip := hf.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at hlip
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  have hge_env (n : ℕ) (x : E) : |ge n x| ≤ |f 0| + K * ‖x‖ + 1 := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [abs_sub_abs_le_abs_sub (ge n x) (f x), hf_abs x, hge_dist n x]
  have hgs_env (n : ℕ) (x : E) : |gs n x| ≤ |f 0| + K * ‖x‖ + 1 := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : |gs n x| ≤ |ge n x| := by
      dsimp [gs]; rw [abs_mul, abs_of_pos hn]
      calc ((n : ℝ) + 1) * |evenSmoothSat (ge n x / ((n : ℝ) + 1))|
          ≤ ((n : ℝ) + 1) * |ge n x / ((n : ℝ) + 1)| :=
            mul_le_mul_of_nonneg_left ((abs_evenSmoothSat_le _).trans (min_le_left _ _)) hn.le
        _ = |ge n x| := by rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne']
    exact h1.trans (hge_env n x)
  have hgs_tend (x : E) : Tendsto (fun n ↦ gs n x) atTop (𝓝 (f x)) := by
    have hge_tend : Tendsto (fun n ↦ ge n x) atTop (𝓝 (f x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ by rw [Real.dist_eq]; exact hge_dist n x)
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine hge_tend.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f 0| + K * ‖x‖ + 1⌉₊] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have habs : |ge n x / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
      linarith [hge_env n x, (Nat.le_ceil (|f 0| + K * ‖x‖ + 1)).trans (Nat.cast_le.mpr hn)]
    simp [gs, evenSmoothSat_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hnpos.ne']
  have henv_mem : MemLp (fun x : E ↦ |f 0| + (K : ℝ) * ‖x‖ + 1) 2 γE :=
    ((memLp_const |f 0|).add ((IsGaussian.memLp_two_id (μ := γE)).norm.const_mul (K : ℝ))).add
      (memLp_const 1)
  have hf_mem : MemLp f 2 γE := henv_mem.mono' hf.continuous.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; linarith [hf_abs x])
  have hgs_mem (n : ℕ) : MemLp (gs n) 2 γE :=
    henv_mem.mono' (hgs_c1 n).continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hgs_env n x)
  have hlim1 : Tendsto (fun n ↦ ∫ x, gs n x ∂γE) atTop (𝓝 (∫ x, f x ∂γE)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |f 0| + (K : ℝ) * ‖x‖ + 1)
      (fun n ↦ (hgs_c1 n).continuous.aestronglyMeasurable) (henv_mem.integrable one_le_two)
      (fun n ↦ .of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgs_env n x)
      (.of_forall hgs_tend)
  have hlim2 : Tendsto (fun n ↦ ∫ x, gs n x ^ 2 ∂γE) atTop (𝓝 (∫ x, f x ^ 2 ∂γE)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (|f 0| + (K : ℝ) * ‖x‖ + 1) ^ 2)
      (fun n ↦ ((hgs_c1 n).continuous.pow 2).aestronglyMeasurable) henv_mem.integrable_sq
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgs_env n x) 2)
      (.of_forall fun x ↦ (hgs_tend x).pow 2)
  have hvar_lim : Tendsto (fun n ↦ variance (gs n) γE) atTop (𝓝 (variance f γE)) := by
    simp_rw [variance_eq_sub (hgs_mem _), variance_eq_sub hf_mem]
    exact hlim2.sub (hlim1.pow 2)
  refine le_of_tendsto hvar_lim (.of_forall fun n ↦ ?_)
  calc variance (gs n) γE ≤ (1 / 2 : ℝ) * ∫ x, ‖fderiv ℝ (gs n) x‖ ^ 2 ∂γE :=
        variance_le_half_integral_fderiv_sq_of_even_stdGaussian (hgs_c1 n) (hgs_ev n)
          ⟨2 * ((n : ℝ) + 1), hgs_bdd n⟩ ⟨K, hgs_fd_le n⟩
    _ ≤ (1 / 2 : ℝ) * ∫ _ : E, (K : ℝ) ^ 2 ∂γE := by
        refine mul_le_mul_of_nonneg_left (integral_mono ?_ (integrable_const _) fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (hgs_fd_le n x) 2) (by norm_num)
        exact Integrable.of_bound
          (((hgs_c1 n).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable ((K : ℝ) ^ 2)
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hgs_fd_le n x) 2)
    _ = (1 / 2 : ℝ) * (K : ℝ) ^ 2 := by simp

/-- **Sharpness of the even Gaussian Poincaré constant `1 / 2`**: for the even function
`f x = x ^ 2` under `gaussianReal 0 1`, `Var(X²) = 2 = (1 / 2) * E[(2 X)²]`. -/
theorem variance_sq_eq_half_integral_deriv_sq_gaussianReal :
    variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 2 ∧
      (1 / 2 : ℝ) * ∫ x, deriv (fun y : ℝ ↦ y ^ 2) x ^ 2 ∂gaussianReal 0 1 = 2 := by
  have hmem : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
    have hp := TauCeti.memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 2 : Polynomial ℝ) (p := 2)
      (by norm_num)
    have heq : (fun x : ℝ ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval x) = fun x ↦ x ^ 2 := by
      ext x; simp
    rwa [heq] at hp
  have hvar : variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 2 := by
    rw [variance_eq_sub hmem]
    have h4 : ∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1 = 3 := by
      have := integral_sub_pow_four_gaussianReal 0 1
      simpa only [sub_zero, NNReal.coe_one, one_pow, mul_one, ← pow_mul] using this
    have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_gaussianReal 0 1
    simp only [Pi.pow_apply, h4, h2]; norm_num
  have hder : (1 / 2 : ℝ) * ∫ x, deriv (fun y : ℝ ↦ y ^ 2) x ^ 2 ∂gaussianReal 0 1 = 2 := by
    have hd (x : ℝ) : deriv (fun y : ℝ ↦ y ^ 2) x ^ 2 = 4 * x ^ 2 := by
      have : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      rw [this.deriv]; ring
    simp_rw [hd, integral_const_mul]
    have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_gaussianReal 0 1
    rw [h2]; norm_num
  exact ⟨hvar, hder⟩

end EvenGaussianPoincare

end ProbabilityTheory
