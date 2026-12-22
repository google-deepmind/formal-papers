module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Huxley's Large Values Theorem for Dyadic Dirichlet Polynomials

This module proves Huxley's large values theorem with an explicit logarithmic factor
`(Real.log T) ^ 2` in `namespace RiemannZeta`, using a Gaussian-weighted Halász–Montgomery
duality argument and a vertical contour shift to `Re(z) = 0`:
- `exists_huxley_large_values_le`: general `L²`-energy form
  `|S| ≤ C * (Real.log T) ^ 2 * (G * N / V ^ 2 + G ^ 3 * N * T / V ^ 6)`.
- `exists_huxley_large_values_unit_le`: specialization to `‖a n‖ ≤ 1`.
- `exists_huxley_large_values_half_le`: specialization to critical-line weights `n ^ (-1/2 - it)`.
- `exists_huxley_large_values_rpow_le`: `T ^ ε` corollary.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set

namespace RiemannZeta

private lemma gaussian_mellin_inv (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (Real.sqrt π : ℂ))) *
      ∫ v : ℝ, Complex.exp (((σ : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
        (x : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I)) =
      Complex.exp (-((Real.log x : ℂ) ^ 2)) := by
  set c : ℝ := 2 * Real.log x - σ
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hfun : (fun v : ℝ ↦ Complex.exp (((σ : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
      (x : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))) =
      fun v : ℝ ↦ Complex.exp (-((Real.log x : ℂ) ^ 2)) *
        Complex.exp (-(1 / 4 : ℂ) * ((v : ℂ) + (c : ℂ) * I) ^ 2) := by
    ext v
    rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; simp only [c, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hfun, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (1 / 4 : ℂ))
      (by simp) c]
  have hsqrt : ((π : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = 2 * (Real.sqrt π : ℂ) := by
    rw [show (π : ℂ) / (1 / 4 : ℂ) = ((4 * π : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    push_cast; ring
  have h2pi : (2 * (Real.sqrt π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  rw [hsqrt]; field_simp [h2pi]

private noncomputable def gaussWeight (N n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.exp (-((Real.log ((n : ℝ) / N)) ^ 2))

private noncomputable def gaussKernel (N : ℕ) (u : ℝ) : ℂ :=
  ∑' n : ℕ, (gaussWeight N n : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)

private lemma gaussWeight_nonneg (N n : ℕ) : 0 ≤ gaussWeight N n := by
  dsimp only [gaussWeight]; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma summable_gaussWeight (N : ℕ) (hN : 1 ≤ N) : Summable (gaussWeight N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set M : ℕ := ⌈Real.exp 2 * (N : ℝ)⌉₊
  have hdom : Summable (fun n : ℕ ↦ (N : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left ((N : ℝ) ^ 2)).congr fun n ↦ by
      rw [div_eq_mul_inv]
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (N : ℝ) ^ 2 / (n : ℝ) ^ 2) hdom ?_
  filter_upwards [Filter.eventually_ge_atTop (max M 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right M 1).trans hn
  have hnM : Real.exp 2 * (N : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left M 1).trans hn))
  have hlog : 2 ≤ Real.log ((n : ℝ) / N) := by
    rw [Real.le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr hn1) hNpos), le_div_iff₀ hNpos]
    exact hnM
  have hsq : 2 * Real.log ((n : ℝ) / N) ≤ (Real.log ((n : ℝ) / N)) ^ 2 := by nlinarith
  have hn0 : n ≠ 0 := by omega
  rw [Real.norm_of_nonneg (gaussWeight_nonneg N n), gaussWeight]
  simp only [hn0, ↓reduceIte]
  calc Real.exp (-((Real.log ((n : ℝ) / N)) ^ 2))
      ≤ Real.exp (-(2 * Real.log ((n : ℝ) / N))) := Real.exp_le_exp.mpr (by linarith)
    _ = ((n : ℝ) / N) ^ (-2 : ℝ) := by
        rw [Real.rpow_def_of_pos (div_pos (Nat.cast_pos.mpr hn1) hNpos)]; congr 1; ring
    _ = (N : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          mul_inv, inv_div]; ring

private lemma norm_nat_cpow_eq_rpow_re {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

private lemma gaussKernel_eq_vertical_integral {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    gaussKernel N u = (1 / (2 * (Real.sqrt π : ℂ))) *
      ∫ v : ℝ, Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
        (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        riemannZeta ((2 : ℂ) + ((u + v : ℝ) : ℂ) * I) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set F : ℕ → ℝ → ℂ := fun n v ↦
    if n = 0 then 0 else Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
      (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
      (n : ℂ) ^ (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I))
  have hnormF : ∀ n : ℕ, ∀ v : ℝ, ‖F n v‖ =
      if n = 0 then 0 else (N : ℝ) ^ 2 / (n : ℝ) ^ 2 * Real.exp (1 - v ^ 2 / 4) :=
    fun n v ↦ by
      dsimp only [F]; split_ifs with hn
      · simp
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hre : (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4).re = 1 - v ^ 2 / 4 := by
          simp [sq, Complex.mul_re]; ring
        rw [norm_mul, norm_mul, Complex.norm_exp, hre,
          norm_nat_cpow_eq_rpow_re hN, norm_nat_cpow_eq_rpow_re hn1,
          show ((2 : ℂ) + (v : ℂ) * I).re = 2 by simp,
          show (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I)).re = -2 by simp,
          Real.rpow_two, Real.rpow_neg hn_pos.le, Real.rpow_two]
        ring
  have hexp_int : Integrable (fun v : ℝ ↦ Real.exp (1 - v ^ 2 / 4)) := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (Real.exp 1)
    refine h.congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    by_cases hn : n = 0
    · simp [F, hn]
    · refine (hexp_int.const_mul ((N : ℝ) ^ 2 / (n : ℝ) ^ 2)).mono' ?_
        (Eventually.of_forall fun v ↦ ?_)
      · have hFeq : F n = fun v : ℝ ↦ Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
            (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
            (n : ℂ) ^ (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I)) :=
          funext fun v ↦ by simp only [F, hn, ↓reduceIte]
        rw [hFeq]
        refine Continuous.aestronglyMeasurable ?_
        have hnc : Continuous
            (fun v : ℝ ↦ (n : ℂ) ^ (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I))) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn))
        have hNc : Continuous (fun v : ℝ ↦ (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hNne)
        exact ((Complex.continuous_exp.comp (by fun_prop)).mul hNc).mul hnc
      · rw [hnormF n v]; simp only [hn, ↓reduceIte, le_rfl]
  have hF_sum : Summable (fun n : ℕ ↦ ∫ v : ℝ, ‖F n v‖) := by
    have h1 : (fun n : ℕ ↦ ∫ v : ℝ, ‖F n v‖) =
        fun n : ℕ ↦ ((N : ℝ) ^ 2 * ∫ v : ℝ, Real.exp (1 - v ^ 2 / 4)) *
          ((n : ℝ) ^ 2)⁻¹ := by
      ext n; simp_rw [hnormF n]; split_ifs with hn
      · simp [hn]
      · rw [integral_const_mul]; ring
    rw [h1]
    exact (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hpoint : ∀ v : ℝ, (∑' n : ℕ, F n v) =
      Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) * (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        riemannZeta ((2 : ℂ) + ((u + v : ℝ) : ℂ) * I) := fun v ↦ by
    set s : ℂ := (2 : ℂ) + ((u + v : ℝ) : ℂ) * I
    have hs1 : 1 < s.re := by simp [s]
    rw [zeta_eq_tsum_one_div_nat_cpow hs1, ← tsum_mul_left]
    congr 1; ext n; dsimp only [F]; split_ifs with hn
    · have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs1; linarith
      simp [hn, Complex.zero_cpow hs0]
    · rw [one_div, Complex.cpow_neg]
  have hterm : ∀ n : ℕ, (1 / (2 * (Real.sqrt π : ℂ))) * ∫ v : ℝ, F n v =
      (gaussWeight N n : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I) := fun n ↦ by
    by_cases hn : n = 0
    · simp [F, gaussWeight, hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hfactor : F n = fun v : ℝ ↦ (n : ℂ) ^ (-(u : ℂ) * I) *
          (Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
            (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I))) := by
        ext v; dsimp only [F]; simp only [hn, ↓reduceIte]
        have hdiv : (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) =
            (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) *
              (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn_pos hNpos).ne'),
            Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hNne,
            ← Complex.ofReal_log (div_pos hn_pos hNpos).le, Real.log_div hn_pos.ne' hNpos.ne',
            Complex.ofReal_sub, ← Complex.ofReal_natCast n, ← Complex.ofReal_natCast N,
            ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hNpos.le, ← Complex.exp_add]
          congr 1; ring
        have hpow : (n : ℂ) ^ (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I)) =
            (n : ℂ) ^ (-(u : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) := by
          rw [← Complex.cpow_add _ _ hn_ne]; congr 1; push_cast; ring
        rw [hdiv, hpow]; ring
      have hgm := gaussian_mellin_inv 2 (div_pos hn_pos hNpos)
      rw [Complex.ofReal_ofNat] at hgm
      rw [hfactor, integral_const_mul, mul_left_comm, hgm]
      dsimp only [gaussWeight]; simp only [hn, ↓reduceIte]; rw [mul_comm]; congr 1
      rw [Complex.ofReal_exp]; push_cast; rfl
  dsimp only [gaussKernel]
  simp_rw [← hterm, tsum_mul_left, htsum, hpoint]

private lemma integrable_rpow_mul_exp_neg_quarter_sq (B : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4))) := by
  set k : ℕ := ⌈B⌉₊
  have hdom : ∀ y : ℝ, (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4)) ≤
      (k.factorial : ℝ) * Real.exp 3 * Real.exp (-(1 / 8) * y ^ 2) := fun y ↦ by
    have h1 : (1 + |y|) ^ B ≤ (1 + |y|) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil B)
    have h2 : (1 + |y|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |y| + -(y ^ 2 / 4) ≤ 3 + -(1 / 8) * y ^ 2 := by
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg (|y| - 4)]
    calc (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4))
        ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) * Real.exp (-(y ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |y| + -(y ^ 2 / 4)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp (3 + -(1 / 8) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
      _ = (k.factorial : ℝ) * Real.exp 3 * Real.exp (-(1 / 8) * y ^ 2) := by
          rw [Real.exp_add, mul_assoc]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
    ((k.factorial : ℝ) * Real.exp 3)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ (by fun_prop))
    exact Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by linarith [abs_nonneg y])
  · rw [Real.norm_of_nonneg (by positivity)]; exact hdom y

private lemma norm_gaussKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ u : ℝ,
      ‖gaussKernel N u‖ ≤
        3 * (N : ℝ) * Real.exp (-(u ^ 2 / 4)) +
        C * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
  obtain ⟨C₀, hC₀, hζ_im⟩ := exists_norm_riemannZeta_im_le
  obtain ⟨Cs, Bs, hCs, hBs, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip 0 2
  have hI_int := integrable_rpow_mul_exp_neg_quarter_sq (3 / 2 : ℝ)
  set I₀ : ℝ := ∫ v : ℝ, (1 + |v|) ^ (3 / 2 : ℝ) * Real.exp (-(v ^ 2 / 4))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun v ↦ by positivity
  set C : ℝ := (1 / (2 * Real.sqrt π)) * (2 * C₀) * (I₀ + 1)
  refine ⟨C, by positivity, fun N hN u ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (z ^ 2 / 4) * (N : ℂ) ^ z * riemannZeta (z + (u : ℂ) * I)
  set p : ℂ := 1 - (u : ℂ) * I
  set L : ℂ := Complex.exp (p ^ 2 / 4) * (N : ℂ) ^ p
  set E₁ : ℂ → ℂ := fun z ↦ (z - 1) * completedRiemannZeta₀ z - (z - 1) / z + 1
  set h_loc : ℂ → ℂ := fun w ↦
    Complex.exp (w ^ 2 / 4) * (N : ℂ) ^ w *
      (E₁ (w + (u : ℂ) * I) / Complex.Gammaℝ (w + (u : ℂ) * I))
  have hhp : h_loc p = L := by
    have hpu : p + (u : ℂ) * I = 1 := by simp [p]
    dsimp only [h_loc, L]; rw [hpu, Complex.Gammaℝ_one, div_one]; simp [E₁]
  have hE₁_eq : ∀ {z : ℂ}, z ≠ 0 → z ≠ 1 →
      E₁ z = (z - 1) * completedRiemannZeta z := fun {z} hz0 hz1 ↦ by
    dsimp only [E₁]; rw [completedRiemannZeta_eq]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    field_simp [hz0, h1z]; ring
  have hF_loc : ∀ {w : ℂ}, 0 < w.re → w ≠ p → F w = h_loc w / (w - p) :=
    fun {w} hw hwp ↦ by
    have hwu_pos : 0 < (w + (u : ℂ) * I).re := by simp [hw]
    have hwu0 : w + (u : ℂ) * I ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hwu_pos; linarith
    have hwu1 : w + (u : ℂ) * I ≠ 1 := fun h ↦ hwp (by linear_combination h)
    dsimp only [F, h_loc]
    rw [riemannZeta_def_of_ne_zero hwu0, hE₁_eq hwu0 hwu1,
      show w + (u : ℂ) * I - 1 = w - p by simp [p]; ring]
    field_simp [sub_ne_zero.mpr hwp, Complex.Gammaℝ_ne_zero_of_re_pos hwu_pos]
  have hh_diff : DifferentiableOn ℂ h_loc {w : ℂ | 0 < w.re} := fun w hw ↦ by
    have hw' : 0 < w.re := hw
    have hwu_pos : 0 < (w + (u : ℂ) * I).re := by simp [hw']
    have hwu0 : w + (u : ℂ) * I ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hwu_pos; linarith
    have hE₁_d : DifferentiableAt ℂ E₁ (w + (u : ℂ) * I) :=
      (((differentiableAt_id.sub_const 1).mul differentiable_completedZeta₀.differentiableAt).sub
        ((differentiableAt_id.sub_const 1).div differentiableAt_id hwu0)).add
        (differentiableAt_const 1)
    have hGR_d : DifferentiableAt ℂ Complex.Gammaℝ (w + (u : ℂ) * I) := by
      have hG : DifferentiableAt ℂ Complex.Gamma ((w + (u : ℂ) * I) / 2) :=
        Complex.differentiableAt_Gamma _ fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hcp : DifferentiableAt ℂ (fun z : ℂ ↦ (π : ℂ) ^ (-z / 2)) (w + (u : ℂ) * I) :=
        (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
      have hGc : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) (w + (u : ℂ) * I) :=
        hG.comp (w + (u : ℂ) * I) (differentiableAt_id.div_const 2)
      exact (hcp.mul hGc).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ Complex.Gammaℝ_def z)
    have hcomp_add : DifferentiableAt ℂ (fun z : ℂ ↦ z + (u : ℂ) * I) w :=
      differentiableAt_id.add_const _
    have h1 := Complex.differentiable_exp.differentiableAt.comp w
      ((differentiableAt_id.pow 2).div_const 4)
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) ^ z) w :=
      differentiableAt_id.const_cpow (Or.inl hNne)
    have hE₁c : DifferentiableAt ℂ (fun z : ℂ ↦ E₁ (z + (u : ℂ) * I)) w :=
      hE₁_d.comp w hcomp_add
    have hGRc : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ (z + (u : ℂ) * I)) w :=
      DifferentiableAt.comp (f := fun z : ℂ ↦ z + (u : ℂ) * I) (g := Complex.Gammaℝ)
        w hGR_d hcomp_add
    exact ((h1.mul h2).mul (hE₁c.div hGRc
      (Complex.Gammaℝ_ne_zero_of_re_pos hwu_pos))).differentiableWithinAt
  set R : ℂ → ℂ := fun w ↦ if w = p then dslope h_loc p p else F w - L * (w - p)⁻¹
  have hR_diff : Differentiable ℂ R := fun w ↦ by
    by_cases hwp : w = p
    · subst hwp
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : p ∈ {z : ℂ | 0 < z.re} := by simp [p]
      have hd := ((Complex.differentiableOn_dslope (hopen.mem_nhds hmem)).mpr
        hh_diff).differentiableAt (hopen.mem_nhds hmem)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with z hz
      by_cases hzp : z = p
      · subst hzp; simp [R]
      · dsimp only [R]; simp only [hzp, ↓reduceIte]
        rw [hF_loc hz hzp, dslope_of_ne _ hzp, slope_def_field, hhp]
        field_simp [sub_ne_zero.mpr hzp]
    · have hopen : IsOpen ({p}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      have hwu1 : w + (u : ℂ) * I ≠ 1 := fun h ↦ hwp (by linear_combination h)
      have hFd : DifferentiableAt ℂ F w := by
        have h1 := Complex.differentiable_exp.differentiableAt.comp w
          ((differentiableAt_id.pow 2).div_const 4)
        have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) ^ z) w :=
          differentiableAt_id.const_cpow (Or.inl hNne)
        have h3 := (differentiableAt_riemannZeta hwu1).comp w (differentiableAt_id.add_const _)
        exact (h1.mul h2).mul h3
      have hPd : DifferentiableAt ℂ (fun z : ℂ ↦ L * (z - p)⁻¹) w :=
        (differentiableAt_const L).mul ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hwp))
      refine (hFd.sub hPd).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hwp] with z hz
      have hzp : z ≠ p := hz
      dsimp only [R]; simp only [hzp, ↓reduceIte]; rfl
  have hrect_U : ∀ U : ℝ, |u| + 1 ≤ U →
      rectInt F 0 2 (-U) U = 2 * (π : ℂ) * I * L := fun U hU ↦ by
    have hpu1 : -U < p.im := by simp [p]; linarith [le_abs_self u]
    have hpu2 : p.im < U := by simp [p]; linarith [neg_abs_le u]
    have hp_re1 : (0 : ℝ) < p.re := by simp [p]
    have hp_re2 : p.re < 2 := by simp [p]
    set E := Set.uIcc (0 : ℝ) 2 ×ℂ {-U, U} ∪ {0, 2} ×ℂ Set.uIcc (-U) U
    have hoff : ∀ z ∈ E, z ≠ p := fun z hz hzp ↦ by
      subst hzp
      simp only [E, Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
    have hcongr : rectInt F 0 2 (-U) U = rectInt (fun z ↦ R z + L * (z - p)⁻¹) 0 2 (-U) U := by
      refine rectInt_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · have hne : (x : ℂ) + ((-U : ℝ) : ℂ) * I ≠ p :=
          hoff _ (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R]; simp only [hne, ↓reduceIte]; ring
      · have hne : (x : ℂ) + (U : ℂ) * I ≠ p :=
          hoff _ (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R]; simp only [hne, ↓reduceIte]; ring
      · have hne : ((2 : ℝ) : ℂ) + (y : ℂ) * I ≠ p :=
          hoff _ (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R]; simp only [hne, ↓reduceIte]; ring
      · have hne : ((0 : ℝ) : ℂ) + (y : ℂ) * I ≠ p :=
          hoff _ (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R]; simp only [hne, ↓reduceIte]; ring
    have hc_inv := continuousOn_rectEdges_inv_sub (p := p) (a := 0) (b := 2) (c := -U) (d := U)
      hp_re1.ne' hp_re2.ne hpu1.ne' hpu2.ne
    have hadd : rectInt (fun z ↦ R z + L * (z - p)⁻¹) 0 2 (-U) U =
        rectInt R 0 2 (-U) U + rectInt (fun z ↦ L * (z - p)⁻¹) 0 2 (-U) U :=
      rectInt_add_continuous hR_diff.continuous.continuousOn (continuousOn_const.mul hc_inv)
    rw [hcongr, hadd, rectInt_eq_zero_of_diff (by norm_num) (by linarith [abs_nonneg u])
      hR_diff.differentiableOn, zero_add, rectInt_const_mul,
      rectInt_inv_sub hp_re1 hp_re2 hpu1 hpu2]
    ring
  have hF_strip : ∀ x y : ℝ, 0 ≤ x → x ≤ 2 → |u| + 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs *
          ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) := fun x y hx_lo hx_hi hy ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have him : (w + (u : ℂ) * I).im = y + u := by simp [w]
    have him1 : 1 ≤ |(w + (u : ℂ) * I).im| := by
      rw [him]
      have := abs_add_le (y + u) (-u); rw [show y + u + -u = y by ring, abs_neg] at this; linarith
    have hζ_bd := hζ_strip (w + (u : ℂ) * I) (by simp [w, hx_lo]) (by simp [w, hx_hi]) him1
    have h1y : 1 + |(w + (u : ℂ) * I).im| ≤ (1 + |u|) * (1 + |y|) := by
      rw [him]; have := abs_add_le y u; nlinarith [abs_nonneg u, abs_nonneg y]
    have hexp : ‖Complex.exp (w ^ 2 / 4)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2 / 4)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre : (w ^ 2 / 4).re = (x ^ 2 - y ^ 2) / 4 := by
        simp [w, sq, Complex.mul_re]
      rw [hre]; nlinarith [sq_le_sq' (by linarith : -2 ≤ x) hx_hi]
    have hNw : ‖(N : ℂ) ^ w‖ ≤ (N : ℝ) ^ 2 := by
      rw [norm_nat_cpow_eq_rpow_re hN, show w.re = x by simp [w], ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) hx_hi
    dsimp only [F]; rw [norm_mul, norm_mul]
    calc ‖Complex.exp (w ^ 2 / 4)‖ * ‖(N : ℂ) ^ w‖ * ‖riemannZeta (w + (u : ℂ) * I)‖
        ≤ (Real.exp 1 * Real.exp (-(y ^ 2 / 4))) * (N : ℝ) ^ 2 *
            (Cs * ((1 + |u|) * (1 + |y|)) ^ Bs) :=
          mul_le_mul (mul_le_mul hexp hNw (norm_nonneg _) (by positivity))
            (hζ_bd.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) h1y hBs) hCs.le))
            (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs *
            ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hF_vert : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → x ≠ 1 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hx_lo hx_hi hx1 ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne1 : (x : ℂ) + (y : ℂ) * I + (u : ℂ) * I ≠ 1 := fun h ↦
          hx1 (by simpa using congrArg Complex.re h)
        have hc : ContinuousAt (fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I) y := by fun_prop
        have h1 : ContinuousAt
            (fun v : ℝ ↦ Complex.exp (((x : ℂ) + (v : ℂ) * I) ^ 2 / 4)) y := by
          fun_prop
        have h2 : ContinuousAt (fun v : ℝ ↦ (N : ℂ) ^ ((x : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hNne)).continuousAt
        have h3 : ContinuousAt
            (fun v : ℝ ↦ riemannZeta (((x : ℂ) + (v : ℂ) * I) + (u : ℂ) * I)) y :=
          ContinuousAt.comp (g := riemannZeta)
            (f := fun v : ℝ ↦ ((x : ℂ) + (v : ℂ) * I) + (u : ℂ) * I)
            (differentiableAt_riemannZeta hne1).continuousAt (hc.add continuousAt_const)
        exact (h1.mul h2).mul h3
    set R₀ : ℝ := |u| + 1
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ :=
      max (Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs) (Mc * Real.exp (R₀ ^ 2 / 4))
    refine ((integrable_rpow_mul_exp_neg_quarter_sq Bs).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : R₀ ≤ |y|
    · exact (hF_strip x y hx_lo hx_hi hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-R₀) R₀ := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ Bs := Real.one_le_rpow (by linarith [abs_nonneg y]) hBs
      have hexpR : Real.exp (-(R₀ ^ 2 / 4)) ≤ Real.exp (-(y ^ 2 / 4)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * Real.exp (R₀ ^ 2 / 4) * (1 * Real.exp (-(R₀ ^ 2 / 4))) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexpR (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_pos := hF_vert 2 (by norm_num) le_rfl (by norm_num)
  have hint_zero := hF_vert 0 le_rfl (by norm_num) (by norm_num)
  have hhoriz_zero : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦
          ∫ x : ℝ in (0 : ℝ)..2, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set Ch : ℝ := 2 * (Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs)
    set k : ℕ := ⌈Bs⌉₊
    have htail : Tendsto
        (fun U : ℝ ↦ Ch * ((k.factorial : ℝ) * Real.exp 3 * Real.exp (-(U ^ 2 / 8))))
        atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ Real.exp (-(U ^ 2 / 8))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))
      simpa using (hlim.const_mul ((k.factorial : ℝ) * Real.exp 3)).const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (|u| + 1)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hσU : |σ * U| = U := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [abs_nonneg u])]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2)
      (C := Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs *
        ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have h := hF_strip x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow : (1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4)) ≤
        (k.factorial : ℝ) * Real.exp 3 * Real.exp (-(U ^ 2 / 8)) := by
      have h1 : (1 + U) ^ Bs ≤ (1 + U) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u]) (Nat.le_ceil _)
      have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + U) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + U) (by linarith [abs_nonneg u]) k)).trans_eq
          (mul_comm _ _)
      calc (1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4))
          ≤ (k.factorial : ℝ) * Real.exp (1 + U) * Real.exp (-(U ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * Real.exp (1 + U + -(U ^ 2 / 4)) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * Real.exp (3 + -(U ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (U - 4)])) (by positivity)
        _ = (k.factorial : ℝ) * Real.exp 3 * Real.exp (-(U ^ 2 / 8)) := by
            rw [Real.exp_add, mul_assoc]
    refine hbd.trans ?_
    rw [show |(2 : ℝ) - 0| = 2 by norm_num,
      show Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs *
        ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4))) * 2 =
        Ch * ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4))) by dsimp only [Ch]; ring]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hlim_rect : Tendsto (fun U : ℝ ↦ rectInt F 0 2 (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto
        (fun U : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..2, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
      simpa [neg_one_mul] using hhoriz_zero (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..2, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by
      simpa [one_mul] using hhoriz_zero 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_zero tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [rectInt_def, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_zero,
      sub_zero, zero_add, id_eq] using ((hbot.sub htop).add hright).sub hleft
  have hEq := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (|u| + 1)] with _ hU
    exact (hrect_U _ hU).symm)) hlim_rect
  have hI_eq : ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I) =
      2 * (π : ℂ) * L + ∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -hEq
  have hGK_eq : gaussKernel N u = (Real.sqrt π : ℂ) * L +
      (1 / (2 * (Real.sqrt π : ℂ))) * ∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I) := by
    have hpos_eq : (∫ v : ℝ, Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
        (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        riemannZeta ((2 : ℂ) + ((u + v : ℝ) : ℂ) * I)) =
        ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I) := by
      congr 1; ext v; dsimp only [F]; congr 2; push_cast; ring
    rw [gaussKernel_eq_vertical_integral hN u, hpos_eq, hI_eq, mul_add]
    congr 1
    have hsp : (Real.sqrt π : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsp2 : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    rw [← hsp2]; field_simp [hsp]
  have hL_bd : ‖(Real.sqrt π : ℂ) * L‖ ≤ 3 * (N : ℝ) * Real.exp (-(u ^ 2 / 4)) := by
    have hp_re : (p ^ 2 / 4).re = 1 / 4 - u ^ 2 / 4 := by
      simp [p, sq, Complex.mul_re]; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul,
      Complex.norm_exp, hp_re, norm_nat_cpow_eq_rpow_re hN,
      show p.re = 1 by simp [p], Real.rpow_one, Real.exp_sub]
    have hsqrt_le : Real.sqrt π ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    have hexp_le : Real.exp (1 / 4) ≤ 3 / 2 := by
      have h := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      have h1 := (abs_sub_le_iff.mp h).1; norm_num at h1; linarith
    have hrew : Real.exp (1 / 4) / Real.exp (u ^ 2 / 4) =
        Real.exp (1 / 4) * Real.exp (-(u ^ 2 / 4)) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [hrew]
    have h3 : Real.sqrt π * Real.exp (1 / 4) ≤ 3 := by
      nlinarith [Real.sqrt_nonneg π, Real.exp_pos (1 / 4)]
    have hne : 0 ≤ Real.exp (-(u ^ 2 / 4)) * (N : ℝ) := by positivity
    calc Real.sqrt π * (Real.exp (1 / 4) * Real.exp (-(u ^ 2 / 4)) * (N : ℝ))
        = (Real.sqrt π * Real.exp (1 / 4)) * (Real.exp (-(u ^ 2 / 4)) * (N : ℝ)) := by ring
      _ ≤ 3 * (Real.exp (-(u ^ 2 / 4)) * (N : ℝ)) := mul_le_mul_of_nonneg_right h3 hne
      _ = 3 * (N : ℝ) * Real.exp (-(u ^ 2 / 4)) := by ring
  have hlog_u_pos : 1 / 2 ≤ Real.log (2 + |u|) := by
    have h1 : Real.log 2 ≤ Real.log (2 + |u|) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg u])
    linarith [Real.log_two_gt_d9]
  have hzero_bd : ‖(1 / (2 * (Real.sqrt π : ℂ))) *
      ∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      C * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
    rw [norm_mul, one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← one_div]
    have hnorm_int : ‖∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) * I₀ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ y : ℝ, ‖F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
            ((1 + |y|) ^ (3 / 2 : ℝ) * Real.exp (-(y ^ 2 / 4))) := fun y ↦ by
        have hre0 : ((((0 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2 / 4).re = -(y ^ 2 / 4) := by
          simp [sq, Complex.mul_re]; ring
        dsimp only [F]
        rw [norm_mul, norm_mul, Complex.norm_exp, hre0, norm_nat_cpow_eq_rpow_re hN,
          show (((0 : ℝ) : ℂ) + (y : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
        have hζy : ‖riemannZeta ((((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I)‖ ≤
            C₀ * (1 + |y + u|) ^ (1 / 2 : ℝ) * Real.log (2 + |y + u|) := by
          have heq : (((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I =
              ((y + u : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [heq]; exact hζ_im (y + u)
        have h1yu : (1 + |y + u|) ^ (1 / 2 : ℝ) ≤
            (1 + |u|) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity)
            (by have := abs_add_le y u; nlinarith [abs_nonneg u, abs_nonneg y]) (by norm_num)
        have hlogyu : Real.log (2 + |y + u|) ≤ 2 * Real.log (2 + |u|) * (1 + |y|) := by
          have hmul : 2 + |y + u| ≤ (2 + |u|) * (1 + |y|) := by
            have := abs_add_le y u; nlinarith [abs_nonneg u, abs_nonneg y]
          have h1 : Real.log (2 + |y + u|) ≤ Real.log ((2 + |u|) * (1 + |y|)) :=
            Real.log_le_log (by positivity) hmul
          rw [Real.log_mul (by positivity) (by positivity)] at h1
          have h2 : Real.log (1 + |y|) ≤ |y| := by
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y|); linarith
          nlinarith [abs_nonneg y]
        have hpow32 : (1 + |y|) ^ (1 / 2 : ℝ) * (1 + |y|) = (1 + |y|) ^ (3 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one]
        have hζy2 : ‖riemannZeta ((((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I)‖ ≤
            2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
              (1 + |y|) ^ (3 / 2 : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (2 + |y + u|) :=
            Real.log_nonneg (by linarith [abs_nonneg (y + u)])
          calc ‖riemannZeta ((((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I)‖
              ≤ C₀ * ((1 + |u|) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (1 / 2 : ℝ)) *
                  (2 * Real.log (2 + |u|) * (1 + |y|)) :=
                hζy.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1yu hC₀.le) hlogyu hlog_nn
                  (by positivity))
            _ = 2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
                  ((1 + |y|) ^ (1 / 2 : ℝ) * (1 + |y|)) := by ring
            _ = _ := by rw [hpow32]
        calc Real.exp (-(y ^ 2 / 4)) *
              ‖riemannZeta ((((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I)‖
            ≤ Real.exp (-(y ^ 2 / 4)) *
                (2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
                  (1 + |y|) ^ (3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hζy2 (Real.exp_pos _).le
          _ = _ := by ring
      calc ∫ y : ℝ, ‖F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖
          ≤ ∫ y : ℝ, 2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
              ((1 + |y|) ^ (3 / 2 : ℝ) * Real.exp (-(y ^ 2 / 4))) :=
            integral_mono hint_zero.norm (hI_int.const_mul _) hpt
        _ = 2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) * I₀ :=
            integral_const_mul _ _
    calc (1 / (2 * Real.sqrt π)) * ‖∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (1 / (2 * Real.sqrt π)) *
            (2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) * I₀) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ ≤ C * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
          dsimp only [C]
          have hpos : 0 ≤ (1 / (2 * Real.sqrt π)) * (2 * C₀) *
              (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
            have : 0 ≤ Real.log (2 + |u|) := by linarith
            positivity
          nlinarith
  rw [hGK_eq]
  exact (norm_add_le _ _).trans (add_le_add hL_bd hzero_bd)

private lemma sum_sep_exp_neg_quarter_sq_le {S : Finset ℝ}
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) (t₁ : ℝ) :
    ∑ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / 4)) ≤ 10 := by
  by_cases hS : S = ∅
  · subst hS; norm_num
  have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
  set A : ℝ := S.min' hne - 1
  set B : ℝ := S.max' hne + 1
  have hAB : A ≤ B := by
    have := Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne); linarith
  have hsub : ∀ τ ∈ S, A ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ B := fun τ hτ ↦
    ⟨by linarith [Finset.min'_le S τ hτ], by linarith [Finset.le_max' S τ hτ]⟩
  set w : ℝ → ℝ := fun x ↦ Real.exp (-((x - t₁) ^ 2 / 8))
  have hw_cont : Continuous w := by fun_prop
  have hw_int : Integrable w := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right t₁
    exact h.congr (Eventually.of_forall fun x ↦ by dsimp only [w]; congr 1; ring)
  have hpt : ∀ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / 4)) ≤
      Real.exp (1 / 16) * ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x := fun t₂ _ ↦ by
    have hmono : ∀ x ∈ Set.Icc (t₂ - 1 / 2) (t₂ + 1 / 2),
        Real.exp (-((t₁ - t₂) ^ 2 / 4)) ≤ Real.exp (1 / 16) * w x := fun x hx ↦ by
      dsimp only [w]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx2 : (x - t₂) ^ 2 ≤ 1 / 4 := by
        nlinarith [hx.1, hx.2]
      have hsq : (x - t₁) ^ 2 ≤ 2 * (t₁ - t₂) ^ 2 + 2 * (x - t₂) ^ 2 := by
        nlinarith [sq_nonneg ((x - t₂) + (t₁ - t₂))]
      linarith
    have hint := intervalIntegral.integral_mono_on (μ := volume) (a := t₂ - 1 / 2)
      (b := t₂ + 1 / 2) (by linarith)
      intervalIntegrable_const ((hw_cont.intervalIntegrable _ _).const_mul _) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (t₂ + 1 / 2) - (t₂ - 1 / 2) = 1 by ring, one_mul,
      intervalIntegral.integral_const_mul] at hint
    exact hint
  have hsum_int :
      ∑ t₂ ∈ S, ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x ≤ ∫ x : ℝ, w x := by
    have h1 := sum_integral_unit_intervals_le S hAB hsub (fun x hx y hy hne ↦ hsep x hx y hy hne)
      hw_cont (fun x ↦ (Real.exp_pos _).le)
    rw [intervalIntegral.integral_of_le hAB] at h1
    exact h1.trans
      (setIntegral_le_integral hw_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
  have hgauss : ∫ x : ℝ, w x = Real.sqrt (8 * π) := by
    have h1 : ∫ x : ℝ, w x = ∫ x : ℝ, Real.exp (-(1 / 8) * x ^ 2) := by
      have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun x : ℝ ↦ Real.exp (-(1 / 8) * x ^ 2)) t₁
      exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [w]; congr 1; ring)).trans htr
    rw [h1, integral_gaussian (1 / 8 : ℝ)]; congr 1; ring
  have hconst : Real.exp (1 / 16) * Real.sqrt (8 * π) ≤ 10 := by
    have hexp : Real.exp (1 / 16) ≤ 2 := by
      have h := Real.exp_bound (x := (1 / 16 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      have h1 := (abs_sub_le_iff.mp h).1; norm_num at h1; linarith
    have hsq : Real.sqrt (8 * π) ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    have hexp' : Real.exp (1 / 16) ≤ 5 / 4 := by
      have h := Real.exp_bound (x := (1 / 16 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      have h1 := (abs_sub_le_iff.mp h).1; norm_num at h1; linarith
    nlinarith [Real.sqrt_nonneg (8 * π), Real.exp_pos (1 / 16)]
  calc ∑ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / 4))
      ≤ ∑ t₂ ∈ S, Real.exp (1 / 16) * ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x :=
        Finset.sum_le_sum hpt
    _ = Real.exp (1 / 16) * ∑ t₂ ∈ S, ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (1 / 16) * ∫ x : ℝ, w x :=
        mul_le_mul_of_nonneg_left hsum_int (Real.exp_pos _).le
    _ = Real.exp (1 / 16) * Real.sqrt (8 * π) := by rw [hgauss]
    _ ≤ 10 := hconst

/-- **Huxley's large values theorem** for dyadic Dirichlet polynomials (general `L²`-energy form
with sharp logarithmic factor `(Real.log T) ^ 2`).
There exists an absolute constant `C > 0` such that for any `T ≥ 2`, `N ≥ 1`, `V > 0`,
coefficients `a : ℕ → ℂ`, and `1`-separated points `S ⊆ [-T, T]` where
`V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * n ^ (-t * I)‖`, we have
`|S| ≤ C * (Real.log T) ^ 2 * (G * N / V ^ 2 + G ^ 3 * N * T / V ^ 6)`
where `G = ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2`. -/
theorem exists_huxley_large_values_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
        2 ≤ T → 1 ≤ N → 0 < V →
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (∀ t ∈ S,
          V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖) →
        (S.card : ℝ) ≤
          C * (Real.log T) ^ 2 *
            ((∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) * (N : ℝ) / V ^ 2 +
             (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T / V ^ 6) := by
  obtain ⟨Ck, hCk, hGK⟩ := norm_gaussKernel_le
  set C₁ : ℝ := 60 * Real.exp 1
  set C₂ : ℝ := Real.exp 1 * Ck
  set C : ℝ := max (4 * C₁) (512 * C₁ * C₂ ^ 2)
  refine ⟨C, by positivity, fun T N a S V hT hN hV hST hsep hlarge ↦ ?_⟩
  set G : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith [Real.log_two_gt_d9]
  have hlogT_pos : 0 < Real.log T := by linarith
  by_cases hS0 : S = ∅
  · subst hS0; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨t_w, ht_w⟩ := Finset.ne_empty_iff_nonempty.mp hS0
  have hGN_ge : V ^ 2 ≤ G * (N : ℝ) := by
    have hD := hlarge t_w ht_w
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc N (2 * N))
      (fun n ↦ ‖a n‖) (fun _ ↦ (1 : ℝ))
    have hle : V ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ := by
      refine hD.trans ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_))
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      rw [norm_mul, norm_nat_cpow_eq_rpow_re hn1,
        show (-(t_w : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
    have hsq := pow_le_pow_left₀ hV.le hle 2
    have hcard : (Finset.Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
    calc V ^ 2 ≤ (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ * 1) ^ 2 := by simpa using hsq
      _ ≤ (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) *
            (∑ _n ∈ Finset.Ioc N (2 * N), (1 : ℝ) ^ 2) := hcs
      _ = G * (N : ℝ) := by simp [G, hcard]
  have hG_pos : 0 < G := by
    by_contra h; push Not at h
    have : G = 0 := le_antisymm h hG_nn
    rw [this, zero_mul] at hGN_ge; nlinarith
  have h1_le_GN : 1 ≤ G * (N : ℝ) / V ^ 2 := (one_le_div (sq_pos_of_pos hV)).mpr hGN_ge
  have hhalasz : ∀ (S₀ : Finset ℝ) (T₀ : ℝ), S₀ ⊆ S → 0 ≤ T₀ →
      (∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀, |t₁ - t₂| ≤ T₀) →
      (S₀.card : ℝ) ^ 2 * V ^ 2 ≤
        (30 * Real.exp 1) * G * (S₀.card : ℝ) * (N : ℝ) +
        C₂ * G * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀) := by
    intro S₀ T₀ hsub hT₀ hdiam
    set D : ℝ → ℂ := fun t ↦
      ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)
    set c : ℝ → ℂ := fun t ↦
      if D t = 0 then 0 else starRingEnd ℂ (D t) / (‖D t‖ : ℂ)
    have hc_norm : ∀ t, ‖c t‖ ≤ 1 := fun t ↦ by
      dsimp only [c]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hcD : ∀ t, c t * D t = (‖D t‖ : ℂ) := fun t ↦ by
      dsimp only [c]; split_ifs with h0
      · simp [h0]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
    have hVsum : (S₀.card : ℝ) * V ≤ ∑ n ∈ Finset.Ioc N (2 * N),
        ‖a n‖ * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ := by
      have h1 : (S₀.card : ℝ) * V ≤ ∑ t ∈ S₀, ‖D t‖ := by
        calc (S₀.card : ℝ) * V = ∑ _t ∈ S₀, V := by simp
          _ ≤ ∑ t ∈ S₀, ‖D t‖ := Finset.sum_le_sum fun t ht ↦ hlarge t (hsub ht)
      have h2 : ((∑ t ∈ S₀, ‖D t‖ : ℝ) : ℂ) =
          ∑ n ∈ Finset.Ioc N (2 * N),
            a n * ∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I) := by
        calc ((∑ t ∈ S₀, ‖D t‖ : ℝ) : ℂ)
            = ∑ t ∈ S₀, c t * D t := by
              push_cast; exact Finset.sum_congr rfl fun t _ ↦ (hcD t).symm
          _ = ∑ t ∈ S₀, ∑ n ∈ Finset.Ioc N (2 * N),
                a n * (c t * (n : ℂ) ^ (-(t : ℂ) * I)) :=
              Finset.sum_congr rfl fun t _ ↦ by
                dsimp only [D]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ n ∈ Finset.Ioc N (2 * N), ∑ t ∈ S₀,
                a n * (c t * (n : ℂ) ^ (-(t : ℂ) * I)) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have h3 : ∑ t ∈ S₀, ‖D t‖ ≤ ‖((∑ t ∈ S₀, ‖D t‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      refine h1.trans (h3.trans ?_)
      rw [h2]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc N (2 * N))
      (fun n ↦ ‖a n‖) (fun n ↦ ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖)
    have hstep1 : (S₀.card : ℝ) ^ 2 * V ^ 2 ≤
        G * ∑ n ∈ Finset.Ioc N (2 * N),
          ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hVsum 2
      rw [mul_pow] at hsq; exact hsq.trans hcs
    have hw_lo : ∀ n ∈ Finset.Ioc N (2 * N),
        Real.exp (-1) ≤ gaussWeight N n := fun n hn ↦ by
      have hn1 : N < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : n ≤ 2 * N := (Finset.mem_Ioc.mp hn).2
      have hn0 : n ≠ 0 := by omega
      dsimp only [gaussWeight]; simp only [hn0, ↓reduceIte]
      refine Real.exp_le_exp.mpr ?_
      have hdiv_ge : 1 ≤ (n : ℝ) / N := (one_le_div hNpos).mpr (Nat.cast_le.mpr hn1.le)
      have hdiv_le : (n : ℝ) / N ≤ 2 := (div_le_iff₀ hNpos).mpr (by exact_mod_cast hn2)
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) / N) := Real.log_nonneg hdiv_ge
      have hlog_le : Real.log ((n : ℝ) / N) ≤ 1 := by
        have := Real.log_le_log (by linarith) hdiv_le
        have h2e : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      nlinarith
    have hsum_w : Summable (fun n : ℕ ↦
        gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) := by
      refine ((summable_gaussWeight N hN).mul_right ((S₀.card : ℝ) ^ 2)).of_nonneg_of_le
        (fun n ↦ mul_nonneg (gaussWeight_nonneg N n) (sq_nonneg _)) (fun n ↦ ?_)
      refine mul_le_mul_of_nonneg_left ?_ (gaussWeight_nonneg N n)
      by_cases hn : n = 0
      · subst hn
        have htriv :
            ‖∑ t ∈ S₀, c t * ((0 : ℕ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤ S₀.card := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ t ∈ S₀, ‖c t * ((0 : ℕ) : ℂ) ^ (-(t : ℂ) * I)‖
              ≤ ∑ _t ∈ S₀, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
                rw [norm_mul]; by_cases ht0 : -(t : ℂ) * I = 0
                · rw [ht0, Complex.cpow_zero, norm_one, mul_one]; exact hc_norm t
                · rw [Nat.cast_zero, Complex.zero_cpow ht0, norm_zero, mul_zero]; norm_num
            _ = S₀.card := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) htriv 2
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hbd : ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ S₀.card := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ t ∈ S₀, ‖c t * (n : ℂ) ^ (-(t : ℂ) * I)‖
              ≤ ∑ _t ∈ S₀, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
                rw [norm_mul, norm_nat_cpow_eq_rpow_re hn1,
                  show (-(t : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]; exact hc_norm t
            _ = S₀.card := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hstep2 :
        ∑ n ∈ Finset.Ioc N (2 * N),
          ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        Real.exp 1 * ∑' n : ℕ,
          gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
      have h1 :
          ∑ n ∈ Finset.Ioc N (2 * N),
            ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
          Real.exp 1 * ∑ n ∈ Finset.Ioc N (2 * N),
            gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hlo := hw_lo n hn
        have hmul : 1 ≤ Real.exp 1 * gaussWeight N n := by
          calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ ≤ Real.exp 1 * gaussWeight N n := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) hmul
      exact h1.trans (mul_le_mul_of_nonneg_left
        (hsum_w.sum_le_tsum _ fun n _ ↦ mul_nonneg (gaussWeight_nonneg N n) (sq_nonneg _))
        (Real.exp_pos _).le)
    have hexpand : ((∑' n : ℕ, gaussWeight N n *
        ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀,
          c t₁ * starRingEnd ℂ (c t₂) * gaussKernel N (t₁ - t₂) := by
      rw [Complex.ofReal_tsum]
      have hsum_pair : ∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀,
          Summable (fun n : ℕ ↦ c t₁ * starRingEnd ℂ (c t₂) *
            ((gaussWeight N n : ℂ) * (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I))) :=
        fun t₁ _ t₂ _ ↦ by
          refine ((summable_gaussWeight N hN).mul_left
            (‖c t₁ * starRingEnd ℂ (c t₂)‖)).of_norm_bounded fun n ↦ ?_
          rw [norm_mul (c t₁ * starRingEnd ℂ (c t₂)), norm_mul (gaussWeight N n : ℂ),
            Complex.norm_real, Real.norm_of_nonneg (gaussWeight_nonneg N n)]
          by_cases hn : n = 0
          · simp [gaussWeight, hn]
          · rw [norm_nat_cpow_eq_rpow_re (Nat.pos_of_ne_zero hn),
              show (-((t₁ - t₂ : ℝ) : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
      have hterm_eq : ∀ n : ℕ,
          ((gaussWeight N n *
            ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
          ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀, c t₁ * starRingEnd ℂ (c t₂) *
            ((gaussWeight N n : ℂ) *
              (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) := fun n ↦ by
        by_cases hn : n = 0
        · simp [gaussWeight, hn]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
            map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
          have hconj_cpow : starRingEnd ℂ ((n : ℂ) ^ (-(t₂ : ℂ) * I)) =
              (n : ℂ) ^ ((t₂ : ℂ) * I) := by
            rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
              ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast n,
              ← Complex.ofReal_log hn_pos.le, Complex.conj_ofReal, map_mul, map_neg,
              Complex.conj_ofReal, Complex.conj_I]
            congr 1; ring
          rw [map_mul, hconj_cpow]
          have hpow : (n : ℂ) ^ (-(t₁ : ℂ) * I) * (n : ℂ) ^ ((t₂ : ℂ) * I) =
              (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
            rw [← Complex.cpow_add _ _ hn_ne]; congr 1; push_cast; ring
          calc (gaussWeight N n : ℂ) * (c t₁ * (n : ℂ) ^ (-(t₁ : ℂ) * I) *
                (starRingEnd ℂ (c t₂) * (n : ℂ) ^ ((t₂ : ℂ) * I)))
              = c t₁ * starRingEnd ℂ (c t₂) * ((gaussWeight N n : ℂ) *
                  ((n : ℂ) ^ (-(t₁ : ℂ) * I) * (n : ℂ) ^ ((t₂ : ℂ) * I))) := by ring
            _ = _ := by rw [hpow]
      simp_rw [hterm_eq]
      rw [Summable.tsum_finsetSum fun t₁ ht₁ ↦
        summable_sum fun t₂ ht₂ ↦ hsum_pair t₁ ht₁ t₂ ht₂]
      refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
      rw [Summable.tsum_finsetSum fun t₂ ht₂ ↦ hsum_pair t₁ ht₁ t₂ ht₂]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      dsimp only [gaussKernel]; rw [tsum_mul_left]
    have hstep3 :
        ∑' n : ℕ,
          gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        30 * (S₀.card : ℝ) * (N : ℝ) +
        Ck * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀) := by
      have hnn : 0 ≤ ∑' n : ℕ,
          gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 :=
        tsum_nonneg fun n ↦ mul_nonneg (gaussWeight_nonneg N n) (sq_nonneg _)
      calc ∑' n : ℕ,
            gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
          = ‖((∑' n : ℕ, gaussWeight N n *
              ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀,
              c t₁ * starRingEnd ℂ (c t₂) * gaussKernel N (t₁ - t₂)‖ := by
            rw [hexpand]
        _ ≤ ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀, ‖gaussKernel N (t₁ - t₂)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₁ _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₂ _ ↦ ?_))
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hcc : ‖c t₁‖ * ‖c t₂‖ ≤ 1 := by
              calc ‖c t₁‖ * ‖c t₂‖ ≤ 1 * 1 :=
                    mul_le_mul (hc_norm t₁) (hc_norm t₂) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact mul_le_of_le_one_left (norm_nonneg _) hcc
        _ ≤ ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀,
              (3 * (N : ℝ) * Real.exp (-((t₁ - t₂) ^ 2 / 4)) +
                Ck * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀)) := by
            refine Finset.sum_le_sum fun t₁ ht₁ ↦ Finset.sum_le_sum fun t₂ ht₂ ↦ ?_
            refine (hGK N hN (t₁ - t₂)).trans (add_le_add le_rfl ?_)
            have hd := hdiam t₁ ht₁ t₂ ht₂
            have hrp : (1 + |t₁ - t₂|) ^ (1 / 2 : ℝ) ≤ (1 + T₀) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
            have hlg : Real.log (2 + |t₁ - t₂|) ≤ Real.log (2 + T₀) :=
              Real.log_le_log (by positivity) (by linarith)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrp hCk.le) hlg
              (Real.log_nonneg (by linarith [abs_nonneg (t₁ - t₂)])) (by positivity)
        _ = 3 * (N : ℝ) *
              (∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀, Real.exp (-((t₁ - t₂) ^ 2 / 4))) +
              Ck * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ 3 * (N : ℝ) * ((S₀.card : ℝ) * 10) +
              Ck * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ))) le_rfl
            calc ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀, Real.exp (-((t₁ - t₂) ^ 2 / 4))
                ≤ ∑ _t₁ ∈ S₀, (10 : ℝ) := Finset.sum_le_sum fun t₁ _ ↦
                  sum_sep_exp_neg_quarter_sq_le
                    (fun x hx y hy hne ↦ hsep x (hsub hx) y (hsub hy) hne) t₁
              _ = (S₀.card : ℝ) * 10 := by simp
        _ = _ := by ring
    calc (S₀.card : ℝ) ^ 2 * V ^ 2
        ≤ G * (Real.exp 1 * (30 * (S₀.card : ℝ) * (N : ℝ) +
            Ck * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans
            (mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos _).le)) hG_nn)
      _ = _ := by dsimp only [C₂]; ring
  set T₀ : ℝ := V ^ 4 / (128 * C₂ ^ 2 * G ^ 2 * (Real.log T) ^ 2)
  have hT₀_pos : 0 < T₀ := by positivity
  have hC₂_ne : C₂ ≠ 0 := by positivity
  have hlog3T : Real.log (2 + 2 * T) ≤ 4 * Real.log T := by
    have hT2 : 4 ≤ T ^ 2 := by nlinarith
    have h1 : 2 + 2 * T ≤ T ^ 4 := by nlinarith [show T ^ 4 = (T ^ 2) ^ 2 by ring]
    have h2 : Real.log (2 + 2 * T) ≤ Real.log (T ^ 4) := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2; norm_num at h2; exact h2
  have hsub_card : ∀ (S₀ : Finset ℝ), S₀ ⊆ S →
      (∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀, |t₁ - t₂| ≤ min T₀ (2 * T)) →
      (S₀.card : ℝ) ≤ C₁ * (G * (N : ℝ) / V ^ 2) := fun S₀ hsub hdiam ↦ by
    by_cases hT₀1 : T₀ < 1
    · have hle1 : S₀.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp hgt
        have := hsep t₁ (hsub ht₁) t₂ (hsub ht₂) hne
        have := (hdiam t₁ ht₁ t₂ ht₂).trans (min_le_left _ _); linarith
      have hC1 : (1 : ℝ) ≤ C₁ := by
        dsimp only [C₁]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
      calc (S₀.card : ℝ) ≤ 1 := by exact_mod_cast hle1
        _ ≤ C₁ * (G * (N : ℝ) / V ^ 2) := by nlinarith
    · push Not at hT₀1
      have hbd := hhalasz S₀ (min T₀ (2 * T)) hsub (le_min hT₀_pos.le (by linarith)) hdiam
      have hpow_le : C₂ * G * (1 + min T₀ (2 * T)) ^ (1 / 2 : ℝ) *
          Real.log (2 + min T₀ (2 * T)) ≤ V ^ 2 / 2 := by
        have h1T0 : 1 + min T₀ (2 * T) ≤ 2 * T₀ := by linarith [min_le_left T₀ (2 * T)]
        have hlg : Real.log (2 + min T₀ (2 * T)) ≤ 4 * Real.log T :=
          (Real.log_le_log (by linarith [le_min hT₀_pos.le (by linarith : (0 : ℝ) ≤ 2 * T)])
            (by linarith [min_le_right T₀ (2 * T)])).trans hlog3T
        have hr1 : (1 + min T₀ (2 * T)) ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * T₀) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow (by positivity) h1T0 (by norm_num)
        have hsqrt_eq : Real.sqrt (2 * T₀) = V ^ 2 / (8 * C₂ * G * Real.log T) := by
          rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
          dsimp only [T₀]; field_simp [hC₂_ne, hG_pos.ne', hlogT_pos.ne']; ring
        have hval : C₂ * G * Real.sqrt (2 * T₀) * (4 * Real.log T) = V ^ 2 / 2 := by
          rw [hsqrt_eq]; field_simp [hC₂_ne, hG_pos.ne', hlogT_pos.ne']; ring
        have hmin_nn : 0 ≤ min T₀ (2 * T) := le_min hT₀_pos.le (by linarith)
        calc C₂ * G * (1 + min T₀ (2 * T)) ^ (1 / 2 : ℝ) * Real.log (2 + min T₀ (2 * T))
            ≤ C₂ * G * Real.sqrt (2 * T₀) * (4 * Real.log T) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by positivity)) hlg
                (Real.log_nonneg (by linarith)) (by positivity)
          _ = V ^ 2 / 2 := hval
      have hhalf : (S₀.card : ℝ) ^ 2 * (V ^ 2 / 2) ≤
          (30 * Real.exp 1) * G * (S₀.card : ℝ) * (N : ℝ) := by
        nlinarith [sq_nonneg (S₀.card : ℝ)]
      rcases eq_or_ne S₀.card 0 with h0 | hne
      · simp only [h0, Nat.cast_zero]; positivity
      · have hpos : (0 : ℝ) < S₀.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hV)]
        have hmul : (S₀.card : ℝ) * ((S₀.card : ℝ) * V ^ 2) ≤
            (S₀.card : ℝ) * (C₁ * (G * (N : ℝ))) := by
          dsimp only [C₁]; linarith
        exact le_of_mul_le_mul_left hmul hpos
  by_cases hbig : 2 * T ≤ T₀
  · have h1 := hsub_card S Subset.rfl fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [min_eq_right hbig]
      have := abs_sub t₁ t₂; linarith [hST t₁ ht₁, hST t₂ ht₂]
    have hlog2 : 1 ≤ 4 * (Real.log T) ^ 2 := by nlinarith
    calc (S.card : ℝ) ≤ C₁ * (G * (N : ℝ) / V ^ 2) := h1
      _ ≤ (4 * C₁) * (Real.log T) ^ 2 * (G * (N : ℝ) / V ^ 2) := by
          have hnn : 0 ≤ C₁ * (G * (N : ℝ) / V ^ 2) := by positivity
          nlinarith
      _ ≤ C * (Real.log T) ^ 2 * (G * (N : ℝ) / V ^ 2 + G ^ 3 * (N : ℝ) * T / V ^ 6) := by
          have hC1 : 4 * C₁ ≤ C := le_max_left _ _
          have h1' : (4 * C₁) * (Real.log T) ^ 2 ≤ C * (Real.log T) ^ 2 :=
            mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)
          have h2' : G * (N : ℝ) / V ^ 2 ≤
              G * (N : ℝ) / V ^ 2 + G ^ 3 * (N : ℝ) * T / V ^ 6 :=
            le_add_of_nonneg_right (by positivity)
          exact mul_le_mul h1' h2' (by positivity) (by positivity)
  · push Not at hbig
    set M : ℕ := ⌈2 * T / T₀⌉₊
    have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hM_le : (M : ℝ) ≤ 4 * T / T₀ := by
      have h1 : 1 ≤ 2 * T / T₀ := (one_le_div hT₀_pos).mpr hbig.le
      have h2 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * T / T₀)).le
      have h4 : 2 * T / T₀ + 2 * T / T₀ = 4 * T / T₀ := by ring
      linarith
    set Sj : ℕ → Finset ℝ := fun j ↦
      S.filter fun t ↦ -T + (j : ℝ) * T₀ ≤ t ∧ t ≤ -T + ((j : ℝ) + 1) * T₀
    have hcover : S ⊆ (Finset.range M).biUnion Sj := fun t ht ↦ by
      rw [Finset.mem_biUnion]
      have ht_lo : -T ≤ t := (abs_le.mp (hST t ht)).1
      have ht_hi : t ≤ T := (abs_le.mp (hST t ht)).2
      set j : ℕ := min (M - 1) ⌊(t + T) / T₀⌋₊
      refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩⟩
      · have hj_le : (j : ℝ) ≤ (t + T) / T₀ :=
          (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans
            (Nat.floor_le (div_nonneg (by linarith) hT₀_pos.le))
        have := (le_div_iff₀ hT₀_pos).mp hj_le; linarith
      · by_cases hlt : ⌊(t + T) / T₀⌋₊ ≤ M - 1
        · have hj_eq : j = ⌊(t + T) / T₀⌋₊ := min_eq_right hlt
          rw [hj_eq]
          have := (div_lt_iff₀ hT₀_pos).mp (Nat.lt_floor_add_one ((t + T) / T₀)); linarith
        · push Not at hlt
          have hj_eq : j = M - 1 := min_eq_left hlt.le
          rw [hj_eq, Nat.cast_sub hM_pos, Nat.cast_one, sub_add_cancel]
          have := (div_le_iff₀ hT₀_pos).mp (Nat.le_ceil (2 * T / T₀)); linarith
    have hcard_le : (S.card : ℝ) ≤ ∑ j ∈ Finset.range M, ((Sj j).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hsum_le : ∑ j ∈ Finset.range M, ((Sj j).card : ℝ) ≤
        (M : ℝ) * (C₁ * (G * (N : ℝ) / V ^ 2)) := by
      calc ∑ j ∈ Finset.range M, ((Sj j).card : ℝ)
          ≤ ∑ _j ∈ Finset.range M, (C₁ * (G * (N : ℝ) / V ^ 2)) :=
            Finset.sum_le_sum fun j _ ↦ hsub_card (Sj j) (Finset.filter_subset _ _)
              fun t₁ ht₁ t₂ ht₂ ↦ by
                rw [min_eq_left hbig.le]
                have h1 := (Finset.mem_filter.mp ht₁).2
                have h2 := (Finset.mem_filter.mp ht₂).2
                exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = _ := by simp
    calc (S.card : ℝ) ≤ (M : ℝ) * (C₁ * (G * (N : ℝ) / V ^ 2)) := hcard_le.trans hsum_le
      _ ≤ (4 * T / T₀) * (C₁ * (G * (N : ℝ) / V ^ 2)) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = (512 * C₁ * C₂ ^ 2) * (Real.log T) ^ 2 * (G ^ 3 * (N : ℝ) * T / V ^ 6) := by
          dsimp only [T₀]; field_simp [hV.ne', hC₂_ne, hG_pos.ne', hlogT_pos.ne']; ring
      _ ≤ C * (Real.log T) ^ 2 * (G * (N : ℝ) / V ^ 2 + G ^ 3 * (N : ℝ) * T / V ^ 6) := by
          have hC2 : 512 * C₁ * C₂ ^ 2 ≤ C := le_max_right _ _
          have h1' : (512 * C₁ * C₂ ^ 2) * (Real.log T) ^ 2 ≤ C * (Real.log T) ^ 2 :=
            mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
          have h2' : G ^ 3 * (N : ℝ) * T / V ^ 6 ≤
              G * (N : ℝ) / V ^ 2 + G ^ 3 * (N : ℝ) * T / V ^ 6 :=
            le_add_of_nonneg_left (by positivity)
          exact mul_le_mul h1' h2' (by positivity) (by positivity)

/-- Specialization of `exists_huxley_large_values_le` to unit-bounded coefficients
`‖a n‖ ≤ 1`. -/
theorem exists_huxley_large_values_unit_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
        2 ≤ T → 1 ≤ N → 0 < V →
        (∀ n, ‖a n‖ ≤ 1) →
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (∀ t ∈ S,
          V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖) →
        (S.card : ℝ) ≤
          C * (Real.log T) ^ 2 * ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ 4 * T / V ^ 6) := by
  obtain ⟨C, hC, h⟩ := exists_huxley_large_values_le
  refine ⟨C, hC, fun T N a S V hT hN hV ha hST hsep hlarge ↦ ?_⟩
  have hG : ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 ≤ (N : ℝ) := by
    have hcard : (Finset.Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
    calc ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Ioc N (2 * N), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by nlinarith [ha n, norm_nonneg (a n)]
      _ = (N : ℝ) := by simp [hcard]
  have hG_nn : 0 ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (h T N a S V hT hN hV hST hsep hlarge).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg V)
    have h2 : (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := sq _
    rw [h2]; exact mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg N)
  · have hG3 : (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 ≤ (N : ℝ) ^ 3 :=
      pow_le_pow_left₀ hG_nn hG 3
    have h4 : (N : ℝ) ^ 3 * (N : ℝ) = (N : ℝ) ^ 4 := by ring
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← h4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG3 (Nat.cast_nonneg N))
      (by linarith)

/-- Specialization of `exists_huxley_large_values_le` to critical-line normalized Dirichlet
polynomials `∑ n ∈ Ioc N (2 * N), a n * n ^ (-1/2 - t * I)` with `‖a n‖ ≤ 1`. -/
theorem exists_huxley_large_values_half_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
        2 ≤ T → 1 ≤ N → 0 < V →
        (∀ n, ‖a n‖ ≤ 1) →
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (∀ t ∈ S, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N),
            a n * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)‖) →
        (S.card : ℝ) ≤
          C * (Real.log T) ^ 2 * ((N : ℝ) / V ^ 2 + (N : ℝ) * T / V ^ 6) := by
  obtain ⟨C, hC, h⟩ := exists_huxley_large_values_le
  refine ⟨C, hC, fun T N a S V hT hN hV ha hST hsep hlarge ↦ ?_⟩
  set b : ℕ → ℂ := fun n ↦ a n * (n : ℂ) ^ (-(1 / 2 : ℂ))
  have hlarge' : ∀ t ∈ S,
      V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ (-(t : ℂ) * I)‖ :=
    fun t ht ↦ by
      refine (hlarge t ht).trans_eq (congrArg norm (Finset.sum_congr rfl fun n hn ↦ ?_))
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [b]; rw [mul_assoc, ← Complex.cpow_add _ _ hne]; congr 2; ring
  have hG : ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2 ≤ 1 := by
    have hcard : (Finset.Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Ioc N (2 * N), (1 / (N : ℝ)) := Finset.sum_le_sum fun n hn ↦ by
          have hn1 : N < n := (Finset.mem_Ioc.mp hn).1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          dsimp only [b]
          rw [norm_mul, norm_nat_cpow_eq_rpow_re (by omega),
            show (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) by norm_num, mul_pow,
            ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
            show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
          have h1 : ‖a n‖ ^ 2 ≤ 1 := by nlinarith [ha n, norm_nonneg (a n)]
          have h2 : (n : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hNpos (Nat.cast_le.mpr hn1.le)
          rw [one_div]; nlinarith [inv_nonneg.mpr hn_pos.le]
      _ = (N : ℝ) * (1 / (N : ℝ)) := by simp [hcard]
      _ = 1 := mul_one_div_cancel hNpos.ne'
  have hG_nn : 0 ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (h T N b S V hT hN hV hST hsep hlarge').trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg V)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · have hG3 : (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hG_nn hG 3
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (by linarith : (0 : ℝ) ≤ T)]

/-- `T ^ ε` corollary of `exists_huxley_large_values_le`. -/
theorem exists_huxley_large_values_rpow_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
        2 ≤ T → 1 ≤ N → 0 < V →
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (∀ t ∈ S,
          V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖) →
        (S.card : ℝ) ≤
          C * T ^ ε *
            ((∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) * (N : ℝ) / V ^ 2 +
             (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T / V ^ 6) := by
  intro ε hε
  obtain ⟨C₀, hC₀, h⟩ := exists_huxley_large_values_le
  refine ⟨C₀ * (2 / ε) ^ 2, by positivity, fun T N a S V hT hN hV hST hsep hlarge ↦ ?_⟩
  have hlog : Real.log T ≤ (2 / ε) * T ^ (ε / 2) := by
    have h1 : (ε / 2) * Real.log T ≤ Real.exp ((ε / 2) * Real.log T) :=
      le_trans (by linarith) (Real.add_one_le_exp ((ε / 2) * Real.log T))
    have h2 : Real.exp ((ε / 2) * Real.log T) = T ^ (ε / 2) := by
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < T), mul_comm]
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / ε)
    have hcancel : (2 / ε) * ((ε / 2) * Real.log T) = Real.log T := by field_simp [hε.ne']
    linarith
  have hlog2 : (Real.log T) ^ 2 ≤ (2 / ε) ^ 2 * T ^ ε := by
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul (by linarith),
      show (ε / 2) * (2 : ℕ) = ε by norm_num] at hsq
    exact hsq
  refine (h T N a S V hT hN hV hST hsep hlarge).trans ?_
  have hnn : 0 ≤ (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) * (N : ℝ) / V ^ 2 +
      (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T / V ^ 6 := by
    have hG_nn : 0 ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  calc C₀ * (Real.log T) ^ 2 * _
      ≤ C₀ * ((2 / ε) ^ 2 * T ^ ε) * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2 hC₀.le) hnn
    _ = C₀ * (2 / ε) ^ 2 * T ^ ε * _ := by ring

end RiemannZeta
