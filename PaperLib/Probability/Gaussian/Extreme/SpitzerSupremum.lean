module

public import PaperLib.Probability.LevyProcess.BallotSpitzer
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import PaperLib.Probability.RandomWalk.SpitzerSurvival.Laplace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Riemann Zeta at `1/2`, Abel Regularization, and All-Time Walk Supremum MGF

Develops the Euler–Maclaurin series and Abel regularization of $\zeta(1 / 2)$ together with
monotone Abel Tauberian lemmas and Spitzer's all-time supremum Laplace and MGF identities for
i.i.d. real-valued random walks.

## Main declarations

- `ProbabilityTheory.siegmundZetaConst`, `ProbabilityTheory.riemannZeta_half_im_eq_zero`,
  `ProbabilityTheory.riemannZeta_half_re_neg`, `ProbabilityTheory.siegmundZetaConst_pos`,
  `ProbabilityTheory.summable_rpow_neg_half_sub_two_mul_sqrt_sub`,
  `ProbabilityTheory.riemannZeta_half_re_eq_tsum`,
  `ProbabilityTheory.tendsto_tsum_exp_mul_rpow_neg_half_sub_sqrt_pi_div`: Siegmund's constant
  $-\mathrm{Re}\,\zeta(1 / 2) / \sqrt{\pi} > 0$, Euler–Maclaurin series, and Abel regularization.
- `ProbabilityTheory.walkAllTimeMax`, `ProbabilityTheory.tendsto_of_monotone_of_tendsto_abel`,
  `ProbabilityTheory.tendsto_of_antitone_of_tendsto_abel`,
  `ProbabilityTheory.integral_exp_neg_walkAllTimeMax_eq_exp`,
  `ProbabilityTheory.ae_bddAbove_walkMax_of_mgf_lt_one`,
  `ProbabilityTheory.integrable_exp_mul_walkAllTimeMax_of_mgf_lt_one`,
  `ProbabilityTheory.integral_exp_mul_walkAllTimeMax_eq_exp`: monotone Abel Tauberian lemmas and
  all-time random-walk supremum Spitzer identities.

## References

* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set PaperLib.DirichletEta PaperLib.Probability
open scoped ENNReal MeasureTheory NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Riemann zeta at `1 / 2` and Siegmund's constant -/

section ZetaHalf

/-- Siegmund's Gaussian random-walk overshoot constant $-\mathrm{Re}\,\zeta(1 / 2) / \sqrt{\pi}$. -/
noncomputable def siegmundZetaConst : ℝ := -(riemannZeta (1 / 2)).re / √Real.pi

/-- Definitional expansion of `ProbabilityTheory.siegmundZetaConst`. -/
theorem siegmundZetaConst_def : siegmundZetaConst = -(riemannZeta (1 / 2)).re / √Real.pi := rfl

private lemma one_sub_two_cpow_half :
    1 - (2 : ℂ) ^ (1 - (1 / 2 : ℂ)) = ((1 - √2 : ℝ) : ℂ) := by
  have hsub : (1 : ℂ) - (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, ← Complex.ofReal_ofNat, ← Complex.ofReal_cpow zero_le_two, ← Real.sqrt_eq_rpow]
  push_cast; rfl

private lemma one_sub_sqrt_two_neg : 1 - √2 < 0 := by
  linarith [show (1 : ℝ) < √2 by rw [Real.lt_sqrt zero_le_one]; norm_num]

private lemma dirichletEta_half_eq :
    dirichletEta ((1 / 2 : ℝ) : ℂ) = ((1 - √2 : ℝ) : ℂ) * riemannZeta (1 / 2) := by
  have hcast : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [dirichletEta_eq_of_ne_one (by rw [hcast]; norm_num), hcast, one_sub_two_cpow_half]

/-- The Riemann zeta value $\zeta(1 / 2)$ has zero imaginary part. -/
theorem riemannZeta_half_im_eq_zero : (riemannZeta (1 / 2)).im = 0 := by
  have him := congrArg Complex.im dirichletEta_half_eq
  rw [dirichletEta_ofReal_im, Complex.im_ofReal_mul] at him
  exact (mul_eq_zero.mp him.symm).resolve_left one_sub_sqrt_two_neg.ne

/-- The real part of $\zeta(1 / 2)$ is strictly negative. -/
theorem riemannZeta_half_re_neg : (riemannZeta (1 / 2)).re < 0 := by
  have hpos := dirichletEta_ofReal_re_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hre := congrArg Complex.re dirichletEta_half_eq
  rw [Complex.re_ofReal_mul] at hre; nlinarith [one_sub_sqrt_two_neg]

/-- Siegmund's constant $-\mathrm{Re}\,\zeta(1 / 2) / \sqrt{\pi}$ is strictly positive. -/
theorem siegmundZetaConst_pos : 0 < siegmundZetaConst :=
  div_pos (neg_pos.mpr riemannZeta_half_re_neg) (Real.sqrt_pos.mpr Real.pi_pos)

private noncomputable def zetaHalfTerm (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - 2 * (√((n : ℝ) + 1) - √(n : ℝ))

private lemma rpow_neg_half_eq_one_div_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = 1 / √x := by rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow, one_div]

private lemma zetaHalfTerm_eq_neg_div (n : ℕ) :
    zetaHalfTerm n = -1 / (√((n : ℝ) + 1) * (√((n : ℝ) + 1) + √(n : ℝ)) ^ 2) := by
  dsimp only [zetaHalfTerm]; set u : ℝ := √(n : ℝ); set v : ℝ := √((n : ℝ) + 1)
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hvu : 0 < v + u := add_pos_of_pos_of_nonneg hv (Real.sqrt_nonneg _)
  have hsub : v - u = 1 / (v + u) := by
    rw [eq_div_iff hvu.ne']
    linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1) -
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  rw [rpow_neg_half_eq_one_div_sqrt (by positivity), hsub,
    show 1 / v - 2 * (1 / (v + u)) = -(v - u) / (v * (v + u)) by field_simp [hv.ne', hvu.ne']; ring,
    hsub]
  field_simp [hv.ne', hvu.ne']

/-- Absolute summability of the Euler–Maclaurin series for $\mathrm{Re}\,\zeta(1 / 2)$. -/
theorem summable_rpow_neg_half_sub_two_mul_sqrt_sub :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - 2 * (√((n : ℝ) + 1) - √(n : ℝ))) := by
  have hmaj : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))).congr fun _ ↦ by
        push_cast; rfl
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  change ‖zetaHalfTerm n‖ ≤ 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)
  rw [zetaHalfTerm_eq_neg_div, norm_div, norm_neg, norm_one]
  set u : ℝ := √(n : ℝ); set v : ℝ := √((n : ℝ) + 1)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (by positivity), show ((n : ℝ) + 1) ^ (3 / 2 : ℝ) = v ^ 3 by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul (by positivity),
      ← Real.sqrt_eq_rpow, Real.rpow_ofNat]]
  exact one_div_le_one_div_of_le (by positivity)
    ((by ring : v ^ 3 = v * v ^ 2).trans_le (mul_le_mul_of_nonneg_left (by nlinarith) hv_pos.le))

private lemma sum_range_zetaHalfTerm (N : ℕ) :
    ∑ n ∈ Finset.range N, zetaHalfTerm n =
      (∑ n ∈ Finset.range N, 1 / √((n : ℝ) + 1)) - 2 * √(N : ℝ) := by
  dsimp only [zetaHalfTerm]
  simp_rw [rpow_neg_half_eq_one_div_sqrt (by positivity : (0 : ℝ) ≤ (_ : ℕ) + 1)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simpa [Nat.cast_add, Nat.cast_one] using
    congrArg (fun x ↦ (∑ n ∈ Finset.range N, 1 / √((n : ℝ) + 1)) - 2 * x)
      (Finset.sum_range_sub (fun n : ℕ ↦ √(n : ℝ)) N)

private lemma sum_range_two_mul_one_div_sqrt (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), 1 / √((n : ℝ) + 1) =
      ∑ k ∈ Finset.range N, (1 / √(2 * (k : ℝ) + 1) + 1 / √(2 * (k : ℝ) + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast; ring_nf

private lemma re_dirichletEtaPairTerm_half (k : ℕ) :
    (dirichletEtaPairTerm (1 / 2 : ℂ) k).re =
      1 / √(2 * (k : ℝ) + 1) - 1 / √(2 * (k : ℝ) + 2) := by
  have hcpow : ∀ x : ℝ, 0 ≤ x → (1 / (x : ℂ) ^ (1 / 2 : ℂ)).re = 1 / √x := fun x hx ↦ by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hx,
      ← Real.sqrt_eq_rpow, show (1 : ℂ) / ((√x : ℝ) : ℂ) = ((1 / √x : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [dirichletEtaPairTerm_def, Complex.sub_re,
    show (2 * (k : ℂ) + 1 : ℂ) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    show (2 * (k : ℂ) + 2 : ℂ) = ((2 * (k : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
    hcpow _ (by positivity), hcpow _ (by positivity)]

/-- **Euler–Maclaurin series for $\zeta(1 / 2)$**:
$\mathrm{Re}\,\zeta(1 / 2) =
\sum_{n=0}^\infty \bigl((n + 1)^{-1/2} - 2(\sqrt{n + 1} - \sqrt{n})\bigr)$. -/
theorem riemannZeta_half_re_eq_tsum :
    (riemannZeta (1 / 2)).re =
      ∑' n : ℕ, (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - 2 * (√((n : ℝ) + 1) - √(n : ℝ))) := by
  change (riemannZeta (1 / 2)).re = ∑' n : ℕ, zetaHalfTerm n
  have hsum_a : Summable zetaHalfTerm := summable_rpow_neg_half_sub_two_mul_sqrt_sub
  have hpair_eq : ∀ N : ℕ, (∑ n ∈ Finset.range (2 * N), zetaHalfTerm n) -
      √2 * (∑ n ∈ Finset.range N, zetaHalfTerm n) =
        ∑ k ∈ Finset.range N, (dirichletEtaPairTerm (1 / 2 : ℂ) k).re := fun N ↦ by
    rw [sum_range_zetaHalfTerm (2 * N), sum_range_zetaHalfTerm N, sum_range_two_mul_one_div_sqrt N,
      show √((2 * N : ℕ) : ℝ) = √2 * √(N : ℝ) by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul zero_le_two]]
    have hsub_sum :
        (∑ k ∈ Finset.range N, (1 / √(2 * (k : ℝ) + 1) + 1 / √(2 * (k : ℝ) + 2))) -
          √2 * (∑ k ∈ Finset.range N, 1 / √((k : ℝ) + 1)) =
        ∑ k ∈ Finset.range N, (dirichletEtaPairTerm (1 / 2 : ℂ) k).re := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [re_dirichletEtaPairTerm_half, show √2 * (1 / √((k : ℝ) + 1)) = 2 / √(2 * (k : ℝ) + 2) by
        rw [show 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) by ring, Real.sqrt_mul zero_le_two]
        field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < k + 1)).ne',
          (Real.sqrt_pos.mpr two_pos).ne']
        exact Real.sq_sqrt zero_le_two]; ring
    linarith [hsub_sum]
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N two_pos) tendsto_id
  have htL : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range (2 * N), zetaHalfTerm n) -
      √2 * (∑ n ∈ Finset.range N, zetaHalfTerm n)) atTop
      (𝓝 ((1 - √2) * ∑' n : ℕ, zetaHalfTerm n)) := by
    simpa [sub_mul, one_mul] using (hsum_a.hasSum.tendsto_sum_nat.comp h2N).sub
      (hsum_a.hasSum.tendsto_sum_nat.const_mul √2)
  have hsum_eta : Summable (dirichletEtaPairTerm (1 / 2 : ℂ)) :=
    summable_dirichletEtaPairTerm (by norm_num : 0 < (1 / 2 : ℂ).re)
  have htR : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (dirichletEtaPairTerm (1 / 2 : ℂ) k).re)
      atTop (𝓝 ((1 - √2) * (riemannZeta (1 / 2)).re)) := by
    have htsum := Complex.reCLM.map_tsum hsum_eta
    change (∑' k : ℕ, dirichletEtaPairTerm (1 / 2 : ℂ) k).re =
      ∑' k : ℕ, (dirichletEtaPairTerm (1 / 2 : ℂ) k).re at htsum
    rw [tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta
      (by norm_num : 0 < (1 / 2 : ℂ).re) (by norm_num : (1 / 2 : ℂ) ≠ 1),
      one_sub_two_cpow_half, Complex.re_ofReal_mul] at htsum
    rw [htsum]; exact (Complex.reCLM.summable hsum_eta).hasSum.tendsto_sum_nat
  exact (mul_left_cancel₀ one_sub_sqrt_two_neg.ne
    (tendsto_nhds_unique htL (htR.congr fun N ↦ (hpair_eq N).symm))).symm

private lemma integral_exp_neg_mul_rpow_neg_half {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ)) = √(Real.pi / δ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) one_half_pos hδ
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ)) =
      ∫ x in Ioi (0 : ℝ), x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(δ * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, neg_mul, mul_comm]
  rw [hcongr, h, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity), one_div_mul_eq_div]

private lemma integrableOn_exp_neg_mul_rpow_neg_half {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) one_half_pos hδ).congr_fun
    (fun _ _ ↦ by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, neg_mul, mul_comm])
    measurableSet_Ioi

private lemma hasSum_intervalIntegral_of_nonneg {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Ioi 0)) :
    HasSum (fun n : ℕ ↦ ∫ x in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), f x)
      (∫ x in Ioi (0 : ℝ), f x) := by
  have hterm_nn : ∀ n : ℕ, 0 ≤ ∫ x in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), f x := fun n ↦ by
    rw [intervalIntegral.integral_of_le (by nlinarith)]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      hf_nn x (lt_of_le_of_lt (by positivity) hx.1)
  have hint_ivl : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b :=
    fun a b ha hab ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf_int.mono_set fun x hx ↦ lt_of_le_of_lt ha hx.1)
  have hsum_adj : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ∫ x in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), f x) =
        ∫ x in (0 : ℝ)..((N : ℝ) * δ), f x := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one,
        intervalIntegral.integral_add_adjacent_intervals
          (hint_ivl 0 ((N : ℝ) * δ) le_rfl (by positivity))
          (hint_ivl ((N : ℝ) * δ) (((N : ℝ) + 1) * δ) (by positivity) (by nlinarith))]
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nn]; simp_rw [hsum_adj]
  exact intervalIntegral_tendsto_integral_Ioi 0 hf_int
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)

private lemma intervalIntegral_rpow_neg_half (n : ℕ) :
    ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ (-(1 / 2 : ℝ)) = 2 * (√((n : ℝ) + 1) - √(n : ℝ)) := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

/-- **Abel regularization of $\zeta(1 / 2)$**: as $\delta \to 0^+$,
$\sum_{n=0}^\infty e^{-(n + 1)\delta}(n + 1)^{-1/2} - \sqrt{\pi / \delta} \to
\mathrm{Re}\,\zeta(1 / 2)$. -/
theorem tendsto_tsum_exp_mul_rpow_neg_half_sub_sqrt_pi_div :
    Tendsto
      (fun δ : ℝ ↦
        (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * δ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) -
          √(Real.pi / δ))
      (𝓝[>] 0) (𝓝 (riemannZeta (1 / 2)).re) := by
  have hsum_a : Summable zetaHalfTerm := summable_rpow_neg_half_sub_two_mul_sqrt_sub
  have ht_main : Tendsto
      (fun δ : ℝ ↦ ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * δ) * zetaHalfTerm n)
      (𝓝[>] 0) (𝓝 (∑' n : ℕ, zetaHalfTerm n)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_a.norm (fun n ↦ ?_) ?_
    · have hc : Continuous (fun δ : ℝ ↦ Real.exp (-((n : ℝ) + 1) * δ) * zetaHalfTerm n) := by
        fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) n
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  let rem (δ : ℝ) (n : ℕ) : ℝ := ∫ x in (n : ℝ)..((n : ℝ) + 1),
    (Real.exp (-δ * x) - Real.exp (-((n : ℝ) + 1) * δ)) * x ^ (-(1 / 2 : ℝ))
  have hrem_nn : ∀ {δ : ℝ}, 0 < δ → ∀ n : ℕ, 0 ≤ rem δ n := fun hδ n ↦ by
    dsimp only [rem]; rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦ mul_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hx.2])))
      (Real.rpow_nonneg (lt_of_le_of_lt (Nat.cast_nonneg n) hx.1).le _)
  have hI_hs : ∀ {δ : ℝ}, 0 < δ → HasSum
      (fun n : ℕ ↦ ∫ x in (n : ℝ)..((n : ℝ) + 1), Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ)))
      √(Real.pi / δ) := fun hδ ↦ by
    simpa only [mul_one, integral_exp_neg_mul_rpow_neg_half hδ] using
      hasSum_intervalIntegral_of_nonneg one_pos
        (fun x hx ↦ mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hx.le _))
        (integrableOn_exp_neg_mul_rpow_neg_half hδ)
  have ht_rem : Tendsto (fun δ : ℝ ↦ ∑' n : ℕ, rem δ n) (𝓝[>] 0) (𝓝 0) := by
    have hmaj : Tendsto (fun δ : ℝ ↦ √(Real.pi * δ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦ √(Real.pi * δ)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using tsum_nonneg (hrem_nn hδ)
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hf_hs := hI_hs hδ
      have hrem_le : ∀ n : ℕ, rem δ n ≤
          δ * ∫ x in (n : ℝ)..((n : ℝ) + 1), Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ)) := fun n ↦ by
        dsimp only [rem]
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        have hf_ioc := (integrableOn_exp_neg_mul_rpow_neg_half hδ).mono_set
          fun x (hx : x ∈ Ioc (n : ℝ) ((n : ℝ) + 1)) ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hx.1
        have hrpow_ioc : IntegrableOn (fun x : ℝ ↦
            Real.exp (-((n : ℝ) + 1) * δ) * x ^ (-(1 / 2 : ℝ))) (Ioc (n : ℝ) ((n : ℝ) + 1)) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
        refine setIntegral_mono_on
          ((hf_ioc.sub hrpow_ioc).congr_fun (fun x _ ↦ by dsimp; ring) measurableSet_Ioc)
          (hf_ioc.const_mul δ) measurableSet_Ioc fun x hx ↦ ?_
        have hx_pos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg n) hx.1
        set u : ℝ := δ * ((n : ℝ) + 1 - x)
        have h1u : 1 - Real.exp (-u) ≤ δ := by
          linarith [Real.add_one_le_exp (-u), show u ≤ δ by dsimp [u]; nlinarith [hx.1]]
        rw [show Real.exp (-δ * x) - Real.exp (-((n : ℝ) + 1) * δ) =
              Real.exp (-δ * x) * (1 - Real.exp (-u)) by
              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; dsimp [u]; ring,
            show δ * (Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ))) =
              Real.exp (-δ * x) * δ * x ^ (-(1 / 2 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1u (Real.exp_nonneg _)) (Real.rpow_nonneg hx_pos.le _)
      calc ∑' n : ℕ, rem δ n
          ≤ ∑' n : ℕ, δ * ∫ x in (n : ℝ)..((n : ℝ) + 1),
              Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ)) :=
            (Summable.of_nonneg_of_le (hrem_nn hδ) hrem_le (hf_hs.summable.mul_left δ)).tsum_le_tsum
              hrem_le (hf_hs.summable.mul_left δ)
        _ = δ * √(Real.pi / δ) := by rw [tsum_mul_left, hf_hs.tsum_eq]
        _ = √(Real.pi * δ) := by
            rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
            field_simp [(Real.sqrt_pos.mpr hδ).ne']; linarith [Real.sq_sqrt hδ.le]
  rw [riemannZeta_half_re_eq_tsum]
  have hsub := ht_main.sub ht_rem; rw [sub_zero] at hsub; refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hf_hs := hI_hs hδ
  have hg_sum : Summable (fun n : ℕ ↦
      Real.exp (-((n : ℝ) + 1) * δ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg (by positivity) _)) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))).mul_left (Real.exp (-δ)))
    rw [show Real.exp (-((n : ℝ) + 1) * δ) = Real.exp (-δ) * (Real.exp (-δ)) ^ n by
      rw [← exp_natCast_mul, ← Real.exp_add]; congr 1; ring]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by norm_num))
  have hza_sum : Summable (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) * δ) * zetaHalfTerm n) :=
    Summable.of_norm_bounded hsum_a.norm fun n ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  have hpt : ∀ n : ℕ, Real.exp (-((n : ℝ) + 1) * δ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) -
      (∫ x in (n : ℝ)..((n : ℝ) + 1), Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ))) =
        Real.exp (-((n : ℝ) + 1) * δ) * zetaHalfTerm n - rem δ n := fun n ↦ by
    have hrpow_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume
        (n : ℝ) ((n : ℝ) + 1) := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hf_ivl : IntervalIntegrable
        (fun x : ℝ ↦ Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ))) volume (n : ℝ) ((n : ℝ) + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        ((integrableOn_exp_neg_mul_rpow_neg_half hδ).mono_set
          fun x (hx : x ∈ Ioc (n : ℝ) ((n : ℝ) + 1)) ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hx.1)
    dsimp only [rem, zetaHalfTerm]; simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hf_ivl (hrpow_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral_rpow_neg_half n]; ring
  have hrem_sum : Summable (rem δ) :=
    (hza_sum.sub (hg_sum.sub hf_hs.summable)).congr fun n ↦ by linarith [hpt n]
  rw [← hf_hs.tsum_eq, ← hg_sum.tsum_sub hf_hs.summable, ← hza_sum.tsum_sub hrem_sum]
  exact tsum_congr fun n ↦ (hpt n).symm

end ZetaHalf

/-! ### 2. All-time random walk supremum Spitzer MGF identities -/

section AllTimeMax

/-- All-time supremum $M_\infty(\omega) = \sup_{m \in \mathbb{N}} M_m(\omega)$ of the running
maxima `walkMax X m ω` of a real-valued random walk `X`. -/
noncomputable def walkAllTimeMax {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup (Set.range fun m : ℕ ↦ walkMax X m ω)

/-- Definitional expansion of `ProbabilityTheory.walkAllTimeMax`. -/
theorem walkAllTimeMax_def {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    walkAllTimeMax X ω = sSup (Set.range fun m : ℕ ↦ walkMax X m ω) := rfl

/-- The all-time supremum `walkAllTimeMax X ω` is nonnegative for every trajectory `ω`. -/
theorem walkAllTimeMax_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    0 ≤ walkAllTimeMax X ω := by
  by_cases hbdd : BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω)
  · exact (walkMax_zero X ω).symm.trans_le (le_csSup hbdd ⟨0, rfl⟩)
  · rw [walkAllTimeMax_def, Real.sSup_of_not_bddAbove hbdd]

/-- When the running maxima of `X` at `ω` are bounded above, every finite-horizon maximum
`walkMax X m ω` is bounded above by `walkAllTimeMax X ω`. -/
theorem walkMax_le_walkAllTimeMax {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω)) (m : ℕ) :
    walkMax X m ω ≤ walkAllTimeMax X ω := le_csSup hbdd ⟨m, rfl⟩

/-- When the running maxima of `X` at `ω` are bounded above, `walkMax X m ω` converges to
`walkAllTimeMax X ω` as $m \to \infty$. -/
theorem tendsto_walkMax_walkAllTimeMax {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω)) :
    Tendsto (fun m : ℕ ↦ walkMax X m ω) atTop (𝓝 (walkAllTimeMax X ω)) := by
  rw [walkAllTimeMax_def, sSup_range]
  exact tendsto_atTop_ciSup (fun m n hmn ↦ walkMax_mono X hmn ω) hbdd

/-- The all-time supremum `walkAllTimeMax X` of a.e.-measurable increments is a.e.-measurable. -/
theorem aemeasurable_walkAllTimeMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hae : ∀ j, AEMeasurable (X j) P) :
    AEMeasurable (walkAllTimeMax X) P := by
  have heq : walkAllTimeMax X = fun ω ↦ ⨆ m : ℕ, walkMax X m ω := funext fun _ ↦ sSup_range
  exact heq ▸ AEMeasurable.iSup (aemeasurable_walkMax hae)

/-- **Abel Tauberian theorem for monotone sequences**: if `u : ℕ → ℝ` is monotone, the power series
$\sum_{m=0}^\infty z^m u_m$ is summable for every $z \in (0, 1)$, and
$(1 - z)\sum_{m=0}^\infty z^m u_m \to L$ as $z \to 1^-$, then $u_m \to L$ as $m \to \infty$. -/
theorem tendsto_of_monotone_of_tendsto_abel {u : ℕ → ℝ} {L : ℝ} (hu : Monotone u)
    (hsum : ∀ z ∈ Ioo (0 : ℝ) 1, Summable (fun m : ℕ ↦ z ^ m * u m))
    (hlim : Tendsto (fun z : ℝ ↦ (1 - z) * ∑' m : ℕ, z ^ m * u m) (𝓝[<] 1) (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  have hle_L : ∀ N : ℕ, u N ≤ L := fun N ↦ by
    have hlow : Tendsto
        (fun z : ℝ ↦ (1 - z) * (∑ m ∈ Finset.range N, z ^ m * u m) + z ^ N * u N)
        (𝓝[<] 1) (𝓝 (u N)) := by
      have hc : Continuous
          (fun z : ℝ ↦ (1 - z) * (∑ m ∈ Finset.range N, z ^ m * u m) + z ^ N * u N) := by
        fun_prop
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    refine le_of_tendsto_of_tendsto hlow hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    have hz0 : 0 < z := hz.1; have hz1 : z < 1 := hz.2
    have h1z : 0 < 1 - z := sub_pos.mpr hz1
    have hsplit := (hsum z hz).sum_add_tsum_nat_add N
    have htail_ge : (z ^ N * u N) * (1 - z)⁻¹ ≤ ∑' k : ℕ, z ^ (k + N) * u (k + N) := by
      rw [← tsum_geometric_of_lt_one hz0.le hz1, ← tsum_mul_left]
      refine ((summable_geometric_of_lt_one hz0.le hz1).mul_left (z ^ N * u N)).tsum_le_tsum
        (fun k ↦ ?_) ((summable_nat_add_iff N).mpr (hsum z hz))
      rw [show z ^ N * u N * z ^ k = z ^ (k + N) * u N by rw [pow_add]; ring]
      exact mul_le_mul_of_nonneg_left (hu (Nat.le_add_left N k)) (pow_nonneg hz0.le _)
    have hmul := mul_le_mul_of_nonneg_left htail_ge h1z.le
    rw [show (1 - z) * (z ^ N * u N * (1 - z)⁻¹) = z ^ N * u N by field_simp [h1z.ne']] at hmul
    rw [← hsplit, mul_add]; linarith
  have hbdd : BddAbove (Set.range u) := ⟨L, by rintro _ ⟨N, rfl⟩; exact hle_L N⟩
  let M : ℝ := ⨆ m : ℕ, u m
  have hu_tendsto : Tendsto u atTop (𝓝 M) := tendsto_atTop_ciSup hu hbdd
  have hLM : L ≤ M := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    have hz0 : 0 < z := hz.1; have hz1 : z < 1 := hz.2
    have h1z : 0 < 1 - z := sub_pos.mpr hz1
    have htsum_le : ∑' m : ℕ, z ^ m * u m ≤ M * (1 - z)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hz0.le hz1, ← tsum_mul_left]
      refine (hsum z hz).tsum_le_tsum (fun m ↦ ?_)
        ((summable_geometric_of_lt_one hz0.le hz1).mul_left M)
      rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (le_ciSup hbdd m) (pow_nonneg hz0.le m)
    have hmul := mul_le_mul_of_nonneg_left htsum_le h1z.le
    rwa [show (1 - z) * (M * (1 - z)⁻¹) = M by field_simp [h1z.ne']] at hmul
  have hML_eq : M = L := le_antisymm (ciSup_le hle_L) hLM
  rwa [hML_eq] at hu_tendsto

/-- **Abel Tauberian theorem for antitone sequences**: if `u : ℕ → ℝ` is antitone, the power series
$\sum_{m=0}^\infty z^m u_m$ is summable for every $z \in (0, 1)$, and
$(1 - z)\sum_{m=0}^\infty z^m u_m \to L$ as $z \to 1^-$, then $u_m \to L$ as $m \to \infty$. -/
theorem tendsto_of_antitone_of_tendsto_abel {u : ℕ → ℝ} {L : ℝ} (hu : Antitone u)
    (hsum : ∀ z ∈ Ioo (0 : ℝ) 1, Summable (fun m : ℕ ↦ z ^ m * u m))
    (hlim : Tendsto (fun z : ℝ ↦ (1 - z) * ∑' m : ℕ, z ^ m * u m) (𝓝[<] 1) (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  have hneg := tendsto_of_monotone_of_tendsto_abel (u := fun m ↦ -u m) (L := -L) hu.neg
    (fun z hz ↦ ((hsum z hz).neg).congr fun m ↦ by ring)
    (hlim.neg.congr fun z ↦ by simp_rw [mul_neg, tsum_neg]; ring)
  simpa using hneg.neg

private lemma tendsto_one_sub_mul_exp_tsum {a : ℕ → ℝ} {B : ℝ}
    (ha_bd : ∀ k, |a k| ≤ B) (hd_sum : Summable (fun k : ℕ ↦ ‖(1 / ((k : ℝ) + 1)) * (a k - 1)‖)) :
    Tendsto
      (fun z : ℝ ↦ (1 - z) * Real.exp (∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) * a k))
      (𝓝[<] 1) (𝓝 (Real.exp (∑' k : ℕ, (1 / ((k : ℝ) + 1)) * (a k - 1)))) := by
  let d (k : ℕ) : ℝ := (1 / ((k : ℝ) + 1)) * (a k - 1)
  have htsum_lim : Tendsto (fun z : ℝ ↦ ∑' k : ℕ, z ^ (k + 1) * d k) (𝓝[<] 1)
      (𝓝 (∑' k : ℕ, d k)) := by
    refine tendsto_tsum_of_dominated_convergence hd_sum (fun k ↦ ?_) ?_
    · have hc : Continuous (fun z : ℝ ↦ z ^ (k + 1) * d k) := by fun_prop
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz k
      have hz0 : 0 < z := hz.1
      rw [norm_mul, Real.norm_eq_abs (z ^ (k + 1)), abs_pow, abs_of_pos hz0]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hz0.le hz.2.le)
  refine ((Real.continuous_exp.tendsto (∑' k : ℕ, d k)).comp htsum_lim).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  have hz0 : 0 < z := hz.1; have hz1 : z < 1 := hz.2
  have hlog_hs := hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hz1⟩)
  have h1z : 1 - z = Real.exp (-∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1)) := by
    rw [hlog_hs.tsum_eq, neg_neg, Real.exp_log (sub_pos.mpr hz1)]
  have hsa : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k : ℝ) + 1) * a k) :=
    Summable.of_norm_bounded (hlog_hs.summable.mul_right B) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hz0,
        abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
      exact mul_le_mul_of_nonneg_left (ha_bd k) (by positivity)
  rw [h1z, ← Real.exp_add, ← tsum_neg, ← hlog_hs.summable.neg.tsum_add hsa]
  exact congrArg Real.exp (tsum_congr fun k ↦ by dsimp only [d]; ring)

/-- **Spitzer's all-time supremum Laplace identity**: for an i.i.d. real-valued random walk `X`
whose running maxima are a.s. bounded above and $s > 0$, whenever the harmonic series of
$1 - \mathbb{E}[e^{-s \max(S_{k+1}, 0)}]$ is summable,
$\mathbb{E}[e^{-s M_\infty}] = \exp\bigl(-\sum_{k=0}^\infty \frac{1}{k + 1}
\mathbb{E}[1 - e^{-s \max(S_{k+1}, 0)}]\bigr)$. -/
theorem integral_exp_neg_walkAllTimeMax_eq_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {s : ℝ} (hs : 0 < s)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω))
    (hsum : Summable (fun k : ℕ ↦
      (1 / ((k : ℝ) + 1)) * ∫ ω, (1 - Real.exp (-s * max (walkSum X (k + 1) ω) 0)) ∂P)) :
    ∫ ω, Real.exp (-s * walkAllTimeMax X ω) ∂P =
      Real.exp (-∑' k : ℕ, (1 / ((k : ℝ) + 1)) *
        ∫ ω, (1 - Real.exp (-s * max (walkSum X (k + 1) ω) 0)) ∂P) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have haeS : ∀ k, AEMeasurable (walkSum X k) P := fun k ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hae i
  let u (m : ℕ) : ℝ := ∫ ω, Real.exp (-s * walkMax X m ω) ∂P
  let a (k : ℕ) : ℝ := ∫ ω, Real.exp (-s * max (walkSum X (k + 1) ω) 0) ∂P
  have hu_int : ∀ m : ℕ, Integrable (fun ω ↦ Real.exp (-s * walkMax X m ω)) P := fun m ↦
    Integrable.of_bound
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
        (aemeasurable_walkMax hae m)).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [walkMax_nonneg X m ω]))
  have ha_int : ∀ k : ℕ, Integrable (fun ω ↦ Real.exp (-s * max (walkSum X (k + 1) ω) 0)) P :=
    fun k ↦ Integrable.of_bound
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.max continuous_const))).measurable.comp_aemeasurable
        (haeS (k + 1))).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (walkSum X (k + 1) ω) 0]))
  have ha_bd : ∀ k : ℕ, |a k| ≤ 1 := fun k ↦
    (abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)).trans_le <|
      (integral_mono (ha_int k) (integrable_const 1) fun ω ↦
        Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (walkSum X (k + 1) ω) 0])).trans_eq
        (by simp)
  have hd_eq : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) * (a k - 1) =
      -((1 / ((k : ℝ) + 1)) * ∫ ω, (1 - Real.exp (-s * max (walkSum X (k + 1) ω) 0)) ∂P) :=
    fun k ↦ by
      dsimp only [a]; rw [integral_sub (integrable_const 1) (ha_int k)]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]; ring
  have hd_norm_sum : Summable (fun k : ℕ ↦ ‖(1 / ((k : ℝ) + 1)) * (a k - 1)‖) :=
    hsum.congr fun k ↦ by
      rw [hd_eq k, norm_neg, Real.norm_of_nonneg (mul_nonneg (by positivity) <|
        integral_nonneg fun ω ↦ sub_nonneg.mpr <|
          Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (walkSum X (k + 1) ω) 0]))]
  have habel : Tendsto (fun z : ℝ ↦ (1 - z) * ∑' m : ℕ, z ^ m * u m) (𝓝[<] 1)
      (𝓝 (Real.exp (-∑' k : ℕ, (1 / ((k : ℝ) + 1)) *
        ∫ ω, (1 - Real.exp (-s * max (walkSum X (k + 1) ω) 0)) ∂P))) := by
    have h1 := tendsto_one_sub_mul_exp_tsum (B := 1) ha_bd hd_norm_sum
    simp_rw [hd_eq, tsum_neg] at h1; refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    rw [tsum_pow_mul_integral_exp_neg_walkMax_eq_exp hind hident hs ⟨by linarith [hz.1], hz.2⟩]
  have hu_anti : Antitone u := fun m n hmn ↦
    integral_mono (hu_int n) (hu_int m) fun ω ↦
      Real.exp_le_exp.mpr (by nlinarith [walkMax_mono X hmn ω])
  have hu_sum : ∀ z ∈ Ioo (0 : ℝ) 1, Summable (fun m : ℕ ↦ z ^ m * u m) := fun z hz ↦ by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hz.1.le hz.2) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz.1,
      abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (pow_nonneg hz.1.le m)
      ((integral_mono (hu_int m) (integrable_const 1) fun ω ↦
        Real.exp_le_one_iff.mpr (by nlinarith [walkMax_nonneg X m ω])).trans_eq (by simp))
  have hu_lim2 : Tendsto u atTop (𝓝 (∫ ω, Real.exp (-s * walkAllTimeMax X ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hu_int m).aestronglyMeasurable) (integrable_const 1)
      (fun m ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [walkMax_nonneg X m ω])) ?_
    filter_upwards [hbdd] with ω hω
    exact ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x)).tendsto _).comp
      (tendsto_walkMax_walkAllTimeMax hω)
  exact tendsto_nhds_unique hu_lim2 (tendsto_of_antitone_of_tendsto_abel hu_anti hu_sum habel)

private lemma walkMax_eq_walkSum_of_firstArgmax' {Ω : Type*} (X : ℕ → Ω → ℝ) {m k : ℕ}
    (hkm : k ≤ m) {ω : Ω} (hp : (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k)
    (hn : (fun i : Fin (m - k) ↦ X (k + i.val) ω) ∈ weakSurvivalBlock (m - k)) :
    walkMax X m ω = walkSum X k ω := by
  have h0 : ∀ q r, r ≤ q → finPrefSum (fun i : Fin q ↦ X i.val ω) r = walkSum X r ω :=
    fun q r hr ↦ by simpa using finPrefSum_eq_walkSum X 0 q r hr ω
  refine le_antisymm ?_ (walkSum_le_walkMax X hkm ω)
  rw [walkMax_def]; refine Finset.sup'_le _ _ fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rcases lt_or_ge r k with hlt | hge
  · have := hp ⟨r, hlt⟩; rw [h0 k r hlt.le, h0 k k le_rfl] at this; exact this.le
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact le_rfl
    · have hr' := hn (r - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [finPrefSum_eq_walkSum X k (m - k) (r - k) (by omega) ω] at hr'
      have hadd := walkSum_add X k (r - k) ω; rw [show k + (r - k) = r by omega] at hadd
      linarith

private lemma tsum_pow_mul_integral_exp_walkMax_of_mgf_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {θ : ℝ} (hint : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P)
    (hmgf : ∫ ω, Real.exp (θ * X 0 ω) ∂P < 1) :
    let c : ℝ := ∫ ω, Real.exp (θ * X 0 ω) ∂P
    (∀ m : ℕ, Integrable (fun ω ↦ Real.exp (θ * walkMax X m ω)) P ∧
      ∫ ω, Real.exp (θ * walkMax X m ω) ∂P ≤ (1 - c)⁻¹) ∧
    (∀ k : ℕ, Integrable (fun ω ↦ Real.exp (θ * max (walkSum X (k + 1) ω) 0)) P ∧
      ∫ ω, (Real.exp (θ * max (walkSum X (k + 1) ω) 0) - 1) ∂P ≤ c ^ (k + 1)) ∧
    ∀ z ∈ Ioo (-1 : ℝ) 1,
      ∑' m : ℕ, z ^ m * ∫ ω, Real.exp (θ * walkMax X m ω) ∂P =
        Real.exp (∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) *
          ∫ ω, Real.exp (θ * max (walkSum X (k + 1) ω) 0) ∂P) := by
  let μ : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr inferInstance
  have hae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have haeS : ∀ k, AEMeasurable (walkSum X k) P := fun k ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hae i
  have hexp_m : Measurable (fun u : ℝ ↦ Real.exp (θ * u)) := by fun_prop
  let c : ℝ := ∫ ω, Real.exp (θ * X 0 ω) ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ Real.exp_nonneg _
  let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (θ * x))
  have hφ_m : Measurable φ := by fun_prop
  have hφ_mul : ∀ x y, φ (x + y) = φ x * φ y := fun x y ↦ by
    simp only [φ, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  have hφ_μ : ∫⁻ x, φ x ∂μ = ENNReal.ofReal c := by
    rw [lintegral_map' hφ_m.aemeasurable (hae 0),
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  have hφ_conv : ∀ k : ℕ, ∫⁻ x, φ x ∂(μ.convolutionPower k) = ENNReal.ofReal (c ^ k) := fun k ↦ by
    induction k with
    | zero => simp [φ]
    | succ k ih =>
      rw [Measure.convolutionPower_succ, Measure.lintegral_conv hφ_m]
      simp_rw [hφ_mul, lintegral_const_mul _ hφ_m, lintegral_mul_const _ hφ_m, ih, hφ_μ,
        ← ENNReal.ofReal_mul (pow_nonneg hc_nn k), pow_succ]
  have hS_lint : ∀ k : ℕ, ∫⁻ ω, φ (walkSum X k ω) ∂P = ENNReal.ofReal (c ^ k) := fun k ↦ by
    rw [← lintegral_map' hφ_m.aemeasurable (haeS k),
      (walkSum_hasLaw_convolutionPower hind hident k).map_eq, hφ_conv k]
  have hS_int : ∀ k : ℕ, Integrable (fun ω ↦ Real.exp (θ * walkSum X k ω)) P := fun k ↦
    ⟨(hexp_m.comp_aemeasurable (haeS k)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
        (by rw [hS_lint k]; exact ENNReal.ofReal_lt_top)⟩
  let Epos (k : ℕ) : Set Ω := {ω | (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k}
  have hEpos_null : ∀ k, NullMeasurableSet (Epos k) P := fun k ↦
    (AEMeasurable.of_eval fun i : Fin k ↦ hae i.val).nullMeasurableSet_preimage
      (measurableSet_firstArgmaxPrefix k)
  let Bpos (k : ℕ) : Measure ℝ := (P.restrict (Epos k)).map (walkSum X k)
  have hBpos_eq : ∀ k, Bpos k = spitzerMeasure μ (Ioi 0) k := fun k ↦
    (firstArgmax_and_weakSurvival_measure_eq_spitzerMeasure hind hident k).1
  let q (k : ℕ) : ℝ := (∫⁻ x, φ x ∂(Bpos k)).toReal
  let p (k : ℕ) : ℝ := (∫⁻ x in Ioi (0 : ℝ), φ x ∂(μ.convolutionPower k)).toReal
  have hlint_Bpos_le : ∀ k, ∫⁻ x, φ x ∂(Bpos k) ≤ ENNReal.ofReal (c ^ k) := fun k ↦ by
    rw [lintegral_map' hφ_m.aemeasurable (haeS k).restrict, ← hS_lint k]
    exact setLIntegral_le_lintegral (Epos k) _
  have hlint_p_le : ∀ k, ∫⁻ x in Ioi (0 : ℝ), φ x ∂(μ.convolutionPower k) ≤
      ENNReal.ofReal (c ^ k) := fun k ↦ (setLIntegral_le_lintegral (Ioi 0) _).trans_eq (hφ_conv k)
  have hpow_le1 : ∀ k : ℕ, ENNReal.ofReal (c ^ k) ≤ 1 := fun k ↦
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (pow_le_one₀ hc_nn hmgf.le)
  have hq0 : q 0 = 1 := by simp [q, hBpos_eq 0, spitzerMeasure_zero, φ]
  have hq_le_pow : ∀ k, q k ≤ c ^ k := fun k ↦
    ENNReal.toReal_le_of_le_ofReal (pow_nonneg hc_nn k) (hlint_Bpos_le k)
  have hp_le_pow : ∀ k, p k ≤ c ^ k := fun k ↦
    ENNReal.toReal_le_of_le_ofReal (pow_nonneg hc_nn k) (hlint_p_le k)
  have hq_bd : ∀ k, |q k| ≤ 1 := fun k ↦
    (abs_of_nonneg ENNReal.toReal_nonneg).trans_le ((hq_le_pow k).trans (pow_le_one₀ hc_nn hmgf.le))
  have hp_bd : ∀ k, |p k| ≤ 1 := fun k ↦
    (abs_of_nonneg ENNReal.toReal_nonneg).trans_le ((hp_le_pow k).trans (pow_le_one₀ hc_nn hmgf.le))
  have hrec : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * q n = ∑ k ∈ Finset.Icc 1 n, p k * q (n - k) := by
    intro n hn
    have hconv_eq : ∀ k, ∫⁻ x, φ x ∂(((μ.convolutionPower k).restrict (Ioi 0)) ∗
        spitzerMeasure μ (Ioi 0) (n - k)) =
        (∫⁻ x in Ioi (0 : ℝ), φ x ∂(μ.convolutionPower k)) * ∫⁻ x, φ x ∂(Bpos (n - k)) := fun k ↦ by
      have : IsFiniteMeasure (spitzerMeasure μ (Ioi 0) (n - k)) :=
        isFiniteMeasure_spitzerMeasure μ (Ioi 0) (n - k)
      rw [Measure.lintegral_conv hφ_m]
      simp_rw [hφ_mul, lintegral_const_mul _ hφ_m, lintegral_mul_const _ hφ_m, ← hBpos_eq (n - k)]
    have hsmul := congrArg (fun ν : Measure ℝ ↦ (∫⁻ x, φ x ∂ν).toReal)
      (nsmul_spitzerMeasure μ (Ioi 0) hn)
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← hBpos_eq n, lintegral_finset_sum_measure, ENNReal.toReal_sum] at hsmul
    · exact hsmul.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hconv_eq k, ENNReal.toReal_mul])
    · intro k _; rw [hconv_eq k]
      exact (ENNReal.mul_lt_top
        (lt_of_le_of_lt ((hlint_p_le k).trans (hpow_le1 k)) ENNReal.one_lt_top)
        (lt_of_le_of_lt ((hlint_Bpos_le (n - k)).trans (hpow_le1 (n - k)))
          ENNReal.one_lt_top)).ne
  have hM_int_conv : ∀ m : ℕ,
      Integrable (fun ω ↦ Real.exp (θ * walkMax X m ω)) P ∧
      ∫ ω, Real.exp (θ * walkMax X m ω) ∂P =
        ∑ k ∈ Finset.range (m + 1), q k * weakSurvivalProb P X (m - k) := fun m ↦ by
    let D (k : ℕ) : Set Ω :=
      Epos k ∩ {ω | (fun i : Fin (m - k) ↦ X (k + i.val) ω) ∈ weakSurvivalBlock (m - k)}
    have hD_null : ∀ k, NullMeasurableSet (D k) P := fun k ↦
      (hEpos_null k).inter
        ((AEMeasurable.of_eval fun i : Fin (m - k) ↦ hae (k + i.val)).nullMeasurableSet_preimage
          (measurableSet_weakSurvivalBlock (m - k)))
    have hpt : ∀ ω, Real.exp (θ * walkMax X m ω) =
        ∑ k ∈ Finset.range (m + 1), (D k).indicator (fun ω ↦ Real.exp (θ * walkSum X k ω)) ω := by
      intro ω; obtain ⟨k₀, ⟨hk₀_mem, hk₀_p, hk₀_n⟩, hk₀_u⟩ := firstArgmax_unique X m ω
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem (show ω ∈ D k₀ from ⟨hk₀_p, hk₀_n⟩),
          walkMax_eq_walkSum_of_firstArgmax' X
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem)) hk₀_p hk₀_n]
      · exact fun k hk hne ↦
          Set.indicator_of_notMem (fun h : ω ∈ D k ↦ hne (hk₀_u k ⟨hk, h.1, h.2⟩)) _
      · exact fun h ↦ absurd hk₀_mem h
    have hterm_int : ∀ k ∈ Finset.range (m + 1),
        Integrable ((D k).indicator fun ω ↦ Real.exp (θ * walkSum X k ω)) P :=
      fun k _ ↦ (hS_int k).indicator₀ (hD_null k)
    refine ⟨(integrable_finsetSum _ hterm_int).congr (ae_of_all _ fun ω ↦ (hpt ω).symm), ?_⟩
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ hterm_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let U : Ω → Fin k → ℝ := fun ω i ↦ X i.val ω
    let V : Ω → Fin (m - k) → ℝ := fun ω i ↦ X (k + i.val) ω
    let V₀ : Ω → Fin (m - k) → ℝ := fun ω i ↦ X i.val ω
    let f₁ : (Fin k → ℝ) → ℝ := (firstArgmaxPrefix k).indicator fun x ↦ Real.exp (θ * ∑ i, x i)
    let f₂ : (Fin (m - k) → ℝ) → ℝ := (weakSurvivalBlock (m - k)).indicator fun _ ↦ (1 : ℝ)
    have hf₁_m : Measurable f₁ :=
      (hexp_m.comp (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)).indicator
        (measurableSet_firstArgmaxPrefix k)
    have hf₂_m : Measurable f₂ :=
      measurable_const.indicator (measurableSet_weakSurvivalBlock (m - k))
    have hprod_eq : (D k).indicator (fun ω ↦ Real.exp (θ * walkSum X k ω)) =
        fun ω ↦ (f₁ ∘ U) ω * (f₂ ∘ V) ω := by
      ext ω; dsimp only [Function.comp_apply, f₁, f₂, U, V]
      by_cases h1 : (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k <;>
        by_cases h2 : (fun i : Fin (m - k) ↦ X (k + i.val) ω) ∈ weakSurvivalBlock (m - k)
      · rw [Set.indicator_of_mem (show ω ∈ D k from ⟨h1, h2⟩), Set.indicator_of_mem h1,
          Set.indicator_of_mem h2, mul_one, walkSum_def, Fin.sum_univ_eq_sum_range (X · ω) k]
      · rw [Set.indicator_of_notMem (fun h : ω ∈ D k ↦ h2 h.2), Set.indicator_of_notMem h2,
          mul_zero]
      · rw [Set.indicator_of_notMem (fun h : ω ∈ D k ↦ h1 h.1), Set.indicator_of_notMem h1,
          zero_mul]
      · rw [Set.indicator_of_notMem (fun h : ω ∈ D k ↦ h1 h.1), Set.indicator_of_notMem h2,
          mul_zero]
    rw [hprod_eq,
      ((indepFun_fin_blocks hind hae k (m - k)).comp hf₁_m hf₂_m).integral_fun_mul_eq_mul_integral
        (hf₁_m.comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hae i.val)).aestronglyMeasurable
        (hf₂_m.comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hae (k +
            i.val))).aestronglyMeasurable]
    congr 1
    · have hrew : (f₁ ∘ U) = (Epos k).indicator fun ω ↦ Real.exp (θ * walkSum X k ω) := by
        ext ω; dsimp only [Function.comp_apply, f₁, U]
        by_cases h1 : (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show ω ∈ Epos k from h1),
            walkSum_def, Fin.sum_univ_eq_sum_range (X · ω) k]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show ω ∉ Epos k from h1)]
      rw [hrew, integral_indicator₀ (hEpos_null k),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          ((hexp_m.comp_aemeasurable (haeS k).restrict).aestronglyMeasurable)]
      exact congrArg ENNReal.toReal (lintegral_map' hφ_m.aemeasurable (haeS k).restrict).symm
    · rw [((identDistrib_fin_shift hind hident k (m - k)).comp hf₂_m).integral_eq]
      have hiff : ∀ ω, V₀ ω ∈ weakSurvivalBlock (m - k) ↔
          ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0 := fun ω ↦
        forall₂_congr fun r hr ↦ by
          simpa using congrArg (· ≤ 0)
            (finPrefSum_eq_walkSum X 0 (m - k) r (Finset.mem_Icc.mp hr).2 ω)
      have hrew : (f₂ ∘ V₀) =
          {ω | ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; dsimp only [Function.comp_apply, f₂]
        by_cases h : ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0
        · rw [Set.indicator_of_mem ((hiff ω).mpr h), Set.indicator_of_mem
            (show ω ∈ {ω | ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0} from h)]
        · rw [Set.indicator_of_notMem (mt (hiff ω).mp h), Set.indicator_of_notMem
            (show ω ∉ {ω | ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0} from h)]
      have hnull_neg : NullMeasurableSet {ω | ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0} P :=
        ((AEMeasurable.of_eval fun i : Fin (m - k) ↦ hae i.val).nullMeasurableSet_preimage
          (measurableSet_weakSurvivalBlock (m - k))).congr (ae_of_all _ hiff)
      rw [hrew, integral_indicator₀ hnull_neg, integral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply_univ, ← measureReal_def, weakSurvivalProb_def]
  have hmax_int : ∀ k : ℕ, Integrable (fun ω ↦ Real.exp (θ * max (walkSum X k ω) 0)) P :=
    fun k ↦ Integrable.mono' ((hS_int k).add (integrable_const 1))
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.max continuous_const))).measurable.comp_aemeasurable
        (haeS k)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        rcases le_total (walkSum X k ω) 0 with hle | hge
        · rw [max_eq_right hle, mul_zero, Real.exp_zero]
          linarith [Real.exp_nonneg (θ * walkSum X k ω)]
        · rw [max_eq_left hge]; linarith)
  have hp_eq_int : ∀ k : ℕ,
      p (k + 1) + P.real {ω | walkSum X (k + 1) ω ≤ 0} =
        ∫ ω, Real.exp (θ * max (walkSum X (k + 1) ω) 0) ∂P := fun k ↦ by
    have hS_null : NullMeasurableSet {ω | 0 < walkSum X (k + 1) ω} P :=
      (haeS (k + 1)).nullMeasurableSet_preimage measurableSet_Ioi
    have hp_eq : p (k + 1) = ∫ ω in {ω | 0 < walkSum X (k + 1) ω},
        Real.exp (θ * walkSum X (k + 1) ω) ∂P := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        ((hexp_m.comp_aemeasurable (haeS (k + 1)).restrict).aestronglyMeasurable)]
      dsimp only [p]
      rw [← (walkSum_hasLaw_convolutionPower hind hident (k + 1)).map_eq,
        ← lintegral_indicator measurableSet_Ioi,
        lintegral_map' (hφ_m.indicator measurableSet_Ioi).aemeasurable (haeS (k + 1)),
        ← lintegral_indicator₀ hS_null]; congr 1
    have hcompl : {ω | 0 < walkSum X (k + 1) ω}ᶜ = {ω | walkSum X (k + 1) ω ≤ 0} := by ext ω; simp
    rw [hp_eq, ← integral_add_compl₀ hS_null (hmax_int (k + 1)), hcompl]; congr 1
    · exact setIntegral_congr_fun₀ hS_null fun ω hω ↦ by
        rw [max_eq_left (Set.mem_ofPred_eq.mp hω).le]
    · calc P.real {ω | walkSum X (k + 1) ω ≤ 0}
          = ∫ _ in {ω | walkSum X (k + 1) ω ≤ 0}, (1 : ℝ) ∂P := by simp
        _ = ∫ ω in {ω | walkSum X (k + 1) ω ≤ 0},
              Real.exp (θ * max (walkSum X (k + 1) ω) 0) ∂P :=
            setIntegral_congr_fun₀ (hcompl ▸ hS_null.compl) fun ω hω ↦ by
              rw [max_eq_right (Set.mem_ofPred_eq.mp hω), mul_zero, Real.exp_zero]
  refine ⟨fun m ↦ ⟨(hM_int_conv m).1, ?_⟩, fun k ↦ ⟨hmax_int (k + 1), ?_⟩, fun z hz ↦ ?_⟩
  · rw [(hM_int_conv m).2, ← tsum_geometric_of_lt_one hc_nn hmgf]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      ((summable_geometric_of_lt_one hc_nn hmgf).sum_le_tsum _ fun k _ ↦ pow_nonneg hc_nn k)
    exact (mul_le_mul (hq_le_pow k) (weakSurvivalProb_le_one P X (m - k))
      (weakSurvivalProb_nonneg P X _) (pow_nonneg hc_nn k)).trans_eq (mul_one _)
  · rw [integral_sub (hmax_int (k + 1)) (integrable_const 1), ← hp_eq_int k]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hprob_le : P.real {ω | walkSum X (k + 1) ω ≤ 0} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith [hp_le_pow (k + 1)]
  · have habs_z : |z| < 1 := abs_lt.mpr hz
    have hsum_pow : ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ 1) → Summable (fun k : ℕ ↦ ‖z ^ k * f k‖) :=
      fun f hf ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left (hf k) (pow_nonneg (abs_nonneg z) k)).trans_eq
          (mul_one _)) (summable_geometric_of_lt_one (abs_nonneg z) habs_z)
    have hlhs : ∑' m : ℕ, z ^ m * ∫ ω, Real.exp (θ * walkMax X m ω) ∂P =
        (∑' k : ℕ, z ^ k * q k) * (∑' m : ℕ, z ^ m * weakSurvivalProb P X m) := by
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsum_pow q hq_bd)
        (hsum_pow _ fun m ↦ (abs_of_nonneg (weakSurvivalProb_nonneg P X m)).trans_le
          (weakSurvivalProb_le_one P X m))]
      refine tsum_congr fun m ↦ ?_
      rw [(hM_int_conv m).2, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hpow : z ^ k * z ^ (m - k) = z ^ m := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [← hpow]; ring
    rw [hlhs, tsum_pow_mul_eq_exp_of_rec hq0 hq_bd hp_bd hrec hz,
      tsum_pow_mul_weakSurvivalProb_eq_exp hind hident hz, ← Real.exp_add]
    have hsum_div : ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ 1) →
        Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k : ℝ) + 1) * f (k + 1)) := fun f hf ↦
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (abs_nonneg z) habs_z).comp_injective Nat.succ_injective)
        fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
            abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
          calc |z| ^ (k + 1) / ((k : ℝ) + 1) * |f (k + 1)| ≤ |z| ^ (k + 1) / 1 * 1 := by
                gcongr
                · linarith [Nat.cast_nonneg (α := ℝ) k]
                · exact hf (k + 1)
            _ = |z| ^ (k + 1) := by ring
    have hs1 := hsum_div p hp_bd
    have hs2 := hsum_div (fun k ↦ P.real {ω | walkSum X k ω ≤ 0}) fun k ↦
      (abs_of_nonneg measureReal_nonneg).trans_le
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    rw [← hs1.tsum_add hs2]; exact congrArg Real.exp <| tsum_congr fun k ↦ by
      rw [← mul_add, hp_eq_int k]

private lemma spitzer_mgf_lt_one_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {θ : ℝ} (hθ : 0 < θ) (hint : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P)
    (hmgf : ∫ ω, Real.exp (θ * X 0 ω) ∂P < 1) :
    (∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω)) ∧
      Integrable (fun ω ↦ Real.exp (θ * walkAllTimeMax X ω)) P ∧
      ∫ ω, Real.exp (θ * walkAllTimeMax X ω) ∂P =
        Real.exp (∑' k : ℕ, (1 / ((k : ℝ) + 1)) *
          ∫ ω, (Real.exp (θ * max (walkSum X (k + 1) ω) 0) - 1) ∂P) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have hexp_m : Measurable (fun u : ℝ ↦ Real.exp (θ * u)) := by fun_prop
  let c : ℝ := ∫ ω, Real.exp (θ * X 0 ω) ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ Real.exp_nonneg _
  obtain ⟨hM, hstep, hgf⟩ := tsum_pow_mul_integral_exp_walkMax_of_mgf_lt_one hind hident hint hmgf
  let u (m : ℕ) : ℝ := ∫ ω, Real.exp (θ * walkMax X m ω) ∂P
  let a (k : ℕ) : ℝ := ∫ ω, Real.exp (θ * max (walkSum X (k + 1) ω) 0) ∂P
  have hu_mono : Monotone u := fun m n hmn ↦
    integral_mono (hM m).1 (hM n).1 fun ω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (walkMax_mono X hmn ω) hθ.le)
  have hu_sum : ∀ z ∈ Ioo (0 : ℝ) 1, Summable (fun m : ℕ ↦ z ^ m * u m) := fun z hz ↦ by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hz.1.le hz.2).mul_left (1 - c)⁻¹) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz.1,
      abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _), mul_comm (1 - c)⁻¹]
    exact mul_le_mul_of_nonneg_left (hM m).2 (pow_nonneg hz.1.le m)
  have ha_sub : ∀ k : ℕ, a k - 1 = ∫ ω, (Real.exp (θ * max (walkSum X (k + 1) ω) 0) - 1) ∂P :=
    fun k ↦ by
      dsimp only [a]; rw [integral_sub (hstep k).1 (integrable_const 1)]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have ha_bd : ∀ k : ℕ, |a k| ≤ 2 := fun k ↦ by
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    have h1 := (hstep k).2; rw [← ha_sub k] at h1
    linarith [pow_le_one₀ hc_nn hmgf.le (n := k + 1)]
  have hd_norm_sum : Summable (fun k : ℕ ↦ ‖(1 / ((k : ℝ) + 1)) * (a k - 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hc_nn hmgf).comp_injective Nat.succ_injective)
    have hnn : 0 ≤ a k - 1 := by
      rw [ha_sub k]
      exact integral_nonneg fun ω ↦ sub_nonneg.mpr <|
        Real.one_le_exp (mul_nonneg hθ.le (le_max_right _ _))
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
    calc (1 / ((k : ℝ) + 1)) * (a k - 1) ≤ 1 * c ^ (k + 1) := by
          gcongr
          · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
          · rw [ha_sub k]; exact (hstep k).2
      _ = c ^ (k + 1) := one_mul _
  let L : ℝ := Real.exp (∑' k : ℕ, (1 / ((k : ℝ) + 1)) *
    ∫ ω, (Real.exp (θ * max (walkSum X (k + 1) ω) 0) - 1) ∂P)
  have habel : Tendsto (fun z : ℝ ↦ (1 - z) * ∑' m : ℕ, z ^ m * u m) (𝓝[<] 1) (𝓝 L) := by
    have h1 := tendsto_one_sub_mul_exp_tsum (B := 2) ha_bd hd_norm_sum
    simp_rw [ha_sub] at h1; refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    rw [hgf z ⟨by linarith [hz.1], hz.2⟩]
  have hu_lim : Tendsto u atTop (𝓝 L) :=
    tendsto_of_monotone_of_tendsto_abel hu_mono hu_sum habel
  let G (m : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * walkMax X m ω))
  have hG_ae : ∀ m, AEMeasurable (G m) P := fun m ↦
    (ENNReal.measurable_ofReal.comp hexp_m).comp_aemeasurable (aemeasurable_walkMax hae m)
  have hiSup_lint : ∫⁻ ω, (⨆ m : ℕ, G m ω) ∂P = ENNReal.ofReal L := by
    rw [lintegral_iSup' hG_ae (ae_of_all _ fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal <|
      Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (walkMax_mono X hmn ω) hθ.le)]
    have hG_lint : ∀ m : ℕ, ∫⁻ ω, G m ω ∂P = ENNReal.ofReal (u m) := fun m ↦
      (ofReal_integral_eq_lintegral_ofReal (hM m).1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm
    simp_rw [hG_lint]
    exact tendsto_nhds_unique
      (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal (hu_mono hmn))
      ((ENNReal.continuous_ofReal.tendsto L).comp hu_lim)
  have hae_fin : ∀ᵐ ω ∂P, (⨆ m : ℕ, G m ω) < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup hG_ae) (by rw [hiSup_lint]; exact ENNReal.ofReal_lt_top.ne)
  have hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω) := by
    filter_upwards [hae_fin] with ω hω
    let B : ℝ := (⨆ m : ℕ, G m ω).toReal
    have h1 : (1 : ℝ≥0∞) ≤ ⨆ m : ℕ, G m ω := by simpa [G] using le_iSup (fun m : ℕ ↦ G m ω) 0
    have hB_pos : 0 < B := ENNReal.toReal_pos (zero_lt_one.trans_le h1).ne' hω.ne
    refine ⟨Real.log B / θ, ?_⟩; rintro _ ⟨m, rfl⟩
    exact (le_div_iff₀' hθ).mpr <| (Real.le_log_iff_exp_le hB_pos).mpr <|
      (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp (le_iSup (fun n : ℕ ↦ G n ω) m)
  have hae_eq_sup : ∀ᵐ ω ∂P,
      ENNReal.ofReal (Real.exp (θ * walkAllTimeMax X ω)) = ⨆ m : ℕ, G m ω := by
    filter_upwards [hbdd] with ω hω
    have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (θ * x))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact tendsto_nhds_unique ((hcont.tendsto _).comp (tendsto_walkMax_walkAllTimeMax hω))
      (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal <|
        Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (walkMax_mono X hmn ω) hθ.le)
  have hall_lint : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * walkAllTimeMax X ω)) ∂P =
      ENNReal.ofReal L := (lintegral_congr_ae hae_eq_sup).trans hiSup_lint
  have hall_int : Integrable (fun ω ↦ Real.exp (θ * walkAllTimeMax X ω)) P :=
    ⟨(hexp_m.comp_aemeasurable (aemeasurable_walkAllTimeMax hae)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
        (by rw [hall_lint]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hbdd, hall_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hall_int.aestronglyMeasurable, hall_lint, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- If $0 < \theta$ and $\mathbb{E}[e^{\theta X_0}] < 1$, then the running maxima `walkMax X m` of
an i.i.d. random walk `X` are almost surely bounded above. -/
theorem ae_bddAbove_walkMax_of_mgf_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {θ : ℝ} (hθ : 0 < θ) (hint : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P)
    (hmgf : ∫ ω, Real.exp (θ * X 0 ω) ∂P < 1) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω) :=
  (spitzer_mgf_lt_one_core hind hident hθ hint hmgf).1

/-- If $0 < \theta$ and $\mathbb{E}[e^{\theta X_0}] < 1$, then $e^{\theta M_\infty}$ is integrable
for an i.i.d. random walk `X`. -/
theorem integrable_exp_mul_walkAllTimeMax_of_mgf_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {θ : ℝ} (hθ : 0 < θ) (hint : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P)
    (hmgf : ∫ ω, Real.exp (θ * X 0 ω) ∂P < 1) :
    Integrable (fun ω ↦ Real.exp (θ * walkAllTimeMax X ω)) P :=
  (spitzer_mgf_lt_one_core hind hident hθ hint hmgf).2.1

/-- **Spitzer's all-time supremum MGF identity** ($\theta > 0$): for an i.i.d. random walk `X` with
$\mathbb{E}[e^{\theta X_0}] < 1$ at $\theta > 0$,
$\mathbb{E}[e^{\theta M_\infty}] = \exp\bigl(\sum_{k=0}^\infty \frac{1}{k + 1}
\mathbb{E}[e^{\theta \max(S_{k+1}, 0)} - 1]\bigr)$. -/
theorem integral_exp_mul_walkAllTimeMax_eq_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {θ : ℝ} (hθ : 0 < θ) (hint : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P)
    (hmgf : ∫ ω, Real.exp (θ * X 0 ω) ∂P < 1) :
    ∫ ω, Real.exp (θ * walkAllTimeMax X ω) ∂P =
      Real.exp (∑' k : ℕ, (1 / ((k : ℝ) + 1)) *
        ∫ ω, (Real.exp (θ * max (walkSum X (k + 1) ω) 0) - 1) ∂P) :=
  (spitzer_mgf_lt_one_core hind hident hθ hint hmgf).2.2

end AllTimeMax

end ProbabilityTheory
