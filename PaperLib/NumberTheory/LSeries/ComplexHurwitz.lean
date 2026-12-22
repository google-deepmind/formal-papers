module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Binomial

import PaperLib.NumberTheory.LSeries.LerchZeta
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.NumberTheory.LSeries.HurwitzZeta.Values

/-!
# Complex-Shift Hurwitz Zeta Function and Bilateral Shifted Integer Series

This module develops the analytic and algebraic theory of the complex-shift Hurwitz zeta function
$\zeta(s, a)$ (`HurwitzZeta.complexHurwitzZeta`) for $s, a \in \mathbb{C}$, defined globally via
binomial-Riemann-zeta Taylor subtraction of adaptive order $K(s) = \lceil 2 - \mathrm{Re}(s) \rceil
+ 2$, together with its bridge to `HurwitzZeta.hurwitzZeta`, special values and reflection at
non-positive integers via Bernoulli polynomials, and bilateral shifted integer series.

## Main declarations

- `HurwitzZeta.hurwitzBinomCoeff`, `HurwitzZeta.differentiable_hurwitzBinomCoeff_of_ne_zero`,
  `HurwitzZeta.differentiableAt_hurwitzBinomCoeff`: regularized binomial-zeta coefficients
  $c_j(s) = \binom{-s}{j} \zeta(s + j)$ with removable singularity $c_j(1 - j) = -1 / j$ for
  $j \ge 1$.
- `HurwitzZeta.complexHurwitzOrder`, `HurwitzZeta.complexHurwitzZeta`: adaptive truncation order
  and global complex-shift Hurwitz zeta function $\zeta(s, a)$ for $s, a \in \mathbb{C}$.
- `HurwitzZeta.summable_norm_complexHurwitzRem`,
  `HurwitzZeta.complexHurwitzZeta_eq_of_one_lt_re_add`,
  `HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re`,
  `HurwitzZeta.complexHurwitzZeta_eq_tsum_of_one_lt_re`: norm-summability of the $M$-th binomial
  remainder for $\mathrm{Re}(s) + M > 1$, order-independence, and the Dirichlet series on
  $\mathrm{Re}(s) > 1$.
- `HurwitzZeta.differentiableAt_complexHurwitzZeta`, `HurwitzZeta.complexHurwitzZeta_residue_one`,
  `HurwitzZeta.deriv_complexHurwitzZeta_of_one_lt_re`,
  `HurwitzZeta.complexHurwitzZeta_ofReal_eq_hurwitzZeta`,
  `HurwitzZeta.complexHurwitzZeta_one_right`, `HurwitzZeta.complexHurwitzZeta_add_one`:
  holomorphy on $\mathbb{C} \setminus \{1\}$ when $a \notin -\mathbb{N}$, simple-pole residue $1$
  at $s = 1$, termwise logarithmic $s$-derivative on $\mathrm{Re}(s) > 1$, bridge to
  `HurwitzZeta.hurwitzZeta` on $(0, 1]$, specialization at $a = 1$, and shift identity.
- `HurwitzZeta.complexHurwitzZeta_neg_nat`, `HurwitzZeta.complexHurwitzZeta_zero_left`,
  `HurwitzZeta.hurwitzZeta_zero_of_mem_Ioc`,
  `HurwitzZeta.complexHurwitzZeta_neg_nat_one_sub`,
  `HurwitzZeta.complexHurwitzZeta_intCast_one_sub`: exact Bernoulli-polynomial evaluations and
  reflection symmetry at non-positive integers for all $a \in \mathbb{C}$ (and on $(0, 1]$ for
  `HurwitzZeta.hurwitzZeta`, including $s = 0$).
- `HurwitzZeta.summable_int_add_zpow_neg`,
  `HurwitzZeta.tsum_int_add_zpow_neg_eq_complexHurwitzZeta`,
  `HurwitzZeta.summable_int_add_zpow_neg_mul_log`,
  `HurwitzZeta.tsum_int_add_zpow_neg_mul_log_eq_neg_deriv`: bilateral shifted integer power and
  logarithmic series.

## References

* Kim Klinger-Logan, Ksenia Fedosova, *Shifted convolution sums motivated by string theory*,
  arXiv:2307.03144 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Set Filter
open scoped Topology Nat Polynomial

namespace HurwitzZeta

section BinomialZeta

private lemma ringChoose_eq_inv_factorial_mul_prod (r : ℂ) (n : ℕ) :
    Ring.choose r n = ((n ! : ℂ)⁻¹) * ∏ i ∈ Finset.range n, (r - (i : ℂ)) := by
  rw [Ring.choose_eq_smul, smul_eq_mul]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_natCast]

private lemma differentiable_prod_neg_sub (j : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ∏ i ∈ Finset.range j, (-s - (i : ℂ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul (differentiable_id.neg.sub_const (j : ℂ))

private lemma differentiable_ringChoose_neg (j : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ Ring.choose (-s) j) := by
  simp_rw [ringChoose_eq_inv_factorial_mul_prod]
  exact (differentiable_prod_neg_sub j).const_mul _

private lemma prod_range_sub_eq_factorial (m : ℕ) :
    (∏ i ∈ Finset.range m, ((m : ℂ) - (i : ℂ))) = (m ! : ℂ) := by
  have h := ringChoose_eq_inv_factorial_mul_prod (m : ℂ) m
  rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at h
  have hne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact ((inv_mul_eq_one₀ hne).mp h.symm).symm

/-- Regularized binomial-Riemann-zeta coefficient $c_j(s)$ continuing $\binom{-s}{j}\zeta(s + j)$
across the removable singularity $s = 1 - j$ (where $c_j(1 - j) = -1 / j$) for $j \ge 1$, with
$c_0(s) = \zeta(s)$. -/
noncomputable def hurwitzBinomCoeff (j : ℕ) (s : ℂ) : ℂ :=
  if j = 0 then riemannZeta s
  else if s = 1 - (j : ℂ) then -(1 / (j : ℂ))
  else Ring.choose (-s) j * riemannZeta (s + (j : ℂ))

/-- Definitional unfolding of `HurwitzZeta.hurwitzBinomCoeff`. -/
theorem hurwitzBinomCoeff_def (j : ℕ) (s : ℂ) :
    hurwitzBinomCoeff j s =
      if j = 0 then riemannZeta s
      else if s = 1 - (j : ℂ) then -(1 / (j : ℂ))
      else Ring.choose (-s) j * riemannZeta (s + (j : ℂ)) := rfl

/-- At $j = 0$, the regularized binomial-zeta coefficient $c_0(s)$ equals $\zeta(s)$. -/
@[simp, grind =]
theorem hurwitzBinomCoeff_zero (s : ℂ) : hurwitzBinomCoeff 0 s = riemannZeta s := by
  simp [hurwitzBinomCoeff]

/-- Value of `HurwitzZeta.hurwitzBinomCoeff` at the removable singularity $s = 1 - j$ ($j \ne 0$).
-/
theorem hurwitzBinomCoeff_of_ne_zero_of_eq {j : ℕ} (hj : j ≠ 0) {s : ℂ} (hs : s = 1 - (j : ℂ)) :
    hurwitzBinomCoeff j s = -(1 / (j : ℂ)) := by
  rw [hurwitzBinomCoeff_def, ite_eq_right hj, ite_eq_left hs]

/-- At $s = 1 - j$ ($j \ne 0$), `HurwitzZeta.hurwitzBinomCoeff` evaluates to $-1 / j$. -/
@[simp, grind =]
theorem hurwitzBinomCoeff_one_sub_natCast {j : ℕ} (hj : j ≠ 0) :
    hurwitzBinomCoeff j (1 - (j : ℂ)) = -(1 / (j : ℂ)) :=
  hurwitzBinomCoeff_of_ne_zero_of_eq hj rfl

/-- Generic formula $c_j(s) = \binom{-s}{j}\zeta(s + j)$ for $j \ne 0$ and $s \ne 1 - j$. -/
theorem hurwitzBinomCoeff_of_ne_zero_of_ne {j : ℕ} (hj : j ≠ 0) {s : ℂ} (hs : s ≠ 1 - (j : ℂ)) :
    hurwitzBinomCoeff j s = Ring.choose (-s) j * riemannZeta (s + (j : ℂ)) := by
  rw [hurwitzBinomCoeff_def, ite_eq_right hj, ite_eq_right hs]

/-- For every $j \ge 1$, $s \mapsto c_j(s)$ is entire (`Differentiable ℂ` on all of $\mathbb{C}$),
since the zero of $\binom{-s}{j}$ at $s = 1 - j$ cancels the simple pole of $\zeta(s + j)$. -/
theorem differentiable_hurwitzBinomCoeff_of_ne_zero {j : ℕ} (hj : j ≠ 0) :
    Differentiable ℂ (hurwitzBinomCoeff j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  set s₀ : ℂ := 1 - ((m + 1 : ℕ) : ℂ)
  rw [← differentiableOn_univ,
    ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := s₀) Filter.univ_mem]
  refine ⟨?_, ?_⟩
  · refine DifferentiableOn.congr (fun s hs ↦ ?_) fun s hs ↦
      hurwitzBinomCoeff_of_ne_zero_of_ne (Nat.succ_ne_zero m) (mem_singleton_iff.not.mp hs.2)
    have hs_ne : s ≠ s₀ := mem_singleton_iff.not.mp hs.2
    have hs1 : s + ((m + 1 : ℕ) : ℂ) ≠ 1 := fun heq ↦
      hs_ne (by dsimp only [s₀]; linear_combination heq)
    have hζ : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (w + ((m + 1 : ℕ) : ℂ))) s :=
      (differentiableAt_riemannZeta hs1).comp s (differentiableAt_id.add_const _)
    exact ((differentiable_ringChoose_neg (m + 1) s).mul hζ).differentiableWithinAt
  · rw [continuousAt_iff_punctured_nhds, hurwitzBinomCoeff_one_sub_natCast (Nat.succ_ne_zero m)]
    have hmap : Tendsto (fun s : ℂ ↦ s + ((m + 1 : ℕ) : ℂ)) (𝓝[≠] s₀) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun s (hs : s ≠ s₀) heq ↦ by
          have heq' : s + ((m + 1 : ℕ) : ℂ) = 1 := heq
          exact hs (by dsimp only [s₀]; linear_combination heq'))⟩
      have h1 : s₀ + ((m + 1 : ℕ) : ℂ) = 1 := by dsimp only [s₀]; ring
      have hc : Continuous (fun s : ℂ ↦ s + ((m + 1 : ℕ) : ℂ)) :=
        continuous_id'.add continuous_const
      simpa only [h1] using (hc.tendsto s₀).mono_left nhdsWithin_le_nhds
    have hres := riemannZeta_residue_one.comp hmap
    have hpol : Tendsto
        (fun s : ℂ ↦ -((((m + 1)! : ℂ)⁻¹) * ∏ i ∈ Finset.range m, (-s - (i : ℂ))))
        (𝓝[≠] s₀)
        (𝓝 (-((((m + 1)! : ℂ)⁻¹) * ∏ i ∈ Finset.range m, (-s₀ - (i : ℂ))))) :=
      (((differentiable_prod_neg_sub m).const_mul _).neg.continuous.tendsto s₀).mono_left
        nhdsWithin_le_nhds
    have hlim := hpol.mul hres
    have hval : -((((m + 1)! : ℂ)⁻¹) * ∏ i ∈ Finset.range m, (-s₀ - (i : ℂ))) * 1 =
        -(1 / ((m + 1 : ℕ) : ℂ)) := by
      have hs₀_neg : -s₀ = (m : ℂ) := by dsimp only [s₀]; push_cast; ring
      rw [mul_one, hs₀_neg, prod_range_sub_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hm_ne, hm1_ne]
    rw [hval] at hlim
    refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
    dsimp only [Function.comp_def]
    rw [hurwitzBinomCoeff_of_ne_zero_of_ne (Nat.succ_ne_zero m) hs,
      ringChoose_eq_inv_factorial_mul_prod (-s) (m + 1), Finset.prod_range_succ,
      show -s - (m : ℂ) = -(s + ((m + 1 : ℕ) : ℂ) - 1) by push_cast; ring]
    ring

/-- At $j = 0$, $c_0(s) = \zeta(s)$ is complex differentiable at every $s \ne 1$. -/
theorem differentiableAt_hurwitzBinomCoeff_zero {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (hurwitzBinomCoeff 0) s := by
  rw [funext hurwitzBinomCoeff_zero]
  exact differentiableAt_riemannZeta hs

/-- Unified differentiability of `HurwitzZeta.hurwitzBinomCoeff`: $c_j$ is complex differentiable
at $s$ whenever $j \ne 0$ or $s \ne 1$. -/
theorem differentiableAt_hurwitzBinomCoeff {j : ℕ} {s : ℂ} (h : j ≠ 0 ∨ s ≠ 1) :
    DifferentiableAt ℂ (hurwitzBinomCoeff j) s := by
  rcases eq_or_ne j 0 with rfl | hj
  · exact differentiableAt_hurwitzBinomCoeff_zero (h.resolve_left (by simp))
  · exact differentiable_hurwitzBinomCoeff_of_ne_zero hj s

/-- Adaptive binomial truncation order $K(s) = \lceil 2 - \mathrm{Re}(s) \rceil + 2$, ensuring
$K(s) \ge 2$ and $\mathrm{Re}(s) + K(s) \ge 4$. -/
noncomputable def complexHurwitzOrder (s : ℂ) : ℕ :=
  Nat.ceil (2 - s.re) + 2

/-- Definitional unfolding of `HurwitzZeta.complexHurwitzOrder`. -/
theorem complexHurwitzOrder_def (s : ℂ) :
    complexHurwitzOrder s = Nat.ceil (2 - s.re) + 2 := rfl

/-- The adaptive truncation order satisfies $2 \le K(s)$ for every $s \in \mathbb{C}$. -/
theorem two_le_complexHurwitzOrder (s : ℂ) : 2 ≤ complexHurwitzOrder s :=
  Nat.le_add_left 2 _

/-- The adaptive truncation order satisfies $4 \le \mathrm{Re}(s) + K(s)$ for every
$s \in \mathbb{C}$. -/
theorem four_le_re_add_complexHurwitzOrder (s : ℂ) :
    4 ≤ s.re + (complexHurwitzOrder s : ℝ) := by
  rw [complexHurwitzOrder_def]
  push_cast
  linarith [Nat.le_ceil (2 - s.re)]

/-- The complex-shift Hurwitz zeta function $\zeta(s, a)$ for $s, a \in \mathbb{C}$, defined
globally by binomial-Riemann-zeta Taylor subtraction of order `complexHurwitzOrder s`. -/
noncomputable def complexHurwitzZeta (s a : ℂ) : ℂ :=
  let K := complexHurwitzOrder s
  a ^ (-s) + (∑ j ∈ Finset.range K, hurwitzBinomCoeff j s * a ^ j) +
    ∑' n : ℕ+, ((((n : ℕ) : ℂ) + a) ^ (-s) -
      ∑ j ∈ Finset.range K, Ring.choose (-s) j * a ^ j * ((n : ℕ) : ℂ) ^ (-s - (j : ℂ)))

/-- Definitional unfolding of `HurwitzZeta.complexHurwitzZeta`. -/
theorem complexHurwitzZeta_def (s a : ℂ) :
    complexHurwitzZeta s a =
      let K := complexHurwitzOrder s
      a ^ (-s) + (∑ j ∈ Finset.range K, hurwitzBinomCoeff j s * a ^ j) +
        ∑' n : ℕ+, ((((n : ℕ) : ℂ) + a) ^ (-s) -
          ∑ j ∈ Finset.range K,
            Ring.choose (-s) j * a ^ j * ((n : ℕ) : ℂ) ^ (-s - (j : ℂ))) := rfl

end BinomialZeta

section OrderIndependenceAndAnalyticity

private noncomputable def hurwitzRemTerm (M : ℕ) (s a : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + a) ^ (-s) -
    ∑ j ∈ Finset.range M, Ring.choose (-s) j * a ^ j * (n : ℂ) ^ (-s - (j : ℂ))

private lemma prod_range_add_one_eq_factorial_mul_choose (N j : ℕ) :
    (∏ i ∈ Finset.range j, ((N : ℝ) + 1 + (i : ℝ))) = (j ! : ℝ) * ((N + j).choose N : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have h1 : (N + j).choose N = (N + j).choose j := by
      simpa [add_comm] using (Nat.choose_symm_add (a := j) (b := N)).symm
    have h2 : (N + (j + 1)).choose N = (N + j + 1).choose (j + 1) := by
      simpa [add_comm, add_assoc] using (Nat.choose_symm_add (a := j + 1) (b := N)).symm
    have hchoose : (j + 1) * (N + (j + 1)).choose N = (N + j + 1) * (N + j).choose N := by
      rw [h1, h2, mul_comm (j + 1), ← Nat.add_one_mul_choose_eq (N + j) j]
    have hcast : ((j + 1 : ℕ) : ℝ) * ((N + (j + 1)).choose N : ℝ) =
        ((N + j + 1 : ℕ) : ℝ) * ((N + j).choose N : ℝ) := by exact_mod_cast hchoose
    calc (j ! : ℝ) * ((N + j).choose N : ℝ) * ((N : ℝ) + 1 + (j : ℝ))
        = (j ! : ℝ) * (((N + j + 1 : ℕ) : ℝ) * ((N + j).choose N : ℝ)) := by push_cast; ring
      _ = (j ! : ℝ) * (((j + 1 : ℕ) : ℝ) * ((N + (j + 1)).choose N : ℝ)) := by rw [← hcast]
      _ = (((j + 1) * j ! : ℕ) : ℝ) * ((N + (j + 1)).choose N : ℝ) := by push_cast; ring

private lemma norm_ringChoose_neg_le_choose {s : ℂ} {N : ℕ} (hs : ‖s‖ ≤ (N : ℝ)) (j : ℕ) :
    ‖Ring.choose (-s) j‖ ≤ ((N + j).choose N : ℝ) := by
  rw [ringChoose_eq_inv_factorial_mul_prod, norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
  have hprod : (∏ i ∈ Finset.range j, ‖-s - (i : ℂ)‖) ≤
      ∏ i ∈ Finset.range j, ((N : ℝ) + 1 + (i : ℝ)) := by
    gcongr with i
    calc ‖-s - (i : ℂ)‖ = ‖s + (i : ℂ)‖ := by rw [← norm_neg]; ring_nf
      _ ≤ ‖s‖ + ‖(i : ℂ)‖ := norm_add_le _ _
      _ = ‖s‖ + (i : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ (N : ℝ) + 1 + (i : ℝ) := by linarith
  calc ((j ! : ℝ)⁻¹) * ∏ i ∈ Finset.range j, ‖-s - (i : ℂ)‖
      ≤ ((j ! : ℝ)⁻¹) * ∏ i ∈ Finset.range j, ((N : ℝ) + 1 + (i : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((j ! : ℝ)⁻¹) * ((j ! : ℝ) * ((N + j).choose N : ℝ)) := by
        rw [prod_range_add_one_eq_factorial_mul_choose]
    _ = ((N + j).choose N : ℝ) := by
        have hne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp [hne]

private lemma hasSum_choose_mul_half_pow (N : ℕ) :
    HasSum (fun j : ℕ ↦ ((N + j).choose N : ℝ) * (1 / 2 : ℝ) ^ j) ((2 : ℝ) ^ (N + 1)) := by
  have heball : (1 / 2 : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simp only [Metric.mem_ball, dist_zero_right]
    norm_num
  have hfp := (Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero N).hasSum heball
  have hre := Complex.hasSum_re hfp
  have hval : (1 / (1 - (1 / 2 : ℂ)) ^ (N + 1)).re = (2 : ℝ) ^ (N + 1) := by
    have h1 : (1 : ℂ) / (1 - (1 / 2 : ℂ)) ^ (N + 1) = (2 : ℂ) ^ (N + 1) := by
      rw [show (1 : ℂ) - 1 / 2 = (2 : ℂ)⁻¹ by norm_num, inv_pow, one_div, inv_inv]
    rw [h1, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [zero_add, hval] at hre
  refine hre.congr_fun fun j ↦ ?_
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  have hcast : ((1 / 2 : ℂ) ^ j * ((N + j).choose N : ℂ)) =
      ((((N + j).choose N : ℝ) * (1 / 2 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]

private lemma norm_one_add_cpow_sub_sum_le (M N : ℕ) {s z : ℂ} (hs : ‖s‖ ≤ (N : ℝ))
    (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 + z) ^ (-s) - ∑ j ∈ Finset.range M, Ring.choose (-s) j * z ^ j‖ ≤
      (2 : ℝ) ^ (M + N + 1) * ‖z‖ ^ M := by
  have hz_eball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    linarith
  have hbin : HasSum (fun j : ℕ ↦ Ring.choose (-s) j * z ^ j) ((1 + z) ^ (-s)) := by
    have h0 := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hz_eball
    rw [zero_add] at h0
    refine h0.congr_fun fun j ↦ ?_
    simp [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm]
  have htail := (hasSum_nat_add_iff' M).mpr hbin
  have htail_dom := (hasSum_nat_add_iff' M).mpr (hasSum_choose_mul_half_pow N)
  have hdom : Summable (fun k : ℕ ↦
      ((2 : ℝ) ^ M * ‖z‖ ^ M) * (((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M))) :=
    htail_dom.summable.mul_left _
  have hpt : ∀ k : ℕ, ‖Ring.choose (-s) (k + M) * z ^ (k + M)‖ ≤
      ((2 : ℝ) ^ M * ‖z‖ ^ M) * (((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M)) := by
    intro k
    rw [norm_mul, norm_pow, pow_add ‖z‖ k M, pow_add (1 / 2 : ℝ) k M]
    have h1 := norm_ringChoose_neg_le_choose hs (k + M)
    have h2 : ‖z‖ ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
    have hhalf : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
    calc ‖Ring.choose (-s) (k + M)‖ * (‖z‖ ^ k * ‖z‖ ^ M)
        = (‖Ring.choose (-s) (k + M)‖ * ‖z‖ ^ k) * ‖z‖ ^ M := by ring
      _ ≤ (((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ k) * ‖z‖ ^ M :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
            le_rfl (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ M * ‖z‖ ^ M) *
            (((N + (k + M)).choose N : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ M)) := by
          linear_combination -(((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ k * ‖z‖ ^ M) * hhalf
  have htsum_le : (∑' k : ℕ, ((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M)) ≤
      (2 : ℝ) ^ (N + 1) := by
    rw [htail_dom.tsum_eq]
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range M, ((N + i).choose N : ℝ) * (1 / 2 : ℝ) ^ i :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖Ring.choose (-s) (k + M) * z ^ (k + M)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
  rw [← htail.tsum_eq]
  calc ‖∑' k : ℕ, Ring.choose (-s) (k + M) * z ^ (k + M)‖
      ≤ ∑' k : ℕ, ‖Ring.choose (-s) (k + M) * z ^ (k + M)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ((2 : ℝ) ^ M * ‖z‖ ^ M) *
          (((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M)) := hnorm_sum.tsum_le_tsum hpt hdom
    _ = ((2 : ℝ) ^ M * ‖z‖ ^ M) *
          ∑' k : ℕ, ((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M) := tsum_mul_left
    _ ≤ ((2 : ℝ) ^ M * ‖z‖ ^ M) * (2 : ℝ) ^ (N + 1) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (2 : ℝ) ^ (M + N + 1) * ‖z‖ ^ M := by
        rw [show M + N + 1 = M + (N + 1) by omega, pow_add (2 : ℝ) M (N + 1)]; ring

private lemma hurwitzRemTerm_eq_mul {n : ℕ} (hn : 0 < n) (M : ℕ) (s a : ℂ) :
    hurwitzRemTerm M s a n = (n : ℂ) ^ (-s) *
      ((1 + a / (n : ℂ)) ^ (-s) -
        ∑ j ∈ Finset.range M, Ring.choose (-s) j * (a / (n : ℂ)) ^ j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hadd : (n : ℂ) + a = ((n : ℝ) : ℂ) * (1 + a / (n : ℂ)) := by
    rw [Complex.ofReal_natCast, mul_add, mul_one, mul_div_cancel₀ _ hn_ne]
  have hcpow : ((n : ℂ) + a) ^ (-s) = (n : ℂ) ^ (-s) * (1 + a / (n : ℂ)) ^ (-s) := by
    rw [hadd, Complex.ofReal_mul_cpow hn_pos.le, Complex.ofReal_natCast]
  rw [hurwitzRemTerm, hcpow, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cpow_sub _ _ hn_ne, cpow_natCast, div_pow]
  ring

private lemma norm_hurwitzRemTerm_le (M N : ℕ) {s a : ℂ} (hs : ‖s‖ ≤ (N : ℝ))
    {n : ℕ} (hn : 0 < n) (hna : 2 * ‖a‖ ≤ (n : ℝ)) :
    ‖hurwitzRemTerm M s a n‖ ≤
      ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * (n : ℝ) ^ (-(s.re + (M : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz : ‖a / (n : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn_pos]; linarith
  rw [hurwitzRemTerm_eq_mul hn M s a, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
  have hrem := norm_one_add_cpow_sub_sum_le M N hs hz
  rw [norm_div, Complex.norm_natCast, div_pow] at hrem
  calc (n : ℝ) ^ (-s.re) *
        ‖(1 + a / (n : ℂ)) ^ (-s) - ∑ j ∈ Finset.range M, Ring.choose (-s) j * (a / (n : ℂ)) ^ j‖
      ≤ (n : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (M + N + 1) * (‖a‖ ^ M / (n : ℝ) ^ M)) :=
        mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg hn_pos.le _)
    _ = ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * ((n : ℝ) ^ (-s.re) * ((n : ℝ) ^ M)⁻¹) := by
        rw [div_eq_mul_inv]; ring
    _ = ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * (n : ℝ) ^ (-(s.re + (M : ℝ))) := by
        rw [← Real.rpow_natCast (n : ℝ) M, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
          neg_add]

private lemma summable_nat_rpow_neg_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ (-σ)) := by
  simpa only [one_div, Real.rpow_neg (Nat.cast_nonneg _)] using
    Real.summable_one_div_nat_rpow.mpr hσ

/-- For any $M \in \mathbb{N}$, $s \in \mathbb{C}$ with $\mathrm{Re}(s) + M > 1$, and any
$a \in \mathbb{C}$, the $M$-th binomial remainder series of $\zeta(s, a)$ over $\mathbb{N}_+$ is
norm-summable. -/
theorem summable_norm_complexHurwitzRem {M : ℕ} {s : ℂ} (hM : 1 < s.re + (M : ℝ)) (a : ℂ) :
    Summable (fun n : ℕ+ ↦
      ‖(((n : ℕ) : ℂ) + a) ^ (-s) -
        ∑ j ∈ Finset.range M, Ring.choose (-s) j * a ^ j * ((n : ℕ) : ℂ) ^ (-s - (j : ℂ))‖) := by
  change Summable (fun n : ℕ+ ↦ ‖hurwitzRemTerm M s a n‖)
  refine (summable_pnat_iff_summable_nat
    (f := fun k : ℕ ↦ ‖hurwitzRemTerm M s a k‖)).mpr ?_
  set N : ℕ := Nat.ceil ‖s‖
  set L : ℕ := Nat.ceil (2 * ‖a‖) + 1
  rw [← summable_nat_add_iff L]
  have hdom : Summable (fun m : ℕ ↦
      ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * ((m + L : ℕ) : ℝ) ^ (-(s.re + (M : ℝ)))) :=
    ((summable_nat_add_iff L).mpr (summable_nat_rpow_neg_of_one_lt hM)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
  refine norm_hurwitzRemTerm_le M N (Nat.le_ceil ‖s‖) (by dsimp only [L]; omega) ?_
  have hL : 2 * ‖a‖ ≤ (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Nat.le_ceil (2 * ‖a‖)]
  exact hL.trans (by exact_mod_cast Nat.le_add_left L m)

/-- Summability of the $M$-th binomial remainder series of $\zeta(s, a)$ over $\mathbb{N}_+$
whenever $\mathrm{Re}(s) + M > 1$. -/
theorem summable_complexHurwitzRem {M : ℕ} {s : ℂ} (hM : 1 < s.re + (M : ℝ)) (a : ℂ) :
    Summable (fun n : ℕ+ ↦
      ((((n : ℕ) : ℂ) + a) ^ (-s) -
        ∑ j ∈ Finset.range M, Ring.choose (-s) j * a ^ j * ((n : ℕ) : ℂ) ^ (-s - (j : ℂ)))) :=
  (summable_norm_complexHurwitzRem hM a).of_norm

private lemma tsum_pnat_cpow_neg_eq_riemannZeta {w : ℂ} (hw : 1 < w.re) :
    (∑' n : ℕ+, ((n : ℕ) : ℂ) ^ (-w)) = riemannZeta w := by
  rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ (k : ℂ) ^ (-w)),
    zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  refine tsum_congr fun n ↦ ?_
  rw [one_div, cpow_neg, Nat.cast_add, Nat.cast_one]

private lemma complexHurwitzFixed_succ_eq {M : ℕ} {s : ℂ} (hM : 1 < s.re + (M : ℝ)) (a : ℂ) :
    a ^ (-s) + (∑ j ∈ Finset.range (M + 1), hurwitzBinomCoeff j s * a ^ j) +
      (∑' n : ℕ+, hurwitzRemTerm (M + 1) s a n) =
    a ^ (-s) + (∑ j ∈ Finset.range M, hurwitzBinomCoeff j s * a ^ j) +
      (∑' n : ℕ+, hurwitzRemTerm M s a n) := by
  have hM' : 1 < s.re + ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hsM : Summable (fun n : ℕ+ ↦ hurwitzRemTerm M s a n) := summable_complexHurwitzRem hM a
  have hsM1 : Summable (fun n : ℕ+ ↦ hurwitzRemTerm (M + 1) s a n) :=
    summable_complexHurwitzRem hM' a
  have hw : 1 < (s + (M : ℂ)).re := by simpa using hM
  have hterm : Summable (fun n : ℕ+ ↦
      Ring.choose (-s) M * a ^ M * ((n : ℕ) : ℂ) ^ (-s - (M : ℂ))) := by
    have hdiff : (fun n : ℕ+ ↦ Ring.choose (-s) M * a ^ M * ((n : ℕ) : ℂ) ^ (-s - (M : ℂ))) =
        fun n : ℕ+ ↦ hurwitzRemTerm M s a n - hurwitzRemTerm (M + 1) s a n := by
      ext n; simp only [hurwitzRemTerm, Finset.sum_range_succ]; ring
    rw [hdiff]
    exact hsM.sub hsM1
  have htsum_diff : (∑' n : ℕ+, hurwitzRemTerm (M + 1) s a n) =
      (∑' n : ℕ+, hurwitzRemTerm M s a n) -
        ∑' n : ℕ+, Ring.choose (-s) M * a ^ M * ((n : ℕ) : ℂ) ^ (-s - (M : ℂ)) := by
    have heq : (fun n : ℕ+ ↦ hurwitzRemTerm (M + 1) s a n) =
        fun n : ℕ+ ↦ hurwitzRemTerm M s a n -
          Ring.choose (-s) M * a ^ M * ((n : ℕ) : ℂ) ^ (-s - (M : ℂ)) := by
      ext n; simp only [hurwitzRemTerm, Finset.sum_range_succ]; ring
    rw [heq, hsM.tsum_sub hterm]
  have hcoeff : hurwitzBinomCoeff M s * a ^ M =
      ∑' n : ℕ+, Ring.choose (-s) M * a ^ M * ((n : ℕ) : ℂ) ^ (-s - (M : ℂ)) := by
    have hexp : ∀ n : ℕ+, ((n : ℕ) : ℂ) ^ (-s - (M : ℂ)) = ((n : ℕ) : ℂ) ^ (-(s + (M : ℂ))) :=
      fun _ ↦ by congr 1; ring
    simp_rw [hexp]
    rw [tsum_mul_left, tsum_pnat_cpow_neg_eq_riemannZeta hw]
    rcases eq_or_ne M 0 with rfl | hM0
    · simp
    · have hs_ne : s ≠ 1 - (M : ℂ) := fun heq ↦ by
        have hre : s.re = 1 - (M : ℝ) := by rw [heq]; simp
        linarith
      rw [hurwitzBinomCoeff_of_ne_zero_of_ne hM0 hs_ne]; ring
  rw [Finset.sum_range_succ, htsum_diff, hcoeff]
  ring

/-- **Order-independence of `HurwitzZeta.complexHurwitzZeta`**: for ANY truncation order
$M \in \mathbb{N}$ with $\mathrm{Re}(s) + M > 1$ and ANY $a \in \mathbb{C}$, $\zeta(s, a)$ agrees
with the $M$-term binomial-zeta formula. -/
theorem complexHurwitzZeta_eq_of_one_lt_re_add {M : ℕ} {s : ℂ} (hM : 1 < s.re + (M : ℝ))
    (a : ℂ) :
    complexHurwitzZeta s a =
      a ^ (-s) + (∑ j ∈ Finset.range M, hurwitzBinomCoeff j s * a ^ j) +
        ∑' n : ℕ+, ((((n : ℕ) : ℂ) + a) ^ (-s) -
          ∑ j ∈ Finset.range M, Ring.choose (-s) j * a ^ j * ((n : ℕ) : ℂ) ^ (-s - (j : ℂ))) := by
  have hstep : ∀ (A : ℕ), 1 < s.re + (A : ℝ) → ∀ d : ℕ,
      a ^ (-s) + (∑ j ∈ Finset.range (A + d), hurwitzBinomCoeff j s * a ^ j) +
        (∑' n : ℕ+, hurwitzRemTerm (A + d) s a n) =
      a ^ (-s) + (∑ j ∈ Finset.range A, hurwitzBinomCoeff j s * a ^ j) +
        (∑' n : ℕ+, hurwitzRemTerm A s a n) := by
    intro A hA d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, complexHurwitzFixed_succ_eq (by push_cast; linarith) a, ih]
  set K := complexHurwitzOrder s
  have hK : 1 < s.re + (K : ℝ) := by linarith [four_le_re_add_complexHurwitzOrder s]
  rw [complexHurwitzZeta_def]
  change a ^ (-s) + (∑ j ∈ Finset.range K, hurwitzBinomCoeff j s * a ^ j) +
      (∑' n : ℕ+, hurwitzRemTerm K s a n) =
    a ^ (-s) + (∑ j ∈ Finset.range M, hurwitzBinomCoeff j s * a ^ j) +
      (∑' n : ℕ+, hurwitzRemTerm M s a n)
  rcases le_total M K with hMK | hKM
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hMK
    rw [hd]; exact hstep M hM d
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hKM
    rw [hd]; exact (hstep K hK d).symm

/-- **Dirichlet series on $\mathrm{Re}(s) > 1$**: for all $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 1$ and all $a \in \mathbb{C}$, $\sum_{n=0}^{\infty} (n + a)^{-s}$ converges to
`complexHurwitzZeta s a`. -/
theorem hasSum_complexHurwitzZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) (a : ℂ) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + a) ^ (-s)) (complexHurwitzZeta s a) := by
  have hM0 : 1 < s.re + ((0 : ℕ) : ℝ) := by simpa using hs
  have heq := complexHurwitzZeta_eq_of_one_lt_re_add hM0 a
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, sub_zero] at heq
  have hpnat : Summable (fun n : ℕ+ ↦ (((n : ℕ) : ℂ) + a) ^ (-s)) := by
    simpa using summable_complexHurwitzRem hM0 a
  have hsucc : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) + a) ^ (-s))
      (∑' n : ℕ+, (((n : ℕ) : ℂ) + a) ^ (-s)) :=
    hasSum_pnat_iff_hasSum_succ (f := fun k : ℕ ↦ ((k : ℂ) + a) ^ (-s)).mp hpnat.hasSum
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_add, heq,
    add_sub_cancel_left]
  exact hsucc

/-- `tsum` form of the Dirichlet series on $\mathrm{Re}(s) > 1$:
`complexHurwitzZeta s a = ∑' n : ℕ, ((n : ℂ) + a) ^ (-s)`. -/
theorem complexHurwitzZeta_eq_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) (a : ℂ) :
    complexHurwitzZeta s a = ∑' n : ℕ, ((n : ℂ) + a) ^ (-s) :=
  (hasSum_complexHurwitzZeta_of_one_lt_re hs a).tsum_eq.symm

private lemma differentiable_cpow_neg_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ z ^ (-s)) := by
  simp_rw [cpow_def_of_ne_zero hz]
  exact (differentiable_id.neg.const_mul _).cexp

private lemma differentiable_hurwitzRemTerm_of_ne_zero {n : ℕ} (hn : 0 < n) {a : ℂ}
    (ha : (n : ℂ) + a ≠ 0) (M : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ hurwitzRemTerm M s a n) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (differentiable_cpow_neg_of_ne_zero ha).sub (Differentiable.fun_sum fun j _ ↦ ?_)
  have hpow : Differentiable ℂ (fun s : ℂ ↦ (n : ℂ) ^ (-s - (j : ℂ))) := by
    simp_rw [cpow_def_of_ne_zero hn_ne]
    exact ((differentiable_id.neg.sub_const (j : ℂ)).const_mul _).cexp
  exact ((differentiable_ringChoose_neg j).mul_const (a ^ j)).mul hpow

private lemma differentiableAt_sum_pnat_hurwitzRemTerm {M : ℕ} {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) {s₀ : ℂ} (hs₀ : 1 < s₀.re + (M : ℝ)) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∑' n : ℕ+, hurwitzRemTerm M w a n) s₀ := by
  set σ₀ : ℝ := (1 + (s₀.re + (M : ℝ))) / 2 - (M : ℝ)
  set N : ℕ := Nat.ceil (‖s₀‖ + 1)
  set L : ℕ := Nat.ceil (2 * ‖a‖) + 1
  let V : Set ℂ := {w : ℂ | σ₀ < w.re ∧ ‖w‖ < (N : ℝ)}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs₀V : s₀ ∈ V := ⟨by dsimp only [σ₀]; linarith,
    lt_of_lt_of_le (by linarith) (Nat.le_ceil (‖s₀‖ + 1))⟩
  have hσ₀M : 1 < σ₀ + (M : ℝ) := by dsimp only [σ₀]; linarith
  have hcongr : EqOn (fun w : ℂ ↦ ∑' n : ℕ+, hurwitzRemTerm M w a n)
      (fun w : ℂ ↦ (∑ k ∈ Finset.range L, hurwitzRemTerm M w a (k + 1)) +
        ∑' m : ℕ, hurwitzRemTerm M w a (m + L + 1)) V := by
    intro w hw
    dsimp only
    have hwM : 1 < w.re + (M : ℝ) := by linarith [hw.1, hσ₀M]
    have hsum : Summable (fun k : ℕ ↦ hurwitzRemTerm M w a (k + 1)) :=
      summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ hurwitzRemTerm M w a k).mp
        (summable_complexHurwitzRem hwM a)
    have hshift := hsum.sum_add_tsum_nat_add L
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ hurwitzRemTerm M w a k), ← hshift]
  have hfin : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑ k ∈ Finset.range L, hurwitzRemTerm M w a (k + 1)) s₀ :=
    DifferentiableAt.fun_sum fun k _ ↦
      differentiable_hurwitzRemTerm_of_ne_zero (Nat.succ_pos k) (ha (k + 1)) M s₀
  let u : ℕ → ℝ := fun m ↦
    ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * ((m + L + 1 : ℕ) : ℝ) ^ (-(σ₀ + (M : ℝ)))
  have hu : Summable u :=
    ((summable_nat_add_iff (L + 1)).mpr (summable_nat_rpow_neg_of_one_lt hσ₀M)).mul_left _
  have htail_diff : ∀ m : ℕ,
      DifferentiableOn ℂ (fun w : ℂ ↦ hurwitzRemTerm M w a (m + L + 1)) V := fun m ↦
    (differentiable_hurwitzRemTerm_of_ne_zero (by omega) (ha (m + L + 1)) M).differentiableOn
  have htail_le : ∀ (m : ℕ) (w : ℂ), w ∈ V → ‖hurwitzRemTerm M w a (m + L + 1)‖ ≤ u m := by
    intro m w hw
    have h1 : ‖hurwitzRemTerm M w a (m + L + 1)‖ ≤
        ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * ((m + L + 1 : ℕ) : ℝ) ^ (-(w.re + (M : ℝ))) := by
      refine norm_hurwitzRemTerm_le M N hw.2.le (by omega) ?_
      have hL : 2 * ‖a‖ ≤ (L : ℝ) := by
        dsimp only [L]; push_cast; linarith [Nat.le_ceil (2 * ‖a‖)]
      exact hL.trans (by exact_mod_cast (by omega : L ≤ m + L + 1))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m + L + 1))
      (by linarith [hw.1])
  have htail : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑' m : ℕ, hurwitzRemTerm M w a (m + L + 1)) s₀ :=
    (Complex.differentiableOn_tsum_of_summable_norm hu htail_diff hV_open htail_le).differentiableAt
      (hV_open.mem_nhds hs₀V)
  exact (hfin.add htail).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hs₀V) hcongr)

/-- **Holomorphy of `HurwitzZeta.complexHurwitzZeta` in $s$**: whenever $a \notin -\mathbb{N}$
($\forall n \in \mathbb{N}, n + a \ne 0$) and $s \ne 1$, $w \mapsto \zeta(w, a)$ is complex
differentiable at $s$. -/
theorem differentiableAt_complexHurwitzZeta {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0)
    {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w ↦ complexHurwitzZeta w a) s := by
  set M : ℕ := complexHurwitzOrder s
  have hM : 1 < s.re + (M : ℝ) := by linarith [four_le_re_add_complexHurwitzOrder s]
  let U : Set ℂ := {w : ℂ | 1 < w.re + (M : ℝ)}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)
  have hsU : s ∈ U := hM
  have hcongr : EqOn (fun w ↦ complexHurwitzZeta w a)
      (fun w ↦ a ^ (-w) + (∑ j ∈ Finset.range M, hurwitzBinomCoeff j w * a ^ j) +
        ∑' n : ℕ+, hurwitzRemTerm M w a n) U :=
    fun w hw ↦ complexHurwitzZeta_eq_of_one_lt_re_add hw a
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ a ^ (-w)) s :=
    differentiable_cpow_neg_of_ne_zero ha0 s
  have hd2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑ j ∈ Finset.range M, hurwitzBinomCoeff j w * a ^ j) s :=
    DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_hurwitzBinomCoeff (Or.inr hs)).mul_const (a ^ j)
  have hd3 := differentiableAt_sum_pnat_hurwitzRemTerm ha hM
  exact ((hd1.add hd2).add hd3).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hsU) hcongr)

/-- Holomorphy of `HurwitzZeta.complexHurwitzZeta` in $s$ on $\mathbb{C} \setminus \{1\}$ for every
$a \in \mathbb{C}$ in the open right half-plane $\mathrm{Re}(a) > 0$. -/
theorem differentiableAt_complexHurwitzZeta_of_re_pos {a : ℂ} (ha : 0 < a.re)
    {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w ↦ complexHurwitzZeta w a) s := by
  refine differentiableAt_complexHurwitzZeta (fun n h ↦ ?_) hs
  have hre : ((n : ℂ) + a).re = (n : ℝ) + a.re := by simp
  have h0 : ((n : ℂ) + a).re = 0 := by rw [h, zero_re]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Simple-pole residue at $s = 1$**: whenever $\forall n \in \mathbb{N}, n + a \ne 0$,
$\lim_{s \to 1,\, s \ne 1} (s - 1)\,\zeta(s, a) = 1$. -/
theorem complexHurwitzZeta_residue_one {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    Tendsto (fun s ↦ (s - 1) * complexHurwitzZeta s a) (𝓝[≠] 1) (𝓝 1) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  let g : ℂ → ℂ := fun w ↦ a ^ (-w) + ∑' n : ℕ+, hurwitzRemTerm 1 w a n
  have hg_diff : DifferentiableAt ℂ g 1 :=
    (differentiable_cpow_neg_of_ne_zero ha0 1).add
      (differentiableAt_sum_pnat_hurwitzRemTerm (M := 1) ha (by norm_num))
  have hg_lim : Tendsto (fun s : ℂ ↦ (s - 1) * g s) (𝓝[≠] 1) (𝓝 0) := by
    have h0 : ((1 : ℂ) - 1) * g 1 = 0 := by simp
    rw [← h0]
    exact (((continuous_id'.sub continuous_const).tendsto 1).mul
      hg_diff.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hsum := riemannZeta_residue_one.add hg_lim
  rw [add_zero] at hsum
  have hU_mem : {w : ℂ | 1 < w.re + ((1 : ℕ) : ℝ)} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds
      (by norm_num)
  refine hsum.congr' (eventually_nhdsWithin_iff.mpr (eventually_of_mem hU_mem fun s hs _ ↦ ?_))
  dsimp only
  rw [complexHurwitzZeta_eq_of_one_lt_re_add hs a]
  simp only [Finset.range_one, Finset.sum_singleton, hurwitzBinomCoeff_zero, pow_zero, mul_one, g,
    hurwitzRemTerm]
  ring

private lemma hasDerivAt_cpow_neg_of_ne_zero {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ z ^ (-w)) (-(z ^ (-s) * Complex.log z)) s := by
  have h : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.log z * (-w)))
      (Complex.exp (Complex.log z * (-s)) * (Complex.log z * (-1))) s :=
    ((hasDerivAt_id s).neg.const_mul (Complex.log z)).cexp
  have hfun : (fun w : ℂ ↦ Complex.exp (Complex.log z * (-w))) = fun w : ℂ ↦ z ^ (-w) := by
    ext w; exact (cpow_def_of_ne_zero hz (-w)).symm
  rw [hfun, ← cpow_def_of_ne_zero hz (-s)] at h
  exact h.congr_deriv (by ring)

/-- **Termwise `HasSum` for $-\partial_s \zeta(s, a)$ on $\mathrm{Re}(s) > 1$** when
$\forall n \in \mathbb{N}, n + a \ne 0$. -/
theorem hasSum_neg_deriv_complexHurwitzZeta_of_one_lt_re {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + a) ^ (-s) * Complex.log ((n : ℂ) + a))
      (-deriv (fun w ↦ complexHurwitzZeta w a) s) := by
  set σ₀ : ℝ := (1 + s.re) / 2
  set σ₁ : ℝ := s.re + 1
  set B : ℝ := |s.im| + 1
  let U : Set ℂ := {w : ℂ | σ₀ < w.re ∧ w.re < σ₁ ∧ |w.im| < B}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hsU : s ∈ U := ⟨by dsimp only [σ₀]; linarith, by dsimp only [σ₁]; linarith,
    by dsimp only [B]; linarith⟩
  have hσ₀ : 1 < σ₀ := by dsimp only [σ₀]; linarith
  let u : ℕ → ℝ := fun n ↦ Real.exp (π * B) *
    max (‖(n : ℂ) + a‖ ^ (-σ₀)) (‖(n : ℂ) + a‖ ^ (-σ₁))
  have hu : Summable u := by
    set L : ℕ := Nat.ceil (2 * ‖a‖) + 2
    rw [← summable_nat_add_iff L]
    have hdom : Summable (fun m : ℕ ↦
        (Real.exp (π * B) * (2 : ℝ) ^ σ₀) * ((m + L : ℕ) : ℝ) ^ (-σ₀)) :=
      ((summable_nat_add_iff L).mpr (summable_nat_rpow_neg_of_one_lt hσ₀)).mul_left _
    refine Summable.of_nonneg_of_le (fun m ↦ by
        dsimp only [u]; exact mul_nonneg (Real.exp_pos _).le
          (le_trans (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)))
      (fun m ↦ ?_) hdom
    dsimp only [u]
    set n : ℕ := m + L
    have hL_ge : 2 * ‖a‖ + 2 ≤ (n : ℝ) := by
      have h1 : 2 * ‖a‖ + 2 ≤ (L : ℝ) := by
        dsimp only [L]; push_cast; linarith [Nat.le_ceil (2 * ‖a‖)]
      exact h1.trans (by exact_mod_cast Nat.le_add_left L m)
    have hnorm_ge : (n : ℝ) / 2 ≤ ‖(n : ℂ) + a‖ := by
      have htri := norm_add_le ((n : ℂ) + a) (-a)
      rw [add_neg_cancel_right, norm_neg, Complex.norm_natCast] at htri
      linarith
    have hge1 : 1 ≤ ‖(n : ℂ) + a‖ := by linarith [norm_nonneg a]
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le hge1 (by dsimp only [σ₀, σ₁]; linarith))]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [norm_nonneg a]
    have hrpow : ‖(n : ℂ) + a‖ ^ (-σ₀) ≤ (2 : ℝ) ^ σ₀ * (n : ℝ) ^ (-σ₀) := by
      calc ‖(n : ℂ) + a‖ ^ (-σ₀)
          ≤ ((n : ℝ) / 2) ^ (-σ₀) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge (by linarith)
        _ = (2 : ℝ) ^ σ₀ * (n : ℝ) ^ (-σ₀) := by
            rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    calc Real.exp (π * B) * ‖(n : ℂ) + a‖ ^ (-σ₀)
        ≤ Real.exp (π * B) * ((2 : ℝ) ^ σ₀ * (n : ℝ) ^ (-σ₀)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
      _ = (Real.exp (π * B) * (2 : ℝ) ^ σ₀) * (n : ℝ) ^ (-σ₀) := by ring
  let F : ℕ → ℂ → ℂ := fun n w ↦ ((n : ℂ) + a) ^ (-w)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U :=
    fun n ↦ (differentiable_cpow_neg_of_ne_zero (ha n)).differentiableOn
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤ u n := by
    intro n w hw
    dsimp only [F, u]
    have hpos : 0 < ‖(n : ℂ) + a‖ := norm_pos_iff.mpr (ha n)
    rw [Complex.norm_cpow_of_ne_zero (ha n), neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg,
      mul_neg, neg_neg]
    have hexp : Real.exp (((n : ℂ) + a).arg * w.im) ≤ Real.exp (π * B) := by
      refine Real.exp_le_exp.mpr ?_
      calc ((n : ℂ) + a).arg * w.im
          ≤ |((n : ℂ) + a).arg * w.im| := le_abs_self _
        _ = |((n : ℂ) + a).arg| * |w.im| := abs_mul _ _
        _ ≤ π * B := mul_le_mul (Complex.abs_arg_le_pi _) hw.2.2.le (abs_nonneg _) Real.pi_pos.le
    have hrad : ‖(n : ℂ) + a‖ ^ (-w.re) ≤
        max (‖(n : ℂ) + a‖ ^ (-σ₀)) (‖(n : ℂ) + a‖ ^ (-σ₁)) := by
      rcases le_or_gt 1 ‖(n : ℂ) + a‖ with hge1 | hlt1
      · exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hw.1])).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le (by linarith [hw.2.1])).trans
          (le_max_right _ _)
    calc ‖(n : ℂ) + a‖ ^ (-w.re) * Real.exp (((n : ℂ) + a).arg * w.im)
        ≤ max (‖(n : ℂ) + a‖ ^ (-σ₀)) (‖(n : ℂ) + a‖ ^ (-σ₁)) * Real.exp (π * B) :=
          mul_le_mul hrad hexp (Real.exp_pos _).le
            (le_trans (Real.rpow_nonneg hpos.le _) (le_max_left _ _))
      _ = Real.exp (π * B) * max (‖(n : ℂ) + a‖ ^ (-σ₀)) (‖(n : ℂ) + a‖ ^ (-σ₁)) := mul_comm _ _
  have hderiv_sum := Complex.hasSum_deriv_of_summable_norm hu hF_diff hU_open hF_le hsU
  have heq_deriv : deriv (fun w : ℂ ↦ ∑' n : ℕ, F n w) s =
      deriv (fun w : ℂ ↦ complexHurwitzZeta w a) s := by
    refine Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hsU) ?_)
    intro w hw
    exact (complexHurwitzZeta_eq_tsum_of_one_lt_re (hσ₀.trans hw.1) a).symm
  rw [heq_deriv] at hderiv_sum
  refine hderiv_sum.neg.congr_fun fun n ↦ ?_
  rw [(hasDerivAt_cpow_neg_of_ne_zero (ha n) s).deriv, neg_neg]

/-- Summability of $\sum_{n=0}^{\infty} (n + a)^{-s} \log(n + a)$ on $\mathrm{Re}(s) > 1$ for all
$a \in \mathbb{C}$. -/
theorem summable_cpow_neg_mul_log_of_one_lt_re {s : ℂ} (hs : 1 < s.re) (a : ℂ) :
    Summable (fun n : ℕ ↦ ((n : ℂ) + a) ^ (-s) * Complex.log ((n : ℂ) + a)) := by
  set K : ℕ := Nat.ceil (-a.re) + 1
  have hre : 0 < a.re + (K : ℝ) := by
    dsimp only [K]; push_cast; linarith [Nat.le_ceil (-a.re)]
  have haK : ∀ n : ℕ, (n : ℂ) + (a + (K : ℂ)) ≠ 0 := fun n h ↦ by
    have h0 : ((n : ℂ) + (a + (K : ℂ))).re = 0 := by rw [h, zero_re]
    simp only [add_re, natCast_re] at h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum := (hasSum_neg_deriv_complexHurwitzZeta_of_one_lt_re haK hs).summable
  refine (summable_nat_add_iff K).mp (hsum.congr fun n ↦ ?_)
  have heq : (n : ℂ) + (a + (K : ℂ)) = ((n + K : ℕ) : ℂ) + a := by push_cast; ring
  rw [heq]

/-- **Termwise $s$-derivative of `HurwitzZeta.complexHurwitzZeta` on $\mathrm{Re}(s) > 1$**
whenever $\forall n \in \mathbb{N}, n + a \ne 0$. -/
theorem deriv_complexHurwitzZeta_of_one_lt_re {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0)
    {s : ℂ} (hs : 1 < s.re) :
    deriv (fun w ↦ complexHurwitzZeta w a) s =
      -∑' n : ℕ, ((n : ℂ) + a) ^ (-s) * Complex.log ((n : ℂ) + a) := by
  rw [(hasSum_neg_deriv_complexHurwitzZeta_of_one_lt_re ha hs).tsum_eq, neg_neg]

/-- Termwise $s$-derivative of `HurwitzZeta.complexHurwitzZeta` on $\mathrm{Re}(s) > 1$ for
$\mathrm{Re}(a) > 0$. -/
theorem deriv_complexHurwitzZeta_of_one_lt_re_of_re_pos {a : ℂ} (ha : 0 < a.re)
    {s : ℂ} (hs : 1 < s.re) :
    deriv (fun w ↦ complexHurwitzZeta w a) s =
      -∑' n : ℕ, ((n : ℂ) + a) ^ (-s) * Complex.log ((n : ℂ) + a) := by
  refine deriv_complexHurwitzZeta_of_one_lt_re (fun n h ↦ ?_) hs
  have h0 : ((n : ℂ) + a).re = 0 := by rw [h, zero_re]
  simp only [add_re, natCast_re] at h0
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma eq_of_differentiableAt_ne_one_of_eq_on_one_lt_re {f g : ℂ → ℂ}
    (hf : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s)
    (hg : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ g s)
    (heq : ∀ s : ℂ, 1 < s.re → f s = g s) {s : ℂ} (hs : s ≠ 1) :
    f s = g s := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) 1)
      |>.isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hf z hz).differentiableWithinAt)
      isOpen_compl_singleton)
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hg z hz).differentiableWithinAt)
      isOpen_compl_singleton)
    hpc h2 ?_ hs
  exact eventually_of_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re))
    fun z hz ↦ heq z hz

/-- **Bridge to Mathlib's `HurwitzZeta.hurwitzZeta`**: for every $x \in (0, 1]$ and $s \ne 1$,
`complexHurwitzZeta s (x : ℂ) = HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s`. -/
theorem complexHurwitzZeta_ofReal_eq_hurwitzZeta {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : s ≠ 1) :
    complexHurwitzZeta s (x : ℂ) = HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s := by
  refine eq_of_differentiableAt_ne_one_of_eq_on_one_lt_re
    (fun z hz ↦ differentiableAt_complexHurwitzZeta_of_re_pos (by simpa using hx.1) hz)
    (fun z hz ↦ HurwitzZeta.differentiableAt_hurwitzZeta (x : UnitAddCircle) hz)
    (fun z hz ↦ ?_) hs
  rw [complexHurwitzZeta_eq_tsum_of_one_lt_re hz (x : ℂ),
    ← (hasSum_hurwitzZeta_Ioc_of_one_lt_re hx hz).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [one_div, cpow_neg]
  push_cast
  rfl

private lemma hasSum_inv_succ_add_sub_inv_succ (a : ℂ) :
    HasSum (fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ) + (a + 1)) ^ (-(1 : ℂ)) -
      (((k + 1 : ℕ) : ℂ) + a) ^ (-(1 : ℂ))) (-((1 + a) ^ (-(1 : ℂ)))) := by
  have htele : ∀ N : ℕ, (∑ k ∈ Finset.range N,
      ((((k + 1 : ℕ) : ℂ) + (a + 1)) ^ (-(1 : ℂ)) -
        (((k + 1 : ℕ) : ℂ) + a) ^ (-(1 : ℂ)))) =
      (((N + 1 : ℕ) : ℂ) + a) ^ (-(1 : ℂ)) - (1 + a) ^ (-(1 : ℂ)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih,
        show ((N + 1 : ℕ) : ℂ) + (a + 1) = ((N + 1 + 1 : ℕ) : ℂ) + a by push_cast; ring]
      ring
  have htend0 : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ) + a) ^ (-(1 : ℂ))) atTop (𝓝 0) := by
    have hcomp := (Complex.tendsto_ofReal_add_cpow_neg a zero_lt_one).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Complex.ofReal_one, Complex.ofReal_natCast] using hcomp
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ((((k + 1 : ℕ) : ℂ) + (a + 1)) ^ (-(1 : ℂ)) -
        (((k + 1 : ℕ) : ℂ) + a) ^ (-(1 : ℂ))))
      atTop (𝓝 (-((1 + a) ^ (-(1 : ℂ))))) := by
    simp_rw [htele]; simpa using htend0.sub tendsto_const_nhds
  have hsum_diff : Summable (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℂ) + (a + 1)) ^ (-(1 : ℂ)) -
        (((k + 1 : ℕ) : ℂ) + a) ^ (-(1 : ℂ)))) := by
    have hs1 : Summable (fun k : ℕ ↦ hurwitzRemTerm 1 1 (a + 1) (k + 1)) :=
      summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ hurwitzRemTerm 1 1 (a + 1) k).mp
        (summable_complexHurwitzRem (M := 1) (by norm_num) (a + 1))
    have hs2 : Summable (fun k : ℕ ↦ hurwitzRemTerm 1 1 a (k + 1)) :=
      summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ hurwitzRemTerm 1 1 a k).mp
        (summable_complexHurwitzRem (M := 1) (by norm_num) a)
    refine (hs1.sub hs2).congr fun k ↦ ?_
    simp only [hurwitzRemTerm, Finset.range_one, Finset.sum_singleton, Ring.choose_zero_right,
      pow_zero, mul_one, Nat.cast_zero, sub_zero]
    ring
  exact (tendsto_nhds_unique hsum_diff.hasSum.tendsto_sum_nat htend) ▸ hsum_diff.hasSum

/-- Specialization at $a = 1$: `complexHurwitzZeta s 1 = riemannZeta s` for every $s \in \mathbb{C}$
(including $s = 1$). -/
@[simp, grind =]
theorem complexHurwitzZeta_one_right (s : ℂ) : complexHurwitzZeta s 1 = riemannZeta s := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [complexHurwitzZeta_eq_of_one_lt_re_add (M := 1) (by norm_num) 1]
    simp only [Finset.range_one, Finset.sum_singleton, hurwitzBinomCoeff_zero, pow_zero, mul_one,
      Ring.choose_zero_right, Nat.cast_zero, sub_zero, one_cpow, one_mul]
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ ((k : ℂ) + 1) ^ (-(1 : ℂ)) - (k : ℂ) ^ (-(1 : ℂ)))]
    have h0 := (hasSum_inv_succ_add_sub_inv_succ 0).tsum_eq
    simp only [zero_add, add_zero, one_cpow] at h0
    rw [h0]; ring
  · have h := complexHurwitzZeta_ofReal_eq_hurwitzZeta (x := 1) ⟨zero_lt_one, le_rfl⟩ hs
    rwa [Complex.ofReal_one, show ((1 : ℝ) : UnitAddCircle) = 0 by simp,
      HurwitzZeta.hurwitzZeta_zero] at h

/-- **Unit shift identity**: for all $a \in \mathbb{C}$ with $\forall n \in \mathbb{N},
n + a \ne 0$ and all $s \in \mathbb{C}$, $\zeta(s, a + 1) = \zeta(s, a) - a^{-s}$. -/
theorem complexHurwitzZeta_add_one {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (s : ℂ) :
    complexHurwitzZeta s (a + 1) = complexHurwitzZeta s a - a ^ (-s) := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [complexHurwitzZeta_eq_of_one_lt_re_add (M := 1) (by norm_num) (a + 1),
      complexHurwitzZeta_eq_of_one_lt_re_add (M := 1) (by norm_num) a]
    simp only [Finset.range_one, Finset.sum_singleton, hurwitzBinomCoeff_zero, pow_zero, mul_one,
      Ring.choose_zero_right, Nat.cast_zero, sub_zero, one_mul]
    rw [tsum_pnat_eq_tsum_succ
        (f := fun k : ℕ ↦ ((k : ℂ) + (a + 1)) ^ (-(1 : ℂ)) - (k : ℂ) ^ (-(1 : ℂ))),
      tsum_pnat_eq_tsum_succ
        (f := fun k : ℕ ↦ ((k : ℂ) + a) ^ (-(1 : ℂ)) - (k : ℂ) ^ (-(1 : ℂ)))]
    have hs1 : Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℂ) + (a + 1)) ^ (-(1 : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) := by
      simpa [hurwitzRemTerm] using
        summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ hurwitzRemTerm 1 1 (a + 1) k).mp
          (summable_complexHurwitzRem (M := 1) (by norm_num) (a + 1))
    have hs2 : Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℂ) + a) ^ (-(1 : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) := by
      simpa [hurwitzRemTerm] using
        summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ hurwitzRemTerm 1 1 a k).mp
          (summable_complexHurwitzRem (M := 1) (by norm_num) a)
    have hdiff := (hasSum_inv_succ_add_sub_inv_succ a).tsum_eq
    have heq_tsum : (∑' k : ℕ,
          ((((k + 1 : ℕ) : ℂ) + (a + 1)) ^ (-(1 : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)))) =
        -((1 + a) ^ (-(1 : ℂ))) + (∑' k : ℕ,
          ((((k + 1 : ℕ) : ℂ) + a) ^ (-(1 : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)))) := by
      refine sub_eq_iff_eq_add.mp ?_
      rw [← hs1.tsum_sub hs2, ← hdiff]
      exact tsum_congr fun k ↦ by ring
    rw [heq_tsum, add_comm a 1]
    ring
  · have ha1 : ∀ n : ℕ, (n : ℂ) + (a + 1) ≠ 0 := fun n ↦ by
      rw [show (n : ℂ) + (a + 1) = ((n + 1 : ℕ) : ℂ) + a by push_cast; ring]
      exact ha (n + 1)
    have ha0 : a ≠ 0 := by simpa using ha 0
    refine eq_of_differentiableAt_ne_one_of_eq_on_one_lt_re
      (fun z hz ↦ differentiableAt_complexHurwitzZeta ha1 hz)
      (fun z hz ↦ (differentiableAt_complexHurwitzZeta ha hz).sub
        (differentiable_cpow_neg_of_ne_zero ha0 z))
      (fun z hz ↦ ?_) hs
    change complexHurwitzZeta z (a + 1) = complexHurwitzZeta z a - a ^ (-z)
    have hsum := (hasSum_complexHurwitzZeta_of_one_lt_re hz a).summable
    rw [complexHurwitzZeta_eq_tsum_of_one_lt_re hz a,
      complexHurwitzZeta_eq_tsum_of_one_lt_re hz (a + 1), hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add]
    have htail : (∑' n : ℕ, (((n + 1 : ℕ) : ℂ) + a) ^ (-z)) =
        ∑' n : ℕ, ((n : ℂ) + (a + 1)) ^ (-z) :=
      tsum_congr fun n ↦ by congr 1; push_cast; ring
    rw [htail]; ring

end OrderIndependenceAndAnalyticity

section BernoulliAndReflection

private lemma hurwitzRemTerm_neg_nat_eq_zero (k : ℕ) (a : ℂ) (n : ℕ+) :
    hurwitzRemTerm (complexHurwitzOrder (-(k : ℂ))) (-(k : ℂ)) a n = 0 := by
  set K := complexHurwitzOrder (-(k : ℂ))
  have hK : k + 1 ≤ K := by
    have h4 := four_le_re_add_complexHurwitzOrder (-(k : ℂ))
    simp only [neg_re, natCast_re] at h4
    exact_mod_cast (by linarith : (k : ℝ) + 1 ≤ (K : ℝ))
  simp only [hurwitzRemTerm, neg_neg, cpow_natCast]
  have htrunc : (∑ j ∈ Finset.range K,
        Ring.choose (k : ℂ) j * a ^ j * ((n : ℕ) : ℂ) ^ ((k : ℂ) - (j : ℂ))) =
      ∑ j ∈ Finset.range (k + 1),
        Ring.choose (k : ℂ) j * a ^ j * ((n : ℕ) : ℂ) ^ ((k : ℂ) - (j : ℂ)) := by
    refine (Finset.sum_subset (Finset.range_mono hK) fun j _ hj ↦ ?_).symm
    have hkj : k < j := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hj))
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, zero_mul, zero_mul]
  rw [htrunc, add_comm ((n : ℕ) : ℂ) a, add_pow]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Ring.choose_natCast, ← Nat.cast_sub hj_le, cpow_natCast]
  ring

/-- **Values of `HurwitzZeta.complexHurwitzZeta` at non-positive integers**: for every
$k \in \mathbb{N}$ and ALL $a \in \mathbb{C}$,
$\zeta(-k, a) = -\frac{1}{k + 1} B_{k+1}(a)$. -/
theorem complexHurwitzZeta_neg_nat (k : ℕ) (a : ℂ) :
    complexHurwitzZeta (-(k : ℂ)) a =
      -1 / ((k : ℂ) + 1) * ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℂ)).eval a := by
  set K := complexHurwitzOrder (-(k : ℂ))
  have hK : k + 2 ≤ K := by
    have h4 := four_le_re_add_complexHurwitzOrder (-(k : ℂ))
    simp only [neg_re, natCast_re] at h4
    exact_mod_cast (by linarith : (k : ℝ) + 2 ≤ (K : ℝ))
  rw [complexHurwitzZeta_def]
  change a ^ (-(-(k : ℂ))) + (∑ j ∈ Finset.range K, hurwitzBinomCoeff j (-(k : ℂ)) * a ^ j) +
    (∑' n : ℕ+, hurwitzRemTerm K (-(k : ℂ)) a n) = _
  have hrem0 : (∑' n : ℕ+, hurwitzRemTerm K (-(k : ℂ)) a n) = 0 := by
    rw [← tsum_zero (α := ℂ) (β := ℕ+)]
    exact tsum_congr fun n ↦ hurwitzRemTerm_neg_nat_eq_zero k a n
  rw [hrem0, add_zero, neg_neg, cpow_natCast]
  have htrunc : (∑ j ∈ Finset.range K, hurwitzBinomCoeff j (-(k : ℂ)) * a ^ j) =
      ∑ j ∈ Finset.range (k + 2), hurwitzBinomCoeff j (-(k : ℂ)) * a ^ j := by
    refine (Finset.sum_subset (Finset.range_mono hK) fun j _ hj ↦ ?_).symm
    have hkj : k + 2 ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    have hs_ne : -(k : ℂ) ≠ 1 - (j : ℂ) := fun heq ↦ by
      have h2 : j = k + 1 := Nat.cast_injective (by push_cast; linear_combination heq :
        (j : ℂ) = ((k + 1 : ℕ) : ℂ))
      omega
    rw [hurwitzBinomCoeff_of_ne_zero_of_ne (by omega) hs_ne, neg_neg, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega : k < j), Nat.cast_zero, zero_mul, zero_mul]
  rw [htrunc, Finset.sum_range_succ]
  have hlast : hurwitzBinomCoeff (k + 1) (-(k : ℂ)) = -(1 / ((k : ℂ) + 1)) := by
    rw [hurwitzBinomCoeff_of_ne_zero_of_eq (Nat.succ_ne_zero k) (by push_cast; ring)]
    push_cast; rfl
  have hcoeff_lt : ∀ j ∈ Finset.range (k + 1),
      hurwitzBinomCoeff j (-(k : ℂ)) =
        (k.choose j : ℂ) * riemannZeta (-((k - j : ℕ) : ℂ)) := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have hs_ne : -(k : ℂ) ≠ 1 - (j : ℂ) := fun heq ↦ by
        have h2 : j = k + 1 := Nat.cast_injective (by push_cast; linear_combination heq :
          (j : ℂ) = ((k + 1 : ℕ) : ℂ))
        omega
      rw [hurwitzBinomCoeff_of_ne_zero_of_ne hj0 hs_ne, neg_neg, Ring.choose_natCast,
        show -(k : ℂ) + (j : ℂ) = -((k - j : ℕ) : ℂ) by rw [Nat.cast_sub hj_le]; ring]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff_lt j hj], hlast]
  rw [Polynomial.bernoulli_def (k + 1), Polynomial.map_sum, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_natCast,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
  rw [Finset.sum_range_succ (n := k), Finset.sum_range_succ (n := k + 1),
    Finset.sum_range_succ (n := k)]
  have hk_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hsum_k : (∑ j ∈ Finset.range k,
        (k.choose j : ℂ) * riemannZeta (-((k - j : ℕ) : ℂ)) * a ^ j) =
      ∑ j ∈ Finset.range k,
        -1 / ((k : ℂ) + 1) *
          (((_root_.bernoulli (k + 1 - j) : ℚ) : ℂ) * ((k + 1).choose j : ℂ) * a ^ j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hsub_eq : k + 1 - j = k - j + 1 := by omega
    have hne1 : k + 1 - j ≠ 1 := by omega
    rw [riemannZeta_neg_nat_eq_bernoulli' (k - j), hsub_eq,
      bernoulli_eq_bernoulli'_of_ne_one (hsub_eq ▸ hne1)]
    have hchoose_C : ((k : ℂ) + 1) * (k.choose j : ℂ) =
        ((k + 1).choose j : ℂ) * (((k - j : ℕ) : ℂ) + 1) := by
      exact_mod_cast (by
        rw [mul_comm (k + 1), Nat.choose_mul_succ_eq k j, hsub_eq] :
        (k + 1) * k.choose j = (k + 1).choose j * (k - j + 1))
    have hkj_ne : (((k - j : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k - j)
    field_simp [hk_ne, hkj_ne]
    linear_combination -((bernoulli' (k - j + 1) : ℂ) * a ^ j) * hchoose_C
  rw [hsum_k, Nat.sub_self (n := k), Nat.choose_self k, Nat.cast_one, one_mul, Nat.cast_zero,
    neg_zero, riemannZeta_zero, show k + 1 - k = 1 by omega, _root_.bernoulli_one, Rat.cast_neg,
    Rat.cast_inv, Rat.cast_ofNat, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one,
    Nat.sub_self (n := k + 1), _root_.bernoulli_zero, Nat.choose_self (k + 1), Nat.cast_one,
    Rat.cast_one, one_mul, one_mul]
  field_simp [hk_ne]
  ring

/-- Value of `HurwitzZeta.complexHurwitzZeta` at $s = 0$: $\zeta(0, a) = \frac{1}{2} - a$ for all
$a \in \mathbb{C}$. -/
@[simp, grind =]
theorem complexHurwitzZeta_zero_left (a : ℂ) : complexHurwitzZeta 0 a = 1 / 2 - a := by
  have h := complexHurwitzZeta_neg_nat 0 a
  simp only [Nat.cast_zero, neg_zero, zero_add, Polynomial.bernoulli_one, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_inv, Rat.cast_ofNat] at h
  rw [h]; ring

/-- Unconditional unit shift identity at non-positive integers $s = -k$ ($k \in \mathbb{N}$), valid
for ALL $a \in \mathbb{C}$ (including non-positive integers). -/
theorem complexHurwitzZeta_neg_nat_add_one (k : ℕ) (a : ℂ) :
    complexHurwitzZeta (-(k : ℂ)) (a + 1) =
      complexHurwitzZeta (-(k : ℂ)) a - a ^ (-(-(k : ℂ))) := by
  rw [complexHurwitzZeta_neg_nat, complexHurwitzZeta_neg_nat, neg_neg, cpow_natCast]
  have hpoly := congr_arg (fun p : ℚ[X] ↦ (p.map (algebraMap ℚ ℂ)).eval a)
    (Polynomial.bernoulli_comp_one_add_X (k + 1))
  rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.map_add, Polynomial.eval_add, nsmul_eq_mul, Polynomial.map_mul,
    Polynomial.map_natCast, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel,
    add_comm (1 : ℂ) a, Nat.cast_add, Nat.cast_one] at hpoly
  rw [hpoly]
  have hk_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk_ne]
  ring

/-- **Value of Mathlib's `HurwitzZeta.hurwitzZeta` at $s = 0$ on $(0, 1]$**:
`hurwitzZeta x 0 = 1 / 2 - x`. -/
theorem hurwitzZeta_zero_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) 0 = 1 / 2 - (x : ℂ) := by
  rw [← complexHurwitzZeta_ofReal_eq_hurwitzZeta hx zero_ne_one, complexHurwitzZeta_zero_left]

/-- **Reflection symmetry at non-positive integers** ($s = -k$, $k \in \mathbb{N}$) for ALL
$a \in \mathbb{C}$: $\zeta(-k, 1 - a) = (-1)^{k + 1} \zeta(-k, a)$. -/
theorem complexHurwitzZeta_neg_nat_one_sub (k : ℕ) (a : ℂ) :
    complexHurwitzZeta (-(k : ℂ)) (1 - a) =
      (-1 : ℂ) ^ (k + 1) * complexHurwitzZeta (-(k : ℂ)) a := by
  rw [complexHurwitzZeta_neg_nat, complexHurwitzZeta_neg_nat]
  have hrefl := congr_arg (fun p : ℚ[X] ↦ (p.map (algebraMap ℚ ℂ)).eval a)
    (Polynomial.bernoulli_comp_one_sub_X (k + 1))
  simp only [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg] at hrefl
  rw [hrefl]; ring

/-- **Integer-indexed reflection at non-positive integers** ($s \in \mathbb{Z}$, $s \le 0$) for ALL
$a \in \mathbb{C}$: $\zeta(s, 1 - a) = (-1)^{s + 1} \zeta(s, a)$. -/
theorem complexHurwitzZeta_intCast_one_sub {s : ℤ} (hs : s ≤ 0) (a : ℂ) :
    complexHurwitzZeta (s : ℂ) (1 - a) =
      (-1 : ℂ) ^ (s + 1) * complexHurwitzZeta (s : ℂ) a := by
  lift -s to ℕ using neg_nonneg.mpr hs with k hk
  have hs_eq : s = -(k : ℤ) := by omega
  subst hs_eq
  rw [Int.cast_neg, Int.cast_natCast, complexHurwitzZeta_neg_nat_one_sub]
  congr 1
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg, zpow_natCast, zpow_one,
    pow_add, pow_one, ← inv_pow, inv_neg, inv_one]

end BernoulliAndReflection

section BilateralSeries

private lemma zpow_neg_natCast_eq_cpow (z : ℂ) (k : ℕ) :
    z ^ (-(k : ℤ)) = z ^ (-(k : ℂ)) := by
  rw [zpow_neg, zpow_natCast, cpow_neg, cpow_natCast]

private lemma exp_pi_mul_I_mul_natCast (k : ℕ) :
    Complex.exp ((π : ℂ) * I * (k : ℂ)) = (-1 : ℂ) ^ k := by
  rw [mul_comm ((π : ℂ) * I) (k : ℂ), Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

private lemma hasSum_int_add_zpow_neg_aux (k : ℕ) (hk : 1 < (k : ℂ).re) (a : ℂ) :
    HasSum (fun m : ℤ ↦ ((m : ℂ) + a) ^ (-(k : ℤ)))
      (complexHurwitzZeta (k : ℂ) a + (-1 : ℂ) ^ k * complexHurwitzZeta (k : ℂ) (1 - a)) := by
  have h1 : HasSum (fun n : ℕ ↦ (((n : ℤ) : ℂ) + a) ^ (-(k : ℤ))) (complexHurwitzZeta (k : ℂ) a) :=
    (hasSum_complexHurwitzZeta_of_one_lt_re hk a).congr_fun fun n ↦ by
      rw [Int.cast_natCast, zpow_neg_natCast_eq_cpow]
  have h2 : HasSum (fun n : ℕ ↦ (((-((n : ℤ) + 1) : ℤ) : ℂ) + a) ^ (-(k : ℤ)))
      ((-1 : ℂ) ^ k * complexHurwitzZeta (k : ℂ) (1 - a)) := by
    refine ((hasSum_complexHurwitzZeta_of_one_lt_re hk (1 - a)).mul_left ((-1 : ℂ) ^ k)).congr_fun
      fun n ↦ ?_
    have heq : (((-((n : ℤ) + 1) : ℤ) : ℂ) + a) = (-1 : ℂ) * ((n : ℂ) + (1 - a)) := by
      push_cast; ring
    have hsign : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [heq, mul_zpow, hsign, zpow_neg_natCast_eq_cpow]
  exact HasSum.of_nat_of_neg_add_one h1 h2

/-- Summability of the bilateral shifted integer power series $\sum_{m \in \mathbb{Z}} (m + a)^{-s}$
for every integer $s \ge 2$ and every $a \in \mathbb{C}$. -/
theorem summable_int_add_zpow_neg {s : ℤ} (hs : 2 ≤ s) (a : ℂ) :
    Summable (fun m : ℤ ↦ ((m : ℂ) + a) ^ (-s)) := by
  lift s to ℕ using (by omega : 0 ≤ s) with k
  have hk : 1 < (k : ℂ).re := by simp only [natCast_re, Nat.one_lt_cast]; omega
  exact (hasSum_int_add_zpow_neg_aux k hk a).summable

/-- **Bilateral shifted integer power series evaluation**: for every integer $s \ge 2$ and
$a \in \mathbb{C}$,
$\sum_{m \in \mathbb{Z}} (m + a)^{-s} = \zeta(s, a) + e^{\pi i s}\,\zeta(s, 1 - a)$. -/
theorem tsum_int_add_zpow_neg_eq_complexHurwitzZeta {s : ℤ} (hs : 2 ≤ s) (a : ℂ) :
    (∑' m : ℤ, ((m : ℂ) + a) ^ (-s)) =
      complexHurwitzZeta (s : ℂ) a +
        Complex.exp ((π : ℂ) * I * (s : ℂ)) * complexHurwitzZeta (s : ℂ) (1 - a) := by
  lift s to ℕ using (by omega : 0 ≤ s) with k
  have hk : 1 < (k : ℂ).re := by simp only [natCast_re, Nat.one_lt_cast]; omega
  rw [Int.cast_natCast, exp_pi_mul_I_mul_natCast, (hasSum_int_add_zpow_neg_aux k hk a).tsum_eq]

/-- Complex-exponent bilateral shifted integer series on $a \in (0, 1)$ and $\mathrm{Re}(s) > 1$:
$\sum_{m \in \mathbb{Z}} (m + a)^{-s} = \zeta(s, a) + e^{-\pi i s}\,\zeta(s, 1 - a)$. -/
theorem tsum_int_add_cpow_neg_eq_complexHurwitzZeta {s : ℂ} (hs : 1 < s.re)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (∑' m : ℤ, (((m : ℝ) + a : ℝ) : ℂ) ^ (-s)) =
      complexHurwitzZeta s (a : ℂ) +
        Complex.exp (-(π : ℂ) * I * s) * complexHurwitzZeta s ((1 - a : ℝ) : ℂ) := by
  have h1 : HasSum (fun n : ℕ ↦ ((((n : ℤ) : ℝ) + a : ℝ) : ℂ) ^ (-s))
      (complexHurwitzZeta s (a : ℂ)) :=
    (hasSum_complexHurwitzZeta_of_one_lt_re hs (a : ℂ)).congr_fun fun n ↦ by push_cast; rfl
  have h2 : HasSum (fun n : ℕ ↦ ((((-((n : ℤ) + 1) : ℤ) : ℝ) + a : ℝ) : ℂ) ^ (-s))
      (Complex.exp (-(π : ℂ) * I * s) * complexHurwitzZeta s ((1 - a : ℝ) : ℂ)) := by
    refine ((hasSum_complexHurwitzZeta_of_one_lt_re hs ((1 - a : ℝ) : ℂ)).mul_left _).congr_fun
      fun n ↦ ?_
    have hpos : 0 < (n : ℝ) + (1 - a) := by linarith [ha.2, Nat.cast_nonneg (α := ℝ) n]
    have hsub : (((-((n : ℤ) + 1) : ℤ) : ℝ) + a) = -((n : ℝ) + (1 - a)) := by push_cast; ring
    rw [hsub, show ((-((n : ℝ) + (1 - a)) : ℝ) : ℂ) =
        (((n : ℝ) + (1 - a) : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
      Complex.ofReal_mul_cpow hpos.le, cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0),
      Complex.log_neg_one, show (π : ℂ) * I * -s = -(π : ℂ) * I * s by ring, mul_comm]
    congr 2; push_cast; rfl
  exact (HasSum.of_nat_of_neg_add_one h1 h2).tsum_eq

/-- Summability of the bilateral logarithmic series
$\sum_{m \in \mathbb{Z}} (m + a)^{-s} \log |m + a|$ for every integer $s \ge 2$ and $a \in
\mathbb{R}$. -/
theorem summable_int_add_zpow_neg_mul_log {s : ℤ} (hs : 2 ≤ s) (a : ℝ) :
    Summable (fun m : ℤ ↦ (((m : ℝ) + a : ℝ) : ℂ) ^ (-s) * (Real.log |(m : ℝ) + a| : ℂ)) := by
  lift s to ℕ using (by omega : 0 ≤ s) with k
  have hk : 1 < (k : ℂ).re := by simp only [natCast_re, Nat.one_lt_cast]; omega
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · set L : ℕ := Nat.ceil (-a) + 1
    rw [← summable_nat_add_iff L]
    refine ((summable_nat_add_iff L).mpr
      (summable_cpow_neg_mul_log_of_one_lt_re hk (a : ℂ))).congr fun m ↦ ?_
    have hpos : 0 < ((m + L : ℕ) : ℝ) + a := by
      have hL : -a < (L : ℝ) := by dsimp only [L]; push_cast; linarith [Nat.le_ceil (-a)]
      linarith [show (L : ℝ) ≤ ((m + L : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left L m]
    rw [Int.cast_natCast, abs_of_pos hpos, Complex.ofReal_log hpos.le,
      show ((((m + L : ℕ) : ℝ) + a : ℝ) : ℂ) = (((m + L : ℕ) : ℂ) + (a : ℂ)) by push_cast; rfl,
      zpow_neg_natCast_eq_cpow]
  · set L : ℕ := Nat.ceil (a - 1) + 1
    rw [← summable_nat_add_iff L]
    refine ((summable_nat_add_iff L).mpr
      ((summable_cpow_neg_mul_log_of_one_lt_re hk ((1 - a : ℝ) : ℂ)).mul_left
        ((-1 : ℂ) ^ (-(k : ℤ))))).congr fun m ↦ ?_
    have hpos : 0 < ((m + L : ℕ) : ℝ) + (1 - a) := by
      have hL : a - 1 < (L : ℝ) := by dsimp only [L]; push_cast; linarith [Nat.le_ceil (a - 1)]
      linarith [show (L : ℝ) ≤ ((m + L : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left L m]
    have hsub : (((-(((m + L : ℕ) : ℤ) + 1) : ℤ) : ℝ) + a) = -(((m + L : ℕ) : ℝ) + (1 - a)) := by
      push_cast; ring
    rw [hsub, abs_neg, abs_of_pos hpos, Complex.ofReal_log hpos.le,
      show ((((m + L : ℕ) : ℝ) + (1 - a) : ℝ) : ℂ) =
        (((m + L : ℕ) : ℂ) + ((1 - a : ℝ) : ℂ)) by push_cast; rfl,
      show ((-(((m + L : ℕ) : ℝ) + (1 - a)) : ℝ) : ℂ) =
        (-1 : ℂ) * (((m + L : ℕ) : ℂ) + ((1 - a : ℝ) : ℂ)) by push_cast; ring,
      mul_zpow, zpow_neg_natCast_eq_cpow, zpow_neg_natCast_eq_cpow, mul_assoc]

/-- **Bilateral logarithmic shifted integer series identity**: for every integer $s \ge 2$ and
$a \in (0, 1)$,
$\sum_{m \in \mathbb{Z}} (m + a)^{-s} \log |m + a| = -(\partial_s \zeta(s, a) +
e^{\pi i s}\,\partial_s \zeta(s, 1 - a))$. -/
theorem tsum_int_add_zpow_neg_mul_log_eq_neg_deriv {s : ℤ} (hs : 2 ≤ s) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    (∑' m : ℤ, (((m : ℝ) + a : ℝ) : ℂ) ^ (-s) * (Real.log |(m : ℝ) + a| : ℂ)) =
      -(deriv (fun w ↦ complexHurwitzZeta w (a : ℂ)) (s : ℂ) +
        Complex.exp ((π : ℂ) * I * (s : ℂ)) *
          deriv (fun w ↦ complexHurwitzZeta w ((1 - a : ℝ) : ℂ)) (s : ℂ)) := by
  lift s to ℕ using (by omega : 0 ≤ s) with k
  have hk : 1 < (k : ℂ).re := by simp only [natCast_re, Nat.one_lt_cast]; omega
  have h1 : HasSum (fun n : ℕ ↦
      ((((n : ℤ) : ℝ) + a : ℝ) : ℂ) ^ (-(k : ℤ)) * (Real.log |((n : ℤ) : ℝ) + a| : ℂ))
      (-deriv (fun w ↦ complexHurwitzZeta w (a : ℂ)) (k : ℂ)) := by
    refine (hasSum_neg_deriv_complexHurwitzZeta_of_one_lt_re (fun n h ↦ ?_) hk).congr_fun fun n ↦ ?_
    · have h0 : ((n : ℂ) + (a : ℂ)).re = 0 := by rw [h, zero_re]
      simp only [add_re, natCast_re, ofReal_re] at h0
      linarith [ha.1, Nat.cast_nonneg (α := ℝ) n]
    · have hn : 0 < (n : ℝ) + a := by linarith [ha.1, Nat.cast_nonneg (α := ℝ) n]
      rw [Int.cast_natCast, abs_of_pos hn, Complex.ofReal_log hn.le,
        show (((n : ℝ) + a : ℝ) : ℂ) = (n : ℂ) + (a : ℂ) by push_cast; rfl,
        zpow_neg_natCast_eq_cpow]
  have h2 : HasSum (fun n : ℕ ↦
      ((((-((n : ℤ) + 1) : ℤ) : ℝ) + a : ℝ) : ℂ) ^ (-(k : ℤ)) *
        (Real.log |((-((n : ℤ) + 1) : ℤ) : ℝ) + a| : ℂ))
      ((-1 : ℂ) ^ k * (-deriv (fun w ↦ complexHurwitzZeta w ((1 - a : ℝ) : ℂ)) (k : ℂ))) := by
    refine ((hasSum_neg_deriv_complexHurwitzZeta_of_one_lt_re (fun n h ↦ ?_) hk).mul_left
      ((-1 : ℂ) ^ k)).congr_fun fun n ↦ ?_
    · have h0 : ((n : ℂ) + ((1 - a : ℝ) : ℂ)).re = 0 := by rw [h, zero_re]
      simp only [add_re, natCast_re, ofReal_re] at h0
      linarith [ha.2, Nat.cast_nonneg (α := ℝ) n]
    · have hn : 0 < (n : ℝ) + (1 - a) := by linarith [ha.2, Nat.cast_nonneg (α := ℝ) n]
      have hsub : (((-((n : ℤ) + 1) : ℤ) : ℝ) + a) = -((n : ℝ) + (1 - a)) := by push_cast; ring
      have hsign : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      rw [hsub, abs_neg, abs_of_pos hn, Complex.ofReal_log hn.le,
        show (((n : ℝ) + (1 - a) : ℝ) : ℂ) = (n : ℂ) + ((1 - a : ℝ) : ℂ) by push_cast; rfl,
        show ((-((n : ℝ) + (1 - a)) : ℝ) : ℂ) =
          (-1 : ℂ) * ((n : ℂ) + ((1 - a : ℝ) : ℂ)) by push_cast; ring,
        mul_zpow, hsign, zpow_neg_natCast_eq_cpow, mul_assoc]
  rw [Int.cast_natCast, exp_pi_mul_I_mul_natCast, (HasSum.of_nat_of_neg_add_one h1 h2).tsum_eq]
  ring

end BilateralSeries

end HurwitzZeta
