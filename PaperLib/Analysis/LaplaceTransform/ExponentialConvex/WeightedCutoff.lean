module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Smooth Bump Cutoffs and Two-Sided Exponential Moment Bounds on $\mathbb{R}$

This module constructs rescaled smooth compactly supported bump cutoffs
$u_n(x) = \chi_1(x / (n + 1)) W(x) \in \mathcal{D}(\mathbb{R}, \mathbb{R})$, proves Fatou
integrability and integral bounds for locally finite Borel measures on $\mathbb{R}$, establishes
uniform Leibniz iterated-derivative bounds across scales, and deduces interior
polynomial-exponential integrability $x \mapsto (1 + |x|)^\kappa e^{-\gamma x} \in L^1(\mu)$ for
all $\gamma \in (\alpha, \beta)$ from two-sided weighted $C^m$-seminorm bounds, endpoint
integrability, or $L^1$-weighted domination.

## Main declarations

- `ContDiffBump.unitCutoff`, `cutoffTestFunction`: canonical unit bump on $\mathbb{R}$ and rescaled
  smooth compactly supported cutoffs of smooth weights $W : \mathbb{R} \to \mathbb{R}$.
- `integrable_of_cutoffTestFunction_integral_le`,
  `integral_le_of_cutoffTestFunction_integral_le`,
  `exists_abs_iteratedDeriv_cutoffTestFunction_le`: Fatou cutoff integrability/integral domination
  and scale-uniform Leibniz derivative bounds.
- `integrable_rpow_one_add_abs_mul_exp_of_endpoints`,
  `integrable_rpow_one_add_abs_mul_exp_of_two_sided_seminorm_bound`,
  `integrable_exp_neg_mul_of_two_sided_seminorm_bound`,
  `integrable_exp_neg_mul_of_l1_weighted_bound`: interior polynomial-exponential integrability on
  $(\alpha, \beta)$ from endpoint integrability, two-sided $C^m$-seminorm bounds, or $L^1$-weighted
  domination.
-/

@[expose] public section

section TwoSidedGrowthReal

open Set Filter MeasureTheory
open scoped Distributions ContDiff

namespace ContDiffBump

/-- Canonical unit smooth bump on $\mathbb{R}$, equal to $1$ on $[-1, 1]$ and supported in
$(-2, 2)$. -/
def unitCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- The inner radius of `ContDiffBump.unitCutoff` is $1$. -/
@[simp, grind =]
lemma unitCutoff_rIn : unitCutoff.rIn = 1 := rfl

/-- The outer radius of `ContDiffBump.unitCutoff` is $2$. -/
@[simp, grind =]
lemma unitCutoff_rOut : unitCutoff.rOut = 2 := rfl

/-- Unfolding lemma for `ContDiffBump.unitCutoff`. -/
lemma unitCutoff_def : unitCutoff = ⟨1, 2, zero_lt_one, one_lt_two⟩ := rfl

end ContDiffBump

/-- Smooth compactly supported cutoff $x \mapsto \chi_1(x / (n + 1)) W(x)$ via
`ContDiffBump.unitCutoff` in $\mathcal{D}(\mathbb{R}, \mathbb{R})$ associated with a smooth
function $W : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def cutoffTestFunction (n : ℕ) {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
  ⟨fun x ↦ ContDiffBump.unitCutoff (x / ((n : ℝ) + 1)) * W x,
    (ContDiffBump.unitCutoff.contDiff.comp (contDiff_id.div_const ((n : ℝ) + 1))).mul hW,
    by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -2 * ((n : ℝ) + 1)) (b := 2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
      have hb_ne : ContDiffBump.unitCutoff (x / ((n : ℝ) + 1)) ≠ 0 := fun h0 ↦ hx (by simp [h0])
      have hmem : x / ((n : ℝ) + 1) ∈ Function.support ContDiffBump.unitCutoff := hb_ne
      rw [ContDiffBump.unitCutoff.support_eq, ContDiffBump.unitCutoff_rOut, Metric.mem_ball,
        Real.dist_eq, sub_zero] at hmem
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have habs : |x| < 2 * ((n : ℝ) + 1) := by
        rwa [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos] at hmem
      exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩,
    subset_univ _⟩

/-- Pointwise evaluation of `cutoffTestFunction`. -/
@[simp, grind =]
theorem cutoffTestFunction_apply (n : ℕ) {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (x : ℝ) :
    cutoffTestFunction n hW x = ContDiffBump.unitCutoff (x / ((n : ℝ) + 1)) * W x :=
  rfl

/-- Unfolding lemma for the underlying function of `cutoffTestFunction`. -/
lemma cutoffTestFunction_def (n : ℕ) {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) :
    (cutoffTestFunction n hW : ℝ → ℝ) =
      fun x ↦ ContDiffBump.unitCutoff (x / ((n : ℝ) + 1)) * W x :=
  rfl

/-- Pointwise nonnegativity of `cutoffTestFunction` when $W \ge 0$. -/
theorem cutoffTestFunction_nonneg (n : ℕ) {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hW_nonneg : ∀ x, 0 ≤ W x) (x : ℝ) :
    0 ≤ cutoffTestFunction n hW x :=
  mul_nonneg (ContDiffBump.unitCutoff.nonneg' _) (hW_nonneg x)

/-- Pointwise upper bound: `cutoffTestFunction` is bounded above by $W(x)$ when $W \ge 0$. -/
theorem cutoffTestFunction_le_of_nonneg (n : ℕ) {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hW_nonneg : ∀ x, 0 ≤ W x) (x : ℝ) :
    cutoffTestFunction n hW x ≤ W x :=
  mul_le_of_le_one_left (hW_nonneg x) (ContDiffBump.unitCutoff.le_one)

/-- On $[-(n + 1), n + 1]$, `cutoffTestFunction` agrees with $W$. -/
theorem cutoffTestFunction_eq_of_abs_le (n : ℕ) {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) {x : ℝ}
    (hx : |x| ≤ (n : ℝ) + 1) :
    cutoffTestFunction n hW x = W x := by
  rw [cutoffTestFunction_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ContDiffBump.unitCutoff (x / ((n : ℝ) + 1)) = 1 := by
    refine ContDiffBump.unitCutoff.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos]
    exact (div_le_one hn_pos).mpr hx
  rw [h1, one_mul]

/-- As $n \to \infty$, `cutoffTestFunction` converges pointwise to $W(x)$. -/
theorem tendsto_cutoffTestFunction {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (x : ℝ) :
    Tendsto (fun n ↦ cutoffTestFunction n hW x) atTop (nhds (W x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
  have hx : |x| ≤ (n : ℝ) + 1 := by
    have h1 : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
    have h2 : (Nat.ceil |x| : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact (cutoffTestFunction_eq_of_abs_le n hW hx).symm

/-- Lower-integral Fatou bound from uniform bounds on smooth cutoffs `cutoffTestFunction`. -/
theorem lintegral_ofReal_le_of_cutoffTestFunction_integral_le {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (hW_nonneg : ∀ x, 0 ≤ W x)
    {B : ℝ} (hbnd : ∀ n : ℕ, ∫ x : ℝ, cutoffTestFunction n hW x ∂μ ≤ B) :
    ∫⁻ x : ℝ, ENNReal.ofReal (W x) ∂μ ≤ ENNReal.ofReal B := by
  have hmeas_n : ∀ n : ℕ, Measurable fun x ↦ ENNReal.ofReal (cutoffTestFunction n hW x) :=
    fun n ↦ (cutoffTestFunction n hW).continuous.measurable.ennreal_ofReal
  have hlint_n : ∀ n : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal (cutoffTestFunction n hW x) ∂μ ≤ ENNReal.ofReal B := by
    intro n
    have hint_n : Integrable (cutoffTestFunction n hW) μ :=
      (cutoffTestFunction n hW).continuous.integrable_of_hasCompactSupport
        (cutoffTestFunction n hW).hasCompactSupport
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_of_all _ (cutoffTestFunction_nonneg n hW hW_nonneg))]
    exact ENNReal.ofReal_le_ofReal (hbnd n)
  have hliminf_pt : ∀ x : ℝ,
      ENNReal.ofReal (W x) =
        atTop.liminf fun n : ℕ ↦ ENNReal.ofReal (cutoffTestFunction n hW x) := fun x ↦
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_cutoffTestFunction hW x)).liminf_eq.symm
  calc ∫⁻ x : ℝ, ENNReal.ofReal (W x) ∂μ
    _ = ∫⁻ x : ℝ, (atTop.liminf fun n : ℕ ↦ ENNReal.ofReal (cutoffTestFunction n hW x)) ∂μ :=
      lintegral_congr hliminf_pt
    _ ≤ atTop.liminf fun n : ℕ ↦ ∫⁻ x : ℝ, ENNReal.ofReal (cutoffTestFunction n hW x) ∂μ :=
      lintegral_liminf_le hmeas_n
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall hlint_n)

/-- **Smooth cutoff Fatou integrability criterion**: if $\mu$ is a locally finite Borel measure on
$\mathbb{R}$, $W : \mathbb{R} \to \mathbb{R}$ is smooth and nonnegative, and the $\mu$-integrals
of `cutoffTestFunction` are uniformly bounded above by $B$ for all $n \in \mathbb{N}$, then $W$ is
$\mu$-integrable. -/
theorem integrable_of_cutoffTestFunction_integral_le {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (hW_nonneg : ∀ x, 0 ≤ W x) {B : ℝ}
    (hbnd : ∀ n : ℕ, ∫ x : ℝ, cutoffTestFunction n hW x ∂μ ≤ B) :
    Integrable W μ := by
  refine ⟨hW.continuous.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun x : ℝ ↦ ‖W x‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal (W x) :=
    funext fun x ↦ Real.eNorm_eq_ofReal (hW_nonneg x)
  rw [heq]
  exact (lintegral_ofReal_le_of_cutoffTestFunction_integral_le hW hW_nonneg hbnd).trans_lt
    ENNReal.ofReal_lt_top

/-- **Smooth cutoff Fatou integral bound**: if $\mu$ is a locally finite Borel measure on
$\mathbb{R}$, $W : \mathbb{R} \to \mathbb{R}$ is smooth and nonnegative, $B \ge 0$, and the
$\mu$-integrals of `cutoffTestFunction` are bounded above by $B$ for all $n \in \mathbb{N}$, then
$\int_{\mathbb{R}} W(x)\,d\mu(x) \le B$. -/
theorem integral_le_of_cutoffTestFunction_integral_le {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (hW_nonneg : ∀ x, 0 ≤ W x) {B : ℝ} (hB : 0 ≤ B)
    (hbnd : ∀ n : ℕ, ∫ x : ℝ, cutoffTestFunction n hW x ∂μ ≤ B) :
    ∫ x : ℝ, W x ∂μ ≤ B := by
  have hint_W := integrable_of_cutoffTestFunction_integral_le hW hW_nonneg hbnd
  have hlint := lintegral_ofReal_le_of_cutoffTestFunction_integral_le hW hW_nonneg hbnd
  rw [← ofReal_integral_eq_lintegral_ofReal hint_W (ae_of_all _ hW_nonneg)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hlint

/-- Uniform Leibniz derivative bound for `cutoffTestFunction`: for every derivative order
$m \in \mathbb{N}$, there exists $K_m > 0$ such that for every smooth $W : \mathbb{R} \to
\mathbb{R}$, every $n \in \mathbb{N}$, every $j \le m$, and every $x \in \mathbb{R}$, the $j$-th
iterated derivative of `cutoffTestFunction` at $x$ is bounded in absolute value by
$K_m \sum_{i = 0}^j |W^{(i)}(x)|$. -/
theorem exists_abs_iteratedDeriv_cutoffTestFunction_le (m : ℕ) :
    ∃ K > 0, ∀ {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (n : ℕ) {j : ℕ}, j ≤ m → ∀ x : ℝ,
      |iteratedDeriv j (cutoffTestFunction n hW) x| ≤
        K * ∑ i ∈ Finset.range (j + 1), |iteratedDeriv i W x| := by
  have hb_bnd : ∀ i : ℕ, ∃ B ≥ 0, ∀ y : ℝ, |iteratedDeriv i ContDiffBump.unitCutoff y| ≤ B := by
    intro i
    have hci : Continuous (iteratedDeriv i ContDiffBump.unitCutoff) :=
      (ContDiffBump.unitCutoff.contDiff (n := (i : ℕ∞))).continuous_iteratedDeriv i le_rfl
    obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hci.continuousOn
    refine ⟨max B₀ 0, le_max_right B₀ 0, fun y ↦ ?_⟩
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · exact (hB₀ y hy).trans (le_max_left B₀ 0)
    · have hzero : ∀ᶠ z in nhds y, (ContDiffBump.unitCutoff : ℝ → ℝ) z = 0 := by
        have hopen : IsOpen (Icc (-2 : ℝ) 2)ᶜ := isClosed_Icc.isOpen_compl
        filter_upwards [hopen.mem_nhds hy] with z hz
        refine Function.notMem_support.mp fun hsupp ↦ hz ?_
        rw [ContDiffBump.unitCutoff.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hsupp
        exact abs_le.mp hsupp.le
      rw [(Filter.EventuallyEq.iteratedDeriv hzero i).eq_of_nhds, iteratedDeriv_const]
      split_ifs <;> simp
  choose B hB_nonneg hB using hb_bnd
  let K : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ) * (1 + ∑ i ∈ Finset.range (m + 1), B i)
  have hK_pos : 0 < K := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (m + 1), B i :=
      Finset.sum_nonneg fun i _ ↦ hB_nonneg i
    have hpow_pos : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by positivity
    exact mul_pos hpow_pos (by linarith)
  refine ⟨K, hK_pos, fun {W} hW n {j} hj x ↦ ?_⟩
  let χ_n : ℝ → ℝ := fun z ↦ ContDiffBump.unitCutoff (((n : ℝ) + 1)⁻¹ * z)
  have hfun_eq : (cutoffTestFunction n hW : ℝ → ℝ) = χ_n * W := by
    ext z
    simp [cutoffTestFunction_apply, χ_n, div_eq_inv_mul]
  have hχ_cd : ContDiff ℝ (j : ℕ∞) χ_n :=
    (ContDiffBump.unitCutoff.contDiff (n := (j : ℕ∞))).comp (contDiff_const.mul contDiff_id)
  have hW_cd : ContDiff ℝ (j : ℕ∞) W := hW.of_le (by exact_mod_cast le_top)
  rw [hfun_eq, iteratedDeriv_mul hχ_cd.contDiffAt hW_cd.contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1),
      |(j.choose i : ℝ) * iteratedDeriv i χ_n x * iteratedDeriv (j - i) W x| ≤
        K * |iteratedDeriv (j - i) W x| := by
    intro i hi
    have hi_le_j : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_lt_m1 : i ∈ Finset.range (m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hi_le_j.trans hj))
    have hder_χ : iteratedDeriv i χ_n x =
        (((n : ℝ) + 1)⁻¹) ^ i * iteratedDeriv i ContDiffBump.unitCutoff (((n : ℝ) + 1)⁻¹ * x) :=
      congrFun (iteratedDeriv_comp_const_mul (ContDiffBump.unitCutoff.contDiff (n := (i : ℕ∞))) _) x
    have hinv_le : |(((n : ℝ) + 1)⁻¹) ^ i| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hχ_le : |iteratedDeriv i χ_n x| ≤ B i := by
      rw [hder_χ, abs_mul]
      exact (mul_le_mul hinv_le (hB i _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have hchoose_le : (j.choose i : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
      have h2j : j.choose i ≤ 2 ^ j := by
        rw [← Nat.sum_range_choose j]
        exact Finset.single_le_sum (f := fun l ↦ j.choose l) (fun _ _ ↦ Nat.zero_le _) hi
      have h2m : 2 ^ j ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right (by positivity) (Nat.le_succ_of_le hj)
      exact_mod_cast h2j.trans h2m
    have hBi_le : B i ≤ 1 + ∑ l ∈ Finset.range (m + 1), B l := by
      have hle_sum : B i ≤ ∑ l ∈ Finset.range (m + 1), B l :=
        Finset.single_le_sum (fun l _ ↦ hB_nonneg l) hi_lt_m1
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (mul_le_mul hchoose_le hχ_le (abs_nonneg _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hBi_le (Nat.cast_nonneg _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
  have hbij : ∑ i ∈ Finset.range (j + 1), |iteratedDeriv (j - i) W x| =
      ∑ i ∈ Finset.range (j + 1), |iteratedDeriv i W x| :=
    Finset.sum_range_reflect (fun i ↦ |iteratedDeriv i W x|) (j + 1)
  simpa [Nat.succ_sub_one] using hbij.le

/-- One-sided polynomial-against-exponential bound: for $\delta > 0$ and $r \in \mathbb{R}$,
there exists $A > 0$ such that $(1 + t)^r e^{-\delta t} \le A$ for all $t \ge 0$. -/
theorem exists_rpow_one_add_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    ∃ A > 0, ∀ t ≥ (0 : ℝ), (1 + t) ^ r * Real.exp (-δ * t) ≤ A := by
  let k : ℕ := Nat.ceil (max r 0)
  have hr_le_k : r ≤ (k : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  let c : ℝ := δ / (2 * ((k : ℝ) + 1))
  have hc_pos : 0 < c := div_pos hδ (by positivity)
  refine ⟨(1 + 1 / c) ^ k, by positivity, fun t ht ↦ ?_⟩
  have h1t : 1 ≤ 1 + t := by linarith
  have hrpow_le : (1 + t) ^ r ≤ (1 + t) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1t hr_le_k
  have hlin_le : 1 + t ≤ (1 + 1 / c) * Real.exp (c * t) := by
    have hexp_ge : 1 + c * t ≤ Real.exp (c * t) := by
      linarith [Real.add_one_le_exp (c * t)]
    have h1 : 1 + t ≤ (1 + 1 / c) * (1 + c * t) := by
      have hexp_alg : (1 + 1 / c) * (1 + c * t) = 1 + t + c * t + 1 / c := by
        field_simp [hc_pos.ne']
        ring
      linarith [mul_nonneg hc_pos.le ht, div_nonneg zero_le_one hc_pos.le]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
  have hpow_le : (1 + t) ^ k ≤ (1 + 1 / c) ^ k * Real.exp ((k : ℝ) * (c * t)) := by
    calc (1 + t) ^ k
      _ ≤ ((1 + 1 / c) * Real.exp (c * t)) ^ k := pow_le_pow_left₀ (by positivity) hlin_le k
      _ = (1 + 1 / c) ^ k * (Real.exp (c * t)) ^ k := mul_pow _ _ _
      _ = (1 + 1 / c) ^ k * Real.exp ((k : ℝ) * (c * t)) := by rw [← Real.exp_natCast_mul]
  have hexp_decay : Real.exp ((k : ℝ) * (c * t)) * Real.exp (-δ * t) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hkc : (k : ℝ) * c ≤ δ / 2 := by
      dsimp [c]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  calc (1 + t) ^ r * Real.exp (-δ * t)
    _ ≤ (1 + t) ^ k * Real.exp (-δ * t) :=
      mul_le_mul_of_nonneg_right hrpow_le (Real.exp_nonneg _)
    _ ≤ (1 + 1 / c) ^ k * Real.exp ((k : ℝ) * (c * t)) * Real.exp (-δ * t) :=
      mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    _ = (1 + 1 / c) ^ k * (Real.exp ((k : ℝ) * (c * t)) * Real.exp (-δ * t)) := by ring
    _ ≤ (1 + 1 / c) ^ k * 1 := mul_le_mul_of_nonneg_left hexp_decay (by positivity)
    _ = (1 + 1 / c) ^ k := mul_one _

/-- Quantitative domination of $(1 + |x|)^r e^{-\gamma x}$ by $e^{-\alpha x} + e^{-\beta x}$
across all $x \in \mathbb{R}$ whenever $\alpha < \gamma < \beta$. -/
theorem rpow_one_add_abs_mul_exp_le_sum_exp {α β γ : ℝ} (hαγ : α < γ) (hγβ : γ < β) (r : ℝ) :
    ∃ A > 0, ∀ x : ℝ,
      (1 + |x|) ^ r * Real.exp (-γ * x) ≤ A * (Real.exp (-α * x) + Real.exp (-β * x)) := by
  obtain ⟨A₁, hA₁_pos, hA₁⟩ := exists_rpow_one_add_mul_exp_neg_le (sub_pos.mpr hαγ) r
  obtain ⟨A₂, hA₂_pos, hA₂⟩ := exists_rpow_one_add_mul_exp_neg_le (sub_pos.mpr hγβ) r
  refine ⟨max A₁ A₂, lt_max_of_lt_left hA₁_pos, fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · have h1 : (1 + |x|) ^ r * Real.exp (-(γ - α) * x) ≤ max A₁ A₂ := by
      rw [abs_of_nonneg hx]
      exact (hA₁ x hx).trans (le_max_left A₁ A₂)
    have hsplit : Real.exp (-γ * x) = Real.exp (-(γ - α) * x) * Real.exp (-α * x) := by
      rw [← Real.exp_add]; ring_nf
    calc (1 + |x|) ^ r * Real.exp (-γ * x)
      _ = ((1 + |x|) ^ r * Real.exp (-(γ - α) * x)) * Real.exp (-α * x) := by rw [hsplit]; ring
      _ ≤ max A₁ A₂ * Real.exp (-α * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ ≤ max A₁ A₂ * (Real.exp (-α * x) + Real.exp (-β * x)) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _))
          (lt_max_of_lt_left hA₁_pos).le
  · have habs : |x| = -x := abs_of_nonpos hx
    have h1 : (1 + |x|) ^ r * Real.exp ((β - γ) * x) ≤ max A₁ A₂ := by
      have hexp_eq : Real.exp ((β - γ) * x) = Real.exp (-(β - γ) * |x|) := by rw [habs]; ring_nf
      rw [hexp_eq]
      exact (hA₂ |x| (abs_nonneg x)).trans (le_max_right A₁ A₂)
    have hsplit : Real.exp (-γ * x) = Real.exp ((β - γ) * x) * Real.exp (-β * x) := by
      rw [← Real.exp_add]; ring_nf
    calc (1 + |x|) ^ r * Real.exp (-γ * x)
      _ = ((1 + |x|) ^ r * Real.exp ((β - γ) * x)) * Real.exp (-β * x) := by rw [hsplit]; ring
      _ ≤ max A₁ A₂ * Real.exp (-β * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ ≤ max A₁ A₂ * (Real.exp (-α * x) + Real.exp (-β * x)) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_nonneg _))
          (lt_max_of_lt_left hA₁_pos).le

/-- **Two-sided endpoint exponential interpolation on $\mathbb{R}$**: if $\mu$ is a Borel measure on
$\mathbb{R}$, $\alpha < \beta$, $\kappa_1, \kappa_2 \in \mathbb{R}$, and both
$x \mapsto (1 + |x|)^{-\kappa_1} e^{-\alpha x}$ and $x \mapsto (1 + |x|)^{-\kappa_2} e^{-\beta x}$
are $\mu$-integrable, then for every $\gamma \in (\alpha, \beta)$ and every $\kappa \in \mathbb{R}$,
$x \mapsto (1 + |x|)^\kappa e^{-\gamma x}$ is $\mu$-integrable. -/
theorem integrable_rpow_one_add_abs_mul_exp_of_endpoints {μ : Measure ℝ} {α β κ₁ κ₂ : ℝ}
    (hα : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-κ₁) * Real.exp (-α * x)) μ)
    (hβ : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-κ₂) * Real.exp (-β * x)) μ)
    {γ : ℝ} (hαγ : α < γ) (hγβ : γ < β) (κ : ℝ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ κ * Real.exp (-γ * x)) μ := by
  obtain ⟨A₁, hA₁_pos, hA₁⟩ := exists_rpow_one_add_mul_exp_neg_le (sub_pos.mpr hαγ) (κ + κ₁)
  obtain ⟨A₂, hA₂_pos, hA₂⟩ := exists_rpow_one_add_mul_exp_neg_le (sub_pos.mpr hγβ) (κ + κ₂)
  let A : ℝ := max A₁ A₂
  have hA_pos : 0 < A := lt_max_of_lt_left hA₁_pos
  refine ((hα.add hβ).const_mul A).mono'
    (((continuous_const.add continuous_abs).rpow_const fun x ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x)).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have h1x_pos : 0 < 1 + |x| := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1x_pos.le _) (Real.exp_nonneg _))]
  rcases le_total 0 x with hx | hx
  · have hfac : (1 + |x|) ^ κ * Real.exp (-γ * x) =
        ((1 + |x|) ^ (κ + κ₁) * Real.exp (-(γ - α) * x)) *
          ((1 + |x|) ^ (-κ₁) * Real.exp (-α * x)) := by
      have hr : (1 + |x|) ^ κ = (1 + |x|) ^ (κ + κ₁) * (1 + |x|) ^ (-κ₁) := by
        rw [← Real.rpow_add h1x_pos]; ring_nf
      have he : Real.exp (-γ * x) = Real.exp (-(γ - α) * x) * Real.exp (-α * x) := by
        rw [← Real.exp_add]; ring_nf
      rw [hr, he]; ring
    have hb₁ : (1 + |x|) ^ (κ + κ₁) * Real.exp (-(γ - α) * x) ≤ A := by
      rw [abs_of_nonneg hx]
      exact (hA₁ x hx).trans (le_max_left A₁ A₂)
    rw [hfac]
    calc ((1 + |x|) ^ (κ + κ₁) * Real.exp (-(γ - α) * x)) *
          ((1 + |x|) ^ (-κ₁) * Real.exp (-α * x))
      _ ≤ A * ((1 + |x|) ^ (-κ₁) * Real.exp (-α * x)) :=
        mul_le_mul_of_nonneg_right hb₁ (by positivity)
      _ ≤ A * ((1 + |x|) ^ (-κ₁) * Real.exp (-α * x) +
            (1 + |x|) ^ (-κ₂) * Real.exp (-β * x)) := by
        nlinarith [mul_nonneg (Real.rpow_nonneg h1x_pos.le (-κ₂)) (Real.exp_nonneg (-β * x))]
  · have habs : |x| = -x := abs_of_nonpos hx
    have hfac : (1 + |x|) ^ κ * Real.exp (-γ * x) =
        ((1 + |x|) ^ (κ + κ₂) * Real.exp ((β - γ) * x)) *
          ((1 + |x|) ^ (-κ₂) * Real.exp (-β * x)) := by
      have hr : (1 + |x|) ^ κ = (1 + |x|) ^ (κ + κ₂) * (1 + |x|) ^ (-κ₂) := by
        rw [← Real.rpow_add h1x_pos]; ring_nf
      have he : Real.exp (-γ * x) = Real.exp ((β - γ) * x) * Real.exp (-β * x) := by
        rw [← Real.exp_add]; ring_nf
      rw [hr, he]; ring
    have hb₂ : (1 + |x|) ^ (κ + κ₂) * Real.exp ((β - γ) * x) ≤ A := by
      have hexp_eq : Real.exp ((β - γ) * x) = Real.exp (-(β - γ) * |x|) := by rw [habs]; ring_nf
      rw [hexp_eq]
      exact (hA₂ |x| (abs_nonneg x)).trans (le_max_right A₁ A₂)
    rw [hfac]
    calc ((1 + |x|) ^ (κ + κ₂) * Real.exp ((β - γ) * x)) *
          ((1 + |x|) ^ (-κ₂) * Real.exp (-β * x))
      _ ≤ A * ((1 + |x|) ^ (-κ₂) * Real.exp (-β * x)) :=
        mul_le_mul_of_nonneg_right hb₂ (by positivity)
      _ ≤ A * ((1 + |x|) ^ (-κ₁) * Real.exp (-α * x) +
            (1 + |x|) ^ (-κ₂) * Real.exp (-β * x)) := by
        nlinarith [mul_nonneg (Real.rpow_nonneg h1x_pos.le (-κ₁)) (Real.exp_nonneg (-α * x))]

/-- **Two-sided exponential $C^m$-seminorm growth theorem on $\mathbb{R}$**: if $\mu$ is a locally
finite Borel measure on $\mathbb{R}$, $\alpha, \beta, C \in \mathbb{R}$, $m, k \in \mathbb{N}$,
and every
nonnegative $u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ satisfying
$(1 + |x|)^k |\partial^j u(x)| \le M (e^{-\alpha x} + e^{-\beta x})$ for all $j \le m$ and
$x \in \mathbb{R}$ ($M \ge 0$) obeys $\int_{\mathbb{R}} u\,d\mu \le C M$, then for every
$\gamma \in (\alpha, \beta)$ and every $\kappa \in \mathbb{R}$,
$x \mapsto (1 + |x|)^\kappa e^{-\gamma x}$ is $\mu$-integrable. -/
theorem integrable_rpow_one_add_abs_mul_exp_of_two_sided_seminorm_bound
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {α β C : ℝ} {m k : ℕ}
    (hsem : ∀ (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (M : ℝ),
      (∀ x, 0 ≤ u x) → 0 ≤ M →
      (∀ j ≤ m, ∀ x : ℝ,
        (1 + |x|) ^ k * |iteratedDeriv j u x| ≤ M * (Real.exp (-α * x) + Real.exp (-β * x))) →
      ∫ x : ℝ, u x ∂μ ≤ C * M)
    {γ : ℝ} (hαγ : α < γ) (hγβ : γ < β) (κ : ℝ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ κ * Real.exp (-γ * x)) μ := by
  have hexp_int : ∀ γ' : ℝ, α < γ' → γ' < β →
      Integrable (fun x : ℝ ↦ Real.exp (-γ' * x)) μ := by
    intro γ' hαγ' hγ'β
    let W : ℝ → ℝ := fun x ↦ Real.exp (-γ' * x)
    have hW_cd : ContDiff ℝ ∞ W :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hW_nonneg : ∀ x, 0 ≤ W x := fun _ ↦ Real.exp_nonneg _
    obtain ⟨K_m, hKm_pos, hKm⟩ := exists_abs_iteratedDeriv_cutoffTestFunction_le m
    obtain ⟨A, hA_pos, hA⟩ := rpow_one_add_abs_mul_exp_le_sum_exp hαγ' hγ'β (k : ℝ)
    let S : ℝ := ∑ i ∈ Finset.range (m + 1), |γ'| ^ i
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _
    let M₀ : ℝ := K_m * S * A
    have hM₀_nonneg : 0 ≤ M₀ := by positivity
    refine integrable_of_cutoffTestFunction_integral_le hW_cd hW_nonneg fun n ↦
      hsem (cutoffTestFunction n hW_cd) M₀
        (cutoffTestFunction_nonneg n hW_cd hW_nonneg) hM₀_nonneg fun j hj x ↦ ?_
    have hder_W : ∀ i : ℕ, |iteratedDeriv i W x| = |γ'| ^ i * Real.exp (-γ' * x) := by
      intro i
      have hexp_id : iteratedDeriv i Real.exp = Real.exp := by
        induction i with
        | zero => rfl
        | succ l ihl => rw [iteratedDeriv_succ, ihl, Real.deriv_exp]
      have hcomp := congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_exp (n := (i : ℕ∞)))
        (-γ')) x
      rw [hexp_id] at hcomp
      dsimp only [W]
      rw [hcomp, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hj_le :
        |iteratedDeriv j (cutoffTestFunction n hW_cd) x| ≤ K_m * S * Real.exp (-γ' * x) := by
      refine (hKm hW_cd n hj x).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hKm_pos.le
      simp_rw [hder_W, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hj)) fun _ _ _ ↦ pow_nonneg (abs_nonneg _) _
    have hk_rpow : (1 + |x|) ^ k = (1 + |x|) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
    calc (1 + |x|) ^ k * |iteratedDeriv j (cutoffTestFunction n hW_cd) x|
      _ ≤ (1 + |x|) ^ k * (K_m * S * Real.exp (-γ' * x)) :=
        mul_le_mul_of_nonneg_left hj_le (by positivity)
      _ = K_m * S * ((1 + |x|) ^ (k : ℝ) * Real.exp (-γ' * x)) := by rw [hk_rpow]; ring
      _ ≤ K_m * S * (A * (Real.exp (-α * x) + Real.exp (-β * x))) :=
        mul_le_mul_of_nonneg_left (hA x) (mul_nonneg hKm_pos.le hS_nonneg)
      _ = M₀ * (Real.exp (-α * x) + Real.exp (-β * x)) := by dsimp [M₀]; ring
  have h1 : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-(0 : ℝ)) * Real.exp (-((α + γ) / 2) * x)) μ := by
    simpa using hexp_int ((α + γ) / 2) (by linarith) (by linarith)
  have h2 : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-(0 : ℝ)) * Real.exp (-((γ + β) / 2) * x)) μ := by
    simpa using hexp_int ((γ + β) / 2) (by linarith) (by linarith)
  exact integrable_rpow_one_add_abs_mul_exp_of_endpoints h1 h2 (by linarith) (by linarith) κ

/-- If $\mu$ is a locally finite Borel measure on $\mathbb{R}$, $\alpha, \beta, C \in \mathbb{R}$,
$m, k \in \mathbb{N}$, and every nonnegative $u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ satisfying
$(1 + |x|)^k |\partial^j u(x)| \le M (e^{-\alpha x} + e^{-\beta x})$ for all $j \le m$ and
$x \in \mathbb{R}$ ($M \ge 0$) obeys $\int_{\mathbb{R}} u\,d\mu \le C M$, then
$x \mapsto e^{-\gamma x}$ is $\mu$-integrable for all $\gamma \in (\alpha, \beta)$. -/
theorem integrable_exp_neg_mul_of_two_sided_seminorm_bound
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {α β C : ℝ} {m k : ℕ}
    (hsem : ∀ (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (M : ℝ),
      (∀ x, 0 ≤ u x) → 0 ≤ M →
      (∀ j ≤ m, ∀ x : ℝ,
        (1 + |x|) ^ k * |iteratedDeriv j u x| ≤ M * (Real.exp (-α * x) + Real.exp (-β * x))) →
      ∫ x : ℝ, u x ∂μ ≤ C * M)
    {γ : ℝ} (hαγ : α < γ) (hγβ : γ < β) :
    Integrable (fun x : ℝ ↦ Real.exp (-γ * x)) μ := by
  simpa using integrable_rpow_one_add_abs_mul_exp_of_two_sided_seminorm_bound
    hsem hαγ hγβ 0

/-- **Two-sided $L^1$-weighted domination growth theorem on $\mathbb{R}$**: if $\mu$ is a locally
finite Borel measure on $\mathbb{R}$, $C \ge 0$, and every nonnegative
$u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ obeys
$\int_{\mathbb{R}} u(x)\,d\mu(x) \le C \int_{\mathbb{R}} u(x)
(e^{-\alpha x} + e^{-\beta x})^{-1}\,dx$,
then for every $\gamma \in (\alpha, \beta)$, $x \mapsto e^{-\gamma x}$ is $\mu$-integrable. -/
theorem integrable_exp_neg_mul_of_l1_weighted_bound
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {α β C : ℝ} (hC : 0 ≤ C)
    (hl1 : ∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ u x) →
      ∫ x : ℝ, u x ∂μ ≤ C * ∫ x : ℝ, u x * (Real.exp (-α * x) + Real.exp (-β * x))⁻¹)
    {γ : ℝ} (hαγ : α < γ) (hγβ : γ < β) :
    Integrable (fun x : ℝ ↦ Real.exp (-γ * x)) μ := by
  let W : ℝ → ℝ := fun x ↦ Real.exp (-γ * x)
  have hW_cd : ContDiff ℝ ∞ W := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hW_nonneg : ∀ x, 0 ≤ W x := fun _ ↦ Real.exp_nonneg _
  let q : ℝ → ℝ := fun x ↦ W x * (Real.exp (-α * x) + Real.exp (-β * x))⁻¹
  have hq_cont : Continuous q := by
    refine hW_cd.continuous.mul (Continuous.inv₀ ?_ fun x ↦ by positivity)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ mul_nonneg (hW_nonneg x) (by positivity)
  have hq_Ioi : IntegrableOn q (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hαγ)) 0).mono'
      hq_cont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (hq_nonneg x)]
    have hden : Real.exp (-α * x) ≤ Real.exp (-α * x) + Real.exp (-β * x) :=
      le_add_of_nonneg_right (Real.exp_nonneg _)
    calc q x
      _ ≤ W x * (Real.exp (-α * x))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hden) (hW_nonneg x)
      _ = Real.exp (-(γ - α) * x) := by
        dsimp [W]
        rw [← Real.exp_neg, ← Real.exp_add]
        ring_nf
  have hq_Iic : IntegrableOn q (Iic 0) volume := by
    have hmaj_Iic : IntegrableOn (fun x : ℝ ↦ Real.exp ((β - γ) * x)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic (sub_pos.mpr hγβ) 0
    refine hmaj_Iic.mono' hq_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (hq_nonneg x)]
    have hden : Real.exp (-β * x) ≤ Real.exp (-α * x) + Real.exp (-β * x) :=
      le_add_of_nonneg_left (Real.exp_nonneg _)
    calc q x
      _ ≤ W x * (Real.exp (-β * x))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hden) (hW_nonneg x)
      _ = Real.exp ((β - γ) * x) := by
        dsimp [W]
        rw [← Real.exp_neg, ← Real.exp_add]
        ring_nf
  have hq_int : Integrable q volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hq_Iic.union hq_Ioi
  refine integrable_of_cutoffTestFunction_integral_le hW_cd hW_nonneg
    (B := C * ∫ x : ℝ, q x) fun n ↦ ?_
  refine (hl1 (cutoffTestFunction n hW_cd) (cutoffTestFunction_nonneg n hW_cd hW_nonneg)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hun_int : Integrable
      (fun x : ℝ ↦ cutoffTestFunction n hW_cd x * (Real.exp (-α * x) + Real.exp (-β * x))⁻¹)
      volume :=
    ((cutoffTestFunction n hW_cd).continuous.mul
      (Continuous.inv₀ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))) fun x ↦
          (add_pos (Real.exp_pos (-α * x)) (Real.exp_pos (-β * x))).ne'))
      |>.integrable_of_hasCompactSupport
        (cutoffTestFunction n hW_cd).hasCompactSupport.mul_right
  exact integral_mono hun_int hq_int fun x ↦
    mul_le_mul_of_nonneg_right (cutoffTestFunction_le_of_nonneg n hW_cd hW_nonneg x)
      (by positivity)

/-- Active non-vacuity witness: the Dirac measure $\delta_0$ satisfies the two-sided weighted
seminorm hypothesis on $(-1, 1)$ with $C = 2$, $m = 0$, $k = 0$. -/
theorem exists_two_sided_seminorm_bound_witness :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
      ∀ (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (M : ℝ),
        (∀ x, 0 ≤ u x) → 0 ≤ M →
        (∀ j ≤ 0, ∀ x : ℝ,
          (1 + |x|) ^ 0 * |iteratedDeriv j u x| ≤
            M * (Real.exp (-(-1 : ℝ) * x) + Real.exp (-(1 : ℝ) * x))) →
        ∫ x : ℝ, u x ∂μ ≤ 2 * M := by
  refine ⟨Measure.dirac 0, inferInstance, fun u M hu _ hsem ↦ ?_⟩
  have h0 := hsem 0 le_rfl 0
  simp only [pow_zero, one_mul, iteratedDeriv_zero, abs_of_nonneg (hu 0), mul_zero,
    Real.exp_zero] at h0
  rw [integral_dirac]
  linarith

end TwoSidedGrowthReal
