/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.GevreyBump.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic

/-!
# Odd Gevrey-2 Cubic, Exact Scale Recovery, and Bivariate Four-Marginal Kernel

This module constructs the centered even Gevrey-$2$ bump `gevreyEvenBump`, the odd compactly
supported Gevrey-$2$ cubic `gevreyOddCubic` satisfying $\varphi'''(0) = -1$ and the exact scale
recovery identity $\int_0^\infty \varphi^{(4)}(t/a)\,a^{-2}\,\mathrm{d}a = 1/t$ for $t \ne 0$,
and the bivariate four-marginal Gevrey-$2$ kernel `gevreyFourMarginalKernel` defined by
$W(X, S) = \prod_{j = 0}^3 (\partial_S - j \partial_X)[\omega(X)\varphi(S)]$.

## Main declarations

- `gevreyEvenBump`, `isGevreyClass_two_gevreyEvenBump`, `gevreyEvenBump_neg`,
  `gevreyEvenBump_zero_pos`, `hasCompactSupport_gevreyEvenBump`: even Gevrey-$2$ bump supported
  in $[-1/2, 1/2]$.
- `gevreyOddCubic`, `isGevreyClass_two_gevreyOddCubic`, `contDiff_iteratedDeriv_gevreyOddCubic`,
  `gevreyOddCubic_neg`, `hasCompactSupport_gevreyOddCubic`,
  `iteratedDeriv_zero_gevreyOddCubic_zero`, `iteratedDeriv_one_gevreyOddCubic_zero`,
  `iteratedDeriv_two_gevreyOddCubic_zero`, `iteratedDeriv_three_gevreyOddCubic_zero`: odd compactly
  supported Gevrey-$2$ cubic with $\varphi(0) = \varphi'(0) = \varphi''(0) = 0$ and
  $\varphi'''(0) = -1$.
- `integrableOn_iteratedDeriv_four_gevreyOddCubic_div_sq`,
  `integral_Ioi_iteratedDeriv_four_gevreyOddCubic_div_sq`: integrability and exact scale recovery
  $\int_0^\infty \varphi^{(4)}(t / a) / a^2\,\mathrm{d}a = 1 / t$ for all $t \ne 0$.
- `gevreyFourMarginalKernel`, `gevreyFourMarginalKernel_def`: bivariate four-marginal Gevrey-$2$
  kernel $W(X, S)$.
- `contDiff_gevreyFourMarginalKernel`: smoothness of $W$ on $\mathbb{R} \times \mathbb{R}$.
- `mem_Icc_of_gevreyFourMarginalKernel_ne_zero`, `hasCompactSupport_gevreyFourMarginalKernel`:
  support of $W$ in $[0, 2] \times [-1/2, 1/2]$.
- `iteratedDeriv_gevreyFourMarginalKernel`, `exists_gevrey_bound_gevreyFourMarginalKernel`,
  `exists_admissible_bound_gevreyFourMarginalKernel`: explicit mixed coordinate partial formula,
  Gevrey-$2$ bound, and super-exponential admissibility bound
  $|\partial_X^\alpha \partial_S^\beta W(X, S)| \le (C_0(\alpha+\beta+2))^{C_0(\alpha+\beta+2)}$.
- `integrable_gevreyFourMarginalKernel_line`, `integral_gevreyFourMarginalKernel_line`:
  four vanishing line marginals $\int_{\mathbb{R}} W(u - j s, s)\,\mathrm{d}s = 0$ for
  $j \in \{0, 1, 2, 3\}$ and all $u \in \mathbb{R}$.
- `summable_gevreyFourMarginalKernel_int`, `finset_sum_gevreyFourMarginalKernel_int`,
  `tsum_gevreyFourMarginalKernel_int`, `tsum_gevreyFourMarginalKernel_div`,
  `integrableOn_tsum_gevreyFourMarginalKernel_div_sq`,
  `integral_Ioi_tsum_gevreyFourMarginalKernel_div_sq`: integer-shift spatial summation to
  $\varphi^{(4)}(S)$ and full bivariate scale recovery
  $\int_0^\infty (\sum_{m \in \mathbb{Z}} W(x / a - m, t / a)) / a^2\,\mathrm{d}a = 1 / t$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### Auxiliary helpers -/

private lemma hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hnlt : ((k : ℕ) : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k hnlt x).hasDerivAt

private lemma iteratedDeriv_eq_zero_of_notMem_tsupport' {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport f) (n : ℕ) : iteratedDeriv n f x = 0 := by
  have hzero : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    by_contra hne
    exact hy (subset_tsupport f hne)
  rw [hzero.iteratedDeriv_eq n, iteratedDeriv_const]
  split_ifs <;> rfl

private lemma factorial_mul_factorial_le_add (a b : ℕ) :
    (a.factorial : ℝ) * (b.factorial : ℝ) ≤ ((a + b).factorial : ℝ) := by
  have hnat : a.factorial * b.factorial ≤ (a + b).factorial := by
    have hpos : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
    have hmul : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
      rw [← mul_assoc]
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    calc
      a.factorial * b.factorial = 1 * (a.factorial * b.factorial) := (one_mul _).symm
      _ ≤ (a + b).choose a * (a.factorial * b.factorial) := Nat.mul_le_mul_right _ hpos
      _ = (a + b).factorial := hmul
  exact_mod_cast hnat

/-! ### Section 1: Centered Even Gevrey-$2$ Bump and Odd Gevrey-$2$ Cubic -/

/-- Centered even Gevrey-$2$ bump supported in $[-1/2, 1/2]$, defined by
`gevreyBump (x + 1 / 2)`. -/
noncomputable def gevreyEvenBump (x : ℝ) : ℝ :=
  gevreyBump (x + 1 / 2)

theorem gevreyEvenBump_def (x : ℝ) : gevreyEvenBump x = gevreyBump (x + 1 / 2) := rfl

/-- `gevreyEvenBump` belongs to Gevrey class $2$. -/
theorem isGevreyClass_two_gevreyEvenBump : IsGevreyClass 2 gevreyEvenBump :=
  isGevreyClass_two_gevreyBump.comp_add_const (1 / 2)

/-- `gevreyEvenBump` is smooth ($C^\infty$). -/
theorem contDiff_gevreyEvenBump : ContDiff ℝ ∞ gevreyEvenBump :=
  isGevreyClass_two_gevreyEvenBump.contDiff

/-- `gevreyEvenBump` is even: `gevreyEvenBump (-x) = gevreyEvenBump x`. -/
theorem gevreyEvenBump_neg (x : ℝ) : gevreyEvenBump (-x) = gevreyEvenBump x := by
  rw [gevreyEvenBump_def, gevreyEvenBump_def, ← gevreyBump_symm (x + 1 / 2)]
  congr 1; ring

/-- `gevreyEvenBump` is everywhere nonnegative. -/
theorem gevreyEvenBump_nonneg (x : ℝ) : 0 ≤ gevreyEvenBump x :=
  gevreyBump_nonneg (x + 1 / 2)

/-- `gevreyEvenBump` is strictly positive at $0$. -/
theorem gevreyEvenBump_zero_pos : 0 < gevreyEvenBump 0 := by
  rw [gevreyEvenBump_def, zero_add]
  exact gevreyBump_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)

/-- `gevreyEvenBump` vanishes outside $[-1/2, 1/2]$. -/
theorem gevreyEvenBump_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (-1 / 2) (1 / 2)) :
    gevreyEvenBump x = 0 :=
  gevreyBump_eq_zero_of_notMem_Icc fun hmem ↦ hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- The topological support of `gevreyEvenBump` is contained in $[-1/2, 1/2]$. -/
theorem tsupport_gevreyEvenBump_subset : tsupport gevreyEvenBump ⊆ Set.Icc (-1 / 2) (1 / 2) :=
  closure_minimal
    (fun _ hx ↦ by_contra fun h ↦ hx (gevreyEvenBump_eq_zero_of_notMem_Icc h)) isClosed_Icc

/-- `gevreyEvenBump` has compact support. -/
theorem hasCompactSupport_gevreyEvenBump : HasCompactSupport gevreyEvenBump :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    by_contra fun h ↦ hx (gevreyEvenBump_eq_zero_of_notMem_Icc h)

/-- Odd compactly supported Gevrey-$2$ cubic supported in $[-1/2, 1/2]$ and normalized so that
$\varphi'''(0) = -1$, defined by `-(6 * gevreyEvenBump 0)⁻¹ * x ^ 3 * gevreyEvenBump x`. -/
noncomputable def gevreyOddCubic (x : ℝ) : ℝ :=
  -(6 * gevreyEvenBump 0)⁻¹ * x ^ 3 * gevreyEvenBump x

theorem gevreyOddCubic_def (x : ℝ) :
    gevreyOddCubic x = -(6 * gevreyEvenBump 0)⁻¹ * x ^ 3 * gevreyEvenBump x := rfl

/-- `gevreyOddCubic` belongs to Gevrey class $2$. -/
theorem isGevreyClass_two_gevreyOddCubic : IsGevreyClass 2 gevreyOddCubic := by
  have hpow :=
    isGevreyClass_two_gevreyEvenBump.mul_pow (by norm_num) 3 hasCompactSupport_gevreyEvenBump
  have h : IsGevreyClass 2 (fun x : ℝ ↦ -(6 * gevreyEvenBump 0)⁻¹ * (x ^ 3 * gevreyEvenBump x)) :=
    hpow.smul _
  have heq :
      gevreyOddCubic = fun x : ℝ ↦ -(6 * gevreyEvenBump 0)⁻¹ * (x ^ 3 * gevreyEvenBump x) := by
    funext x; rw [gevreyOddCubic_def, mul_assoc]
  rwa [heq]

/-- `gevreyOddCubic` is smooth ($C^\infty$). -/
theorem contDiff_gevreyOddCubic : ContDiff ℝ ∞ gevreyOddCubic :=
  isGevreyClass_two_gevreyOddCubic.contDiff

/-- Every iterated derivative of `gevreyOddCubic` is smooth ($C^\infty$). -/
theorem contDiff_iteratedDeriv_gevreyOddCubic (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k gevreyOddCubic) :=
  (isGevreyClass_two_gevreyOddCubic.iteratedDeriv (by norm_num) k).contDiff

/-- `gevreyOddCubic` is odd: `gevreyOddCubic (-x) = -gevreyOddCubic x`. -/
theorem gevreyOddCubic_neg (x : ℝ) : gevreyOddCubic (-x) = -gevreyOddCubic x := by
  rw [gevreyOddCubic_def, gevreyOddCubic_def, gevreyEvenBump_neg]; ring

/-- `gevreyOddCubic` vanishes outside $[-1/2, 1/2]$. -/
theorem gevreyOddCubic_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (-1 / 2) (1 / 2)) :
    gevreyOddCubic x = 0 := by
  rw [gevreyOddCubic_def, gevreyEvenBump_eq_zero_of_notMem_Icc hx, mul_zero]

/-- The topological support of `gevreyOddCubic` is contained in $[-1/2, 1/2]$. -/
theorem tsupport_gevreyOddCubic_subset : tsupport gevreyOddCubic ⊆ Set.Icc (-1 / 2) (1 / 2) :=
  closure_minimal
    (fun _ hx ↦ by_contra fun h ↦ hx (gevreyOddCubic_eq_zero_of_notMem_Icc h)) isClosed_Icc

/-- `gevreyOddCubic` has compact support. -/
theorem hasCompactSupport_gevreyOddCubic : HasCompactSupport gevreyOddCubic :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    by_contra fun h ↦ hx (gevreyOddCubic_eq_zero_of_notMem_Icc h)

/-- Every iterated derivative of `gevreyOddCubic` vanishes outside $[-1/2, 1/2]$. -/
theorem iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc (k : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (-1 / 2) (1 / 2)) : iteratedDeriv k gevreyOddCubic x = 0 :=
  iteratedDeriv_eq_zero_of_notMem_tsupport' (fun h ↦ hx (tsupport_gevreyOddCubic_subset h)) k

private lemma iteratedDeriv_gevreyOddCubic_zero_eq (k : ℕ) :
    iteratedDeriv k gevreyOddCubic 0 =
      -(6 * gevreyEvenBump 0)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (if i = 3 then (Nat.factorial 3 : ℝ) else 0) *
            iteratedDeriv (k - i) gevreyEvenBump 0 := by
  have heq : gevreyOddCubic =
      fun x : ℝ ↦ -(6 * gevreyEvenBump 0)⁻¹ * ((fun t : ℝ ↦ t ^ 3) * gevreyEvenBump) x := by
    funext x; simp only [gevreyOddCubic_def, Pi.mul_apply, mul_assoc]
  have hpow3 : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ 3) 0 :=
    (contDiff_id.pow 3).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [heq, iteratedDeriv_const_mul_field]
  congr 1
  rw [iteratedDeriv_mul hpow3
    (contDiff_gevreyEvenBump.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

/-- `gevreyOddCubic` vanishes at $0$. -/
@[simp]
theorem iteratedDeriv_zero_gevreyOddCubic_zero : iteratedDeriv 0 gevreyOddCubic 0 = 0 := by
  rw [iteratedDeriv_gevreyOddCubic_zero_eq]; simp

/-- The first derivative of `gevreyOddCubic` vanishes at $0$. -/
@[simp]
theorem iteratedDeriv_one_gevreyOddCubic_zero : iteratedDeriv 1 gevreyOddCubic 0 = 0 := by
  rw [iteratedDeriv_gevreyOddCubic_zero_eq]; simp

/-- The second derivative of `gevreyOddCubic` vanishes at $0$. -/
@[simp]
theorem iteratedDeriv_two_gevreyOddCubic_zero : iteratedDeriv 2 gevreyOddCubic 0 = 0 := by
  rw [iteratedDeriv_gevreyOddCubic_zero_eq]; simp

/-- The third derivative of `gevreyOddCubic` at $0$ equals $-1$. -/
@[simp]
theorem iteratedDeriv_three_gevreyOddCubic_zero : iteratedDeriv 3 gevreyOddCubic 0 = -1 := by
  rw [iteratedDeriv_gevreyOddCubic_zero_eq]
  have hsum :
      ∑ i ∈ Finset.range 4,
        ((3 : ℕ).choose i : ℝ) * (if i = 3 then (Nat.factorial 3 : ℝ) else 0) *
          iteratedDeriv (3 - i) gevreyEvenBump 0 = 6 * gevreyEvenBump 0 := by
    simp [Nat.factorial]
  rw [hsum, neg_mul, inv_mul_cancel₀ (by linarith [gevreyEvenBump_zero_pos])]

private lemma div_notMem_Icc_of_le_abs {t a : ℝ} (ha0 : 0 < a) (ha : a ≤ |t|) :
    t / a ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  intro hmem
  have habs : |t / a| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  rw [abs_div, abs_of_pos ha0] at habs
  have h1 : 1 ≤ |t| / a := (one_le_div ha0).mpr ha
  linarith

/-- For every $t \ne 0$, the scale-recovery integrand $a \mapsto \varphi^{(4)}(t / a) / a^2$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_iteratedDeriv_four_gevreyOddCubic_div_sq {t : ℝ} (ht : t ≠ 0) :
    IntegrableOn (fun a : ℝ ↦ iteratedDeriv 4 gevreyOddCubic (t / a) / a ^ 2) (Set.Ioi 0) := by
  have hr : 0 < |t| := abs_pos.mpr ht
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr.le]
  refine IntegrableOn.union ?_ ?_
  · have hzero : Set.EqOn (fun a : ℝ ↦ iteratedDeriv 4 gevreyOddCubic (t / a) / a ^ 2)
        (fun _ ↦ (0 : ℝ)) (Set.Ioc 0 |t|) := fun a ha ↦ by
      dsimp only
      rw [iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 4
        (div_notMem_Icc_of_le_abs ha.1 ha.2), zero_div]
    exact (integrableOn_zero (μ := volume) (s := Set.Ioc 0 |t|)).congr_fun hzero.symm
      measurableSet_Ioc
  · obtain ⟨C, hC, hbound⟩ := isGevreyClass_two_gevreyOddCubic.exists_bound
    let M : ℝ := C ^ 5 * (Nat.factorial 4 : ℝ) ^ (2 : ℝ)
    have hdom : IntegrableOn (fun a : ℝ ↦ M * a ^ (-2 : ℝ)) (Set.Ioi |t|) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).const_mul M
    have hmeas : AEStronglyMeasurable
        (fun a : ℝ ↦ iteratedDeriv 4 gevreyOddCubic (t / a) / a ^ 2)
        (volume.restrict (Set.Ioi |t|)) := by
      have hcont : ContinuousOn (fun a : ℝ ↦ iteratedDeriv 4 gevreyOddCubic (t / a) / a ^ 2)
          (Set.Ioi |t|) := by
        refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn fun a ha ↦
          pow_ne_zero 2 (hr.trans ha).ne'
        exact (contDiff_iteratedDeriv_gevreyOddCubic 4).continuous.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun a ha ↦ (hr.trans ha).ne')
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha_pos : 0 < a := hr.trans ha
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ha_pos 2)]
    have hrpow : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha_pos.le, Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hbound 4 (t / a)) (pow_nonneg ha_pos.le 2)

/-- Exact scale recovery for `gevreyOddCubic`: for every $t \ne 0$,
$\int_0^\infty \varphi^{(4)}(t / a) / a^2\,\mathrm{d}a = 1 / t$. -/
theorem integral_Ioi_iteratedDeriv_four_gevreyOddCubic_div_sq {t : ℝ} (ht : t ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), iteratedDeriv 4 gevreyOddCubic (t / a) / a ^ 2 = 1 / t := by
  have hr : 0 < |t| := abs_pos.mpr ht
  have hint : IntegrableOn (fun a : ℝ ↦ iteratedDeriv 4 gevreyOddCubic (t / a) / a ^ 2)
      (Set.Ioi 0) := integrableOn_iteratedDeriv_four_gevreyOddCubic_div_sq ht
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr.le,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hr.le))]
  have hleft : ∫ a in Set.Ioc 0 |t|, iteratedDeriv 4 gevreyOddCubic (t / a) / a ^ 2 = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ by
      rw [iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 4
        (div_notMem_Icc_of_le_abs ha.1 ha.2), zero_div]
  rw [hleft, zero_add]
  let F : ℝ → ℝ := fun a ↦ -(1 / t) * iteratedDeriv 3 gevreyOddCubic (t / a)
  have hderiv : ∀ a ∈ Set.Ici |t|,
      HasDerivAt F (iteratedDeriv 4 gevreyOddCubic (t / a) / a ^ 2) a := by
    intro a ha
    have ha_pos : 0 < a := hr.trans_le ha
    have hdiv : HasDerivAt (fun x : ℝ ↦ t / x) (-t / a ^ 2) a := by
      convert (hasDerivAt_inv ha_pos.ne').const_mul t using 1
      · funext x; rw [div_eq_mul_inv]
      · ring
    have hphi : HasDerivAt (iteratedDeriv 3 gevreyOddCubic)
        (iteratedDeriv 4 gevreyOddCubic (t / a)) (t / a) :=
      hasDerivAt_iteratedDeriv_of_contDiff contDiff_gevreyOddCubic 3 (t / a)
    have hcomp := (hphi.comp a hdiv).const_mul (-(1 / t))
    convert hcomp using 1
    · funext y; simp only [F, Function.comp_def]
    · field_simp
  have htendsto : Tendsto F atTop (𝓝 (1 / t)) := by
    have hdiv_zero : Tendsto (fun a : ℝ ↦ t / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcont3 : ContinuousAt (iteratedDeriv 3 gevreyOddCubic) 0 :=
      (contDiff_iteratedDeriv_gevreyOddCubic 3).continuous.continuousAt
    have hmul := (hcont3.tendsto.comp hdiv_zero).const_mul (-(1 / t))
    simpa only [F, Function.comp_def, iteratedDeriv_three_gevreyOddCubic_zero, mul_neg_one,
      neg_neg] using hmul
  have hFr : F |t| = 0 := by
    simp only [F]
    rw [iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 3
      (div_notMem_Icc_of_le_abs hr le_rfl), mul_zero]
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint.mono_set (Set.Ioi_subset_Ioi hr.le)) htendsto, hFr, sub_zero]

/-! ### Section 2: Bivariate Four-Marginal Gevrey-$2$ Kernel -/

/-- Bivariate four-marginal Gevrey-$2$ kernel
$W(X, S) = \prod_{j = 0}^3 (\partial_S - j \partial_X)[\omega(X) \varphi(S)]$,
expanded explicitly in coordinate derivatives of `gevreyPartition` and `gevreyOddCubic`. -/
noncomputable def gevreyFourMarginalKernel (X S : ℝ) : ℝ :=
  gevreyPartition X * iteratedDeriv 4 gevreyOddCubic S -
    6 * iteratedDeriv 1 gevreyPartition X * iteratedDeriv 3 gevreyOddCubic S +
    11 * iteratedDeriv 2 gevreyPartition X * iteratedDeriv 2 gevreyOddCubic S -
    6 * iteratedDeriv 3 gevreyPartition X * iteratedDeriv 1 gevreyOddCubic S

theorem gevreyFourMarginalKernel_def (X S : ℝ) :
    gevreyFourMarginalKernel X S =
      gevreyPartition X * iteratedDeriv 4 gevreyOddCubic S -
        6 * iteratedDeriv 1 gevreyPartition X * iteratedDeriv 3 gevreyOddCubic S +
        11 * iteratedDeriv 2 gevreyPartition X * iteratedDeriv 2 gevreyOddCubic S -
        6 * iteratedDeriv 3 gevreyPartition X * iteratedDeriv 1 gevreyOddCubic S := rfl

/-- `gevreyFourMarginalKernel` is smooth ($C^\infty$) on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_gevreyFourMarginalKernel :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ gevreyFourMarginalKernel p.1 p.2) := by
  have hω : ∀ k : ℕ, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k gevreyPartition p.1) :=
    fun k ↦ (contDiff_iteratedDeriv_gevreyPartition k).comp contDiff_fst
  have hφ : ∀ k : ℕ, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k gevreyOddCubic p.2) :=
    fun k ↦ (contDiff_iteratedDeriv_gevreyOddCubic k).comp contDiff_snd
  have h0 := (contDiff_gevreyPartition.comp contDiff_fst).mul (hφ 4)
  have h1 := ((contDiff_const (c := (6 : ℝ))).mul (hω 1)).mul (hφ 3)
  have h2 := ((contDiff_const (c := (11 : ℝ))).mul (hω 2)).mul (hφ 2)
  have h3 := ((contDiff_const (c := (6 : ℝ))).mul (hω 3)).mul (hφ 1)
  exact ((h0.sub h1).add h2).sub h3

/-- `gevreyFourMarginalKernel X S` vanishes whenever $X \notin [0, 2]$. -/
theorem gevreyFourMarginalKernel_eq_zero_of_fst_notMem_Icc {X S : ℝ} (hX : X ∉ Set.Icc 0 2) :
    gevreyFourMarginalKernel X S = 0 := by
  rw [gevreyFourMarginalKernel_def,
    gevreyPartition_eq_zero_of_notMem_Icc hX,
    iteratedDeriv_gevreyPartition_eq_zero_of_notMem_Icc 1 hX,
    iteratedDeriv_gevreyPartition_eq_zero_of_notMem_Icc 2 hX,
    iteratedDeriv_gevreyPartition_eq_zero_of_notMem_Icc 3 hX]
  ring

/-- `gevreyFourMarginalKernel X S` vanishes whenever $S \notin [-1/2, 1/2]$. -/
theorem gevreyFourMarginalKernel_eq_zero_of_snd_notMem_Icc {X S : ℝ}
    (hS : S ∉ Set.Icc (-1 / 2) (1 / 2)) : gevreyFourMarginalKernel X S = 0 := by
  rw [gevreyFourMarginalKernel_def,
    iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 4 hS,
    iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 3 hS,
    iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 2 hS,
    iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 1 hS]
  ring

/-- Every nonzero point $(X, S)$ of `gevreyFourMarginalKernel` lies in
$[0, 2] \times [-1/2, 1/2]$. -/
theorem mem_Icc_of_gevreyFourMarginalKernel_ne_zero {X S : ℝ}
    (h : gevreyFourMarginalKernel X S ≠ 0) :
    X ∈ Set.Icc 0 2 ∧ S ∈ Set.Icc (-1 / 2) (1 / 2) :=
  ⟨by_contra fun hX ↦ h (gevreyFourMarginalKernel_eq_zero_of_fst_notMem_Icc hX),
    by_contra fun hS ↦ h (gevreyFourMarginalKernel_eq_zero_of_snd_notMem_Icc hS)⟩

/-- `gevreyFourMarginalKernel` has compact support on $\mathbb{R} \times \mathbb{R}$. -/
theorem hasCompactSupport_gevreyFourMarginalKernel :
    HasCompactSupport (fun p : ℝ × ℝ ↦ gevreyFourMarginalKernel p.1 p.2) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun _ hp ↦
    mem_Icc_of_gevreyFourMarginalKernel_ne_zero hp

private lemma iteratedDeriv_linear_comb_four {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t ↦ f₀ t - f₁ t + f₂ t - f₃ t) x =
      iteratedDeriv n f₀ x - iteratedDeriv n f₁ x + iteratedDeriv n f₂ x -
        iteratedDeriv n f₃ x := by
  have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h01 : ContDiff ℝ ∞ (fun t ↦ f₀ t - f₁ t) := h₀.sub h₁
  have h012 : ContDiff ℝ ∞ (fun t ↦ f₀ t - f₁ t + f₂ t) := h01.add h₂
  have e1 : iteratedDeriv n (fun t ↦ (f₀ t - f₁ t + f₂ t) - f₃ t) x =
      iteratedDeriv n (fun t ↦ f₀ t - f₁ t + f₂ t) x - iteratedDeriv n f₃ x :=
    iteratedDeriv_sub (h012.contDiffAt.of_le hle) (h₃.contDiffAt.of_le hle)
  have e2 : iteratedDeriv n (fun t ↦ (f₀ t - f₁ t) + f₂ t) x =
      iteratedDeriv n (fun t ↦ f₀ t - f₁ t) x + iteratedDeriv n f₂ x :=
    iteratedDeriv_add (h01.contDiffAt.of_le hle) (h₂.contDiffAt.of_le hle)
  have e3 : iteratedDeriv n (fun t ↦ f₀ t - f₁ t) x =
      iteratedDeriv n f₀ x - iteratedDeriv n f₁ x :=
    iteratedDeriv_sub (h₀.contDiffAt.of_le hle) (h₁.contDiffAt.of_le hle)
  rw [e1, e2, e3]

/-- Explicit formula for all mixed coordinate iterated derivatives of `gevreyFourMarginalKernel`. -/
theorem iteratedDeriv_gevreyFourMarginalKernel (α β : ℕ) (X S : ℝ) :
    iteratedDeriv α (fun x ↦ iteratedDeriv β (fun s ↦ gevreyFourMarginalKernel x s) S) X =
      iteratedDeriv α gevreyPartition X * iteratedDeriv (β + 4) gevreyOddCubic S -
        6 * iteratedDeriv (α + 1) gevreyPartition X * iteratedDeriv (β + 3) gevreyOddCubic S +
        11 * iteratedDeriv (α + 2) gevreyPartition X * iteratedDeriv (β + 2) gevreyOddCubic S -
        6 * iteratedDeriv (α + 3) gevreyPartition X * iteratedDeriv (β + 1) gevreyOddCubic S := by
  have hφ : ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k gevreyOddCubic) :=
    contDiff_iteratedDeriv_gevreyOddCubic
  have hω : ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k gevreyPartition) :=
    contDiff_iteratedDeriv_gevreyPartition
  have hinner : (fun x ↦ iteratedDeriv β (fun s ↦ gevreyFourMarginalKernel x s) S) =
      fun x ↦
        gevreyPartition x * iteratedDeriv (β + 4) gevreyOddCubic S -
          6 * iteratedDeriv 1 gevreyPartition x * iteratedDeriv (β + 3) gevreyOddCubic S +
          11 * iteratedDeriv 2 gevreyPartition x * iteratedDeriv (β + 2) gevreyOddCubic S -
          6 * iteratedDeriv 3 gevreyPartition x * iteratedDeriv (β + 1) gevreyOddCubic S := by
    funext x
    simp only [gevreyFourMarginalKernel_def]
    rw [iteratedDeriv_linear_comb_four
      (contDiff_const.mul (hφ 4)) (contDiff_const.mul (hφ 3))
      (contDiff_const.mul (hφ 2)) (contDiff_const.mul (hφ 1))]
    simp only [iteratedDeriv_const_mul_field, TauCeti.iteratedDeriv_iteratedDeriv]
  rw [hinner, iteratedDeriv_linear_comb_four
    (contDiff_gevreyPartition.mul contDiff_const)
    ((contDiff_const.mul (hω 1)).mul contDiff_const)
    ((contDiff_const.mul (hω 2)).mul contDiff_const)
    ((contDiff_const.mul (hω 3)).mul contDiff_const)]
  have hm1 : ∀ (c d : ℝ) (k : ℕ),
      iteratedDeriv α (fun x ↦ c * iteratedDeriv k gevreyPartition x * d) X =
        c * iteratedDeriv (α + k) gevreyPartition X * d := fun c d k ↦ by
    have heq : (fun x ↦ c * iteratedDeriv k gevreyPartition x * d) =
        fun x ↦ (c * d) * iteratedDeriv k gevreyPartition x := by funext x; ring
    rw [heq, iteratedDeriv_const_mul_field, TauCeti.iteratedDeriv_iteratedDeriv]; ring
  rw [iteratedDeriv_mul_const_field, hm1, hm1, hm1]

/-- Gevrey-$2$ coordinate partial derivative bound for `gevreyFourMarginalKernel`. -/
theorem exists_gevrey_bound_gevreyFourMarginalKernel :
    ∃ C : ℝ, 0 < C ∧ ∀ (α β : ℕ) (X S : ℝ),
      |iteratedDeriv α (fun x ↦ iteratedDeriv β (fun s ↦ gevreyFourMarginalKernel x s) S) X| ≤
        C ^ (α + β + 1) * ((α + β).factorial : ℝ) ^ (2 : ℝ) := by
  obtain ⟨Cω0, hCω0, bω0⟩ := isGevreyClass_two_gevreyPartition.exists_bound
  obtain ⟨Cω1, hCω1, bω1⟩ :=
    (isGevreyClass_two_gevreyPartition.iteratedDeriv (by norm_num) 1).exists_bound
  obtain ⟨Cω2, hCω2, bω2⟩ :=
    (isGevreyClass_two_gevreyPartition.iteratedDeriv (by norm_num) 2).exists_bound
  obtain ⟨Cω3, hCω3, bω3⟩ :=
    (isGevreyClass_two_gevreyPartition.iteratedDeriv (by norm_num) 3).exists_bound
  obtain ⟨Cφ1, hCφ1, bφ1⟩ :=
    (isGevreyClass_two_gevreyOddCubic.iteratedDeriv (by norm_num) 1).exists_bound
  obtain ⟨Cφ2, hCφ2, bφ2⟩ :=
    (isGevreyClass_two_gevreyOddCubic.iteratedDeriv (by norm_num) 2).exists_bound
  obtain ⟨Cφ3, hCφ3, bφ3⟩ :=
    (isGevreyClass_two_gevreyOddCubic.iteratedDeriv (by norm_num) 3).exists_bound
  obtain ⟨Cφ4, hCφ4, bφ4⟩ :=
    (isGevreyClass_two_gevreyOddCubic.iteratedDeriv (by norm_num) 4).exists_bound
  let M : ℝ := max (max (max Cω0 Cω1) (max Cω2 Cω3)) (max (max Cφ1 Cφ2) (max Cφ3 Cφ4))
  let M₁ : ℝ := max M 1
  have hM₁1 : 1 ≤ M₁ := le_max_right M 1
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁1
  have hle_ω0 : Cω0 ≤ M₁ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hle_ω1 : Cω1 ≤ M₁ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hle_ω2 : Cω2 ≤ M₁ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hle_ω3 : Cω3 ≤ M₁ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hle_φ1 : Cφ1 ≤ M₁ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hle_φ2 : Cφ2 ≤ M₁ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hle_φ3 : Cφ3 ≤ M₁ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hle_φ4 : Cφ4 ≤ M₁ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
  refine ⟨24 * M₁ ^ 2, by positivity, fun α β X S ↦ ?_⟩
  rw [iteratedDeriv_gevreyFourMarginalKernel]
  have hfac_prod :
      (α.factorial : ℝ) ^ (2 : ℝ) * (β.factorial : ℝ) ^ (2 : ℝ) ≤
        ((α + β).factorial : ℝ) ^ (2 : ℝ) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (factorial_mul_factorial_le_add α β) (by norm_num)
  have hpair : ∀ (a b : ℝ) {Ca Cb : ℝ}, 0 < Ca → 0 < Cb → Ca ≤ M₁ → Cb ≤ M₁ →
      |a| ≤ Ca ^ (α + 1) * (α.factorial : ℝ) ^ (2 : ℝ) →
      |b| ≤ Cb ^ (β + 1) * (β.factorial : ℝ) ^ (2 : ℝ) →
      |a * b| ≤ M₁ ^ (α + β + 2) * ((α + β).factorial : ℝ) ^ (2 : ℝ) := by
    intro a b Ca Cb hCa hCb hCaM hCbM ha hb
    rw [abs_mul]
    calc
      |a| * |b|
        ≤ (M₁ ^ (α + 1) * (α.factorial : ℝ) ^ (2 : ℝ)) *
            (M₁ ^ (β + 1) * (β.factorial : ℝ) ^ (2 : ℝ)) :=
          mul_le_mul (ha.trans (by gcongr)) (hb.trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = (M₁ ^ (α + 1) * M₁ ^ (β + 1)) *
            ((α.factorial : ℝ) ^ (2 : ℝ) * (β.factorial : ℝ) ^ (2 : ℝ)) := by ring
      _ ≤ M₁ ^ (α + β + 2) * ((α + β).factorial : ℝ) ^ (2 : ℝ) := by
          rw [← pow_add, show α + 1 + (β + 1) = α + β + 2 by omega]; gcongr
  have ht0 := hpair _ _ hCω0 hCφ4 hle_ω0 hle_φ4 (bω0 α X)
    (by simpa only [TauCeti.iteratedDeriv_iteratedDeriv] using bφ4 β S)
  have ht1 := hpair _ _ hCω1 hCφ3 hle_ω1 hle_φ3
    (by simpa only [TauCeti.iteratedDeriv_iteratedDeriv] using bω1 α X)
    (by simpa only [TauCeti.iteratedDeriv_iteratedDeriv] using bφ3 β S)
  have ht2 := hpair _ _ hCω2 hCφ2 hle_ω2 hle_φ2
    (by simpa only [TauCeti.iteratedDeriv_iteratedDeriv] using bω2 α X)
    (by simpa only [TauCeti.iteratedDeriv_iteratedDeriv] using bφ2 β S)
  have ht3 := hpair _ _ hCω3 hCφ1 hle_ω3 hle_φ1
    (by simpa only [TauCeti.iteratedDeriv_iteratedDeriv] using bω3 α X)
    (by simpa only [TauCeti.iteratedDeriv_iteratedDeriv] using bφ1 β S)
  have h24 : (24 : ℝ) ≤ 24 ^ (α + β + 1) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) (by omega : 1 ≤ α + β + 1)
  have hMsq : M₁ ^ (α + β + 2) ≤ (M₁ ^ 2) ^ (α + β + 1) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hM₁1 (by omega)
  let t0 := iteratedDeriv α gevreyPartition X * iteratedDeriv (β + 4) gevreyOddCubic S
  let t1 := iteratedDeriv (α + 1) gevreyPartition X * iteratedDeriv (β + 3) gevreyOddCubic S
  let t2 := iteratedDeriv (α + 2) gevreyPartition X * iteratedDeriv (β + 2) gevreyOddCubic S
  let t3 := iteratedDeriv (α + 3) gevreyPartition X * iteratedDeriv (β + 1) gevreyOddCubic S
  have htri : |t0 - 6 * t1 + 11 * t2 - 6 * t3| ≤ |t0| + 6 * |t1| + 11 * |t2| + 6 * |t3| := by
    have hA := abs_sub_le (t0 - 6 * t1 + 11 * t2) 0 (6 * t3)
    have hB := abs_add_le (t0 - 6 * t1) (11 * t2)
    have hC := abs_sub_le t0 0 (6 * t1)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)] at hA hB hC
    linarith
  have hlin : |t0 - 6 * t1 + 11 * t2 - 6 * t3| ≤
      24 * (M₁ ^ (α + β + 2) * ((α + β).factorial : ℝ) ^ (2 : ℝ)) := by
    change |t0| ≤ _ at ht0; change |t1| ≤ _ at ht1; change |t2| ≤ _ at ht2; change |t3| ≤ _ at ht3
    linarith
  have hmul_assoc :
      iteratedDeriv α gevreyPartition X * iteratedDeriv (β + 4) gevreyOddCubic S -
        6 * iteratedDeriv (α + 1) gevreyPartition X * iteratedDeriv (β + 3) gevreyOddCubic S +
        11 * iteratedDeriv (α + 2) gevreyPartition X * iteratedDeriv (β + 2) gevreyOddCubic S -
        6 * iteratedDeriv (α + 3) gevreyPartition X * iteratedDeriv (β + 1) gevreyOddCubic S =
      t0 - 6 * t1 + 11 * t2 - 6 * t3 := by dsimp only [t0, t1, t2, t3]; ring
  rw [hmul_assoc]
  calc
    |t0 - 6 * t1 + 11 * t2 - 6 * t3|
      ≤ 24 * (M₁ ^ (α + β + 2) * ((α + β).factorial : ℝ) ^ (2 : ℝ)) := hlin
    _ ≤ 24 ^ (α + β + 1) * ((M₁ ^ 2) ^ (α + β + 1) * ((α + β).factorial : ℝ) ^ (2 : ℝ)) := by
        gcongr
    _ = (24 * M₁ ^ 2) ^ (α + β + 1) * ((α + β).factorial : ℝ) ^ (2 : ℝ) := by
        rw [mul_pow, mul_assoc]

/-- Super-exponential admissibility derivative bound for `gevreyFourMarginalKernel`:
there exists $C_0 > 0$ such that
$|\partial_X^\alpha \partial_S^\beta W(X, S)| \le (C_0(\alpha+\beta+2))^{C_0(\alpha+\beta+2)}$
for all $\alpha, \beta \in \mathbb{N}$ and $X, S \in \mathbb{R}$. -/
theorem exists_admissible_bound_gevreyFourMarginalKernel :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (α β : ℕ) (X S : ℝ),
      |iteratedDeriv α (fun x ↦ iteratedDeriv β (fun s ↦ gevreyFourMarginalKernel x s) S) X| ≤
        (C₀ * (α + β + 2)) ^ (C₀ * (α + β + 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_gevrey_bound_gevreyFourMarginalKernel
  let C₀ : ℝ := max C 3
  have hC₀3 : 3 ≤ C₀ := le_max_right C 3
  have hCC₀ : C ≤ C₀ := le_max_left C 3
  refine ⟨C₀, by linarith, fun α β X S ↦ ?_⟩
  let n : ℕ := α + β
  have hn_cast : (n : ℝ) = (α : ℝ) + (β : ℝ) := Nat.cast_add α β
  have hbase1 : (1 : ℝ) ≤ C₀ * (n + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac2 : ((n.factorial : ℝ) ^ (2 : ℝ)) ≤ (C₀ * (n + 2)) ^ (2 * n) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      (n.factorial : ℝ) ^ 2 ≤ (((n : ℝ) + 2) ^ n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)) 2
      _ = ((n : ℝ) + 2) ^ (2 * n) := by rw [← pow_mul, mul_comm]
      _ ≤ (C₀ * (n + 2)) ^ (2 * n) :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) _
  have hCpow : C ^ (n + 1) ≤ (C₀ * (n + 2)) ^ (n + 1) :=
    pow_le_pow_left₀ hC.le (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) _
  calc
    |iteratedDeriv α (fun x ↦ iteratedDeriv β (fun s ↦ gevreyFourMarginalKernel x s) S) X|
      ≤ (C₀ * (n + 2)) ^ (n + 1) * (C₀ * (n + 2)) ^ (2 * n) :=
        (hbound α β X S).trans (by gcongr)
    _ = (C₀ * (n + 2)) ^ (((3 * n + 1 : ℕ) : ℝ)) := by
        rw [← pow_add, show n + 1 + 2 * n = 3 * n + 1 by omega, Real.rpow_natCast]
    _ ≤ (C₀ * (n + 2)) ^ (C₀ * (n + 2)) :=
        Real.rpow_le_rpow_of_exponent_le hbase1
          (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    _ = (C₀ * (α + β + 2)) ^ (C₀ * (α + β + 2)) := by rw [hn_cast]

/-! #### Vanishing line marginals -/

private noncomputable def lineAntideriv (j : Fin 4) (X S : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ =>
    gevreyPartition X * iteratedDeriv 3 gevreyOddCubic S -
      6 * iteratedDeriv 1 gevreyPartition X * iteratedDeriv 2 gevreyOddCubic S +
      11 * iteratedDeriv 2 gevreyPartition X * iteratedDeriv 1 gevreyOddCubic S -
      6 * iteratedDeriv 3 gevreyPartition X * gevreyOddCubic S
  | ⟨1, _⟩ =>
    gevreyPartition X * iteratedDeriv 3 gevreyOddCubic S -
      5 * iteratedDeriv 1 gevreyPartition X * iteratedDeriv 2 gevreyOddCubic S +
      6 * iteratedDeriv 2 gevreyPartition X * iteratedDeriv 1 gevreyOddCubic S
  | ⟨2, _⟩ =>
    gevreyPartition X * iteratedDeriv 3 gevreyOddCubic S -
      4 * iteratedDeriv 1 gevreyPartition X * iteratedDeriv 2 gevreyOddCubic S +
      3 * iteratedDeriv 2 gevreyPartition X * iteratedDeriv 1 gevreyOddCubic S
  | ⟨3, _⟩ =>
    gevreyPartition X * iteratedDeriv 3 gevreyOddCubic S -
      3 * iteratedDeriv 1 gevreyPartition X * iteratedDeriv 2 gevreyOddCubic S +
      2 * iteratedDeriv 2 gevreyPartition X * iteratedDeriv 1 gevreyOddCubic S

private lemma lineAntideriv_eq_zero_of_snd_notMem_Icc (j : Fin 4) {X S : ℝ}
    (hS : S ∉ Set.Icc (-1 / 2) (1 / 2)) : lineAntideriv j X S = 0 := by
  fin_cases j <;>
    simp only [lineAntideriv,
      gevreyOddCubic_eq_zero_of_notMem_Icc hS,
      iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 1 hS,
      iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 2 hS,
      iteratedDeriv_gevreyOddCubic_eq_zero_of_notMem_Icc 3 hS] <;>
    ring

private lemma hasDerivAt_term_line (k m : ℕ) (j : ℝ) (u s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ iteratedDeriv k gevreyPartition (u - j * t) *
        iteratedDeriv m gevreyOddCubic t)
      ((-j) * iteratedDeriv (k + 1) gevreyPartition (u - j * s) *
          iteratedDeriv m gevreyOddCubic s +
        iteratedDeriv k gevreyPartition (u - j * s) *
          iteratedDeriv (m + 1) gevreyOddCubic s) s := by
  have hline : HasDerivAt (fun t : ℝ ↦ u - j * t) (-j) s := by
    convert (hasDerivAt_const s u).fun_sub ((hasDerivAt_id s).const_mul j) using 1
    · funext t; simp
    · ring
  have hω := hasDerivAt_iteratedDeriv_of_contDiff contDiff_gevreyPartition k (u - j * s)
  have hφ := hasDerivAt_iteratedDeriv_of_contDiff contDiff_gevreyOddCubic m s
  convert (hω.comp s hline).fun_mul hφ using 1
  · funext t; rfl
  · dsimp only [Function.comp_def]; ring

private lemma hasDerivAt_lineAntideriv (j : Fin 4) (u s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lineAntideriv j (u - (j : ℝ) * t) t)
      (gevreyFourMarginalKernel (u - (j : ℝ) * s) s) s := by
  fin_cases j
  · simp only [lineAntideriv, Nat.cast_zero, zero_mul, sub_zero]
    have h0 := hasDerivAt_term_line 0 3 0 u s
    have h1 := (hasDerivAt_term_line 1 2 0 u s).const_mul 6
    have h2 := (hasDerivAt_term_line 2 1 0 u s).const_mul 11
    have h3 := (hasDerivAt_term_line 3 0 0 u s).const_mul 6
    convert ((h0.fun_sub h1).fun_add h2).fun_sub h3 using 1
    · funext t; simp only [iteratedDeriv_zero, zero_mul, sub_zero]; ring
    · simp only [gevreyFourMarginalKernel_def, iteratedDeriv_zero, zero_mul, sub_zero]; ring
  · simp only [lineAntideriv, Nat.cast_one]
    have h0 := hasDerivAt_term_line 0 3 1 u s
    have h1 := (hasDerivAt_term_line 1 2 1 u s).const_mul 5
    have h2 := (hasDerivAt_term_line 2 1 1 u s).const_mul 6
    convert (h0.fun_sub h1).fun_add h2 using 1
    · funext t; simp only [iteratedDeriv_zero]; ring
    · simp only [gevreyFourMarginalKernel_def, iteratedDeriv_zero]; ring
  · simp only [lineAntideriv, Nat.cast_ofNat]
    have h0 := hasDerivAt_term_line 0 3 2 u s
    have h1 := (hasDerivAt_term_line 1 2 2 u s).const_mul 4
    have h2 := (hasDerivAt_term_line 2 1 2 u s).const_mul 3
    convert (h0.fun_sub h1).fun_add h2 using 1
    · funext t; simp only [iteratedDeriv_zero]; ring
    · simp only [gevreyFourMarginalKernel_def, iteratedDeriv_zero]; ring
  · simp only [lineAntideriv, Nat.cast_ofNat]
    have h0 := hasDerivAt_term_line 0 3 3 u s
    have h1 := (hasDerivAt_term_line 1 2 3 u s).const_mul 3
    have h2 := (hasDerivAt_term_line 2 1 3 u s).const_mul 2
    convert (h0.fun_sub h1).fun_add h2 using 1
    · funext t; simp only [iteratedDeriv_zero]; ring
    · simp only [gevreyFourMarginalKernel_def, iteratedDeriv_zero]; ring

/-- Along each of the four slopes $j \in \{0, 1, 2, 3\}$, the slice
$s \mapsto W(u - j s, s)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_gevreyFourMarginalKernel_line (j : Fin 4) (u : ℝ) :
    Integrable (fun s : ℝ ↦ gevreyFourMarginalKernel (u - (j : ℝ) * s) s) := by
  have hcont : Continuous (fun s : ℝ ↦ gevreyFourMarginalKernel (u - (j : ℝ) * s) s) :=
    contDiff_gevreyFourMarginalKernel.continuous.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_id)
  have hsupp : HasCompactSupport (fun s : ℝ ↦ gevreyFourMarginalKernel (u - (j : ℝ) * s) s) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hs ↦
      (mem_Icc_of_gevreyFourMarginalKernel_ne_zero hs).2
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Four vanishing line marginals of `gevreyFourMarginalKernel`: for every
$j \in \{0, 1, 2, 3\}$ and every $u \in \mathbb{R}$,
$\int_{\mathbb{R}} W(u - j s, s)\,\mathrm{d}s = 0$. -/
theorem integral_gevreyFourMarginalKernel_line (j : Fin 4) (u : ℝ) :
    ∫ s : ℝ, gevreyFourMarginalKernel (u - (j : ℝ) * s) s = 0 := by
  have hint := integrable_gevreyFourMarginalKernel_line j u
  have hcont : Continuous (fun s : ℝ ↦ gevreyFourMarginalKernel (u - (j : ℝ) * s) s) :=
    contDiff_gevreyFourMarginalKernel.continuous.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_id)
  have hcompl : ∫ s in (Set.Ioc (-1 : ℝ) 1)ᶜ, gevreyFourMarginalKernel (u - (j : ℝ) * s) s = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ hs ↦
      gevreyFourMarginalKernel_eq_zero_of_snd_notMem_Icc fun hmem ↦
        hs ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hfull : ∫ s : ℝ, gevreyFourMarginalKernel (u - (j : ℝ) * s) s =
      ∫ s in (-1 : ℝ)..1, gevreyFourMarginalKernel (u - (j : ℝ) * s) s := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hadd := MeasureTheory.integral_add_compl (measurableSet_Ioc (a := (-1 : ℝ)) (b := 1)) hint
    linarith
  rw [hfull, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_lineAntideriv j u s) (hcont.intervalIntegrable (-1) 1),
    lineAntideriv_eq_zero_of_snd_notMem_Icc j (by norm_num : (1 : ℝ) ∉ Set.Icc (-1 / 2) (1 / 2)),
    lineAntideriv_eq_zero_of_snd_notMem_Icc j (by norm_num : (-1 : ℝ) ∉ Set.Icc (-1 / 2) (1 / 2)),
    sub_self]

/-! #### Spatial sum and exact bivariate scale recovery -/

/-- For every $x, s \in \mathbb{R}$, the integer-shift series
$m \mapsto W(x - m, s)$ is summable (with finite support). -/
theorem summable_gevreyFourMarginalKernel_int (x s : ℝ) :
    Summable (fun m : ℤ ↦ gevreyFourMarginalKernel (x - m) s) :=
  summable_of_ne_finset_zero (s := Finset.Icc (⌊x⌋ - 2) ⌈x⌉) fun m hm ↦ by
    rw [gevreyFourMarginalKernel_def,
      show gevreyPartition (x - m) = iteratedDeriv 0 gevreyPartition (x - m) by simp,
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 0 x hm,
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 1 x hm,
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 2 x hm,
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 3 x hm]
    ring

/-- Finite-window spatial sum of `gevreyFourMarginalKernel`: whenever $A \le x - 2$ and
$x \le B$, we have $\sum_{m = A}^B W(x - m, s) = \varphi^{(4)}(s)$. -/
theorem finset_sum_gevreyFourMarginalKernel_int {x s : ℝ} {A B : ℤ}
    (hA : (A : ℝ) ≤ x - 2) (hB : x ≤ (B : ℝ)) :
    ∑ m ∈ Finset.Icc A B, gevreyFourMarginalKernel (x - m) s =
      iteratedDeriv 4 gevreyOddCubic s := by
  have hAB : A ≤ B := by exact_mod_cast (show (A : ℝ) ≤ (B : ℝ) by linarith)
  simp only [gevreyFourMarginalKernel_def, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [finset_sum_gevreyPartition_int hAB (by linarith) (by linarith),
    finset_sum_iteratedDeriv_gevreyPartition_int (by norm_num) hA hB,
    finset_sum_iteratedDeriv_gevreyPartition_int (by norm_num) hA hB,
    finset_sum_iteratedDeriv_gevreyPartition_int (by norm_num) hA hB]
  ring

/-- Exact spatial sum of `gevreyFourMarginalKernel`: for all $x, s \in \mathbb{R}$,
$\sum_{m \in \mathbb{Z}} W(x - m, s) = \varphi^{(4)}(s)$. -/
theorem tsum_gevreyFourMarginalKernel_int (x s : ℝ) :
    ∑' m : ℤ, gevreyFourMarginalKernel (x - m) s = iteratedDeriv 4 gevreyOddCubic s := by
  rw [tsum_eq_sum (s := Finset.Icc (⌊x⌋ - 2) ⌈x⌉) fun m hm ↦ by
    rw [gevreyFourMarginalKernel_def,
      show gevreyPartition (x - m) = iteratedDeriv 0 gevreyPartition (x - m) by simp,
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 0 x hm,
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 1 x hm,
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 2 x hm,
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 3 x hm]
    ring]
  exact finset_sum_gevreyFourMarginalKernel_int
    (by push_cast; linarith [Int.floor_le x]) (Int.le_ceil x)

/-- Rescaled spatial sum corollary:
$\sum_{m \in \mathbb{Z}} W(x / a - m, t / a) = \varphi^{(4)}(t / a)$. -/
theorem tsum_gevreyFourMarginalKernel_div (x t a : ℝ) :
    ∑' m : ℤ, gevreyFourMarginalKernel (x / a - m) (t / a) =
      iteratedDeriv 4 gevreyOddCubic (t / a) :=
  tsum_gevreyFourMarginalKernel_int (x / a) (t / a)

/-- Integrability of the rescaled spatial sum
$a \mapsto (\sum_{m \in \mathbb{Z}} W(x / a - m, t / a)) / a^2$ on $(0, \infty)$ for $t \ne 0$. -/
theorem integrableOn_tsum_gevreyFourMarginalKernel_div_sq (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    IntegrableOn
      (fun a : ℝ ↦ (∑' m : ℤ, gevreyFourMarginalKernel (x / a - m) (t / a)) / a ^ 2)
      (Set.Ioi 0) := by
  simp_rw [tsum_gevreyFourMarginalKernel_div]
  exact integrableOn_iteratedDeriv_four_gevreyOddCubic_div_sq ht

/-- Full bivariate scale recovery for `gevreyFourMarginalKernel`: for all
$x \in \mathbb{R}$ and $t \ne 0$,
$\int_0^\infty (\sum_{m \in \mathbb{Z}} W(x / a - m, t / a)) / a^2\,\mathrm{d}a = 1 / t$. -/
theorem integral_Ioi_tsum_gevreyFourMarginalKernel_div_sq (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), (∑' m : ℤ, gevreyFourMarginalKernel (x / a - m) (t / a)) / a ^ 2 =
      1 / t := by
  simp_rw [tsum_gevreyFourMarginalKernel_div]
  exact integral_Ioi_iteratedDeriv_four_gevreyOddCubic_div_sq ht
