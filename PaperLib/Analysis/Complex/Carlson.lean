module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polynomial-Growth Carlson's Theorem on Right Half-Planes

This module develops finite right-half-plane Blaschke products and proves polynomial-growth
versions of Carlson's uniqueness theorem on closed right half-planes via the maximum modulus
principle on right half-disks and the divergence of the harmonic series:

1. **Finite right-half-plane Blaschke products**:
   `Complex.rightHalfPlaneBlaschke` defines the finite Blaschke product
   $B_N(z) = \prod_{k=1}^N \frac{z - k}{z + k}$ with simple zeros at $1, \dots, N$, unimodularity
   $\|B_N(z)\| = 1$ on the imaginary axis $\mathrm{Re}(z) = 0$, contraction $\|B_N(z)\| \le 1$
   on $\mathrm{Re}(z) \ge 0$, semicircle lower bounds on $\|z\| = R > N$, and pointwise decay
   $\|B_N(z)\| \to 0$ as $N \to \infty$ for every $z$ with $\mathrm{Re}(z) > 0$.
2. **Bounded and polynomial-growth Carlson theorems**:
   `Complex.eq_zero_of_bounded_rightHalfPlane_of_vanish_nat`,
   `Complex.eq_zero_of_polyGrowth_rightHalfPlane_of_vanish_nat`,
   `Complex.eq_zero_of_polyGrowth_halfPlane_of_vanish_shift`, and
   `Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift`: any function continuous on
   $\{z \in \mathbb{C} \mid x_0 \le \mathrm{Re}(z)\}$, holomorphic on
   $\{z \in \mathbb{C} \mid x_0 < \mathrm{Re}(z)\}$, and of polynomial growth on the closed
   half-plane is uniquely determined by its values on $\{x_0 + n \mid n \ge N_0\}$.
3. **Non-vacuity and sharpness**:
   `Complex.carlson_nonvacuous_witness` exhibits a concrete nonconstant uniqueness application
   ($z \mapsto z^2 + 1$), and `Complex.carlson_sharpness_sin_pi` proves that
   $z \mapsto \sin(\pi z)$ is entire, vanishes at all natural numbers, satisfies the
   exponential-type-$\pi$ bound $\|\sin(\pi z)\| \le e^{\pi \|z\|}$, and evaluates to $1 \ne 0$ at
   $z = 1/2$.

## Main declarations

* `Complex.rightHalfPlaneBlaschke`, `Complex.rightHalfPlaneBlaschke_def`,
  `Complex.rightHalfPlaneBlaschke_zero`, `Complex.rightHalfPlaneBlaschke_succ`,
  `Complex.rightHalfPlaneBlaschke_natCast_eq_zero`, `Complex.rightHalfPlaneBlaschke_ne_zero`,
  `Complex.rightHalfPlaneBlaschke_eq_zero_iff`: finite right-half-plane Blaschke product and its
  zero set.
* `Complex.differentiableOn_rightHalfPlaneBlaschke`,
  `Complex.continuousOn_rightHalfPlaneBlaschke`,
  `Complex.norm_rightHalfPlaneBlaschke_eq_one_of_re_eq_zero`,
  `Complex.norm_rightHalfPlaneBlaschke_le_one`,
  `Complex.norm_rightHalfPlaneBlaschke_ge_of_norm_eq`,
  `Complex.tendsto_norm_rightHalfPlaneBlaschke_atTop`: analyticity, norm bounds, and decay to zero
  on the open right half-plane.
* `Complex.eq_zero_of_bounded_rightHalfPlane_of_vanish_nat`: bounded Carlson uniqueness theorem on
  the right half-plane.
* `Complex.eq_zero_of_polyGrowth_rightHalfPlane_of_vanish_nat`: polynomial-growth Carlson uniqueness
  theorem on the right half-plane.
* `Complex.eq_zero_of_polyGrowth_halfPlane_of_vanish_shift`: shifted half-plane, tail-vanishing
  polynomial-growth Carlson uniqueness theorem.
* `Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift`: uniqueness of two polynomial-growth
  holomorphic functions agreeing on a shifted natural tail.
* `Complex.carlson_nonvacuous_witness`, `Complex.carlson_sharpness_sin_pi`: non-vacuity and
  exponential-type-$\pi$ sharpness witnesses.

## References

* Yuanchen Zhao, Dong E. Liu, *Extracting Error Thresholds through the Framework of Approximate
  Quantum Error Correction Condition*, arXiv:2312.16991 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Complex

section Blaschke

/-- The finite right-half-plane Blaschke product of order `N` with simple zeros at `1, …, N`,
defined by `∏ k ∈ Finset.Icc 1 N, (z - k) / (z + k)`. -/
noncomputable def rightHalfPlaneBlaschke (N : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 N, (z - (k : ℂ)) / (z + (k : ℂ))

/-- Definitional expansion of `Complex.rightHalfPlaneBlaschke`. -/
theorem rightHalfPlaneBlaschke_def (N : ℕ) (z : ℂ) :
    rightHalfPlaneBlaschke N z = ∏ k ∈ Finset.Icc 1 N, (z - (k : ℂ)) / (z + (k : ℂ)) :=
  rfl

/-- The order-zero right-half-plane Blaschke product is identically `1`. -/
@[simp, grind =]
theorem rightHalfPlaneBlaschke_zero (z : ℂ) : rightHalfPlaneBlaschke 0 z = 1 := by
  simp [rightHalfPlaneBlaschke]

/-- Recurrence relating `rightHalfPlaneBlaschke (N + 1)` to `rightHalfPlaneBlaschke N`. -/
theorem rightHalfPlaneBlaschke_succ (N : ℕ) (z : ℂ) :
    rightHalfPlaneBlaschke (N + 1) z =
      rightHalfPlaneBlaschke N z * ((z - ((N + 1 : ℕ) : ℂ)) / (z + ((N + 1 : ℕ) : ℂ))) := by
  simp only [rightHalfPlaneBlaschke]
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos N)]

private lemma add_natCast_ne_zero_of_re_gt_neg_one {z : ℂ} {k : ℕ}
    (hz : -1 < z.re) (hk : 1 ≤ k) : z + (k : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma sq_norm_add_sub_sq_norm_sub_natCast (z : ℂ) (k : ℕ) :
    ‖z + (k : ℂ)‖ ^ 2 - ‖z - (k : ℂ)‖ ^ 2 = 4 * (k : ℝ) * z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im, natCast_re, natCast_im, add_zero, sub_zero]
  ring

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hft hgt) (Finset.prod_nonneg hft) (hfa.trans hga)

/-- The finite Blaschke product `rightHalfPlaneBlaschke N` vanishes at every integer `k` with
`1 ≤ k ≤ N`. -/
theorem rightHalfPlaneBlaschke_natCast_eq_zero {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    rightHalfPlaneBlaschke N (k : ℂ) = 0 := by
  rw [rightHalfPlaneBlaschke]
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hk1, hkN⟩) (by simp)

/-- On the closed right half-plane, `rightHalfPlaneBlaschke N` is nonzero away from `1, …, N`. -/
theorem rightHalfPlaneBlaschke_ne_zero {N : ℕ} {z : ℂ} (hre : 0 ≤ z.re)
    (hne : ∀ k ∈ Finset.Icc 1 N, z ≠ (k : ℂ)) : rightHalfPlaneBlaschke N z ≠ 0 := by
  rw [rightHalfPlaneBlaschke]
  refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ div_ne_zero ?_ ?_
  · exact sub_ne_zero.mpr (hne k hk)
  · exact add_natCast_ne_zero_of_re_gt_neg_one (by linarith) (Finset.mem_Icc.mp hk).1

/-- Zero-set characterization of `rightHalfPlaneBlaschke N` on the closed right half-plane. -/
theorem rightHalfPlaneBlaschke_eq_zero_iff {N : ℕ} {z : ℂ} (hre : 0 ≤ z.re) :
    rightHalfPlaneBlaschke N z = 0 ↔ ∃ k ∈ Finset.Icc 1 N, z = (k : ℂ) := by
  constructor
  · intro hz
    by_contra h
    push Not at h
    exact rightHalfPlaneBlaschke_ne_zero hre h hz
  · rintro ⟨k, hk, rfl⟩
    exact rightHalfPlaneBlaschke_natCast_eq_zero (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- The finite right-half-plane Blaschke product is complex differentiable on `{z | -1 < z.re}`. -/
theorem differentiableOn_rightHalfPlaneBlaschke (N : ℕ) :
    DifferentiableOn ℂ (rightHalfPlaneBlaschke N) {z : ℂ | -1 < z.re} := by
  induction N with
  | zero =>
    have hfun : rightHalfPlaneBlaschke 0 = fun _ ↦ (1 : ℂ) := funext rightHalfPlaneBlaschke_zero
    rw [hfun]
    exact differentiableOn_const 1
  | succ N ih =>
    have hfun : rightHalfPlaneBlaschke (N + 1) =
        fun z ↦ rightHalfPlaneBlaschke N z *
          ((z - ((N + 1 : ℕ) : ℂ)) / (z + ((N + 1 : ℕ) : ℂ))) :=
      funext (rightHalfPlaneBlaschke_succ N)
    rw [hfun]
    refine ih.mul ((differentiableOn_id.sub_const _).div (differentiableOn_id.add_const _) ?_)
    intro z hz
    exact add_natCast_ne_zero_of_re_gt_neg_one hz (Nat.succ_pos N)

/-- The finite right-half-plane Blaschke product is continuous on the closed right half-plane. -/
theorem continuousOn_rightHalfPlaneBlaschke (N : ℕ) :
    ContinuousOn (rightHalfPlaneBlaschke N) {z : ℂ | 0 ≤ z.re} :=
  (differentiableOn_rightHalfPlaneBlaschke N).continuousOn.mono fun _ (hz : 0 ≤ _) ↦
    show -1 < _ by linarith

/-- On the imaginary axis `z.re = 0`, every finite right-half-plane Blaschke product has unit
modulus. -/
theorem norm_rightHalfPlaneBlaschke_eq_one_of_re_eq_zero (N : ℕ) {z : ℂ} (hz : z.re = 0) :
    ‖rightHalfPlaneBlaschke N z‖ = 1 := by
  rw [rightHalfPlaneBlaschke, norm_prod]
  refine Finset.prod_eq_one fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hden : ‖z + (k : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (add_natCast_ne_zero_of_re_gt_neg_one (by linarith) hk1)
  have hsq : ‖z - (k : ℂ)‖ ^ 2 = ‖z + (k : ℂ)‖ ^ 2 := by
    have h := sq_norm_add_sub_sq_norm_sub_natCast z k
    rw [hz, mul_zero] at h
    linarith
  have hnorm : ‖z - (k : ℂ)‖ = ‖z + (k : ℂ)‖ := by
    nlinarith [norm_nonneg (z - (k : ℂ)), norm_nonneg (z + (k : ℂ))]
  rw [norm_div, hnorm, div_self hden]

/-- On the closed right half-plane `0 ≤ z.re`, every finite Blaschke product has modulus at most
`1`. -/
theorem norm_rightHalfPlaneBlaschke_le_one (N : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖rightHalfPlaneBlaschke N z‖ ≤ 1 := by
  rw [rightHalfPlaneBlaschke, norm_prod]
  calc
    ∏ k ∈ Finset.Icc 1 N, ‖(z - (k : ℂ)) / (z + (k : ℂ))‖
        ≤ ∏ _k ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine finset_prod_le_prod_real _ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hden_pos : 0 < ‖z + (k : ℂ)‖ :=
            norm_pos_iff.mpr (add_natCast_ne_zero_of_re_gt_neg_one (by linarith) hk1)
          have hsq : ‖z - (k : ℂ)‖ ^ 2 ≤ ‖z + (k : ℂ)‖ ^ 2 := by
            have h := sq_norm_add_sub_sq_norm_sub_natCast z k
            have hnonneg : 0 ≤ 4 * (k : ℝ) * z.re := by positivity
            linarith
          have hnorm : ‖z - (k : ℂ)‖ ≤ ‖z + (k : ℂ)‖ := by
            nlinarith [norm_nonneg (z - (k : ℂ)), norm_nonneg (z + (k : ℂ))]
          rw [norm_div]
          exact (div_le_one hden_pos).mpr hnorm
    _ = 1 := by simp

/-- Lower bound for `‖rightHalfPlaneBlaschke N z‖` on a circle `‖z‖ = R` of radius `R > N`. -/
theorem norm_rightHalfPlaneBlaschke_ge_of_norm_eq {N : ℕ} {R : ℝ} (hRN : (N : ℝ) < R)
    {z : ℂ} (hz : ‖z‖ = R) :
    ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N ≤ ‖rightHalfPlaneBlaschke N z‖ := by
  have hbase_nonneg : 0 ≤ (R - (N : ℝ)) / (R + (N : ℝ)) := by
    apply div_nonneg <;> linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [rightHalfPlaneBlaschke, norm_prod]
  have hcard : (Finset.Icc 1 N).card = N := by simp
  calc
    ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N
        = ∏ _k ∈ Finset.Icc 1 N, ((R - (N : ℝ)) / (R + (N : ℝ))) := by
          rw [Finset.prod_const, hcard]
    _ ≤ ∏ k ∈ Finset.Icc 1 N, ‖(z - (k : ℂ)) / (z + (k : ℂ))‖ := by
          refine finset_prod_le_prod_real _ (fun _ _ ↦ hbase_nonneg) fun k hk ↦ ?_
          have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have hnum : R - (N : ℝ) ≤ ‖z - (k : ℂ)‖ := by
            have htri : ‖z‖ - ‖(k : ℂ)‖ ≤ ‖z - (k : ℂ)‖ := norm_sub_norm_le z (k : ℂ)
            rw [hz, Complex.norm_natCast] at htri
            linarith
          have hden_le : ‖z + (k : ℂ)‖ ≤ R + (N : ℝ) := by
            have htri : ‖z + (k : ℂ)‖ ≤ ‖z‖ + ‖(k : ℂ)‖ := norm_add_le z (k : ℂ)
            rw [hz, Complex.norm_natCast] at htri
            linarith
          have hden_pos : 0 < ‖z + (k : ℂ)‖ := by
            have htri : ‖z‖ - ‖(k : ℂ)‖ ≤ ‖z + (k : ℂ)‖ := by
              simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le z (-(k : ℂ))
            rw [hz, Complex.norm_natCast] at htri
            linarith
          rw [norm_div]
          exact div_le_div₀ (by linarith) hnum hden_pos hden_le

private lemma tendsto_sum_blaschke_weights_atTop {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) / ‖z + (k : ℂ)‖ ^ 2) atTop atTop := by
  let K : ℕ := max 1 ⌈‖z‖⌉₊
  have hK1 : 1 ≤ K := le_max_left 1 ⌈‖z‖⌉₊
  have hKz : ‖z‖ ≤ (K : ℝ) := (Nat.le_ceil ‖z‖).trans (by exact_mod_cast le_max_right 1 ⌈‖z‖⌉₊)
  have hharm : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hharm_icc : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) atTop atTop := by
    refine hharm.congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos N), ih]
      push_cast
      rfl
  have hsub_top :
      Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) - ∑ k ∈ Finset.Icc 1 (K - 1), (1 / (k : ℝ)))
        atTop atTop := by
    rw [Filter.tendsto_atTop] at hharm_icc ⊢
    intro b
    exact (hharm_icc (b + ∑ k ∈ Finset.Icc 1 (K - 1), (1 / (k : ℝ)))).mono fun N hN ↦ by
      linarith
  have htail :
      Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) *
        ((∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) - ∑ k ∈ Finset.Icc 1 (K - 1), (1 / (k : ℝ))))
        atTop atTop :=
    hsub_top.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ htail
  filter_upwards [eventually_ge_atTop K] with N hKN
  have hsplit : ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) =
      (∑ k ∈ Finset.Icc 1 (K - 1), (1 / (k : ℝ))) + ∑ k ∈ Finset.Icc K N, (1 / (k : ℝ)) := by
    have hdisj : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_Icc.mp hk1).2
      have h2 := (Finset.mem_Icc.mp hk2).1
      omega
    have hunion : Finset.Icc 1 (K - 1) ∪ Finset.Icc K N = Finset.Icc 1 N := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  have hsub : (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) - ∑ k ∈ Finset.Icc 1 (K - 1), (1 / (k : ℝ)) =
      ∑ k ∈ Finset.Icc K N, (1 / (k : ℝ)) := by linarith
  rw [hsub, Finset.mul_sum]
  have hle_sub :
      ∑ k ∈ Finset.Icc K N, (k : ℝ) / ‖z + (k : ℂ)‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) / ‖z + (k : ℂ)‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ by positivity
    exact Finset.mem_Icc.mpr ⟨hK1.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
  refine le_trans ?_ hle_sub
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := hK1.trans (Finset.mem_Icc.mp hk).1
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hden_pos : 0 < ‖z + (k : ℂ)‖ :=
    norm_pos_iff.mpr (add_natCast_ne_zero_of_re_gt_neg_one (by linarith)
      (hK1.trans (Finset.mem_Icc.mp hk).1))
  have hden_le : ‖z + (k : ℂ)‖ ≤ 2 * (k : ℝ) := by
    calc
      ‖z + (k : ℂ)‖ ≤ ‖z‖ + ‖(k : ℂ)‖ := norm_add_le z (k : ℂ)
      _ = ‖z‖ + (k : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ (K : ℝ) + (k : ℝ) := by linarith
      _ ≤ 2 * (k : ℝ) := by linarith
  have hsq_le : ‖z + (k : ℂ)‖ ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have hstep : (k : ℝ) / (4 * (k : ℝ) ^ 2) ≤ (k : ℝ) / ‖z + (k : ℂ)‖ ^ 2 :=
    div_le_div_of_nonneg_left hk_pos.le (sq_pos_of_pos hden_pos) hsq_le
  have hsimp : (1 / 4 : ℝ) * (1 / (k : ℝ)) = (k : ℝ) / (4 * (k : ℝ) ^ 2) := by
    field_simp
  linarith

/-- For every point `z` in the open right half-plane `0 < z.re`, the modulus
`‖rightHalfPlaneBlaschke N z‖` tends to `0` as `N → ∞`. -/
theorem tendsto_norm_rightHalfPlaneBlaschke_atTop {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N ↦ ‖rightHalfPlaneBlaschke N z‖) atTop (𝓝 0) := by
  have hsq_le : ∀ N : ℕ, ‖rightHalfPlaneBlaschke N z‖ ^ 2 ≤
      Real.exp (-(4 * z.re * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) / ‖z + (k : ℂ)‖ ^ 2)) := by
    intro N
    rw [rightHalfPlaneBlaschke, norm_prod, ← Finset.prod_pow]
    calc
      ∏ k ∈ Finset.Icc 1 N, ‖(z - (k : ℂ)) / (z + (k : ℂ))‖ ^ 2
          ≤ ∏ k ∈ Finset.Icc 1 N, Real.exp (-(4 * (k : ℝ) * z.re / ‖z + (k : ℂ)‖ ^ 2)) := by
            refine finset_prod_le_prod_real _ (fun _ _ ↦ sq_nonneg _) fun k hk ↦ ?_
            have hden_pos : 0 < ‖z + (k : ℂ)‖ :=
              norm_pos_iff.mpr (add_natCast_ne_zero_of_re_gt_neg_one (by linarith)
                (Finset.mem_Icc.mp hk).1)
            have hden_sq_ne : ‖z + (k : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
            have hdiff := sq_norm_add_sub_sq_norm_sub_natCast z k
            have hratio : ‖(z - (k : ℂ)) / (z + (k : ℂ))‖ ^ 2 =
                1 - 4 * (k : ℝ) * z.re / ‖z + (k : ℂ)‖ ^ 2 := by
              rw [norm_div, div_pow]
              field_simp
              linarith
            rw [hratio]
            have hexp := Real.add_one_le_exp (-(4 * (k : ℝ) * z.re / ‖z + (k : ℂ)‖ ^ 2))
            linarith
      _ = Real.exp (∑ k ∈ Finset.Icc 1 N, -(4 * (k : ℝ) * z.re / ‖z + (k : ℂ)‖ ^ 2)) := by
            rw [Real.exp_sum]
      _ = Real.exp (-(4 * z.re * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) / ‖z + (k : ℂ)‖ ^ 2)) := by
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
  have hsum_top := tendsto_sum_blaschke_weights_atTop hz
  have hexp_zero :
      Tendsto (fun N : ℕ ↦
        Real.exp (-(4 * z.re * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) / ‖z + (k : ℂ)‖ ^ 2)))
        atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hsum_top.const_mul_atTop (by positivity)))
  have hsq_zero : Tendsto (fun N : ℕ ↦ ‖rightHalfPlaneBlaschke N z‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hexp_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

end Blaschke

section Carlson

private lemma exists_factor_rightHalfPlaneBlaschke {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.re})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hvan : ∀ n : ℕ, 1 ≤ n → f (n : ℂ) = 0) :
    ∀ N : ℕ, ∃ g : ℂ → ℂ,
      ContinuousOn g {z : ℂ | 0 ≤ z.re} ∧
      DifferentiableOn ℂ g {z : ℂ | 0 < z.re} ∧
      (∀ z : ℂ, 0 ≤ z.re → f z = g z * rightHalfPlaneBlaschke N z) ∧
      (∀ k : ℕ, N < k → g (k : ℂ) = 0) := by
  intro N
  induction N with
  | zero =>
    refine ⟨f, hcont, hdiff, ?_, ?_⟩
    · intro z _
      simp
    · intro k hk
      exact hvan k hk
  | succ N ih =>
    rcases ih with ⟨g, hg_cont, hg_diff, hfac, hzero⟩
    let c : ℂ := ((N + 1 : ℕ) : ℂ)
    have hc_open : {z : ℂ | 0 < z.re} ∈ 𝓝 c := by
      refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
      change 0 < c.re
      simp only [c, natCast_re]
      positivity
    have hc_closed : {z : ℂ | 0 ≤ z.re} ∈ 𝓝 c :=
      Filter.mem_of_superset hc_open fun _ (hz : 0 < _) ↦ show 0 ≤ _ from le_of_lt hz
    have hgc : g c = 0 := hzero (N + 1) (Nat.lt_succ_self N)
    let g' : ℂ → ℂ := fun z ↦ dslope g c z * (z + c)
    refine ⟨g', ?_, ?_, ?_, ?_⟩
    · have hdslope_cont : ContinuousOn (dslope g c) {z : ℂ | 0 ≤ z.re} :=
        (continuousOn_dslope hc_closed).2 ⟨hg_cont, hg_diff.differentiableAt hc_open⟩
      exact hdslope_cont.mul (continuousOn_id.add continuousOn_const)
    · have hdslope_diff : DifferentiableOn ℂ (dslope g c) {z : ℂ | 0 < z.re} :=
        (differentiableOn_dslope hc_open).2 hg_diff
      exact hdslope_diff.mul (differentiableOn_id.add_const c)
    · intro z hz
      have hzc_ne : z + c ≠ 0 :=
        add_natCast_ne_zero_of_re_gt_neg_one (by linarith) (Nat.succ_pos N)
      have hdslope_eq : (z - c) * dslope g c z = g z := by
        simpa [hgc] using sub_smul_dslope g c z
      rw [rightHalfPlaneBlaschke_succ, hfac z hz]
      have hstep : g' z * ((z - c) / (z + c)) = g z := by
        calc
          g' z * ((z - c) / (z + c))
              = dslope g c z * (z + c) * ((z - c) / (z + c)) := rfl
          _ = (z - c) * dslope g c z := by field_simp [hzc_ne]
          _ = g z := hdslope_eq
      calc
        g z * rightHalfPlaneBlaschke N z
            = (g' z * ((z - c) / (z + c))) * rightHalfPlaneBlaschke N z := by rw [hstep]
        _ = g' z * (rightHalfPlaneBlaschke N z * ((z - c) / (z + c))) := by ring
    · intro k hk
      have hne : (k : ℂ) ≠ c := by
        intro heq
        have hnat : k = N + 1 := Nat.cast_injective heq
        omega
      have hgk : g (k : ℂ) = 0 := hzero k (Nat.lt_of_succ_lt hk)
      simp [g', dslope_of_ne _ hne, slope_def_field, hgk, hgc]

private lemma eq_zero_on_closedHalfPlane_of_open {f : ℂ → ℂ} {x₀ : ℝ}
    (hcont : ContinuousOn f {z : ℂ | x₀ ≤ z.re})
    (hopen : ∀ z : ℂ, x₀ < z.re → f z = 0) :
    ∀ z : ℂ, x₀ ≤ z.re → f z = 0 := by
  intro z hz
  let seq : ℕ → ℂ := fun n ↦ z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq_tendsto : Tendsto seq atTop (𝓝 z) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcast : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hinv
    simpa [seq] using tendsto_const_nhds.add hcast
  have hseq_mem : ∀ n : ℕ, seq n ∈ {w : ℂ | x₀ ≤ w.re} := by
    intro n
    change x₀ ≤ (seq n).re
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [seq, add_re, ofReal_re]
    linarith
  have hseq_within : Tendsto seq atTop (𝓝[{w : ℂ | x₀ ≤ w.re}] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
      (Eventually.of_forall hseq_mem)
  have hf_tendsto : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (f z)) :=
    (hcont z hz).tendsto.comp hseq_within
  have hf_zero : ∀ n : ℕ, f (seq n) = 0 := by
    intro n
    apply hopen
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [seq, add_re, ofReal_re]
    linarith
  have hf_tendsto_zero : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 0) := by
    simp only [hf_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hf_tendsto hf_tendsto_zero

/-- **Bounded Carlson's theorem on the right half-plane**: if `f : ℂ → ℂ` is continuous on
`{z | 0 ≤ z.re}`, complex differentiable on `{z | 0 < z.re}`, bounded on `{z | 0 ≤ z.re}`, and
vanishes at every positive integer `n ≥ 1`, then `f` vanishes identically on `{z | 0 ≤ z.re}`. -/
theorem eq_zero_of_bounded_rightHalfPlane_of_vanish_nat {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.re})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hbdd : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C)
    (hvan : ∀ n : ℕ, 1 ≤ n → f (n : ℂ) = 0) :
    ∀ z : ℂ, 0 ≤ z.re → f z = 0 := by
  rcases hbdd with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hC 0 (by simp))
  apply eq_zero_on_closedHalfPlane_of_open hcont
  intro z hz
  have hbound : ∀ N : ℕ, ‖f z‖ ≤ C * ‖rightHalfPlaneBlaschke N z‖ := by
    intro N
    rcases exists_factor_rightHalfPlaneBlaschke hcont hdiff hvan N with
      ⟨g, hg_cont, hg_diff, hfac, _⟩
    have hg_le_C : ‖g z‖ ≤ C := by
      have hR_bound : ∀ R : ℝ, max (N : ℝ) ‖z‖ < R →
          ‖g z‖ ≤ C / ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N := by
        intro R hR
        have hRN : (N : ℝ) < R := lt_of_le_of_lt (le_max_left _ _) hR
        have hRz : ‖z‖ < R := lt_of_le_of_lt (le_max_right _ _) hR
        have hratio_pos : 0 < (R - (N : ℝ)) / (R + (N : ℝ)) :=
          div_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N])
        have hratio_le_one : (R - (N : ℝ)) / (R + (N : ℝ)) ≤ 1 := by
          rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) N])]
          linarith [Nat.cast_nonneg (α := ℝ) N]
        have hpow_pos : 0 < ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N := pow_pos hratio_pos N
        have hpow_le_one : ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N ≤ 1 :=
          pow_le_one₀ hratio_pos.le hratio_le_one
        let U : Set ℂ := {w : ℂ | 0 < w.re} ∩ Metric.ball (0 : ℂ) R
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
        have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_right
        have hcl_sub : closure U ⊆ {w : ℂ | 0 ≤ w.re} ∩ Metric.closedBall (0 : ℂ) R := by
          refine closure_minimal ?_ ?_
          · intro w hw
            exact ⟨show 0 ≤ w.re from le_of_lt hw.1, Metric.ball_subset_closedBall hw.2⟩
          · exact (isClosed_le continuous_const Complex.continuous_re).inter
              Metric.isClosed_closedBall
        have hU_diff : DiffContOnCl ℂ g U :=
          ⟨hg_diff.mono Set.inter_subset_left,
            hg_cont.mono (hcl_sub.trans Set.inter_subset_left)⟩
        have hz_mem : z ∈ closure U := subset_closure ⟨hz, by simpa using hRz⟩
        refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hU_diff ?_ hz_mem
        intro w hw
        have hw_cl := hcl_sub hw.1
        have hw_re : 0 ≤ w.re := hw_cl.1
        have hw_norm : ‖w‖ ≤ R := by simpa using hw_cl.2
        have hw_not_open : w ∉ U := by
          simpa [hU_open.interior_eq] using hw.2
        have hcases : w.re = 0 ∨ ‖w‖ = R := by
          by_contra h
          push Not at h
          apply hw_not_open
          refine ⟨lt_of_le_of_ne hw_re (Ne.symm h.1), ?_⟩
          simpa using lt_of_le_of_ne hw_norm h.2
        rcases hcases with hre0 | hnormR
        · have hB1 : ‖rightHalfPlaneBlaschke N w‖ = 1 :=
            norm_rightHalfPlaneBlaschke_eq_one_of_re_eq_zero N hre0
          have hgw : ‖g w‖ ≤ C := by
            have := congrArg norm (hfac w hw_re)
            rw [norm_mul, hB1, mul_one] at this
            rw [← this]
            exact hC w hw_re
          calc
            ‖g w‖ ≤ C := hgw
            _ = C / 1 := (div_one C).symm
            _ ≤ C / ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N :=
              div_le_div_of_nonneg_left hC_nonneg hpow_pos hpow_le_one
        · have hB_ge : ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N ≤ ‖rightHalfPlaneBlaschke N w‖ :=
            norm_rightHalfPlaneBlaschke_ge_of_norm_eq hRN hnormR
          have hmul : ‖g w‖ * ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N ≤ C := by
            calc
              ‖g w‖ * ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N
                  ≤ ‖g w‖ * ‖rightHalfPlaneBlaschke N w‖ :=
                    mul_le_mul_of_nonneg_left hB_ge (norm_nonneg _)
              _ = ‖g w * rightHalfPlaneBlaschke N w‖ := (norm_mul _ _).symm
              _ = ‖f w‖ := by rw [← hfac w hw_re]
              _ ≤ C := hC w hw_re
          exact (le_div_iff₀ hpow_pos).mpr hmul
      have hlim_ratio : Tendsto (fun R : ℝ ↦ (R - (N : ℝ)) / (R + (N : ℝ))) atTop (𝓝 1) := by
        have hNdiv : Tendsto (fun R : ℝ ↦ (N : ℝ) / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hnum : Tendsto (fun R : ℝ ↦ (1 : ℝ) - (N : ℝ) / R) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hNdiv
        have hden : Tendsto (fun R : ℝ ↦ (1 : ℝ) + (N : ℝ) / R) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hNdiv
        have h1' : Tendsto (fun R : ℝ ↦ (1 - (N : ℝ) / R) / (1 + (N : ℝ) / R))
            atTop (𝓝 ((1 - 0) / (1 + 0))) :=
          hnum.div hden (by norm_num)
        have h1 : Tendsto (fun R : ℝ ↦ (1 - (N : ℝ) / R) / (1 + (N : ℝ) / R)) atTop (𝓝 1) := by
          simpa only [sub_zero, add_zero, div_one] using h1'
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hRne : R ≠ 0 := hR.ne'
        have hden_ne : R + (N : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have hden'_ne : 1 + (N : ℝ) / R ≠ 0 := by positivity
        field_simp
      have hlim_rhs :
          Tendsto (fun R : ℝ ↦ C / ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N) atTop (𝓝 C) := by
        have hpow : Tendsto (fun R : ℝ ↦ ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N) atTop (𝓝 (1 ^ N)) :=
          hlim_ratio.pow N
        have hdiv : Tendsto (fun R : ℝ ↦ C / ((R - (N : ℝ)) / (R + (N : ℝ))) ^ N)
            atTop (𝓝 (C / 1 ^ N)) :=
          tendsto_const_nhds.div hpow (by simp)
        simpa using hdiv
      exact ge_of_tendsto hlim_rhs
        ((eventually_gt_atTop (max (N : ℝ) ‖z‖)).mono fun R hR ↦ hR_bound R hR)
    calc
      ‖f z‖ = ‖g z * rightHalfPlaneBlaschke N z‖ := by rw [hfac z hz.le]
      _ = ‖g z‖ * ‖rightHalfPlaneBlaschke N z‖ := norm_mul _ _
      _ ≤ C * ‖rightHalfPlaneBlaschke N z‖ :=
        mul_le_mul_of_nonneg_right hg_le_C (norm_nonneg _)
  have hlim_zero : Tendsto (fun N : ℕ ↦ C * ‖rightHalfPlaneBlaschke N z‖) atTop (𝓝 0) := by
    simpa using (tendsto_norm_rightHalfPlaneBlaschke_atTop hz).const_mul C
  have hnorm_le_zero : ‖f z‖ ≤ 0 :=
    ge_of_tendsto hlim_zero (Eventually.of_forall hbound)
  exact norm_eq_zero.mp (le_antisymm hnorm_le_zero (norm_nonneg _))

/-- **Polynomial-growth Carlson's theorem on the right half-plane**: if `f : ℂ → ℂ` is continuous
on `{z | 0 ≤ z.re}`, complex differentiable on `{z | 0 < z.re}`, satisfies a polynomial growth
bound `‖f z‖ ≤ C * (1 + ‖z‖) ^ M` on `{z | 0 ≤ z.re}`, and vanishes at every positive integer
`n ≥ 1`, then `f` vanishes identically on `{z | 0 ≤ z.re}`. -/
theorem eq_zero_of_polyGrowth_rightHalfPlane_of_vanish_nat {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.re})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hpoly : ∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ M)
    (hvan : ∀ n : ℕ, 1 ≤ n → f (n : ℂ) = 0) :
    ∀ z : ℂ, 0 ≤ z.re → f z = 0 := by
  rcases hpoly with ⟨C, M, hCM⟩
  have hC_nonneg : 0 ≤ C := by
    have h0 := hCM 0 (by simp)
    simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let g : ℂ → ℂ := fun z ↦ f z / (z + 1) ^ M
  have hadd1_ne : ∀ z : ℂ, 0 ≤ z.re → z + 1 ≠ 0 := fun z hz ↦ by
    simpa using add_natCast_ne_zero_of_re_gt_neg_one (k := 1) (by linarith) le_rfl
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.re} :=
    hcont.div ((continuousOn_id.add continuousOn_const).pow M) fun z hz ↦
      pow_ne_zero M (hadd1_ne z hz)
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    hdiff.div ((differentiableOn_id.add_const 1).pow M) fun z hz ↦
      pow_ne_zero M (hadd1_ne z (le_of_lt hz))
  have hg_bdd : ∃ C' : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ C' := by
    refine ⟨C * 2 ^ M, fun z hz ↦ ?_⟩
    have h1_le : (1 : ℝ) ≤ ‖z + 1‖ := by
      have hre : (1 : ℝ) ≤ (z + 1).re := by simp [hz]
      exact hre.trans (Complex.re_le_norm (z + 1))
    have hnorm_le : ‖z‖ ≤ ‖z + 1‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [add_re, one_re, add_im, one_im, add_zero]
        nlinarith
      nlinarith [norm_nonneg z, norm_nonneg (z + 1)]
    have hsum_le : 1 + ‖z‖ ≤ 2 * ‖z + 1‖ := by linarith
    have hpow_le : (1 + ‖z‖) ^ M ≤ 2 ^ M * ‖z + 1‖ ^ M := by
      calc
        (1 + ‖z‖) ^ M ≤ (2 * ‖z + 1‖) ^ M := pow_le_pow_left₀ (by positivity) hsum_le M
        _ = 2 ^ M * ‖z + 1‖ ^ M := mul_pow 2 ‖z + 1‖ M
    have hden_pos : 0 < ‖z + 1‖ ^ M := pow_pos (lt_of_lt_of_le zero_lt_one h1_le) M
    rw [show g z = f z / (z + 1) ^ M from rfl, norm_div, norm_pow]
    rw [div_le_iff₀ hden_pos]
    calc
      ‖f z‖ ≤ C * (1 + ‖z‖) ^ M := hCM z hz
      _ ≤ C * (2 ^ M * ‖z + 1‖ ^ M) := mul_le_mul_of_nonneg_left hpow_le hC_nonneg
      _ = C * 2 ^ M * ‖z + 1‖ ^ M := by ring
  have hg_van : ∀ n : ℕ, 1 ≤ n → g (n : ℂ) = 0 := fun n hn ↦ by
    simp [g, hvan n hn]
  have hg_zero := eq_zero_of_bounded_rightHalfPlane_of_vanish_nat hg_cont hg_diff hg_bdd hg_van
  intro z hz
  have hgz : f z / (z + 1) ^ M = 0 := hg_zero z hz
  exact (div_eq_zero_iff.mp hgz).resolve_right (pow_ne_zero M (hadd1_ne z hz))

/-- **Shifted half-plane polynomial-growth Carlson's theorem**: for any `x₀ : ℝ` and `N₀ : ℕ`, if
`f : ℂ → ℂ` is continuous on `{z | x₀ ≤ z.re}`, complex differentiable on `{z | x₀ < z.re}`,
satisfies a polynomial growth bound on `{z | x₀ ≤ z.re}`, and vanishes at `x₀ + n` for all
`n ≥ N₀`, then `f` vanishes identically on `{z | x₀ ≤ z.re}`. -/
theorem eq_zero_of_polyGrowth_halfPlane_of_vanish_shift {f : ℂ → ℂ} {x₀ : ℝ} {N₀ : ℕ}
    (hcont : ContinuousOn f {z : ℂ | x₀ ≤ z.re})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | x₀ < z.re})
    (hpoly : ∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, x₀ ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ M)
    (hvan : ∀ n : ℕ, N₀ ≤ n → f ((x₀ : ℂ) + (n : ℂ)) = 0) :
    ∀ z : ℂ, x₀ ≤ z.re → f z = 0 := by
  rcases hpoly with ⟨C, M, hCM⟩
  have hC_nonneg : 0 ≤ C := by
    have h0 := hCM (x₀ : ℂ) (by simp)
    have hpos : 0 < (1 + ‖(x₀ : ℂ)‖) ^ M := by positivity
    nlinarith [norm_nonneg (f (x₀ : ℂ))]
  let shift : ℂ := (x₀ : ℂ) + (N₀ : ℂ)
  let g : ℂ → ℂ := fun w ↦ f (shift + w)
  have hmaps_cl : MapsTo (fun w : ℂ ↦ shift + w) {w : ℂ | 0 ≤ w.re} {z : ℂ | x₀ ≤ z.re} := by
    intro w hw
    change x₀ ≤ (shift + w).re
    simp only [shift, add_re, ofReal_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) N₀, show (0 : ℝ) ≤ w.re from hw]
  have hmaps_op : MapsTo (fun w : ℂ ↦ shift + w) {w : ℂ | 0 < w.re} {z : ℂ | x₀ < z.re} := by
    intro w hw
    change x₀ < (shift + w).re
    simp only [shift, add_re, ofReal_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) N₀, show (0 : ℝ) < w.re from hw]
  have hg_cont : ContinuousOn g {w : ℂ | 0 ≤ w.re} :=
    hcont.comp (continuousOn_const.add continuousOn_id) hmaps_cl
  have hg_diff : DifferentiableOn ℂ g {w : ℂ | 0 < w.re} :=
    hdiff.comp (differentiableOn_id.const_add shift) hmaps_op
  have hg_poly : ∃ (C' : ℝ) (M' : ℕ), ∀ w : ℂ, 0 ≤ w.re → ‖g w‖ ≤ C' * (1 + ‖w‖) ^ M' := by
    refine ⟨C * (1 + ‖shift‖) ^ M, M, fun w hw ↦ ?_⟩
    have hnorm_le : 1 + ‖shift + w‖ ≤ (1 + ‖shift‖) * (1 + ‖w‖) := by
      have htri : ‖shift + w‖ ≤ ‖shift‖ + ‖w‖ := norm_add_le shift w
      nlinarith [norm_nonneg shift, norm_nonneg w]
    have hpow_le : (1 + ‖shift + w‖) ^ M ≤ (1 + ‖shift‖) ^ M * (1 + ‖w‖) ^ M := by
      calc
        (1 + ‖shift + w‖) ^ M ≤ ((1 + ‖shift‖) * (1 + ‖w‖)) ^ M :=
          pow_le_pow_left₀ (by positivity) hnorm_le M
        _ = (1 + ‖shift‖) ^ M * (1 + ‖w‖) ^ M := mul_pow _ _ M
    calc
      ‖g w‖ = ‖f (shift + w)‖ := rfl
      _ ≤ C * (1 + ‖shift + w‖) ^ M := hCM (shift + w) (hmaps_cl hw)
      _ ≤ C * ((1 + ‖shift‖) ^ M * (1 + ‖w‖) ^ M) := mul_le_mul_of_nonneg_left hpow_le hC_nonneg
      _ = C * (1 + ‖shift‖) ^ M * (1 + ‖w‖) ^ M := by ring
  have hg_van : ∀ n : ℕ, 1 ≤ n → g (n : ℂ) = 0 := by
    intro n _
    change f ((x₀ : ℂ) + (N₀ : ℂ) + (n : ℂ)) = 0
    have heq : (x₀ : ℂ) + (N₀ : ℂ) + (n : ℂ) = (x₀ : ℂ) + ((N₀ + n : ℕ) : ℂ) := by
      push_cast
      ring
    rw [heq]
    exact hvan (N₀ + n) (Nat.le_add_right N₀ n)
  have hg_zero := eq_zero_of_polyGrowth_rightHalfPlane_of_vanish_nat hg_cont hg_diff hg_poly hg_van
  have htail_zero : ∀ z : ℂ, x₀ + (N₀ : ℝ) ≤ z.re → f z = 0 := by
    intro z hz
    have hw_re : 0 ≤ (z - shift).re := by
      simp only [shift, sub_re, add_re, ofReal_re, natCast_re]
      linarith
    have h0 := hg_zero (z - shift) hw_re
    simpa [g] using h0
  have hopen_isOpen : IsOpen {z : ℂ | x₀ < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hopen_convex : Convex ℝ {z : ℂ | x₀ < z.re} := by
    intro u hu v hv a b ha hb hab
    change x₀ < (a • u + b • v).re
    simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hu' : x₀ < u.re := hu
    have hv' : x₀ < v.re := hv
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have h1 : a * x₀ < a * u.re := mul_lt_mul_of_pos_left hu' ha_pos
      have h2 : b * x₀ ≤ b * v.re := mul_le_mul_of_nonneg_left hv'.le hb
      have hx : a * x₀ + b * x₀ = x₀ := by linear_combination hab * x₀
      linarith
  have hopen_an : AnalyticOnNhd ℂ f {z : ℂ | x₀ < z.re} :=
    hdiff.analyticOnNhd hopen_isOpen
  let z₁ : ℂ := ((x₀ + (N₀ : ℝ) + 1 : ℝ) : ℂ)
  have hz₁_mem : z₁ ∈ {z : ℂ | x₀ < z.re} := by
    change x₀ < z₁.re
    simp only [z₁, ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have htail_nhds : {z : ℂ | x₀ + (N₀ : ℝ) < z.re} ∈ 𝓝 z₁ := by
    refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
    change x₀ + (N₀ : ℝ) < z₁.re
    simp [z₁]
  have hev_zero : f =ᶠ[𝓝 z₁] 0 :=
    Filter.eventually_of_mem htail_nhds fun z hz ↦ htail_zero z (le_of_lt hz)
  have hopen_zero : ∀ z : ℂ, x₀ < z.re → f z = 0 := fun z hz ↦
    hopen_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hopen_convex.isPreconnected hz₁_mem
      hev_zero hz
  exact eq_zero_on_closedHalfPlane_of_open hcont hopen_zero

/-- **Equality corollary of polynomial-growth Carlson's theorem**: two functions continuous on
`{z | x₀ ≤ z.re}`, complex differentiable on `{z | x₀ < z.re}`, and of polynomial growth on
`{z | x₀ ≤ z.re}` that agree at `x₀ + n` for all `n ≥ N₀` agree throughout `{z | x₀ ≤ z.re}`. -/
theorem eqOn_of_polyGrowth_halfPlane_of_eq_shift {f g : ℂ → ℂ} {x₀ : ℝ} {N₀ : ℕ}
    (hf_cont : ContinuousOn f {z : ℂ | x₀ ≤ z.re})
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | x₀ < z.re})
    (hf_poly : ∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, x₀ ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ M)
    (hg_cont : ContinuousOn g {z : ℂ | x₀ ≤ z.re})
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | x₀ < z.re})
    (hg_poly : ∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, x₀ ≤ z.re → ‖g z‖ ≤ C * (1 + ‖z‖) ^ M)
    (heq : ∀ n : ℕ, N₀ ≤ n → f ((x₀ : ℂ) + (n : ℂ)) = g ((x₀ : ℂ) + (n : ℂ))) :
    Set.EqOn f g {z : ℂ | x₀ ≤ z.re} := by
  rcases hf_poly with ⟨Cf, Mf, hCf⟩
  rcases hg_poly with ⟨Cg, Mg, hCg⟩
  have hCf_nonneg : 0 ≤ Cf := by
    have h0 := hCf (x₀ : ℂ) (by simp)
    have hpos : 0 < (1 + ‖(x₀ : ℂ)‖) ^ Mf := by positivity
    nlinarith [norm_nonneg (f (x₀ : ℂ))]
  have hCg_nonneg : 0 ≤ Cg := by
    have h0 := hCg (x₀ : ℂ) (by simp)
    have hpos : 0 < (1 + ‖(x₀ : ℂ)‖) ^ Mg := by positivity
    nlinarith [norm_nonneg (g (x₀ : ℂ))]
  have hsub_poly : ∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, x₀ ≤ z.re → ‖f z - g z‖ ≤ C * (1 + ‖z‖) ^ M := by
    refine ⟨Cf + Cg, max Mf Mg, fun z hz ↦ ?_⟩
    have hbase : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hpow_f : (1 + ‖z‖) ^ Mf ≤ (1 + ‖z‖) ^ max Mf Mg :=
      pow_le_pow_right₀ hbase (le_max_left Mf Mg)
    have hpow_g : (1 + ‖z‖) ^ Mg ≤ (1 + ‖z‖) ^ max Mf Mg :=
      pow_le_pow_right₀ hbase (le_max_right Mf Mg)
    calc
      ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le (f z) (g z)
      _ ≤ Cf * (1 + ‖z‖) ^ Mf + Cg * (1 + ‖z‖) ^ Mg := add_le_add (hCf z hz) (hCg z hz)
      _ ≤ Cf * (1 + ‖z‖) ^ max Mf Mg + Cg * (1 + ‖z‖) ^ max Mf Mg :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_f hCf_nonneg)
          (mul_le_mul_of_nonneg_left hpow_g hCg_nonneg)
      _ = (Cf + Cg) * (1 + ‖z‖) ^ max Mf Mg := by ring
  have hzero := eq_zero_of_polyGrowth_halfPlane_of_vanish_shift
    (hf_cont.sub hg_cont) (hf_diff.sub hg_diff) hsub_poly
    (fun n hn ↦ sub_eq_zero.mpr (heq n hn))
  intro z hz
  exact sub_eq_zero.mp (hzero z hz)

end Carlson

section Witnesses

/-- Non-vacuity witness for polynomial-growth Carlson uniqueness: `z ↦ z ^ 2 + 1` is nonconstant,
satisfies the polynomial-growth and holomorphy hypotheses on `{z | 0 ≤ z.re}`, and is uniquely
determined among all such functions by its values at `n ≥ 1`. -/
theorem carlson_nonvacuous_witness :
    ∃ g : ℂ → ℂ,
      g (1 / 2) ≠ g 0 ∧
      ContinuousOn g {z : ℂ | 0 ≤ z.re} ∧
      DifferentiableOn ℂ g {z : ℂ | 0 < z.re} ∧
      (∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ C * (1 + ‖z‖) ^ M) ∧
      ∀ f : ℂ → ℂ,
        ContinuousOn f {z : ℂ | 0 ≤ z.re} →
        DifferentiableOn ℂ f {z : ℂ | 0 < z.re} →
        (∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ M) →
        (∀ n : ℕ, 1 ≤ n → f (n : ℂ) = g (n : ℂ)) →
        Set.EqOn f g {z : ℂ | 0 ≤ z.re} := by
  let g : ℂ → ℂ := fun z ↦ z ^ 2 + 1
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.re} :=
    ((continuousOn_id.pow 2).add continuousOn_const)
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    ((differentiableOn_id.pow 2).add_const 1)
  have hg_poly : ∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ C * (1 + ‖z‖) ^ M := by
    refine ⟨1, 2, fun z _ ↦ ?_⟩
    calc
      ‖z ^ 2 + 1‖ ≤ ‖z ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ ^ 2 + 1 := by simp [norm_pow]
      _ ≤ 1 * (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  refine ⟨g, ?_, hg_cont, hg_diff, hg_poly, ?_⟩
  · norm_num [g]
  · intro f hf_cont hf_diff hf_poly heq
    refine eqOn_of_polyGrowth_halfPlane_of_eq_shift (x₀ := 0) (N₀ := 1)
      hf_cont hf_diff hf_poly hg_cont hg_diff hg_poly ?_
    intro n hn
    simpa using heq n hn

/-- **Sharpness counterexample for Carlson's theorem**: `f z = Complex.sin (Real.pi * z)` is
entire, vanishes at every natural number `n : ℕ`, satisfies the exponential-type-`π` growth bound
`‖f z‖ ≤ Real.exp (Real.pi * ‖z‖)` everywhere on `ℂ`, yet `f (1 / 2) = 1 ≠ 0` at `1 / 2` in the
open right half-plane. Thus polynomial growth cannot be relaxed to exponential type `π`. -/
theorem carlson_sharpness_sin_pi :
    let f : ℂ → ℂ := fun z ↦ Complex.sin ((Real.pi : ℂ) * z)
    Differentiable ℂ f ∧
    (∀ n : ℕ, f (n : ℂ) = 0) ∧
    (∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * ‖z‖)) ∧
    0 < ((1 / 2 : ℂ)).re ∧
    f (1 / 2) = 1 ∧
    f (1 / 2) ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))
  · intro n
    rw [mul_comm]
    exact Complex.sin_nat_mul_pi n
  · intro z
    let w : ℂ := (Real.pi : ℂ) * z
    have hw_norm : ‖w‖ = Real.pi * ‖z‖ := by
      simp [w, abs_of_pos Real.pi_pos]
    have hnorm_e1 : ‖Complex.exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have him : (-w * I).re = w.im := by simp
      rw [him]
      exact Complex.im_le_norm w
    have hnorm_e2 : ‖Complex.exp (w * I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have him : (w * I).re = -w.im := by simp
      rw [him]
      exact (neg_le_abs w.im).trans (Complex.abs_im_le_norm w)
    have hsin_le : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      calc
        ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ / 2
            ≤ (‖Complex.exp (-w * I)‖ + ‖Complex.exp (w * I)‖) / 2 :=
              div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
        _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 :=
              div_le_div_of_nonneg_right (add_le_add hnorm_e1 hnorm_e2) (by positivity)
        _ = Real.exp ‖w‖ := by ring
    simpa [w, hw_norm] using hsin_le
  · norm_num
  · have hmul : (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 := by ring
    rw [hmul, Complex.sin_pi_div_two]
  · have hmul : (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 := by ring
    rw [hmul, Complex.sin_pi_div_two]
    exact one_ne_zero

end Witnesses

end Complex
