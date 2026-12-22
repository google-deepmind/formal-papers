module

public import PaperLib.Analysis.Complex.InnerFunction.BoundaryExtension
public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import PaperLib.Analysis.Complex.HardySpace.Frostman.Basic
import PaperLib.Analysis.Complex.HardySpace.Frostman.Preimages
import PaperLib.Analysis.Complex.InnerFunction.Radial
import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Frostman
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Blaschke Products with Prescribed Unit Radial-Limit Set from Atomic Potentials

This module constructs a Blaschke element $B_1 \in H^\infty(B(0, 1))$ whose set of boundary
points on the unit circle with radial limit $1$ is a prescribed null $F_\sigma \cap G_\delta$ set
$E \subset S^1$, assuming that each closed piece $F_n$ carries a discrete probability measure
whose Poisson integral diverges uniformly on $F_n$, under standard Lean axioms.

The construction forms a convergent double series of atomic Herglotz kernels weighted by
$c_n = 2^{-(n+1)} \min(1, \delta_n^2)$, passes to an inner function $u = (H - 1) / (H + 1)$ via
the Cayley transform, and applies Frostman's theorem together with a unimodular rotation fixing
$1$ to obtain a Blaschke product with the same radial-limit-$1$ locus.

## Main declarations

- `PaperLib.Complex.exists_blaschke_radial_one_of_atomic_potentials`: constructs a Blaschke element
  $B_1 \in H^\infty(B(0, 1))$ whose finite radial limit equals $1$ at $\zeta \in S^1$ if and only
  if $\zeta \in E$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology Complex
open scoped ComplexConjugate

namespace PaperLib.Complex

/-! ### Private analytic helpers -/

/-- A series of holomorphic functions on the open unit disk satisfying a Weierstrass M-test on
every closed subdisk $\overline{B(0, R)}$ ($0 < R < 1$) defines a holomorphic function on
$B(0, 1)$. -/
private lemma differentiableOn_tsum_unitBall {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hbound : ∀ R ∈ Ioo (0 : ℝ) 1, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖f n z‖ ≤ u n) :
    DifferentiableOn ℂ (fun z ↦ ∑' n, f n z) (ball (0 : ℂ) 1) := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hR_mem : R ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [R]; positivity, by dsimp [R]; linarith⟩
  have hz_ballR : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  obtain ⟨u, hu_sum, hu_bd⟩ := hbound R hR_mem
  have hUnif : TendstoUniformlyOn (fun N w ↦ ∑ n ∈ Finset.range N, f n w)
      (fun w ↦ ∑' n, f n w) atTop (closedBall (0 : ℂ) R) :=
    tendstoUniformlyOn_tsum_nat hu_sum fun n w hw ↦ hu_bd n w hw
  have hLocUnif : TendstoLocallyUniformlyOn (fun N w ↦ ∑ n ∈ Finset.range N, f n w)
      (fun w ↦ ∑' n, f n w) atTop (ball (0 : ℂ) R) :=
    (hUnif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hDiffR : DifferentiableOn ℂ (fun w ↦ ∑' n, f n w) (ball (0 : ℂ) R) := by
    refine hLocUnif.differentiableOn ?_ isOpen_ball
    refine Eventually.of_forall fun N ↦ ?_
    exact DifferentiableOn.fun_sum fun n _ ↦ (hf n).mono (ball_subset_ball hR_mem.2.le)
  exact (hDiffR.differentiableAt (isOpen_ball.mem_nhds hz_ballR)).differentiableWithinAt

/-- Real part of the Herglotz kernel $(\xi + z) / (\xi - z)$ for $|\xi| = 1$. -/
private lemma re_herglotzKernel (ξ : Circle) (z : ℂ) :
    (((ξ : ℂ) + z) / ((ξ : ℂ) - z)).re = (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - z‖ ^ 2 := by
  have hξ : ‖(ξ : ℂ)‖ = 1 := Circle.norm_coe ξ
  rw [Complex.div_re, ← add_div]
  have hnum : ((ξ : ℂ) + z).re * ((ξ : ℂ) - z).re + ((ξ : ℂ) + z).im * ((ξ : ℂ) - z).im =
      Complex.normSq (ξ : ℂ) - Complex.normSq z := by
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.normSq_apply]
    ring
  rw [hnum, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hξ,
    one_pow]

/-- Uniform bound for the Herglotz kernel on closed subdisks $\overline{B(0, R)}$. -/
private lemma norm_herglotzKernel_le (ζ₀ : Circle) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖((ζ₀ : ℂ) + z) / ((ζ₀ : ℂ) - z)‖ ≤ 2 / (1 - R) := by
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hden : 1 - R ≤ ‖(ζ₀ : ℂ) - z‖ := by
    have hrev := norm_sub_norm_le (ζ₀ : ℂ) z
    rw [Circle.norm_coe] at hrev
    linarith
  have hnum : ‖(ζ₀ : ℂ) + z‖ ≤ 2 := by
    calc ‖(ζ₀ : ℂ) + z‖ ≤ ‖(ζ₀ : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [Circle.norm_coe]
      _ ≤ 2 := by linarith [hR.2]
  rw [norm_div]
  exact div_le_div₀ zero_le_two hnum (by linarith [hR.2]) hden

/-- Lower bound for $|\xi - r \zeta|$ along the radius $[0, 1]$ in terms of $|\xi - \zeta|$. -/
private lemma norm_sub_le_two_mul_norm_sub_mul (ξ ζ : Circle) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤ 2 * ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ := by
  have hξ : ‖(ξ : ℂ)‖ = 1 := Circle.norm_coe ξ
  have hζ : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have h1 : 1 - r ≤ ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ := by
    have hrev := norm_sub_norm_le (ξ : ℂ) ((r : ℂ) * (ζ : ℂ))
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, hζ, mul_one] at hrev
    exact hrev
  have h2 : ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤ ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ + (1 - r) := by
    calc ‖(ξ : ℂ) - (ζ : ℂ)‖
        = ‖((ξ : ℂ) - (r : ℂ) * (ζ : ℂ)) + ((r : ℂ) - 1) * (ζ : ℂ)‖ := by ring_nf
      _ ≤ ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ + ‖((r : ℂ) - 1) * (ζ : ℂ)‖ := norm_add_le _ _
      _ = ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ + (1 - r) := by
        rw [norm_mul, hζ, mul_one, show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonpos (by linarith [hr.2])]
        ring
  linarith

/-- Membership of $r \zeta$ in $B(0, 1)$ for $r \in (0, 1)$ and $\zeta \in S^1$. -/
private lemma mul_circle_mem_ball (ζ : Circle) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
    Circle.norm_coe, mul_one]
  exact hr.2

/-- Exact Cayley transform identity $\|w + 1\|^2 - \|w - 1\|^2 = 4 \mathrm{Re}\, w$. -/
private lemma norm_add_one_sq_sub_norm_sub_one_sq (w : ℂ) :
    ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

/-- For a complex number $w$ with $\mathrm{Re}\, w \ge 0$, its Cayley transform
$(w - 1) / (w + 1)$ has norm at most $1$. -/
private lemma cayley_norm_le_one {w : ℂ} (hw : 0 ≤ w.re) : ‖(w - 1) / (w + 1)‖ ≤ 1 := by
  have hre : 1 ≤ (w + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hpos : 0 < ‖w + 1‖ := lt_of_lt_of_le zero_lt_one (hre.trans (Complex.re_le_norm _))
  rw [norm_div, div_le_one hpos]
  have hsq : ‖w - 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
    have := norm_add_one_sq_sub_norm_sub_one_sq w
    linarith
  nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]

/-- Geometric series sum $\sum_{n=0}^{\infty} (1/2)^{n+1} = 1$. -/
private lemma tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    rw [← tsum_mul_left]
    congr 1; ext n; ring
  rw [h1, h.tsum_eq]
  norm_num

/-- Summability of $(1/2)^{n+1}$. -/
private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  simpa only [pow_succ'] using h.mul_left (1 / 2 : ℝ)

/-! ### Atomic Herglotz series helpers -/

/-- Atomic Herglotz transform of a single discrete measure on $S^1$. -/
private noncomputable def atomicHerglotz (ξ : ℕ → Circle) (m : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (m j : ℂ) * (((ξ j : ℂ) + z) / ((ξ j : ℂ) - z))

private lemma summable_atomicHerglotz (ξ : ℕ → Circle) {m : ℕ → ℝ}
    (hm_nonneg : ∀ j, 0 ≤ m j) (hm_sum : Summable m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun j : ℕ ↦ (m j : ℂ) * (((ξ j : ℂ) + z) / ((ξ j : ℂ) - z))) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hR : R ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [R]; positivity, by dsimp [R]; linarith⟩
  have hzR : z ∈ closedBall (0 : ℂ) R := by rw [mem_closedBall_zero_iff]; dsimp [R]; linarith
  refine Summable.of_norm_bounded (g := fun j ↦ m j * (2 / (1 - R))) (hm_sum.mul_right _) fun j ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_nonneg j)]
  exact mul_le_mul_of_nonneg_left (norm_herglotzKernel_le (ξ j) hR hzR) (hm_nonneg j)

private lemma norm_atomicHerglotz_le (ξ : ℕ → Circle) {m : ℕ → ℝ}
    (hm_nonneg : ∀ j, 0 ≤ m j) (hm_sum : Summable m) (hm_le : ∑' j, m j ≤ 1)
    {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖atomicHerglotz ξ m z‖ ≤ 2 / (1 - R) := by
  have hsum := summable_atomicHerglotz ξ hm_nonneg hm_sum (closedBall_subset_ball hR.2 hz)
  calc ‖atomicHerglotz ξ m z‖
      ≤ ∑' j, ‖(m j : ℂ) * (((ξ j : ℂ) + z) / ((ξ j : ℂ) - z))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' j, m j * (2 / (1 - R)) := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum.norm (hm_sum.mul_right _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_nonneg j)]
        exact mul_le_mul_of_nonneg_left (norm_herglotzKernel_le (ξ j) hR hz) (hm_nonneg j)
    _ = (∑' j, m j) * (2 / (1 - R)) := tsum_mul_right
    _ ≤ 1 * (2 / (1 - R)) :=
        mul_le_mul_of_nonneg_right hm_le (div_nonneg zero_le_two (by linarith [hR.2]))
    _ = 2 / (1 - R) := one_mul _

private lemma differentiableOn_atomicHerglotz (ξ : ℕ → Circle) {m : ℕ → ℝ}
    (hm_nonneg : ∀ j, 0 ≤ m j) (hm_sum : Summable m) :
    DifferentiableOn ℂ (atomicHerglotz ξ m) (ball (0 : ℂ) 1) := by
  refine differentiableOn_tsum_unitBall (fun j ↦ ?_)
    (fun R hR ↦ ⟨fun j ↦ m j * (2 / (1 - R)), hm_sum.mul_right _, fun j z hz ↦ ?_⟩)
  · refine (differentiableOn_const _).mul
      (((differentiableOn_const _).add differentiableOn_id).div
        ((differentiableOn_const _).sub differentiableOn_id) fun z hz h0 ↦ ?_)
    have hEq : (ξ j : ℂ) = z := sub_eq_zero.mp h0
    have := mem_ball_zero_iff.mp hz
    rw [← hEq, Circle.norm_coe] at this
    exact lt_irrefl 1 this
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_nonneg j)]
    exact mul_le_mul_of_nonneg_left (norm_herglotzKernel_le (ξ j) hR hz) (hm_nonneg j)

private lemma re_atomicHerglotz (ξ : ℕ → Circle) {m : ℕ → ℝ}
    (hm_nonneg : ∀ j, 0 ≤ m j) (hm_sum : Summable m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (atomicHerglotz ξ m z).re = ∑' j : ℕ, m j * ((1 - ‖z‖ ^ 2) / ‖(ξ j : ℂ) - z‖ ^ 2) := by
  rw [atomicHerglotz, Complex.re_tsum (summable_atomicHerglotz ξ hm_nonneg hm_sum hz)]
  congr 1; ext j
  rw [Complex.re_ofReal_mul, re_herglotzKernel (ξ j) z]

private lemma re_atomicHerglotz_nonneg (ξ : ℕ → Circle) {m : ℕ → ℝ}
    (hm_nonneg : ∀ j, 0 ≤ m j) (hm_sum : Summable m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ (atomicHerglotz ξ m z).re := by
  rw [re_atomicHerglotz ξ hm_nonneg hm_sum hz]
  refine tsum_nonneg fun j ↦ mul_nonneg (hm_nonneg j) ?_
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)

/-- Norm and real-part bounds for a single atomic Herglotz transform along a radius $r \zeta$
separated from the support by $d > 0$. -/
private lemma atomicHerglotz_bounds_of_sep (ξ : ℕ → Circle) {m : ℕ → ℝ}
    (hm_nonneg : ∀ j, 0 ≤ m j) (hm_sum : Summable m) (hm_le : ∑' j, m j ≤ 1)
    {ζ : Circle} {d : ℝ} (hd : 0 < d) (hsep : ∀ j, d ≤ ‖(ξ j : ℂ) - (ζ : ℂ)‖)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖atomicHerglotz ξ m ((r : ℂ) * (ζ : ℂ))‖ ≤ 4 / d ∧
    (atomicHerglotz ξ m ((r : ℂ) * (ζ : ℂ))).re ≤ (4 * (1 - r ^ 2)) / d ^ 2 := by
  have hmem := mul_circle_mem_ball ζ hr
  have hsum := summable_atomicHerglotz ξ hm_nonneg hm_sum hmem
  have hnr : ‖(r : ℂ) * (ζ : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
  have hden : ∀ j, d / 2 ≤ ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ := fun j ↦ by
    have htri := norm_sub_le_two_mul_norm_sub_mul (ξ j) ζ ⟨hr.1.le, hr.2.le⟩
    linarith [hsep j]
  constructor
  · calc ‖atomicHerglotz ξ m ((r : ℂ) * (ζ : ℂ))‖
        ≤ ∑' j, ‖(m j : ℂ) * (((ξ j : ℂ) + (r : ℂ) * (ζ : ℂ)) /
            ((ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)))‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' j, m j * (4 / d) := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum.norm (hm_sum.mul_right _)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_nonneg j)]
          refine mul_le_mul_of_nonneg_left ?_ (hm_nonneg j)
          have hnum : ‖(ξ j : ℂ) + (r : ℂ) * (ζ : ℂ)‖ ≤ 2 := by
            calc ‖(ξ j : ℂ) + (r : ℂ) * (ζ : ℂ)‖
                ≤ ‖(ξ j : ℂ)‖ + ‖(r : ℂ) * (ζ : ℂ)‖ := norm_add_le _ _
              _ = 1 + r := by rw [Circle.norm_coe, hnr]
              _ ≤ 2 := by linarith [hr.2]
          rw [norm_div]
          calc ‖(ξ j : ℂ) + (r : ℂ) * (ζ : ℂ)‖ / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖
              ≤ 2 / (d / 2) := div_le_div₀ zero_le_two hnum (by positivity) (hden j)
            _ = 4 / d := by ring
      _ = (∑' j, m j) * (4 / d) := tsum_mul_right
      _ ≤ 1 * (4 / d) := mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = 4 / d := one_mul _
  · have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hre_sum : Summable (fun j : ℕ ↦
        m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)) := by
      refine (Complex.reCLM.summable hsum).congr fun j ↦ ?_
      rw [Complex.reCLM_apply, Complex.re_ofReal_mul, re_herglotzKernel (ξ j), hnr]
    rw [re_atomicHerglotz ξ hm_nonneg hm_sum hmem, hnr]
    calc ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)
        ≤ ∑' j, m j * ((4 * (1 - r ^ 2)) / d ^ 2) := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) hre_sum (hm_sum.mul_right _)
          refine mul_le_mul_of_nonneg_left ?_ (hm_nonneg j)
          have hden_sq : (d / 2) ^ 2 ≤ ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hden j) 2
          calc (1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2
              ≤ (1 - r ^ 2) / (d / 2) ^ 2 :=
                div_le_div_of_nonneg_left h1r (by positivity) hden_sq
            _ = (4 * (1 - r ^ 2)) / d ^ 2 := by ring
      _ = (∑' j, m j) * ((4 * (1 - r ^ 2)) / d ^ 2) := tsum_mul_right
      _ ≤ 1 * ((4 * (1 - r ^ 2)) / d ^ 2) := mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (4 * (1 - r ^ 2)) / d ^ 2 := one_mul _

/-- Weighted double sum of atomic Herglotz transforms. -/
private noncomputable def doubleAtomicHerglotz (c : ℕ → ℝ) (ξ : ℕ → ℕ → Circle)
    (m : ℕ → ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (c n : ℂ) * atomicHerglotz (ξ n) (m n) z

private lemma summable_doubleAtomicHerglotz {c : ℕ → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n)
    (hc_sum : Summable c) (ξ : ℕ → ℕ → Circle) {m : ℕ → ℕ → ℝ}
    (hm_nonneg : ∀ n j, 0 ≤ m n j) (hm_sum : ∀ n, Summable (m n))
    (hm_le : ∀ n, ∑' j, m n j ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ (c n : ℂ) * atomicHerglotz (ξ n) (m n) z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hR : R ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [R]; positivity, by dsimp [R]; linarith⟩
  have hzR : z ∈ closedBall (0 : ℂ) R := by rw [mem_closedBall_zero_iff]; dsimp [R]; linarith
  refine Summable.of_norm_bounded (g := fun n ↦ c n * (2 / (1 - R))) (hc_sum.mul_right _) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nonneg n)]
  exact mul_le_mul_of_nonneg_left
    (norm_atomicHerglotz_le (ξ n) (hm_nonneg n) (hm_sum n) (hm_le n) hR hzR) (hc_nonneg n)

private lemma differentiableOn_doubleAtomicHerglotz {c : ℕ → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n)
    (hc_sum : Summable c) (ξ : ℕ → ℕ → Circle) {m : ℕ → ℕ → ℝ}
    (hm_nonneg : ∀ n j, 0 ≤ m n j) (hm_sum : ∀ n, Summable (m n))
    (hm_le : ∀ n, ∑' j, m n j ≤ 1) :
    DifferentiableOn ℂ (doubleAtomicHerglotz c ξ m) (ball (0 : ℂ) 1) := by
  refine differentiableOn_tsum_unitBall
    (fun n ↦ (differentiableOn_const _).mul
      (differentiableOn_atomicHerglotz (ξ n) (hm_nonneg n) (hm_sum n)))
    (fun R hR ↦ ⟨fun n ↦ c n * (2 / (1 - R)), hc_sum.mul_right _, fun n z hz ↦ ?_⟩)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nonneg n)]
  exact mul_le_mul_of_nonneg_left
    (norm_atomicHerglotz_le (ξ n) (hm_nonneg n) (hm_sum n) (hm_le n) hR hz) (hc_nonneg n)

private lemma re_doubleAtomicHerglotz {c : ℕ → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n)
    (hc_sum : Summable c) (ξ : ℕ → ℕ → Circle) {m : ℕ → ℕ → ℝ}
    (hm_nonneg : ∀ n j, 0 ≤ m n j) (hm_sum : ∀ n, Summable (m n))
    (hm_le : ∀ n, ∑' j, m n j ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (doubleAtomicHerglotz c ξ m z).re =
      ∑' n : ℕ, c n * (atomicHerglotz (ξ n) (m n) z).re := by
  rw [doubleAtomicHerglotz,
    Complex.re_tsum (summable_doubleAtomicHerglotz hc_nonneg hc_sum ξ hm_nonneg hm_sum hm_le hz)]
  congr 1; ext n
  exact Complex.re_ofReal_mul (c n) _

private lemma re_doubleAtomicHerglotz_nonneg {c : ℕ → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n)
    (hc_sum : Summable c) (ξ : ℕ → ℕ → Circle) {m : ℕ → ℕ → ℝ}
    (hm_nonneg : ∀ n j, 0 ≤ m n j) (hm_sum : ∀ n, Summable (m n))
    (hm_le : ∀ n, ∑' j, m n j ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ (doubleAtomicHerglotz c ξ m z).re := by
  rw [re_doubleAtomicHerglotz hc_nonneg hc_sum ξ hm_nonneg hm_sum hm_le hz]
  exact tsum_nonneg fun n ↦
    mul_nonneg (hc_nonneg n) (re_atomicHerglotz_nonneg (ξ n) (hm_nonneg n) (hm_sum n) hz)

/-! ### Unimodularly rotated Frostman shift -/

/-- Unimodular rotation factor $(1 - \overline{w}) / (1 - w) \in S^1$ normalizing a Frostman
shift to fix $1$. -/
private noncomputable def frostmanPhase (w : ball (0 : ℂ) 1) : Circle :=
  ⟨(1 - starRingEnd ℂ w.val) / (1 - w.val), by
    refine mem_sphere_zero_iff_norm.mpr ?_
    have hw : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
    have hne : 1 - w.val ≠ 0 := by
      intro h; have : w.val = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hw; exact lt_irrefl 1 hw
    rw [norm_div]
    have hconj : 1 - starRingEnd ℂ w.val = starRingEnd ℂ (1 - w.val) := by
      simp only [map_sub, map_one]
    rw [hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]⟩

/-- Every unimodularly rotated Frostman shift fixing $1$ preserves the property of having radial
limit $1$ at a boundary point $\zeta \in S^1$. -/
private lemma hasFiniteRadialLimitAt_one_rotated_frostmanShift_iff
    (w : ball (0 : ℂ) 1) (u : HInftyBanachAlg (ball (0 : ℂ) 1)) (hu : ‖u‖ ≤ 1) (ζ : Circle) :
    HasFiniteRadialLimitAt
        (bcfZeroExtend
          (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (frostmanPhase w : ℂ) *
            frostmanShift w u hu).val) (ζ : ℂ) 1 ↔
      HasFiniteRadialLimitAt (bcfZeroExtend u.val) (ζ : ℂ) 1 := by
  set B₁ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (frostmanPhase w : ℂ) *
      frostmanShift w u hu
  set phase : Circle := frostmanPhase w
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  have h1w : 1 - w.val ≠ 0 := by
    intro h; have : w.val = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
  have h1cw : 1 - starRingEnd ℂ w.val ≠ 0 := by
    have hconj : 1 - starRingEnd ℂ w.val = starRingEnd ℂ (1 - w.val) := by simp
    rw [hconj]; exact (map_ne_zero (starRingEnd ℂ)).mpr h1w
  have h1ww : 1 - starRingEnd ℂ w.val * w.val ≠ 0 := by
    intro h
    have hmul : starRingEnd ℂ w.val * w.val = ((‖w.val‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul] at h
    have hreal : (1 : ℝ) - ‖w.val‖ ^ 2 = 0 := by exact_mod_cast h
    nlinarith [norm_nonneg w.val]
  have hphase_coe : (phase : ℂ) = (1 - starRingEnd ℂ w.val) / (1 - w.val) := rfl
  have hphase_conj_mul : starRingEnd ℂ (phase : ℂ) * (phase : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  set φ : ℂ → ℂ := fun y ↦ (phase : ℂ) * ((y - w.val) / (1 - starRingEnd ℂ w.val * y))
  set ψ : ℂ → ℂ := fun z ↦
    (starRingEnd ℂ (phase : ℂ) * z + w.val) /
      (1 + starRingEnd ℂ w.val * (starRingEnd ℂ (phase : ℂ) * z))
  have hφ1 : φ 1 = 1 := by
    simp only [φ, hphase_coe, mul_one]
    field_simp [h1w, h1cw]
  have hφ_cont : ContinuousAt φ 1 := by
    refine continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_)
    simpa only [id_eq, mul_one] using h1cw
  have hψφ : ∀ y : ℂ, ‖y‖ ≤ 1 → ψ (φ y) = y := by
    intro y hy
    have hden : 1 - starRingEnd ℂ w.val * y ≠ 0 := by
      intro h
      have h1 : ‖starRingEnd ℂ w.val * y‖ = 1 := by
        have := sub_eq_zero.mp h
        rw [← this, norm_one]
      have h2 : ‖starRingEnd ℂ w.val * y‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖w.val‖ * ‖y‖ ≤ ‖w.val‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
          _ = ‖w.val‖ := mul_one _
          _ < 1 := hw_lt
      linarith
    have hmul : starRingEnd ℂ (phase : ℂ) * φ y = (y - w.val) / (1 - starRingEnd ℂ w.val * y) := by
      simp only [φ, ← mul_assoc, hphase_conj_mul, one_mul]
    have hnum_eq : (y - w.val) / (1 - starRingEnd ℂ w.val * y) + w.val =
        y * (1 - starRingEnd ℂ w.val * w.val) / (1 - starRingEnd ℂ w.val * y) := by
      rw [div_add' _ _ _ hden]; congr 1; ring
    have hden_eq : 1 + starRingEnd ℂ w.val * ((y - w.val) / (1 - starRingEnd ℂ w.val * y)) =
        (1 - starRingEnd ℂ w.val * w.val) / (1 - starRingEnd ℂ w.val * y) := by
      rw [mul_div_assoc', one_add_div hden]; congr 1; ring
    simp only [ψ, hmul, hnum_eq, hden_eq]
    rw [div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ h1ww]
  have hψ1 : ψ 1 = 1 := by
    calc ψ 1 = ψ (φ 1) := by rw [hφ1]
      _ = 1 := hψφ 1 (by rw [norm_one])
  have hψ_den1 : 1 + starRingEnd ℂ w.val * (starRingEnd ℂ (phase : ℂ) * 1) ≠ 0 := by
    have hmul : starRingEnd ℂ (phase : ℂ) * 1 = (1 - w.val) / (1 - starRingEnd ℂ w.val) := by
      rw [mul_one, hphase_coe, map_div₀, map_sub, map_sub, map_one, Complex.conj_conj]
    rw [hmul, mul_div_assoc', one_add_div h1cw]
    have hnum : 1 - starRingEnd ℂ w.val + starRingEnd ℂ w.val * (1 - w.val) =
        1 - starRingEnd ℂ w.val * w.val := by ring
    rw [hnum]
    exact div_ne_zero h1ww h1cw
  have hψ_cont : ContinuousAt ψ 1 := by
    refine ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.mul continuousAt_id))) ?_
    simpa only [id_eq] using hψ_den1
  have hEqB : ∀ r ∈ Ioo (0 : ℝ) 1,
      bcfZeroExtend B₁.val ((r : ℂ) * (ζ : ℂ)) = φ (bcfZeroExtend u.val ((r : ℂ) * (ζ : ℂ))) := by
    intro r hr
    have hmem := mul_circle_mem_ball ζ hr
    have hB₁_smul : B₁ = (phase : ℂ) • frostmanShift w u hu := (Algebra.smul_def _ _).symm
    rw [hB₁_smul, bcfZeroExtend_smul_of_mem _ _ hmem, bcfZeroExtend_of_mem _ hmem,
      bcfZeroExtend_of_mem _ hmem]
    simp only [φ, coe_frostmanShift_apply]
  constructor
  · intro hB₁
    rw [hasFiniteRadialLimitAt_iff] at hB₁ ⊢
    have hcomp : Tendsto (fun r : ℝ ↦ ψ (bcfZeroExtend B₁.val ((r : ℂ) * (ζ : ℂ))))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      rw [← hψ1]; exact hψ_cont.tendsto.comp hB₁
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [hEqB r hr]
    refine hψφ _ ?_
    rw [bcfZeroExtend_of_mem _ (mul_circle_mem_ball ζ hr)]
    exact (u.val.norm_coe_le_norm ⟨(r : ℂ) * (ζ : ℂ), mul_circle_mem_ball ζ hr⟩).trans hu
  · intro hu_lim
    rw [hasFiniteRadialLimitAt_iff] at hu_lim ⊢
    have hcomp : Tendsto (fun r : ℝ ↦ φ (bcfZeroExtend u.val ((r : ℂ) * (ζ : ℂ))))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      rw [← hφ1]; exact hφ_cont.tendsto.comp hu_lim
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (hEqB r hr).symm

/-! ### Cayley radial boundary criteria -/

/-- If a holomorphic map $H$ on $B(0, 1)$ has nonnegative real part and $\mathrm{Re}\, H(r \zeta)
\to +\infty$ as $r \to 1^-$, then its Cayley transform $u = (H - 1)/(H + 1)$ has radial limit
$1$ at $\zeta$. -/
private lemma hasFiniteRadialLimitAt_cayley_one {H : ℂ → ℂ}
    (hH_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (H z).re)
    {u : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hu : ∀ z : ball (0 : ℂ) 1, u.val z = (H z.val - 1) / (H z.val + 1))
    {ζ : Circle}
    (hdiv : ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, M ≤ (H ((r : ℂ) * (ζ : ℂ))).re) :
    HasFiniteRadialLimitAt (bcfZeroExtend u.val) (ζ : ℂ) 1 := by
  rw [hasFiniteRadialLimitAt_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR, hR_bd⟩ := hdiv (2 / ε)
  filter_upwards [Ico_mem_nhdsLT hR.2, Ioo_mem_nhdsLT zero_lt_one] with r hrR hr01
  have hmem := mul_circle_mem_ball ζ hr01
  rw [dist_eq_norm, bcfZeroExtend_of_mem _ hmem, hu ⟨_, hmem⟩]
  have hne : H ((r : ℂ) * (ζ : ℂ)) + 1 ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [hH_re _ hmem]
  have hsub : (H ((r : ℂ) * (ζ : ℂ)) - 1) / (H ((r : ℂ) * (ζ : ℂ)) + 1) - 1 =
      -2 / (H ((r : ℂ) * (ζ : ℂ)) + 1) := by
    field_simp [hne]; ring
  rw [hsub, norm_div, norm_neg, Complex.norm_ofNat]
  have hden_ge : 2 / ε + 1 ≤ ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ := by
    have h1 := Complex.re_le_norm (H ((r : ℂ) * (ζ : ℂ)) + 1)
    simp only [Complex.add_re, Complex.one_re] at h1
    linarith [hR_bd r hrR]
  have hden_gt : 2 / ε < ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ := by linarith
  have hden_pos : 0 < ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ := lt_trans (by positivity) hden_gt
  rw [div_lt_iff₀ hden_pos]
  have hmul : 2 < ε * ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ := by
    have := mul_lt_mul_of_pos_left hden_gt hε
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  linarith

/-- If $|H(r \zeta)| \le M$ and $\mathrm{Re}\, H(r \zeta) \le C (1 - r^2)$ for all $r \in (0, 1)$,
then the Cayley transform $u = (H - 1)/(H + 1)$ does not have radial limit $1$ at $\zeta$ while
$|u(r \zeta)| \to 1$ as $r \to 1^-$. -/
private lemma cayley_off_locus_of_bounds {H : ℂ → ℂ}
    (hH_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (H z).re)
    {u : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hu : ∀ z : ball (0 : ℂ) 1, u.val z = (H z.val - 1) / (H z.val + 1))
    {ζ : Circle} {M C : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ r ∈ Ioo (0 : ℝ) 1, ‖H ((r : ℂ) * (ζ : ℂ))‖ ≤ M)
    (hre_bd : ∀ r ∈ Ioo (0 : ℝ) 1, (H ((r : ℂ) * (ζ : ℂ))).re ≤ C * (1 - r ^ 2)) :
    ¬ HasFiniteRadialLimitAt (bcfZeroExtend u.val) (ζ : ℂ) 1 ∧
    Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend u.val ((r : ℂ) * (ζ : ℂ))‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hne : ∀ r ∈ Ioo (0 : ℝ) 1, H ((r : ℂ) * (ζ : ℂ)) + 1 ≠ 0 := by
    intro r hr h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [hH_re _ (mul_circle_mem_ball ζ hr)]
  constructor
  · intro hlim
    rw [hasFiniteRadialLimitAt_iff, Metric.tendsto_nhds] at hlim
    have hε : 0 < 2 / (M + 1) := by positivity
    obtain ⟨r, hr_dist, hr01⟩ := ((hlim (2 / (M + 1)) hε).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hmem := mul_circle_mem_ball ζ hr01
    rw [dist_eq_norm, bcfZeroExtend_of_mem _ hmem, hu ⟨_, hmem⟩] at hr_dist
    have hsub : (H ((r : ℂ) * (ζ : ℂ)) - 1) / (H ((r : ℂ) * (ζ : ℂ)) + 1) - 1 =
        -2 / (H ((r : ℂ) * (ζ : ℂ)) + 1) := by
      field_simp [hne r hr01]; ring
    rw [hsub, norm_div, norm_neg, Complex.norm_ofNat] at hr_dist
    have hden_le : ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ ≤ M + 1 := by
      calc ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖
          ≤ ‖H ((r : ℂ) * (ζ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ M + 1 := by rw [norm_one]; linarith [hbd r hr01]
    have hge : 2 / (M + 1) ≤ 2 / ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ :=
      div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.mpr (hne r hr01)) hden_le
    linarith
  · have hlim_low : Tendsto (fun r : ℝ ↦ 1 - 4 * C * (1 - r ^ 2)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hcont : Continuous (fun r : ℝ ↦ 1 - 4 * C * (1 - r ^ 2)) :=
        continuous_const.sub (continuous_const.mul (continuous_const.sub (continuous_pow 2)))
      simpa only [one_pow, sub_self, mul_zero, sub_zero] using
        (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsq_tendsto : Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend u.val ((r : ℂ) * (ζ : ℂ))‖ ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr01
        have hmem := mul_circle_mem_ball ζ hr01
        rw [bcfZeroExtend_of_mem _ hmem, hu ⟨_, hmem⟩]
        have hden_ge : 1 ≤ ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ := by
          have h1 := Complex.re_le_norm (H ((r : ℂ) * (ζ : ℂ)) + 1)
          simp only [Complex.add_re, Complex.one_re] at h1
          linarith [hH_re _ hmem]
        have hden_sq_ge : 1 ≤ ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ ^ 2 := by nlinarith
        have hid : 1 - ‖(H ((r : ℂ) * (ζ : ℂ)) - 1) / (H ((r : ℂ) * (ζ : ℂ)) + 1)‖ ^ 2 =
            4 * (H ((r : ℂ) * (ζ : ℂ))).re / ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ ^ 2 := by
          rw [norm_div, div_pow]
          have hpos : ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ ^ 2 ≠ 0 := by positivity
          rw [← norm_add_one_sq_sub_norm_sub_one_sq (H ((r : ℂ) * (ζ : ℂ)))]
          field_simp [hpos]
        have hle : 1 - ‖(H ((r : ℂ) * (ζ : ℂ)) - 1) / (H ((r : ℂ) * (ζ : ℂ)) + 1)‖ ^ 2 ≤
            4 * C * (1 - r ^ 2) := by
          rw [hid]
          calc 4 * (H ((r : ℂ) * (ζ : ℂ))).re / ‖H ((r : ℂ) * (ζ : ℂ)) + 1‖ ^ 2
              ≤ 4 * (H ((r : ℂ) * (ζ : ℂ))).re / 1 :=
                div_le_div_of_nonneg_left (by linarith [hH_re _ hmem]) zero_lt_one hden_sq_ge
            _ = 4 * (H ((r : ℂ) * (ζ : ℂ))).re := div_one _
            _ ≤ 4 * (C * (1 - r ^ 2)) :=
                mul_le_mul_of_nonneg_left (hre_bd r hr01) (by norm_num)
            _ = 4 * C * (1 - r ^ 2) := by ring
        linarith
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr01
        have hmem := mul_circle_mem_ball ζ hr01
        rw [bcfZeroExtend_of_mem _ hmem, hu ⟨_, hmem⟩]
        have hle1 := cayley_norm_le_one (hH_re _ hmem)
        nlinarith [norm_nonneg ((H ((r : ℂ) * (ζ : ℂ)) - 1) / (H ((r : ℂ) * (ζ : ℂ)) + 1))]
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq_tendsto
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun r ↦ Real.sqrt_sq (norm_nonneg _)

/-- An element $u \in H^\infty(B(0, 1))$ with $\|u\| \le 1$ whose radial modulus tends to $1$
outside a null subset $E \subset S^1$ is inner. -/
private lemma isInnerElement_of_null_radial_norm_one {E : Set Circle}
    (hE_null : unitCircleMeasure (((↑) : Circle → ℂ) '' E) = 0)
    {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu_norm : ‖u‖ ≤ 1)
    (hmod : ∀ ζ ∉ E,
      Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend u.val ((r : ℂ) * (ζ : ℂ))‖) (𝓝[<] (1 : ℝ)) (𝓝 1)) :
    IsInnerElement u := by
  rw [isInnerElement_iff]
  refine ⟨hu_norm, ?_⟩
  have hae_not_E : ∀ᵐ ξ : ℂ ∂unitCircleMeasure, ξ ∉ (((↑) : Circle → ℂ) '' E) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hE_null
  have hae_t : ∀ᵐ t : UnitAddCircle ∂volume, AddCircle.toCircle t ∉ E := by
    filter_upwards [ae_unitCircleMeasure_iff_ae_unitAddCircle.mp hae_not_E] with t ht_not hmem
    exact ht_not ⟨AddCircle.toCircle t, hmem, rfl⟩
  filter_upwards [fatouRadialLimitProperty u, hae_t] with
    t ⟨L, hL⟩ ht_not
  refine ⟨L, hL, ?_⟩
  have hnormL : Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend u.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
      (𝓝[<] (1 : ℝ)) (𝓝 ‖L‖) :=
    (continuous_norm.tendsto L).comp (hasRadialBoundaryLimitAt_iff.mp hL)
  exact tendsto_nhds_unique hnormL (hmod (AddCircle.toCircle t) ht_not)

/-- Norm and real-part bounds for `doubleAtomicHerglotz` at a boundary point separated from every
nonempty stratum by either $\delta_n$ ($n \ge m_0$) or $\eta$ ($n < m_0$). -/
private lemma doubleAtomicHerglotz_bounds_of_sep {c δ : ℕ → ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_le : ∀ n, c n ≤ (1 / 2 : ℝ) ^ (n + 1))
    (hc_div_δ : ∀ n, c n / δ n ≤ (1 / 2 : ℝ) ^ (n + 1))
    (hc_div_δsq : ∀ n, c n / δ n ^ 2 ≤ (1 / 2 : ℝ) ^ (n + 1))
    (hc_sum : Summable c) (hδ_pos : ∀ n, 0 < δ n)
    {ξ : ℕ → ℕ → Circle} {m : ℕ → ℕ → ℝ}
    (hm_nonneg : ∀ n j, 0 ≤ m n j) (hm_sum : ∀ n, Summable (m n))
    (hm_le : ∀ n, ∑' j, m n j ≤ 1)
    {ζ : Circle} {m₀ : ℕ} {η : ℝ} (hη_pos : 0 < η)
    (hsep : ∀ n, (∀ j, m n j = 0) ∨
      ∀ j, (if m₀ ≤ n then δ n else η) ≤ ‖(ξ n j : ℂ) - (ζ : ℂ)‖)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖doubleAtomicHerglotz c ξ m ((r : ℂ) * (ζ : ℂ))‖ ≤ 4 * max 1 (1 / η) ∧
    (doubleAtomicHerglotz c ξ m ((r : ℂ) * (ζ : ℂ))).re ≤
      (4 * max 1 (1 / η ^ 2)) * (1 - r ^ 2) := by
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ (hc_pos n).le
  have hmem := mul_circle_mem_ball ζ hr
  have hH_sum := summable_doubleAtomicHerglotz hc_nonneg hc_sum ξ hm_nonneg hm_sum hm_le hmem
  let M : ℝ := 4 * max 1 (1 / η)
  let C : ℝ := 4 * max 1 (1 / η ^ 2)
  have hM_nonneg : 0 ≤ M := mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _))
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  constructor
  · have hterm : ∀ n, ‖(c n : ℂ) * atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))‖ ≤
        M * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      rcases hsep n with hzero_m | hsep_n
      · have hzero : atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ)) = 0 := by
          simp only [atomicHerglotz, hzero_m, Complex.ofReal_zero, zero_mul, tsum_zero]
        rw [hzero, mul_zero, norm_zero]
        exact mul_nonneg hM_nonneg (by positivity)
      · let d : ℝ := if m₀ ≤ n then δ n else η
        have hd_pos : 0 < d := by
          dsimp [d]; split_ifs
          · exact hδ_pos n
          · exact hη_pos
        have hbd := (atomicHerglotz_bounds_of_sep (ξ n) (hm_nonneg n) (hm_sum n)
          (hm_le n) hd_pos hsep_n hr).1
        have hcd : c n / d ≤ max 1 (1 / η) * (1 / 2 : ℝ) ^ (n + 1) := by
          dsimp [d]; split_ifs
          · calc c n / δ n ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) := by rw [one_mul]; exact hc_div_δ n
              _ ≤ max 1 (1 / η) * (1 / 2 : ℝ) ^ (n + 1) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          · calc c n / η = (1 / η) * c n := by ring
              _ ≤ (1 / η) * (1 / 2 : ℝ) ^ (n + 1) :=
                  mul_le_mul_of_nonneg_left (hc_le n) (by positivity)
              _ ≤ max 1 (1 / η) * (1 / 2 : ℝ) ^ (n + 1) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nonneg n)]
        calc c n * ‖atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))‖
            ≤ c n * (4 / d) := mul_le_mul_of_nonneg_left hbd (hc_nonneg n)
          _ = 4 * (c n / d) := by ring
          _ ≤ 4 * (max 1 (1 / η) * (1 / 2 : ℝ) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hcd (by norm_num)
          _ = M * (1 / 2 : ℝ) ^ (n + 1) := by dsimp [M]; ring
    calc ‖doubleAtomicHerglotz c ξ m ((r : ℂ) * (ζ : ℂ))‖
        ≤ ∑' n, ‖(c n : ℂ) * atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))‖ :=
          norm_tsum_le_tsum_norm hH_sum.norm
      _ ≤ ∑' n, M * (1 / 2 : ℝ) ^ (n + 1) :=
          Summable.tsum_le_tsum hterm hH_sum.norm (summable_half_pow_succ.mul_left M)
      _ = M * ∑' n, (1 / 2 : ℝ) ^ (n + 1) := tsum_mul_left
      _ = M := by rw [tsum_half_pow_succ, mul_one]
  · have hH_re_sum : Summable (fun n : ℕ ↦ c n * (atomicHerglotz (ξ n) (m n)
        ((r : ℂ) * (ζ : ℂ))).re) :=
      (Complex.reCLM.summable hH_sum).congr fun n ↦ Complex.re_ofReal_mul (c n) _
    have hterm : ∀ n, c n * (atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))).re ≤
        (C * (1 - r ^ 2)) * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      rcases hsep n with hzero_m | hsep_n
      · have hzero : atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ)) = 0 := by
          simp only [atomicHerglotz, hzero_m, Complex.ofReal_zero, zero_mul, tsum_zero]
        rw [hzero, Complex.zero_re, mul_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (le_trans zero_le_one (le_max_left _ _))) h1r) (by positivity)
      · let d : ℝ := if m₀ ≤ n then δ n else η
        have hd_pos : 0 < d := by
          dsimp [d]; split_ifs
          · exact hδ_pos n
          · exact hη_pos
        have hbd := (atomicHerglotz_bounds_of_sep (ξ n) (hm_nonneg n) (hm_sum n)
          (hm_le n) hd_pos hsep_n hr).2
        have hcd : c n / d ^ 2 ≤ max 1 (1 / η ^ 2) * (1 / 2 : ℝ) ^ (n + 1) := by
          dsimp [d]; split_ifs
          · calc c n / δ n ^ 2 ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) := by
                  rw [one_mul]; exact hc_div_δsq n
              _ ≤ max 1 (1 / η ^ 2) * (1 / 2 : ℝ) ^ (n + 1) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          · calc c n / η ^ 2 = (1 / η ^ 2) * c n := by ring
              _ ≤ (1 / η ^ 2) * (1 / 2 : ℝ) ^ (n + 1) :=
                  mul_le_mul_of_nonneg_left (hc_le n) (by positivity)
              _ ≤ max 1 (1 / η ^ 2) * (1 / 2 : ℝ) ^ (n + 1) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        calc c n * (atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))).re
            ≤ c n * ((4 * (1 - r ^ 2)) / d ^ 2) := mul_le_mul_of_nonneg_left hbd (hc_nonneg n)
          _ = (4 * (1 - r ^ 2)) * (c n / d ^ 2) := by ring
          _ ≤ (4 * (1 - r ^ 2)) * (max 1 (1 / η ^ 2) * (1 / 2 : ℝ) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hcd (by positivity)
          _ = (C * (1 - r ^ 2)) * (1 / 2 : ℝ) ^ (n + 1) := by dsimp [C]; ring
    rw [re_doubleAtomicHerglotz hc_nonneg hc_sum ξ hm_nonneg hm_sum hm_le hmem]
    calc ∑' n, c n * (atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))).re
        ≤ ∑' n, (C * (1 - r ^ 2)) * (1 / 2 : ℝ) ^ (n + 1) :=
          Summable.tsum_le_tsum hterm hH_re_sum (summable_half_pow_succ.mul_left _)
      _ = (C * (1 - r ^ 2)) * ∑' n, (1 / 2 : ℝ) ^ (n + 1) := tsum_mul_left
      _ = C * (1 - r ^ 2) := by rw [tsum_half_pow_succ, mul_one]

/-- Inner-function step: builds an inner element $u \in H^\infty(B(0, 1))$ whose finite radial
limit equals $1$ at $\zeta \in S^1$ if and only if $\zeta \in E$. -/
private lemma exists_inner_radial_one_of_atomic_potentials {E : Set Circle}
    (hE_null : unitCircleMeasure (((↑) : Circle → ℂ) '' E) = 0)
    {F U : ℕ → Set Circle} {δ : ℕ → ℝ}
    (hF_closed : ∀ n, IsClosed (F n)) (hE_eq_iUnion : E = ⋃ n, F n)
    (hU_anti : Antitone U) (hE_eq_iInter : E = ⋂ n, U n)
    (hδ_pos : ∀ n, 0 < δ n)
    (hδ_sep : ∀ n, ∀ ξ ∈ F n, ∀ ζ ∉ U n, δ n ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖)
    (hpot : ∀ n, (F n).Nonempty →
      ∃ (ξ : ℕ → Circle) (m : ℕ → ℝ),
        (∀ j, ξ j ∈ F n) ∧ (∀ j, 0 ≤ m j) ∧ Summable m ∧ (∑' j, m j ≤ 1) ∧
        ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F n,
          M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)) :
    ∃ u : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInnerElement u ∧
      ∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend u.val) (ζ : ℂ) 1 ↔ ζ ∈ E := by
  classical
  let ξ : ℕ → ℕ → Circle := fun n ↦
    if h : (F n).Nonempty then (hpot n h).choose else fun _ ↦ 1
  let m : ℕ → ℕ → ℝ := fun n ↦
    if h : (F n).Nonempty then (hpot n h).choose_spec.choose else fun _ ↦ 0
  have hξ_mem : ∀ n, (F n).Nonempty → ∀ j, ξ n j ∈ F n := fun n h ↦ by
    simp only [ξ, h, ↓reduceDIte]; exact (hpot n h).choose_spec.choose_spec.1
  have hm_nonneg : ∀ n j, 0 ≤ m n j := fun n j ↦ by
    by_cases h : (F n).Nonempty
    · simp only [m, h, ↓reduceDIte]; exact (hpot n h).choose_spec.choose_spec.2.1 j
    · simp only [m, h, ↓reduceDIte, le_refl]
  have hm_sum : ∀ n, Summable (m n) := fun n ↦ by
    by_cases h : (F n).Nonempty
    · simp only [m, h, ↓reduceDIte]; exact (hpot n h).choose_spec.choose_spec.2.2.1
    · simp only [m, h, ↓reduceDIte]; exact summable_zero
  have hm_le : ∀ n, ∑' j, m n j ≤ 1 := fun n ↦ by
    by_cases h : (F n).Nonempty
    · simp only [m, h, ↓reduceDIte]; exact (hpot n h).choose_spec.choose_spec.2.2.2.1
    · simp only [m, h, ↓reduceDIte, tsum_zero, zero_le_one]
  have hm_div : ∀ n, (F n).Nonempty → ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F n,
      M ≤ ∑' j, m n j * ((1 - r ^ 2) / ‖(ξ n j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := fun n h ↦ by
    simp only [ξ, m, h, ↓reduceDIte]; exact (hpot n h).choose_spec.choose_spec.2.2.2.2
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * min 1 (δ n ^ 2)
  have hc_pos : ∀ n, 0 < c n := fun n ↦
    mul_pos (by positivity) (lt_min zero_lt_one (sq_pos_of_pos (hδ_pos n)))
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ (hc_pos n).le
  have hc_le : ∀ n, c n ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hc_div_δ : ∀ n, c n / δ n ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    rw [div_le_iff₀ (hδ_pos n)]
    have hmin : min 1 (δ n ^ 2) ≤ δ n := by
      rcases le_total (δ n) 1 with h1 | h1
      · exact (min_le_right _ _).trans (by nlinarith [hδ_pos n])
      · exact (min_le_left _ _).trans h1
    exact mul_le_mul_of_nonneg_left hmin (by positivity)
  have hc_div_δsq : ∀ n, c n / δ n ^ 2 ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    rw [div_le_iff₀ (sq_pos_of_pos (hδ_pos n))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hc_sum : Summable c :=
    Summable.of_nonneg_of_le hc_nonneg hc_le summable_half_pow_succ
  have hH_diff := differentiableOn_doubleAtomicHerglotz hc_nonneg hc_sum ξ hm_nonneg hm_sum hm_le
  have hH_re_nonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (doubleAtomicHerglotz c ξ m z).re :=
    fun _ hz ↦ re_doubleAtomicHerglotz_nonneg hc_nonneg hc_sum ξ hm_nonneg hm_sum hm_le hz
  have hH_add_ne : ∀ z ∈ ball (0 : ℂ) 1, doubleAtomicHerglotz c ξ m z + 1 ≠ 0 := fun z hz h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [hH_re_nonneg z hz]
  have hu_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ (doubleAtomicHerglotz c ξ m z - 1) / (doubleAtomicHerglotz c ξ m z + 1)) :=
    ⟨(hH_diff.sub (differentiableOn_const 1)).div
        (hH_diff.add (differentiableOn_const 1)) hH_add_ne,
      1, zero_le_one, fun z hz ↦ cayley_norm_le_one (hH_re_nonneg z hz)⟩
  let u : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hu_bh
  have hu_apply : ∀ z : ball (0 : ℂ) 1,
      u.val z = (doubleAtomicHerglotz c ξ m z.val - 1) / (doubleAtomicHerglotz c ξ m z.val + 1) :=
    fun z ↦ coe_toHInftyBanachAlg_apply hu_bh z
  have hu_norm_le : ‖u‖ ≤ 1 := by
    change ‖u.val‖ ≤ 1
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro z
    rw [hu_apply z]
    exact cayley_norm_le_one (hH_re_nonneg z.val z.property)
  have hu_lim_of_mem : ∀ ζ ∈ E, HasFiniteRadialLimitAt (bcfZeroExtend u.val) (ζ : ℂ) 1 := by
    intro ζ hζE
    rw [hE_eq_iUnion, mem_iUnion] at hζE
    obtain ⟨n, hζFn⟩ := hζE
    refine hasFiniteRadialLimitAt_cayley_one hH_re_nonneg hu_apply fun M ↦ ?_
    obtain ⟨R, hR, hR_bd⟩ := hm_div n ⟨ζ, hζFn⟩ (M / c n)
    refine ⟨R, hR, fun r hr ↦ ?_⟩
    have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hR.1 hr.1, hr.2⟩
    have hmem := mul_circle_mem_ball ζ hr01
    have hnr : ‖(r : ℂ) * (ζ : ℂ)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr01.1.le, Circle.norm_coe, mul_one]
    have h1 : M / c n ≤ (atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))).re := by
      rw [re_atomicHerglotz (ξ n) (hm_nonneg n) (hm_sum n) hmem, hnr]
      exact hR_bd r hr ζ hζFn
    have hH_re_sum : Summable (fun k : ℕ ↦ c k * (atomicHerglotz (ξ k) (m k)
        ((r : ℂ) * (ζ : ℂ))).re) :=
      (Complex.reCLM.summable
        (summable_doubleAtomicHerglotz hc_nonneg hc_sum ξ hm_nonneg hm_sum hm_le hmem)).congr
        fun k ↦ Complex.re_ofReal_mul (c k) _
    have h2 : c n * (atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))).re ≤
        (doubleAtomicHerglotz c ξ m ((r : ℂ) * (ζ : ℂ))).re := by
      rw [re_doubleAtomicHerglotz hc_nonneg hc_sum ξ hm_nonneg hm_sum hm_le hmem]
      exact hH_re_sum.le_tsum n fun k _ ↦
        mul_nonneg (hc_nonneg k) (re_atomicHerglotz_nonneg (ξ k) (hm_nonneg k) (hm_sum k) hmem)
    have h3 : M ≤ c n * (atomicHerglotz (ξ n) (m n) ((r : ℂ) * (ζ : ℂ))).re := by
      linarith [(div_le_iff₀ (hc_pos n)).mp h1]
    exact h3.trans h2
  have hu_off_E : ∀ ζ ∉ E,
      ¬ HasFiniteRadialLimitAt (bcfZeroExtend u.val) (ζ : ℂ) 1 ∧
      Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend u.val ((r : ℂ) * (ζ : ℂ))‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    intro ζ hζE
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, ζ ∉ U m₀ := by
      rw [hE_eq_iInter, mem_iInter] at hζE; push Not at hζE; exact hζE
    have hK_closed : IsClosed (⋃ n ∈ Finset.range m₀, F n) :=
      isClosed_biUnion_finset fun n _ ↦ hF_closed n
    have hζK : ζ ∉ ⋃ n ∈ Finset.range m₀, F n := fun hmem ↦ by
      rw [mem_iUnion₂] at hmem; obtain ⟨n, _, hζFn⟩ := hmem
      exact hζE (by rw [hE_eq_iUnion]; exact mem_iUnion.mpr ⟨n, hζFn⟩)
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl ζ hζK
    have hη_sep : ∀ n < m₀, ∀ ξ' ∈ F n, η ≤ ‖(ξ' : ℂ) - (ζ : ℂ)‖ := by
      intro n hn ξ' hξ'
      by_contra hlt; push Not at hlt
      have hdist : dist ξ' ζ < η := by
        change dist (ξ' : ℂ) (ζ : ℂ) < η; rw [Complex.dist_eq]; exact hlt
      exact hη_ball hdist (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hξ'⟩)
    have hsep : ∀ n, (∀ j, m n j = 0) ∨
        ∀ j, (if m₀ ≤ n then δ n else η) ≤ ‖(ξ n j : ℂ) - (ζ : ℂ)‖ := by
      intro n
      by_cases hne : (F n).Nonempty
      · right; intro j; split_ifs with hge
        · exact hδ_sep n (ξ n j) (hξ_mem n hne j) ζ fun hU ↦ hm₀ (hU_anti hge hU)
        · exact hη_sep n (Nat.lt_of_not_ge hge) (ξ n j) (hξ_mem n hne j)
      · left; intro j; simp only [m, hne, ↓reduceDIte]
    have hM_nonneg : 0 ≤ 4 * max 1 (1 / η) :=
      mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _))
    refine cayley_off_locus_of_bounds (C := 4 * max 1 (1 / η ^ 2)) hH_re_nonneg hu_apply
      hM_nonneg ?_ ?_
    · exact fun r hr ↦ (doubleAtomicHerglotz_bounds_of_sep hc_pos hc_le hc_div_δ hc_div_δsq
        hc_sum hδ_pos hm_nonneg hm_sum hm_le hη_pos hsep hr).1
    · exact fun r hr ↦ (doubleAtomicHerglotz_bounds_of_sep hc_pos hc_le hc_div_δ hc_div_δsq
        hc_sum hδ_pos hm_nonneg hm_sum hm_le hη_pos hsep hr).2
  refine ⟨u, isInnerElement_of_null_radial_norm_one hE_null hu_norm_le fun ζ hζ ↦
    (hu_off_E ζ hζ).2, fun ζ ↦ ?_⟩
  exact ⟨fun hlim ↦ by by_contra hnot; exact (hu_off_E ζ hnot).1 hlim, hu_lim_of_mem ζ⟩

/-! ### Main construction -/

/-- If a null subset $E \subset S^1$ admits a representation $E = \bigcup_n F_n = \bigcap_n U_n$
with closed sets $F_n$, antitone sets $U_n$ separated from $F_n$ by $\delta_n > 0$, and discrete
sub-probability measures on each nonempty $F_n$ whose Poisson integrals diverge uniformly on
$F_n$, then there exists a Blaschke element $B_1 \in H^\infty(B(0, 1))$ whose finite radial limit
equals $1$ at $\zeta \in S^1$ if and only if $\zeta \in E$. -/
theorem exists_blaschke_radial_one_of_atomic_potentials {E : Set Circle}
    (hE_null : unitCircleMeasure (((↑) : Circle → ℂ) '' E) = 0)
    {F U : ℕ → Set Circle} {δ : ℕ → ℝ}
    (hF_closed : ∀ n, IsClosed (F n)) (hE_eq_iUnion : E = ⋃ n, F n)
    (hU_anti : Antitone U) (hE_eq_iInter : E = ⋂ n, U n)
    (hδ_pos : ∀ n, 0 < δ n)
    (hδ_sep : ∀ n, ∀ ξ ∈ F n, ∀ ζ ∉ U n, δ n ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖)
    (hpot : ∀ n, (F n).Nonempty →
      ∃ (ξ : ℕ → Circle) (m : ℕ → ℝ),
        (∀ j, ξ j ∈ F n) ∧ (∀ j, 0 ≤ m j) ∧ Summable m ∧ (∑' j, m j ≤ 1) ∧
        ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F n,
          M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)) :
    ∃ B₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₁ ∧
      ∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₁.val) (ζ : ℂ) 1 ↔ ζ ∈ E := by
  obtain ⟨u, hu_inner, hu_iff⟩ :=
    exists_inner_radial_one_of_atomic_potentials hE_null hF_closed hE_eq_iUnion hU_anti
      hE_eq_iInter hδ_pos hδ_sep hpot
  obtain ⟨θ, hw, hV⟩ := (ae_isBlaschkeElement_frostmanShift_circle hu_inner
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).exists
  let w : ball (0 : ℂ) 1 := ⟨circleMap 0 (1 / 2) θ, hw⟩
  refine ⟨algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (frostmanPhase w : ℂ) *
      frostmanShift w u hu_inner.norm_le_one,
    isBlaschkeElement_algebraMap_mul hV (frostmanPhase w), fun ζ ↦ ?_⟩
  rw [hasFiniteRadialLimitAt_one_rotated_frostmanShift_iff w u hu_inner.norm_le_one ζ]
  exact hu_iff ζ

end PaperLib.Complex
