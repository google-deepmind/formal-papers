module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Directional Laplace Transforms and Uniform Gevrey-1 Asymptotic Expansions

This module proves Direction 1 of the complex Nevanlinna--Sokal Borel--Laplace theorem in
complex Banach spaces: a holomorphic function $\varphi : \mathbb{C} \to E$ on an open ray tube
`Asymptotics.rayTube θ ε` of exponential type $L < 1 / R$ whose power series at the origin has
coefficients $(c_{n+1} / n!)_{n \in \mathbb{N}}$ produces a Laplace sum
$z \mapsto c_0 + \mathcal{L}_\theta \varphi(z)$ admitting $\sum_{k=0}^\infty c_k z^k$ as a
uniform Gevrey-$1$ asymptotic expansion on `Asymptotics.borelDisc θ R`, together with its
$\theta = 0$ `borelLaplaceSumℂ` specialization and explicit Euler witnesses on
`Asymptotics.borelDisc 0 R` and `Asymptotics.laplaceHalfPlane R⁻¹`.

## Main declarations

- `Asymptotics.hasUniformGevrey1On_add_laplaceTransformDir`: Laplace-to-Gevrey-$1$ direction of
  the Nevanlinna--Sokal Borel--Laplace theorem in complex Banach spaces.
- `Asymptotics.hasUniformGevrey1On_add_laplaceTransformDir_laplaceHalfPlane`,
  `Asymptotics.laplaceTransformDir_zero_eq_mul_borelLaplaceSumℂ`,
  `Asymptotics.borelLaplaceSumℂ_eq_add_laplaceTransformDir_zero_deriv`,
  `Asymptotics.hasUniformGevrey1On_borelLaplaceSumℂ_of_rayTube`: $\theta = 0$ specializations to
  `Asymptotics.laplaceHalfPlane R⁻¹` and `Asymptotics.borelLaplaceSumℂ`.
- `Asymptotics.hasUniformGevrey1On_euler_borelDisc`: Euler's alternating factorial series witness
  for $z \mapsto \mathcal{L}_0[(1 + \xi)^{-1}](z)$ on `Asymptotics.borelDisc 0 R`.
- `Asymptotics.hasUniformGevrey1On_euler_borelLaplaceSumℂ`,
  `Asymptotics.not_summable_euler_borelTransform_one`: `borelLaplaceSumℂ` Euler witness on
  `Asymptotics.laplaceHalfPlane R⁻¹` together with boundary non-summability at $\xi = 1$.

## References

* G. N. Watson, *A theory of asymptotic series*, Philos. Trans. R. Soc. Lond. Ser. A **211**
  (1912), DOI `10.1098/rsta.1912.0007`.
* M. Gevrey, *Sur la nature analytique des solutions des équations aux dérivées partielles.
  Premier mémoire*, Ann. Sci. Éc. Norm. Supér. (3) **35** (1918), DOI `10.24033/asens.706`.
* A. D. Sokal, *An improvement of Watson's theorem on Borel summability*, J. Math. Phys. **21**
  (1980), DOI `10.1063/1.524408`.
* W. Balser, *From Divergent Power Series to Analytic Functions*, Springer, 1994,
  DOI `10.1007/bfb0073564`.
* C. M. Bender and S. A. Orszag, *Advanced Mathematical Methods for Scientists and Engineers I*,
  Springer, 1999, DOI `10.1007/978-1-4757-3069-2`.
-/

public section

open Filter Finset MeasureTheory Metric Set Real
open scoped Topology BigOperators

namespace Asymptotics

/-! ### Nevanlinna--Sokal Borel--Laplace Characterization: Laplace to Gevrey-1 -/

section LaplaceToGevrey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma norm_iteratedDeriv_le_of_closedBall {φ : ℂ → E} {w₀ : ℂ} {r K : ℝ}
    (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (Metric.closedBall w₀ r))
    (hb : ∀ w ∈ Metric.sphere w₀ r, ‖φ w‖ ≤ K) (n : ℕ) :
    ‖iteratedDeriv n φ w₀‖ ≤ (n.factorial : ℝ) * K / r ^ n := by
  have hcauchy := hφ.circleIntegral_one_div_sub_center_pow_smul hr n
  have hnorm_circ : ‖∮ w in C(w₀, r), (1 / (w - w₀) ^ (n + 1)) • φ w‖ ≤
      2 * π * r * (K / r ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hw_norm : ‖w - w₀‖ = r := by simpa [dist_eq_norm] using hw
    rw [norm_smul, one_div, norm_inv, norm_pow, hw_norm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hb w hw) (by positivity)
  have hnorm_lhs : ‖(2 * (π : ℂ) * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n φ w₀‖ =
      (2 * π / (n.factorial : ℝ)) * ‖iteratedDeriv n φ w₀‖ := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hcauchy, hnorm_lhs] at hnorm_circ
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have h2pi_pos : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hrhs_eq : 2 * π * r * (K / r ^ (n + 1)) =
      (2 * π / (n.factorial : ℝ)) * ((n.factorial : ℝ) * K / r ^ n) := by
    rw [pow_succ']; field_simp [hr.ne', hfac_pos.ne', h2pi_pos.ne']
  rw [hrhs_eq] at hnorm_circ
  exact le_of_mul_le_mul_left hnorm_circ (by positivity)

private lemma hasSum_deriv_borelSeries_ball_banach {d : ℕ → E} {φ : ℂ → E} {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ ξ ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℂ)) • d k) (φ ξ)) :
    ∀ ξ ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℂ)) • d (k + 1)) (deriv φ ξ) := by
  intro u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  set r : ℝ := (‖u‖ + ε) / 2
  set r₀ : ℝ := (‖u‖ + r) / 2
  have hur : ‖u‖ < r := by dsimp [r]; linarith
  have hur₀ : ‖u‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀r : r₀ < r := by dsimp [r₀]; linarith
  have hr0 : 0 < r := (norm_nonneg u).trans_lt hur
  have hr₀0 : 0 < r₀ := (norm_nonneg u).trans_lt hur₀
  have hrε : r < ε := by dsimp [r]; linarith
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hrε
  obtain ⟨C, _, hd_ball⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (hsum (r : ℂ) hr_ball).summable.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have hdC : ∀ k : ℕ, ‖((r : ℂ) ^ k / (k.factorial : ℂ)) • d k‖ ≤ C := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hd_ball ⟨k, rfl⟩
  let g : ℕ → ℂ → E := fun n z ↦ (z ^ n / (n.factorial : ℂ)) • d n
  let g' : ℕ → ℂ → E := fun n z ↦
    if n = 0 then 0 else (z ^ (n - 1) / ((n - 1).factorial : ℂ)) • d n
  let bound : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (C / r) * ((n : ℝ) * (r₀ / r) ^ (n - 1))
  have hqr : r₀ / r < 1 := (div_lt_one hr0).mpr hr₀r
  have hnorm_q : ‖r₀ / r‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
    have h2 := summable_geometric_of_lt_one (by positivity) hqr
    simpa [bound, pow_one, add_mul] using ((h1.add h2).mul_left (C / r))
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℂ) r₀ → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const y (d 0)
    | succ m =>
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      convert (((hasDerivAt_pow (m + 1) y).div_const ((m + 1).factorial : ℂ)).smul_const
        (d (m + 1))) using 1
      simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
      congr 1; field_simp [hm1, hmfac]
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℂ) r₀ → ‖g' n y‖ ≤ bound n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases n with
    | zero => simp [g', bound]
    | succ m =>
      simp only [g', bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, norm_smul, norm_div, norm_pow, Complex.norm_natCast]
      have hterm := hdC (m + 1)
      rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hr0.le] at hterm
      have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      calc (‖y‖ ^ m / (m.factorial : ℝ)) * ‖d (m + 1)‖
          = (((m + 1 : ℕ) : ℝ) / r) * (‖y‖ / r) ^ m *
              ((r ^ (m + 1) / ((m + 1).factorial : ℝ)) * ‖d (m + 1)‖) := by
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_pow]
            field_simp [hr0.ne', hmfac]
        _ ≤ (((m + 1 : ℕ) : ℝ) / r) * (r₀ / r) ^ m * C := by gcongr
        _ = (C / r) * (((m + 1 : ℕ) : ℝ) * (r₀ / r) ^ m) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r₀).isPreconnected hg hg' (Metric.mem_ball_self hr₀0)
    (hsum 0 (Metric.mem_ball_self hε)).summable (by simpa [dist_zero_right] using hur₀)
  have hev : (fun z ↦ ∑' n : ℕ, g n z) =ᶠ[𝓝 u] φ :=
    Eventually.mono (Metric.isOpen_ball.mem_nhds (by simpa [dist_zero_right] using hur.trans hrε))
      fun z hz ↦ (hsum z hz).tsum_eq
  have hderiv : deriv φ u = ∑' n : ℕ, g' n u := (hev.hasDerivAt_iff.mp htsum).deriv
  have hs_g' : Summable (fun n : ℕ ↦ g' n u) :=
    .of_norm_bounded hbound_sum fun n ↦ hg' n u (by simpa [dist_zero_right] using hur₀)
  rw [hderiv, hs_g'.tsum_eq_zero_add]
  simp only [g', ↓reduceIte, zero_add, Nat.add_sub_cancel]
  exact ((summable_nat_add_iff 1).mpr hs_g').hasSum

private lemma iteratedDeriv_eq_of_hasSum_ball {φ : ℂ → E} {d : ℕ → E} {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ ξ ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℂ)) • d k) (φ ξ)) (k : ℕ) :
    iteratedDeriv k φ 0 = d k := by
  have hall : ∀ m : ℕ, ∀ ξ ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun j : ℕ ↦ (ξ ^ j / (j.factorial : ℂ)) • d (j + m)) (iteratedDeriv m φ ξ) := by
    intro m
    induction m with
    | zero => simpa using hsum
    | succ m ih =>
      intro ξ hξ
      rw [iteratedDeriv_succ]
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using
        hasSum_deriv_borelSeries_ball_banach hε ih ξ hξ
  have h0 := (hall k 0 (Metric.mem_ball_self hε)).tsum_eq.symm
  rw [h0, tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow hj])]
  simp

private lemma differentiableOn_iteratedDeriv_open {U : Set ℂ} (hU : IsOpen U) {φ : ℂ → E}
    (hφ : DifferentiableOn ℂ φ U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k φ) U := by
  induction k with
  | zero => simpa using hφ
  | succ m ih =>
    rw [iteratedDeriv_succ]
    intro w hw
    exact ((ih.analyticOnNhd hU w hw).deriv).differentiableAt.differentiableWithinAt

private lemma laplaceTransformDir_zero_ibp {φ : ℂ → E} {ε M₀ L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hφ_diff : DifferentiableOn ℂ φ (rayTube 0 ε))
    (hφ_exp : ∀ ξ ∈ rayTube 0 ε, ‖φ ξ‖ ≤ M₀ * Real.exp (L * ‖ξ‖)) :
    ∀ n : ℕ, ∀ z : ℂ, z ≠ 0 → L < (z⁻¹).re →
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) / z)) • φ (t : ℂ) =
        (∑ k ∈ Finset.range n, z ^ (k + 1) • iteratedDeriv k φ 0) +
          z ^ n • ∫ t in Ioi (0 : ℝ),
            Complex.exp (-((t : ℂ) / z)) • iteratedDeriv n φ (t : ℂ) := by
  have hM₀_nonneg : 0 ≤ M₀ :=
    (norm_nonneg _).trans (by simpa using hφ_exp 0 (zero_mem_rayTube hε))
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hball_sub : ∀ w ∈ rayTube 0 (ε / 4), Metric.closedBall w r ⊆ rayTube 0 ε := by
    intro w hw u hu
    rw [mem_rayTube_iff] at hw
    obtain ⟨t, ht, hwt⟩ := hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [mem_rayTube_iff]
    refine ⟨t, ht, ?_⟩
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hwt ⊢
    calc ‖u - (t : ℂ)‖ = ‖(u - w) + (w - (t : ℂ))‖ := by abel_nf
      _ ≤ ‖u - w‖ + ‖w - (t : ℂ)‖ := norm_add_le _ _
      _ < ε := by dsimp [r] at hu; linarith
  have hderiv_diff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k φ) (rayTube 0 (ε / 4)) :=
    differentiableOn_iteratedDeriv_open (isOpen_rayTube 0 (ε / 4))
      (hφ_diff.mono (rayTube_mono (by linarith)))
  have hderiv_bound : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv k φ (t : ℂ)‖ ≤
        ((k.factorial : ℝ) * M₀ * Real.exp (L * r) / r ^ k) * Real.exp (L * t) := by
    intro k t ht
    have ht_mem : (t : ℂ) ∈ rayTube 0 (ε / 4) :=
      mem_rayTube_iff.mpr ⟨t, ht, by simp [show 0 < ε / 4 by linarith]⟩
    have hsp_bd : ∀ w ∈ Metric.sphere (t : ℂ) r, ‖φ w‖ ≤ M₀ * Real.exp (L * (t + r)) := by
      intro w hw
      have hw_norm : ‖w‖ ≤ t + r := by
        have h1 : ‖w - (t : ℂ)‖ = r := by simpa [dist_eq_norm] using hw
        calc ‖w‖ = ‖(t : ℂ) + (w - (t : ℂ))‖ := by abel_nf
          _ ≤ ‖(t : ℂ)‖ + ‖w - (t : ℂ)‖ := norm_add_le _ _
          _ = t + r := by rw [Complex.norm_real, Real.norm_of_nonneg ht, h1]
      exact (hφ_exp w (hball_sub (t : ℂ) ht_mem (Metric.sphere_subset_closedBall hw))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_norm hL))
          hM₀_nonneg)
    calc ‖iteratedDeriv k φ (t : ℂ)‖
        ≤ (k.factorial : ℝ) * (M₀ * Real.exp (L * (t + r))) / r ^ k :=
          norm_iteratedDeriv_le_of_closedBall hr
            (hφ_diff.mono (hball_sub (t : ℂ) ht_mem)) hsp_bd k
      _ = ((k.factorial : ℝ) * M₀ * Real.exp (L * r) / r ^ k) * Real.exp (L * t) := by
          rw [mul_add, Real.exp_add]; ring
  have hint_k : ∀ k : ℕ, ∀ z : ℂ, z ≠ 0 → L < (z⁻¹).re →
      IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-((t : ℂ) / z)) • iteratedDeriv k φ (t : ℂ)) (Ioi 0) := by
    intro k z _ hz_re
    have hcont_k : ContinuousOn (fun t : ℝ ↦ iteratedDeriv k φ (t : ℂ)) (Ici 0) :=
      (hderiv_diff k).continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
        mem_rayTube_iff.mpr ⟨t, ht, by simp [show 0 < ε / 4 by linarith]⟩
    have hmeas_k : AEStronglyMeasurable
        (fun t : ℝ ↦ iteratedDeriv k φ ((t : ℂ) * Complex.exp ((0 : ℂ) * Complex.I)))
        (volume.restrict (Ioi 0)) := by
      simpa using (hcont_k.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    simpa using integrableOn_directionalBorelSum_integrand (θ := 0)
      (B := iteratedDeriv k φ) hmeas_k (fun t ht ↦ by simpa using hderiv_bound k t ht)
      (by simpa using hz_re)
  intro n
  induction n with
  | zero => intro z _ _; simp
  | succ k ih =>
    intro z hz0 hz_re
    rw [ih z hz0 hz_re, Finset.sum_range_succ]
    suffices hstep : ∫ t in Ioi (0 : ℝ),
        Complex.exp (-((t : ℂ) / z)) • iteratedDeriv k φ (t : ℂ) =
        z • iteratedDeriv k φ 0 +
          z • ∫ t in Ioi (0 : ℝ),
            Complex.exp (-((t : ℂ) / z)) • iteratedDeriv (k + 1) φ (t : ℂ) by
      rw [hstep, smul_add, smul_smul, smul_smul, pow_succ, add_assoc]
    let H : ℝ → E := fun t ↦ (-z * Complex.exp (-((t : ℂ) / z))) • iteratedDeriv k φ (t : ℂ)
    let H' : ℝ → E := fun t ↦
      Complex.exp (-((t : ℂ) / z)) • iteratedDeriv k φ (t : ℂ) -
        z • (Complex.exp (-((t : ℂ) / z)) • iteratedDeriv (k + 1) φ (t : ℂ))
    have hH_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt H (H' t) t := by
      intro t ht
      have ht_mem : (t : ℂ) ∈ rayTube 0 (ε / 4) :=
        mem_rayTube_iff.mpr ⟨t, ht, by simp [show 0 < ε / 4 by linarith]⟩
      have hd_φ : DifferentiableAt ℂ (iteratedDeriv k φ) (t : ℂ) :=
        (hderiv_diff k).differentiableAt ((isOpen_rayTube 0 (ε / 4)).mem_nhds ht_mem)
      have hd_φ_real : HasDerivAt (fun s : ℝ ↦ iteratedDeriv k φ (s : ℂ))
          (iteratedDeriv (k + 1) φ (t : ℂ)) t := by
        rw [iteratedDeriv_succ]
        have hcomp := (hd_φ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
          (Complex.ofRealCLM.hasDerivAt (x := t))
        simpa [Function.comp_def] using hcomp
      have hd_exp : HasDerivAt (fun s : ℝ ↦ -z * Complex.exp (-((s : ℂ) / z)))
          (Complex.exp (-((t : ℂ) / z))) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) / z)) (-z⁻¹) t := by
          simpa [div_eq_mul_inv, Pi.neg_def] using
            ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z⁻¹).neg
        convert h1.cexp.const_mul (-z) using 1
        field_simp [hz0]
      convert hd_exp.smul hd_φ_real using 1
      dsimp [H']
      rw [neg_mul, neg_smul, mul_smul]
      abel
    have hH'_int : IntegrableOn H' (Ioi 0) :=
      (hint_k k z hz0 hz_re).sub ((hint_k (k + 1) z hz0 hz_re).smul z)
    have hH_tend : Tendsto H atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let K_k : ℝ := (k.factorial : ℝ) * M₀ * Real.exp (L * r) / r ^ k
      have hrate : 0 < (z⁻¹).re - L := sub_pos.mpr hz_re
      have hlim : Tendsto (fun t : ℝ ↦ ‖z‖ * K_k * Real.exp (-((z⁻¹).re - L) * t))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))).const_mul (‖z‖ * K_k)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
      dsimp [H]
      have hre : (-((t : ℂ) / z)).re = -(z⁻¹).re * t := by
        rw [show -((t : ℂ) / z) = (-z⁻¹) * (t : ℂ) by ring, Complex.re_mul_ofReal, Complex.neg_re]
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_exp, hre]
      calc ‖z‖ * Real.exp (-(z⁻¹).re * t) * ‖iteratedDeriv k φ (t : ℂ)‖
          ≤ ‖z‖ * Real.exp (-(z⁻¹).re * t) * (K_k * Real.exp (L * t)) :=
            mul_le_mul_of_nonneg_left (hderiv_bound k t ht) (by positivity)
        _ = ‖z‖ * K_k * Real.exp (-((z⁻¹).re - L) * t) := by
            rw [mul_assoc ‖z‖, mul_left_comm (Real.exp _), ← Real.exp_add, ← mul_assoc]
            congr 2; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hH'_int hH_tend
    have hH0 : 0 - H 0 = z • iteratedDeriv k φ 0 := by simp [H]
    rw [hH0] at hftc
    have hsplit_int : ∫ t in Ioi (0 : ℝ), H' t =
        (∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) / z)) • iteratedDeriv k φ (t : ℂ)) -
          z • ∫ t in Ioi (0 : ℝ),
            Complex.exp (-((t : ℂ) / z)) • iteratedDeriv (k + 1) φ (t : ℂ) := by
      have hsub := integral_sub (hint_k k z hz0 hz_re) ((hint_k (k + 1) z hz0 hz_re).smul z)
      simpa [H', Pi.sub_def, Pi.smul_def, integral_smul] using hsub
    rw [hsplit_int] at hftc
    exact sub_eq_iff_eq_add.mp hftc

/-- **Nevanlinna--Sokal Theorem (Direction 1: Laplace $\Rightarrow$ Uniform Gevrey-$1$)**:
if $\varphi : \mathbb{C} \to E$ is holomorphic on `rayTube θ ε` ($\varepsilon > 0$), satisfies
$\|\varphi(\xi)\| \le M_0 e^{L \|\xi\|}$ on `rayTube θ ε`, and has power-series
expansion $\varphi(\xi) = \sum_{n=0}^\infty \frac{\xi^n}{n!} c_{n+1}$ on $B(0, \varepsilon)$, then
for every $R > 0$ with $L < 1 / R$, the Laplace sum
$z \mapsto c_0 + \mathcal{L}_\theta \varphi(z)$ has the uniform Gevrey-$1$ asymptotic expansion
$\sum_{k=0}^\infty c_k z^k$ on `borelDisc θ R`. -/
theorem hasUniformGevrey1On_add_laplaceTransformDir {θ ε M₀ L R : ℝ} {φ : ℂ → E} {c : ℕ → E}
    (hε : 0 < ε) (hR : 0 < R) (hLR : L < 1 / R)
    (hφ_diff : DifferentiableOn ℂ φ (rayTube θ ε))
    (hφ_exp : ∀ ξ ∈ rayTube θ ε, ‖φ ξ‖ ≤ M₀ * Real.exp (L * ‖ξ‖))
    (hφ_sum : ∀ ξ ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1)) (φ ξ)) :
    HasUniformGevrey1On (borelDisc θ R) (fun z ↦ c 0 + laplaceTransformDir θ φ z) c := by
  let L' : ℝ := max L 0
  have hL' : 0 ≤ L' := le_max_right _ _
  have hL'R : L' < 1 / R := max_lt hLR (one_div_pos.mpr hR)
  have hM₀_nonneg : 0 ≤ M₀ :=
    (norm_nonneg _).trans (by simpa using hφ_exp 0 (zero_mem_rayTube hε))
  have hφ_exp' : ∀ ξ ∈ rayTube θ ε, ‖φ ξ‖ ≤ M₀ * Real.exp (L' * ‖ξ‖) := fun ξ hξ ↦
    (hφ_exp ξ hξ).trans <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      hM₀_nonneg
  let uθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have huθ_norm : ‖uθ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let ψ : ℂ → E := fun w ↦ uθ • φ (uθ * w)
  let d : ℕ → E := fun k ↦ uθ ^ k • c k
  have hmaps_tube : MapsTo (fun w : ℂ ↦ uθ * w) (rayTube 0 ε) (rayTube θ ε) := by
    intro w hw
    rw [mem_rayTube_rotate_iff, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
    exact hw
  have hψ_diff : DifferentiableOn ℂ ψ (rayTube 0 ε) :=
    (hφ_diff.comp ((differentiable_const uθ).mul differentiable_id).differentiableOn
      hmaps_tube).const_smul uθ
  have hψ_exp : ∀ w ∈ rayTube 0 ε, ‖ψ w‖ ≤ M₀ * Real.exp (L' * ‖w‖) := by
    intro w hw
    dsimp [ψ]
    rw [norm_smul, huθ_norm, one_mul]
    have h1 := hφ_exp' (uθ * w) (hmaps_tube hw)
    rwa [norm_mul, huθ_norm, one_mul] at h1
  have hψ_sum : ∀ w ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun n : ℕ ↦ (w ^ n / (n.factorial : ℂ)) • d (n + 1)) (ψ w) := by
    intro w hw
    have huw : uθ * w ∈ Metric.ball (0 : ℂ) ε := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, huθ_norm] using hw
    refine ((hφ_sum (uθ * w) huw).const_smul uθ).congr_fun fun n ↦ ?_
    dsimp [d]
    rw [mul_pow, pow_succ', smul_smul, smul_smul]
    congr 1; ring
  have hd_deriv : ∀ k : ℕ, iteratedDeriv k ψ 0 = d (k + 1) :=
    iteratedDeriv_eq_of_hasSum_ball hε hψ_sum
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hψ_deriv_bd : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv n ψ (t : ℂ)‖ ≤
        ((n.factorial : ℝ) * M₀ * Real.exp (L' * r) / r ^ n) * Real.exp (L' * t) := by
    intro n t ht
    have hsub : Metric.closedBall (t : ℂ) r ⊆ rayTube 0 ε := by
      intro u hu
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      rw [mem_rayTube_iff]
      refine ⟨t, ht, ?_⟩
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      dsimp [r] at hu; linarith
    have hsp : ∀ u ∈ Metric.sphere (t : ℂ) r, ‖ψ u‖ ≤ M₀ * Real.exp (L' * (t + r)) := by
      intro u hu
      have hu_norm : ‖u‖ ≤ t + r := by
        have h1 : ‖u - (t : ℂ)‖ = r := by simpa [dist_eq_norm] using hu
        calc ‖u‖ = ‖(t : ℂ) + (u - (t : ℂ))‖ := by abel_nf
          _ ≤ ‖(t : ℂ)‖ + ‖u - (t : ℂ)‖ := norm_add_le _ _
          _ = t + r := by rw [Complex.norm_real, Real.norm_of_nonneg ht, h1]
      exact (hψ_exp u (hsub (Metric.sphere_subset_closedBall hu))).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_norm hL')) hM₀_nonneg)
    calc ‖iteratedDeriv n ψ (t : ℂ)‖
        ≤ (n.factorial : ℝ) * (M₀ * Real.exp (L' * (t + r))) / r ^ n :=
          norm_iteratedDeriv_le_of_closedBall hr (hψ_diff.mono hsub) hsp n
      _ = ((n.factorial : ℝ) * M₀ * Real.exp (L' * r) / r ^ n) * Real.exp (L' * t) := by
          rw [mul_add, Real.exp_add]; ring
  let δ_rate : ℝ := 1 / R - L'
  have hδ_rate : 0 < δ_rate := sub_pos.mpr hL'R
  let C_g : ℝ := ‖c 0‖ + M₀ * Real.exp (L' * r) * r + (M₀ * Real.exp (L' * r) + 1) / δ_rate
  let M_g : ℝ := 1 / r
  rw [hasUniformGevrey1On_iff]
  refine ⟨C_g, by positivity, M_g, by positivity, fun n z hz ↦ ?_⟩
  let w : ℂ := Complex.exp (-((θ : ℂ) * Complex.I)) * z
  have hw_disc : w ∈ borelDisc 0 R := mem_borelDisc_rotate_iff.mp hz
  rw [mem_borelDisc_iff] at hw_disc
  have hw0 : w ≠ 0 := hw_disc.1
  have hw_re : 1 / R < (w⁻¹).re := by simpa [one_div] using hw_disc.2
  have hw_norm : ‖w‖ = ‖z‖ := by
    dsimp [w]
    rw [norm_mul, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlap_eq : laplaceTransformDir θ φ z =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) / w)) • ψ (t : ℂ) := by
    rw [laplaceTransformDir_rotate, laplaceTransformDir_zero]
  have hibp := laplaceTransformDir_zero_ibp hε hL' hψ_diff hψ_exp
  have hrem_int_bd : ∀ k : ℕ,
      ‖∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) / w)) • iteratedDeriv k ψ (t : ℂ)‖ ≤
        ((k.factorial : ℝ) * M₀ * Real.exp (L' * r) / r ^ k) / δ_rate := by
    intro k
    let K_k : ℝ := (k.factorial : ℝ) * M₀ * Real.exp (L' * r) / r ^ k
    have hK_k : 0 ≤ K_k := by positivity
    have hδ_le : δ_rate ≤ (w⁻¹).re - L' := by dsimp [δ_rate]; linarith
    have hint_dom : IntegrableOn (fun t : ℝ ↦ K_k * Real.exp (-δ_rate * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ_rate) 0).const_mul K_k
    have hval_dom : ∫ t in Ioi (0 : ℝ), K_k * Real.exp (-δ_rate * t) = K_k / δ_rate := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hδ_rate) 0]
      simp [div_eq_mul_inv]
    have hpoint : ∀ t : ℝ, 0 < t →
        ‖Complex.exp (-((t : ℂ) / w)) • iteratedDeriv k ψ (t : ℂ)‖ ≤
          K_k * Real.exp (-δ_rate * t) := by
      intro t ht
      have hre : (-((t : ℂ) / w)).re = -(w⁻¹).re * t := by
        rw [show -((t : ℂ) / w) = (-w⁻¹) * (t : ℂ) by ring, Complex.re_mul_ofReal, Complex.neg_re]
      rw [norm_smul, Complex.norm_exp, hre]
      calc Real.exp (-(w⁻¹).re * t) * ‖iteratedDeriv k ψ (t : ℂ)‖
          ≤ Real.exp (-(w⁻¹).re * t) * (K_k * Real.exp (L' * t)) :=
            mul_le_mul_of_nonneg_left (hψ_deriv_bd k t ht.le) (Real.exp_pos _).le
        _ = K_k * Real.exp (-(((w⁻¹).re - L') * t)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ K_k * Real.exp (-δ_rate * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK_k
    have hdiff_k := differentiableOn_iteratedDeriv_open (isOpen_rayTube 0 (ε / 4))
      (hψ_diff.mono (rayTube_mono (by linarith))) k
    have hcont_k : ContinuousOn (fun t : ℝ ↦ iteratedDeriv k ψ (t : ℂ)) (Ici 0) :=
      hdiff_k.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
        mem_rayTube_iff.mpr ⟨t, ht, by simp [show 0 < ε / 4 by linarith]⟩
    have hint_norm : IntegrableOn
        (fun t : ℝ ↦ ‖Complex.exp (-((t : ℂ) / w)) • iteratedDeriv k ψ (t : ℂ)‖) (Ioi 0) := by
      refine hint_dom.mono' (AEStronglyMeasurable.norm ?_) ?_
      · exact ((by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-((t : ℂ) / w))).continuousOn.smul
          (hcont_k.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hpoint t ht
    calc ‖∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) / w)) • iteratedDeriv k ψ (t : ℂ)‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-((t : ℂ) / w)) • iteratedDeriv k ψ (t : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), K_k * Real.exp (-δ_rate * t) :=
          integral_mono_ae hint_norm hint_dom
            (ae_restrict_of_forall_mem measurableSet_Ioi hpoint)
      _ = K_k / δ_rate := hval_dom
  rcases n with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    have hnonneg : 0 ≤ M₀ * Real.exp (L' * r) * r := by positivity
    have h0_bd : ‖laplaceTransformDir θ φ z‖ ≤ M₀ * Real.exp (L' * r) / δ_rate := by
      rw [hlap_eq]; simpa using hrem_int_bd 0
    calc ‖c 0 + laplaceTransformDir θ φ z‖
        ≤ ‖c 0‖ + ‖laplaceTransformDir θ φ z‖ := norm_add_le _ _
      _ ≤ ‖c 0‖ + M₀ * Real.exp (L' * r) / δ_rate := add_le_add_right h0_bd _
      _ ≤ C_g := by dsimp [C_g]; rw [add_div]; linarith [div_pos one_pos hδ_rate]
  · have hsum_split : ∑ k ∈ Finset.range (m + 1), z ^ k • c k =
        c 0 + ∑ k ∈ Finset.range m, w ^ (k + 1) • iteratedDeriv k ψ 0 := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_smul]
      rw [add_comm _ (c 0)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hd_deriv k]
      dsimp [d, w, uθ]
      rw [smul_smul, mul_pow]
      congr 1
      rw [mul_right_comm, ← mul_pow, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        one_pow, one_mul]
    have hibp_m := hibp (m + 1) w hw0 (hL'R.trans hw_re)
    rw [Finset.sum_range_succ] at hibp_m
    have hdiff_eq : (c 0 + laplaceTransformDir θ φ z) -
        ∑ k ∈ Finset.range (m + 1), z ^ k • c k =
        w ^ (m + 1) • iteratedDeriv m ψ 0 +
          w ^ (m + 1) • ∫ t in Ioi (0 : ℝ),
            Complex.exp (-((t : ℂ) / w)) • iteratedDeriv (m + 1) ψ (t : ℂ) := by
      rw [hsum_split, hlap_eq, hibp_m]; abel
    rw [hdiff_eq]
    have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hterm1 : ‖w ^ (m + 1) • iteratedDeriv m ψ 0‖ ≤
        (M₀ * Real.exp (L' * r) * r) * M_g ^ (m + 1) *
          ((m + 1).factorial : ℝ) * ‖z‖ ^ (m + 1) := by
      rw [norm_smul, norm_pow, hw_norm]
      have h0_bd := hψ_deriv_bd m 0 le_rfl
      simp only [Complex.ofReal_zero, mul_zero, Real.exp_zero, mul_one] at h0_bd
      calc ‖z‖ ^ (m + 1) * ‖iteratedDeriv m ψ 0‖
          ≤ ‖z‖ ^ (m + 1) * ((m.factorial : ℝ) * M₀ * Real.exp (L' * r) / r ^ m) :=
            mul_le_mul_of_nonneg_left h0_bd (by positivity)
        _ ≤ ‖z‖ ^ (m + 1) * (((m + 1).factorial : ℝ) * M₀ * Real.exp (L' * r) / r ^ m) := by
            gcongr
        _ = (M₀ * Real.exp (L' * r) * r) * M_g ^ (m + 1) *
              ((m + 1).factorial : ℝ) * ‖z‖ ^ (m + 1) := by
            dsimp [M_g]; rw [one_div, inv_pow, pow_succ r]; field_simp [hr.ne']
    have hterm2 : ‖w ^ (m + 1) • ∫ t in Ioi (0 : ℝ),
        Complex.exp (-((t : ℂ) / w)) • iteratedDeriv (m + 1) ψ (t : ℂ)‖ ≤
        (M₀ * Real.exp (L' * r) / δ_rate) * M_g ^ (m + 1) *
          ((m + 1).factorial : ℝ) * ‖z‖ ^ (m + 1) := by
      rw [norm_smul, norm_pow, hw_norm]
      calc ‖z‖ ^ (m + 1) *
              ‖∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) / w)) •
                iteratedDeriv (m + 1) ψ (t : ℂ)‖
          ≤ ‖z‖ ^ (m + 1) *
              ((((m + 1).factorial : ℝ) * M₀ * Real.exp (L' * r) / r ^ (m + 1)) / δ_rate) :=
            mul_le_mul_of_nonneg_left (hrem_int_bd (m + 1)) (by positivity)
        _ = (M₀ * Real.exp (L' * r) / δ_rate) * M_g ^ (m + 1) *
              ((m + 1).factorial : ℝ) * ‖z‖ ^ (m + 1) := by
            dsimp [M_g]; rw [one_div, inv_pow]; field_simp [hr.ne', hδ_rate.ne']
    calc ‖w ^ (m + 1) • iteratedDeriv m ψ 0 +
            w ^ (m + 1) • ∫ t in Ioi (0 : ℝ),
              Complex.exp (-((t : ℂ) / w)) • iteratedDeriv (m + 1) ψ (t : ℂ)‖
        ≤ ‖w ^ (m + 1) • iteratedDeriv m ψ 0‖ +
            ‖w ^ (m + 1) • ∫ t in Ioi (0 : ℝ),
              Complex.exp (-((t : ℂ) / w)) • iteratedDeriv (m + 1) ψ (t : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (M₀ * Real.exp (L' * r) * r + M₀ * Real.exp (L' * r) / δ_rate) *
            M_g ^ (m + 1) * ((m + 1).factorial : ℝ) * ‖z‖ ^ (m + 1) := by
          linarith [hterm1, hterm2]
      _ ≤ C_g * M_g ^ (m + 1) * ((m + 1).factorial : ℝ) * ‖z‖ ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
          dsimp [C_g]; rw [add_div]
          linarith [norm_nonneg (c 0), div_pos one_pos hδ_rate]

/-- Specialization of `hasUniformGevrey1On_add_laplaceTransformDir` to angle $\theta = 0$ on
`laplaceHalfPlane R⁻¹` ($R > 0$). -/
theorem hasUniformGevrey1On_add_laplaceTransformDir_laplaceHalfPlane {ε M₀ L R : ℝ}
    {φ : ℂ → E} {c : ℕ → E} (hε : 0 < ε) (hR : 0 < R) (hLR : L < 1 / R)
    (hφ_diff : DifferentiableOn ℂ φ (rayTube 0 ε))
    (hφ_exp : ∀ ξ ∈ rayTube 0 ε, ‖φ ξ‖ ≤ M₀ * Real.exp (L * ‖ξ‖))
    (hφ_sum : ∀ ξ ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1)) (φ ξ)) :
    HasUniformGevrey1On (laplaceHalfPlane R⁻¹)
      (fun z ↦ c 0 + laplaceTransformDir 0 φ z) c := by
  have hdisc : borelDisc 0 R = laplaceHalfPlane R⁻¹ := by
    rw [borelDisc_zero_eq_laplaceHalfPlane, one_div]
  rw [← hdisc]
  exact hasUniformGevrey1On_add_laplaceTransformDir hε hR hLR hφ_diff hφ_exp hφ_sum

end LaplaceToGevrey

section ScalarBorelLaplace

/-- For a complex-valued function $\varphi : \mathbb{C} \to \mathbb{C}$ and $z \ne 0$,
`laplaceTransformDir 0 φ z = z * borelLaplaceSumℂ φ z`. -/
lemma laplaceTransformDir_zero_eq_mul_borelLaplaceSumℂ (φ : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    laplaceTransformDir 0 φ z = z * borelLaplaceSumℂ φ z := by
  rw [laplaceTransformDir_zero, borelLaplaceSumℂ_apply]
  simp only [smul_eq_mul]
  rw [mul_inv_cancel_left₀ hz]

/-- Integration-by-parts decomposition for `borelLaplaceSumℂ` on `borelDisc 0 R`:
`borelLaplaceSumℂ B z = B 0 + laplaceTransformDir 0 (deriv B) z`. -/
theorem borelLaplaceSumℂ_eq_add_laplaceTransformDir_zero_deriv {R ε M M' L : ℝ}
    (hε : 0 < ε) (hLR : L ≤ 1 / R) {B : ℂ → ℂ} (hB_diff : DifferentiableOn ℂ B (rayTube 0 ε))
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ‖B (t : ℂ)‖ ≤ M * Real.exp (L * t))
    (hB'_exp : ∀ t : ℝ, 0 ≤ t → ‖deriv B (t : ℂ)‖ ≤ M' * Real.exp (L * t))
    {z : ℂ} (hz : z ∈ borelDisc 0 R) :
    borelLaplaceSumℂ B z = B 0 + laplaceTransformDir 0 (deriv B) z := by
  have hibp := laplaceTransformDir_deriv (θ := 0) hε hLR hB_diff
    (by simpa using hB_exp) (by simpa using hB'_exp) hz
  have hz0 : z ≠ 0 := (mem_borelDisc_iff.mp hz).1
  rw [smul_eq_mul, laplaceTransformDir_zero_eq_mul_borelLaplaceSumℂ B hz0,
    inv_mul_cancel_left₀ hz0] at hibp
  linear_combination -hibp

/-- **Nevanlinna--Sokal Converse (`borelLaplaceSumℂ` form)**: if $B : \mathbb{C} \to \mathbb{C}$
is holomorphic on `rayTube 0 ε` ($\varepsilon > 0$) and satisfies $\|B(\xi)\| \le M_0 e^{L \|\xi\|}$
with $L < 1 / R$ ($R > 0$), then `borelLaplaceSumℂ B` is holomorphic on `laplaceHalfPlane R⁻¹` and
admits $\sum_{k=0}^\infty B^{(k)}(0) z^k$ as a uniform Gevrey-$1$ asymptotic expansion there. -/
theorem hasUniformGevrey1On_borelLaplaceSumℂ_of_rayTube {ε M₀ L R : ℝ} {B : ℂ → ℂ}
    (hε : 0 < ε) (hR : 0 < R) (hLR : L < 1 / R)
    (hB_diff : DifferentiableOn ℂ B (rayTube 0 ε))
    (hB_exp : ∀ ξ ∈ rayTube 0 ε, ‖B ξ‖ ≤ M₀ * Real.exp (L * ‖ξ‖)) :
    DifferentiableOn ℂ (borelLaplaceSumℂ B) (laplaceHalfPlane R⁻¹) ∧
      HasUniformGevrey1On (laplaceHalfPlane R⁻¹) (borelLaplaceSumℂ B)
        (fun k ↦ iteratedDeriv k B 0) := by
  let L' : ℝ := max L 0
  have hL' : 0 ≤ L' := le_max_right _ _
  have hL'R : L' < 1 / R := max_lt hLR (one_div_pos.mpr hR)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (by simpa using hB_exp 0 (zero_mem_rayTube hε))
  have hB_exp' : ∀ ξ ∈ rayTube 0 ε, ‖B ξ‖ ≤ M₀ * Real.exp (L' * ‖ξ‖) := fun ξ hξ ↦
    (hB_exp ξ hξ).trans <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hM₀_nn
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hsub_tube : rayTube 0 r ⊆ rayTube 0 ε := rayTube_mono (by dsimp [r]; linarith)
  have hdB_diff : DifferentiableOn ℂ (deriv B) (rayTube 0 r) := by
    have hd1 := differentiableOn_iteratedDeriv_open (isOpen_rayTube 0 r) (hB_diff.mono hsub_tube) 1
    simpa [iteratedDeriv_one] using hd1
  have hdB_exp : ∀ ξ ∈ rayTube 0 r,
      ‖deriv B ξ‖ ≤ (M₀ * Real.exp (L' * r) / r) * Real.exp (L' * ‖ξ‖) := by
    intro ξ hξ
    have hcb : Metric.closedBall ξ r ⊆ rayTube 0 ε := by
      have hsub := closedBall_subset_rayTube_of_mem (ε := ε) hξ
      rwa [show ε - r = r by dsimp [r]; ring] at hsub
    have hsp : ∀ w ∈ Metric.sphere ξ r, ‖B w‖ ≤ M₀ * Real.exp (L' * (‖ξ‖ + r)) := by
      intro w hw
      have hwnorm : ‖w‖ ≤ ‖ξ‖ + r := by
        have h1 : ‖w - ξ‖ = r := by simpa [dist_eq_norm] using hw
        calc ‖w‖ = ‖ξ + (w - ξ)‖ := by abel_nf
          _ ≤ ‖ξ‖ + ‖w - ξ‖ := norm_add_le _ _
          _ = ‖ξ‖ + r := by rw [h1]
      exact (hB_exp' w (hcb (Metric.sphere_subset_closedBall hw))).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwnorm hL')) hM₀_nn)
    have hbd := norm_iteratedDeriv_le_of_closedBall hr (hB_diff.mono hcb) hsp 1
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hbd
    exact hbd.trans_eq (by rw [mul_add, Real.exp_add]; ring)
  have hdB_sum : ∀ ξ ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℂ)) • iteratedDeriv (k + 1) B 0)
        (deriv B ξ) := by
    intro ξ hξ
    have hξr : ‖ξ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    let s : ℝ := (‖ξ‖ + r) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith [norm_nonneg ξ]
    have hs_lt : s < r := by dsimp [s]; linarith
    let r₀ : NNReal := ⟨s, hs_pos.le⟩
    have hcb : Metric.closedBall (0 : ℂ) (r₀ : ℝ) ⊆ rayTube 0 r :=
      (Metric.closedBall_subset_ball hs_lt).trans (ball_subset_rayTube 0 r)
    have hp := (hdB_diff.mono hcb).hasFPowerSeriesOnBall (by exact_mod_cast hs_pos : 0 < r₀)
    have hmem : ξ ∈ Metric.eball (0 : ℂ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp [r₀, s]; linarith)
    have hsum := hp.hasSum hmem
    rw [zero_add] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    have hfac := hp.factorial_smul (y := ξ) k
    rw [nsmul_eq_mul] at hfac
    have hmult : iteratedFDeriv ℂ k (deriv B) 0 (fun _ ↦ ξ) =
        ξ ^ k * iteratedDeriv k (deriv B) 0 := by
      have h1 : (fun _ : Fin k ↦ ξ) = fun _ : Fin k ↦ ξ • (1 : ℂ) := by
        ext i; simp
      rw [h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul]
    have hfac0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hcoeff : cauchyPowerSeries (deriv B) 0 r₀ k (fun _ ↦ ξ) =
        (ξ ^ k / (k.factorial : ℂ)) * iteratedDeriv k (deriv B) 0 := by
      calc cauchyPowerSeries (deriv B) 0 r₀ k (fun _ ↦ ξ)
          = ((k.factorial : ℂ)⁻¹ * (k.factorial : ℂ)) *
              cauchyPowerSeries (deriv B) 0 r₀ k (fun _ ↦ ξ) := by
            rw [inv_mul_cancel₀ hfac0, one_mul]
        _ = (k.factorial : ℂ)⁻¹ * (ξ ^ k * iteratedDeriv k (deriv B) 0) := by
            rw [mul_assoc, hfac, hmult]
        _ = (ξ ^ k / (k.factorial : ℂ)) * iteratedDeriv k (deriv B) 0 := by ring
    rw [hcoeff, smul_eq_mul]
    congr 1
    rw [← iteratedDeriv_succ', iteratedDeriv_succ]
  have hB_ray : ∀ t : ℝ, 0 ≤ t → ‖B (t : ℂ)‖ ≤ M₀ * Real.exp (L' * t) := fun t ht ↦ by
    have h1 := hB_exp' (t : ℂ) (by simpa using ray_mem_rayTube (θ := 0) hε ht)
    simpa [Complex.norm_real, Real.norm_of_nonneg ht] using h1
  have hdB_ray : ∀ t : ℝ, 0 ≤ t →
      ‖deriv B (t : ℂ)‖ ≤ (M₀ * Real.exp (L' * r) / r) * Real.exp (L' * t) := fun t ht ↦ by
    have h1 := hdB_exp (t : ℂ) (by simpa using ray_mem_rayTube (θ := 0) hr ht)
    simpa [Complex.norm_real, Real.norm_of_nonneg ht] using h1
  have heq_on : EqOn (borelLaplaceSumℂ B) (fun z ↦ B 0 + laplaceTransformDir 0 (deriv B) z)
      (borelDisc 0 R) := fun z hz ↦
    borelLaplaceSumℂ_eq_add_laplaceTransformDir_zero_deriv hr hL'R.le
      (hB_diff.mono hsub_tube) hB_ray hdB_ray hz
  have hdisc : borelDisc 0 R = laplaceHalfPlane R⁻¹ := by
    rw [borelDisc_zero_eq_laplaceHalfPlane, one_div]
  have hdiff_lap : DifferentiableOn ℂ (fun z ↦ B 0 + laplaceTransformDir 0 (deriv B) z)
      (borelDisc 0 R) := by
    refine (differentiableOn_const (B 0)).add ?_
    have hcont : ContinuousOn (fun t : ℝ ↦ deriv B (t : ℂ)) (Ioi 0) :=
      hdB_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        simpa using ray_mem_rayTube (θ := 0) hr ht.le
    have hdB_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ deriv B ((t : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)))
        (volume.restrict (Ioi 0)) := by
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    exact differentiableOn_laplaceTransformDir hdB_meas
      (fun t ht ↦ by simpa using hdB_ray t ht) hL'R.le
  let c : ℕ → ℂ := fun k ↦ iteratedDeriv k B 0
  have hc0 : c 0 = B 0 := by simp [c]
  have hgev := hasUniformGevrey1On_add_laplaceTransformDir (c := c) hr hR hL'R hdB_diff
    hdB_exp hdB_sum
  refine ⟨?_, ?_⟩
  · rw [← hdisc]
    exact hdiff_lap.congr (fun _ hz ↦ heq_on hz)
  · rw [← hdisc]
    rcases hasUniformGevrey1On_iff.mp hgev with ⟨C, hC, M, hM, hbd⟩
    refine hasUniformGevrey1On_iff.mpr ⟨C, hC, M, hM, fun n z hz ↦ ?_⟩
    have hbd' := hbd n z hz
    have h_eq : borelLaplaceSumℂ B z = B 0 + laplaceTransformDir 0 (deriv B) z := heq_on hz
    rw [hc0] at hbd'
    rwa [← h_eq] at hbd'

end ScalarBorelLaplace

/-! ### Euler Non-Vacuity Witness -/

section EulerWitness

/-- **Euler non-vacuity witness**: on every Borel disc `borelDisc 0 R` ($R > 0$), the directional
Laplace transform $z \mapsto \mathcal{L}_0[(1 + \xi)^{-1}](z)$ admits Euler's shifted alternating
factorial series $\sum_{n=1}^\infty (-1)^{n-1} (n - 1)!\,z^n$ as a uniform Gevrey-$1$ asymptotic
expansion. -/
theorem hasUniformGevrey1On_euler_borelDisc {R : ℝ} (hR : 0 < R) :
    HasUniformGevrey1On (borelDisc 0 R)
      (fun z ↦ laplaceTransformDir 0 (fun ξ : ℂ ↦ (1 + ξ)⁻¹) z)
      (fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ)) := by
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ)
  have hre_gt : ∀ ξ ∈ rayTube 0 (1 / 2), (1 / 2 : ℝ) < (1 + ξ).re := by
    intro ξ hξ
    rw [mem_rayTube_iff] at hξ
    obtain ⟨t, ht, hlt⟩ := hξ
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hlt
    have habs : |ξ.re - t| < 1 / 2 := by
      simpa using (Complex.abs_re_le_norm (ξ - (t : ℂ))).trans_lt hlt
    have hre : -(1 / 2 : ℝ) < ξ.re - t := (abs_lt.mp habs).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hφ_diff : DifferentiableOn ℂ (fun ξ : ℂ ↦ (1 + ξ)⁻¹) (rayTube 0 (1 / 2)) := by
    refine ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).inv fun ξ hξ h0 ↦ ?_
    have hgt := hre_gt ξ hξ
    have h0' : 1 + ξ = 0 := h0
    rw [h0', Complex.zero_re] at hgt
    linarith
  have hφ_exp : ∀ ξ ∈ rayTube 0 (1 / 2),
      ‖(1 + ξ)⁻¹‖ ≤ 2 * Real.exp (0 * ‖ξ‖) := by
    intro ξ hξ
    have hnorm : (1 / 2 : ℝ) ≤ ‖1 + ξ‖ := (hre_gt ξ hξ).le.trans (Complex.re_le_norm _)
    rw [zero_mul, Real.exp_zero, mul_one, norm_inv]
    calc ‖1 + ξ‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hnorm
      _ = 2 := by norm_num
  have hφ_sum : ∀ ξ ∈ Metric.ball (0 : ℂ) (1 / 2),
      HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1)) ((1 + ξ)⁻¹) := by
    intro ξ hξ
    have hξ_norm : ‖-ξ‖ < 1 := by
      rw [norm_neg]
      have h1 : ‖ξ‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      linarith
    have hgeom : HasSum (fun n : ℕ ↦ (-ξ) ^ n) ((1 + ξ)⁻¹) := by
      have hs := summable_geometric_of_norm_lt_one hξ_norm
      simpa [tsum_geometric_of_norm_lt_one hξ_norm, sub_neg_eq_add] using hs.hasSum
    refine hgeom.congr_fun fun n ↦ ?_
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, smul_eq_mul]
    calc (ξ ^ n / (n.factorial : ℂ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ))
        = (ξ ^ n * (-1 : ℂ) ^ n) * ((n.factorial : ℂ) / (n.factorial : ℂ)) := by ring
      _ = (-ξ) ^ n := by rw [div_self hfac, mul_one, ← mul_pow, mul_neg_one]
  have hres := hasUniformGevrey1On_add_laplaceTransformDir (θ := 0) (ε := 1 / 2) (M₀ := 2)
    (L := 0) (by norm_num) hR (one_div_pos.mpr hR) hφ_diff hφ_exp hφ_sum
  simpa [c] using hres

/-- **Euler `borelLaplaceSumℂ` witness**: on every reciprocal half-plane `laplaceHalfPlane R⁻¹`
($R > 0$), `borelLaplaceSumℂ (fun ξ ↦ (1 + ξ)⁻¹)` is holomorphic and admits Euler's alternating
factorial series $\sum_{n=0}^\infty (-1)^n n!\,z^n$ as a uniform Gevrey-$1$ asymptotic
expansion. -/
theorem hasUniformGevrey1On_euler_borelLaplaceSumℂ {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (borelLaplaceSumℂ (fun ξ : ℂ ↦ (1 + ξ)⁻¹)) (laplaceHalfPlane R⁻¹) ∧
      HasUniformGevrey1On (laplaceHalfPlane R⁻¹)
        (borelLaplaceSumℂ (fun ξ : ℂ ↦ (1 + ξ)⁻¹))
        (fun n : ℕ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ)) := by
  have hre_gt : ∀ ξ ∈ rayTube 0 (1 / 2), (1 / 2 : ℝ) < (1 + ξ).re := by
    intro ξ hξ
    rw [mem_rayTube_iff] at hξ
    obtain ⟨t, _, hlt⟩ := hξ
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hlt
    have habs : |ξ.re - t| < 1 / 2 := by
      simpa using (Complex.abs_re_le_norm (ξ - (t : ℂ))).trans_lt hlt
    have hre : -(1 / 2 : ℝ) < ξ.re - t := (abs_lt.mp habs).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hB_diff : DifferentiableOn ℂ (fun ξ : ℂ ↦ (1 + ξ)⁻¹) (rayTube 0 (1 / 2)) := by
    refine ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).inv fun ξ hξ h0 ↦ ?_
    have hgt := hre_gt ξ hξ
    have h0' : 1 + ξ = 0 := h0
    rw [h0', Complex.zero_re] at hgt
    linarith
  have hB_exp : ∀ ξ ∈ rayTube 0 (1 / 2), ‖(1 + ξ)⁻¹‖ ≤ 2 * Real.exp (0 * ‖ξ‖) := by
    intro ξ hξ
    have hnorm : (1 / 2 : ℝ) ≤ ‖1 + ξ‖ := (hre_gt ξ hξ).le.trans (Complex.re_le_norm _)
    rw [zero_mul, Real.exp_zero, mul_one, norm_inv]
    calc ‖1 + ξ‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hnorm
      _ = 2 := by norm_num
  have hB_sum : ∀ ξ ∈ Metric.ball (0 : ℂ) (1 / 2),
      HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • ((-1 : ℂ) ^ n * (n.factorial : ℂ)))
        ((1 + ξ)⁻¹) := by
    intro ξ hξ
    have hξ_norm : ‖-ξ‖ < 1 := by
      rw [norm_neg]
      have h1 : ‖ξ‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      linarith
    have hgeom : HasSum (fun n : ℕ ↦ (-ξ) ^ n) ((1 + ξ)⁻¹) := by
      have hs := summable_geometric_of_norm_lt_one hξ_norm
      simpa [tsum_geometric_of_norm_lt_one hξ_norm, sub_neg_eq_add] using hs.hasSum
    refine hgeom.congr_fun fun n ↦ ?_
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [smul_eq_mul]
    calc (ξ ^ n / (n.factorial : ℂ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ))
        = (ξ ^ n * (-1 : ℂ) ^ n) * ((n.factorial : ℂ) / (n.factorial : ℂ)) := by ring
      _ = (-ξ) ^ n := by rw [div_self hfac, mul_one, ← mul_pow, mul_neg_one]
  have hderiv_eq : (fun k : ℕ ↦ iteratedDeriv k (fun ξ : ℂ ↦ (1 + ξ)⁻¹) 0) =
      fun k : ℕ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
    ext k
    exact iteratedDeriv_eq_of_hasSum_ball (by norm_num) hB_sum k
  simpa [hderiv_eq] using hasUniformGevrey1On_borelLaplaceSumℂ_of_rayTube
    (ε := 1 / 2) (M₀ := 2) (L := 0) (by norm_num) hR (one_div_pos.mpr hR) hB_diff hB_exp

/-- **Boundary Sharpness Witness**: at the circle-of-convergence boundary point $\xi = 1$, the
formal Borel series $\sum_{n=0}^\infty \frac{1^n}{n!} (-1)^n n! = \sum_{n=0}^\infty (-1)^n$ of
Euler's alternating factorial series is not summable. -/
theorem not_summable_euler_borelTransform_one :
    ¬ Summable (fun n : ℕ ↦
      ((1 : ℂ) ^ n / (n.factorial : ℂ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ))) := by
  intro hs
  have h1 : (fun n : ℕ ↦
      ((1 : ℂ) ^ n / (n.factorial : ℂ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ))) =
      fun n : ℕ ↦ (-1 : ℂ) ^ n := by
    ext n
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [one_pow, one_div, mul_comm ((-1 : ℂ) ^ n), ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [h1] at hs
  have ht := hs.tendsto_atTop_zero
  have hnorm : Tendsto (fun n : ℕ ↦ ‖(-1 : ℂ) ^ n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using ht.norm
  have hconst : (fun n : ℕ ↦ ‖(-1 : ℂ) ^ n‖) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n; simp [norm_pow]
  rw [hconst, tendsto_const_nhds_iff] at hnorm
  norm_num at hnorm

end EulerWitness

end Asymptotics
