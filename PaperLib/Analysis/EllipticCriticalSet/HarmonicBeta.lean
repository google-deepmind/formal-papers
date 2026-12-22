module

public import PaperLib.Analysis.EllipticCriticalSet.HarmonicPinching
public import PaperLib.Analysis.EllipticCriticalSet.HarmonicRigidity
public import PaperLib.Analysis.EllipticCriticalSet.JonesBeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import all PaperLib.Analysis.EllipticCriticalSet.JonesBeta

/-!
# Harmonic Compactness and Quantitative Jones `β²_{d-2}` Bounds

This module establishes interior regularity, $C^1$-sequential compactness, uniform $L^2$ lower
bounds for $d - 1$ orthonormal affine linear ODEs, and the quantitative Jones $\beta^2_{d-2}$
bound for normalized harmonic functions on balls in $\mathbb{R}^d$:

1. **Interior regularity and sequential compactness**: `exists_harmonic_C0_C1_C2_bound` and
   `exists_harmonic_subseq_tendstoUniformlyOn`.
2. **Uniform ODE lower bound**: `exists_harmonic_ode_lower_bound`.
3. **Quantitative Jones $\beta^2_{d-2}$ estimate**: `exists_harmonic_jonesBetaSq_le`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace TauCeti
open scoped ContDiff Gradient Laplacian RealInnerProductSpace BigOperators

section SharedCompactnessHelpers

private lemma planeEnergy_def {d k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) :
    planeEnergy k x r J z s p w =
      s⁻¹ ^ (k + 2) * ∑ i ∈ J,
        (ball z s).indicator (fun _ ↦ r i ^ k * ‖normalProjCLM w (x i - p)‖ ^ 2) (x i) := by
  rfl

private lemma norm_grad_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← (toDual ℝ E).norm_map (∇ f x), toDual_gradient]

private lemma gradient_sub_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (f - g) x = ∇ f x - ∇ g x := by
  apply (toDual ℝ E).injective
  rw [map_sub, toDual_gradient, toDual_gradient, toDual_gradient]
  exact fderiv_sub hf hg

private lemma integral_norm_le_sqrt_mul_sqrt_integral_sq {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_meas : MeasurableSet s) (hs_fin : volume s ≠ ⊤)
    (hf_int : IntegrableOn f s volume) (hf2_int : IntegrableOn (fun y ↦ (f y) ^ 2) s volume) :
    ∫ y in s, ‖f y‖ ≤ Real.sqrt (volume.real s) * Real.sqrt (∫ y in s, (f y) ^ 2) := by
  have hV_nn : 0 ≤ volume.real s := ENNReal.toReal_nonneg
  have hI_nn : 0 ≤ ∫ y in s, (f y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hAM : ∀ t : ℝ, 0 < t → ∫ y in s, ‖f y‖ ≤
      (t / 2) * (∫ y in s, (f y) ^ 2) + (1 / (2 * t)) * volume.real s := by
    intro t ht
    have hpt : ∀ y ∈ s, ‖f y‖ ≤ (t / 2) * (f y) ^ 2 + 1 / (2 * t) := fun y _ ↦ by
      rw [Real.norm_eq_abs]
      have hmul : 2 * t * |f y| ≤ t ^ 2 * (f y) ^ 2 + 1 := by
        nlinarith only [sq_nonneg (t * |f y| - 1), sq_abs (f y)]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * t)
      have h1 : 2 * t * |f y| / (2 * t) = |f y| := by field_simp [ht.ne']
      have h2 : (t ^ 2 * (f y) ^ 2 + 1) / (2 * t) = (t / 2) * (f y) ^ 2 + 1 / (2 * t) := by
        field_simp [ht.ne']
      linarith only [hdiv, h1, h2]
    have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 / (2 * t) : ℝ)) s volume :=
      integrableOn_const hs_fin
    have hle := setIntegral_mono_on hf_int.norm ((hf2_int.const_mul (t / 2)).add hc) hs_meas hpt
    simp only [Pi.add_apply] at hle
    rwa [integral_add (hf2_int.const_mul (t / 2)) hc, integral_const_mul, setIntegral_const,
      smul_eq_mul, mul_comm (volume.real s)] at hle
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · rw [← hI0, Real.sqrt_zero, mul_zero]
    by_contra hlt
    push Not at hlt
    set N := ∫ y in s, ‖f y‖
    set t := volume.real s / N + 1
    have ht_pos : 0 < t := by positivity
    have h1 := hAM t ht_pos
    rw [← hI0, mul_zero, zero_add] at h1
    have h2 : 2 * t * N ≤ volume.real s := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * t)
      have hcancel : 2 * t * (1 / (2 * t) * volume.real s) = volume.real s := by
        field_simp [ht_pos.ne']
      linarith only [this, hcancel]
    have htN : t * N = volume.real s + N := by dsimp only [t]; field_simp [hlt.ne']
    nlinarith only [h2, htN, hlt, hV_nn]
  · rcases hV_nn.eq_or_lt with hV0 | hV_pos
    · rw [← hV0, Real.sqrt_zero, zero_mul]
      have hmeas0 : volume s = 0 :=
        ((ENNReal.toReal_eq_zero_iff (volume s)).mp hV0.symm).resolve_right hs_fin
      simp [Measure.restrict_eq_zero.mpr hmeas0]
    · let t := Real.sqrt (volume.real s) / Real.sqrt (∫ y in s, (f y) ^ 2)
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hV_pos) (Real.sqrt_pos.mpr hI_pos)
      have h1 := hAM t ht_pos
      have hrhs : (t / 2) * (∫ y in s, (f y) ^ 2) + (1 / (2 * t)) * volume.real s =
          Real.sqrt (volume.real s) * Real.sqrt (∫ y in s, (f y) ^ 2) := by
        dsimp only [t]
        have hsV : Real.sqrt (volume.real s) ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
        have hsI : Real.sqrt (∫ y in s, (f y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
        field_simp [hsV, hsI]
        nlinarith only [Real.sq_sqrt hV_nn, Real.sq_sqrt hI_nn]
      linarith only [h1, hrhs]

private lemma tendstoUniformlyOn_subseq {X Y : Type*} [UniformSpace Y] {K : Set X}
    {F : ℕ → X → Y} {f : X → Y} {φ : ℕ → ℕ}
    (h : TendstoUniformlyOn F f atTop K) (hφ : StrictMono φ) :
    TendstoUniformlyOn (fun m ↦ F (φ m)) f atTop K := fun u hu ↦
  hφ.tendsto_atTop.eventually (h u hu)

private lemma tendstoUniformlyOn_prodMk {X Y₁ Y₂ : Type*} [UniformSpace Y₁]
    [UniformSpace Y₂] {K : Set X} {F₁ : ℕ → X → Y₁} {f₁ : X → Y₁}
    {F₂ : ℕ → X → Y₂} {f₂ : X → Y₂}
    (h₁ : TendstoUniformlyOn F₁ f₁ atTop K) (h₂ : TendstoUniformlyOn F₂ f₂ atTop K) :
    TendstoUniformlyOn (fun m x ↦ (F₁ m x, F₂ m x)) (fun x ↦ (f₁ x, f₂ x)) atTop K :=
  fun u hu ↦ (tendsto_id.prodMk tendsto_id).eventually ((h₁.prodMk h₂) u hu)

/-- Evaluation along a convergent sequence inside `K` converges when `F m → f` uniformly on `K`
and `f` is continuous on `K`. -/
theorem tendsto_eval_of_tendstoUniformlyOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} {F : ℕ → X → Y} {f : X → Y} {x : ℕ → X} {x₀ : X}
    (hunif : TendstoUniformlyOn F f atTop K) (hf : ContinuousOn f K)
    (hxK : ∀ m, x m ∈ K) (hx₀K : x₀ ∈ K) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun m ↦ F m (x m)) atTop (𝓝 (f x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
  have hcont : Tendsto (fun m ↦ f (x m)) atTop (𝓝 (f x₀)) :=
    (hf x₀ hx₀K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx (Eventually.of_forall hxK))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hcont (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun m hm ↦ (dist_triangle _ (f (x m)) _).trans_lt ?_⟩
  have h1 : dist (F m (x m)) (f (x m)) < ε / 2 := by
    rw [dist_comm]; exact hN₁ m (le_of_max_le_left hm) (x m) (hxK m)
  linarith only [h1, hN₂ m (le_of_max_le_right hm)]

/-- Post-composition with a continuous map preserves uniform convergence on a compact domain into
a finite-dimensional real normed space. -/
theorem tendstoUniformlyOn_comp_continuous {X Y Z : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MetricSpace Z]
    {K : Set X} (hK : IsCompact K) {F : ℕ → X → Y} {f : X → Y}
    (hF : TendstoUniformlyOn F f atTop K) (hf : ContinuousOn f K)
    {g : Y → Z} (hg : Continuous g) :
    TendstoUniformlyOn (fun m x ↦ g (F m x)) (fun x ↦ g (f x)) atTop K := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ K, ‖f x‖ ≤ R := by
    by_cases hne : K.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hf.norm
      exact ⟨‖f x₀‖, fun x hx ↦ hx₀ hx⟩
    · exact ⟨0, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  have hF_in : ∀ᶠ m in atTop, ∀ x ∈ K, F m x ∈ closedBall (0 : Y) (R + 1) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF 1 zero_lt_one] with m hm x hx
    rw [mem_closedBall_zero_iff]
    have h1 : ‖F m x - f x‖ < 1 := by
      have := hm x hx; rwa [dist_comm, dist_eq_norm] at this
    have htri : ‖F m x‖ ≤ ‖F m x - f x‖ + ‖f x‖ := by
      have : F m x = (F m x - f x) + f x := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith only [htri, h1, hR x hx]
  have hf_in : ∀ x ∈ K, f x ∈ closedBall (0 : Y) (R + 1) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]; linarith only [hR x hx]
  exact ((isCompact_closedBall (0 : Y) (R + 1)).uniformContinuousOn_of_continuous
    hg.continuousOn).comp_tendstoUniformlyOn_eventually hF_in hf_in hF

/-- Uniform convergence on `K ⊇ s` with `volume s < ∞` implies convergence of the set integrals
over `s`. -/
theorem tendsto_setIntegral_of_tendstoUniformlyOn {d : ℕ}
    {s K : Set (EuclideanSpace ℝ (Fin d))} {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_meas : MeasurableSet s) (hs_fin : volume s ≠ ⊤) (hsK : s ⊆ K)
    (hF_int : ∀ m, IntegrableOn (F m) s volume) (hf_int : IntegrableOn f s volume)
    (hunif : TendstoUniformlyOn F f atTop K) :
    Tendsto (fun m ↦ ∫ y in s, F m y) atTop (𝓝 (∫ y in s, f y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V := volume.real s
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let δ := ε / (V + 1)
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) δ (by positivity))
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hF_int m) hf_int, ← Real.norm_eq_abs]
  have hpt : ∀ y ∈ s, ‖F m y - f y‖ ≤ δ := fun y hy ↦ by
    have hlt := hN m hm y (hsK hy); rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le
  have hint_le : ∫ y in s, ‖F m y - f y‖ ≤ V * δ := by
    have hle := setIntegral_mono_on (hF_int m |>.sub hf_int).norm
      (integrableOn_const (C := δ) hs_fin) hs_meas hpt
    rwa [setIntegral_const, smul_eq_mul] at hle
  have hmul : V * δ < ε := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith only [hV_nn])]
    nlinarith only [hε, hV_nn]
  exact ((norm_integral_le_integral_norm _).trans hint_le).trans_lt hmul

/-- The normalization conditions $h(0) = 0$ and $\int_{B_4(0)} h^2 = |B_4(0)|$ pass to a uniform
harmonic limit on $\overline{B_5(0)}$. -/
theorem harmonic_limit_zero_and_L2_ball4 {d : ℕ}
    {h_m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_m : ∀ m, HarmonicOnNhd (h_m m) (closedBall 0 6))
    (hh_harm : HarmonicOnNhd h (ball 0 (11 / 2)))
    (hunif_h : TendstoUniformlyOn h_m h atTop (closedBall 0 5))
    (h0_m : ∀ m, h_m m 0 = 0)
    (h4_m : ∀ m, ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h_m m y) ^ 2 =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4)) :
    h 0 = 0 ∧
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) := by
  have hh_cont4 : ContinuousOn h (closedBall 0 4) :=
    (hh_harm.mono (closedBall_subset_ball (by norm_num))).continuousOn
  have hh0 : h 0 = 0 := tendsto_nhds_unique
    (hunif_h.tendsto_at (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 5)))
    (by simpa only [h0_m] using tendsto_const_nhds)
  have hunif_sq := tendstoUniformlyOn_comp_continuous (isCompact_closedBall 0 4)
    (hunif_h.mono (closedBall_subset_closedBall (by norm_num))) hh_cont4 (continuous_pow 2)
  have hint_lim := tendsto_setIntegral_of_tendstoUniformlyOn measurableSet_ball
    measure_ball_lt_top.ne ball_subset_closedBall
    (fun m ↦ ((((hh_m m).mono (closedBall_subset_closedBall (by norm_num))).continuousOn.pow
      2).integrableOn_compact (isCompact_closedBall 0 4)).mono_set ball_subset_closedBall)
    (((hh_cont4.pow 2).integrableOn_compact (isCompact_closedBall 0 4)).mono_set
      ball_subset_closedBall)
    hunif_sq
  exact ⟨hh0, tendsto_nhds_unique hint_lim
    (by simpa only [Pi.pow_apply, h4_m] using tendsto_const_nhds)⟩

/-- A continuous function on an open set `U` whose squared integral over `U` vanishes is
identically zero on `U`. -/
theorem eq_zero_of_setIntegral_sq_eq_zero {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsOpen U) (hg_cont : ContinuousOn g U)
    (hg_int : IntegrableOn (fun y ↦ (g y) ^ 2) U volume)
    (hzero : ∫ y in U, (g y) ^ 2 = 0) :
    ∀ y ∈ U, g y = 0 := by
  intro y hy
  by_contra hne
  have hsq_pos : 0 < (g y) ^ 2 := sq_pos_of_ne_zero hne
  have hnhds : ∀ᶠ z in 𝓝 y, (g y) ^ 2 / 2 < (g z) ^ 2 :=
    ((hg_cont.continuousAt (hU.mem_nhds hy)).pow 2).eventually (isOpen_Ioi.mem_nhds (by
      change (g y) ^ 2 / 2 < (g y) ^ 2; linarith only [hsq_pos]))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hnhds.and (hU.mem_nhds hy))
  have hball_sub : ball y r ⊆ U := fun z hz ↦ (hr_sub (mem_ball.mp hz)).2
  have hmono1 : volume.real (ball y r) * ((g y) ^ 2 / 2) ≤ ∫ z in ball y r, (g z) ^ 2 := by
    have hle := setIntegral_mono_on (integrableOn_const (C := (g y) ^ 2 / 2) measure_ball_lt_top.ne)
      (hg_int.mono_set hball_sub) measurableSet_ball fun z hz ↦ (hr_sub (mem_ball.mp hz)).1.le
    rwa [setIntegral_const, smul_eq_mul] at hle
  have hmono2 : ∫ z in ball y r, (g z) ^ 2 ≤ ∫ z in U, (g z) ^ 2 :=
    setIntegral_mono_set hg_int (ae_of_all _ fun _ ↦ sq_nonneg _) hball_sub.eventuallySubset
  have hvol_pos : 0 < volume.real (ball y r) :=
    ENNReal.toReal_pos (measure_ball_pos volume y hr_pos).ne' measure_ball_lt_top.ne
  have hprod_pos : 0 < volume.real (ball y r) * ((g y) ^ 2 / 2) :=
    mul_pos hvol_pos (half_pos hsq_pos)
  linarith only [hmono1, hmono2, hzero, hprod_pos]

/-- A normalized harmonic function on $B_{11/2}(0)$ with $h(0) = 0$ and
$\int_{B_4(0)} h^2 = |B_4(0)|$ cannot be constant on any nonempty open ball inside $B_{11/2}(0)$. -/
theorem harmonic_not_const_on_ball {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HarmonicOnNhd h (ball 0 (11 / 2))) (h0 : h 0 = 0)
    (hL2 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4))
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2)) :
    ¬ (∀ y ∈ ball c r, h y = h c) := by
  intro hconst
  have hev : h =ᶠ[𝓝 c] fun _ ↦ h c := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact hconst y hy
  have hall : EqOn h (fun _ ↦ h c) (ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2)) :=
    hh.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2)).isPreconnected
      (hsub (mem_ball_self hr)) hev
  have hhc0 : h c = 0 := by
    linarith only [hall (mem_ball_self (by norm_num : (0 : ℝ) < 11 / 2)), h0]
  have hzero : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 = 0 := by
    rw [setIntegral_congr_fun measurableSet_ball fun y hy ↦ by
      rw [hall (ball_subset_ball (by norm_num) hy), hhc0, zero_pow two_ne_zero], integral_zero]
  have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  linarith only [hL2, hzero, hvol_pos]

/-- The Stiefel manifold of orthonormal `m`-frames in $\mathbb{R}^d$ is compact. -/
theorem isCompact_orthonormal_frame_set {d m : ℕ} :
    IsCompact {v : Fin m → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ v} := by
  have hclosed : IsClosed {v : Fin m → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ v} := by
    have heq : {v : Fin m → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ v} =
        (⋂ a : Fin m, {v | ‖v a‖ = 1}) ∩
        (⋂ a : Fin m, ⋂ b : Fin m, ⋂ (_ : a ≠ b), {v | ⟪v a, v b⟫_ℝ = 0}) := by
      ext v; simp [Orthonormal, Pairwise]
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_eq (continuous_apply a).norm continuous_const).inter
      (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply a).inner (continuous_apply b)) continuous_const)
  have hbdd :
      Bornology.IsBounded {v : Fin m → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ v} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a; rw [hv.1 a]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Pigeonhole subsequence extraction: if every index satisfies `P m ∨ Q m`, then some strictly
increasing subsequence satisfies `P` everywhere or `Q` everywhere. -/
theorem exists_subseq_or {P Q : ℕ → Prop} (h : ∀ m, P m ∨ Q m) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P (φ m)) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, Q (φ m)) := by
  by_cases hP : ∃ᶠ m in atTop, P m
  · exact Or.inl (extraction_of_frequently_atTop hP)
  · rw [Filter.not_frequently] at hP
    exact Or.inr (extraction_of_frequently_atTop
      (hP.mono fun m hm ↦ (h m).resolve_left hm).frequently)

/-- Any $(d - 1)$-tuple of points $q_0, \dots, q_{d-2} \in \mathbb{R}^d$ ($d \ge 2$) admits an
orthonormal normal $2$-frame $u$ annihilating every displacement $q_{j+1} - q_0$. -/
theorem exists_normalFrame_of_span {d : ℕ} (hd : 2 ≤ d)
    (q : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    ∃ u : Fin (d - (d - 2)) → EuclideanSpace ℝ (Fin d),
      Orthonormal ℝ u ∧
      ∀ j : Fin (d - 2),
        normalProjCLM u (q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let W : Submodule ℝ E := Submodule.span ℝ
    (Set.range fun j : Fin (d - 2) ↦ q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩)
  have hW_le : Module.finrank ℝ W ≤ d - 2 := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hW_add := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at hW_add
  have hWperp_ge : d - (d - 2) ≤ Module.finrank ℝ Wᗮ := by omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let u : Fin (d - (d - 2)) → E := fun a ↦ (b ⟨a.val, lt_of_lt_of_le a.isLt hWperp_ge⟩ : E)
  have hu_orth : Orthonormal ℝ u := by
    refine ⟨fun a ↦ b.orthonormal.1 ⟨a.val, lt_of_lt_of_le a.isLt hWperp_ge⟩,
      fun a₁ a₂ hne ↦ ?_⟩
    have hne' : (⟨a₁.val, lt_of_lt_of_le a₁.isLt hWperp_ge⟩ : Fin (Module.finrank ℝ Wᗮ)) ≠
        ⟨a₂.val, lt_of_lt_of_le a₂.isLt hWperp_ge⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; exact hne (Fin.ext hv)
    exact b.orthonormal.2 hne'
  refine ⟨u, hu_orth, fun j ↦ ?_⟩
  rw [normalProjCLM_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hmem : q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩ ∈ W :=
    Submodule.subset_span ⟨j, rfl⟩
  have h0 : ⟪u a, q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (b ⟨a.val, lt_of_lt_of_le a.isLt hWperp_ge⟩).property _ hmem
  rw [h0, zero_smul]

/-- The shifted solid-ball oscillation $\mathrm{harmonicSolidOsc}(h_m(y_m + \cdot), r)$ converges
to $\mathrm{harmonicSolidOsc}(h(y + \cdot), r)$ whenever $h_m \to h$ uniformly on
$\overline{B_5(0)}$ and $y_m \to y$ in $\overline{B_1(0)}$ with $r \le 2$. -/
theorem tendsto_harmonicSolidOsc_shift {d : ℕ}
    {h_m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_m : ∀ m, HarmonicOnNhd (h_m m) (closedBall 0 6))
    (hh_harm : HarmonicOnNhd h (ball 0 (11 / 2)))
    (hunif_h : TendstoUniformlyOn h_m h atTop (closedBall 0 5))
    {y_m : ℕ → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin d)}
    (hy_m : ∀ m, y_m m ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
    (hy_lim : Tendsto y_m atTop (𝓝 y)) {r : ℝ} (hr2 : r ≤ 2) :
    Tendsto (fun m ↦ harmonicSolidOsc (fun w ↦ h_m m (y_m m + w)) r)
      atTop (𝓝 (harmonicSolidOsc (fun w ↦ h (y + w)) r)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsub5 : ∀ (z : E), z ∈ closedBall 0 1 → ∀ w ∈ closedBall (0 : E) r,
      z + w ∈ closedBall (0 : E) 5 := fun z hz w hw ↦ by
    rw [mem_closedBall_zero_iff] at hz hw ⊢
    exact (norm_add_le z w).trans (by linarith only [hz, hw, hr2])
  have hh_cont5 : ContinuousOn h (closedBall 0 5) :=
    (hh_harm.mono (closedBall_subset_ball (by norm_num))).continuousOn
  have hunif_shift : TendstoUniformlyOn (fun m w ↦ h_m m (y_m m + w)) (fun w ↦ h (y + w))
      atTop (closedBall 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have huc := (isCompact_closedBall (0 : E) 5).uniformContinuousOn_of_continuous hh_cont5
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_h (ε / 2) (half_pos hε),
      hy_lim.eventually (Metric.ball_mem_nhds y hδ_pos)] with m hm1 hm2 w hw
    have h1 : dist (h (y + w)) (h (y_m m + w)) < ε / 2 :=
      hδ (y + w) (hsub5 y hy w hw) (y_m m + w) (hsub5 (y_m m) (hy_m m) w hw) (by
        rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm, dist_comm]
        exact Metric.mem_ball.mp hm2)
    have h2 : dist (h (y_m m + w)) (h_m m (y_m m + w)) < ε / 2 :=
      hm1 (y_m m + w) (hsub5 (y_m m) (hy_m m) w hw)
    exact (dist_triangle _ _ _).trans_lt (by linarith only [h1, h2])
  have hpt0 : Tendsto (fun m ↦ h_m m (y_m m)) atTop (𝓝 (h y)) :=
    tendsto_eval_of_tendstoUniformlyOn hunif_h hh_cont5
      (fun m ↦ closedBall_subset_closedBall (by norm_num) (hy_m m))
      (closedBall_subset_closedBall (by norm_num) hy) hy_lim
  have hunif_sq : TendstoUniformlyOn
      (fun m w ↦ (h_m m (y_m m + w) - h_m m (y_m m)) ^ 2)
      (fun w ↦ (h (y + w) - h y) ^ 2) atTop (closedBall 0 r) :=
    tendstoUniformlyOn_comp_continuous (isCompact_closedBall 0 r)
      (tendstoUniformlyOn_prodMk hunif_shift (hpt0.tendstoUniformlyOn_const _))
      ((hh_cont5.comp (continuousOn_const.add continuousOn_id)
        (fun w hw ↦ hsub5 y hy w hw)).prodMk continuousOn_const)
      ((continuous_fst.sub continuous_snd).pow 2)
  have hint_m : ∀ m, IntegrableOn (fun w ↦ (h_m m (y_m m + w) - h_m m (y_m m)) ^ 2)
      (ball 0 r) volume := fun m ↦ by
    have hc : ContinuousOn (fun w ↦ (h_m m (y_m m + w) - h_m m (y_m m)) ^ 2) (closedBall 0 r) :=
      ((((hh_m m).mono (closedBall_subset_closedBall (by norm_num))).continuousOn.comp
        (continuousOn_const.add continuousOn_id)
        (fun w hw ↦ hsub5 (y_m m) (hy_m m) w hw)).sub continuousOn_const).pow 2
    exact (hc.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hint_l : IntegrableOn (fun w ↦ (h (y + w) - h y) ^ 2) (ball 0 r) volume := by
    have hc : ContinuousOn (fun w ↦ (h (y + w) - h y) ^ 2) (closedBall 0 r) :=
      ((hh_cont5.comp (continuousOn_const.add continuousOn_id)
        (fun w hw ↦ hsub5 y hy w hw)).sub continuousOn_const).pow 2
    exact (hc.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hint_lim := tendsto_setIntegral_of_tendstoUniformlyOn measurableSet_ball
    measure_ball_lt_top.ne ball_subset_closedBall hint_m hint_l hunif_sq
  have hfinal := hint_lim.const_mul (volume.real (ball (0 : E) r))⁻¹
  change Tendsto (fun m ↦ (volume.real (ball (0 : E) r))⁻¹ *
      ∫ w in ball (0 : E) r, (h_m m (y_m m + w) - h_m m (y_m m + 0)) ^ 2)
    atTop (𝓝 ((volume.real (ball (0 : E) r))⁻¹ *
      ∫ w in ball (0 : E) r, (h (y + w) - h (y + 0)) ^ 2))
  simpa only [add_zero] using hfinal

end SharedCompactnessHelpers

section HarmonicInteriorCompactness

/-- **Uniform interior $C^0, C^1, C^2$ bounds for harmonic functions**: if $r < R$, there exists a
constant $C = C(d, r, R) > 0$ such that every function $h$ harmonic on $\overline{B_R(0)}$ with
$\int_{B_R(0)} h^2 \le M$ satisfies $\|h(x)\|, \|\nabla h(x)\|, \|D(\nabla h)(x)\| \le C \sqrt{M}$
for all $x \in \overline{B_r(0)}$. -/
theorem exists_harmonic_C0_C1_C2_bound {d : ℕ} {r R : ℝ} (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ),
        0 ≤ M →
        HarmonicOnNhd h (closedBall 0 R) →
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R, (h y) ^ 2 ≤ M →
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
          ‖h x‖ ≤ C * Real.sqrt M ∧
          ‖∇ h x‖ ≤ C * Real.sqrt M ∧
          ‖fderiv ℝ (∇ h) x‖ ≤ C * Real.sqrt M := by
  by_cases hr0 : r < 0
  · refine ⟨1, zero_lt_one, fun _ _ _ _ _ x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    exact absurd (norm_nonneg x) (not_le.mpr (hx.trans_lt hr0))
  · push Not at hr0
    let r_mid : ℝ := (r + R) / 2
    have hrmid_gt : r < r_mid := by dsimp only [r_mid]; linarith only [hrR]
    have hrmid_lt : r_mid < R := by dsimp only [r_mid]; linarith only [hrR]
    obtain ⟨C₁, hC₁⟩ :=
      TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
        (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (μ := volume) 0 hrmid_lt
    obtain ⟨C₂, hC₂⟩ :=
      TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
        (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d))
        (μ := volume) 0 hrmid_gt
    let VR : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) R)
    let Vm : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r_mid)
    let C : ℝ := ((C₁ : ℝ) + (C₂ : ℝ) * Vm * (C₁ : ℝ)) * Real.sqrt VR + 1
    have hC_pos : 0 < C := by
      have := C₁.coe_nonneg; have := C₂.coe_nonneg; have : 0 ≤ Vm := ENNReal.toReal_nonneg
      dsimp only [C]; positivity
    refine ⟨C, hC_pos, fun h M hM hh hL2 x hx ↦ ?_⟩
    have hh_intR : IntegrableOn h (ball 0 R) volume :=
      (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall
    have hh2_intR : IntegrableOn (fun y ↦ (h y) ^ 2) (ball 0 R) volume :=
      ((hh.continuousOn.pow 2).integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall
    have hL1_le : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖h y‖ ≤
        Real.sqrt VR * Real.sqrt M :=
      (integral_norm_le_sqrt_mul_sqrt_integral_sq measurableSet_ball
        measure_ball_lt_top.ne hh_intR hh2_intR).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2) (Real.sqrt_nonneg _))
    have hmid_bd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r_mid,
        ‖h y‖ ≤ (C₁ : ℝ) * (Real.sqrt VR * Real.sqrt M) ∧
        ‖∇ h y‖ ≤ (C₁ : ℝ) * (Real.sqrt VR * Real.sqrt M) := fun y hy ↦ by
      obtain ⟨hv, hd⟩ := hC₁ (hh.mono ball_subset_closedBall) hh_intR y hy
      rw [← norm_grad_eq_norm_fderiv] at hd
      exact ⟨hv.trans (mul_le_mul_of_nonneg_left hL1_le C₁.coe_nonneg),
        hd.trans (mul_le_mul_of_nonneg_left hL1_le C₁.coe_nonneg)⟩
    have hgrad_harm : HarmonicOnNhd (∇ h) (ball 0 r_mid) :=
      (hh.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrmid_lt.le))).gradient
    have hgrad_cont : ContinuousOn (∇ h) (closedBall 0 r_mid) :=
      ((hh.mono (closedBall_subset_closedBall hrmid_lt.le)).gradient).continuousOn
    have hgrad_int : IntegrableOn (∇ h) (ball 0 r_mid) volume :=
      (hgrad_cont.integrableOn_compact (isCompact_closedBall 0 r_mid)).mono_set
        ball_subset_closedBall
    have hgrad_L1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) r_mid, ‖∇ h y‖ ≤
        Vm * ((C₁ : ℝ) * (Real.sqrt VR * Real.sqrt M)) := by
      have hle := setIntegral_mono_on hgrad_int.norm
        (integrableOn_const (C := (C₁ : ℝ) * (Real.sqrt VR * Real.sqrt M))
          measure_ball_lt_top.ne)
        measurableSet_ball fun y hy ↦ (hmid_bd y (ball_subset_closedBall hy)).2
      rwa [setIntegral_const, smul_eq_mul] at hle
    have hD2_le : ‖fderiv ℝ (∇ h) x‖ ≤
        (C₂ : ℝ) * Vm * (C₁ : ℝ) * Real.sqrt VR * Real.sqrt M := by
      have h1 := ((hC₂ hgrad_harm hgrad_int x hx).2).trans
        (mul_le_mul_of_nonneg_left hgrad_L1 C₂.coe_nonneg)
      linarith only [h1]
    have hVm : 0 ≤ Vm := ENNReal.toReal_nonneg
    have hC1_nn := C₁.coe_nonneg; have hC2_nn := C₂.coe_nonneg
    have hbound_C : (C₁ : ℝ) * (Real.sqrt VR * Real.sqrt M) ≤ C * Real.sqrt M := by
      have hdiff : C * Real.sqrt M - (C₁ : ℝ) * (Real.sqrt VR * Real.sqrt M) =
          ((C₂ : ℝ) * Vm * (C₁ : ℝ) * Real.sqrt VR + 1) * Real.sqrt M := by
        dsimp only [C]; ring
      have hnn : 0 ≤ ((C₂ : ℝ) * Vm * (C₁ : ℝ) * Real.sqrt VR + 1) * Real.sqrt M := by
        positivity
      linarith only [hdiff, hnn]
    have hbound_C2 :
        (C₂ : ℝ) * Vm * (C₁ : ℝ) * Real.sqrt VR * Real.sqrt M ≤ C * Real.sqrt M := by
      have hdiff : C * Real.sqrt M -
          (C₂ : ℝ) * Vm * (C₁ : ℝ) * Real.sqrt VR * Real.sqrt M =
          ((C₁ : ℝ) * Real.sqrt VR + 1) * Real.sqrt M := by dsimp only [C]; ring
      have hnn : 0 ≤ ((C₁ : ℝ) * Real.sqrt VR + 1) * Real.sqrt M := by positivity
      linarith only [hdiff, hnn]
    have hx_mid := closedBall_subset_closedBall hrmid_gt.le hx
    exact ⟨(hmid_bd x hx_mid).1.trans hbound_C, (hmid_bd x hx_mid).2.trans hbound_C,
      hD2_le.trans hbound_C2⟩

/-- **Harmonic sequential $C^1$-compactness**: any sequence $(h_m)$ of harmonic functions on
$\overline{B_6(0)}$ with uniformly bounded $L^2(B_6(0))$ norms admits a strictly increasing
subsequence $(h_{\varphi(m)})$ converging uniformly on $\overline{B_5(0)}$, together with its
gradients $\nabla h_{\varphi(m)}$, to a harmonic function $h$ on $B_{11/2}(0)$ and $\nabla h$. -/
theorem exists_harmonic_subseq_tendstoUniformlyOn {d : ℕ}
    {h_m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ m, HarmonicOnNhd (h_m m) (closedBall 0 6))
    (hL2 : ∀ m, ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 6, (h_m m y) ^ 2 ≤ M) :
    ∃ (φ : ℕ → ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono φ ∧
      HarmonicOnNhd h (ball 0 (11 / 2)) ∧
      TendstoUniformlyOn (fun m ↦ h_m (φ m)) h atTop (closedBall 0 5) ∧
      TendstoUniformlyOn (fun m ↦ ∇ (h_m (φ m))) (∇ h) atTop (closedBall 0 5) := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (11 / 2)
  have hK_compact : IsCompact K := isCompact_closedBall _ _
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  obtain ⟨C, hC_pos, hC_bd⟩ :=
    exists_harmonic_C0_C1_C2_bound (d := d) (r := 11 / 2) (R := 6) (by norm_num)
  let B : ℝ := C * Real.sqrt M + 1
  have hB_pos : 0 < B := by positivity
  have hval_bd : ∀ m, ∀ x ∈ K, ‖h_m m x‖ ≤ B := fun m x hx ↦
    ((hC_bd (h_m m) M hM (hh m) (hL2 m) x hx).1).trans (by dsimp only [B]; linarith only [])
  have hlip : ∀ m, ∀ x ∈ K, ∀ y ∈ K, ‖h_m m x - h_m m y‖ ≤ B * ‖x - y‖ :=
    fun m x hx y hy ↦ by
    have hdiff : ∀ z ∈ K, DifferentiableAt ℝ (h_m m) z := fun z hz ↦
      (((hh m) z (closedBall_subset_closedBall (by norm_num) hz)).1.of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hder : ∀ z ∈ K, ‖fderiv ℝ (h_m m) z‖ ≤ B := fun z hz ↦ by
      rw [← norm_grad_eq_norm_fderiv]
      exact ((hC_bd (h_m m) M hM (hh m) (hL2 m) z hz).2.1).trans
        (by dsimp only [B]; linarith only [])
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (11 / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hder hy hx
  let f_m : ℕ → BoundedContinuousFunction K ℝ := fun m ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : K ↦ h_m m x.val,
        ((hh m).mono (closedBall_subset_closedBall (by norm_num))).continuousOn.comp_continuous
          continuous_subtypeVal (fun x ↦ x.property)⟩
      (2 * B) (fun x y ↦ by
        rw [Real.dist_eq]
        have hx := hval_bd m x.val x.property; have hy := hval_bd m y.val y.property
        rw [Real.norm_eq_abs] at hx hy
        calc |h_m m x.val - h_m m y.val| ≤ |h_m m x.val| + |h_m m y.val| := abs_sub _ _
          _ ≤ B + B := add_le_add hx hy
          _ = 2 * B := by ring)
  let A : Set (BoundedContinuousFunction K ℝ) := Set.range f_m
  have hA_in : ∀ (f : BoundedContinuousFunction K ℝ) (x : K),
      f ∈ A → f x ∈ closedBall (0 : ℝ) B := by
    rintro f x ⟨m, rfl⟩; rw [mem_closedBall_zero_iff]; exact hval_bd m x.val x.property
  have hA_equi : Equicontinuous (fun (f : A) (x : K) ↦ f.val x) := by
    intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / B, div_pos hε hB_pos, ?_⟩
    rintro y hy ⟨_, m, rfl⟩
    simp only [f_m, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    rw [dist_eq_norm]
    have hxy : ‖x.val - y.val‖ < ε / B := by
      rw [norm_sub_rev]; simpa [Subtype.dist_eq, dist_eq_norm] using hy
    calc ‖h_m m x.val - h_m m y.val‖ ≤ B * ‖x.val - y.val‖ :=
        hlip m x.val x.property y.val y.property
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hxy hB_pos
      _ = ε := mul_div_cancel₀ ε hB_pos.ne'
  obtain ⟨g, -, φ, hφ_mono, hφ_lim⟩ :=
    (BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) B) (isCompact_closedBall 0 B)
      A hA_in hA_equi).tendsto_subseq (fun m ↦ subset_closure (Set.mem_range_self m))
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if hx : x ∈ K then g ⟨x, hx⟩ else 0
  have hunif_K : TendstoUniformlyOn (fun m ↦ h_m (φ m)) h atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_lim) ε hε] with m hm x hx
    have hpt : dist (g ⟨x, hx⟩) (f_m (φ m) ⟨x, hx⟩) < ε := hm ⟨x, hx⟩
    simpa only [h, hx, ↓reduceDIte, f_m, BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk] using hpt
  have hh_harm : HarmonicOnNhd h (ball 0 (11 / 2)) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn (p := atTop) isOpen_ball
      (Eventually.of_forall fun m ↦ (hh (φ m)).mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num : (11 / 2 : ℝ) ≤ 6))))
      (hunif_K.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hunif_grad :
      TendstoUniformlyOn (fun m ↦ ∇ (h_m (φ m))) (∇ h) atTop (closedBall 0 5) := by
    obtain ⟨C_g, hC_g⟩ :=
      TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
        (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (μ := volume) 0
        (by norm_num : (5 : ℝ) < 11 / 2)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2))
    let δ : ℝ := ε / ((C_g : ℝ) * V + 1)
    have hCV : 0 ≤ (C_g : ℝ) * V := mul_nonneg C_g.coe_nonneg ENNReal.toReal_nonneg
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_K δ
        (by dsimp only [δ]; positivity)] with m hm x hx
    have hdiff_harm : HarmonicOnNhd (h_m (φ m) - h) (ball 0 (11 / 2)) :=
      ((hh (φ m)).mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num)))).sub hh_harm
    have hg_cont : ContinuousOn h K := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext ⟨z, hz⟩; simp only [Set.domRestrict_apply, h, hz, ↓reduceDIte]
    have hdiff_int : IntegrableOn (h_m (φ m) - h) (ball 0 (11 / 2)) volume :=
      ((((hh (φ m)).mono (closedBall_subset_closedBall (by norm_num))).continuousOn.sub
        hg_cont).integrableOn_compact hK_compact).mono_set ball_subset_closedBall
    have hd_hm : DifferentiableAt ℝ (h_m (φ m)) x :=
      (((hh (φ m)) x (closedBall_subset_closedBall (by norm_num) hx)).1.of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hd_h : DifferentiableAt ℝ h x :=
      ((hh_harm x (closedBall_subset_ball (by norm_num) hx)).1.of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hint_le : ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2),
        ‖(h_m (φ m) - h) z‖ ≤ V * δ := by
      have hle := setIntegral_mono_on hdiff_int.norm
        (integrableOn_const (C := δ) measure_ball_lt_top.ne) measurableSet_ball fun z hz ↦ by
          have hlt := hm z (ball_subset_closedBall hz); rw [dist_comm, dist_eq_norm] at hlt
          exact hlt.le
      rwa [setIntegral_const, smul_eq_mul] at hle
    have hfinal : (C_g : ℝ) * (V * δ) < ε := by
      dsimp only [δ]; rw [← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by linarith only [hCV])]
      nlinarith only [hε, hCV]
    rw [dist_comm, dist_eq_norm, ← gradient_sub_of_differentiableAt hd_hm hd_h,
      norm_grad_eq_norm_fderiv]
    exact (((hC_g hdiff_harm hdiff_int x hx).2).trans
      (mul_le_mul_of_nonneg_left hint_le C_g.coe_nonneg)).trans_lt hfinal
  exact ⟨φ, h, hφ_mono, hh_harm, hunif_K.mono (closedBall_subset_closedBall (by norm_num)),
    hunif_grad⟩

end HarmonicInteriorCompactness

section HarmonicODELowerBoundAndBeta

private lemma harmonic_ode_limit_eq_zero {d : ℕ}
    {h_m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_m : ∀ m, HarmonicOnNhd (h_m m) (closedBall 0 6))
    (hh_harm : HarmonicOnNhd h (ball 0 (11 / 2)))
    (hunif_h : TendstoUniformlyOn h_m h atTop (closedBall 0 5))
    (hunif_g : TendstoUniformlyOn (fun m ↦ ∇ (h_m m)) (∇ h) atTop (closedBall 0 5))
    {v_m : ℕ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hv : Tendsto v_m atTop (𝓝 v))
    {α_m β_m γ_m : ℕ → ℝ} {α β γ : ℝ}
    (hα : Tendsto α_m atTop (𝓝 α)) (hβ : Tendsto β_m atTop (𝓝 β))
    (hγ : Tendsto γ_m atTop (𝓝 γ))
    (hle : ∀ m, ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
      (α_m m * ⟪v_m m, ∇ (h_m m) y⟫_ℝ + β_m m * h_m m y - γ_m m) ^ 2 ≤
        1 / ((m : ℝ) + 1)) :
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
      α * ⟪v, ∇ h y⟫_ℝ + β * h y - γ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let ann : Set E := ball 0 4 \ closedBall 0 2
  have hann_open : IsOpen ann := isOpen_ball.sdiff isClosed_closedBall
  have hann_sub : ann ⊆ closedBall (0 : E) 4 := sdiff_subset.trans ball_subset_closedBall
  have hann_fin : volume ann ≠ ⊤ :=
    (measure_mono (sdiff_subset : ann ⊆ ball 0 4)).trans_lt measure_ball_lt_top |>.ne
  have hh_cont4 : ContinuousOn h (closedBall 0 4) :=
    (hh_harm.mono (closedBall_subset_ball (by norm_num))).continuousOn
  have hg_cont4 : ContinuousOn (∇ h) (closedBall 0 4) :=
    ((hh_harm.mono (closedBall_subset_ball (by norm_num))).gradient).continuousOn
  let F : ℕ → E → ((ℝ × ℝ × ℝ) × E × ℝ × E) := fun m y ↦
    ((α_m m, β_m m, γ_m m), v_m m, h_m m y, ∇ (h_m m) y)
  let f : E → ((ℝ × ℝ × ℝ) × E × ℝ × E) := fun y ↦ ((α, β, γ), v, h y, ∇ h y)
  have hF_unif : TendstoUniformlyOn F f atTop (closedBall 0 4) :=
    tendstoUniformlyOn_prodMk
      (tendstoUniformlyOn_prodMk (hα.tendstoUniformlyOn_const _)
        (tendstoUniformlyOn_prodMk (hβ.tendstoUniformlyOn_const _)
          (hγ.tendstoUniformlyOn_const _)))
      (tendstoUniformlyOn_prodMk (hv.tendstoUniformlyOn_const _)
        (tendstoUniformlyOn_prodMk (hunif_h.mono (closedBall_subset_closedBall (by norm_num)))
          (hunif_g.mono (closedBall_subset_closedBall (by norm_num)))))
  have hf_cont : ContinuousOn f (closedBall 0 4) :=
    (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_const)).prodMk
      (continuousOn_const.prodMk (hh_cont4.prodMk hg_cont4))
  have hg_cont : Continuous (fun p : (ℝ × ℝ × ℝ) × E × ℝ × E ↦
      (p.1.1 * ⟪p.2.1, p.2.2.2⟫_ℝ + p.1.2.1 * p.2.2.1 - p.1.2.2) ^ 2) :=
    ((((continuous_fst.comp continuous_fst).mul
      ((continuous_fst.comp continuous_snd).inner
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))).add
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).sub
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).pow 2
  have hunif_ode := tendstoUniformlyOn_comp_continuous (isCompact_closedBall 0 4)
    hF_unif hf_cont hg_cont
  have hcont_m : ∀ m, ContinuousOn
      (fun y ↦ α_m m * ⟪v_m m, ∇ (h_m m) y⟫_ℝ + β_m m * h_m m y - γ_m m)
      (closedBall 0 4) := fun m ↦ by
    have hh' : ContinuousOn (h_m m) (closedBall 0 4) :=
      ((hh_m m).mono (closedBall_subset_closedBall (by norm_num))).continuousOn
    have hg' : ContinuousOn (∇ (h_m m)) (closedBall 0 4) :=
      (((hh_m m).mono (closedBall_subset_closedBall (by norm_num))).gradient).continuousOn
    exact ((continuousOn_const.mul (continuousOn_const.inner hg')).add
      (continuousOn_const.mul hh')).sub continuousOn_const
  have hcont_lim :
      ContinuousOn (fun y ↦ α * ⟪v, ∇ h y⟫_ℝ + β * h y - γ) (closedBall 0 4) :=
    ((continuousOn_const.mul (continuousOn_const.inner hg_cont4)).add
      (continuousOn_const.mul hh_cont4)).sub continuousOn_const
  have hint_lim := tendsto_setIntegral_of_tendstoUniformlyOn hann_open.measurableSet hann_fin
    hann_sub
    (fun m ↦ (((hcont_m m).pow 2).integrableOn_compact (isCompact_closedBall 0 4)).mono_set
      hann_sub)
    (((hcont_lim.pow 2).integrableOn_compact (isCompact_closedBall 0 4)).mono_set hann_sub)
    hunif_ode
  have hzero : ∫ y in ann, (α * ⟪v, ∇ h y⟫_ℝ + β * h y - γ) ^ 2 = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto hint_lim tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall hle)) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact eq_zero_of_setIntegral_sq_eq_zero hann_open (hcont_lim.mono hann_sub)
    (((hcont_lim.pow 2).integrableOn_compact (isCompact_closedBall 0 4)).mono_set
      hann_sub) hzero

/-- **Uniform $L^2$ lower bound for $d - 1$ orthonormal affine linear ODEs**: for $d \ge 2$ and
$K \ge 1$, there exist $c_0, \eta_0 > 0$ such that every normalized harmonic function $h$ on
$\overline{B_6(0)}$ with $h(0) = 0$, $\fint_{B_4(0)} h^2 = 1$, $\fint_{B_6(0)} h^2 \le K$, and a
near-critical point $x_* \in \overline{B_1(0)}$ ($\|\nabla h(x_*)\| \le \eta_0$) satisfies
$$c_0 \le \sum_{j=0}^{d-2} \int_{B_4(0) \setminus \overline{B_2(0)}}
  \big(\langle v_j, \nabla h(y)\rangle + a_j h(y) - b_j\big)^2 \, dy$$
for all orthonormal frames $v_0, \dots, v_{d-2}$ and scalars $a_j, b_j \in \mathbb{R}$. -/
theorem exists_harmonic_ode_lower_bound {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c₀ η₀ : ℝ, 0 < c₀ ∧ 0 < η₀ ∧
      ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ),
        HarmonicOnNhd h (closedBall 0 6) →
        h 0 = 0 →
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) →
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 6, (h y) ^ 2 ≤
          K * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 6) →
        ∀ (x_star : EuclideanSpace ℝ (Fin d)),
          x_star ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 →
          ‖∇ h x_star‖ ≤ η₀ →
          ∀ (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)),
            Orthonormal ℝ v →
            ∀ (a b : Fin (d - 1) → ℝ),
              c₀ ≤ ∑ j : Fin (d - 1),
                ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
                  (⟪v j, ∇ h y⟫_ℝ + a j * h y - b j) ^ 2 := by
  by_contra hneg
  push Not at hneg
  have hex : ∀ m : ℕ, ∃ (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (x_star : EuclideanSpace ℝ (Fin d)) (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
      (a b : Fin (d - 1) → ℝ),
      HarmonicOnNhd h (closedBall 0 6) ∧ h 0 = 0 ∧
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) ∧
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 6, (h y) ^ 2 ≤
        K * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 6) ∧
      x_star ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      ‖∇ h x_star‖ ≤ 1 / ((m : ℝ) + 1) ∧ Orthonormal ℝ v ∧
      ∑ j : Fin (d - 1), ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
          (⟪v j, ∇ h y⟫_ℝ + a j * h y - b j) ^ 2 < 1 / ((m : ℝ) + 1) := by
    intro m
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨h, hh, h0, h4, h6, x_star, hx, hg, v, hv, a, b, hlt⟩ :=
      hneg (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 1)) hm_pos hm_pos
    exact ⟨h, x_star, v, a, b, hh, h0, h4, h6, hx, hg, hv, hlt⟩
  choose h_m x_m v_m a_m b_m hh_m h0_m h4_m h6_m hx_m hg_m hv_m hode_m using hex
  have hM_nn : 0 ≤ K * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 6) :=
    mul_nonneg (by linarith only [hK]) ENNReal.toReal_nonneg
  obtain ⟨φ₁, h, hφ₁_mono, hh_harm, hunif_h1, hunif_g1⟩ :=
    exists_harmonic_subseq_tendstoUniformlyOn hM_nn hh_m h6_m
  let M_norm : ℕ → Fin (d - 1) → ℝ := fun m j ↦
    Real.sqrt (1 + (a_m m j) ^ 2 + (b_m m j) ^ 2)
  have hM_ge1 : ∀ m j, 1 ≤ M_norm m j := fun m j ↦
    Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg (a_m m j), sq_nonneg (b_m m j)])
  let α_m : ℕ → Fin (d - 1) → ℝ := fun m j ↦ 1 / M_norm m j
  let β_m : ℕ → Fin (d - 1) → ℝ := fun m j ↦ a_m m j / M_norm m j
  let γ_m : ℕ → Fin (d - 1) → ℝ := fun m j ↦ b_m m j / M_norm m j
  have hdiv_mem : ∀ {t M : ℝ}, 0 < M → t ^ 2 ≤ M ^ 2 → t / M ∈ Icc (-1 : ℝ) 1 := by
    intro t M hM hsq
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hM, div_le_one hM, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM.le]
    exact Real.sqrt_le_sqrt hsq
  have hcoef_mem : ∀ m, α_m m ∈ Set.univ.pi (fun _ : Fin (d - 1) ↦ Icc (-1 : ℝ) 1) ∧
      β_m m ∈ Set.univ.pi (fun _ : Fin (d - 1) ↦ Icc (-1 : ℝ) 1) ∧
      γ_m m ∈ Set.univ.pi (fun _ : Fin (d - 1) ↦ Icc (-1 : ℝ) 1) := fun m ↦ by
    have hstep : ∀ j : Fin (d - 1),
        0 < M_norm m j ∧ M_norm m j ^ 2 = 1 + (a_m m j) ^ 2 + (b_m m j) ^ 2 := fun j ↦
      ⟨by linarith only [hM_ge1 m j], Real.sq_sqrt (by positivity)⟩
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_, fun j _ ↦ ?_⟩
    · dsimp only [α_m]
      exact hdiv_mem (hstep j).1
        (by nlinarith only [(hstep j).2, sq_nonneg (a_m m j), sq_nonneg (b_m m j)])
    · dsimp only [β_m]
      exact hdiv_mem (hstep j).1 (by nlinarith only [(hstep j).2, sq_nonneg (b_m m j)])
    · dsimp only [γ_m]
      exact hdiv_mem (hstep j).1 (by nlinarith only [(hstep j).2, sq_nonneg (a_m m j)])
  have hcomp_pi : IsCompact (Set.univ.pi fun _ : Fin (d - 1) ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨x_star, hx_star_mem, φ₂, hφ₂_mono, hx_lim2⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).tendsto_subseq
      (fun m ↦ hx_m (φ₁ m))
  let ψ₂ := φ₁ ∘ φ₂
  obtain ⟨v, hv_orth, φ₃, hφ₃_mono, hv_lim3⟩ :=
    isCompact_orthonormal_frame_set.tendsto_subseq (fun m ↦ hv_m (ψ₂ m))
  let ψ₃ := ψ₂ ∘ φ₃
  obtain ⟨α, -, φ₄, hφ₄_mono, hα_lim4⟩ :=
    hcomp_pi.tendsto_subseq (fun m ↦ (hcoef_mem (ψ₃ m)).1)
  let ψ₄ := ψ₃ ∘ φ₄
  obtain ⟨β, -, φ₅, hφ₅_mono, hβ_lim5⟩ :=
    hcomp_pi.tendsto_subseq (fun m ↦ (hcoef_mem (ψ₄ m)).2.1)
  let ψ₅ := ψ₄ ∘ φ₅
  obtain ⟨γ, -, φ₆, hφ₆_mono, hγ_lim⟩ :=
    hcomp_pi.tendsto_subseq (fun m ↦ (hcoef_mem (ψ₅ m)).2.2)
  let φ₂₆ : ℕ → ℕ := φ₂ ∘ φ₃ ∘ φ₄ ∘ φ₅ ∘ φ₆
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂₆
  have hφ₂₆ : StrictMono φ₂₆ :=
    hφ₂_mono.comp (hφ₃_mono.comp (hφ₄_mono.comp (hφ₅_mono.comp hφ₆_mono)))
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂₆
  have hunif_h : TendstoUniformlyOn (fun m ↦ h_m (ψ m)) h atTop (closedBall 0 5) :=
    tendstoUniformlyOn_subseq (F := fun m ↦ h_m (φ₁ m)) hunif_h1 hφ₂₆
  have hunif_g : TendstoUniformlyOn (fun m ↦ ∇ (h_m (ψ m))) (∇ h) atTop (closedBall 0 5) :=
    tendstoUniformlyOn_subseq (F := fun m ↦ ∇ (h_m (φ₁ m))) hunif_g1 hφ₂₆
  have hx_lim : Tendsto (fun m ↦ x_m (ψ m)) atTop (𝓝 x_star) :=
    hx_lim2.comp (hφ₃_mono.comp (hφ₄_mono.comp (hφ₅_mono.comp hφ₆_mono))).tendsto_atTop
  have hv_lim : Tendsto (fun m ↦ v_m (ψ m)) atTop (𝓝 v) :=
    hv_lim3.comp (hφ₄_mono.comp (hφ₅_mono.comp hφ₆_mono)).tendsto_atTop
  have hα_lim : Tendsto (fun m ↦ α_m (ψ m)) atTop (𝓝 α) :=
    hα_lim4.comp (hφ₅_mono.comp hφ₆_mono).tendsto_atTop
  have hβ_lim : Tendsto (fun m ↦ β_m (ψ m)) atTop (𝓝 β) :=
    hβ_lim5.comp hφ₆_mono.tendsto_atTop
  have hg_cont5 : ContinuousOn (∇ h) (closedBall 0 5) :=
    ((hh_harm.mono (closedBall_subset_ball (by norm_num))).gradient).continuousOn
  obtain ⟨hh0, hh4⟩ := harmonic_limit_zero_and_L2_ball4 (fun m ↦ hh_m (ψ m)) hh_harm hunif_h
    (fun m ↦ h0_m (ψ m)) (fun m ↦ h4_m (ψ m))
  have hgrad_zero : ∇ h x_star = 0 := by
    have h1 := tendsto_eval_of_tendstoUniformlyOn hunif_g hg_cont5
      (fun m ↦ closedBall_subset_closedBall (by norm_num) (hx_m (ψ m)))
      (closedBall_subset_closedBall (by norm_num) hx_star_mem) hx_lim
    have hle : ∀ m, ‖∇ (h_m (ψ m)) (x_m (ψ m))‖ ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
      have hm_le : (m : ℝ) ≤ (ψ m : ℝ) := by exact_mod_cast hψ_mono.id_le m
      exact (hg_m (ψ m)).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith only [hm_le]))
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto h1.norm
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hle))
  have hcoef_prop : ∀ j : Fin (d - 1),
      0 ≤ α j ∧ (α j) ^ 2 + (β j) ^ 2 + (γ j) ^ 2 = 1 ∧
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
        α j * ⟪v j, ∇ h y⟫_ℝ + β j * h y - γ j = 0 := by
    intro j
    have hαj := (continuous_apply j |>.tendsto _).comp hα_lim
    have hβj := (continuous_apply j |>.tendsto _).comp hβ_lim
    have hγj := (continuous_apply j |>.tendsto _).comp hγ_lim
    have hvj := (continuous_apply j |>.tendsto _).comp hv_lim
    have hα_nn : 0 ≤ α j := ge_of_tendsto hαj (Eventually.of_forall fun m ↦
      div_nonneg zero_le_one (by linarith only [hM_ge1 (ψ m) j]))
    have hunit : (α j) ^ 2 + (β j) ^ 2 + (γ j) ^ 2 = 1 := by
      have heq : ∀ m,
          (α_m (ψ m) j) ^ 2 + (β_m (ψ m) j) ^ 2 + (γ_m (ψ m) j) ^ 2 = 1 := fun m ↦ by
        dsimp only [α_m, β_m, γ_m]
        have hM_ne : M_norm (ψ m) j ≠ 0 := by linarith only [hM_ge1 (ψ m) j]
        have hMsq : M_norm (ψ m) j ^ 2 =
            1 + (a_m (ψ m) j) ^ 2 + (b_m (ψ m) j) ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hM_ne]; linarith only [hMsq]
      exact tendsto_nhds_unique (((hαj.pow 2).add (hβj.pow 2)).add (hγj.pow 2))
        (tendsto_const_nhds.congr fun m ↦ (heq m).symm)
    have hle_m : ∀ m, ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
        (α_m (ψ m) j * ⟪v_m (ψ m) j, ∇ (h_m (ψ m)) y⟫_ℝ +
          β_m (ψ m) j * h_m (ψ m) y - γ_m (ψ m) j) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
      intro m
      have hM1 : 1 ≤ M_norm (ψ m) j := hM_ge1 (ψ m) j
      have hM_ne : M_norm (ψ m) j ≠ 0 := by linarith only [hM1]
      have hscale : ∀ y, (α_m (ψ m) j * ⟪v_m (ψ m) j, ∇ (h_m (ψ m)) y⟫_ℝ +
          β_m (ψ m) j * h_m (ψ m) y - γ_m (ψ m) j) ^ 2 =
          (M_norm (ψ m) j ^ 2)⁻¹ * (⟪v_m (ψ m) j, ∇ (h_m (ψ m)) y⟫_ℝ +
            a_m (ψ m) j * h_m (ψ m) y - b_m (ψ m) j) ^ 2 := by
        intro y; dsimp only [α_m, β_m, γ_m]; field_simp [hM_ne]
      simp_rw [hscale, integral_const_mul]
      have hsingle := Finset.single_le_sum
        (f := fun k : Fin (d - 1) ↦
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
            (⟪v_m (ψ m) k, ∇ (h_m (ψ m)) y⟫_ℝ +
              a_m (ψ m) k * h_m (ψ m) y - b_m (ψ m) k) ^ 2)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hm_le : (m : ℝ) ≤ (ψ m : ℝ) := by exact_mod_cast hψ_mono.id_le m
      exact (mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _)
        (inv_le_one_of_one_le₀ (by nlinarith only [hM1]))).trans
        (hsingle.trans ((hode_m (ψ m)).le.trans
          (one_div_le_one_div_of_le (by positivity) (by linarith only [hm_le]))))
    exact ⟨hα_nn, hunit, harmonic_ode_limit_eq_zero (fun m ↦ hh_m (ψ m)) hh_harm hunif_h
      hunif_g hvj hαj hβj hγj hle_m⟩
  have hα_pos : ∀ j : Fin (d - 1), 0 < α j := by
    intro j
    obtain ⟨hα_nn, hunit, hode_j⟩ := hcoef_prop j
    rcases hα_nn.eq_or_lt with hα0 | hpos
    · exfalso
      let z₀ : EuclideanSpace ℝ (Fin d) :=
        (3 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
      have hz₀_norm : ‖z₀‖ = 3 := by simp [z₀, norm_smul]
      have hball_ann : ball z₀ (1 / 2) ⊆
          ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2 := by
        intro y hy
        rw [mem_ball, dist_eq_norm] at hy
        have htri1 : ‖y‖ ≤ ‖y - z₀‖ + ‖z₀‖ := by
          have : y = (y - z₀) + z₀ := by abel
          conv_lhs => rw [this]
          exact norm_add_le _ _
        have htri2 : ‖z₀‖ ≤ ‖y - z₀‖ + ‖y‖ := by
          have : z₀ = -(y - z₀) + y := by abel
          conv_lhs => rw [this]
          exact (norm_add_le _ _).trans (by rw [norm_neg])
        exact ⟨by rw [mem_ball_zero_iff]; linarith only [hy, htri1, hz₀_norm],
          by rw [mem_closedBall_zero_iff]; linarith only [hy, htri2, hz₀_norm]⟩
      by_cases hβ0 : β j = 0
      · have hz := hode_j z₀ (hball_ann (mem_ball_self (by norm_num)))
        rw [← hα0, hβ0] at hz
        have hγ0 : γ j = 0 := by linarith only [hz]
        rw [← hα0, hβ0, hγ0] at hunit; norm_num at hunit
      · have hconst_ball : ∀ y ∈ ball z₀ (1 / 2), h y = h z₀ := fun y hy ↦ by
          have hy1 := hode_j y (hball_ann hy)
          have hz1 := hode_j z₀ (hball_ann (mem_ball_self (by norm_num)))
          rw [← hα0, zero_mul, zero_add] at hy1 hz1
          have hsub : β j * (h y - h z₀) = 0 := by linarith only [hy1, hz1]
          linarith only [(mul_eq_zero.mp hsub).resolve_left hβ0]
        exact harmonic_not_const_on_ball hh_harm hh0 hh4 (by norm_num : (0 : ℝ) < 1 / 2)
          (hball_ann.trans (sdiff_subset.trans (ball_subset_ball (by norm_num)))) hconst_ball
    · exact hpos
  have hode_final : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
      ∀ j : Fin (d - 1), ⟪v j, ∇ h z⟫_ℝ + (β j / α j) * h z = γ j / α j :=
    fun z hz j ↦ by
      have heq := (hcoef_prop j).2.2 z hz
      have hαp : α j ≠ 0 := (hα_pos j).ne'
      field_simp [hαp]; linarith only [heq]
  have hconst5 := harmonic_const_of_critPt_of_indep_linear_ode hd
    (hh_harm.mono (ball_subset_ball (by norm_num))) hx_star_mem hgrad_zero hv_orth
    (fun j ↦ β j / α j) (fun j ↦ γ j / α j) hode_final
  exact harmonic_not_const_on_ball hh_harm hh0 hh4 (by norm_num : (0 : ℝ) < 4)
    (ball_subset_ball (by norm_num))
    (fun y hy ↦ hconst5 y (ball_subset_ball (by norm_num) hy))

/-- **Quantitative Jones $\beta^2_{d-2}$ bound from radial homogeneity defects**: for $d \ge 2$ and
$K \ge 1$, there exist $C_\beta, \eta_0 > 0$ such that for any normalized harmonic function $h$ on
$\overline{B_6(0)}$ with $h(0) = 0$, $\fint_{B_4(0)} h^2 = 1$, $\fint_{B_6(0)} h^2 \le K$, and a
near-critical point $x_* \in \overline{B_1(0)}$ with $\|\nabla h(x_*)\| \le \eta_0$, every finite
weighted ball collection $(x_i, r_i)_{i \in I}$ with $x_i \in B_1(0)$ and $r_i \ge 0$ satisfies
$$\beta^2_{d-2}(0, 1) \le C_\beta \sum_{i \in I} r_i^{d-2}
  \int_{B_4(0) \setminus \overline{B_2(0)}}
    \big(\langle y - x_i, \nabla h(y)\rangle - \Lambda_i (h(y) - h(x_i))\big)^2 \, dy.$$ -/
theorem exists_harmonic_jonesBetaSq_le {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C_β η₀ : ℝ, 0 < C_β ∧ 0 < η₀ ∧
      ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ),
        HarmonicOnNhd h (closedBall 0 6) →
        h 0 = 0 →
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) →
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 6, (h y) ^ 2 ≤
          K * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 6) →
        (∃ x_star ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖∇ h x_star‖ ≤ η₀) →
        ∀ {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
          (I : Finset (Fin n)) (Λ : Fin n → ℝ),
          (∀ i ∈ I, 0 ≤ r i) →
          (∀ i ∈ I, x i ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1) →
          jonesBetaSq (d - 2) x r I 0 1 ≤
            C_β * ∑ i ∈ I, r i ^ (d - 2) *
              ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2,
                (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 := by
  obtain ⟨c₀, η₀, hc₀_pos, hη₀_pos, hode_lb⟩ :=
    exists_harmonic_ode_lower_bound (d := d) hd hK
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : 0 < d - 1 := by omega
    exact_mod_cast this
  let C_β : ℝ := 2 * ((d - 1 : ℕ) : ℝ) / c₀
  refine ⟨C_β, η₀, by positivity, hη₀_pos, ?_⟩
  intro h hh h0 h4 h6 ⟨x_star, hx_star, hgrad_star⟩ n x r I Λ hr hx
  let E := EuclideanSpace ℝ (Fin d)
  let ann : Set E := ball 0 4 \ closedBall 0 2
  let w : Fin n → ℝ := fun i ↦ r i ^ (d - 2)
  have hw_nn : ∀ i ∈ I, 0 ≤ w i := fun i hi ↦ pow_nonneg (hr i hi) (d - 2)
  let W : ℝ := ∑ i ∈ I, w i
  have hRHS_nn : 0 ≤ C_β * ∑ i ∈ I, w i *
      ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hw_nn i hi) (integral_nonneg fun _ ↦ sq_nonneg _))
  rcases (Finset.sum_nonneg hw_nn).eq_or_lt with hW0 | hW_pos
  · have hw0 : ∀ i ∈ I, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hw_nn).mp hW0.symm
    obtain ⟨wf, hwf⟩ :=
      exists_orthonormal_frame (d := d) (m := d - (d - 2)) (Nat.sub_le d (d - 2))
    have hpe0 : planeEnergy (d - 2) x r I 0 1 0 wf = 0 := by
      rw [planeEnergy_def, Finset.sum_eq_zero fun i hi ↦ by
        rw [Set.indicator_of_mem (hx i hi)]; change w i * _ = 0
        rw [hw0 i hi, zero_mul], mul_zero]
    exact ((jonesBetaSq_le_planeEnergy zero_le_one hr hwf).trans_eq hpe0).trans hRHS_nn
  · let x_cm : E := W⁻¹ • ∑ i ∈ I, w i • x i
    have hcm_sum : ∑ i ∈ I, w i • (x i - x_cm) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      change (∑ i ∈ I, w i • x i) - W • (W⁻¹ • ∑ i ∈ I, w i • x i) = 0
      rw [smul_smul, mul_inv_cancel₀ hW_pos.ne', one_smul, sub_self]
    let Q : E →ₗ[ℝ] E :=
      { toFun := fun u ↦ ∑ i ∈ I, (w i * ⟪x i - x_cm, u⟫_ℝ) • (x i - x_cm)
        map_add' := fun u₁ u₂ ↦ by
          simp_rw [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [RingHom.id_apply, real_inner_smul_right, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]; congr 1; ring }
    have hQ_symm : Q.IsSymmetric := fun u₁ u₂ ↦ by
      dsimp only [Q, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u₁ (x i - x_cm)]; ring
    let e := hQ_symm.eigenvectorBasis finrank_euclideanSpace_fin
    let μ := hQ_symm.eigenvalues finrank_euclideanSpace_fin
    have hQ_e : ∀ k : Fin d, Q (e k) = μ k • e k :=
      hQ_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin
    have hμ_anti : Antitone μ := hQ_symm.eigenvalues_antitone finrank_euclideanSpace_fin
    have hμ_eq : ∀ k : Fin d, μ k = ∑ i ∈ I, w i * ⟪x i - x_cm, e k⟫_ℝ ^ 2 :=
      fun k ↦ by
        have h1 : ⟪Q (e k), e k⟫_ℝ = μ k := by
          rw [hQ_e k, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 k,
            one_pow, mul_one]
        rw [← h1]; dsimp only [Q, LinearMap.coe_mk, AddHom.coe_mk]; rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_left]; ring
    let w_norm : Fin (d - (d - 2)) → E := fun a ↦ e ⟨(d - 2) + a.val, by omega⟩
    have hw_norm_orth : Orthonormal ℝ w_norm :=
      ⟨fun a ↦ e.orthonormal.1 _, fun a₁ a₂ hne ↦ e.orthonormal.2 fun h ↦
        hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))⟩
    let k_piv : Fin d := ⟨d - 2, by omega⟩
    have hbeta_le : jonesBetaSq (d - 2) x r I 0 1 ≤ 2 * μ k_piv := by
      have hpe : planeEnergy (d - 2) x r I 0 1 x_cm w_norm =
          ∑ a : Fin (d - (d - 2)), μ ⟨(d - 2) + a.val, by omega⟩ := by
        rw [planeEnergy_def, inv_one, one_pow, one_mul]
        have hsum_ind : ∑ i ∈ I, (ball (0 : E) 1).indicator
            (fun _ ↦ r i ^ (d - 2) * ‖normalProjCLM w_norm (x i - x_cm)‖ ^ 2) (x i) =
            ∑ i ∈ I, ∑ a : Fin (d - (d - 2)), w i * ⟪x i - x_cm, w_norm a⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Set.indicator_of_mem (hx i hi), norm_sq_normalProjCLM hw_norm_orth,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_comm]
        rw [hsum_ind, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ (hμ_eq ⟨(d - 2) + a.val, by omega⟩).symm
      have hsum_le :
          ∑ a : Fin (d - (d - 2)), μ ⟨(d - 2) + a.val, by omega⟩ ≤ 2 * μ k_piv := by
        calc ∑ a : Fin (d - (d - 2)), μ ⟨(d - 2) + a.val, by omega⟩
            ≤ ∑ _a : Fin (d - (d - 2)), μ k_piv := Finset.sum_le_sum fun a _ ↦
                hμ_anti (show k_piv ≤ ⟨(d - 2) + a.val, by omega⟩ by
                  change d - 2 ≤ (d - 2) + a.val; omega)
          _ = ((d - (d - 2) : ℕ) : ℝ) * μ k_piv := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = 2 * μ k_piv := by
                have h2 : d - (d - 2) = 2 := by omega
                rw [h2]; norm_num
      exact ((jonesBetaSq_le_planeEnergy (x := x) (z := 0) (p := x_cm) zero_le_one hr
        hw_norm_orth).trans_eq hpe).trans hsum_le
    have hμ_piv_nn : 0 ≤ μ k_piv := by
      rw [hμ_eq k_piv]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (sq_nonneg _)
    rcases hμ_piv_nn.eq_or_lt with hμ0 | hμ_pos
    · rw [← hμ0, mul_zero] at hbeta_le; exact hbeta_le.trans hRHS_nn
    · let v : Fin (d - 1) → E := fun j ↦ e ⟨j.val, by omega⟩
      have hv_orth : Orthonormal ℝ v :=
        ⟨fun j ↦ e.orthonormal.1 _, fun j₁ j₂ hne ↦ e.orthonormal.2 fun h ↦
          hne (Fin.ext (by simpa using congrArg Fin.val h))⟩
      have hμ_ge : ∀ j : Fin (d - 1), μ k_piv ≤ μ ⟨j.val, by omega⟩ := fun j ↦
        hμ_anti (show (⟨j.val, by omega⟩ : Fin d) ≤ k_piv by change j.val ≤ d - 2; omega)
      have hμj_pos : ∀ j : Fin (d - 1), 0 < μ ⟨j.val, by omega⟩ := fun j ↦
        lt_of_lt_of_le hμ_pos (hμ_ge j)
      let α : Fin (d - 1) → Fin n → ℝ := fun j i ↦
        -(μ ⟨j.val, by omega⟩)⁻¹ * w i * ⟪v j, x i - x_cm⟫_ℝ
      let a_c : Fin (d - 1) → ℝ := fun j ↦ -(∑ i ∈ I, α j i * Λ i)
      let b_c : Fin (d - 1) → ℝ := fun j ↦ -(∑ i ∈ I, α j i * Λ i * h (x i))
      have hα_sum0 : ∀ j : Fin (d - 1), ∑ i ∈ I, α j i = 0 := fun j ↦ by
        have h1 : ∑ i ∈ I, α j i =
            -(μ ⟨j.val, by omega⟩)⁻¹ * ⟪v j, ∑ i ∈ I, w i • (x i - x_cm)⟫_ℝ := by
          rw [inner_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right]; dsimp only [α]; ring
        rw [h1, hcm_sum, inner_zero_right, mul_zero]
      have hα_vec : ∀ (j : Fin (d - 1)) (y : E), ∑ i ∈ I, α j i • (y - x i) = v j :=
        fun j y ↦ by
          have hsplit : ∑ i ∈ I, α j i • (y - x i) =
              (∑ i ∈ I, α j i) • (y - x_cm) - ∑ i ∈ I, α j i • (x i - x_cm) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_sub]; congr 1; abel
          rw [hsplit, hα_sum0 j, zero_smul, zero_sub]
          have hQ_eq : -∑ i ∈ I, α j i • (x i - x_cm) =
              (μ ⟨j.val, by omega⟩)⁻¹ • Q (v j) := by
            dsimp only [Q, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, ← neg_smul]; congr 1; dsimp only [α]
            rw [real_inner_comm (x i - x_cm) (v j)]; ring
          rw [hQ_eq]
          change (μ ⟨j.val, by omega⟩)⁻¹ • Q (e ⟨j.val, by omega⟩) = e ⟨j.val, by omega⟩
          rw [hQ_e, smul_smul, inv_mul_cancel₀ (hμj_pos j).ne', one_smul]
      have hpt_le : ∀ (j : Fin (d - 1)) (y : E),
          (⟪v j, ∇ h y⟫_ℝ + a_c j * h y - b_c j) ^ 2 ≤ (μ k_piv)⁻¹ *
            ∑ i ∈ I, w i * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 := by
        intro j y
        have hcomb : ⟪v j, ∇ h y⟫_ℝ + a_c j * h y - b_c j =
            ∑ i ∈ I, α j i * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) := by
          have hinner :
              ⟪v j, ∇ h y⟫_ℝ = ∑ i ∈ I, α j i * ⟪y - x i, ∇ h y⟫_ℝ := by
            rw [← hα_vec j y, sum_inner]
            exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
          rw [hinner]; dsimp only [a_c, b_c]
          rw [neg_mul, sub_neg_eq_add, Finset.sum_mul, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hcomb]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
          (fun i ↦ -(μ ⟨j.val, by omega⟩)⁻¹ * Real.sqrt (w i) * ⟪v j, x i - x_cm⟫_ℝ)
          (fun i ↦ Real.sqrt (w i) * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))))
        have hlhs_eq : ∑ i ∈ I,
            (-(μ ⟨j.val, by omega⟩)⁻¹ * Real.sqrt (w i) * ⟪v j, x i - x_cm⟫_ℝ) *
            (Real.sqrt (w i) * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i)))) =
            ∑ i ∈ I, α j i * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hsq := Real.mul_self_sqrt (hw_nn i hi); dsimp only [α]
            calc _ = -(μ ⟨j.val, by omega⟩)⁻¹ * (Real.sqrt (w i) * Real.sqrt (w i)) *
                    ⟪v j, x i - x_cm⟫_ℝ *
                    (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) := by ring
              _ = _ := by rw [hsq]
        have hrhs1 : ∑ i ∈ I,
            (-(μ ⟨j.val, by omega⟩)⁻¹ * Real.sqrt (w i) * ⟪v j, x i - x_cm⟫_ℝ) ^ 2 =
            (μ ⟨j.val, by omega⟩)⁻¹ := by
          have hterm : ∀ i ∈ I,
              (-(μ ⟨j.val, by omega⟩)⁻¹ * Real.sqrt (w i) * ⟪v j, x i - x_cm⟫_ℝ) ^ 2 =
              ((μ ⟨j.val, by omega⟩)⁻¹) ^ 2 *
                (w i * ⟪x i - x_cm, e ⟨j.val, by omega⟩⟫_ℝ ^ 2) := fun i hi ↦ by
            rw [real_inner_comm (v j), mul_pow, mul_pow, neg_sq, Real.sq_sqrt (hw_nn i hi)]
            dsimp only [v]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hμ_eq ⟨j.val, by omega⟩]
          field_simp [(hμj_pos j).ne']
        have hrhs2 : ∑ i ∈ I,
            (Real.sqrt (w i) * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i)))) ^ 2 =
            ∑ i ∈ I, w i * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn i hi)]
        rw [hlhs_eq, hrhs1, hrhs2] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hμ_pos (hμ_ge j))
          (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (sq_nonneg _)))
      have hann_sub : ann ⊆ closedBall (0 : E) 4 := sdiff_subset.trans ball_subset_closedBall
      have hh_cont4 : ContinuousOn h (closedBall 0 4) :=
        (hh.mono (closedBall_subset_closedBall (by norm_num))).continuousOn
      have hg_cont4 : ContinuousOn (∇ h) (closedBall 0 4) :=
        ((hh.mono (closedBall_subset_closedBall (by norm_num))).gradient).continuousOn
      have hint_E : ∀ i ∈ I, IntegrableOn
          (fun y ↦ w i * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2) ann volume :=
        fun i _ ↦ ((continuousOn_const.mul
          ((((continuousOn_id.sub continuousOn_const).inner hg_cont4).sub
            (continuousOn_const.mul (hh_cont4.sub continuousOn_const))).pow
            2)).integrableOn_compact (isCompact_closedBall 0 4)).mono_set hann_sub
      have hint_j : ∀ j : Fin (d - 1),
          ∫ y in ann, (⟪v j, ∇ h y⟫_ℝ + a_c j * h y - b_c j) ^ 2 ≤
            (μ k_piv)⁻¹ * ∑ i ∈ I, w i *
              ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 := by
        intro j
        have hode_int : IntegrableOn
            (fun y ↦ (⟪v j, ∇ h y⟫_ℝ + a_c j * h y - b_c j) ^ 2) ann volume :=
          (((((continuousOn_const.inner hg_cont4).add (continuousOn_const.mul hh_cont4)).sub
            continuousOn_const).pow 2).integrableOn_compact
            (isCompact_closedBall 0 4)).mono_set hann_sub
        have hmono := setIntegral_mono_on hode_int ((integrable_finsetSum I hint_E).const_mul _)
          (isOpen_ball.sdiff isClosed_closedBall).measurableSet (fun y _ ↦ hpt_le j y)
        rw [integral_const_mul, integral_finsetSum I hint_E] at hmono
        have hpull : ∑ i ∈ I, ∫ y in ann,
            w i * (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 =
            ∑ i ∈ I, w i *
              ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
        rwa [hpull] at hmono
      have hsum_bd : c₀ ≤ ((d - 1 : ℕ) : ℝ) * ((μ k_piv)⁻¹ * ∑ i ∈ I, w i *
          ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2) := by
        calc c₀ ≤ ∑ j : Fin (d - 1),
              ∫ y in ann, (⟪v j, ∇ h y⟫_ℝ + a_c j * h y - b_c j) ^ 2 :=
              hode_lb h hh h0 h4 h6 x_star hx_star hgrad_star v hv_orth a_c b_c
          _ ≤ ∑ _j : Fin (d - 1), (μ k_piv)⁻¹ * ∑ i ∈ I, w i *
                ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hint_j j
          _ = _ := by simp
      have hμ_bound : μ k_piv ≤ (((d - 1 : ℕ) : ℝ) / c₀) * ∑ i ∈ I, w i *
          ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsum_bd hμ_pos.le
        have hsimp : μ k_piv * (((d - 1 : ℕ) : ℝ) * ((μ k_piv)⁻¹ * ∑ i ∈ I, w i *
            ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2)) =
            ((d - 1 : ℕ) : ℝ) * ∑ i ∈ I, w i *
              ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 := by
          field_simp [hμ_pos.ne']
        rw [hsimp, mul_comm (μ k_piv) c₀] at hmul
        have hdiv := (le_div_iff₀' hc₀_pos).mpr hmul
        rwa [mul_div_right_comm] at hdiv
      calc jonesBetaSq (d - 2) x r I 0 1 ≤ 2 * μ k_piv := hbeta_le
        _ ≤ 2 * ((((d - 1 : ℕ) : ℝ) / c₀) * ∑ i ∈ I, w i *
              ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2) :=
            mul_le_mul_of_nonneg_left hμ_bound zero_le_two
        _ = C_β * ∑ i ∈ I, w i *
              ∫ y in ann, (⟪y - x i, ∇ h y⟫_ℝ - Λ i * (h y - h (x i))) ^ 2 := by
            dsimp only [C_β]; ring

end HarmonicODELowerBoundAndBeta

end
