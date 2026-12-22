module

public import PaperLib.Analysis.EllipticCriticalSet.HarmonicBeta

import PaperLib.Analysis.EllipticCriticalSet.Doubling
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Harmonic Compactness and Off-Plane Gradient Positivity

This module re-exports `PaperLib.Analysis.EllipticCriticalSet.HarmonicBeta` (providing
`exists_harmonic_C0_C1_C2_bound`, `exists_harmonic_subseq_tendstoUniformlyOn`,
`exists_harmonic_ode_lower_bound`, and `exists_harmonic_jonesBetaSq_le`) and establishes the
remaining compactness and homogeneous-rigidity theorem:

- `exists_harmonic_offPlane_grad_pos_and_freq_close`: uniform off-plane gradient positivity and
  shifted solid-ball frequency inheritance for nearly radially homogeneous harmonic functions near
  a $\gamma$-nondegenerate $(d - 2)$-plane.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace TauCeti
open scoped ContDiff Gradient Laplacian RealInnerProductSpace BigOperators

section RigidityHelpers

private lemma inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪v, ∇ f x⟫_ℝ = fderiv ℝ f x v := by
  rw [real_inner_comm, ← toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

private lemma tendstoUniformlyOn_subseq {X Y : Type*} [UniformSpace Y] {K : Set X}
    {F : ℕ → X → Y} {f : X → Y} {φ : ℕ → ℕ}
    (h : TendstoUniformlyOn F f atTop K) (hφ : StrictMono φ) :
    TendstoUniformlyOn (fun m ↦ F (φ m)) f atTop K := fun _ hu ↦
  hφ.tendsto_atTop.eventually (h _ hu)

private lemma tendstoUniformlyOn_prodMk {X Y₁ Y₂ : Type*} [UniformSpace Y₁]
    [UniformSpace Y₂] {K : Set X} {F₁ : ℕ → X → Y₁} {f₁ : X → Y₁}
    {F₂ : ℕ → X → Y₂} {f₂ : X → Y₂}
    (h₁ : TendstoUniformlyOn F₁ f₁ atTop K) (h₂ : TendstoUniformlyOn F₂ f₂ atTop K) :
    TendstoUniformlyOn (fun m x ↦ (F₁ m x, F₂ m x)) (fun x ↦ (f₁ x, f₂ x)) atTop K :=
  fun _ hu ↦ (tendsto_id.prodMk tendsto_id).eventually ((h₁.prodMk h₂) _ hu)

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma harmonic_euler_nat_degree_and_osc {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HarmonicOnNhd h (ball 0 (11 / 2))) (h0 : h 0 = 0)
    (h4 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4))
    {q₀ : EuclideanSpace ℝ (Fin d)} (hq₀ : q₀ ∈ closedBall 0 1) {Λ₀ : ℝ}
    (hEuler : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
      ⟪y - q₀, ∇ h y⟫_ℝ = Λ₀ * (h y - h q₀)) :
    ∃ m : ℕ, 1 ≤ m ∧ Λ₀ = (m : ℝ) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2),
        ⟪y - q₀, ∇ h y⟫_ℝ = (m : ℝ) * (h y - h q₀)) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        0 < harmonicSolidOsc (fun w ↦ h (q₀ + w)) ρ ∧
        harmonicSolidOsc (fun w ↦ h (q₀ + w)) (2 * ρ) /
          harmonicSolidOsc (fun w ↦ h (q₀ + w)) ρ = (4 : ℝ) ^ m) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : E → ℝ := fun w ↦ h (q₀ + w)
  have hq₀_norm : ‖q₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hq₀
  have hcb_sub : closedBall q₀ 3 ⊆ ball (0 : E) (11 / 2) := fun z hz ↦ by
    rw [mem_ball_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - q₀‖ + ‖q₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z - q₀) q₀
    linarith only [htri, hz, hq₀_norm]
  have hu_harm : HarmonicOnNhd u (closedBall 0 3) := by
    have h1 := (TauCeti.harmonicOnNhd_comp_add_right_closedBall_zero_iff q₀ 3).mpr
      (hh.mono hcb_sub)
    convert h1 using 1; ext w; simp [u, add_comm]
  have hgrad_u : ∀ w ∈ ball (0 : E) 2, ∇ u w = ∇ h (q₀ + w) := fun w hw ↦ by
    have hmem : q₀ + w ∈ ball (0 : E) (11 / 2) :=
      hcb_sub (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
                  exact (mem_ball_zero_iff.mp hw).le.trans (by norm_num))
    have hd_h : DifferentiableAt ℝ h (q₀ + w) :=
      ((hh _ hmem).1.of_le (by norm_num)).differentiableAt one_ne_zero
    have hf : HasFDerivAt u (fderiv ℝ h (q₀ + w)) w := by
      simpa [u, Function.comp_def] using
        hd_h.hasFDerivAt.comp w ((hasFDerivAt_id w).const_add q₀)
    apply (toDual ℝ E).injective
    rw [toDual_gradient, toDual_gradient, hf.fderiv]
  obtain ⟨a, ha_nn, hosc, herr⟩ :=
    harmonic_solidBall_parseval hd (by norm_num : (0 : ℝ) < 3) hu_harm
  obtain ⟨hsum_err, herr_eq⟩ := herr 2 (by norm_num) (by norm_num) Λ₀
  have herr_zero : ∑' k : ℕ, ((k + 1 : ℝ) - Λ₀) ^ 2 *
      (a (k + 1) / (2 * (k + 1 : ℝ) + d) * (2 : ℝ) ^ (2 * (k + 1) + d)) = 0 := by
    rw [← herr_eq]
    have h0' : ∫ w in ball (0 : E) 2, (⟪w, ∇ u w⟫_ℝ - Λ₀ * (u w - u 0)) ^ 2 =
        ∫ _ in ball (0 : E) 2, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_ball fun w hw ↦ by
        have hqw : q₀ + w ∈ ball (0 : E) 4 := by
          rw [mem_ball_zero_iff] at hw ⊢
          exact (norm_add_le q₀ w).trans_lt (by linarith only [hq₀_norm, hw])
        have he := hEuler (q₀ + w) hqw
        rw [add_sub_cancel_left] at he
        rw [hgrad_u w hw]; simp only [u, add_zero, he, sub_self, zero_pow two_ne_zero]
    rw [h0', integral_zero]
  have hterm_zero : ∀ k : ℕ, ((k + 1 : ℝ) - Λ₀) ^ 2 *
      (a (k + 1) / (2 * (k + 1 : ℝ) + d) * (2 : ℝ) ^ (2 * (k + 1) + d)) = 0 := fun k ↦
    le_antisymm ((hsum_err.le_tsum k fun j _ ↦ by
      have := ha_nn (j + 1); positivity).trans_eq herr_zero)
      (by have := ha_nn (k + 1); positivity)
  obtain ⟨_, hosc2_eq⟩ := hosc 2 (by norm_num) (by norm_num)
  have hosc2_pos : 0 < ∫ w in ball (0 : E) 2, (u w - u 0) ^ 2 := by
    rcases (integral_nonneg fun _ ↦ sq_nonneg (u _ - u 0)).eq_or_lt with h0' | hpos
    · exfalso
      have hu_cont : ContinuousOn (fun w ↦ u w - u 0) (closedBall 0 2) :=
        ((hu_harm.mono (closedBall_subset_closedBall (by norm_num))).continuousOn).sub
          continuousOn_const
      have hzero_u := eq_zero_of_setIntegral_sq_eq_zero isOpen_ball
        (hu_cont.mono ball_subset_closedBall)
        (((hu_cont.pow 2).integrableOn_compact (isCompact_closedBall 0 2)).mono_set
          ball_subset_closedBall) h0'.symm
      exact harmonic_not_const_on_ball hh h0 h4 (by norm_num : (0 : ℝ) < 2)
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans
          hcb_sub)
        (fun y hy ↦ by
          have hw : y - q₀ ∈ ball (0 : E) 2 := by simpa [mem_ball, dist_eq_norm] using hy
          have := hzero_u (y - q₀) hw
          simp only [u, add_sub_cancel, add_zero] at this; linarith only [this])
    · exact hpos
  obtain ⟨k₀, hak₀⟩ : ∃ k₀ : ℕ, 0 < a (k₀ + 1) := by
    by_contra hno; push Not at hno
    have ha0 : ∀ k, a (k + 1) = 0 := fun k ↦ le_antisymm (hno k) (ha_nn (k + 1))
    rw [hosc2_eq] at hosc2_pos
    simp only [ha0, zero_div, zero_mul, tsum_zero, lt_self_iff_false] at hosc2_pos
  let m : ℕ := k₀ + 1
  have hΛ_eq : Λ₀ = (m : ℝ) := by
    have hpos :
        0 < a (k₀ + 1) / (2 * (k₀ + 1 : ℝ) + d) * (2 : ℝ) ^ (2 * (k₀ + 1) + d) := by
      positivity
    have hlin : (k₀ + 1 : ℝ) - Λ₀ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm_zero k₀)).resolve_right hpos.ne')
    have hm_cast : (m : ℝ) = (k₀ : ℝ) + 1 := by simp [m]
    linarith only [hlin, hm_cast]
  have ha_other : ∀ k : ℕ, k ≠ k₀ → a (k + 1) = 0 := fun k hne ↦ by
    have hdiff_ne : (k + 1 : ℝ) - Λ₀ ≠ 0 := by
      rw [hΛ_eq]; intro heq
      have hm_cast : (m : ℝ) = (k₀ : ℝ) + 1 := by simp [m]
      exact hne (Nat.cast_injective (by linarith only [heq, hm_cast] : (k : ℝ) = (k₀ : ℝ)))
    have hfac := (mul_eq_zero.mp (hterm_zero k)).resolve_left (pow_ne_zero 2 hdiff_ne)
    have hden_pos : (0 : ℝ) < 2 * (k + 1 : ℝ) + d := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (k + 1) + d) := by positivity
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hfac).resolve_right hpow_pos.ne')).resolve_right
      hden_pos.ne'
  have hEuler_all : ∀ y ∈ ball (0 : E) (11 / 2),
      ⟪y - q₀, ∇ h y⟫_ℝ = (m : ℝ) * (h y - h q₀) := by
    have hA1 : AnalyticOnNhd ℝ (fun y : E ↦ ⟪y - q₀, ∇ h y⟫_ℝ) (ball 0 (11 / 2)) := by
      have heq : (fun y : E ↦ ⟪y - q₀, ∇ h y⟫_ℝ) =
          ∑ i : Fin d, fun y : E ↦ (EuclideanSpace.proj i (∇ h y)) *
            (EuclideanSpace.proj i y - q₀ i) := by
        ext y; rw [PiLp.inner_apply, Finset.sum_apply]; rfl
      rw [heq]
      exact Finset.analyticOnNhd_sum Finset.univ fun i _ y hy ↦
        (((EuclideanSpace.proj i).analyticAt _).comp (hh.gradient.analyticOnNhd y hy)).mul
          (((EuclideanSpace.proj i).analyticAt y).sub analyticAt_const)
    have hA2 : AnalyticOnNhd ℝ (fun y : E ↦ (m : ℝ) * (h y - h q₀)) (ball 0 (11 / 2)) :=
      fun y hy ↦ analyticAt_const.mul ((hh.analyticOnNhd y hy).sub analyticAt_const)
    have hev : (fun y : E ↦ ⟪y - q₀, ∇ h y⟫_ℝ) =ᶠ[𝓝 (0 : E)]
        (fun y : E ↦ (m : ℝ) * (h y - h q₀)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 4))] with y hy
      rw [← hΛ_eq]; exact hEuler y hy
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2
      (convex_ball (0 : E) (11 / 2)).isPreconnected (mem_ball_self (by norm_num)) hev
  have hosc_dbl : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      0 < harmonicSolidOsc u ρ ∧
      harmonicSolidOsc u (2 * ρ) / harmonicSolidOsc u ρ = (4 : ℝ) ^ m := fun ρ hρ hρ1 ↦ by
    have hosc_eval : ∀ r : ℝ, 0 < r → r < 3 →
        ∫ w in ball (0 : E) r, (u w - u 0) ^ 2 =
          a m / (2 * (m : ℝ) + d) * r ^ (2 * m + d) := fun r hr hr3 ↦ by
      rw [(hosc r hr hr3).2, tsum_eq_single k₀ fun k hne ↦ by
        simp only [ha_other k hne, zero_div, zero_mul]]
      simp [m]
    have hV_pos : 0 < volume.real (ball (0 : E) ρ) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ hρ).ne' measure_ball_lt_top.ne
    have hosc_ρ : harmonicSolidOsc u ρ =
        (volume.real (ball (0 : E) ρ))⁻¹ * (a m / (2 * (m : ℝ) + d) * ρ ^ (2 * m + d)) := by
      change (volume.real (ball (0 : E) ρ))⁻¹ * ∫ w in ball (0 : E) ρ, (u w - u 0) ^ 2 = _
      rw [hosc_eval ρ hρ (by linarith only [hρ1])]
    have hosc_2ρ : harmonicSolidOsc u (2 * ρ) =
        ((2 : ℝ) ^ d * volume.real (ball (0 : E) ρ))⁻¹ *
          (a m / (2 * (m : ℝ) + d) * (2 * ρ) ^ (2 * m + d)) := by
      change (volume.real (ball (0 : E) (2 * ρ)))⁻¹ *
          ∫ w in ball (0 : E) (2 * ρ), (u w - u 0) ^ 2 = _
      rw [volume_real_ball_two_mul 0 ρ,
        hosc_eval (2 * ρ) (by linarith only [hρ]) (by linarith only [hρ1])]
    refine ⟨by rw [hosc_ρ]; positivity, ?_⟩
    rw [hosc_2ρ, hosc_ρ, mul_pow, pow_add (2 : ℝ) (2 * m) d]
    have h1 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have hV_ne : volume.real (ball (0 : E) ρ) ≠ 0 := hV_pos.ne'
    have ham_ne : a m ≠ 0 := hak₀.ne'
    have hden_ne : (2 * (m : ℝ) + d) ≠ 0 := by positivity
    have hρp_ne : ρ ^ (2 * m + d) ≠ 0 := by positivity
    rw [h1]; field_simp [h2d_ne, hV_ne, ham_ne, hden_ne, hρp_ne]
  exact ⟨m, by omega, hΛ_eq, hEuler_all, hosc_dbl⟩

private lemma harmonic_homog_val_of_euler {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h (ball 0 (11 / 2)))
    {q₀ : EuclideanSpace ℝ (Fin d)} {m : ℕ} (hm1 : 1 ≤ m)
    (hEuler_all : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2),
      ⟪y - q₀, ∇ h y⟫_ℝ = (m : ℝ) * (h y - h q₀)) :
    ∀ (w : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t →
      q₀ + w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      q₀ + t • w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      h (q₀ + t • w) - h q₀ = t ^ m * (h (q₀ + w) - h q₀) := by
  let E := EuclideanSpace ℝ (Fin d)
  intro w t ht hw htw
  by_cases ht1 : t = 1
  · simp [ht1]
  · let a' := min 1 t; let b' := max 1 t
    have hab : a' < b' := min_lt_max.mpr (Ne.symm ht1)
    have ha_mem : q₀ + a' • w ∈ ball (0 : E) (11 / 2) := by
      dsimp only [a']
      rcases min_choice 1 t with h1 | h1
      · rw [h1, one_smul]; exact hw
      · rw [h1]; exact htw
    have hb_mem : q₀ + b' • w ∈ ball (0 : E) (11 / 2) := by
      dsimp only [b']
      rcases max_choice 1 t with h1 | h1
      · rw [h1, one_smul]; exact hw
      · rw [h1]; exact htw
    have hseg : ∀ s ∈ Icc a' b', q₀ + s • w ∈ ball (0 : E) (11 / 2) := fun s hs ↦ by
      have hθ0 : 0 ≤ (s - a') / (b' - a') :=
        div_nonneg (by linarith only [hs.1]) (by linarith only [hab])
      have hθ1 : (s - a') / (b' - a') ≤ 1 :=
        (div_le_one (by linarith only [hab])).mpr (by linarith only [hs.2])
      have hlin : q₀ + s • w =
          (1 - (s - a') / (b' - a')) • (q₀ + a' • w) +
          ((s - a') / (b' - a')) • (q₀ + b' • w) := by
        have hne : b' - a' ≠ 0 := (sub_pos.mpr hab).ne'
        have hc1 : (1 - (s - a') / (b' - a')) + (s - a') / (b' - a') = 1 := by ring
        have hc2 : (1 - (s - a') / (b' - a')) * a' + (s - a') / (b' - a') * b' = s := by
          field_simp [hne]; ring
        calc q₀ + s • w = ((1 - (s - a') / (b' - a')) + (s - a') / (b' - a')) • q₀ +
              ((1 - (s - a') / (b' - a')) * a' + (s - a') / (b' - a') * b') • w := by
                rw [hc1, hc2, one_smul]
          _ = _ := by simp only [add_smul, smul_add, smul_smul]; abel
      rw [hlin]
      exact (convex_ball (0 : E) (11 / 2)) ha_mem hb_mem (by linarith only [hθ1]) hθ0 (by ring)
    let φ : ℝ → ℝ := fun s ↦ (s ^ m)⁻¹ * (h (q₀ + s • w) - h q₀)
    have hderiv : ∀ s ∈ Icc a' b', HasDerivAt φ 0 s := fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_min zero_lt_one ht) hs.1
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hmem := hseg s hs
      have hd_h : HasFDerivAt h (fderiv ℝ h (q₀ + s • w)) (q₀ + s • w) :=
        (((hh _ hmem).1.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hd_ray : HasDerivAt (fun r : ℝ ↦ q₀ + r • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add q₀
      have hd_val : HasDerivAt (fun r : ℝ ↦ h (q₀ + r • w) - h q₀)
          (⟪w, ∇ h (q₀ + s • w)⟫_ℝ) s := by
        rw [inner_gradient_eq_fderiv]
        exact (hd_h.comp_hasDerivAt s hd_ray).sub_const (h q₀)
      have hprod := ((hasDerivAt_pow m s).inv (pow_ne_zero m hs_ne)).mul hd_val
      have hzero_d : (-((m : ℝ) * s ^ (m - 1)) / (s ^ m) ^ 2) * (h (q₀ + s • w) - h q₀) +
          (s ^ m)⁻¹ * ⟪w, ∇ h (q₀ + s • w)⟫_ℝ = 0 := by
        have he := hEuler_all (q₀ + s • w) hmem
        rw [add_sub_cancel_left, real_inner_smul_left] at he
        have hw_in : ⟪w, ∇ h (q₀ + s • w)⟫_ℝ =
            s⁻¹ * ((m : ℝ) * (h (q₀ + s • w) - h q₀)) := by
          field_simp [hs_ne]; linarith only [he]
        rw [hw_in]
        have hpow : s * s ^ (m - 1) = s ^ m := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          simp [pow_succ']
        have hsm_ne : s ^ m ≠ 0 := pow_ne_zero m hs_ne
        field_simp [hs_ne, hsm_ne]
        rw [mul_comm (s ^ (m - 1)) s, hpow]; ring
      change HasDerivAt φ
        ((-((m : ℝ) * s ^ (m - 1)) / (s ^ m) ^ 2) * (h (q₀ + s • w) - h q₀) +
          (s ^ m)⁻¹ * ⟪w, ∇ h (q₀ + s • w)⟫_ℝ) s at hprod
      rwa [hzero_d] at hprod
    obtain ⟨_, -, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hab
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    have hφ_eq : φ b' = φ a' := by
      have hsub0 : φ b' - φ a' = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_pos.mpr hab).ne'
      linarith only [hsub0]
    have hφ_t1 : φ t = φ 1 := by
      dsimp only [a', b'] at hφ_eq
      rcases le_total 1 t with hle | hle
      · rwa [max_eq_right hle, min_eq_left hle] at hφ_eq
      · rw [max_eq_left hle, min_eq_right hle] at hφ_eq; exact hφ_eq.symm
    dsimp only [φ] at hφ_t1
    rw [one_pow, inv_one, one_mul, one_smul] at hφ_t1
    have htm_ne : t ^ m ≠ 0 := pow_ne_zero m ht.ne'
    calc h (q₀ + t • w) - h q₀
        = t ^ m * ((t ^ m)⁻¹ * (h (q₀ + t • w) - h q₀)) := by field_simp [htm_ne]
      _ = t ^ m * (h (q₀ + w) - h q₀) := by rw [hφ_t1]

private lemma harmonic_homog_grad_of_val {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h (ball 0 (11 / 2)))
    {q₀ : EuclideanSpace ℝ (Fin d)} {m : ℕ} (hm1 : 1 ≤ m)
    (hval : ∀ (w : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t →
      q₀ + w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      q₀ + t • w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      h (q₀ + t • w) - h q₀ = t ^ m * (h (q₀ + w) - h q₀)) :
    ∀ (w : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t →
      q₀ + w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      q₀ + t • w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      ∇ h (q₀ + t • w) = t ^ (m - 1) • ∇ h (q₀ + w) := by
  intro w t ht hw htw
  apply ext_inner_left ℝ
  intro v
  have hd_ray1 : HasDerivAt (fun s : ℝ ↦ q₀ + t • (w + s • v)) (t • v) 0 := by
    have hlin : (fun s : ℝ ↦ q₀ + t • (w + s • v)) =
        (fun s : ℝ ↦ (q₀ + t • w) + s • (t • v)) :=
      funext fun s ↦ by rw [smul_add, smul_comm, add_assoc]
    rw [hlin]
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (t • v)).const_add (q₀ + t • w)
  have hd_ray2 : HasDerivAt (fun s : ℝ ↦ q₀ + (w + s • v)) v 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w).const_add q₀
  have h1 : ∀ᶠ s : ℝ in 𝓝 0,
      q₀ + (w + s • v) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) := by
    have hmem : ∀ᶠ y in 𝓝 (q₀ + (w + (0 : ℝ) • v)),
        y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) := by
      rw [zero_smul, add_zero]; exact isOpen_ball.mem_nhds hw
    exact hd_ray2.continuousAt.eventually hmem
  have h2 : ∀ᶠ s : ℝ in 𝓝 0,
      q₀ + t • (w + s • v) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) := by
    have hmem : ∀ᶠ y in 𝓝 (q₀ + t • (w + (0 : ℝ) • v)),
        y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) := by
      rw [zero_smul, add_zero]; exact isOpen_ball.mem_nhds htw
    exact hd_ray1.continuousAt.eventually hmem
  have hev : (fun s : ℝ ↦ h (q₀ + t • (w + s • v)) - h q₀) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ t ^ m * (h (q₀ + (w + s • v)) - h q₀)) := by
    filter_upwards [h1, h2] with s hs1 hs2
    exact hval (w + s • v) t ht hs1 hs2
  have hd_L : HasDerivAt (fun s : ℝ ↦ h (q₀ + t • (w + s • v)) - h q₀)
      (t * ⟪v, ∇ h (q₀ + t • w)⟫_ℝ) 0 := by
    have h0 : q₀ + t • (w + (0 : ℝ) • v) = q₀ + t • w := by simp
    have hd_h : HasFDerivAt h (fderiv ℝ h (q₀ + t • w))
        (q₀ + t • (w + (0 : ℝ) • v)) := by
      rw [h0]
      exact (((hh _ htw).1.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := (hd_h.comp_hasDerivAt 0 hd_ray1).sub_const (h q₀)
    have hval' : fderiv ℝ h (q₀ + t • w) (t • v) =
        t * ⟪v, ∇ h (q₀ + t • w)⟫_ℝ := by
      rw [← inner_gradient_eq_fderiv, real_inner_smul_left]
    rwa [hval'] at hcomp
  have hd_R : HasDerivAt (fun s : ℝ ↦ t ^ m * (h (q₀ + (w + s • v)) - h q₀))
      (t ^ m * ⟪v, ∇ h (q₀ + w)⟫_ℝ) 0 := by
    have h0 : q₀ + (w + (0 : ℝ) • v) = q₀ + w := by simp
    have hd_h : HasFDerivAt h (fderiv ℝ h (q₀ + w)) (q₀ + (w + (0 : ℝ) • v)) := by
      rw [h0]
      exact (((hh _ hw).1.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := ((hd_h.comp_hasDerivAt 0 hd_ray2).sub_const (h q₀)).const_mul (t ^ m)
    rwa [← inner_gradient_eq_fderiv] at hcomp
  have heq := (hd_L.congr_of_eventuallyEq hev.symm).unique hd_R
  rw [real_inner_smul_right]
  have hpow : t * t ^ (m - 1) = t ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ']
  exact mul_left_cancel₀ ht.ne' (by rw [heq, ← mul_assoc, hpow])

private lemma harmonic_deg_one_grad_ne_zero {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HarmonicOnNhd h (ball 0 (11 / 2))) (h0 : h 0 = 0)
    (h4 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4))
    {q₀ : EuclideanSpace ℝ (Fin d)} (hq₀ : q₀ ∈ closedBall 0 1)
    (hEuler : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2),
      ⟪y - q₀, ∇ h y⟫_ℝ = (1 : ℝ) * (h y - h q₀))
    (hHomog : ∀ (w : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t →
      q₀ + w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      q₀ + t • w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      ∇ h (q₀ + t • w) = t ^ (1 - 1) • ∇ h (q₀ + w)) :
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2), ∇ h y ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hq₀_in : q₀ ∈ ball (0 : E) (11 / 2) := closedBall_subset_ball (by norm_num) hq₀
  have hconst_grad : ∀ y ∈ ball (0 : E) (11 / 2), ∇ h y = ∇ h q₀ := fun y hy ↦ by
    have hseq : ∀ n : ℕ, ∇ h (q₀ + (1 / ((n : ℝ) + 1)) • (y - q₀)) = ∇ h y := by
      intro n
      have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hseg : q₀ + (1 / ((n : ℝ) + 1)) • (y - q₀) ∈ ball (0 : E) (11 / 2) := by
        have hlin : q₀ + (1 / ((n : ℝ) + 1)) • (y - q₀) =
            (1 - 1 / ((n : ℝ) + 1)) • q₀ + (1 / ((n : ℝ) + 1)) • y := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [hlin]
        exact (convex_ball (0 : E) (11 / 2)) hq₀_in hy (by linarith only [ht1]) ht.le (by ring)
      simpa using
        hHomog (y - q₀) (1 / ((n : ℝ) + 1)) ht (by simpa using hy) (by simpa using hseg)
    have hcont : ContinuousAt (∇ h) q₀ :=
      hh.gradient.continuousOn.continuousAt (isOpen_ball.mem_nhds hq₀_in)
    have hray_lim : Tendsto
        (fun n : ℕ ↦ q₀ + (1 / ((n : ℝ) + 1)) • (y - q₀)) atTop (𝓝 q₀) := by
      have h1 := (tendsto_const_nhds (x := q₀)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (y - q₀))
      simpa only [zero_smul, add_zero] using h1
    exact (tendsto_nhds_unique (hcont.tendsto.comp hray_lim)
      (tendsto_const_nhds.congr fun n ↦ (hseq n).symm)).symm
  intro y hy hgy0
  have hgrad0 : ∀ z ∈ ball (0 : E) (11 / 2), ∇ h z = 0 := fun z hz ↦ by
    rw [hconst_grad z hz, ← hconst_grad y hy, hgy0]
  exact harmonic_not_const_on_ball hh h0 h4 (by norm_num : (0 : ℝ) < 4)
    (ball_subset_ball (by norm_num)) fun z hz ↦ by
      have hz' := ball_subset_ball (by norm_num : (4 : ℝ) ≤ 11 / 2) hz
      have he1 := hEuler z hz'; have he2 := hEuler 0 (mem_ball_self (by norm_num))
      rw [hgrad0 z hz', inner_zero_right, one_mul] at he1
      rw [hgrad0 0 (mem_ball_self (by norm_num)), inner_zero_right, one_mul] at he2
      linarith only [he1, he2]

private lemma harmonic_multi_center_trans_inv {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HarmonicOnNhd h (ball 0 (11 / 2))) (h0 : h 0 = 0)
    (h4 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4))
    {q : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {Λ : Fin (d - 1) → ℝ}
    (hq : ∀ i, q i ∈ closedBall 0 1) {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ j : Fin (d - 2), ∀ c : Fin j.val → ℝ,
      γ ≤ ‖(q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) -
        ∑ l : Fin j.val, c l • (q ⟨l.val + 1, by omega⟩ - q ⟨0, by omega⟩)‖)
    (hEuler : ∀ i, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
      ⟪y - q i, ∇ h y⟫_ℝ = Λ i * (h y - h (q i)))
    {u : Fin (d - (d - 2)) → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (hu_orth : ∀ j : Fin (d - 2),
      normalProjCLM u (q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) = 0)
    {m : ℕ} (hm2 : 2 ≤ m)
    (hE0 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2),
      ⟪y - q ⟨0, by omega⟩, ∇ h y⟫_ℝ = (m : ℝ) * (h y - h (q ⟨0, by omega⟩)))
    (hHom0 : ∀ (w : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t →
      q ⟨0, by omega⟩ + w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      q ⟨0, by omega⟩ + t • w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      h (q ⟨0, by omega⟩ + t • w) - h (q ⟨0, by omega⟩) =
        t ^ m * (h (q ⟨0, by omega⟩ + w) - h (q ⟨0, by omega⟩)) ∧
      ∇ h (q ⟨0, by omega⟩ + t • w) = t ^ (m - 1) • ∇ h (q ⟨0, by omega⟩ + w)) :
    ∀ v : EuclideanSpace ℝ (Fin d), normalProjCLM u v = 0 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2), ⟪v, ∇ h y⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let q₀ := q ⟨0, by omega⟩
  have hq₀_norm : ‖q₀‖ ≤ 1 := mem_closedBall_zero_iff.mp (hq ⟨0, by omega⟩)
  have hdir0 : ∀ i : Fin (d - 1), ∀ y ∈ ball (0 : E) (11 / 2),
      ⟪q i - q₀, ∇ h y⟫_ℝ = 0 := fun i ↦ by
    obtain ⟨m_i, hm_i1, -, hEi, -⟩ :=
      harmonic_euler_nat_degree_and_osc hd hh h0 h4 (hq i) (hEuler i)
    have hdiff : ∀ y ∈ ball (0 : E) (11 / 2),
        ⟪q i - q₀, ∇ h y⟫_ℝ =
          ((m : ℝ) - m_i) * (h y - h q₀) + (m_i : ℝ) * (h (q i) - h q₀) := fun y hy ↦ by
      have hsub : ⟪q i - q₀, ∇ h y⟫_ℝ =
          ⟪y - q₀, ∇ h y⟫_ℝ - ⟪y - q i, ∇ h y⟫_ℝ := by
        rw [← inner_sub_left]; congr 1; abel
      rw [hsub, hE0 y hy, hEi y hy]; ring
    have hray : ∀ (w : E) (t : ℝ), w ∈ ball (0 : E) 1 → 0 < t → t ≤ 1 →
        t ^ (m - 1) * ⟪q i - q₀, ∇ h (q₀ + w)⟫_ℝ =
          ((m : ℝ) - m_i) * t ^ m * (h (q₀ + w) - h q₀) +
            (m_i : ℝ) * (h (q i) - h q₀) := fun w t hw ht ht1 ↦ by
      have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hqw : q₀ + w ∈ ball (0 : E) (11 / 2) := by
        rw [mem_ball_zero_iff]
        exact (norm_add_le q₀ w).trans_lt (by linarith only [hq₀_norm, hw_norm])
      have hqtw : q₀ + t • w ∈ ball (0 : E) (11 / 2) := by
        rw [mem_ball_zero_iff]
        have hsn : ‖t • w‖ = t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
        exact (norm_add_le q₀ (t • w)).trans_lt
          (by nlinarith only [hq₀_norm, hw_norm, ht, ht1, hsn])
      obtain ⟨hv, hg⟩ := hHom0 w t ht hqw hqtw
      have hd' := hdiff (q₀ + t • w) hqtw
      rw [hg, real_inner_smul_right, hv] at hd'
      linarith only [hd']
    have hhq_eq : h (q i) = h q₀ := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (m - 1)) atTop (𝓝 0) := by
        simpa only [zero_pow (show m - 1 ≠ 0 by omega)] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (m - 1)
      have h2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ m) atTop (𝓝 0) := by
        simpa only [zero_pow (show m ≠ 0 by omega)] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow m
      have hlim : Tendsto (fun n : ℕ ↦
          (1 / ((n : ℝ) + 1)) ^ (m - 1) * ⟪q i - q₀, ∇ h (q₀ + 0)⟫_ℝ -
          ((m : ℝ) - m_i) * (1 / ((n : ℝ) + 1)) ^ m * (h (q₀ + 0) - h q₀))
          atTop (𝓝 0) := by
        simpa only [zero_mul, mul_zero, sub_zero] using
          (h1.mul_const ⟪q i - q₀, ∇ h (q₀ + 0)⟫_ℝ).sub
            ((h2.const_mul ((m : ℝ) - m_i)).mul_const (h (q₀ + 0) - h q₀))
      have hconst : ∀ n : ℕ,
          (1 / ((n : ℝ) + 1)) ^ (m - 1) * ⟪q i - q₀, ∇ h (q₀ + 0)⟫_ℝ -
          ((m : ℝ) - m_i) * (1 / ((n : ℝ) + 1)) ^ m * (h (q₀ + 0) - h q₀) =
          (m_i : ℝ) * (h (q i) - h q₀) := fun n ↦ by
        have h := hray 0 (1 / ((n : ℝ) + 1)) (mem_ball_self zero_lt_one) (by positivity)
          (div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
        exact sub_eq_of_eq_add' h
      have h0' : (m_i : ℝ) * (h (q i) - h q₀) = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hlim
      have hmi_pos : (0 : ℝ) < (m_i : ℝ) := by exact_mod_cast hm_i1
      linarith only [(mul_eq_zero.mp h0').resolve_left hmi_pos.ne']
    have hball1 : ∀ w ∈ ball (0 : E) 1, ⟪q i - q₀, ∇ h (q₀ + w)⟫_ℝ = 0 := by
      intro w hw
      have hstep : ∀ n : ℕ, ⟪q i - q₀, ∇ h (q₀ + w)⟫_ℝ =
          ((m : ℝ) - m_i) * (1 / ((n : ℝ) + 1)) * (h (q₀ + w) - h q₀) := fun n ↦ by
        have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h := hray w (1 / ((n : ℝ) + 1)) hw ht
          (div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
        rw [hhq_eq, sub_self, mul_zero, add_zero] at h
        have hpow : (1 / ((n : ℝ) + 1)) ^ m =
            (1 / ((n : ℝ) + 1)) ^ (m - 1) * (1 / ((n : ℝ) + 1)) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          simp [pow_succ]
        rw [hpow] at h
        exact mul_left_cancel₀ (pow_ne_zero _ ht.ne') (by rw [h]; ac_rfl)
      have hlim : Tendsto (fun n : ℕ ↦
          ((m : ℝ) - m_i) * (1 / ((n : ℝ) + 1)) * (h (q₀ + w) - h q₀)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
            ((m : ℝ) - m_i)).mul_const (h (q₀ + w) - h q₀))
      exact tendsto_nhds_unique (tendsto_const_nhds.congr hstep) hlim
    have hA :
        AnalyticOnNhd ℝ (fun y : E ↦ ⟪q i - q₀, ∇ h y⟫_ℝ) (ball 0 (11 / 2)) := by
      have heq : (fun y : E ↦ ⟪q i - q₀, ∇ h y⟫_ℝ) =
          ∑ k : Fin d, fun y : E ↦ (EuclideanSpace.proj k (∇ h y)) * (q i - q₀) k := by
        ext y; rw [PiLp.inner_apply, Finset.sum_apply]; rfl
      rw [heq]
      exact Finset.analyticOnNhd_sum Finset.univ fun k _ y hy ↦
        (((EuclideanSpace.proj k).analyticAt _).comp (hh.gradient.analyticOnNhd y hy)).mul
          analyticAt_const
    have hev :
        (fun y : E ↦ ⟪q i - q₀, ∇ h y⟫_ℝ) =ᶠ[𝓝 q₀] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with y hy
      have hw : y - q₀ ∈ ball (0 : E) 1 := by simpa [mem_ball, dist_eq_norm] using hy
      simpa using hball1 (y - q₀) hw
    exact hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : E) (11 / 2)).isPreconnected
      (closedBall_subset_ball (by norm_num) (hq ⟨0, by omega⟩)) hev
  let w_vec : Fin (d - 2) → E := fun j ↦ q ⟨j.val + 1, by omega⟩ - q₀
  have hli : LinearIndependent ℝ w_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne; push Not at hne
    let S : Finset (Fin (d - 2)) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hSne : S.Nonempty := by obtain ⟨j, hj⟩ := hne; exact ⟨j, by simp [S, hj]⟩
    let j_max := S.max' hSne
    have hcj_ne : c j_max ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hzero_gt : ∀ k : Fin (d - 2), j_max < k → c k = 0 := fun k hk ↦ by
      by_contra hck
      exact not_le_of_gt hk
        (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩))
    let c' : Fin j_max.val → ℝ := fun l ↦ -(c ⟨l.val, lt_trans l.isLt j_max.isLt⟩ / c j_max)
    have hcomb : w_vec j_max -
        ∑ l : Fin j_max.val, c' l • w_vec ⟨l.val, lt_trans l.isLt j_max.isLt⟩ = 0 := by
      let T : Finset (Fin (d - 2)) := Finset.univ.filter fun k ↦ k.val < j_max.val
      have h1 : ∑ k : Fin (d - 2), c k • w_vec k =
          c j_max • w_vec j_max + ∑ k ∈ T, c k • w_vec k := by
        symm
        rw [← Finset.sum_insert (f := fun k ↦ c k • w_vec k)
          (show j_max ∉ T by simp [T])]
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hgt : j_max < k := by
          by_contra hle; push Not at hle
          rcases hle.eq_or_lt with rfl | hlt
          · exact hk (Finset.mem_insert_self _ _)
          · exact hk (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
        rw [hzero_gt k hgt, zero_smul]
      have h2 : ∑ k ∈ T, c k • w_vec k =
          ∑ l : Fin j_max.val,
            c ⟨l.val, lt_trans l.isLt j_max.isLt⟩ • w_vec ⟨l.val, lt_trans l.isLt j_max.isLt⟩ :=
        (Finset.sum_bij
          (fun (l : Fin j_max.val) _ ↦ (⟨l.val, lt_trans l.isLt j_max.isLt⟩ : Fin (d - 2)))
          (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun l₁ _ l₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [h1, h2] at hc
      have hsc := congrArg ((c j_max)⁻¹ • ·) hc
      simp only [smul_zero, smul_add, smul_smul, inv_mul_cancel₀ hcj_ne, one_smul,
        Finset.smul_sum] at hsc
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      convert hsc using 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [c']; rw [neg_smul, neg_neg, div_eq_inv_mul]
    have hge := hsep j_max c'
    have hzero_v : q ⟨j_max.val + 1, by omega⟩ - q ⟨0, by omega⟩ -
        ∑ l : Fin j_max.val, c' l • (q ⟨l.val + 1, by omega⟩ - q ⟨0, by omega⟩) = 0 := hcomb
    rw [hzero_v, norm_zero] at hge
    linarith only [hγ, hge]
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range w_vec)
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have horth_of_np : ∀ x : E, normalProjCLM u x = 0 → x ∈ Uᗮ := fun x hx ↦ by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction (p := fun z _ ↦ ⟪z, x⟫_ℝ = 0) ?_
      (inner_zero_left _) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hz
    rintro _ ⟨a, rfl⟩
    have h0' := congrArg (fun z ↦ ⟪u a, z⟫_ℝ) hx
    rw [normalProjCLM_apply, inner_zero_right, inner_sum] at h0'
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by
      rw [real_inner_smul_right, hu.2 hba.symm, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ a) h),
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu.1 a, one_pow, mul_one] at h0'
    exact h0'
  have hW_le : W ≤ Uᗮ := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact horth_of_np (w_vec j) (hu_orth j)
  have hfinW : Module.finrank ℝ W = d - 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfinU : Module.finrank ℝ U = d - (d - 2) := by
    rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  have hadd := Submodule.finrank_add_finrank_orthogonal U
  rw [finrank_euclideanSpace_fin, hfinU] at hadd
  have hW_eq : W = Uᗮ := Submodule.eq_of_le_of_finrank_eq hW_le (by omega)
  intro v hv y hy
  have hv_mem : v ∈ W := hW_eq ▸ horth_of_np v hv
  refine Submodule.span_induction (p := fun v _ ↦ ⟪v, ∇ h y⟫_ℝ = 0) ?_
    (inner_zero_left _) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv_mem
  rintro _ ⟨j, rfl⟩
  exact hdir0 ⟨j.val + 1, by omega⟩ y hy

private lemma polar_decomp_two_frame {d : ℕ} (hd : 2 ≤ d)
    {u : Fin (d - (d - 2)) → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    {z : EuclideanSpace ℝ (Fin d)} (hw_pos : 0 < ‖normalProjCLM u z‖) :
    ∃ θ : ℝ, normalProjCLM u z = ‖normalProjCLM u z‖ •
      (Real.cos θ • u ⟨0, by omega⟩ + Real.sin θ • u ⟨1, by omega⟩) := by
  let E := EuclideanSpace ℝ (Fin d)
  let w := normalProjCLM u z
  let u₀ := u ⟨0, by omega⟩; let u₁ := u ⟨1, by omega⟩
  have hu₀_n : ‖u₀‖ = 1 := hu.1 ⟨0, by omega⟩
  have hu₁_n : ‖u₁‖ = 1 := hu.1 ⟨1, by omega⟩
  have hu₀₁ : ⟪u₀, u₁⟫_ℝ = 0 :=
    hu.2 fun h ↦ by have hv := congrArg Fin.val h; norm_num at hv
  have hw_span : w = ⟪u₀, w⟫_ℝ • u₀ + ⟪u₁, w⟫_ℝ • u₁ := by
    have h1 : w = normalProjCLM u w := (normalProjCLM_idem hu z).symm
    conv_lhs => rw [h1, normalProjCLM_apply]
    have hpair :
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (d - (d - 2)))) = Finset.univ := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha | ha
      · exact Or.inl (Fin.ext ha)
      · exact Or.inr (Fin.ext ha)
    rw [← hpair, Finset.sum_pair (fun h ↦ by have hv := congrArg Fin.val h; norm_num at hv)]
  let c₀ := ⟪u₀, w⟫_ℝ / ‖w‖; let s₀ := ⟪u₁, w⟫_ℝ / ‖w‖
  have hcs1 : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    have hnsq : ‖w‖ ^ 2 = ⟪u₀, w⟫_ℝ ^ 2 + ⟪u₁, w⟫_ℝ ^ 2 := by
      conv_lhs => rw [hw_span]
      rw [norm_add_sq_real, norm_smul, norm_smul, hu₀_n, hu₁_n, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hu₀₁, mul_zero, mul_zero, mul_zero,
        add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    dsimp only [c₀, s₀]
    rw [div_pow, div_pow, ← add_div, ← hnsq, div_self (pow_ne_zero 2 hw_pos.ne')]
  have hc_le : |c₀| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith only [hcs1, sq_nonneg s₀]
  let θ : ℝ := if 0 ≤ s₀ then Real.arccos c₀ else -Real.arccos c₀
  have hcosθ : Real.cos θ = c₀ := by
    dsimp only [θ]; split_ifs
    · exact Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
  have hsinθ : Real.sin θ = s₀ := by
    have hsq := Real.sin_arccos c₀
    have hs2 : 1 - c₀ ^ 2 = s₀ ^ 2 := by linarith only [hcs1]
    dsimp only [θ]; split_ifs with hs
    · rw [hsq, hs2, Real.sqrt_sq hs]
    · push Not at hs
      rw [Real.sin_neg, hsq, hs2, Real.sqrt_sq_eq_abs, abs_of_neg hs, neg_neg]
  refine ⟨θ, ?_⟩
  rw [hcosθ, hsinθ, smul_add, smul_smul, smul_smul]
  dsimp only [c₀, s₀]
  rw [mul_div_cancel₀ _ hw_pos.ne', mul_div_cancel₀ _ hw_pos.ne']
  exact hw_span

private lemma harmonic_trans_inv_of_dir_zero {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h (ball 0 (11 / 2)))
    {u : Fin (d - (d - 2)) → EuclideanSpace ℝ (Fin d)}
    (hinv : ∀ v : EuclideanSpace ℝ (Fin d), normalProjCLM u v = 0 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2), ⟪v, ∇ h y⟫_ℝ = 0) :
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2), ∀ v : EuclideanSpace ℝ (Fin d),
      normalProjCLM u v = 0 → y + v ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      h (y + v) = h y ∧ ∇ h (y + v) = ∇ h y := by
  let E := EuclideanSpace ℝ (Fin d)
  have hval : ∀ y ∈ ball (0 : E) (11 / 2), ∀ v : E, normalProjCLM u v = 0 →
      y + v ∈ ball (0 : E) (11 / 2) → h (y + v) = h y := fun y hy v hv hyv ↦ by
    have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ h (y + t • v)) 0 s := fun s hs ↦ by
      have hseg : y + s • v ∈ ball (0 : E) (11 / 2) := by
        have hlin : y + s • v = (1 - s) • y + s • (y + v) := by
          rw [smul_add, sub_smul, one_smul]; abel
        rw [hlin]
        exact (convex_ball (0 : E) (11 / 2)) hy hyv (by linarith only [hs.2]) hs.1 (by ring)
      have hd_h := (((hh _ hseg).1.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hd_ray : HasDerivAt (fun t : ℝ ↦ y + t • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add y
      have h1 := hd_h.comp_hasDerivAt s hd_ray
      rw [← inner_gradient_eq_fderiv, hinv v hv _ hseg] at h1
      exact h1
    obtain ⟨_, -, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ h (y + t • v))
      (fun _ ↦ 0) zero_lt_one (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hc
    linarith only [hc]
  intro y hy v hv hyv
  refine ⟨hval y hy v hv hyv, ?_⟩
  have hnhds : (fun z ↦ h (z + v)) =ᶠ[𝓝 y] h := by
    filter_upwards [isOpen_ball.mem_nhds hy,
      (continuous_id.add continuous_const).continuousAt.eventually (isOpen_ball.mem_nhds hyv)]
      with z hz1 hz2
    exact hval z hz1 v hv hz2
  have hd1 : HasFDerivAt (fun z ↦ h (z + v)) (fderiv ℝ h (y + v)) y := by
    have hd_h := (((hh _ hyv).1.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [Function.comp_def] using hd_h.comp y ((hasFDerivAt_id y).add_const v)
  have hd2 : HasFDerivAt h (fderiv ℝ h y) y :=
    (((hh _ hy).1.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  apply (toDual ℝ E).injective
  rw [toDual_gradient, toDual_gradient]
  exact (hd1.congr_of_eventuallyEq hnhds.symm).unique hd2

private lemma harmonic_two_plane_laplacian_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h (ball 0 (11 / 2)))
    {u : Fin (d - (d - 2)) → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (hinv : ∀ v : EuclideanSpace ℝ (Fin d), normalProjCLM u v = 0 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2), ⟪v, ∇ h y⟫_ℝ = 0) :
    ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2),
      fderiv ℝ (fderiv ℝ h) z (u ⟨0, by omega⟩) (u ⟨0, by omega⟩) +
      fderiv ℝ (fderiv ℝ h) z (u ⟨1, by omega⟩) (u ⟨1, by omega⟩) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let s_idx : Set (Fin d) := {i | i.val < 2}
  let v_ext : Fin d → E := fun i ↦ if hi : i.val < 2 then u ⟨i.val, by omega⟩ else 0
  have hv_ext_orth : Orthonormal ℝ (s_idx.domRestrict v_ext) := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hne ↦ ?_⟩
    · have hi' : i.val < 2 := hi
      change ‖v_ext i‖ = 1
      simp only [v_ext, hi', ↓reduceDIte]; exact hu.1 ⟨i.val, by omega⟩
    · have hi₁' : i₁.val < 2 := hi₁; have hi₂' : i₂.val < 2 := hi₂
      change ⟪v_ext i₁, v_ext i₂⟫_ℝ = 0
      simp only [v_ext, hi₁', hi₂', ↓reduceDIte]
      have hne' :
          (⟨i₁.val, by omega⟩ : Fin (d - (d - 2))) ≠ ⟨i₂.val, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; exact hne (Subtype.ext (Fin.ext hv))
      exact hu.2 hne'
  obtain ⟨b, hb⟩ := hv_ext_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0 : b ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
    have h1 := hb ⟨0, by omega⟩ (by change 0 < 2; omega)
    simp only [v_ext, show (0 : ℕ) < 2 by omega, ↓reduceDIte] at h1; exact h1
  have hb1 : b ⟨1, by omega⟩ = u ⟨1, by omega⟩ := by
    have h1 := hb ⟨1, by omega⟩ (by change 1 < 2; omega)
    simp only [v_ext, show (1 : ℕ) < 2 by omega, ↓reduceDIte] at h1; exact h1
  intro z hz
  have hΔ0 : Δ h z = 0 := (hh z hz).2.self_of_nhds
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ h) z :=
    ((hh z hz).1.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff2] at hΔ0
  have hfd_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y ↦ fderiv ℝ h y v) z v = fderiv ℝ (fderiv ℝ h) z v v := fun v ↦ by
    have h1 := hdiff2.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    rw [h1.fderiv]
    change fderiv ℝ h z 0 + fderiv ℝ (fderiv ℝ h) z v v = fderiv ℝ (fderiv ℝ h) z v v
    rw [map_zero, zero_add]
  have hΔ1 : ∑ i : Fin d, fderiv ℝ (fderiv ℝ h) z (b i) (b i) = 0 := by
    rw [← hΔ0]; exact Finset.sum_congr rfl fun i _ ↦ (hfd_eq (b i)).symm
  have hge2 : ∀ i : Fin d, ¬ i.val < 2 →
      fderiv ℝ (fderiv ℝ h) z (b i) (b i) = 0 := fun i hi ↦ by
    have hnp0 : normalProjCLM u (b i) = 0 := by
      rw [normalProjCLM_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have ha : a.val < 2 := by omega
      have heq_a : u a = b ⟨a.val, by omega⟩ := by
        have h1 := hb ⟨a.val, by omega⟩ (by change a.val < 2; omega)
        simp only [v_ext, ha, ↓reduceDIte] at h1; exact h1.symm
      have hbi : ⟪u a, b i⟫_ℝ = 0 := by
        rw [heq_a]
        exact b.orthonormal.2 fun h ↦ hi (by have := congrArg Fin.val h; dsimp at this; omega)
      rw [hbi, zero_smul]
    have hev : (fun w ↦ fderiv ℝ h w (b i)) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [← inner_gradient_eq_fderiv]; exact hinv (b i) hnp0 w hw
    have hd1 : HasFDerivAt (fun w ↦ fderiv ℝ h w (b i))
        (fderiv ℝ h z ∘SL 0 + (fderiv ℝ (fderiv ℝ h) z).flip (b i)) z :=
      hdiff2.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) z)
    have h0' := (hd1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (0 : ℝ) z)
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (b i)) h0'
    change fderiv ℝ h z 0 + fderiv ℝ (fderiv ℝ h) z (b i) (b i) = 0 at hval
    rw [map_zero, zero_add] at hval
    exact hval
  have hsum2 : ∑ i : Fin d, fderiv ℝ (fderiv ℝ h) z (b i) (b i) =
      fderiv ℝ (fderiv ℝ h) z (u ⟨0, by omega⟩) (u ⟨0, by omega⟩) +
      fderiv ℝ (fderiv ℝ h) z (u ⟨1, by omega⟩) (u ⟨1, by omega⟩) := by
    have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)).sum
        (fun i ↦ fderiv ℝ (fderiv ℝ h) z (b i) (b i)) =
        fderiv ℝ (fderiv ℝ h) z (u ⟨0, by omega⟩) (u ⟨0, by omega⟩) +
        fderiv ℝ (fderiv ℝ h) z (u ⟨1, by omega⟩) (u ⟨1, by omega⟩) := by
      rw [Finset.sum_pair (fun h ↦ by have hv := congrArg Fin.val h; norm_num at hv), hb0, hb1]
    rw [← hpair]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hge2 i fun hlt ↦ hi ?_).symm
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0' | h1'
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0'))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1')))
  linarith only [hΔ1, hsum2]

private lemma harmonic_homog_two_plane_rigidity {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HarmonicOnNhd h (ball 0 (11 / 2))) (h0 : h 0 = 0)
    (h4 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4))
    {q₀ : EuclideanSpace ℝ (Fin d)} (hq₀ : q₀ ∈ closedBall 0 1) {m : ℕ} (hm2 : 2 ≤ m)
    (hEuler : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2),
      ⟪y - q₀, ∇ h y⟫_ℝ = (m : ℝ) * (h y - h q₀))
    (hHomog : ∀ (w : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t →
      q₀ + w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      q₀ + t • w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) →
      h (q₀ + t • w) - h q₀ = t ^ m * (h (q₀ + w) - h q₀) ∧
      ∇ h (q₀ + t • w) = t ^ (m - 1) • ∇ h (q₀ + w))
    {u : Fin (d - (d - 2)) → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (hinv : ∀ v : EuclideanSpace ℝ (Fin d), normalProjCLM u v = 0 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2), ⟪v, ∇ h y⟫_ℝ = 0) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
      0 < ‖normalProjCLM u (y - q₀)‖ → ∇ h y ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hq₀_norm : ‖q₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hq₀
  have htrans := harmonic_trans_inv_of_dir_zero hh hinv
  have h2d_lap := harmonic_two_plane_laplacian_eq_zero hd hh hu hinv
  let u₀ : E := u ⟨0, by omega⟩; let u₁ : E := u ⟨1, by omega⟩
  have hu₀_n : ‖u₀‖ = 1 := hu.1 ⟨0, by omega⟩
  have hu₁_n : ‖u₁‖ = 1 := hu.1 ⟨1, by omega⟩
  have hu₀₁ : ⟪u₀, u₁⟫_ℝ = 0 :=
    hu.2 fun h ↦ by have hv := congrArg Fin.val h; norm_num at hv
  let γ : ℝ → E := fun θ ↦ q₀ + Real.cos θ • u₀ + Real.sin θ • u₁
  let γ' : ℝ → E := fun θ ↦ -(Real.sin θ) • u₀ + Real.cos θ • u₁
  have hγ_sub : ∀ θ : ℝ, γ θ - q₀ = Real.cos θ • u₀ + Real.sin θ • u₁ := by
    intro θ; dsimp only [γ]; abel
  have hγ_norm_sub : ∀ θ : ℝ, ‖γ θ - q₀‖ = 1 := fun θ ↦ by
    have hsq : ‖Real.cos θ • u₀ + Real.sin θ • u₁‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu₀_n, hu₁_n, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hu₀₁, mul_zero, mul_zero, mul_zero,
        add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    rw [hγ_sub θ]
    rcases sq_eq_one_iff.mp hsq with h1 | h2
    · exact h1
    · linarith only [norm_nonneg (Real.cos θ • u₀ + Real.sin θ • u₁), h2]
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ ball (0 : E) (11 / 2) := fun θ ↦ by
    rw [mem_ball_zero_iff]
    have htri : ‖γ θ‖ ≤ ‖γ θ - q₀‖ + ‖q₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (γ θ - q₀) q₀
    linarith only [htri, hγ_norm_sub θ, hq₀_norm]
  let Φ : ℝ → ℝ := fun θ ↦ h (γ θ) - h q₀
  let Ψ : ℝ → ℝ := fun θ ↦ fderiv ℝ h (γ θ) (γ' θ)
  let E_ang : ℝ → ℝ := fun θ ↦ (m : ℝ) ^ 2 * (Φ θ) ^ 2 + (Ψ θ) ^ 2
  have hE_deriv : ∀ θ : ℝ, HasDerivAt E_ang 0 θ := fun θ ↦ by
    have hγ_d : HasDerivAt γ (γ' θ) θ := by
      have h1 := (((Real.hasDerivAt_cos θ).smul_const u₀).const_add q₀).fun_add
        ((Real.hasDerivAt_sin θ).smul_const u₁)
      simpa only [← neg_smul] using h1
    have hγ'_d : HasDerivAt γ' (-(γ θ - q₀)) θ := by
      have h1 := (((Real.hasDerivAt_sin θ).fun_neg).smul_const u₀).fun_add
        ((Real.hasDerivAt_cos θ).smul_const u₁)
      have heq : -(Real.cos θ) • u₀ + -(Real.sin θ) • u₁ = -(γ θ - q₀) := by
        rw [hγ_sub θ]; simp only [neg_smul]; abel
      simpa only [← neg_smul, heq] using h1
    have hd_h :=
      (((hh _ (hγ_mem θ)).1.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hd2_h := ((hh _ (hγ_mem θ)).1.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hΦ_d : HasDerivAt Φ (Ψ θ) θ := (hd_h.comp_hasDerivAt θ hγ_d).sub_const (h q₀)
    have hΨ_d1 : HasDerivAt Ψ
        (fderiv ℝ (fderiv ℝ h) (γ θ) (γ' θ) (γ' θ) +
          fderiv ℝ h (γ θ) (-(γ θ - q₀))) θ :=
      (hd2_h.hasFDerivAt.comp_hasDerivAt θ hγ_d).clm_apply hγ'_d
    have hrot : fderiv ℝ (fderiv ℝ h) (γ θ) (γ' θ) (γ' θ) +
        fderiv ℝ (fderiv ℝ h) (γ θ) (γ θ - q₀) (γ θ - q₀) = 0 := by
      let H := fderiv ℝ (fderiv ℝ h) (γ θ)
      have happ : ∀ (a b : ℝ) (x : E),
          H (a • u₀ + b • u₁) x = a * H u₀ x + b * H u₁ x :=
        fun a b x ↦ by rw [map_add, map_smul, map_smul]; rfl
      have hbil : ∀ a b : ℝ, H (a • u₀ + b • u₁) (a • u₀ + b • u₁) =
          a ^ 2 * H u₀ u₀ + b ^ 2 * H u₁ u₁ + a * b * (H u₀ u₁ + H u₁ u₀) := by
        intro a b
        rw [happ, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul]; ring
      change H (γ' θ) (γ' θ) + H (γ θ - q₀) (γ θ - q₀) = 0
      rw [hγ_sub θ]; dsimp only [γ']
      rw [hbil (-Real.sin θ) (Real.cos θ), hbil (Real.cos θ) (Real.sin θ)]
      nlinarith only [h2d_lap (γ θ) (hγ_mem θ), Real.cos_sq_add_sin_sq θ]
    have hrad2 : fderiv ℝ (fderiv ℝ h) (γ θ) (γ θ - q₀) (γ θ - q₀) =
        ((m : ℝ) - 1) * (m : ℝ) * Φ θ := by
      let v := γ θ - q₀
      have hqv : q₀ + v = γ θ := by dsimp only [v]; abel
      have hv1 : q₀ + (1 : ℝ) • v = γ θ := by rw [one_smul, hqv]
      have hnhds : (fun s : ℝ ↦ fderiv ℝ h (q₀ + s • v) v) =ᶠ[𝓝 (1 : ℝ)]
          (fun s : ℝ ↦ s ^ (m - 1) * ((m : ℝ) * Φ θ)) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 3 / 2)] with s hs
        have hsv : q₀ + s • v ∈ ball (0 : E) (11 / 2) := by
          rw [mem_ball_zero_iff]
          have hsn : ‖s • v‖ = s := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith only [hs.1]), hγ_norm_sub θ, mul_one]
          exact (norm_add_le q₀ (s • v)).trans_lt (by linarith only [hq₀_norm, hsn, hs.2])
        rw [← inner_gradient_eq_fderiv,
          (hHomog v s (by linarith only [hs.1]) (hqv ▸ hγ_mem θ) hsv).2,
          real_inner_smul_right, hqv]
        dsimp only [v, Φ]; rw [hEuler (γ θ) (hγ_mem θ)]
      have hdL : HasDerivAt (fun s : ℝ ↦ fderiv ℝ h (q₀ + s • v) v)
          (fderiv ℝ (fderiv ℝ h) (γ θ) v v) 1 := by
        have hray : HasDerivAt (fun s : ℝ ↦ q₀ + s • v) v 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).smul_const v).const_add q₀
        have hd2_1 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (γ θ))
            (q₀ + (1 : ℝ) • v) := by rw [hv1]; exact hd2_h.hasFDerivAt
        have hcomp := (hd2_1.comp_hasDerivAt 1 hray).clm_apply (hasDerivAt_const (1 : ℝ) v)
        change HasDerivAt (fun s : ℝ ↦ fderiv ℝ h (q₀ + s • v) v) _ 1 at hcomp
        simpa only [map_zero, add_zero] using hcomp
      have hdR : HasDerivAt (fun s : ℝ ↦ s ^ (m - 1) * ((m : ℝ) * Φ θ))
          (((m : ℝ) - 1) * (m : ℝ) * Φ θ) 1 := by
        have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simpa [hm1, mul_assoc] using
          (hasDerivAt_pow (m - 1) (1 : ℝ)).mul_const ((m : ℝ) * Φ θ)
      exact (hdL.congr_of_eventuallyEq hnhds.symm).unique hdR
    have hEul_θ : fderiv ℝ h (γ θ) (-(γ θ - q₀)) = -((m : ℝ) * Φ θ) := by
      rw [map_neg, ← inner_gradient_eq_fderiv, hEuler (γ θ) (hγ_mem θ)]
    have hΨ_d : HasDerivAt Ψ (-((m : ℝ) ^ 2) * Φ θ) θ := by
      have hsimp : fderiv ℝ (fderiv ℝ h) (γ θ) (γ' θ) (γ' θ) +
          fderiv ℝ h (γ θ) (-(γ θ - q₀)) = -((m : ℝ) ^ 2) * Φ θ := by
        linarith only [hrot, hrad2, hEul_θ]
      rwa [hsimp] at hΨ_d1
    have hEd := ((hΦ_d.pow 2).const_mul ((m : ℝ) ^ 2)).fun_add (hΨ_d.pow 2)
    have h0' : (m : ℝ) ^ 2 * ((2 : ℕ) * Φ θ ^ (2 - 1) * Ψ θ) +
        (2 : ℕ) * Ψ θ ^ (2 - 1) * (-((m : ℝ) ^ 2) * Φ θ) = 0 := by norm_num; ring
    change HasDerivAt E_ang _ θ at hEd
    rwa [h0'] at hEd
  have hE_const : ∀ θ : ℝ, E_ang θ = E_ang 0 := fun θ ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hE_deriv t).differentiableAt)
      (fun t ↦ (hE_deriv t).deriv) θ 0
  have hE_pos : 0 < E_ang 0 := by
    rcases (show 0 ≤ E_ang 0 by dsimp only [E_ang]; positivity).eq_or_lt with hE0 | hpos
    · exfalso
      have hΦ0 : ∀ θ : ℝ, Φ θ = 0 := fun θ ↦ by
        have h1 : (m : ℝ) ^ 2 * (Φ θ) ^ 2 + (Ψ θ) ^ 2 = 0 := (hE_const θ).trans hE0.symm
        have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        exact sq_eq_zero_iff.mp
          (by nlinarith only [h1, sq_nonneg (Ψ θ), sq_nonneg (Φ θ), hm_pos] : (Φ θ) ^ 2 = 0)
      have hball_q0 : ball q₀ 2 ⊆ ball (0 : E) (11 / 2) := fun z hz ↦ by
        rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hz
        have htri : ‖z‖ ≤ ‖z - q₀‖ + ‖q₀‖ := by
          simpa only [sub_add_cancel] using norm_add_le (z - q₀) q₀
        linarith only [htri, hz, hq₀_norm]
      refine harmonic_not_const_on_ball hh h0 h4 (by norm_num : (0 : ℝ) < 2) hball_q0 ?_
      intro y hy
      let w := normalProjCLM u (y - q₀)
      have hwn : ‖w‖ ≤ ‖y - q₀‖ := norm_normalProjCLM_le hu (y - q₀)
      have hqw_mem : q₀ + w ∈ ball (0 : E) (11 / 2) := by
        rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hy
        exact (norm_add_le q₀ w).trans_lt (by linarith only [hq₀_norm, hwn, hy])
      have hnp_diff : normalProjCLM u (y - (q₀ + w)) = 0 := by
        have : y - (q₀ + w) = (y - q₀) - normalProjCLM u (y - q₀) := by abel
        rw [this, map_sub, normalProjCLM_idem hu, sub_self]
      have hhy : h y = h (q₀ + w) := by
        simpa using (htrans (q₀ + w) hqw_mem (y - (q₀ + w)) hnp_diff
          (by simpa using hball_q0 hy)).1
      rw [hhy]
      by_cases hw0 : ‖w‖ = 0
      · rw [norm_eq_zero.mp hw0, add_zero]
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        obtain ⟨θ, hθ⟩ := polar_decomp_two_frame hd hu hw_pos
        have hw_eq : w = ‖w‖ • (γ θ - q₀) := by rw [hγ_sub θ]; exact hθ
        have hhom := (hHomog (γ θ - q₀) ‖w‖ hw_pos (by simpa using hγ_mem θ)
          (by rwa [← hw_eq])).1
        rw [← hw_eq] at hhom
        have hΦθ : h (q₀ + (γ θ - q₀)) - h q₀ = 0 := by simpa [Φ] using hΦ0 θ
        rw [hΦθ, mul_zero] at hhom; linarith only [hhom]
    · exact hpos
  intro y hy hnp_pos
  let w := normalProjCLM u (y - q₀)
  have hy_norm : ‖y‖ ≤ 2 := mem_closedBall_zero_iff.mp hy
  have hwn : ‖w‖ ≤ 3 := (norm_normalProjCLM_le hu (y - q₀)).trans
    ((norm_sub_le y q₀).trans (by linarith only [hy_norm, hq₀_norm]))
  have hqw_mem : q₀ + w ∈ ball (0 : E) (11 / 2) := by
    rw [mem_ball_zero_iff]; exact (norm_add_le q₀ w).trans_lt (by linarith only [hq₀_norm, hwn])
  have hy_mem : y ∈ ball (0 : E) (11 / 2) := closedBall_subset_ball (by norm_num) hy
  have hnp_diff : normalProjCLM u (y - (q₀ + w)) = 0 := by
    have : y - (q₀ + w) = (y - q₀) - normalProjCLM u (y - q₀) := by abel
    rw [this, map_sub, normalProjCLM_idem hu, sub_self]
  have hgrad_y : ∇ h y = ∇ h (q₀ + w) := by
    simpa using (htrans (q₀ + w) hqw_mem (y - (q₀ + w)) hnp_diff (by simpa using hy_mem)).2
  obtain ⟨θ, hθ⟩ := polar_decomp_two_frame hd hu hnp_pos
  have hw_eq : w = ‖w‖ • (γ θ - q₀) := by rw [hγ_sub θ]; exact hθ
  have hgrad_hom : ∇ h (q₀ + w) = ‖w‖ ^ (m - 1) • ∇ h (γ θ) := by
    simpa [← hw_eq] using
      (hHomog (γ θ - q₀) ‖w‖ hnp_pos (by simpa using hγ_mem θ) (by rwa [← hw_eq])).2
  have hγ_grad_ne : ∇ h (γ θ) ≠ 0 := by
    intro h0'
    have hΦ0 : Φ θ = 0 := by
      have he := hEuler (γ θ) (hγ_mem θ)
      rw [h0', inner_zero_right] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (by positivity : (m : ℝ) ≠ 0)
    have hΨ0 : Ψ θ = 0 := by
      dsimp only [Ψ]; rw [← inner_gradient_eq_fderiv, h0', inner_zero_right]
    have hE0' : E_ang θ = 0 := by dsimp only [E_ang]; rw [hΦ0, hΨ0]; ring
    linarith only [hE_pos, hE_const θ, hE0']
  rw [hgrad_y, hgrad_hom]
  exact smul_ne_zero (pow_ne_zero _ hnp_pos.ne') hγ_grad_ne

end RigidityHelpers

section HarmonicOffPlaneTheorem

/-- **Uniform off-plane gradient positivity and solid-ball frequency closeness**: for $d \ge 2$,
$K \ge 1$, $\gamma > 0$, $0 < \rho \le 1$, and $\varepsilon > 0$, there exist $\delta, \eta > 0$
such that every normalized harmonic function $h$ on $\overline{B_6(0)}$ that is $\delta$-nearly
radially homogeneous around $d - 1$ points $q_0, \dots, q_{d-2} \in \overline{B_1(0)}$ spanning a
$\gamma$-nondegenerate $(d - 2)$-plane admits an orthonormal normal $2$-frame $u$ to that plane
such that:
1. at every $y \in \overline{B_2(0)}$ at normal distance at least $\varepsilon$ from the plane,
   $\|\nabla h(y)\| \ge \eta$;
2. at every $y \in \overline{B_1(0)}$ with $\|\nabla h(y)\| \le \eta$, the shifted solid-ball
   oscillation is positive and its doubling ratio lies within $\varepsilon$ of $4^{\Lambda_0}$. -/
theorem exists_harmonic_offPlane_grad_pos_and_freq_close
    {d : ℕ} (hd : 2 ≤ d) {K γ ρ ε : ℝ}
    (hK : 1 ≤ K) (hγ : 0 < γ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ),
        HarmonicOnNhd h (closedBall 0 6) →
        h 0 = 0 →
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4, (h y) ^ 2 =
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) →
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 6, (h y) ^ 2 ≤
          K * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 6) →
        ∀ (q : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (Λ : Fin (d - 1) → ℝ),
          (∀ i, q i ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) →
          (∀ j : Fin (d - 2), ∀ c : Fin j.val → ℝ,
            γ ≤ ‖(q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) -
              ∑ l : Fin j.val, c l • (q ⟨l.val + 1, by omega⟩ - q ⟨0, by omega⟩)‖) →
          (∀ i, ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 4,
            (⟪y - q i, ∇ h y⟫_ℝ - Λ i * (h y - h (q i))) ^ 2 ≤ δ) →
          ∃ u : Fin (d - (d - 2)) → EuclideanSpace ℝ (Fin d),
            Orthonormal ℝ u ∧
            (∀ j : Fin (d - 2),
              normalProjCLM u (q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) = 0) ∧
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
              ε ≤ ‖normalProjCLM u (y - q ⟨0, by omega⟩)‖ → η ≤ ‖∇ h y‖) ∧
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
              ‖∇ h y‖ ≤ η →
              0 < harmonicSolidOsc (fun w ↦ h (y + w)) ρ ∧
              |harmonicSolidOsc (fun w ↦ h (y + w)) (2 * ρ) /
                harmonicSolidOsc (fun w ↦ h (y + w)) ρ -
                (4 : ℝ) ^ Λ ⟨0, by omega⟩| ≤ ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  by_contra hneg
  push Not at hneg
  have hex : ∀ m : ℕ, ∃ (h : E → ℝ) (q : Fin (d - 1) → E) (Λ : Fin (d - 1) → ℝ)
      (u : Fin (d - (d - 2)) → E),
      HarmonicOnNhd h (closedBall 0 6) ∧ h 0 = 0 ∧
      ∫ y in ball (0 : E) 4, (h y) ^ 2 = volume.real (ball (0 : E) 4) ∧
      ∫ y in ball (0 : E) 6, (h y) ^ 2 ≤ K * volume.real (ball (0 : E) 6) ∧
      (∀ i, q i ∈ closedBall (0 : E) 1) ∧
      (∀ j : Fin (d - 2), ∀ c : Fin j.val → ℝ,
        γ ≤ ‖(q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) -
          ∑ l : Fin j.val, c l • (q ⟨l.val + 1, by omega⟩ - q ⟨0, by omega⟩)‖) ∧
      (∀ i, ∫ y in ball (0 : E) 4,
        (⟪y - q i, ∇ h y⟫_ℝ - Λ i * (h y - h (q i))) ^ 2 ≤ 1 / ((m : ℝ) + 1)) ∧
      Orthonormal ℝ u ∧
      (∀ j : Fin (d - 2),
        normalProjCLM u (q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) = 0) ∧
      ((∃ y ∈ closedBall (0 : E) 2,
          ε ≤ ‖normalProjCLM u (y - q ⟨0, by omega⟩)‖ ∧
          ‖∇ h y‖ < 1 / ((m : ℝ) + 1)) ∨
        (∃ y ∈ closedBall (0 : E) 1, ‖∇ h y‖ ≤ 1 / ((m : ℝ) + 1) ∧
          (harmonicSolidOsc (fun w ↦ h (y + w)) ρ ≤ 0 ∨
            ε < |harmonicSolidOsc (fun w ↦ h (y + w)) (2 * ρ) /
              harmonicSolidOsc (fun w ↦ h (y + w)) ρ - (4 : ℝ) ^ Λ ⟨0, by omega⟩|))) := by
    intro m
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨h, hh, h0, h4, h6, q, Λ, hq, hsep, heul, hfail⟩ :=
      hneg (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 1)) hm_pos hm_pos
    obtain ⟨u, hu, hu_orth⟩ := exists_normalFrame_of_span hd q
    refine ⟨h, q, Λ, u, hh, h0, h4, h6, hq, hsep, heul, hu, hu_orth, ?_⟩
    by_contra hok; push Not at hok
    obtain ⟨y, hy, hg, hbad2⟩ := hfail u hu hu_orth hok.1
    linarith only [hbad2 (hok.2 y hy hg).1, (hok.2 y hy hg).2]
  choose h_m q_m Λ_m u_m hh_m h0_m h4_m h6_m hq_m hsep_m heul_m hu_m huo_m hbad_m using hex
  have hM_nn : 0 ≤ K * volume.real (ball (0 : E) 6) :=
    mul_nonneg (by linarith only [hK]) ENNReal.toReal_nonneg
  obtain ⟨φ₁, h, hφ₁_mono, hh_harm, hunif_h1, hunif_g1⟩ :=
    exists_harmonic_subseq_tendstoUniformlyOn hM_nn hh_m h6_m
  let M_Λ : ℕ → Fin (d - 1) → ℝ := fun m i ↦ Real.sqrt (1 + (Λ_m m i) ^ 2)
  let α_m : ℕ → Fin (d - 1) → ℝ := fun m i ↦ 1 / M_Λ m i
  let β_m : ℕ → Fin (d - 1) → ℝ := fun m i ↦ Λ_m m i / M_Λ m i
  have hM_ge1 : ∀ m i, 1 ≤ M_Λ m i := fun m i ↦
    Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg (Λ_m m i)])
  have hcomp_q : IsCompact (Set.univ.pi fun _ : Fin (d - 1) ↦ closedBall (0 : E) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hcomp_I : IsCompact (Set.univ.pi fun _ : Fin (d - 1) ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdiv1 : ∀ {t M : ℝ}, 0 < M → t ^ 2 ≤ M ^ 2 → t / M ∈ Icc (-1 : ℝ) 1 := by
    intro t M hM hsq
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hM, div_le_one hM, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM.le]
    exact Real.sqrt_le_sqrt hsq
  have hα_mem : ∀ m, α_m m ∈ Set.univ.pi (fun _ : Fin (d - 1) ↦ Icc (-1 : ℝ) 1) := by
    intro m i _
    exact hdiv1 (by linarith only [hM_ge1 m i]) (by
      have hsq : M_Λ m i ^ 2 = 1 + (Λ_m m i) ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith only [hsq, sq_nonneg (Λ_m m i)])
  have hβ_mem : ∀ m, β_m m ∈ Set.univ.pi (fun _ : Fin (d - 1) ↦ Icc (-1 : ℝ) 1) := by
    intro m i _
    exact hdiv1 (by linarith only [hM_ge1 m i]) (by
      have hsq : M_Λ m i ^ 2 = 1 + (Λ_m m i) ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith only [hsq])
  obtain ⟨q, hq_mem, φ₂, hφ₂_mono, hq_lim2⟩ :=
    hcomp_q.tendsto_subseq (fun m i _ ↦ hq_m (φ₁ m) i)
  let ψ₂ := φ₁ ∘ φ₂
  obtain ⟨u, hu_orth, φ₃, hφ₃_mono, hu_lim3⟩ :=
    isCompact_orthonormal_frame_set.tendsto_subseq (fun m ↦ hu_m (ψ₂ m))
  let ψ₃ := ψ₂ ∘ φ₃
  obtain ⟨α, -, φ₄, hφ₄_mono, hα_lim4⟩ :=
    hcomp_I.tendsto_subseq (fun m ↦ hα_mem (ψ₃ m))
  let ψ₄ := ψ₃ ∘ φ₄
  obtain ⟨β, -, φ₅, hφ₅_mono, hβ_lim⟩ :=
    hcomp_I.tendsto_subseq (fun m ↦ hβ_mem (ψ₄ m))
  let φ₂₅ : ℕ → ℕ := φ₂ ∘ φ₃ ∘ φ₄ ∘ φ₅
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂₅
  have hφ₂₅ : StrictMono φ₂₅ :=
    hφ₂_mono.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono))
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂₅
  have hunif_h : TendstoUniformlyOn (fun m ↦ h_m (ψ m)) h atTop (closedBall 0 5) :=
    tendstoUniformlyOn_subseq (F := fun m ↦ h_m (φ₁ m)) hunif_h1 hφ₂₅
  have hunif_g : TendstoUniformlyOn (fun m ↦ ∇ (h_m (ψ m))) (∇ h) atTop (closedBall 0 5) :=
    tendstoUniformlyOn_subseq (F := fun m ↦ ∇ (h_m (φ₁ m))) hunif_g1 hφ₂₅
  have hq_lim : Tendsto (fun m ↦ q_m (ψ m)) atTop (𝓝 q) :=
    hq_lim2.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono)).tendsto_atTop
  have hu_lim : Tendsto (fun m ↦ u_m (ψ m)) atTop (𝓝 u) :=
    hu_lim3.comp (hφ₄_mono.comp hφ₅_mono).tendsto_atTop
  have hα_lim : Tendsto (fun m ↦ α_m (ψ m)) atTop (𝓝 α) :=
    hα_lim4.comp hφ₅_mono.tendsto_atTop
  have hh_cont5 : ContinuousOn h (closedBall 0 5) :=
    (hh_harm.mono (closedBall_subset_ball (by norm_num))).continuousOn
  have hg_cont5 : ContinuousOn (∇ h) (closedBall 0 5) :=
    ((hh_harm.mono (closedBall_subset_ball (by norm_num))).gradient).continuousOn
  obtain ⟨hh0, hh4⟩ := harmonic_limit_zero_and_L2_ball4 (fun m ↦ hh_m (ψ m)) hh_harm hunif_h
    (fun m ↦ h0_m (ψ m)) (fun m ↦ h4_m (ψ m))
  have hq_cb : ∀ i, q i ∈ closedBall (0 : E) 1 := fun i ↦ hq_mem i (Set.mem_univ i)
  have hsep_lim : ∀ j : Fin (d - 2), ∀ c : Fin j.val → ℝ,
      γ ≤ ‖(q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) -
        ∑ l : Fin j.val, c l • (q ⟨l.val + 1, by omega⟩ - q ⟨0, by omega⟩)‖ := by
    intro j c
    have htend : Tendsto (fun m ↦
        ‖(q_m (ψ m) ⟨j.val + 1, by omega⟩ - q_m (ψ m) ⟨0, by omega⟩) -
          ∑ l : Fin j.val, c l •
            (q_m (ψ m) ⟨l.val + 1, by omega⟩ - q_m (ψ m) ⟨0, by omega⟩)‖)
        atTop (𝓝 ‖(q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) -
          ∑ l : Fin j.val, c l • (q ⟨l.val + 1, by omega⟩ - q ⟨0, by omega⟩)‖) := by
      refine (Tendsto.sub ?_ ?_).norm
      · exact ((continuous_apply _ |>.tendsto _).comp hq_lim).sub
          ((continuous_apply _ |>.tendsto _).comp hq_lim)
      · exact tendsto_sum_finset Finset.univ fun l _ ↦
          (((continuous_apply _ |>.tendsto _).comp hq_lim).sub
            ((continuous_apply _ |>.tendsto _).comp hq_lim)).const_smul (c l)
    exact ge_of_tendsto htend (Eventually.of_forall fun m ↦ hsep_m (ψ m) j c)
  have huo_lim : ∀ j : Fin (d - 2),
      normalProjCLM u (q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩) = 0 := fun j ↦ by
    have htend : Tendsto (fun m ↦ normalProjCLM (u_m (ψ m))
        (q_m (ψ m) ⟨j.val + 1, by omega⟩ - q_m (ψ m) ⟨0, by omega⟩))
        atTop (𝓝 (normalProjCLM u (q ⟨j.val + 1, by omega⟩ - q ⟨0, by omega⟩))) := by
      simp_rw [normalProjCLM_apply]
      exact tendsto_sum_finset Finset.univ fun a _ ↦
        (((continuous_apply a |>.tendsto _).comp hu_lim).inner
          (((continuous_apply _ |>.tendsto _).comp hq_lim).sub
            ((continuous_apply _ |>.tendsto _).comp hq_lim))).smul
          ((continuous_apply a |>.tendsto _).comp hu_lim)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun m ↦ (huo_m (ψ m) j).symm)
  have heuler_lim : ∀ i : Fin (d - 1),
      0 < α i ∧ Tendsto (fun m ↦ Λ_m (ψ m) i) atTop (𝓝 (β i / α i)) ∧
      ∀ y ∈ ball (0 : E) 4, ⟪y - q i, ∇ h y⟫_ℝ = (β i / α i) * (h y - h (q i)) := by
    intro i
    have hαi := (continuous_apply i |>.tendsto _).comp hα_lim
    have hβi := (continuous_apply i |>.tendsto _).comp hβ_lim
    have hqi := (continuous_apply i |>.tendsto _).comp hq_lim
    have hhqi := tendsto_eval_of_tendstoUniformlyOn hunif_h hh_cont5
      (fun m ↦ closedBall_subset_closedBall (by norm_num) (hq_m (ψ m) i))
      (closedBall_subset_closedBall (by norm_num) (hq_cb i)) hqi
    have hα_nn : 0 ≤ α i := ge_of_tendsto hαi (Eventually.of_forall fun m ↦
      div_nonneg zero_le_one (by linarith only [hM_ge1 (ψ m) i]))
    have hunit : (α i) ^ 2 + (β i) ^ 2 = 1 := by
      have heq : ∀ m, (α_m (ψ m) i) ^ 2 + (β_m (ψ m) i) ^ 2 = 1 := fun m ↦ by
        dsimp only [α_m, β_m]
        have hM_ne : M_Λ (ψ m) i ≠ 0 := by linarith only [hM_ge1 (ψ m) i]
        have hsq : M_Λ (ψ m) i ^ 2 = 1 + (Λ_m (ψ m) i) ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hM_ne]; linarith only [hsq]
      exact tendsto_nhds_unique ((hαi.pow 2).add (hβi.pow 2))
        (tendsto_const_nhds.congr fun m ↦ (heq m).symm)
    have hunif_id : TendstoUniformlyOn (fun _ : ℕ ↦ fun y : E ↦ y) (fun y : E ↦ y)
        atTop (closedBall 0 4) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε' hε' ↦
        Eventually.of_forall fun _ _ _ ↦ by simpa using hε'
    have hunif_eul : TendstoUniformlyOn
        (fun m y ↦ (α_m (ψ m) i * ⟪y - q_m (ψ m) i, ∇ (h_m (ψ m)) y⟫_ℝ -
          β_m (ψ m) i * (h_m (ψ m) y - h_m (ψ m) (q_m (ψ m) i))) ^ 2)
        (fun y ↦ (α i * ⟪y - q i, ∇ h y⟫_ℝ - β i * (h y - h (q i))) ^ 2)
        atTop (closedBall 0 4) := by
      let F : ℕ → E → ((ℝ × ℝ × ℝ) × (E × E) × ℝ × E) := fun m y ↦
        ((α_m (ψ m) i, β_m (ψ m) i, h_m (ψ m) (q_m (ψ m) i)),
          (y, q_m (ψ m) i), h_m (ψ m) y, ∇ (h_m (ψ m)) y)
      let f : E → ((ℝ × ℝ × ℝ) × (E × E) × ℝ × E) := fun y ↦
        ((α i, β i, h (q i)), (y, q i), h y, ∇ h y)
      have hF : TendstoUniformlyOn F f atTop (closedBall 0 4) :=
        tendstoUniformlyOn_prodMk
          (tendstoUniformlyOn_prodMk (hαi.tendstoUniformlyOn_const _)
            (tendstoUniformlyOn_prodMk (hβi.tendstoUniformlyOn_const _)
              (hhqi.tendstoUniformlyOn_const _)))
          (tendstoUniformlyOn_prodMk
            (tendstoUniformlyOn_prodMk hunif_id (hqi.tendstoUniformlyOn_const _))
            (tendstoUniformlyOn_prodMk
              (hunif_h.mono (closedBall_subset_closedBall (by norm_num)))
              (hunif_g.mono (closedBall_subset_closedBall (by norm_num)))))
      have hf : ContinuousOn f (closedBall 0 4) :=
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_const)).prodMk
          ((continuousOn_id.prodMk continuousOn_const).prodMk
            ((hh_cont5.mono (closedBall_subset_closedBall (by norm_num))).prodMk
              (hg_cont5.mono (closedBall_subset_closedBall (by norm_num)))))
      have hg : Continuous (fun p : (ℝ × ℝ × ℝ) × (E × E) × ℝ × E ↦
          (p.1.1 * ⟪p.2.1.1 - p.2.1.2, p.2.2.2⟫_ℝ - p.1.2.1 * (p.2.2.1 - p.1.2.2)) ^ 2) :=
        (((continuous_fst.comp continuous_fst).mul
          (((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub
            (continuous_snd.comp (continuous_fst.comp continuous_snd))).inner
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))).sub
          ((continuous_fst.comp (continuous_snd.comp continuous_fst)).mul
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
              (continuous_snd.comp (continuous_snd.comp continuous_fst))))).pow 2
      exact tendstoUniformlyOn_comp_continuous (isCompact_closedBall 0 4) hF hf hg
    have hcont_m : ∀ m, ContinuousOn (fun y ↦
        α_m (ψ m) i * ⟪y - q_m (ψ m) i, ∇ (h_m (ψ m)) y⟫_ℝ -
        β_m (ψ m) i * (h_m (ψ m) y - h_m (ψ m) (q_m (ψ m) i))) (closedBall 0 4) := fun m ↦ by
      have hh' : ContinuousOn (h_m (ψ m)) (closedBall 0 4) :=
        ((hh_m (ψ m)).mono (closedBall_subset_closedBall (by norm_num))).continuousOn
      have hg' : ContinuousOn (∇ (h_m (ψ m))) (closedBall 0 4) :=
        (((hh_m (ψ m)).mono (closedBall_subset_closedBall (by norm_num))).gradient).continuousOn
      exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inner hg')).sub
        (continuousOn_const.mul (hh'.sub continuousOn_const))
    have hcont_l : ContinuousOn (fun y ↦
        α i * ⟪y - q i, ∇ h y⟫_ℝ - β i * (h y - h (q i))) (closedBall 0 4) :=
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inner
        (hg_cont5.mono (closedBall_subset_closedBall (by norm_num))))).sub
        (continuousOn_const.mul ((hh_cont5.mono (closedBall_subset_closedBall (by norm_num))).sub
          continuousOn_const))
    have hint_lim := tendsto_setIntegral_of_tendstoUniformlyOn measurableSet_ball
      measure_ball_lt_top.ne ball_subset_closedBall
      (fun m ↦ (((hcont_m m).pow 2).integrableOn_compact (isCompact_closedBall 0 4)).mono_set
        ball_subset_closedBall)
      (((hcont_l.pow 2).integrableOn_compact (isCompact_closedBall 0 4)).mono_set
        ball_subset_closedBall)
      hunif_eul
    have hle_m : ∀ m, ∫ y in ball (0 : E) 4,
        (α_m (ψ m) i * ⟪y - q_m (ψ m) i, ∇ (h_m (ψ m)) y⟫_ℝ -
          β_m (ψ m) i * (h_m (ψ m) y - h_m (ψ m) (q_m (ψ m) i))) ^ 2 ≤
        1 / ((m : ℝ) + 1) := fun m ↦ by
      have hM1 := hM_ge1 (ψ m) i
      have hM_ne : M_Λ (ψ m) i ≠ 0 := by linarith only [hM1]
      have hsc : ∀ y, (α_m (ψ m) i * ⟪y - q_m (ψ m) i, ∇ (h_m (ψ m)) y⟫_ℝ -
          β_m (ψ m) i * (h_m (ψ m) y - h_m (ψ m) (q_m (ψ m) i))) ^ 2 =
          (M_Λ (ψ m) i ^ 2)⁻¹ *
            (⟪y - q_m (ψ m) i, ∇ (h_m (ψ m)) y⟫_ℝ -
              Λ_m (ψ m) i * (h_m (ψ m) y - h_m (ψ m) (q_m (ψ m) i))) ^ 2 := fun y ↦ by
        dsimp only [α_m, β_m]; field_simp [hM_ne]
      simp_rw [hsc, integral_const_mul]
      have hm_le : (m : ℝ) ≤ (ψ m : ℝ) := by exact_mod_cast hψ_mono.id_le m
      exact (mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _)
        (inv_le_one_of_one_le₀ (by nlinarith only [hM1]))).trans
        ((heul_m (ψ m) i).trans
          (one_div_le_one_div_of_le (by positivity) (by linarith only [hm_le])))
    have hzero := eq_zero_of_setIntegral_sq_eq_zero isOpen_ball
      (hcont_l.mono ball_subset_closedBall)
      (((hcont_l.pow 2).integrableOn_compact (isCompact_closedBall 0 4)).mono_set
        ball_subset_closedBall)
      (le_antisymm (le_of_tendsto_of_tendsto hint_lim tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall hle_m)) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hα_pos : 0 < α i := by
      rcases hα_nn.eq_or_lt with h0' | hpos
      · exfalso
        have hβ_ne : β i ≠ 0 := by intro hβ0; rw [← h0', hβ0] at hunit; norm_num at hunit
        exact harmonic_not_const_on_ball hh_harm hh0 hh4 (by norm_num : (0 : ℝ) < 4)
          (ball_subset_ball (by norm_num)) fun y hy ↦ by
            have hy1 := hzero y hy; have hy0 := hzero 0 (mem_ball_self (by norm_num))
            rw [← h0', zero_mul, zero_sub, neg_eq_zero] at hy1 hy0
            have h1 := (mul_eq_zero.mp hy1).resolve_left hβ_ne
            have h2 := (mul_eq_zero.mp hy0).resolve_left hβ_ne
            linarith only [h1, h2]
      · exact hpos
    have hΛ_lim : Tendsto (fun m ↦ Λ_m (ψ m) i) atTop (𝓝 (β i / α i)) := by
      refine (hβi.div hαi hα_pos.ne').congr fun m ↦ ?_
      change β_m (ψ m) i / α_m (ψ m) i = Λ_m (ψ m) i
      dsimp only [α_m, β_m]
      have hM_ne : M_Λ (ψ m) i ≠ 0 := by linarith only [hM_ge1 (ψ m) i]
      field_simp [hM_ne]
    refine ⟨hα_pos, hΛ_lim, fun y hy ↦ ?_⟩
    have h0' := hzero y hy
    field_simp [hα_pos.ne']; linarith only [h0']
  let Λ : Fin (d - 1) → ℝ := fun i ↦ β i / α i
  obtain ⟨m_deg, hm_ge1, hΛ0_eq, hE0, hosc0⟩ :=
    harmonic_euler_nat_degree_and_osc hd hh_harm hh0 hh4 (hq_cb ⟨0, by omega⟩)
      (heuler_lim ⟨0, by omega⟩).2.2
  have hHom0_val := harmonic_homog_val_of_euler hh_harm hm_ge1 hE0
  have hHom0_grad := harmonic_homog_grad_of_val hh_harm hm_ge1 hHom0_val
  have hHom0 : ∀ (w : E) (t : ℝ), 0 < t →
      q ⟨0, by omega⟩ + w ∈ ball (0 : E) (11 / 2) →
      q ⟨0, by omega⟩ + t • w ∈ ball (0 : E) (11 / 2) →
      h (q ⟨0, by omega⟩ + t • w) - h (q ⟨0, by omega⟩) =
        t ^ m_deg * (h (q ⟨0, by omega⟩ + w) - h (q ⟨0, by omega⟩)) ∧
      ∇ h (q ⟨0, by omega⟩ + t • w) = t ^ (m_deg - 1) • ∇ h (q ⟨0, by omega⟩ + w) :=
    fun w t ht hw htw ↦ ⟨hHom0_val w t ht hw htw, hHom0_grad w t ht hw htw⟩
  have hgrad_lim_zero : ∀ {κ : ℕ → ℕ} {z_m : ℕ → E} {z : E},
      StrictMono κ → (∀ m, z_m m ∈ closedBall (0 : E) 5) → z ∈ closedBall (0 : E) 5 →
      Tendsto z_m atTop (𝓝 z) →
      (∀ m, ‖∇ (h_m (ψ (κ m))) (z_m m)‖ ≤ 1 / ((ψ (κ m) : ℝ) + 1)) →
      ∇ h z = 0 := by
    intro κ z_m z hκ hz_m hz hz_lim hgl
    have hg' :
        TendstoUniformlyOn (fun m ↦ ∇ (h_m (ψ (κ m)))) (∇ h) atTop (closedBall 0 5) :=
      tendstoUniformlyOn_subseq (F := fun m ↦ ∇ (h_m (ψ m))) hunif_g hκ
    have h1 := tendsto_eval_of_tendstoUniformlyOn hg' hg_cont5 hz_m hz hz_lim
    have hle : ∀ m, ‖∇ (h_m (ψ (κ m))) (z_m m)‖ ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
      have hm_le : (m : ℝ) ≤ (ψ (κ m) : ℝ) := by exact_mod_cast (hψ_mono.comp hκ).id_le m
      exact (hgl m).trans (one_div_le_one_div_of_le (by positivity) (by linarith only [hm_le]))
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto h1.norm
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hle))
  have hge2_of_crit : ∀ y ∈ ball (0 : E) (11 / 2), ∇ h y = 0 → 2 ≤ m_deg := by
    intro y hy hgy
    rcases (show m_deg = 1 ∨ 2 ≤ m_deg by omega) with hm1 | hm2
    · exfalso
      subst hm1
      exact harmonic_deg_one_grad_ne_zero hh_harm hh0 hh4 (hq_cb ⟨0, by omega⟩)
        (by simpa using hE0) (fun w t ht hw htw ↦ hHom0_grad w t ht hw htw) y hy hgy
    · exact hm2
  rcases exists_subseq_or (fun m ↦ hbad_m (ψ m)) with
    ⟨φ₆, hφ₆_mono, hcaseA⟩ | ⟨φ₆, hφ₆_mono, hcaseB⟩
  · choose y_m hy_mem hnp_ge hgrad_lt using hcaseA
    obtain ⟨y, hy_cb, φ₇, hφ₇_mono, hy_lim⟩ :=
      (isCompact_closedBall (0 : E) 2).tendsto_subseq hy_mem
    have hφ₆₇ : StrictMono (φ₆ ∘ φ₇) := hφ₆_mono.comp hφ₇_mono
    have hg_zero : ∇ h y = 0 := hgrad_lim_zero hφ₆₇
      (fun m ↦ closedBall_subset_closedBall (by norm_num) (hy_mem (φ₇ m)))
      (closedBall_subset_closedBall (by norm_num) hy_cb) hy_lim
      (fun m ↦ (hgrad_lt (φ₇ m)).le)
    have hnp_lim : ε ≤ ‖normalProjCLM u (y - q ⟨0, by omega⟩)‖ := by
      have ht : Tendsto (fun m ↦ ‖normalProjCLM (u_m (ψ (φ₆ (φ₇ m))))
          (y_m (φ₇ m) - q_m (ψ (φ₆ (φ₇ m))) ⟨0, by omega⟩)‖)
          atTop (𝓝 ‖normalProjCLM u (y - q ⟨0, by omega⟩)‖) := by
        simp_rw [normalProjCLM_apply]
        refine (tendsto_sum_finset Finset.univ fun a _ ↦ ?_).norm
        exact ((((continuous_apply a |>.tendsto _).comp (hu_lim.comp hφ₆₇.tendsto_atTop)).inner
          (hy_lim.sub ((continuous_apply _ |>.tendsto _).comp
            (hq_lim.comp hφ₆₇.tendsto_atTop)))).smul
          ((continuous_apply a |>.tendsto _).comp (hu_lim.comp hφ₆₇.tendsto_atTop)))
      exact ge_of_tendsto ht (Eventually.of_forall fun m ↦ hnp_ge (φ₇ m))
    have hm2 := hge2_of_crit y (closedBall_subset_ball (by norm_num) hy_cb) hg_zero
    have hinv := harmonic_multi_center_trans_inv hd hh_harm hh0 hh4 hq_cb hγ hsep_lim
      (fun i ↦ (heuler_lim i).2.2) hu_orth huo_lim hm2 hE0 hHom0
    exact harmonic_homog_two_plane_rigidity hd hh_harm hh0 hh4 (hq_cb ⟨0, by omega⟩) hm2
      hE0 hHom0 hu_orth hinv y hy_cb (lt_of_lt_of_le hε hnp_lim) hg_zero
  · choose y_m hy_mem hgrad_le hfail_osc using hcaseB
    obtain ⟨y, hy_cb, φ₇, hφ₇_mono, hy_lim⟩ :=
      (isCompact_closedBall (0 : E) 1).tendsto_subseq hy_mem
    have hφ₆₇ : StrictMono (φ₆ ∘ φ₇) := hφ₆_mono.comp hφ₇_mono
    let θ : ℕ → ℕ := fun m ↦ ψ (φ₆ (φ₇ m))
    have hunif_h' : TendstoUniformlyOn (fun m ↦ h_m (θ m)) h atTop (closedBall 0 5) :=
      tendstoUniformlyOn_subseq (F := fun m ↦ h_m (ψ m)) hunif_h hφ₆₇
    have hg_zero : ∇ h y = 0 := hgrad_lim_zero hφ₆₇
      (fun m ↦ closedBall_subset_closedBall (by norm_num) (hy_mem (φ₇ m)))
      (closedBall_subset_closedBall (by norm_num) hy_cb) hy_lim
      (fun m ↦ hgrad_le (φ₇ m))
    have hm2 := hge2_of_crit y (closedBall_subset_ball (by norm_num) hy_cb) hg_zero
    have hinv := harmonic_multi_center_trans_inv hd hh_harm hh0 hh4 hq_cb hγ hsep_lim
      (fun i ↦ (heuler_lim i).2.2) hu_orth huo_lim hm2 hE0 hHom0
    have htrans := harmonic_trans_inv_of_dir_zero hh_harm hinv
    have hoff := harmonic_homog_two_plane_rigidity hd hh_harm hh0 hh4
      (hq_cb ⟨0, by omega⟩) hm2 hE0 hHom0 hu_orth hinv
    have hnp0 : normalProjCLM u (y - q ⟨0, by omega⟩) = 0 := by
      by_contra hne
      exact hoff y (closedBall_subset_closedBall (by norm_num) hy_cb) (norm_pos_iff.mpr hne)
        hg_zero
    have hshift_eq : ∀ w ∈ ball (0 : E) (5 / 2), h (y + w) = h (q ⟨0, by omega⟩ + w) := by
      intro w hw
      have hw_n : ‖w‖ < 5 / 2 := mem_ball_zero_iff.mp hw
      have hq_n : ‖q ⟨0, by omega⟩‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (hq_cb ⟨0, by omega⟩)
      have hy_n : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy_cb
      have h1 : q ⟨0, by omega⟩ + w ∈ ball (0 : E) (11 / 2) := by
        rw [mem_ball_zero_iff]; exact (norm_add_le _ _).trans_lt (by linarith only [hq_n, hw_n])
      have h2 : y + w ∈ ball (0 : E) (11 / 2) := by
        rw [mem_ball_zero_iff]; exact (norm_add_le _ _).trans_lt (by linarith only [hy_n, hw_n])
      have h3 := (htrans (q ⟨0, by omega⟩ + w) h1 (y - q ⟨0, by omega⟩) hnp0
        (by convert h2 using 1; abel_nf)).1
      convert h3 using 1; abel_nf
    have hosc_eq : ∀ r : ℝ, r ≤ 2 →
        harmonicSolidOsc (fun w ↦ h (y + w)) r =
          harmonicSolidOsc (fun w ↦ h (q ⟨0, by omega⟩ + w)) r := fun r hr2 ↦ by
      change (volume.real (ball (0 : E) r))⁻¹ *
          ∫ w in ball (0 : E) r, (h (y + w) - h (y + 0)) ^ 2 =
        (volume.real (ball (0 : E) r))⁻¹ *
          ∫ w in ball (0 : E) r, (h (q ⟨0, by omega⟩ + w) - h (q ⟨0, by omega⟩ + 0)) ^ 2
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
      rw [hshift_eq w (ball_subset_ball (by linarith only [hr2]) hw),
        hshift_eq 0 (mem_ball_self (by norm_num))]
    obtain ⟨hosc_pos, hosc_ratio⟩ := hosc0 ρ hρ hρ1
    rw [← hosc_eq ρ (by linarith only [hρ1])] at hosc_pos hosc_ratio
    rw [← hosc_eq (2 * ρ) (by linarith only [hρ1])] at hosc_ratio
    have hlim_ρ := tendsto_harmonicSolidOsc_shift (fun m ↦ hh_m (θ m)) hh_harm hunif_h'
      (fun m ↦ hy_mem (φ₇ m)) hy_cb hy_lim (r := ρ) (by linarith only [hρ1])
    have hlim_2ρ := tendsto_harmonicSolidOsc_shift (fun m ↦ hh_m (θ m)) hh_harm hunif_h'
      (fun m ↦ hy_mem (φ₇ m)) hy_cb hy_lim (r := 2 * ρ) (by linarith only [hρ1])
    have hlim_4Λ : Tendsto (fun m ↦ (4 : ℝ) ^ Λ_m (θ m) ⟨0, by omega⟩)
        atTop (𝓝 ((4 : ℝ) ^ Λ ⟨0, by omega⟩)) :=
      (continuousAt_const.rpow continuousAt_id
        (Or.inl (by norm_num : (4 : ℝ) ≠ 0))).tendsto.comp
        ((heuler_lim ⟨0, by omega⟩).2.1.comp hφ₆₇.tendsto_atTop)
    have hlim_diff : Tendsto (fun m ↦
        |harmonicSolidOsc (fun w ↦ h_m (θ m) (y_m (φ₇ m) + w)) (2 * ρ) /
          harmonicSolidOsc (fun w ↦ h_m (θ m) (y_m (φ₇ m) + w)) ρ -
          (4 : ℝ) ^ Λ_m (θ m) ⟨0, by omega⟩|) atTop (𝓝 0) := by
      have h4eq : (4 : ℝ) ^ Λ ⟨0, by omega⟩ = (4 : ℝ) ^ m_deg := by
        dsimp only [Λ]; rw [hΛ0_eq, Real.rpow_natCast]
      convert ((hlim_2ρ.div hlim_ρ hosc_pos.ne').sub hlim_4Λ).abs using 1
      rw [hosc_ratio, h4eq, sub_self, abs_zero]
    obtain ⟨m, hm1, hm2⟩ := ((hlim_ρ.eventually (isOpen_Ioi.mem_nhds hosc_pos)).and
      (hlim_diff.eventually (isOpen_Iio.mem_nhds hε))).exists
    rcases hfail_osc (φ₇ m) with hbad1 | hbad2
    · exact absurd hm1 (not_lt.mpr hbad1)
    · exact absurd hm2 (not_lt.mpr hbad2.le)

end HarmonicOffPlaneTheorem

end
