module

public import PaperLib.Analysis.CrouzeixPalencia.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Boundary Double-Layer Kernel Bounds and Unit Probability Mass

Establishes uniform `C^2` chord-normal bounds and unit boundary integral mass for the
double-layer kernel.

## Main declarations

- `Complex.SmoothConvexBoundary.exists_doubleLayerKernel_boundary_bound`.
- `Complex.SmoothConvexBoundary.integral_doubleLayerKernel_eq_one_of_mem_frontier`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace Complex

section ConvexHullHelpers

/-- Continuous ℝ-linear maps preserve `IntervalIntegrable`. -/
theorem clm_comp_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ L (f s)) volume a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact L.integrable_comp hf

/-- Hahn–Banach barycenter inclusion: any probability interval integral of a continuous map taking
values in a compact set `K ⊆ ℂ` lies in `convexHull ℝ K`. -/
theorem probability_integral_mem_convexHull {L : ℝ} (hL : 0 < L) {K : Set ℂ}
    (hK : IsCompact K) {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ) {p : ℝ → ℝ}
    (hp_int : IntervalIntegrable p volume 0 L) (hp_nonneg : ∀ s, 0 ≤ p s)
    (hp_mass : ∫ s in (0 : ℝ)..L, p s = 1) (hψ_mem : ∀ s, ψ s ∈ K) :
    (∫ s in (0 : ℝ)..L, ψ s * (p s : ℂ)) ∈ convexHull ℝ K := by
  let w : ℂ := ∫ s in (0 : ℝ)..L, ψ s * (p s : ℂ)
  have hC_closed : IsClosed (convexHull ℝ K) := hK.convexHull.isClosed
  by_contra hw_not
  obtain ⟨ℓ, u, hℓ_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ K) hC_closed hw_not
  have hp_complex : IntervalIntegrable (fun s ↦ (p s : ℂ)) volume 0 L :=
    clm_comp_intervalIntegrable Complex.ofRealCLM hp_int
  have hprod_int : IntervalIntegrable (fun s ↦ ψ s * (p s : ℂ)) volume 0 L :=
    hp_complex.continuousOn_mul hψ_cont.continuousOn
  have hℓ_int : ℓ w = ∫ s in (0 : ℝ)..L, ℓ (ψ s * (p s : ℂ)) :=
    (ℓ.intervalIntegral_comp_comm hprod_int).symm
  have hpoint : ∀ s ∈ Icc (0 : ℝ) L, ℓ (ψ s * (p s : ℂ)) ≤ p s * u := by
    intro s _
    have hsmul : ψ s * (p s : ℂ) = p s • ψ s := by rw [Complex.real_smul, mul_comm]
    rw [hsmul, map_smul, smul_eq_mul]
    have hx_le : ℓ (ψ s) ≤ u := (hℓ_lt (ψ s) (subset_convexHull ℝ K (hψ_mem s))).le
    exact mul_le_mul_of_nonneg_left hx_le (hp_nonneg s)
  have hmono : ∫ s in (0 : ℝ)..L, ℓ (ψ s * (p s : ℂ)) ≤ ∫ s in (0 : ℝ)..L, p s * u :=
    intervalIntegral.integral_mono_on hL.le (clm_comp_intervalIntegrable ℓ hprod_int)
      (hp_int.mul_const u) hpoint
  rw [intervalIntegral.integral_mul_const, hp_mass, one_mul, ← hℓ_int] at hmono
  linarith

end ConvexHullHelpers

namespace SmoothConvexBoundary

variable {Ω : Set ℂ} (B : SmoothConvexBoundary Ω)

/-- Every smooth convex boundary parameterization is differentiable on `ℝ`. -/
theorem differentiable_param : Differentiable ℝ B.param :=
  B.contDiff_param.differentiable (by decide)

/-- The derivative `deriv B.param` of a smooth convex boundary parameterization is $C^1$. -/
theorem contDiff_deriv_param : ContDiff ℝ 1 (deriv B.param) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp B.contDiff_param).2.2

/-- Periodic injectivity on open period intervals: for every $s_0 \in \mathbb{R}$ and
$s \in (s_0, s_0 + L)$, $\sigma(s) \ne \sigma(s_0)$. -/
theorem param_ne_of_mem_Ioo (s₀ : ℝ) {s : ℝ} (hs : s ∈ Ioo s₀ (s₀ + B.arcLength)) :
    B.param s ≠ B.param s₀ := by
  intro heq
  have hL : 0 < B.arcLength := B.arcLength_pos
  let red : ℝ → ℝ := fun t ↦ t - ⌊t / B.arcLength⌋ * B.arcLength
  have hred_mem : ∀ t : ℝ, red t ∈ Ico 0 B.arcLength := fun t ↦
    ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (t / B.arcLength))],
     by dsimp only [red]; linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / B.arcLength))]⟩
  have hred_param : ∀ t : ℝ, B.param (red t) = B.param t :=
    fun t ↦ B.periodic_param.sub_int_mul_eq _
  have hred_eq : red s = red s₀ :=
    B.injOn_param (hred_mem s) (hred_mem s₀) (by rw [hred_param, hred_param, heq])
  let m : ℤ := ⌊s / B.arcLength⌋ - ⌊s₀ / B.arcLength⌋
  have hdiff : s - s₀ = (m : ℝ) * B.arcLength := by
    dsimp only [red, m] at hred_eq ⊢; push_cast; linarith
  have hm_pos : (0 : ℝ) < m := pos_of_mul_pos_left (by linarith [hs.1]) hL.le
  have hm_lt : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hs.2]) hL.le
  have hm_int_pos : 0 < m := by exact_mod_cast hm_pos
  have hm_int_lt : m < 1 := by exact_mod_cast hm_lt
  omega

/-- Periodicity of $\sigma'$ with period $L$. -/
theorem periodic_deriv_param : Function.Periodic (deriv B.param) B.arcLength := by
  intro s
  let tr : ℝ → ℝ := fun t ↦ t + B.arcLength
  have hd1 : HasDerivAt B.param (deriv B.param (tr s)) (tr s) :=
    (B.differentiable_param (tr s)).hasDerivAt
  have hd2 : HasDerivAt tr 1 s := by
    change HasDerivAt (fun t : ℝ ↦ id t + B.arcLength) 1 s
    exact (hasDerivAt_id s).add_const B.arcLength
  have hd : HasDerivAt (fun t ↦ B.param (t + B.arcLength)) (deriv B.param (s + B.arcLength)) s :=
    (HasDerivAt.scomp s hd1 hd2).congr_deriv (one_smul ℝ _)
  have heq : (fun t ↦ B.param (t + B.arcLength)) = B.param := funext B.periodic_param
  rw [heq] at hd
  exact hd.deriv.symm

/-- Periodicity of $\nu(\sigma(s))$ with period $L$. -/
theorem periodic_outwardNormal : Function.Periodic B.outwardNormal B.arcLength := by
  intro s
  simp only [outwardNormal_def, B.periodic_deriv_param s]

/-- Global $C^2$ Taylor remainder bound on $\sigma$: there exists $M > 0$ such that
$\|(\sigma(s) - \sigma(s_0)) - (s - s_0)\sigma'(s)\| \le M(s - s_0)^2$ for all $s, s_0$. -/
private theorem exists_param_taylor_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ s s₀ : ℝ,
      ‖(B.param s - B.param s₀) - (s - s₀) • deriv B.param s‖ ≤ M * (s - s₀) ^ 2 := by
  have hL : 0 < B.arcLength := B.arcLength_pos
  have hc1_d : ContDiff ℝ 1 (deriv B.param) := B.contDiff_deriv_param
  have hcont_dd : Continuous (deriv (deriv B.param)) := hc1_d.continuous_deriv_one
  have hdiff_d : Differentiable ℝ (deriv B.param) := B.contDiff_param.differentiable_deriv_two
  have hper_dd : Function.Periodic (deriv (deriv B.param)) B.arcLength := by
    intro s
    let tr : ℝ → ℝ := fun t ↦ t + B.arcLength
    have hd1 : HasDerivAt (deriv B.param) (deriv (deriv B.param) (tr s)) (tr s) :=
      (hdiff_d (tr s)).hasDerivAt
    have hd2 : HasDerivAt tr 1 s := by
      change HasDerivAt (fun t : ℝ ↦ id t + B.arcLength) 1 s
      exact (hasDerivAt_id s).add_const B.arcLength
    have hd : HasDerivAt (fun t ↦ deriv B.param (t + B.arcLength))
        (deriv (deriv B.param) (s + B.arcLength)) s :=
      (HasDerivAt.scomp s hd1 hd2).congr_deriv (one_smul ℝ _)
    have heq : (fun t ↦ deriv B.param (t + B.arcLength)) = deriv B.param :=
      funext B.periodic_deriv_param
    rw [heq] at hd
    exact hd.deriv.symm
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B.arcLength)).exists_bound_of_continuousOn
    hcont_dd.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  have hdd_le : ∀ t : ℝ, ‖deriv (deriv B.param) t‖ ≤ M := by
    intro t
    let r : ℝ := t - ⌊t / B.arcLength⌋ * B.arcLength
    have hr : r ∈ Icc 0 B.arcLength :=
      ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (t / B.arcLength))],
       by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / B.arcLength))]⟩
    rw [← hper_dd.sub_int_mul_eq ⌊t / B.arcLength⌋]
    exact (hM₀ r hr).trans (le_max_left _ _)
  have hlip_d : ∀ u v : ℝ, ‖deriv B.param u - deriv B.param v‖ ≤ M * ‖u - v‖ :=
    fun u v ↦ convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ hdiff_d t) (fun t _ ↦ hdd_le t) (mem_univ v) (mem_univ u)
  refine ⟨M, hM_pos, fun s s₀ ↦ ?_⟩
  let g : ℝ → ℂ := fun u ↦ B.param u - (u - s) • deriv B.param s
  have hg_diff : ∀ u ∈ uIcc s s₀, DifferentiableAt ℝ g u := fun u _ ↦
    (B.differentiable_param u).sub
      ((differentiableAt_id.sub (differentiableAt_const s)).smul_const (deriv B.param s))
  have hg_deriv : ∀ u ∈ uIcc s s₀, ‖deriv g u‖ ≤ M * |s - s₀| := by
    intro u hu
    have hd : HasDerivAt g (deriv B.param u - deriv B.param s) u := by
      have hs1 : HasDerivAt (fun t : ℝ ↦ (t - s) • deriv B.param s) ((1 : ℝ) • deriv B.param s) u :=
        ((hasDerivAt_id u).sub_const s).smul_const (deriv B.param s)
      rw [one_smul] at hs1
      exact (B.differentiable_param u).hasDerivAt.sub hs1
    rw [hd.deriv]
    have hu_le : ‖u - s‖ ≤ |s - s₀| := by
      rw [Real.norm_eq_abs]
      rcases le_total s s₀ with hle | hle
      · rw [uIcc_of_le hle] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hu.2]
      · rw [uIcc_of_ge hle] at hu
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hu.1]
    exact (hlip_d u s).trans (mul_le_mul_of_nonneg_left hu_le hM_pos.le)
  have hmvt := (convex_uIcc s s₀).norm_image_sub_le_of_norm_deriv_le hg_diff hg_deriv
    left_mem_uIcc right_mem_uIcc
  have hg_diff_eq : ‖g s₀ - g s‖ = ‖(B.param s - B.param s₀) - (s - s₀) • deriv B.param s‖ := by
    dsimp only [g]
    rw [← norm_neg]
    congr 1
    simp only [Complex.real_smul]; push_cast; ring
  rw [hg_diff_eq, Real.norm_eq_abs] at hmvt
  have hcomm : |s₀ - s| = |s - s₀| := abs_sub_comm s₀ s
  rw [hcomm] at hmvt
  nlinarith [hmvt, sq_abs (s - s₀)]

/-- Near-diagonal double-layer kernel bound: whenever $|t_1 - t_2| \le \frac{1}{2M}$,
$\mu(\sigma(t_1), \sigma(t_2)) \le \frac{4M}{\pi}$. -/
private theorem doubleLayerKernel_le_of_taylor {M : ℝ} (hM_pos : 0 < M)
    (htaylor : ∀ s s₀ : ℝ,
      ‖(B.param s - B.param s₀) - (s - s₀) • deriv B.param s‖ ≤ M * (s - s₀) ^ 2)
    {t₁ t₂ : ℝ} (ht : |t₁ - t₂| ≤ 1 / (2 * M)) :
    doubleLayerKernel (B.param t₁) (B.outwardNormal t₁) (B.param t₂) ≤ (4 * M) / Real.pi := by
  by_cases h_eq : t₁ = t₂
  · subst h_eq; rw [doubleLayerKernel_self]; positivity
  · have hpos_abs : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr h_eq)
    have hre_orth : (B.outwardNormal t₁ * star ((t₁ - t₂) • deriv B.param t₁)).re = 0 := by
      rw [B.deriv_param_eq_I_mul_outwardNormal t₁, Complex.real_smul, star_mul, star_mul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, ← Complex.star_def]
      have huu : B.outwardNormal t₁ * star (B.outwardNormal t₁) = 1 := by
        rw [Complex.star_def, mul_comm, Complex.conj_mul', B.norm_outwardNormal t₁,
          Complex.ofReal_one, one_pow]
      have hcalc : B.outwardNormal t₁ *
          (star (B.outwardNormal t₁) * -Complex.I * ((t₁ - t₂ : ℝ) : ℂ)) =
          -(((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
        calc B.outwardNormal t₁ *
              (star (B.outwardNormal t₁) * -Complex.I * ((t₁ - t₂ : ℝ) : ℂ))
            = (B.outwardNormal t₁ * star (B.outwardNormal t₁)) *
                (-(((t₁ - t₂ : ℝ) : ℂ) * Complex.I)) := by ring
          _ = -(((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by rw [huu, one_mul]
      rw [hcalc]; simp
    have hre_le : (B.outwardNormal t₁ * star (B.param t₁ - B.param t₂)).re ≤
        M * (t₁ - t₂) ^ 2 := by
      have hsub : (B.outwardNormal t₁ * star (B.param t₁ - B.param t₂)).re =
          (B.outwardNormal t₁ *
            star ((B.param t₁ - B.param t₂) - (t₁ - t₂) • deriv B.param t₁)).re := by
        symm
        rw [star_sub, mul_sub, sub_re, hre_orth, sub_zero]
      rw [hsub]
      calc (B.outwardNormal t₁ *
            star ((B.param t₁ - B.param t₂) - (t₁ - t₂) • deriv B.param t₁)).re
          ≤ ‖B.outwardNormal t₁ *
              star ((B.param t₁ - B.param t₂) - (t₁ - t₂) • deriv B.param t₁)‖ :=
            Complex.re_le_norm _
        _ = ‖(B.param t₁ - B.param t₂) - (t₁ - t₂) • deriv B.param t₁‖ := by
            rw [norm_mul, B.norm_outwardNormal t₁, one_mul, norm_star]
        _ ≤ M * (t₁ - t₂) ^ 2 := htaylor t₁ t₂
    have hchord_ge : |t₁ - t₂| / 2 ≤ ‖B.param t₁ - B.param t₂‖ := by
      have htri : ‖(t₁ - t₂) • deriv B.param t₁‖ -
          ‖(B.param t₁ - B.param t₂) - (t₁ - t₂) • deriv B.param t₁‖ ≤
          ‖B.param t₁ - B.param t₂‖ := by
        have h := norm_sub_norm_le ((t₁ - t₂) • deriv B.param t₁)
          ((t₁ - t₂) • deriv B.param t₁ - (B.param t₁ - B.param t₂))
        rw [sub_sub_cancel, norm_sub_rev] at h
        exact h
      rw [norm_smul, Real.norm_eq_abs, B.norm_deriv_param t₁, mul_one] at htri
      have ht_le : M * (t₁ - t₂) ^ 2 ≤ |t₁ - t₂| / 2 := by
        have hsq : (t₁ - t₂) ^ 2 = |t₁ - t₂| * |t₁ - t₂| := (sq_abs _).symm.trans (sq _)
        rw [hsq, ← mul_assoc]
        have h1 : M * |t₁ - t₂| ≤ 1 / 2 := by
          calc M * |t₁ - t₂| ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left ht hM_pos.le
            _ = 1 / 2 := by field_simp [hM_pos.ne']
        calc M * |t₁ - t₂| * |t₁ - t₂| ≤ (1 / 2) * |t₁ - t₂| :=
              mul_le_mul_of_nonneg_right h1 hpos_abs.le
          _ = |t₁ - t₂| / 2 := by ring
      linarith [htaylor t₁ t₂]
    have hsq_ge : (t₁ - t₂) ^ 2 / 4 ≤ ‖B.param t₁ - B.param t₂‖ ^ 2 := by
      have hsq_eq : (|t₁ - t₂| / 2) ^ 2 = (t₁ - t₂) ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
      nlinarith [hchord_ge, hpos_abs, norm_nonneg (B.param t₁ - B.param t₂)]
    have hsq_pos : 0 < (t₁ - t₂) ^ 2 / 4 := by
      have : 0 < (t₁ - t₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h_eq)
      linarith
    rw [doubleLayerKernel_def]
    have hdiv_le : (B.outwardNormal t₁ * star (B.param t₁ - B.param t₂)).re /
        ‖B.param t₁ - B.param t₂‖ ^ 2 ≤ 4 * M := by
      calc (B.outwardNormal t₁ * star (B.param t₁ - B.param t₂)).re /
            ‖B.param t₁ - B.param t₂‖ ^ 2
          ≤ (M * (t₁ - t₂) ^ 2) / ((t₁ - t₂) ^ 2 / 4) :=
            div_le_div₀ (by positivity) hre_le hsq_pos hsq_ge
        _ = 4 * M := by field_simp [sub_ne_zero.mpr h_eq]
    calc (1 / Real.pi) *
          ((B.outwardNormal t₁ * star (B.param t₁ - B.param t₂)).re /
            ‖B.param t₁ - B.param t₂‖ ^ 2)
        ≤ (1 / Real.pi) * (4 * M) :=
          mul_le_mul_of_nonneg_left hdiv_le (one_div_nonneg.mpr Real.pi_pos.le)
      _ = (4 * M) / Real.pi := by ring

/-- Uniform $C^2$ chord-normal bound: there exists $C \ge 0$ such that
$\mu(\sigma(s), \sigma(s_0)) \le C$ for all $s, s_0 \in \mathbb{R}$. -/
theorem exists_doubleLayerKernel_boundary_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s s₀ : ℝ, doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀) ≤ C := by
  have hL : 0 < B.arcLength := B.arcLength_pos
  obtain ⟨M, hM_pos, htaylor⟩ := B.exists_param_taylor_bound
  let δ : ℝ := min (1 / (2 * M)) (B.arcLength / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let K_far : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) B.arcLength ×ˢ Icc (0 : ℝ) B.arcLength) ∩
      ({p : ℝ × ℝ | δ ≤ |p.1 - p.2|} ∩
        ({p : ℝ × ℝ | δ ≤ |p.1 - p.2 - B.arcLength|} ∩
          {p : ℝ × ℝ | δ ≤ |p.1 - p.2 + B.arcLength|}))
  have hK_far_compact : IsCompact K_far := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    have hc : Continuous fun p : ℝ × ℝ ↦ p.1 - p.2 := continuous_fst.sub continuous_snd
    exact (isClosed_le continuous_const (continuous_abs.comp hc)).inter
      ((isClosed_le continuous_const (continuous_abs.comp (hc.sub continuous_const))).inter
        (isClosed_le continuous_const (continuous_abs.comp (hc.add continuous_const))))
  have hK_ne : K_far.Nonempty := by
    refine ⟨(B.arcLength / 2, 0), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hL.le⟩⟩, ?_, ?_, ?_⟩
    · rw [Set.mem_ofPred]; dsimp only
      rw [sub_zero, abs_of_pos (by positivity)]
      linarith [min_le_right (1 / (2 * M)) (B.arcLength / 4)]
    · rw [Set.mem_ofPred]; dsimp only
      rw [show B.arcLength / 2 - 0 - B.arcLength = -(B.arcLength / 2) by ring,
        abs_neg, abs_of_pos (by positivity)]
      linarith [min_le_right (1 / (2 * M)) (B.arcLength / 4)]
    · rw [Set.mem_ofPred]; dsimp only
      rw [show B.arcLength / 2 - 0 + B.arcLength = 3 * B.arcLength / 2 by ring,
        abs_of_pos (by positivity)]
      linarith [min_le_right (1 / (2 * M)) (B.arcLength / 4)]
  have hfar_pos : ∀ p ∈ K_far, 0 < ‖B.param p.1 - B.param p.2‖ := by
    rintro ⟨u, v⟩ ⟨⟨hu, hv⟩, hd0, hd1, hd2⟩
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    let ru : ℝ := if u = B.arcLength then 0 else u
    let rv : ℝ := if v = B.arcLength then 0 else v
    have hru_mem : ru ∈ Ico 0 B.arcLength := by
      dsimp only [ru]; split_ifs with h <;>
        [exact ⟨le_rfl, hL⟩; exact ⟨hu.1, lt_of_le_of_ne hu.2 h⟩]
    have hrv_mem : rv ∈ Ico 0 B.arcLength := by
      dsimp only [rv]; split_ifs with h <;>
        [exact ⟨le_rfl, hL⟩; exact ⟨hv.1, lt_of_le_of_ne hv.2 h⟩]
    have hpu : B.param ru = B.param u := by
      dsimp only [ru]; split_ifs with h <;> [simpa [h] using (B.periodic_param 0).symm; rfl]
    have hpv : B.param rv = B.param v := by
      dsimp only [rv]; split_ifs with h <;> [simpa [h] using (B.periodic_param 0).symm; rfl]
    have hruv : ru = rv := B.injOn_param hru_mem hrv_mem (by rw [hpu, hpv, heq])
    dsimp only [ru, rv] at hruv
    by_cases huL : u = B.arcLength <;> by_cases hvL : v = B.arcLength <;>
      simp only [huL, hvL, ↓reduceIte] at hruv
    · subst huL hvL; simp [not_le.mpr hδ_pos] at hd0
    · subst huL; rw [← hruv] at hd1; simp [not_le.mpr hδ_pos] at hd1
    · subst hvL; rw [hruv] at hd2; simp [not_le.mpr hδ_pos] at hd2
    · subst hruv; simp [not_le.mpr hδ_pos] at hd0
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hK_far_compact.exists_isMinOn hK_ne
    (continuous_norm.comp ((B.continuous_param.comp continuous_fst).sub
      (B.continuous_param.comp continuous_snd))).continuousOn
  let c_min : ℝ := ‖B.param p_min.1 - B.param p_min.2‖
  have hc_pos : 0 < c_min := hfar_pos p_min hp_min_mem
  refine ⟨max ((4 * M) / Real.pi) (1 / (Real.pi * c_min)), by positivity, fun s s₀ ↦ ?_⟩
  let u : ℝ := s - ⌊s / B.arcLength⌋ * B.arcLength
  let v : ℝ := s₀ - ⌊s₀ / B.arcLength⌋ * B.arcLength
  have hu : u ∈ Icc 0 B.arcLength :=
    ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (s / B.arcLength))],
     by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (s / B.arcLength))]⟩
  have hv : v ∈ Icc 0 B.arcLength :=
    ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (s₀ / B.arcLength))],
     by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (s₀ / B.arcLength))]⟩
  rw [show doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀) =
      doubleLayerKernel (B.param u) (B.outwardNormal u) (B.param v) by
    rw [B.periodic_param.sub_int_mul_eq, B.periodic_outwardNormal.sub_int_mul_eq,
      B.periodic_param.sub_int_mul_eq] ]
  by_cases h0 : |u - v| < δ
  · exact (B.doubleLayerKernel_le_of_taylor hM_pos htaylor
      (h0.le.trans (min_le_left _ _))).trans (le_max_left _ _)
  by_cases h1 : |u - v - B.arcLength| < δ
  · rw [show B.param v = B.param (v + B.arcLength) from (B.periodic_param v).symm]
    exact (B.doubleLayerKernel_le_of_taylor hM_pos htaylor
      ((by simpa [sub_add_eq_sub_sub] using h1.le : |u - (v + B.arcLength)| ≤ δ).trans
        (min_le_left _ _))).trans (le_max_left _ _)
  by_cases h2 : |u - v + B.arcLength| < δ
  · rw [show B.param u = B.param (u + B.arcLength) from (B.periodic_param u).symm,
      show B.outwardNormal u = B.outwardNormal (u + B.arcLength) from
        (B.periodic_outwardNormal u).symm]
    exact (B.doubleLayerKernel_le_of_taylor hM_pos htaylor
      ((by ring_nf at h2 ⊢; exact h2.le : |u + B.arcLength - v| ≤ δ).trans
        (min_le_left _ _))).trans (le_max_left _ _)
  have hc_le : c_min ≤ ‖B.param u - B.param v‖ :=
    isMinOn_iff.mp hp_min_le (u, v) ⟨⟨hu, hv⟩, not_lt.mp h0, not_lt.mp h1, not_lt.mp h2⟩
  have hnorm_pos : 0 < ‖B.param u - B.param v‖ := lt_of_lt_of_le hc_pos hc_le
  rw [doubleLayerKernel_def]
  have hre_norm : (B.outwardNormal u * star (B.param u - B.param v)).re ≤
      ‖B.param u - B.param v‖ := by
    calc (B.outwardNormal u * star (B.param u - B.param v)).re
        ≤ ‖B.outwardNormal u * star (B.param u - B.param v)‖ := Complex.re_le_norm _
      _ = ‖B.param u - B.param v‖ := by
          rw [norm_mul, B.norm_outwardNormal u, one_mul, norm_star]
  have hdiv_far : (B.outwardNormal u * star (B.param u - B.param v)).re /
      ‖B.param u - B.param v‖ ^ 2 ≤ 1 / c_min := by
    calc (B.outwardNormal u * star (B.param u - B.param v)).re /
          ‖B.param u - B.param v‖ ^ 2
        ≤ ‖B.param u - B.param v‖ / ‖B.param u - B.param v‖ ^ 2 :=
          div_le_div_of_nonneg_right hre_norm (sq_nonneg _)
      _ = 1 / ‖B.param u - B.param v‖ := by field_simp [hnorm_pos.ne']
      _ ≤ 1 / c_min := one_div_le_one_div_of_le hc_pos hc_le
  calc (1 / Real.pi) *
        ((B.outwardNormal u * star (B.param u - B.param v)).re /
          ‖B.param u - B.param v‖ ^ 2)
      ≤ (1 / Real.pi) * (1 / c_min) :=
        mul_le_mul_of_nonneg_left hdiv_far (one_div_nonneg.mpr Real.pi_pos.le)
    _ = 1 / (Real.pi * c_min) := by ring
    _ ≤ max ((4 * M) / Real.pi) (1 / (Real.pi * c_min)) := le_max_right _ _

/-- Interval integrability of $\mu(\sigma(s), z)$ for every $z \in \overline{\Omega}$. -/
theorem intervalIntegrable_doubleLayerKernel_of_mem_closure {z : ℂ} (hz : z ∈ closure Ω)
    (a b : ℝ) :
    IntervalIntegrable (fun s ↦ doubleLayerKernel (B.param s) (B.outwardNormal s) z)
      volume a b := by
  have hmeas : Measurable fun s ↦ doubleLayerKernel (B.param s) (B.outwardNormal s) z := by
    simp_rw [doubleLayerKernel_def]
    refine Measurable.mul measurable_const (Measurable.div ?_ ?_)
    · exact (Complex.continuous_re.comp (B.continuous_outwardNormal.mul
        (continuous_star.comp (B.continuous_param.sub continuous_const)))).measurable
    · exact ((continuous_norm.comp (B.continuous_param.sub continuous_const)).pow 2).measurable
  rw [closure_eq_self_union_frontier] at hz
  rcases hz with hz_in | hz_fr
  · refine ContinuousOn.intervalIntegrable ?_
    simp_rw [doubleLayerKernel_def]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div ?_ ?_ ?_)
    · exact (Complex.continuous_re.comp (B.continuous_outwardNormal.mul
        (continuous_star.comp (B.continuous_param.sub continuous_const)))).continuousOn
    · exact ((continuous_norm.comp (B.continuous_param.sub continuous_const)).pow 2).continuousOn
    · intro s _
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (B.param_ne_of_mem hz_in s)))
  · rw [B.frontier_eq_range] at hz_fr
    obtain ⟨s₀, rfl⟩ := hz_fr
    obtain ⟨C, _, hC⟩ := B.exists_doubleLayerKernel_boundary_bound
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := C))).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (B.doubleLayerKernel_nonneg_of_mem_closure (B.param_mem_closure s₀) s)]
        exact hC s s₀)

/-- Endpoint argument jump of the rotated chord $w(s) = (\sigma(s_0) - \sigma(s)) \overline{\nu_0}$:
as $\varepsilon \to 0^+$, $\arg w(s_0 + L - \varepsilon) - \arg w(s_0 + \varepsilon) \to \pi$. -/
private theorem tendsto_arg_rotatedChord_diff (s₀ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        (((B.param s₀ - B.param (s₀ + B.arcLength - ε)) * star (B.outwardNormal s₀)).arg -
          ((B.param s₀ - B.param (s₀ + ε)) * star (B.outwardNormal s₀)).arg))
      (𝓝[>] 0) (𝓝 Real.pi) := by
  let ν₀ : ℂ := B.outwardNormal s₀
  let w : ℝ → ℂ := fun s ↦ (B.param s₀ - B.param s) * star ν₀
  have hνu : ν₀ * star ν₀ = 1 := by
    dsimp only [ν₀]
    rw [Complex.star_def, mul_comm, Complex.conj_mul', B.norm_outwardNormal s₀,
      Complex.ofReal_one, one_pow]
  have hlim_right : Tendsto (fun ε : ℝ ↦ (w (s₀ + ε)).arg) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
    have hsl := (B.differentiable_param s₀).hasDerivAt.tendsto_slope_zero_right
    have hq : Tendsto (fun ε : ℝ ↦ -(ε⁻¹ • (B.param (s₀ + ε) - B.param s₀)) * star ν₀)
        (𝓝[>] 0) (𝓝 (-Complex.I)) := by
      have htarget : -(deriv B.param s₀) * star ν₀ = -Complex.I := by
        rw [B.deriv_param_eq_I_mul_outwardNormal s₀]
        change -(Complex.I * ν₀) * star ν₀ = -Complex.I
        calc -(Complex.I * ν₀) * star ν₀ = -Complex.I * (ν₀ * star ν₀) := by ring
          _ = -Complex.I := by rw [hνu, mul_one]
      rw [← htarget]
      exact hsl.neg.mul_const (star ν₀)
    have harg_cont : Tendsto
        (fun ε : ℝ ↦ (-(ε⁻¹ • (B.param (s₀ + ε) - B.param s₀)) * star ν₀).arg)
        (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
      rw [← Complex.arg_neg_I]
      exact (Complex.continuousAt_arg (Or.inr (by simp))).tendsto.comp hq
    refine harg_cont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hscale : -(ε⁻¹ • (B.param (s₀ + ε) - B.param s₀)) * star ν₀ =
        w (s₀ + ε) * ((ε⁻¹ : ℝ) : ℂ) := by
      dsimp only [w]; simp only [Complex.real_smul]; ring
    rw [hscale, Complex.arg_mul_ofReal _ (inv_pos.mpr hε)]
  have hlim_left : Tendsto (fun ε : ℝ ↦ (w (s₀ + B.arcLength - ε)).arg)
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    let tr : ℝ → ℝ := fun t ↦ s₀ + B.arcLength - t
    have hdL : HasDerivAt B.param (deriv B.param (tr 0)) (tr 0) :=
      (B.differentiable_param (tr 0)).hasDerivAt
    have hd_tr : HasDerivAt tr (-1) 0 := by
      change HasDerivAt (fun t : ℝ ↦ s₀ + B.arcLength - id t) (-1) 0
      exact (hasDerivAt_id 0).const_sub (s₀ + B.arcLength)
    have hd_sub : HasDerivAt (fun t : ℝ ↦ B.param (s₀ + B.arcLength - t))
        (deriv B.param (s₀ + B.arcLength) * -1) 0 := by
      have hs := HasDerivAt.scomp (0 : ℝ) hdL hd_tr
      dsimp only [Function.comp_def, tr] at hs
      rw [sub_zero] at hs
      exact hs.congr_deriv (by simp)
    have hsl := hd_sub.tendsto_slope_zero_right
    have hq : Tendsto
        (fun ε : ℝ ↦ -(ε⁻¹ • (B.param (s₀ + B.arcLength - ε) - B.param (s₀ + B.arcLength))) *
          star ν₀) (𝓝[>] 0) (𝓝 Complex.I) := by
      have htarget : -(deriv B.param (s₀ + B.arcLength) * -1) * star ν₀ = Complex.I := by
        rw [B.periodic_deriv_param s₀, B.deriv_param_eq_I_mul_outwardNormal s₀]
        change -(Complex.I * ν₀ * -1) * star ν₀ = Complex.I
        calc -(Complex.I * ν₀ * -1) * star ν₀ = Complex.I * (ν₀ * star ν₀) := by ring
          _ = Complex.I := by rw [hνu, mul_one]
      rw [← htarget]
      refine (Tendsto.neg ?_).mul_const (star ν₀)
      simpa [slope_def_module, sub_zero, zero_add] using hsl
    have harg_cont : Tendsto
        (fun ε : ℝ ↦ (-(ε⁻¹ • (B.param (s₀ + B.arcLength - ε) - B.param (s₀ + B.arcLength))) *
          star ν₀).arg) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
      rw [← Complex.arg_I]
      exact (Complex.continuousAt_arg (Or.inr (by simp))).tendsto.comp hq
    refine harg_cont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hscale : -(ε⁻¹ • (B.param (s₀ + B.arcLength - ε) - B.param (s₀ + B.arcLength))) *
        star ν₀ = w (s₀ + B.arcLength - ε) * ((ε⁻¹ : ℝ) : ℂ) := by
      dsimp only [w]
      rw [B.periodic_param s₀]
      simp only [Complex.real_smul]; ring
    rw [hscale, Complex.arg_mul_ofReal _ (inv_pos.mpr hε)]
  rw [show Real.pi = Real.pi / 2 - -(Real.pi / 2) by ring]
  exact hlim_left.sub hlim_right

/-- **Boundary Double-Layer Probability Identity**: for every boundary point
$\sigma_0 \in \partial \Omega$, $\int_0^L \mu(\sigma(s), \sigma_0)\,ds = 1$. -/
theorem integral_doubleLayerKernel_eq_one_of_mem_frontier {σ₀ : ℂ} (hσ₀ : σ₀ ∈ frontier Ω) :
    ∫ s in (0 : ℝ)..B.arcLength, doubleLayerKernel (B.param s) (B.outwardNormal s) σ₀ = 1 := by
  have hfr_orig := hσ₀
  rw [B.frontier_eq_range] at hσ₀
  obtain ⟨s₀, rfl⟩ := hσ₀
  let μ : ℝ → ℝ := fun s ↦ doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀)
  have hper_μ : Function.Periodic μ B.arcLength := fun s ↦ by
    simp only [μ, B.periodic_param s, B.periodic_outwardNormal s]
  change ∫ s in (0 : ℝ)..B.arcLength, μ s = 1
  rw [show ∫ s in (0 : ℝ)..B.arcLength, μ s = ∫ s in s₀..(s₀ + B.arcLength), μ s by
    simpa [zero_add] using (hper_μ.intervalIntegral_add_eq s₀ 0).symm]
  obtain ⟨C, _, hC⟩ := B.exists_doubleLayerKernel_boundary_bound
  let ν₀ : ℂ := B.outwardNormal s₀
  let w : ℝ → ℂ := fun s ↦ (B.param s₀ - B.param s) * star ν₀
  have hν0_ne : star ν₀ ≠ 0 :=
    star_ne_zero.mpr (norm_ne_zero_iff.mp (by dsimp [ν₀]; rw [B.norm_outwardNormal]; norm_num))
  have hw_arg_deriv : ∀ s ∈ Ioo s₀ (s₀ + B.arcLength),
      HasDerivAt (fun t ↦ (w t).arg) (Real.pi * μ s) s := by
    intro s hs
    have hw_slit : w s ∈ Complex.slitPlane := by
      have hw_ne : w s ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (B.param_ne_of_mem_Ioo s₀ hs).symm) hν0_ne
      have hre : 0 ≤ (w s).re := by
        rw [show w s = star (ν₀ * star (B.param s₀ - B.param s)) by
          dsimp only [w]; rw [star_mul, star_star, mul_comm], Complex.star_def, conj_re]
        exact B.inner_outwardNormal_nonneg_of_mem_closure (B.param_mem_closure s) s₀
      rcases hre.eq_or_lt with hre0 | hre_pos
      · exact Or.inr fun him0 ↦ hw_ne (Complex.ext hre0.symm him0)
      · exact Or.inl hre_pos
    have hd_w : HasDerivAt w (-deriv B.param s * star ν₀) s := by
      simpa [w] using ((B.differentiable_param s).hasDerivAt.const_sub (B.param s₀)).mul_const
        (star ν₀)
    have hd_im : HasDerivAt (fun t ↦ (w t).arg) (((-deriv B.param s * star ν₀) / w s).im) s := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hd_w.clog_real hw_slit)
      exact (h.congr_deriv (Complex.imCLM_apply _)) |> fun h' ↦ by
        change HasDerivAt (fun t ↦ (Complex.log (w t)).im) _ s at h'
        simpa only [Complex.log_im] using h'
    refine hd_im.congr_deriv ?_
    have hdiv : (-deriv B.param s * star ν₀) / w s =
        (Complex.I * B.outwardNormal s) / (B.param s - B.param s₀) := by
      dsimp only [w]
      rw [mul_div_mul_right _ _ hν0_ne, B.deriv_param_eq_I_mul_outwardNormal s,
        ← neg_sub (B.param s) (B.param s₀), neg_div_neg_eq]
    rw [hdiv]
    exact im_I_mul_div_sub_eq_pi_mul_doubleLayerKernel
  suffices hpi_int : Real.pi * (∫ s in s₀..(s₀ + B.arcLength), μ s) = Real.pi by
    exact mul_left_cancel₀ Real.pi_ne_zero (hpi_int.trans (mul_one Real.pi).symm)
  apply eq_of_forall_dist_le
  intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (B.tendsto_arg_rotatedChord_diff s₀) (δ / 2) (half_pos hδ)
  let M_tail : ℝ := max (2 * Real.pi * C) 1
  have hMt_pos : 0 < M_tail := lt_max_of_lt_right zero_lt_one
  let ε : ℝ := min (η / 2) (min (B.arcLength / 8) (δ / (4 * M_tail)))
  have hε0 : 0 < ε := lt_min (half_pos hη_pos)
    (lt_min (div_pos B.arcLength_pos (by norm_num)) (div_pos hδ (by positivity)))
  have hε_η : dist ε 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hε_arg : dist ((w (s₀ + B.arcLength - ε)).arg - (w (s₀ + ε)).arg) Real.pi < δ / 2 :=
    hη hε0 hε_η
  have hε_L4 : ε < B.arcLength / 4 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [B.arcLength_pos])
  have hε_δ : ε < δ / (2 * M_tail) := by
    have hle : ε ≤ δ / (4 * M_tail) := (min_le_right _ _).trans (min_le_right _ _)
    have hlt : δ / (4 * M_tail) < δ / (2 * M_tail) :=
      div_lt_div_of_pos_left hδ (by positivity) (by linarith)
    exact hle.trans_lt hlt
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ Real.pi * μ s) volume a b :=
    fun a b ↦ (B.intervalIntegrable_doubleLayerKernel_of_mem_closure
      (frontier_subset_closure hfr_orig) a b).const_mul Real.pi
  have hftc : ∫ s in (s₀ + ε)..(s₀ + B.arcLength - ε), Real.pi * μ s =
      (w (s₀ + B.arcLength - ε)).arg - (w (s₀ + ε)).arg := by
    have hsub_Ioo : uIcc (s₀ + ε) (s₀ + B.arcLength - ε) ⊆ Ioo s₀ (s₀ + B.arcLength) := by
      rw [uIcc_of_le (by linarith)]
      exact fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hw_arg_deriv s (hsub_Ioo hs)) (hint_all _ _)
  have hsplit : ∫ s in s₀..(s₀ + B.arcLength), Real.pi * μ s =
      (∫ s in s₀..(s₀ + ε), Real.pi * μ s) +
        (∫ s in (s₀ + ε)..(s₀ + B.arcLength - ε), Real.pi * μ s) +
        (∫ s in (s₀ + B.arcLength - ε)..(s₀ + B.arcLength), Real.pi * μ s) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all s₀ (s₀ + ε)) (hint_all (s₀ + ε) (s₀ + B.arcLength))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (s₀ + ε) (s₀ + B.arcLength - ε))
      (hint_all (s₀ + B.arcLength - ε) (s₀ + B.arcLength))
    linarith
  have htail_bound : ∀ a b : ℝ, |b - a| = ε → ‖∫ s in a..b, Real.pi * μ s‖ ≤ (Real.pi * C) * ε := by
    intro a b hab
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun s ↦ Real.pi * μ s) (C := Real.pi * C) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg Real.pi_pos.le
          (B.doubleLayerKernel_nonneg_of_mem_closure (B.param_mem_closure s₀) s))]
        exact mul_le_mul_of_nonneg_left (hC s s₀) Real.pi_pos.le
    simpa [hab] using h
  have htail1 := htail_bound s₀ (s₀ + ε) (by ring_nf; exact abs_of_pos hε0)
  have htail2 := htail_bound (s₀ + B.arcLength - ε) (s₀ + B.arcLength)
    (by ring_nf; exact abs_of_pos hε0)
  rw [← intervalIntegral.integral_const_mul, hsplit, hftc, Real.dist_eq]
  rw [Real.dist_eq] at hε_arg
  rw [Real.norm_eq_abs] at htail1 htail2
  have hsum_tails : (2 * Real.pi * C) * ε < δ / 2 := by
    calc (2 * Real.pi * C) * ε ≤ M_tail * ε :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le
      _ < M_tail * (δ / (2 * M_tail)) := mul_lt_mul_of_pos_left hε_δ hMt_pos
      _ = δ / 2 := by field_simp [hMt_pos.ne']
  have habs_tri := calc
    |(∫ s in s₀..(s₀ + ε), Real.pi * μ s) +
        ((w (s₀ + B.arcLength - ε)).arg - (w (s₀ + ε)).arg) +
        (∫ s in (s₀ + B.arcLength - ε)..(s₀ + B.arcLength), Real.pi * μ s) - Real.pi|
      = |((∫ s in s₀..(s₀ + ε), Real.pi * μ s) +
            (∫ s in (s₀ + B.arcLength - ε)..(s₀ + B.arcLength), Real.pi * μ s)) +
          (((w (s₀ + B.arcLength - ε)).arg - (w (s₀ + ε)).arg) - Real.pi)| := by ring_nf
    _ ≤ |(∫ s in s₀..(s₀ + ε), Real.pi * μ s) +
          (∫ s in (s₀ + B.arcLength - ε)..(s₀ + B.arcLength), Real.pi * μ s)| +
        |((w (s₀ + B.arcLength - ε)).arg - (w (s₀ + ε)).arg) - Real.pi| := abs_add_le _ _
    _ ≤ |∫ s in s₀..(s₀ + ε), Real.pi * μ s| +
        |∫ s in (s₀ + B.arcLength - ε)..(s₀ + B.arcLength), Real.pi * μ s| +
        |((w (s₀ + B.arcLength - ε)).arg - (w (s₀ + ε)).arg) - Real.pi| :=
      by
      linarith [abs_add_le (∫ s in s₀..(s₀ + ε), Real.pi * μ s)
        (∫ s in (s₀ + B.arcLength - ε)..(s₀ + B.arcLength), Real.pi * μ s)]
  linarith

end SmoothConvexBoundary

end Complex
