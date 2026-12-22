module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moving-Boundary Leibniz Differentiation, Interface Chain Rule, and Parabolic Integration by Parts

This module develops continuity and one-sided (`HasDerivWithinAt` and `derivWithin` on
$[t_1, t_2]$) and two-sided (`HasDerivAt`) Leibniz differentiation rules for moving-limit interval
integrals on compact space-time rectangles $[A, B] \times [t_1, t_2]$ without global
$C^1(\mathbb{R}^2)$ extension assumptions. Continuity and normed-space Leibniz rules are proved for
functions valued in real normed and Banach spaces, followed by scalar specializations, moving
$L^2$-energy and Volterra kernel differentiation corollaries, the moving-interface chain rule along
$w(s(t), t) = 0$, and guarded spatial integration-by-parts identities on $[0, s]$ ($0 \le s$).

## Main declarations

- `intervalIntegral.continuousOn_slice_left`, `intervalIntegral.intervalIntegrable_slice_left`,
  `intervalIntegral.continuousOn_integral_upper_of_continuousOn`,
  `intervalIntegral.continuousOn_integral_of_continuousOn`: slice integrability and continuity of
  moving-limit Bochner interval integrals on compact space-time rectangles.
- `intervalIntegral.hasDerivWithinAt_integral_upper_smul_of_continuousOn`,
  `intervalIntegral.hasDerivWithinAt_integral_smul_of_continuousOn`,
  `intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn`,
  `intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn`,
  `intervalIntegral.hasDerivWithinAt_integral_of_continuousOn`,
  `intervalIntegral.derivWithin_integral_upper_of_continuousOn`,
  `intervalIntegral.derivWithin_integral_of_continuousOn`,
  `intervalIntegral.hasDerivAt_integral_upper_of_continuousOn`,
  `intervalIntegral.hasDerivAt_integral_lower_of_continuousOn`,
  `intervalIntegral.hasDerivAt_integral_of_continuousOn`: relative and two-sided moving-boundary
  Leibniz differentiation rules on compact space-time rectangles.
- `intervalIntegral.hasDerivWithinAt_half_integral_sq`,
  `intervalIntegral.hasDerivAt_half_integral_sq`,
  `intervalIntegral.hasDerivAt_integral_kernel_mul`,
  `intervalIntegral.hasDerivAt_integral_kernel_mul_lower`,
  `hasDerivAt_comp_moving_interface`,
  `intervalIntegral.integral_mul_deriv2_eq_of_nonneg`: moving $L^2$-energy, Volterra moving-limit,
  moving-interface chain-rule, and parabolic integration-by-parts corollaries.

## References

* Yi Zhou, Wei Han, *Blow up for some semilinear wave equations in multi-space dimensions*,
  arXiv:1207.5306 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

section MovingLimitContinuity

open MeasureTheory Set Filter Topology

namespace intervalIntegral

/-- If $(x, y) \mapsto F(x, y)$ is jointly continuous on $s \times t$ and $y \in t$, then the
slice $x \mapsto F(x, y)$ is continuous on $s$. -/
theorem continuousOn_slice_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X → Y → Z} {s : Set X} {t : Set Y} {y : Y}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ t)) (hy : y ∈ t) :
    ContinuousOn (fun x ↦ F x y) s :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩

/-- If $F : \mathbb{R} \to \mathbb{R} \to E$ is jointly continuous on $[A, B] \times [t_1, t_2]$,
$u, v \in [A, B]$, and $t \in [t_1, t_2]$, then $x \mapsto F(x, t)$ is interval-integrable between
$u$ and $v$. -/
theorem intervalIntegrable_slice_left {E : Type*} [NormedAddCommGroup E] {F : ℝ → ℝ → E}
    {A B t₁ t₂ u v t : ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hu : u ∈ Icc A B) (hv : v ∈ Icc A B) (ht : t ∈ Icc t₁ t₂) :
    IntervalIntegrable (fun x ↦ F x t) volume u v :=
  ((continuousOn_slice_left hF ht).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

/-- If $F : \mathbb{R} \to \mathbb{R} \to E$ is jointly continuous on $[A, B] \times [t_1, t_2]$,
$a \in [A, B]$, and $s : \mathbb{R} \to \mathbb{R}$ is continuous on $[t_1, t_2]$ with
$s([t_1, t_2]) \subseteq [A, B]$, then $t \mapsto \int_a^{s(t)} F(x, t)\,\mathrm{d}x$ is continuous
on $[t_1, t_2]$. -/
theorem continuousOn_integral_upper_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} {s : ℝ → ℝ} {A B t₁ t₂ a : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (ha : a ∈ Icc A B) (hs : ContinuousOn s (Icc t₁ t₂))
    (hs_mem : MapsTo s (Icc t₁ t₂) (Icc A B)) :
    ContinuousOn (fun t ↦ ∫ x in a..(s t), F x t) (Icc t₁ t₂) := by
  intro t₀ ht₀
  have hK_comp : IsCompact (Icc A B ×ˢ Icc t₁ t₂) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, _, hp₀_max⟩ :=
    hK_comp.exists_isMaxOn ⟨(a, t₀), ha, ht₀⟩ (continuous_norm.comp_continuousOn hF)
  set M : ℝ := ‖Function.uncurry F p₀‖
  have hF_le : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂, ‖F x t‖ ≤ M :=
    fun x hx t ht ↦ isMaxOn_iff.mp hp₀_max (x, t) ⟨hx, ht⟩
  have hunif := Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hF)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hBA1 : 0 < B - A + 1 := by linarith [ha.1, ha.2]
  have hM1 : 0 < M + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hF_unif⟩ := hunif (ε / (2 * (B - A + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hs_cont⟩ := Metric.continuousWithinAt_iff.mp (hs t₀ ht₀)
    (ε / (2 * (M + 1))) (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have hst : s t ∈ Icc A B := hs_mem ht
  have hst₀ : s t₀ ∈ Icc A B := hs_mem ht₀
  have hsplit : (∫ x in a..(s t), F x t) - (∫ x in a..(s t₀), F x t₀) =
      (∫ x in a..(s t₀), (F x t - F x t₀)) + ∫ x in (s t₀)..(s t), F x t := by
    have hadj := (integral_add_adjacent_intervals
      (intervalIntegrable_slice_left hF ha hst₀ ht)
      (intervalIntegrable_slice_left hF hst₀ hst ht)).symm
    have hsub := (integral_sub (intervalIntegrable_slice_left hF ha hst₀ ht)
      (intervalIntegrable_slice_left hF ha hst₀ ht₀)).symm
    rw [hadj, add_sub_right_comm, hsub]
  have h1 : ‖∫ x in a..(s t₀), (F x t - F x t₀)‖ ≤ (ε / (2 * (B - A + 1))) * |s t₀ - a| :=
    norm_integral_le_of_norm_le_const fun x hx ↦ by
      rw [← dist_eq_norm]
      exact (hF_unif (x, t) ⟨uIcc_subset_Icc ha hst₀ (uIoc_subset_uIcc hx), ht⟩
        (x, t₀) ⟨uIcc_subset_Icc ha hst₀ (uIoc_subset_uIcc hx), ht₀⟩
        (by simpa [Prod.dist_eq] using lt_of_lt_of_le hdist (min_le_left _ _))).le
  have h2 : ‖∫ x in (s t₀)..(s t), F x t‖ ≤ M * |s t - s t₀| :=
    norm_integral_le_of_norm_le_const fun x hx ↦
      hF_le x (uIcc_subset_Icc hst₀ hst (uIoc_subset_uIcc hx)) t ht
  have hsa : |s t₀ - a| ≤ B - A :=
    abs_sub_le_iff.mpr ⟨by linarith [hst₀.2, ha.1], by linarith [ha.2, hst₀.1]⟩
  have hst_lt : |s t - s t₀| < ε / (2 * (M + 1)) := by
    simpa [Real.dist_eq] using hs_cont ht (lt_of_lt_of_le hdist (min_le_right _ _))
  have hb1 : (ε / (2 * (B - A + 1))) * |s t₀ - a| < ε / 2 :=
    calc (ε / (2 * (B - A + 1))) * |s t₀ - a|
        ≤ (ε / (2 * (B - A + 1))) * (B - A) :=
          mul_le_mul_of_nonneg_left hsa (div_nonneg hε.le (by positivity))
      _ < (ε / (2 * (B - A + 1))) * (B - A + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hBA1.ne']
  have hb2 : M * |s t - s t₀| < ε / 2 :=
    calc M * |s t - s t₀|
        ≤ (M + 1) * |s t - s t₀| := by nlinarith [abs_nonneg (s t - s t₀)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hst_lt hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  rw [dist_eq_norm, hsplit]
  linarith [norm_add_le (∫ x in a..(s t₀), (F x t - F x t₀)) (∫ x in (s t₀)..(s t), F x t)]

/-- If $F : \mathbb{R} \to \mathbb{R} \to E$ is jointly continuous on $[A, B] \times [t_1, t_2]$
and $r, s : \mathbb{R} \to \mathbb{R}$ are continuous on $[t_1, t_2]$ with values in $[A, B]$, then
$t \mapsto \int_{r(t)}^{s(t)} F(x, t)\,\mathrm{d}x$ is continuous on $[t_1, t_2]$. -/
theorem continuousOn_integral_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} {r s : ℝ → ℝ} {A B t₁ t₂ : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hr : ContinuousOn r (Icc t₁ t₂)) (hs : ContinuousOn s (Icc t₁ t₂))
    (hr_mem : MapsTo r (Icc t₁ t₂) (Icc A B)) (hs_mem : MapsTo s (Icc t₁ t₂) (Icc A B)) :
    ContinuousOn (fun t ↦ ∫ x in (r t)..(s t), F x t) (Icc t₁ t₂) := by
  intro t₀ ht₀
  have hA : A ∈ Icc A B := ⟨le_rfl, (hr_mem ht₀).1.trans (hr_mem ht₀).2⟩
  have hsub : ContinuousOn
      (fun t ↦ (∫ x in A..(s t), F x t) - ∫ x in A..(r t), F x t) (Icc t₁ t₂) :=
    (continuousOn_integral_upper_of_continuousOn hF hA hs hs_mem).sub
      (continuousOn_integral_upper_of_continuousOn hF hA hr hr_mem)
  refine (hsub.congr fun t ht ↦ ?_) t₀ ht₀
  exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
    (intervalIntegrable_slice_left hF hA (hr_mem ht) ht)
    (intervalIntegrable_slice_left hF (hr_mem ht) (hs_mem ht) ht))

end intervalIntegral

end MovingLimitContinuity

section MovingBoundaryLeibniz

open MeasureTheory Set Filter Topology

namespace intervalIntegral

section BanachSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Banach-space relative upper-limit Leibniz rule on $[A, B] \times [t_1, t_2]$: if $F, F_t$ are
jointly continuous on $[A, B] \times [t_1, t_2]$ with $\tau \mapsto F(x, \tau)$ having derivative
$F_t(x, t)$ within $[t_1, t_2]$, $a \in [A, B]$, $t_0 \in [t_1, t_2]$, $s(t) \in [A, B]$ near $t_0$
within $[t_1, t_2]$, and $s$ has derivative $s'$ within $[t_1, t_2]$ at $t_0$, then
$t \mapsto \int_a^{s(t)} F(x, t)\,\mathrm{d}x$ has derivative
$s' \cdot F(s(t_0), t_0) + \int_a^{s(t_0)} F_t(x, t_0)\,\mathrm{d}x$ within $[t_1, t_2]$ at
$t_0$. -/
theorem hasDerivWithinAt_integral_upper_smul_of_continuousOn {F Ft : ℝ → ℝ → E} {s : ℝ → ℝ}
    {A B t₁ t₂ a t₀ s' : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (ha : a ∈ Icc A B) (ht₀ : t₀ ∈ Icc t₁ t₂) (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A B)
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in a..(s t), F x t)
      (s' • F (s t₀) t₀ + ∫ x in a..(s t₀), Ft x t₀) (Icc t₁ t₂) t₀ := by
  have hst₀ : s t₀ ∈ Icc A B := hs_mem.self_of_nhdsWithin ht₀
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have huc_Ft : UniformContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFt
  set ε₁ : ℝ := ε / (3 * (|s t₀ - a| + 1))
  have hε₁ : 0 < ε₁ := by positivity
  rcases Metric.uniformContinuousOn_iff.mp huc_Ft ε₁ hε₁ with ⟨δ₁, hδ₁_pos, hδ₁⟩
  set ε₂ : ℝ := ε / (3 * (|s'| + 1))
  have hε₂ : 0 < ε₂ := by positivity
  rcases Metric.continuousWithinAt_iff.mp (hF (s t₀, t₀) ⟨hst₀, ht₀⟩) ε₂ hε₂ with
    ⟨δ₂, hδ₂_pos, hδ₂⟩
  have hs_lip : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, |s t - s t₀| ≤ (|s'| + 1) * |t - t₀| := by
    filter_upwards [Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hs) one_pos]
      with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, one_mul] at ht
    have htri : |s t - s t₀| ≤ |s t - s t₀ - (t - t₀) * s'| + |(t - t₀) * s'| := by
      simpa [sub_add_cancel] using abs_add_le (s t - s t₀ - (t - t₀) * s') ((t - t₀) * s')
    rw [abs_mul, mul_comm |t - t₀| |s'|] at htri
    linarith
  have hs_lin : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀,
      ‖(s t - s t₀ - (t - t₀) * s') • F (s t₀) t₀‖ ≤ (ε / 3) * |t - t₀| := by
    set ε₃ : ℝ := ε / (3 * (‖F (s t₀) t₀‖ + 1))
    have hε₃ : 0 < ε₃ := by positivity
    filter_upwards [Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hs) hε₃]
      with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at ht
    have hne : ‖F (s t₀) t₀‖ + 1 ≠ 0 := by positivity
    calc ‖(s t - s t₀ - (t - t₀) * s') • F (s t₀) t₀‖
        = |s t - s t₀ - (t - t₀) * s'| * ‖F (s t₀) t₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (ε₃ * |t - t₀|) * ‖F (s t₀) t₀‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ ≤ (ε₃ * |t - t₀|) * (‖F (s t₀) t₀‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hε₃.le (abs_nonneg _))
      _ = (ε / 3) * |t - t₀| := by dsimp [ε₃]; field_simp [hne]
  have ht_close₁ : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, dist t t₀ < δ₁ :=
    tendsto_id.mono_left nhdsWithin_le_nhds |>.eventually (Metric.ball_mem_nhds t₀ hδ₁_pos)
  have ht_close₂ : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, dist t t₀ < δ₂ :=
    tendsto_id.mono_left nhdsWithin_le_nhds |>.eventually (Metric.ball_mem_nhds t₀ hδ₂_pos)
  have hs_close₂ : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, dist (s t) (s t₀) < δ₂ :=
    hs.continuousWithinAt.eventually (Metric.ball_mem_nhds (s t₀) hδ₂_pos)
  filter_upwards [eventually_mem_nhdsWithin, hs_mem, hs_lip, hs_lin,
    ht_close₁, ht_close₂, hs_close₂] with t ht hst hlip hlin hd₁ hd₂ hsd₂
  have hint_F_t_a : IntervalIntegrable (fun x ↦ F x t) volume a (s t₀) :=
    intervalIntegrable_slice_left hF ha hst₀ ht
  have hint_F_t_b : IntervalIntegrable (fun x ↦ F x t) volume (s t₀) (s t) :=
    intervalIntegrable_slice_left hF hst₀ hst ht
  have hint_F_t0 : IntervalIntegrable (fun x ↦ F x t₀) volume a (s t₀) :=
    intervalIntegrable_slice_left hF ha hst₀ ht₀
  have hint_Ft_t0 : IntervalIntegrable (fun x ↦ Ft x t₀) volume a (s t₀) :=
    intervalIntegrable_slice_left hFt ha hst₀ ht₀
  have hsplit : (∫ x in a..(s t), F x t) - (∫ x in a..(s t₀), F x t₀) -
      (t - t₀) • (s' • F (s t₀) t₀ + ∫ x in a..(s t₀), Ft x t₀) =
      (∫ x in a..(s t₀), (F x t - F x t₀ - (t - t₀) • Ft x t₀)) +
        (∫ x in (s t₀)..(s t), (F x t - F (s t₀) t₀)) +
        (s t - s t₀ - (t - t₀) * s') • F (s t₀) t₀ := by
    have hadj := (integral_add_adjacent_intervals hint_F_t_a hint_F_t_b).symm
    have hsub₁ := integral_sub (hint_F_t_a.sub hint_F_t0) (hint_Ft_t0.smul (t - t₀))
    have hsub₂ := integral_sub hint_F_t_a hint_F_t0
    have hsmul := integral_smul (a := a) (b := s t₀) (μ := volume) (t - t₀) (fun x ↦ Ft x t₀)
    have hsub₃ := integral_sub hint_F_t_b (intervalIntegrable_const (c := F (s t₀) t₀))
    have hcst := integral_const (a := s t₀) (b := s t) (F (s t₀) t₀)
    have hlin_smul : (s t - s t₀ - (t - t₀) * s') • F (s t₀) t₀ =
        (s t - s t₀) • F (s t₀) t₀ - ((t - t₀) * s') • F (s t₀) t₀ := sub_smul _ _ _
    dsimp only [Pi.smul_apply] at hsub₁
    rw [hadj, hsub₁, hsub₂, hsmul, hsub₃, hcst, smul_add, smul_smul, hlin_smul]
    abel
  have hE₁ : ‖∫ x in a..(s t₀), (F x t - F x t₀ - (t - t₀) • Ft x t₀)‖ ≤
      (ε / 3) * ‖t - t₀‖ := by
    have hpt : ∀ x ∈ uIoc a (s t₀),
        ‖F x t - F x t₀ - (t - t₀) • Ft x t₀‖ ≤ ε₁ * ‖t - t₀‖ := by
      intro x hx
      have hx_mem : x ∈ Icc A B := uIcc_subset_Icc ha hst₀ (uIoc_subset_uIcc hx)
      have hJ_sub : uIcc t₀ t ⊆ Icc t₁ t₂ := uIcc_subset_Icc ht₀ ht
      let g : ℝ → E := fun τ ↦ F x τ - (τ - t₀) • Ft x t₀
      have hg_deriv : ∀ τ ∈ uIcc t₀ t, HasDerivWithinAt g (Ft x τ - Ft x t₀) (uIcc t₀ t) τ := by
        intro τ hτ
        have hτ_lin : HasDerivWithinAt (fun u ↦ (u - t₀) • Ft x t₀) (Ft x t₀) (uIcc t₀ t) τ := by
          simpa [one_smul] using
            ((hasDerivWithinAt_id τ (uIcc t₀ t)).sub_const t₀).smul_const (Ft x t₀)
        exact ((hderiv x hx_mem τ (hJ_sub hτ)).mono hJ_sub).sub hτ_lin
      have hg_bound : ∀ τ ∈ uIcc t₀ t, ‖Ft x τ - Ft x t₀‖ ≤ ε₁ := fun τ hτ ↦ by
        rw [← dist_eq_norm]
        have hdist_τ : dist (x, τ) (x, t₀) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (abs_sub_left_of_mem_uIcc hτ).trans_lt (Real.dist_eq _ _ ▸ hd₁)
        exact (hδ₁ (x, τ) ⟨hx_mem, hJ_sub hτ⟩ (x, t₀) ⟨hx_mem, ht₀⟩ hdist_τ).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
        (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
      have hg_eq : g t - g t₀ = F x t - F x t₀ - (t - t₀) • Ft x t₀ := by simp [g]; abel
      rwa [hg_eq] at hmvt
    have hne : |s t₀ - a| + 1 ≠ 0 := by positivity
    calc ‖∫ x in a..(s t₀), (F x t - F x t₀ - (t - t₀) • Ft x t₀)‖
        ≤ ε₁ * ‖t - t₀‖ * |s t₀ - a| := norm_integral_le_of_norm_le_const hpt
      _ ≤ ε₁ * (|s t₀ - a| + 1) * ‖t - t₀‖ := by nlinarith [norm_nonneg (t - t₀), hε₁.le]
      _ = (ε / 3) * ‖t - t₀‖ := by dsimp [ε₁]; field_simp [hne]
  have hE₂ : ‖∫ x in (s t₀)..(s t), (F x t - F (s t₀) t₀)‖ ≤ (ε / 3) * ‖t - t₀‖ := by
    have hpt₂ : ∀ x ∈ uIoc (s t₀) (s t), ‖F x t - F (s t₀) t₀‖ ≤ ε₂ := fun x hx ↦ by
      have hx_uIcc : x ∈ uIcc (s t₀) (s t) := uIoc_subset_uIcc hx
      have hx_dist : dist x (s t₀) < δ₂ :=
        (abs_sub_left_of_mem_uIcc hx_uIcc).trans_lt (Real.dist_eq _ _ ▸ hsd₂)
      have hp_dist : dist (x, t) (s t₀, t₀) < δ₂ := by rw [Prod.dist_eq]; exact max_lt hx_dist hd₂
      rw [← dist_eq_norm]
      exact (hδ₂ ⟨uIcc_subset_Icc hst₀ hst hx_uIcc, ht⟩ hp_dist).le
    have hne : |s'| + 1 ≠ 0 := by positivity
    rw [Real.norm_eq_abs (t - t₀)]
    calc ‖∫ x in (s t₀)..(s t), (F x t - F (s t₀) t₀)‖
        ≤ ε₂ * |s t - s t₀| := norm_integral_le_of_norm_le_const hpt₂
      _ ≤ ε₂ * ((|s'| + 1) * |t - t₀|) := mul_le_mul_of_nonneg_left hlip hε₂.le
      _ = (ε / 3) * |t - t₀| := by dsimp [ε₂]; field_simp [hne]
  rw [hsplit]
  have htri₁ := norm_add_le
    ((∫ x in a..(s t₀), (F x t - F x t₀ - (t - t₀) • Ft x t₀)) +
      (∫ x in (s t₀)..(s t), (F x t - F (s t₀) t₀)))
    ((s t - s t₀ - (t - t₀) * s') • F (s t₀) t₀)
  have htri₂ := norm_add_le (∫ x in a..(s t₀), (F x t - F x t₀ - (t - t₀) • Ft x t₀))
    (∫ x in (s t₀)..(s t), (F x t - F (s t₀) t₀))
  rw [Real.norm_eq_abs (t - t₀)] at hE₁ hE₂ ⊢
  linarith

/-- Banach-space relative lower-limit Leibniz rule on $[A, B] \times [t_1, t_2]$. -/
theorem hasDerivWithinAt_integral_lower_smul_of_continuousOn {F Ft : ℝ → ℝ → E} {r : ℝ → ℝ}
    {A B t₁ t₂ b t₀ r' : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (hb : b ∈ Icc A B) (ht₀ : t₀ ∈ Icc t₁ t₂) (hr_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, r t ∈ Icc A B)
    (hr : HasDerivWithinAt r r' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (r t)..b, F x t)
      (-(r' • F (r t₀) t₀) + ∫ x in (r t₀)..b, Ft x t₀) (Icc t₁ t₂) t₀ := by
  have hup := (hasDerivWithinAt_integral_upper_smul_of_continuousOn hF hFt hderiv hb ht₀ hr_mem
    hr).neg
  refine (hup.congr (fun t _ ↦ integral_symm b (r t)) (integral_symm b (r t₀))).congr_deriv ?_
  rw [neg_add, ← integral_symm b (r t₀)]

/-- Banach-space relative doubly-moving-limit Leibniz rule on $[A, B] \times [t_1, t_2]$. -/
theorem hasDerivWithinAt_integral_smul_of_continuousOn {F Ft : ℝ → ℝ → E} {r s : ℝ → ℝ}
    {A B t₁ t₂ t₀ r' s' : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hr_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, r t ∈ Icc A B)
    (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A B)
    (hr : HasDerivWithinAt r r' (Icc t₁ t₂) t₀) (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (r t)..(s t), F x t)
      (s' • F (s t₀) t₀ - r' • F (r t₀) t₀ + ∫ x in (r t₀)..(s t₀), Ft x t₀)
      (Icc t₁ t₂) t₀ := by
  have hrt₀ : r t₀ ∈ Icc A B := hr_mem.self_of_nhdsWithin ht₀
  have hst₀ : s t₀ ∈ Icc A B := hs_mem.self_of_nhdsWithin ht₀
  have hA : A ∈ Icc A B := ⟨le_rfl, hrt₀.1.trans hrt₀.2⟩
  have hdiff :=
    (hasDerivWithinAt_integral_upper_smul_of_continuousOn hF hFt hderiv hA ht₀ hs_mem hs).sub
      (hasDerivWithinAt_integral_upper_smul_of_continuousOn hF hFt hderiv hA ht₀ hr_mem hr)
  have hadj_Ft := integral_add_adjacent_intervals
    (intervalIntegrable_slice_left hFt hA hrt₀ ht₀)
    (intervalIntegrable_slice_left hFt hrt₀ hst₀ ht₀)
  have hev : (fun t ↦ ∫ x in (r t)..(s t), F x t) =ᶠ[𝓝[Icc t₁ t₂] t₀]
      fun t ↦ (∫ x in A..(s t), F x t) - ∫ x in A..(r t), F x t := by
    filter_upwards [eventually_mem_nhdsWithin, hr_mem, hs_mem] with t ht hrt hst
    exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
      (intervalIntegrable_slice_left hF hA hrt ht)
      (intervalIntegrable_slice_left hF hrt hst ht))
  refine (hdiff.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht₀)).congr_deriv ?_
  rw [← hadj_Ft]
  abel

/-- Banach-space two-sided upper-limit Leibniz rule on $[A, B] \times [t_0 - \delta, t_0 + \delta]$
($\delta > 0$). -/
theorem hasDerivAt_integral_upper_smul_of_continuousOn {F Ft : ℝ → ℝ → E} {s : ℝ → ℝ}
    {A B δ a t₀ s' : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F x τ) (Ft x t) t)
    (ha : a ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ x in a..(s t), F x t)
      (s' • F (s t₀) t₀ + ∫ x in a..(s t₀), Ft x t₀) t₀ :=
  (hasDerivWithinAt_integral_upper_smul_of_continuousOn hF hFt
    (fun x hx t ht ↦ (hderiv x hx t ht).hasDerivWithinAt) ha ⟨by linarith, by linarith⟩
    (hs_mem.filter_mono nhdsWithin_le_nhds) hs.hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Banach-space two-sided lower-limit Leibniz rule on $[A, B] \times [t_0 - \delta, t_0 + \delta]$
($\delta > 0$). -/
theorem hasDerivAt_integral_lower_smul_of_continuousOn {F Ft : ℝ → ℝ → E} {r : ℝ → ℝ}
    {A B δ b t₀ r' : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F x τ) (Ft x t) t)
    (hb : b ∈ Icc A B) (hr_mem : ∀ᶠ t in 𝓝 t₀, r t ∈ Icc A B) (hr : HasDerivAt r r' t₀) :
    HasDerivAt (fun t ↦ ∫ x in (r t)..b, F x t)
      (-(r' • F (r t₀) t₀) + ∫ x in (r t₀)..b, Ft x t₀) t₀ :=
  (hasDerivWithinAt_integral_lower_smul_of_continuousOn hF hFt
    (fun x hx t ht ↦ (hderiv x hx t ht).hasDerivWithinAt) hb ⟨by linarith, by linarith⟩
    (hr_mem.filter_mono nhdsWithin_le_nhds) hr.hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Banach-space two-sided doubly-moving-limit Leibniz rule on
$[A, B] \times [t_0 - \delta, t_0 + \delta]$ ($\delta > 0$). -/
theorem hasDerivAt_integral_smul_of_continuousOn {F Ft : ℝ → ℝ → E} {r s : ℝ → ℝ}
    {A B δ t₀ r' s' : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F x τ) (Ft x t) t)
    (hr_mem : ∀ᶠ t in 𝓝 t₀, r t ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B)
    (hr : HasDerivAt r r' t₀) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ x in (r t)..(s t), F x t)
      (s' • F (s t₀) t₀ - r' • F (r t₀) t₀ + ∫ x in (r t₀)..(s t₀), Ft x t₀) t₀ :=
  (hasDerivWithinAt_integral_smul_of_continuousOn hF hFt
    (fun x hx t ht ↦ (hderiv x hx t ht).hasDerivWithinAt) ⟨by linarith, by linarith⟩
    (hr_mem.filter_mono nhdsWithin_le_nhds) (hs_mem.filter_mono nhdsWithin_le_nhds)
    hr.hasDerivWithinAt hs.hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))

end BanachSpace

/-- Relative upper-limit Leibniz rule on $[A, B] \times [t_1, t_2]$ for real-valued integrands:
$t \mapsto \int_a^{s(t)} F(x, t)\,\mathrm{d}x$ has derivative
$F(s(t_0), t_0)\,s' + \int_a^{s(t_0)} F_t(x, t_0)\,\mathrm{d}x$ within $[t_1, t_2]$ at $t_0$. -/
theorem hasDerivWithinAt_integral_upper_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B t₁ t₂ a t₀ s' : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (ha : a ∈ Icc A B) (ht₀ : t₀ ∈ Icc t₁ t₂) (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A B)
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in a..(s t), F x t)
      (F (s t₀) t₀ * s' + ∫ x in a..(s t₀), Ft x t₀) (Icc t₁ t₂) t₀ :=
  (hasDerivWithinAt_integral_upper_smul_of_continuousOn hF hFt hderiv ha ht₀ hs_mem
    hs).congr_deriv (by rw [smul_eq_mul, mul_comm])

/-- Relative lower-limit Leibniz rule on $[A, B] \times [t_1, t_2]$ for real-valued integrands:
$t \mapsto \int_{r(t)}^b F(x, t)\,\mathrm{d}x$ has derivative
$-F(r(t_0), t_0)\,r' + \int_{r(t_0)}^b F_t(x, t_0)\,\mathrm{d}x$ within $[t_1, t_2]$ at $t_0$. -/
theorem hasDerivWithinAt_integral_lower_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    {A B t₁ t₂ b t₀ r' : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (hb : b ∈ Icc A B) (ht₀ : t₀ ∈ Icc t₁ t₂) (hr_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, r t ∈ Icc A B)
    (hr : HasDerivWithinAt r r' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (r t)..b, F x t)
      (-F (r t₀) t₀ * r' + ∫ x in (r t₀)..b, Ft x t₀) (Icc t₁ t₂) t₀ :=
  (hasDerivWithinAt_integral_lower_smul_of_continuousOn hF hFt hderiv hb ht₀ hr_mem
    hr).congr_deriv (by rw [smul_eq_mul]; ring)

/-- Relative doubly-moving-limit Leibniz rule on $[A, B] \times [t_1, t_2]$ for real-valued
integrands: $t \mapsto \int_{r(t)}^{s(t)} F(x, t)\,\mathrm{d}x$ has derivative
$F(s(t_0), t_0)\,s' - F(r(t_0), t_0)\,r' + \int_{r(t_0)}^{s(t_0)} F_t(x, t_0)\,\mathrm{d}x$ within
$[t_1, t_2]$ at $t_0$. -/
theorem hasDerivWithinAt_integral_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {r s : ℝ → ℝ}
    {A B t₁ t₂ t₀ r' s' : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hr_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, r t ∈ Icc A B)
    (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A B)
    (hr : HasDerivWithinAt r r' (Icc t₁ t₂) t₀) (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (r t)..(s t), F x t)
      (F (s t₀) t₀ * s' - F (r t₀) t₀ * r' + ∫ x in (r t₀)..(s t₀), Ft x t₀)
      (Icc t₁ t₂) t₀ :=
  (hasDerivWithinAt_integral_smul_of_continuousOn hF hFt hderiv ht₀ hr_mem hs_mem hr
    hs).congr_deriv (by simp only [smul_eq_mul]; ring)

/-- Guarded `derivWithin` upper-limit Leibniz formula on a nondegenerate time interval
$[t_1, t_2]$ ($t_1 < t_2$). -/
theorem derivWithin_integral_upper_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B t₁ t₂ a t₀ : ℝ} (ht₁₂ : t₁ < t₂)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (ha : a ∈ Icc A B) (ht₀ : t₀ ∈ Icc t₁ t₂) (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A B)
    (hs : DifferentiableWithinAt ℝ s (Icc t₁ t₂) t₀) :
    derivWithin (fun t ↦ ∫ x in a..(s t), F x t) (Icc t₁ t₂) t₀ =
      F (s t₀) t₀ * derivWithin s (Icc t₁ t₂) t₀ + ∫ x in a..(s t₀), Ft x t₀ :=
  (hasDerivWithinAt_integral_upper_of_continuousOn hF hFt hderiv ha ht₀ hs_mem
    hs.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc ht₁₂ t₀ ht₀)

/-- Guarded `derivWithin` doubly-moving-limit Leibniz formula on a nondegenerate time interval
$[t_1, t_2]$ ($t_1 < t_2$). -/
theorem derivWithin_integral_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {r s : ℝ → ℝ}
    {A B t₁ t₂ t₀ : ℝ} (ht₁₂ : t₁ < t₂)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hr_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, r t ∈ Icc A B)
    (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A B)
    (hr : DifferentiableWithinAt ℝ r (Icc t₁ t₂) t₀)
    (hs : DifferentiableWithinAt ℝ s (Icc t₁ t₂) t₀) :
    derivWithin (fun t ↦ ∫ x in (r t)..(s t), F x t) (Icc t₁ t₂) t₀ =
      F (s t₀) t₀ * derivWithin s (Icc t₁ t₂) t₀ -
        F (r t₀) t₀ * derivWithin r (Icc t₁ t₂) t₀ + ∫ x in (r t₀)..(s t₀), Ft x t₀ :=
  (hasDerivWithinAt_integral_of_continuousOn hF hFt hderiv ht₀ hr_mem hs_mem
    hr.hasDerivWithinAt hs.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc ht₁₂ t₀ ht₀)

/-- Two-sided upper-limit Leibniz rule on $[A, B] \times [t_0 - \delta, t_0 + \delta]$
($\delta > 0$) for real-valued integrands. -/
theorem hasDerivAt_integral_upper_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B δ a t₀ s' : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F x τ) (Ft x t) t)
    (ha : a ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ x in a..(s t), F x t)
      (F (s t₀) t₀ * s' + ∫ x in a..(s t₀), Ft x t₀) t₀ :=
  (hasDerivAt_integral_upper_smul_of_continuousOn hδ hF hFt hderiv ha hs_mem hs).congr_deriv
    (by rw [smul_eq_mul, mul_comm])

/-- Two-sided lower-limit Leibniz rule on $[A, B] \times [t_0 - \delta, t_0 + \delta]$
($\delta > 0$) for real-valued integrands. -/
theorem hasDerivAt_integral_lower_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    {A B δ b t₀ r' : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F x τ) (Ft x t) t)
    (hb : b ∈ Icc A B) (hr_mem : ∀ᶠ t in 𝓝 t₀, r t ∈ Icc A B) (hr : HasDerivAt r r' t₀) :
    HasDerivAt (fun t ↦ ∫ x in (r t)..b, F x t)
      (-F (r t₀) t₀ * r' + ∫ x in (r t₀)..b, Ft x t₀) t₀ :=
  (hasDerivAt_integral_lower_smul_of_continuousOn hδ hF hFt hderiv hb hr_mem hr).congr_deriv
    (by rw [smul_eq_mul]; ring)

/-- Two-sided doubly-moving-limit Leibniz rule on $[A, B] \times [t_0 - \delta, t_0 + \delta]$
($\delta > 0$) for real-valued integrands. -/
theorem hasDerivAt_integral_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {r s : ℝ → ℝ}
    {A B δ t₀ r' s' : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F x τ) (Ft x t) t)
    (hr_mem : ∀ᶠ t in 𝓝 t₀, r t ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B)
    (hr : HasDerivAt r r' t₀) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ x in (r t)..(s t), F x t)
      (F (s t₀) t₀ * s' - F (r t₀) t₀ * r' + ∫ x in (r t₀)..(s t₀), Ft x t₀) t₀ :=
  (hasDerivAt_integral_smul_of_continuousOn hδ hF hFt hderiv hr_mem hs_mem hr hs).congr_deriv
    (by simp only [smul_eq_mul]; ring)

/-- Concrete non-vacuity witness for `hasDerivAt_integral_upper_of_continuousOn`: for every
$t_0 \in \mathbb{R}$, $t \mapsto \int_0^t (x + t)\,\mathrm{d}x$ has derivative $3 t_0$ at $t_0$. -/
theorem hasDerivAt_integral_id_add_upper_witness (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, (x + t)) (3 * t₀) t₀ := by
  set A : ℝ := min 0 (t₀ - 1)
  set B : ℝ := max 0 (t₀ + 1)
  have h0 : (0 : ℝ) ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have hmem : ∀ᶠ t in 𝓝 t₀, t ∈ Icc A B :=
    Icc_mem_nhds (lt_of_le_of_lt (min_le_right 0 (t₀ - 1)) (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right 0 (t₀ + 1)))
  have h := hasDerivAt_integral_upper_of_continuousOn (F := fun x t ↦ x + t) (Ft := fun _ _ ↦ 1)
    one_pos (continuous_fst.add continuous_snd).continuousOn continuousOn_const
    (fun x _ t _ ↦ by simpa using (hasDerivAt_id t).const_add x) h0 hmem (hasDerivAt_id t₀)
  exact h.congr_deriv (by simp; ring)

/-- Relative moving $L^2$-energy differentiation rule within $[t_1, t_2]$ at $t_0$:
$t \mapsto \frac{1}{2}\int_0^{s(t)} w(x, t)^2\,\mathrm{d}x$ has derivative
$\frac{1}{2} w(s(t_0), t_0)^2 s' + \int_0^{s(t_0)} w(x, t_0) w_t(x, t_0)\,\mathrm{d}x$. -/
theorem hasDerivWithinAt_half_integral_sq {w wt : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B t₁ t₂ t₀ s' : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Icc A B ×ˢ Icc t₁ t₂))
    (hwt : ContinuousOn (Function.uncurry wt) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ w x τ) (wt x t) (Icc t₁ t₂) t)
    (h0 : (0 : ℝ) ∈ Icc A B) (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A B)
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(s t), w x t ^ 2)
      ((1 / 2 : ℝ) * w (s t₀) t₀ ^ 2 * s' + ∫ x in (0 : ℝ)..(s t₀), w x t₀ * wt x t₀)
      (Icc t₁ t₂) t₀ := by
  have hd_sq : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ w x τ ^ 2) (2 * (w x t * wt x t)) (Icc t₁ t₂) t :=
    fun x hx t ht ↦ (((hderiv x hx t ht).mul (hderiv x hx t ht)).congr
      (fun τ _ ↦ sq (w x τ)) (sq (w x t))).congr_deriv (by ring)
  have hF : ContinuousOn (Function.uncurry fun x t ↦ w x t ^ 2) (Icc A B ×ˢ Icc t₁ t₂) :=
    hw.pow 2
  have hFt : ContinuousOn (Function.uncurry fun x t ↦ 2 * (w x t * wt x t))
      (Icc A B ×ˢ Icc t₁ t₂) := continuousOn_const.mul (hw.mul hwt)
  refine ((hasDerivWithinAt_integral_upper_of_continuousOn hF hFt hd_sq h0 ht₀ hs_mem
    hs).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  linarith [integral_const_mul (a := 0) (b := s t₀) (μ := volume) (2 : ℝ)
    (fun x ↦ w x t₀ * wt x t₀)]

/-- Two-sided moving $L^2$-energy differentiation rule on
$[A, B] \times [t_0 - \delta, t_0 + \delta]$ ($\delta > 0$). -/
theorem hasDerivAt_half_integral_sq {w wt : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B δ t₀ s' : ℝ} (hδ : 0 < δ)
    (hw : ContinuousOn (Function.uncurry w) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hwt : ContinuousOn (Function.uncurry wt) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ w x τ) (wt x t) t)
    (h0 : (0 : ℝ) ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(s t), w x t ^ 2)
      ((1 / 2 : ℝ) * w (s t₀) t₀ ^ 2 * s' + ∫ x in (0 : ℝ)..(s t₀), w x t₀ * wt x t₀) t₀ :=
  (hasDerivWithinAt_half_integral_sq hw hwt
    (fun x hx t ht ↦ (hderiv x hx t ht).hasDerivWithinAt) h0 ⟨by linarith, by linarith⟩
    (hs_mem.filter_mono nhdsWithin_le_nhds) hs.hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Moving $L^2$-energy differentiation rule when the state vanishes on the interface
($w(s(t_0), t_0) = 0$). -/
theorem hasDerivAt_half_integral_sq_of_eq_zero {w wt : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B δ t₀ s' : ℝ} (hδ : 0 < δ)
    (hw : ContinuousOn (Function.uncurry w) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hwt : ContinuousOn (Function.uncurry wt) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ w x τ) (wt x t) t)
    (h0 : (0 : ℝ) ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B)
    (hs : HasDerivAt s s' t₀) (hws : w (s t₀) t₀ = 0) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(s t), w x t ^ 2)
      (∫ x in (0 : ℝ)..(s t₀), w x t₀ * wt x t₀) t₀ :=
  (hasDerivAt_half_integral_sq hδ hw hwt hderiv h0 hs_mem hs).congr_deriv (by rw [hws]; ring)

/-- Relative temporal Volterra moving-upper-limit differentiation rule for
$t \mapsto \int_x^{s(t)} K(x, \sigma) u(\sigma, t)\,\mathrm{d}\sigma$ within $[t_1, t_2]$. -/
theorem hasDerivWithinAt_integral_kernel_mul {K u ut : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B t₁ t₂ x t₀ s' : ℝ} (hK : ContinuousOn (K x) (Icc A B))
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc t₁ t₂))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ σ ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ u σ τ) (ut σ t) (Icc t₁ t₂) t)
    (hx : x ∈ Icc A B) (ht₀ : t₀ ∈ Icc t₁ t₂) (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A B)
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ σ in x..(s t), K x σ * u σ t)
      (K x (s t₀) * u (s t₀) t₀ * s' + ∫ σ in x..(s t₀), K x σ * ut σ t₀)
      (Icc t₁ t₂) t₀ := by
  have hK_prod : ContinuousOn (fun p : ℝ × ℝ ↦ K x p.1) (Icc A B ×ˢ Icc t₁ t₂) :=
    hK.comp continuousOn_fst fun _ hp ↦ hp.1
  exact hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun σ t ↦ K x σ * u σ t) (Ft := fun σ t ↦ K x σ * ut σ t)
    (hK_prod.mul hu) (hK_prod.mul hut)
    (fun σ hσ t ht ↦ (hderiv σ hσ t ht).const_mul (K x σ)) hx ht₀ hs_mem hs

/-- Two-sided temporal Volterra moving-upper-limit differentiation rule on
$[A, B] \times [t_0 - \delta, t_0 + \delta]$ ($\delta > 0$). -/
theorem hasDerivAt_integral_kernel_mul {K u ut : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {A B δ x t₀ s' : ℝ} (hδ : 0 < δ) (hK : ContinuousOn (K x) (Icc A B))
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ σ ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ u σ τ) (ut σ t) t)
    (hx : x ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ σ in x..(s t), K x σ * u σ t)
      (K x (s t₀) * u (s t₀) t₀ * s' + ∫ σ in x..(s t₀), K x σ * ut σ t₀) t₀ :=
  (hasDerivWithinAt_integral_kernel_mul hK hu hut
    (fun σ hσ t ht ↦ (hderiv σ hσ t ht).hasDerivWithinAt) hx ⟨by linarith, by linarith⟩
    (hs_mem.filter_mono nhdsWithin_le_nhds) hs.hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Relative spatial Volterra moving-lower-limit differentiation rule for
$x \mapsto \int_x^b K(x, \sigma) v(\sigma)\,\mathrm{d}\sigma$ within $[A, B]$ at $x_0$. -/
theorem hasDerivWithinAt_integral_kernel_mul_lower {K Kx : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {A B b x₀ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc A B ×ˢ Icc A B))
    (hKx : ContinuousOn (Function.uncurry Kx) (Icc A B ×ˢ Icc A B))
    (hderiv : ∀ x ∈ Icc A B, ∀ σ ∈ Icc A B,
      HasDerivWithinAt (fun y ↦ K y σ) (Kx x σ) (Icc A B) x)
    (hv : ContinuousOn v (Icc A B)) (hb : b ∈ Icc A B) (hx₀ : x₀ ∈ Icc A B) :
    HasDerivWithinAt (fun x ↦ ∫ σ in x..b, K x σ * v σ)
      (-K x₀ x₀ * v x₀ + ∫ σ in x₀..b, Kx x₀ σ * v σ) (Icc A B) x₀ := by
  have hK_swap : ContinuousOn (fun p : ℝ × ℝ ↦ K p.2 p.1) (Icc A B ×ˢ Icc A B) :=
    hK.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hKx_swap : ContinuousOn (fun p : ℝ × ℝ ↦ Kx p.2 p.1) (Icc A B ×ˢ Icc A B) :=
    hKx.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hv_fst : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1) (Icc A B ×ˢ Icc A B) :=
    hv.comp continuousOn_fst fun _ hp ↦ hp.1
  exact (hasDerivWithinAt_integral_lower_of_continuousOn
    (F := fun σ x ↦ K x σ * v σ) (Ft := fun σ x ↦ Kx x σ * v σ)
    (hK_swap.mul hv_fst) (hKx_swap.mul hv_fst)
    (fun σ hσ x hx ↦ (hderiv x hx σ hσ).mul_const (v σ)) hb hx₀
    eventually_mem_nhdsWithin (hasDerivWithinAt_id x₀ (Icc A B))).congr_deriv (by ring)

/-- Two-sided spatial Volterra moving-lower-limit differentiation rule at interior points
$x_0 \in (A, B)$. -/
theorem hasDerivAt_integral_kernel_mul_lower {K Kx : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {A B b x₀ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc A B ×ˢ Icc A B))
    (hKx : ContinuousOn (Function.uncurry Kx) (Icc A B ×ˢ Icc A B))
    (hderiv : ∀ x ∈ Icc A B, ∀ σ ∈ Icc A B,
      HasDerivWithinAt (fun y ↦ K y σ) (Kx x σ) (Icc A B) x)
    (hv : ContinuousOn v (Icc A B)) (hb : b ∈ Icc A B) (hx₀ : x₀ ∈ Ioo A B) :
    HasDerivAt (fun x ↦ ∫ σ in x..b, K x σ * v σ)
      (-K x₀ x₀ * v x₀ + ∫ σ in x₀..b, Kx x₀ σ * v σ) x₀ :=
  (hasDerivWithinAt_integral_kernel_mul_lower hK hKx hderiv hv hb
    (Ioo_subset_Icc_self hx₀)).hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)

end intervalIntegral

end MovingBoundaryLeibniz

section InterfaceChainRuleAndParabolicIBP

open MeasureTheory Set Filter Topology

private lemma hasDerivAt_uncurry_fst {w : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x₀, t₀)) :
    HasDerivAt (fun x ↦ w x t₀) (fderiv ℝ (Function.uncurry w) (x₀, t₀) (1, 0)) x₀ :=
  (HasFDerivAt.comp_hasDerivAt (f := fun x ↦ (x, t₀)) x₀ hw.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id' x₀) (hasDerivAt_const x₀ t₀))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_uncurry_snd {w : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x₀, t₀)) :
    HasDerivAt (fun t ↦ w x₀ t) (fderiv ℝ (Function.uncurry w) (x₀, t₀) (0, 1)) t₀ :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t ↦ (x₀, t)) t₀ hw.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const t₀ x₀) (hasDerivAt_id' t₀))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Moving-interface chain rule: if $(x, t) \mapsto w(x, t)$ is Fréchet differentiable at
$(s(t_0), t_0)$ with spatial partial derivative $w_x$ and temporal partial derivative $w_t$, and
$s$ has derivative $s'$ at $t_0$, then $t \mapsto w(s(t), t)$ has derivative $w_t + s' w_x$ at
$t_0$. -/
theorem hasDerivAt_comp_moving_interface {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t₀ s' wx wt : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (s t₀, t₀))
    (hwx : HasDerivAt (fun x ↦ w x t₀) wx (s t₀)) (hwt : HasDerivAt (fun t ↦ w (s t₀) t) wt t₀)
    (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ w (s t) t) (wt + s' * wx) t₀ := by
  let L := fderiv ℝ (Function.uncurry w) (s t₀, t₀)
  have hLx : L (1, 0) = wx := (hasDerivAt_uncurry_fst hw).unique hwx
  have hLt : L (0, 1) = wt := (hasDerivAt_uncurry_snd hw).unique hwt
  have hcomp : HasDerivAt (fun t ↦ w (s t) t) (L (s', 1)) t₀ :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t ↦ (s t, t)) t₀ hw.hasFDerivAt
      (HasDerivAt.prodMk hs (hasDerivAt_id' t₀))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine hcomp.congr_deriv ?_
  have hdecomp : ((s', (1 : ℝ)) : ℝ × ℝ) = s' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, hLx, hLt, smul_eq_mul, add_comm]

/-- Moving-interface chain rule expressed directly in terms of `deriv` of the spatial and temporal
slices at $(s(t_0), t_0)$. -/
theorem hasDerivAt_comp_moving_interface_deriv {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t₀ s' : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (s t₀, t₀)) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ w (s t) t)
      (deriv (fun t ↦ w (s t₀) t) t₀ + s' * deriv (fun x ↦ w x t₀) (s t₀)) t₀ :=
  hasDerivAt_comp_moving_interface hw (hasDerivAt_uncurry_fst hw).differentiableAt.hasDerivAt
    (hasDerivAt_uncurry_snd hw).differentiableAt.hasDerivAt hs

/-- Interface boundary-vanishing relation: if $w(s(t), t) = 0$ for all $t$ near $t_0$, then
$w_t = -s' w_x$ at $(s(t_0), t_0)$. -/
theorem eq_neg_mul_of_moving_interface_eq_zero {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t₀ s' wx wt : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (s t₀, t₀))
    (hwx : HasDerivAt (fun x ↦ w x t₀) wx (s t₀)) (hwt : HasDerivAt (fun t ↦ w (s t₀) t) wt t₀)
    (hs : HasDerivAt s s' t₀) (hzero : ∀ᶠ t in 𝓝 t₀, w (s t) t = 0) :
    wt = -s' * wx := by
  linarith [(hasDerivAt_comp_moving_interface hw hwx hwt hs).unique
    ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hzero)]

/-- Interface boundary-vanishing relation in `deriv` form: if $w(s(t), t) = 0$ near $t_0$, then
$\partial_t w(s(t_0), t_0) = -s'\,\partial_x w(s(t_0), t_0)$. -/
theorem deriv_time_eq_neg_mul_deriv_space_of_eq_zero {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t₀ s' : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (s t₀, t₀))
    (hs : HasDerivAt s s' t₀) (hzero : ∀ᶠ t in 𝓝 t₀, w (s t) t = 0) :
    deriv (fun t ↦ w (s t₀) t) t₀ = -s' * deriv (fun x ↦ w x t₀) (s t₀) := by
  linarith [(hasDerivAt_comp_moving_interface_deriv hw hs).unique
    ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hzero)]

namespace intervalIntegral

/-- Spatial integration by parts for $\int_0^s w(x) w''(x)\,\mathrm{d}x$ on $[0, s]$ ($0 \le s$):
if $w, w'$ are continuous on $[0, s]$ with derivatives $w', w''$ on $(0, s)$ and $w''$ is
interval-integrable between $0$ and $s$, then
$\int_0^s w(x) w''(x)\,\mathrm{d}x = w(s) w'(s) - w(0) w'(0) - \int_0^s w'(x)^2\,\mathrm{d}x$. -/
theorem integral_mul_deriv2_eq_of_nonneg {w w' w'' : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hw : ContinuousOn w (Icc 0 s)) (hw' : ContinuousOn w' (Icc 0 s))
    (hdw : ∀ x ∈ Ioo 0 s, HasDerivAt w (w' x) x) (hdw' : ∀ x ∈ Ioo 0 s, HasDerivAt w' (w'' x) x)
    (hint_w'' : IntervalIntegrable w'' volume 0 s) :
    (∫ x in (0 : ℝ)..s, w x * w'' x) =
      w s * w' s - w 0 * w' 0 - ∫ x in (0 : ℝ)..s, w' x ^ 2 := by
  have hw_u : ContinuousOn w (uIcc 0 s) := uIcc_of_le hs ▸ hw
  have hw'_u : ContinuousOn w' (uIcc 0 s) := uIcc_of_le hs ▸ hw'
  simpa only [sq] using integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hw_u hw'_u
    (by simpa only [min_eq_left hs, max_eq_right hs] using hdw)
    (by simpa only [min_eq_left hs, max_eq_right hs] using hdw')
    hw'_u.intervalIntegrable hint_w''

/-- Spatial integration by parts for $\int_0^s w'(x) w_t'(x)\,\mathrm{d}x$ on $[0, s]$ ($0 \le s$):
if $w', w_t$ are continuous on $[0, s]$ with spatial derivatives $w'', w_t'$ on $(0, s)$ and
$w'', w_t'$ are interval-integrable between $0$ and $s$, then
$\int_0^s w'(x) w_t'(x)\,\mathrm{d}x =
w'(s) w_t(s) - w'(0) w_t(0) - \int_0^s w''(x) w_t(x)\,\mathrm{d}x$. -/
theorem integral_deriv_mul_deriv_time_eq_of_nonneg {w' w'' wt wt' : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hw' : ContinuousOn w' (Icc 0 s)) (hwt : ContinuousOn wt (Icc 0 s))
    (hdw' : ∀ x ∈ Ioo 0 s, HasDerivAt w' (w'' x) x)
    (hdwt : ∀ x ∈ Ioo 0 s, HasDerivAt wt (wt' x) x)
    (hint_w'' : IntervalIntegrable w'' volume 0 s)
    (hint_wt' : IntervalIntegrable wt' volume 0 s) :
    (∫ x in (0 : ℝ)..s, w' x * wt' x) =
      w' s * wt s - w' 0 * wt 0 - ∫ x in (0 : ℝ)..s, w'' x * wt x :=
  integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (uIcc_of_le hs ▸ hw') (uIcc_of_le hs ▸ hwt)
    (by simpa only [min_eq_left hs, max_eq_right hs] using hdw')
    (by simpa only [min_eq_left hs, max_eq_right hs] using hdwt) hint_w'' hint_wt'

end intervalIntegral

end InterfaceChainRuleAndParabolicIBP
