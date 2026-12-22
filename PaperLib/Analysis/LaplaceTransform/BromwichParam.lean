module

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parametric Bromwich Regularity and Rational Examples

This module extends `PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane` with parametric
spatial smoothness and $x$-differentiation under the Bromwich contour integral, together with
explicit rational examples and sharpness bounds:

1. **Parametric vertical decay (`HasParamVerticalDecay`)**: smoothness in $x \in U$ along
   $\mathrm{Re}(z) = \sigma$, local uniform $O((1 + y^2)^{-1})$ bounds for $z^j \partial_x^k F$,
   commutation of `iteratedDeriv` in $x \in U$ with `bromwichHalfPlane` and
   `bromwichHalfPlaneReal`, and joint $C^m$ / $C^\infty$ regularity on $\mathbb{R} \times U$.
2. **Rational examples and sharpness**: rational Laplace transforms $z \mapsto (z + 1)^{-2}$
   and $z \mapsto (z + 1)^{-3}$ vs. the non-integrable boundary $z \mapsto (z + 1)^{-1}$.

## Main declarations

- `HasParamVerticalDecay`, `hasParamVerticalDecay_iff`, `hasDerivAt_bromwichHalfPlane_param`,
  `iteratedDeriv_bromwichHalfPlane_param`, `contDiffOn_bromwichHalfPlane_param`,
  `contDiffOn_top_bromwichHalfPlane_param`, `iteratedDeriv_bromwichHalfPlaneReal_param`,
  `contDiffOn_bromwichHalfPlaneReal_param`, `contDiffOn_top_bromwichHalfPlaneReal_param`
- `hasHalfPlaneDecay_inv_add_one_sq`, `not_hasHalfPlaneDecay_one_inv_add_one_sq`,
  `not_hasHalfPlaneDecay_inv_add_one`, `integral_Ioi_bromwichHalfPlaneReal_inv_add_one_sq`,
  `bromwichHalfPlaneReal_inv_add_one_sq_ne_zero`, `hasHalfPlaneDecay_inv_add_one_cube`,
  `contDiff_one_bromwichHalfPlaneReal_inv_add_one_cube`
-/

section BromwichParam

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

/-- Parameter-dependent vertical quadratic decay along $\mathrm{Re}(z) = \sigma$ on
$U \subseteq \mathbb{R}$, controlling all joint derivatives of order $\le m$.
The local neighborhood condition in the third conjunct automatically implies `IsOpen U`. -/
@[expose]
public def HasParamVerticalDecay (σ : ℝ) (U : Set ℝ) (m : ℕ) (F : ℂ → ℝ → ℂ) : Prop :=
  (∀ y : ℝ, ContDiffOn ℝ m (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) ∧
  (∀ x ∈ U, AEStronglyMeasurable (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I) x) volume) ∧
  (∀ x₀ ∈ U, ∃ s ∈ 𝓝 x₀, s ⊆ U ∧ ∀ j k : ℕ, j + k ≤ m → ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, ∀ x ∈ s,
      ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
        iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x‖ ≤ C / (1 + y ^ 2))

/-- Unfolding characterization of `HasParamVerticalDecay`. -/
public theorem hasParamVerticalDecay_iff {σ : ℝ} {U : Set ℝ} {m : ℕ} {F : ℂ → ℝ → ℂ} :
    HasParamVerticalDecay σ U m F ↔
      (∀ y : ℝ, ContDiffOn ℝ m (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) ∧
      (∀ x ∈ U, AEStronglyMeasurable (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I) x) volume) ∧
      (∀ x₀ ∈ U, ∃ s ∈ 𝓝 x₀, s ⊆ U ∧ ∀ j k : ℕ, j + k ≤ m → ∃ C : ℝ, 0 ≤ C ∧
        ∀ y : ℝ, ∀ x ∈ s,
          ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
            iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x‖ ≤ C / (1 + y ^ 2)) :=
  Iff.rfl

private lemma aestronglyMeasurable_iteratedDeriv_param {σ : ℝ} {U : Set ℝ} {m : ℕ}
    {F : ℂ → ℝ → ℂ} (hU : IsOpen U)
    (hcd : ∀ y : ℝ, ContDiffOn ℝ m (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U)
    (hmeas : ∀ x ∈ U,
      AEStronglyMeasurable (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I) x) volume) :
    ∀ k ≤ m, ∀ x ∈ U, AEStronglyMeasurable
      (fun y : ℝ ↦ iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x) volume := by
  intro k
  induction k with
  | zero =>
    intro _ x hx
    simpa only [iteratedDeriv_zero] using hmeas x hx
  | succ k ih =>
    intro hk x hx
    have hdiff_y : ∀ y : ℝ, DifferentiableAt ℝ
        (iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I))) x := by
      intro y
      have hk_lt : (k : ℕ∞ω) < m := by exact_mod_cast hk
      have hdw : DifferentiableOn ℝ
          (iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) U :=
        (hcd y).differentiableOn_iteratedDerivWithin hk_lt hU.uniqueDiffOn
      have hda : DifferentiableWithinAt ℝ
          (iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) U x := hdw x hx
      have hev : (iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) =ᶠ[𝓝 x]
          iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
        filter_upwards [hU.mem_nhds hx] with u hu
        exact iteratedDerivWithin_eq_iteratedDeriv hU.uniqueDiffOn
          ((((hcd y) u hu).contDiffAt (hU.mem_nhds hu)).of_le
            (by exact_mod_cast (Nat.le_of_lt hk))) hu
      exact hev.differentiableAt_iff.mp (hda.differentiableAt (hU.mem_nhds hx))
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU x hx
    let N₀ : ℕ := Nat.ceil (2 / δ) + 1
    let step : ℕ → ℝ := fun n ↦ (n : ℝ) + ((N₀ : ℝ) + 1)
    have hlim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ (step n : ℂ) *
        (iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) (x + (step n)⁻¹) -
          iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x)) atTop
        (𝓝 (iteratedDeriv (k + 1) (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x)) := by
      intro y
      rw [iteratedDeriv_succ]
      have hsl := (hdiff_y y).hasDerivAt.tendsto_slope_zero_right
      have hstep : Tendsto (fun n : ℕ ↦ (step n)⁻¹) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨?_, Eventually.of_forall fun n ↦ mem_Ioi.mpr (by dsimp [step, N₀]; positivity)⟩
        exact tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop ((N₀ : ℝ) + 1) tendsto_natCast_atTop_atTop)
      refine (hsl.comp hstep).congr fun n ↦ ?_
      rw [Function.comp_apply, inv_inv, Complex.real_smul]
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (Eventually.of_forall hlim)
    have hx_mem : x + (step n)⁻¹ ∈ U := by
      refine hδU ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      have hN_ge : 2 / δ ≤ step n := by
        have hc : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
        have hn : (Nat.ceil (2 / δ) : ℝ) ≤ step n := by
          dsimp [step, N₀]; norm_cast; omega
        exact hc.trans hn
      calc (step n)⁻¹ ≤ (2 / δ)⁻¹ := inv_anti₀ (by positivity) hN_ge
        _ = δ / 2 := by rw [inv_div]
        _ < δ := half_lt_self hδ_pos
    have h1 := ih (by omega) (x + (step n)⁻¹) hx_mem
    have h2 := ih (by omega) x hx
    exact (h1.sub h2).const_mul (step n : ℂ)

private lemma integrable_param_vertical {σ : ℝ} {U : Set ℝ} {m : ℕ} {F : ℂ → ℝ → ℂ}
    (hU : IsOpen U) (hF : HasParamVerticalDecay σ U m F) {j k : ℕ} (hjk : j + k ≤ m)
    {x : ℝ} (hx : x ∈ U) (t : ℝ) :
    Integrable (fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
        (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
          iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x)) volume := by
  obtain ⟨s, hs, _, hb⟩ := hF.2.2 x hx
  obtain ⟨C, hC, hbd⟩ := hb j k hjk
  have hmeas_F : AEStronglyMeasurable
      (fun y : ℝ ↦ iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x) volume :=
    aestronglyMeasurable_iteratedDeriv_param hU hF.1 hF.2.1 k (by omega) x hx
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
        (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
          iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x)) volume :=
    ((by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).aestronglyMeasurable).mul
      (((by fun_prop : Continuous fun y : ℝ ↦
        ((σ : ℂ) + (y : ℂ) * Complex.I) ^ j).aestronglyMeasurable).mul hmeas_F)
  refine (integrable_inv_one_add_sq.const_mul (Real.exp (σ * t) * C)).mono' hmeas
    (Eventually.of_forall fun y ↦ ?_)
  have hexp : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)‖ = Real.exp (σ * t) := by
    rw [Complex.norm_exp]; simp
  rw [norm_mul, hexp, mul_assoc]
  have hbd' := hbd y x (mem_of_mem_nhds hs)
  rw [div_eq_mul_inv] at hbd'
  exact mul_le_mul_of_nonneg_left hbd' (Real.exp_pos _).le

/-- Parametric first-order derivative under `bromwichHalfPlane`. -/
public theorem hasDerivAt_bromwichHalfPlane_param {σ : ℝ} {U : Set ℝ} (hU : IsOpen U)
    {F F' : ℂ → ℝ → ℂ} (t : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hmeas : ∀ x ∈ U,
      AEStronglyMeasurable (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I) x) volume)
    (hmeas' : AEStronglyMeasurable (fun y : ℝ ↦ F' ((σ : ℂ) + (y : ℂ) * Complex.I) x₀) volume)
    (hdiff : ∀ y : ℝ, ∀ x ∈ U,
      HasDerivAt (F ((σ : ℂ) + (y : ℂ) * Complex.I)) (F' ((σ : ℂ) + (y : ℂ) * Complex.I) x) x)
    {C₀ C₁ : ℝ}
    (hbound₀ : ∀ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * Complex.I) x₀‖ ≤ C₀ / (1 + y ^ 2))
    (hbound₁ : ∃ s ∈ 𝓝 x₀, s ⊆ U ∧ ∀ y : ℝ, ∀ x ∈ s,
      ‖F' ((σ : ℂ) + (y : ℂ) * Complex.I) x‖ ≤ C₁ / (1 + y ^ 2)) :
    HasDerivAt (fun x ↦ bromwichHalfPlane σ (fun z ↦ F z x) t)
      (bromwichHalfPlane σ (fun z ↦ F' z x₀) t) x₀ := by
  obtain ⟨s, hs, hsU, hb₁⟩ := hbound₁
  have hF0_int : Integrable (fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
        F ((σ : ℂ) + (y : ℂ) * Complex.I) x₀) volume := by
    refine (integrable_inv_one_add_sq.const_mul (Real.exp (σ * t) * C₀)).mono'
      (((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).aestronglyMeasurable).mul
        (hmeas x₀ hx₀)) (Eventually.of_forall fun y ↦ ?_)
    have hexp : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)‖ = Real.exp (σ * t) := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, hexp, mul_assoc]
    have hb0 := hbound₀ y
    rw [div_eq_mul_inv] at hb0
    exact mul_le_mul_of_nonneg_left hb0 (Real.exp_pos _).le
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := fun (x y : ℝ) ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
        F ((σ : ℂ) + (y : ℂ) * Complex.I) x)
    (F' := fun (x y : ℝ) ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
        F' ((σ : ℂ) + (y : ℂ) * Complex.I) x)
    (bound := fun y : ℝ ↦ (Real.exp (σ * t) * C₁) * (1 + y ^ 2)⁻¹)
    hs
    (by
      filter_upwards [hU.mem_nhds hx₀] with x hx
      exact ((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).aestronglyMeasurable).mul
        (hmeas x hx))
    hF0_int
    (((by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).aestronglyMeasurable).mul hmeas')
    (Eventually.of_forall fun y x hx ↦ ?_)
    (integrable_inv_one_add_sq.const_mul _)
    (Eventually.of_forall fun y x hx ↦
      (hdiff y x (hsU hx)).const_mul (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)))
  · have heq : (fun x ↦ bromwichHalfPlane σ (fun z ↦ F z x) t) =
        fun x ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
            F ((σ : ℂ) + (y : ℂ) * Complex.I) x := by
      ext x; simp [bromwichHalfPlane_def, verticalLineIntegral_def]
    have heq' : bromwichHalfPlane σ (fun z ↦ F' z x₀) t =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
            F' ((σ : ℂ) + (y : ℂ) * Complex.I) x₀ := by
      simp [bromwichHalfPlane_def, verticalLineIntegral_def]
    rw [heq, heq']
    convert hhd.2.const_mul (1 / (2 * (Real.pi : ℂ)))
  · have hexp : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)‖ = Real.exp (σ * t) := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, hexp, mul_assoc]
    have hb1 := hb₁ y x hx
    rw [div_eq_mul_inv] at hb1
    exact mul_le_mul_of_nonneg_left hb1 (Real.exp_pos _).le

/-- Spatial `iteratedDeriv` commutes with `bromwichHalfPlane` on open $U \subseteq \mathbb{R}$
under `HasParamVerticalDecay`. -/
public theorem iteratedDeriv_bromwichHalfPlane_param {σ : ℝ} {U : Set ℝ} {m k : ℕ}
    {F : ℂ → ℝ → ℂ} (hU : IsOpen U) (hF : HasParamVerticalDecay σ U m F)
    (hk : k ≤ m) {x t : ℝ} (hx : x ∈ U) :
    iteratedDeriv k (fun u : ℝ ↦ bromwichHalfPlane σ (fun z ↦ F z u) t) x =
      bromwichHalfPlane σ (fun z ↦ iteratedDeriv k (F z) x) t := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hagree : (iteratedDeriv k (fun u : ℝ ↦ bromwichHalfPlane σ (fun z ↦ F z u) t)) =ᶠ[𝓝 x]
        fun u : ℝ ↦ bromwichHalfPlane σ (fun z ↦ iteratedDeriv k (F z) u) t := by
      filter_upwards [hU.mem_nhds hx] with u hu
      exact ih (by omega) hu
    rw [iteratedDeriv_succ, hagree.deriv_eq]
    obtain ⟨s, hs, hsU, hb⟩ := hF.2.2 x hx
    obtain ⟨C₀, _, hbd₀⟩ := hb 0 k (by omega)
    obtain ⟨C₁, _, hbd₁⟩ := hb 0 (k + 1) (by omega)
    have hd := hasDerivAt_bromwichHalfPlane_param (σ := σ) hU
      (F := fun z u ↦ iteratedDeriv k (F z) u)
      (F' := fun z u ↦ iteratedDeriv (k + 1) (F z) u) t hx
      (fun u hu ↦ aestronglyMeasurable_iteratedDeriv_param hU hF.1 hF.2.1 k (by omega) u hu)
      (aestronglyMeasurable_iteratedDeriv_param hU hF.1 hF.2.1 (k + 1) hk x hx)
      (fun y u hu ↦ by
        have hk_lt : (k : ℕ∞ω) < m := by exact_mod_cast (by omega : k < m)
        have hdw : DifferentiableOn ℝ
            (iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) U :=
          (hF.1 y).differentiableOn_iteratedDerivWithin hk_lt hU.uniqueDiffOn
        have hda : DifferentiableWithinAt ℝ
            (iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) U u := hdw u hu
        have hev : iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U =ᶠ[𝓝 u]
            iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
          filter_upwards [hU.mem_nhds hu] with w hw
          exact iteratedDerivWithin_eq_iteratedDeriv hU.uniqueDiffOn
            ((((hF.1 y) w hw).contDiffAt (hU.mem_nhds hw)).of_le
              (by exact_mod_cast (by omega : k ≤ m))) hw
        have hda' := hev.differentiableAt_iff.mp (hda.differentiableAt (hU.mem_nhds hu))
        simpa only [iteratedDeriv_succ] using hda'.hasDerivAt)
      (C₀ := C₀) (C₁ := C₁)
      (fun y ↦ by simpa using hbd₀ y x (mem_of_mem_nhds hs))
      ⟨s, hs, hsU, fun y u hu ↦ by simpa using hbd₁ y u hu⟩
    exact hd.deriv

private theorem contDiffOn_bromwichHalfPlane_param_aux {σ : ℝ} {U : Set ℝ} (hU : IsOpen U)
    {m : ℕ} {F : ℂ → ℝ → ℂ} (hF : HasParamVerticalDecay σ U m F) :
    ∀ n j k : ℕ, j + k + n ≤ m →
      ContDiffOn ℝ n (fun p : ℝ × ℝ ↦
        bromwichHalfPlane σ (fun z ↦ z ^ j * iteratedDeriv k (F z) p.2) p.1)
        (Set.univ ×ˢ U) := by
  intro n
  induction n with
  | zero =>
    intro j k hjk
    rw [Nat.cast_zero, contDiffOn_zero]
    rintro ⟨t₀, x₀⟩ hp₀
    obtain ⟨s, hs, _, hb⟩ := hF.2.2 x₀ hp₀.2
    obtain ⟨C, _, hbd⟩ := hb j k (by omega)
    obtain ⟨δ, hδ_pos, hδs⟩ := Metric.mem_nhds_iff.mp hs
    have hcont_at : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ y : ℝ,
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1) *
          (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
            iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2)) (t₀, x₀) := by
      have hnbd : (Metric.ball t₀ 1 ×ˢ Metric.ball x₀ δ) ∈ 𝓝 (t₀, x₀) :=
        prod_mem_nhds (Metric.ball_mem_nhds t₀ one_pos) (Metric.ball_mem_nhds x₀ hδ_pos)
      refine continuousAt_of_dominated (bound := fun y : ℝ ↦
          (Real.exp (|σ| * (|t₀| + 1)) * C) * (1 + y ^ 2)⁻¹) ?_ ?_
        (integrable_inv_one_add_sq.const_mul _) ?_
      · filter_upwards [((isOpen_univ.prod hU).mem_nhds hp₀)] with p hp
        exact (integrable_param_vertical hU hF (by omega) hp.2 p.1).aestronglyMeasurable
      · filter_upwards [hnbd] with p hp
        refine Eventually.of_forall fun y ↦ ?_
        have htb : |p.1| ≤ |t₀| + 1 := by
          have hd : |p.1 - t₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hp.1
          linarith [abs_sub_abs_le_abs_sub p.1 t₀]
        have hexp : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1)‖ ≤
            Real.exp (|σ| * (|t₀| + 1)) := by
          rw [Complex.norm_exp, Complex.re_mul_ofReal]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.exp_le_exp.mpr ((le_abs_self (σ * p.1)).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left htb (abs_nonneg σ)))
        rw [norm_mul, mul_assoc]
        have hbd' := hbd y p.2 (hδs hp.2)
        rw [div_eq_mul_inv] at hbd'
        exact mul_le_mul hexp hbd' (norm_nonneg _) (Real.exp_pos _).le
      · refine Eventually.of_forall fun y ↦ ?_
        have hcexp : ContinuousAt (fun p : ℝ × ℝ ↦
            Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1)) (t₀, x₀) := by fun_prop
        have hcont_x : ContinuousAt
            (iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I))) x₀ := by
          have hco : ContinuousOn
              (iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) U :=
            (hF.1 y).continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : k ≤ m))
              hU.uniqueDiffOn
          have hev : iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U =ᶠ[𝓝 x₀]
              iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
            filter_upwards [hU.mem_nhds hp₀.2] with u hu
            exact iteratedDerivWithin_eq_iteratedDeriv hU.uniqueDiffOn
              ((((hF.1 y) u hu).contDiffAt (hU.mem_nhds hu)).of_le
                (by exact_mod_cast (by omega : k ≤ m))) hu
          exact (continuousAt_congr hev).mp (hco.continuousAt (hU.mem_nhds hp₀.2))
        have hcomp_x : ContinuousAt (fun p : ℝ × ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
            iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2) (t₀, x₀) :=
          (hcont_x.comp (continuous_snd.continuousAt (x := (t₀, x₀)))).const_mul _
        exact hcexp.mul hcomp_x
    have hc : ContinuousWithinAt (fun p : ℝ × ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1) *
            (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
              iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2))
        (Set.univ ×ˢ U) (t₀, x₀) :=
      (hcont_at.const_mul (1 / (2 * (Real.pi : ℂ)))).continuousWithinAt
    have heq : (fun p : ℝ × ℝ ↦ bromwichHalfPlane σ
          (fun z ↦ z ^ j * iteratedDeriv k (F z) p.2) p.1) =
        fun p : ℝ × ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1) *
            (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
              iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2) := by
      ext p; simp [bromwichHalfPlane_def, verticalLineIntegral_def]
    rw [heq]
    exact hc
  | succ n ih =>
    intro j k hjk
    let H : ℝ × ℝ → ℂ := fun p ↦
      bromwichHalfPlane σ (fun z ↦ z ^ j * iteratedDeriv k (F z) p.2) p.1
    let Ht : ℝ × ℝ → ℂ := fun p ↦
      bromwichHalfPlane σ (fun z ↦ z ^ (j + 1) * iteratedDeriv k (F z) p.2) p.1
    let Hx : ℝ × ℝ → ℂ := fun p ↦
      bromwichHalfPlane σ (fun z ↦ z ^ j * iteratedDeriv (k + 1) (F z) p.2) p.1
    let H' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ := fun p ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ht p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Hx p)
    have hHt_cd : ContDiffOn ℝ n Ht (Set.univ ×ˢ U) := ih (j + 1) k (by omega)
    have hHx_cd : ContDiffOn ℝ n Hx (Set.univ ×ˢ U) := ih j (k + 1) (by omega)
    have hH'_cd : ContDiffOn ℝ n H' (Set.univ ×ˢ U) :=
      (contDiffOn_const.smulRight hHt_cd).add (contDiffOn_const.smulRight hHx_cd)
    have hfderiv : ∀ p₀ ∈ Set.univ ×ˢ U, HasFDerivAt H (H' p₀) p₀ := by
      rintro ⟨t₀, x₀⟩ hp₀
      obtain ⟨s, hs, hsU, hb⟩ := hF.2.2 x₀ hp₀.2
      obtain ⟨Ct, _, hbt⟩ := hb (j + 1) k (by omega)
      obtain ⟨Cx, _, hbx⟩ := hb j (k + 1) (by omega)
      obtain ⟨δ, hδ_pos, hδs⟩ := Metric.mem_nhds_iff.mp hs
      have hnbd : (Metric.ball t₀ 1 ×ˢ Metric.ball x₀ δ) ∈ 𝓝 (t₀, x₀) :=
        prod_mem_nhds (Metric.ball_mem_nhds t₀ one_pos) (Metric.ball_mem_nhds x₀ hδ_pos)
      let K : ℝ × ℝ → ℝ → ℂ := fun p y ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1) *
          (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
            iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2)
      let K' : ℝ × ℝ → ℝ → (ℝ × ℝ) →L[ℝ] ℂ := fun p y ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1) *
            (((σ : ℂ) + (y : ℂ) * Complex.I) ^ (j + 1) *
              iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1) *
            (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
              iteratedDeriv (k + 1) (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2))
      have hK'_int_t : Integrable (fun y : ℝ ↦
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t₀) *
            (((σ : ℂ) + (y : ℂ) * Complex.I) ^ (j + 1) *
              iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x₀)) volume :=
        integrable_param_vertical hU hF (by omega) hp₀.2 t₀
      have hK'_int_x : Integrable (fun y : ℝ ↦
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t₀) *
            (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
              iteratedDeriv (k + 1) (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x₀)) volume :=
        integrable_param_vertical hU hF (by omega) hp₀.2 t₀
      have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
        (F := K) (F' := K')
        (bound := fun y : ℝ ↦
          (Real.exp (|σ| * (|t₀| + 1)) * (Ct + Cx)) * (1 + y ^ 2)⁻¹)
        hnbd
        (by
          filter_upwards [((isOpen_univ.prod hU).mem_nhds hp₀)] with p hp
          exact (integrable_param_vertical hU hF (by omega) hp.2 p.1).aestronglyMeasurable)
        (integrable_param_vertical hU hF (by omega) hp₀.2 t₀)
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp_aestronglyMeasurable
            hK'_int_t.aestronglyMeasurable |>.add
          ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℂ
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp_aestronglyMeasurable
              hK'_int_x.aestronglyMeasurable))
        (Eventually.of_forall fun y p hp ↦ ?_)
        (integrable_inv_one_add_sq.const_mul _)
        (Eventually.of_forall fun y p hp ↦ ?_)
      · have hint_K' : ∫ y : ℝ, K' (t₀, x₀) y =
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (∫ y : ℝ,
              Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t₀) *
                (((σ : ℂ) + (y : ℂ) * Complex.I) ^ (j + 1) *
                  iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x₀)) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (∫ y : ℝ,
              Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t₀) *
                (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
                  iteratedDeriv (k + 1) (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x₀)) := by
          have hadd := integral_add
            ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℂ
              (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_comp hK'_int_t)
            ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℂ
              (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_comp hK'_int_x)
          have h1 := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℂ
            (ContinuousLinearMap.fst ℝ ℝ ℝ)).integral_comp_comm hK'_int_t
          have h2 := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℂ
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).integral_comp_comm hK'_int_x
          exact hadd.trans (congrArg₂ (· + ·) h1 h2)
        have hsm := hfd_int.const_smul ((2 * Real.pi)⁻¹ : ℝ)
        have hH'_eq : ((2 * Real.pi)⁻¹ : ℝ) • (∫ y : ℝ, K' (t₀, x₀) y) = H' (t₀, x₀) := by
          rw [hint_K']
          refine ContinuousLinearMap.ext fun q ↦ ?_
          simp only [H', Ht, Hx, bromwichHalfPlane_def, verticalLineIntegral_def, smul_apply,
            add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', Complex.real_smul, one_div, Complex.ofReal_inv,
            Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
        have hH_eq : ((2 * Real.pi)⁻¹ : ℝ) • (fun p : ℝ × ℝ ↦ ∫ y : ℝ, K p y) = H := by
          ext p
          simp only [Pi.smul_apply, K, H, bromwichHalfPlane_def, verticalLineIntegral_def,
            Complex.real_smul, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
        rw [hH_eq, hH'_eq] at hsm
        exact hsm
      · have htb : |p.1| ≤ |t₀| + 1 := by
          have hd : |p.1 - t₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hp.1
          linarith [abs_sub_abs_le_abs_sub p.1 t₀]
        have hexp : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1)‖ ≤
            Real.exp (|σ| * (|t₀| + 1)) := by
          rw [Complex.norm_exp, Complex.re_mul_ofReal]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.exp_le_exp.mpr ((le_abs_self (σ * p.1)).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left htb (abs_nonneg σ)))
        have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
            simp [Prod.norm_def]
        have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
            simp [Prod.norm_def]
        have hxmem : p.2 ∈ s := hδs hp.2
        have hbt' := hbt y p.2 hxmem
        have hbx' := hbx y p.2 hxmem
        rw [div_eq_mul_inv] at hbt' hbx'
        calc ‖K' p y‖
            ≤ ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight _‖ +
                ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight _‖ := norm_add_le _ _
          _ ≤ 1 * (Real.exp (|σ| * (|t₀| + 1)) * (Ct * (1 + y ^ 2)⁻¹)) +
                1 * (Real.exp (|σ| * (|t₀| + 1)) * (Cx * (1 + y ^ 2)⁻¹)) := by
              refine add_le_add ?_ ?_
              · rw [ContinuousLinearMap.norm_smulRight_apply, norm_mul]
                exact mul_le_mul hfst
                  (mul_le_mul hexp hbt' (norm_nonneg _) (Real.exp_pos _).le)
                  (by positivity) zero_le_one
              · rw [ContinuousLinearMap.norm_smulRight_apply, norm_mul]
                exact mul_le_mul hsnd
                  (mul_le_mul hexp hbx' (norm_nonneg _) (Real.exp_pos _).le)
                  (by positivity) zero_le_one
          _ = (Real.exp (|σ| * (|t₀| + 1)) * (Ct + Cx)) * (1 + y ^ 2)⁻¹ := by ring
      · have hpU : p.2 ∈ U := hsU (hδs hp.2)
        have hdx : HasDerivAt (iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)))
            (iteratedDeriv (k + 1) (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2) p.2 := by
          have hk_lt : (k : ℕ∞ω) < m := by exact_mod_cast (by omega : k < m)
          have hdw : DifferentiableOn ℝ
              (iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U) U :=
            (hF.1 y).differentiableOn_iteratedDerivWithin hk_lt hU.uniqueDiffOn
          have hev : iteratedDerivWithin k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) U =ᶠ[𝓝 p.2]
              iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
            filter_upwards [hU.mem_nhds hpU] with w hw
            exact iteratedDerivWithin_eq_iteratedDeriv hU.uniqueDiffOn
              ((((hF.1 y) w hw).contDiffAt (hU.mem_nhds hw)).of_le
                (by exact_mod_cast (by omega : k ≤ m))) hw
          have hda := hev.differentiableAt_iff.mp ((hdw p.2 hpU).differentiableAt (hU.mem_nhds hpU))
          simpa only [iteratedDeriv_succ] using hda.hasDerivAt
        have hdt : HasFDerivAt (fun q : ℝ × ℝ ↦
            Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * q.1))
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
              (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1) *
                ((σ : ℂ) + (y : ℂ) * Complex.I))) p := by
          have h1 : HasDerivAt (fun t : ℝ ↦
              Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t))
              (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.1) *
                ((σ : ℂ) + (y : ℂ) * Complex.I)) p.1 := by
            have hlin : HasDerivAt (fun u : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))
                ((σ : ℂ) + (y : ℂ) * Complex.I) p.1 := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := p.1)).const_mul
                ((σ : ℂ) + (y : ℂ) * Complex.I)
            exact hlin.cexp
          have h2 := h1.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
          refine h2.congr_fderiv ?_
          refine ContinuousLinearMap.ext fun q ↦ ?_
          simp [ContinuousLinearMap.smulRight_apply]
        have hdx2 : HasFDerivAt (fun q : ℝ × ℝ ↦
            ((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
              iteratedDeriv k (F ((σ : ℂ) + (y : ℂ) * Complex.I)) q.2)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
                iteratedDeriv (k + 1) (F ((σ : ℂ) + (y : ℂ) * Complex.I)) p.2)) p := by
          have h2 := ((hdx.const_mul (((σ : ℂ) + (y : ℂ) * Complex.I) ^ j)).hasFDerivAt).comp p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
          refine h2.congr_fderiv ?_
          refine ContinuousLinearMap.ext fun q ↦ ?_
          simp [ContinuousLinearMap.smulRight_apply]
        have hprod := hdt.mul hdx2
        refine hprod.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun q ↦ ?_
        simp only [K', add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.real_smul,
          smul_eq_mul, pow_succ]
        ring
    have hopen : IsOpen (Set.univ ×ˢ U) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hU
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hopen).mpr
      ⟨fun p hp ↦ (hfderiv p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hH'_cd.congr fun p hp ↦ (hfderiv p hp).fderiv

/-- Joint $C^m$ regularity on $\mathbb{R} \times U$ of a parameter-dependent Bromwich integral
under `HasParamVerticalDecay σ U m F`. -/
public theorem contDiffOn_bromwichHalfPlane_param {σ : ℝ} {U : Set ℝ} {m : ℕ}
    {F : ℂ → ℝ → ℂ} (hU : IsOpen U) (hF : HasParamVerticalDecay σ U m F) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ bromwichHalfPlane σ (fun z ↦ F z p.2) p.1)
      (Set.univ ×ˢ U) := by
  simpa using contDiffOn_bromwichHalfPlane_param_aux hU hF m 0 0 (by omega)

/-- Joint $C^\infty$ regularity on $\mathbb{R} \times U$ of a parameter-dependent Bromwich integral
when `HasParamVerticalDecay σ U m F` holds for all $m \in \mathbb{N}$. -/
public theorem contDiffOn_top_bromwichHalfPlane_param {σ : ℝ} {U : Set ℝ}
    {F : ℂ → ℝ → ℂ} (hU : IsOpen U) (hF : ∀ m : ℕ, HasParamVerticalDecay σ U m F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ bromwichHalfPlane σ (fun z ↦ F z p.2) p.1)
      (Set.univ ×ˢ U) :=
  contDiffOn_infty.mpr fun m ↦ contDiffOn_bromwichHalfPlane_param hU (hF m)

/-- Spatial `iteratedDeriv` commutes with `bromwichHalfPlaneReal` on open $U \subseteq \mathbb{R}$
under `HasParamVerticalDecay`. -/
public theorem iteratedDeriv_bromwichHalfPlaneReal_param {σ : ℝ} {U : Set ℝ} {m k : ℕ}
    {F : ℂ → ℝ → ℂ} (hU : IsOpen U) (hF : HasParamVerticalDecay σ U m F)
    (hk : k ≤ m) {x t : ℝ} (hx : x ∈ U) :
    iteratedDeriv k (fun u : ℝ ↦ bromwichHalfPlaneReal σ (fun z ↦ F z u) t) x =
      bromwichHalfPlaneReal σ (fun z ↦ iteratedDeriv k (F z) x) t := by
  have hcd_x : ContDiffOn ℝ k (fun u : ℝ ↦ bromwichHalfPlane σ (fun z ↦ F z u) t) U := by
    have hcomp : ContDiffOn ℝ k (fun u : ℝ ↦ (t, u)) U :=
      contDiffOn_const.prodMk contDiffOn_id
    exact ((contDiffOn_bromwichHalfPlane_param hU (m := m) hF).of_le
      (by exact_mod_cast hk)).comp hcomp (fun u hu ↦ ⟨mem_univ t, hu⟩)
  have hcd_at : ContDiffAt ℝ k (fun u : ℝ ↦ bromwichHalfPlane σ (fun z ↦ F z u) t) x :=
    (hcd_x x hx).contDiffAt (hU.mem_nhds hx)
  have hreal : (fun u : ℝ ↦ bromwichHalfPlaneReal σ (fun z ↦ F z u) t) =
      Complex.reCLM ∘ (fun u : ℝ ↦ bromwichHalfPlane σ (fun z ↦ F z u) t) := rfl
  rw [hreal, iteratedDeriv_eq_iteratedFDeriv,
    Complex.reCLM.iteratedFDeriv_comp_left hcd_at le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ← iteratedDeriv_eq_iteratedFDeriv]
  simpa only [Complex.reCLM_apply, bromwichHalfPlaneReal_def] using
    congrArg Complex.re (iteratedDeriv_bromwichHalfPlane_param hU hF hk hx)

/-- Joint $C^m$ regularity of `bromwichHalfPlaneReal` on $\mathbb{R} \times U$. -/
public theorem contDiffOn_bromwichHalfPlaneReal_param {σ : ℝ} {U : Set ℝ} {m : ℕ}
    {F : ℂ → ℝ → ℂ} (hU : IsOpen U) (hF : HasParamVerticalDecay σ U m F) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ bromwichHalfPlaneReal σ (fun z ↦ F z p.2) p.1)
      (Set.univ ×ˢ U) :=
  Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_bromwichHalfPlane_param hU hF)

/-- Joint $C^\infty$ regularity of `bromwichHalfPlaneReal` on $\mathbb{R} \times U$. -/
public theorem contDiffOn_top_bromwichHalfPlaneReal_param {σ : ℝ} {U : Set ℝ}
    {F : ℂ → ℝ → ℂ} (hU : IsOpen U) (hF : ∀ m : ℕ, HasParamVerticalDecay σ U m F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ bromwichHalfPlaneReal σ (fun z ↦ F z p.2) p.1)
      (Set.univ ×ˢ U) :=
  Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_top_bromwichHalfPlane_param hU hF)

private lemma inv_add_one_pow_decay {n : ℕ} (hn : 2 ≤ n) :
    HasHalfPlaneDecay (-1) (n - 2) (fun z : ℂ ↦ 1 / (z + 1) ^ n) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / (z + 1) ^ n) {z : ℂ | (-1 : ℝ) < z.re} := by
    intro z hz
    have hne : z + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith [mem_ofPred_eq.mp hz]
    exact (((differentiableAt_const (1 : ℂ)).div
      (((differentiableAt_id (𝕜 := ℂ) (x := z)).add_const (1 : ℂ)).pow n)
      (pow_ne_zero n hne))).differentiableWithinAt
  refine ⟨hdiff, fun σ₁ hσ₁ ↦ ?_⟩
  have hc : 0 < σ₁ + 1 := by linarith
  let M : ℝ := max (σ₁ + 1)⁻¹ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(1 + 2 * M) ^ n, by positivity, fun z hz ↦ ?_⟩
  have hre_pos : σ₁ + 1 ≤ ‖z + 1‖ := by
    calc σ₁ + 1 ≤ (z + 1).re := by simp; linarith
      _ ≤ |(z + 1).re| := le_abs_self _
      _ ≤ ‖z + 1‖ := Complex.abs_re_le_norm (z + 1)
  have h1_le : 1 ≤ M * ‖z + 1‖ := by
    calc 1 = (σ₁ + 1)⁻¹ * (σ₁ + 1) := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ M * ‖z + 1‖ := mul_le_mul (le_max_left _ _) hre_pos hc.le hM.le
  have h1z_le : 1 + ‖z‖ ≤ (1 + 2 * M) * ‖z + 1‖ := by
    have hnorm : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) 1
    linarith
  have hpos_z1 : 0 < ‖z + 1‖ := lt_of_lt_of_le hc hre_pos
  have hexp : n - 2 + 2 = n := Nat.sub_add_cancel hn
  dsimp only
  rw [hexp, one_div, norm_inv, norm_pow]
  calc (‖z + 1‖ ^ n)⁻¹
      = (1 + 2 * M) ^ n * (((1 + 2 * M) * ‖z + 1‖) ^ n)⁻¹ := by
        have hne : (1 + 2 * M) ≠ 0 := by positivity
        rw [mul_pow, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero n hne)]
    _ ≤ (1 + 2 * M) ^ n * ((1 + ‖z‖) ^ n)⁻¹ := by gcongr
    _ = (1 + 2 * M) ^ n / (1 + ‖z‖) ^ n := div_eq_mul_inv _ _

/-- The rational function $z \mapsto (z + 1)^{-2}$ satisfies `HasHalfPlaneDecay (-1) 0`. -/
public theorem hasHalfPlaneDecay_inv_add_one_sq :
    HasHalfPlaneDecay (-1) 0 (fun z : ℂ ↦ 1 / (z + 1) ^ 2) :=
  inv_add_one_pow_decay (n := 2) (le_refl 2)

/-- The decay order bound for $z \mapsto (z + 1)^{-2}$ is sharp: it does not satisfy
`HasHalfPlaneDecay (-1) 1`. -/
public theorem not_hasHalfPlaneDecay_one_inv_add_one_sq :
    ¬ HasHalfPlaneDecay (-1) 1 (fun z : ℂ ↦ 1 / (z + 1) ^ 2) := by
  intro h
  obtain ⟨C, _, hb⟩ := h.2 0 (by norm_num)
  let N : ℕ := Nat.ceil C + 2
  have hbN := hb (N : ℂ) (by simp)
  have hnorm : ‖(1 : ℂ) / ((N : ℂ) + 1) ^ 2‖ = ((1 + (N : ℝ)) ^ 2)⁻¹ := by
    rw [one_div, norm_inv, norm_pow]
    congr 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), add_comm]
  have hnorm_N : ‖(N : ℂ)‖ = (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N)]
  rw [hnorm, hnorm_N] at hbN
  have hmul := mul_le_mul_of_nonneg_right hbN (by positivity : 0 ≤ (1 + (N : ℝ)) ^ 3)
  have h2ne : (1 + (N : ℝ)) ^ 2 ≠ 0 := by positivity
  have h3ne : (1 + (N : ℝ)) ^ 3 ≠ 0 := by positivity
  have hlhs : ((1 + (N : ℝ)) ^ 2)⁻¹ * (1 + (N : ℝ)) ^ 3 = 1 + (N : ℝ) := by
    field_simp [h2ne]
  have hrhs : C / (1 + (N : ℝ)) ^ (1 + 2) * (1 + (N : ℝ)) ^ 3 = C := by
    rw [div_mul_cancel₀ _ h3ne]
  rw [hlhs, hrhs] at hmul
  have hc : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hn : (Nat.ceil C : ℝ) + 2 = (N : ℝ) := by dsimp [N]; norm_cast
  linarith

/-- The non-integrable boundary function $z \mapsto (z + 1)^{-1}$ does not satisfy
`HasHalfPlaneDecay (-1) 0`. -/
public theorem not_hasHalfPlaneDecay_inv_add_one :
    ¬ HasHalfPlaneDecay (-1) 0 (fun z : ℂ ↦ 1 / (z + 1)) := by
  intro h
  obtain ⟨C, _, hb⟩ := h.2 0 (by norm_num)
  let N : ℕ := Nat.ceil C + 2
  have hbN := hb (N : ℂ) (by simp)
  have hnorm : ‖(1 : ℂ) / ((N : ℂ) + 1)‖ = (1 + (N : ℝ))⁻¹ := by
    rw [one_div, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), add_comm]
  have hnorm_N : ‖(N : ℂ)‖ = (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N)]
  rw [hnorm, hnorm_N] at hbN
  have hmul := mul_le_mul_of_nonneg_right hbN (by positivity : 0 ≤ (1 + (N : ℝ)) ^ 2)
  have h1ne : (1 + (N : ℝ)) ≠ 0 := by positivity
  have h2ne : (1 + (N : ℝ)) ^ 2 ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ h2ne] at hmul
  have hlhs : (1 + (N : ℝ))⁻¹ * (1 + (N : ℝ)) ^ 2 = 1 + (N : ℝ) := by field_simp
  rw [hlhs] at hmul
  have hc : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hn : (Nat.ceil C : ℝ) + 2 = (N : ℝ) := by dsimp [N]; norm_cast
  linarith

/-- Laplace evaluation for $z \mapsto (z + 1)^{-2}$: its real Bromwich inverse integrates
against $e^{-r t}$ ($r > -1$) on $(0, \infty)$ to $(r + 1)^{-2}$. -/
public theorem integral_Ioi_bromwichHalfPlaneReal_inv_add_one_sq {r : ℝ} (hr : -1 < r) :
    (∫ t in Ioi (0 : ℝ),
      Real.exp (-r * t) * bromwichHalfPlaneReal 0 (fun z : ℂ ↦ 1 / (z + 1) ^ 2) t) =
      1 / (r + 1) ^ 2 := by
  have h := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq
    hasHalfPlaneDecay_inv_add_one_sq (by norm_num : (-1 : ℝ) < 0) hr
  have hre : ((1 : ℂ) / ((r : ℂ) + 1) ^ 2).re = 1 / (r + 1) ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re]
  exact h.trans hre

/-- The real Bromwich inverse `bromwichHalfPlaneReal 0 (fun z ↦ 1 / (z + 1) ^ 2)` is not
identically zero. -/
public theorem bromwichHalfPlaneReal_inv_add_one_sq_ne_zero :
    bromwichHalfPlaneReal 0 (fun z : ℂ ↦ 1 / (z + 1) ^ 2) ≠ 0 := by
  intro h0
  have h := integral_Ioi_bromwichHalfPlaneReal_inv_add_one_sq (r := 0) (by norm_num)
  rw [h0] at h
  simp at h

/-- The rational function $z \mapsto (z + 1)^{-3}$ satisfies `HasHalfPlaneDecay (-1) 1`. -/
public theorem hasHalfPlaneDecay_inv_add_one_cube :
    HasHalfPlaneDecay (-1) 1 (fun z : ℂ ↦ 1 / (z + 1) ^ 3) :=
  inv_add_one_pow_decay (n := 3) (by norm_num)

/-- The real Bromwich inverse of $z \mapsto (z + 1)^{-3}$ is continuously differentiable on
$\mathbb{R}$. -/
public theorem contDiff_one_bromwichHalfPlaneReal_inv_add_one_cube :
    ContDiff ℝ 1 (bromwichHalfPlaneReal 0 (fun z : ℂ ↦ 1 / (z + 1) ^ 3)) :=
  contDiff_bromwichHalfPlaneReal hasHalfPlaneDecay_inv_add_one_cube (by norm_num : (-1 : ℝ) < 0)

end BromwichParam
