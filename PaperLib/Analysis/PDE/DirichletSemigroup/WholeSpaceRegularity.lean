module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Whole-Space Parabolic Regularity and Classical-Mild Equivalence

This module establishes core whole-space regularity and representation results for the heat
equation $\partial_t u - \Delta u = f$ on a finite-dimensional real inner product space $E$:

1. **Parabolic equicontinuity and spatial $C^1$ gradient bounds for bounded mild solutions**
   on positive subslabs $[t_1, T] \times E$ ($t_0 < t_1 \le T$), with uniform constants depending
   only on $E$, $t_1 - t_0$, $T - t_0$, and the $L^\infty$ bounds of the data.
2. **Mild-to-classical $C^{1,2}$ regularity** for bounded mild solutions of semilinear equations
   $\partial_t u - \Delta u = F(u)$ with locally Lipschitz reaction $F$.
3. **Classical-to-mild representation** for bounded classical $C^{1,2}$ solutions of
   $\partial_t u - \Delta u = f$ on $[t_0, T] \times E$, requiring no a priori bounds on $\nabla u$
   or $\Delta u$.

All declarations live in `namespace TauCeti.PDE`.

## Main declarations

* `TauCeti.PDE.heatMildExpr`: the shifted mild expression
  $K_{t-t_0} \star u_0 + \int_{t_0}^t K_{t-s} \star f(s)\,ds$ via `TauCeti.heatCauchyPotential`.
* `TauCeti.PDE.exists_uniform_spatial_fderiv_and_parabolic_holder_of_heatMildExpr`: uniform $C^1$
  gradient bound and parabolic Hölder (equicontinuity) estimate on $[t_1, T] \times E$.
* `TauCeti.PDE.isClassical_of_heatMildExpr_lipschitz`: bounded mild solutions with locally
  Lipschitz nonlinearity are classical $C^{1,2}$ on $(t_0, T) \times E$.
* `TauCeti.PDE.heatMildExpr_of_bounded_classical`: bounded classical $C^{1,2}$ solutions on
  $[t_0, T] \times E$ satisfy the mild representation.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff Convolution Interval NNReal

section WholeSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The shifted mild/Duhamel expression for $\partial_t u - \Delta u = f$ starting at time $t_0$:
$u(t, x) = (K_{t - t_0} \star u_0)(x) + \int_{t_0}^t (K_{t - s} \star f(s))(x)\,ds$. -/
def heatMildExpr (u₀ : E → ℝ) (f : ℝ → E → ℝ) (t₀ t : ℝ) (x : E) : ℝ :=
  TauCeti.heatCauchyPotential u₀ (t - t₀) x +
    ∫ s in t₀..t, TauCeti.heatCauchyPotential (f s) (t - s) x

/-- Definitional unfolding lemma for `heatMildExpr`. -/
theorem heatMildExpr_def (u₀ : E → ℝ) (f : ℝ → E → ℝ) (t₀ t : ℝ) (x : E) :
    heatMildExpr u₀ f t₀ t x =
      TauCeti.heatCauchyPotential u₀ (t - t₀) x +
        ∫ s in t₀..t, TauCeti.heatCauchyPotential (f s) (t - s) x :=
  (rfl)

@[simp]
theorem heatMildExpr_self (u₀ : E → ℝ) (f : ℝ → E → ℝ) (t₀ : ℝ) (x : E) :
    heatMildExpr u₀ f t₀ t₀ x = u₀ x := by
  simp [heatMildExpr]

/-! ### Private Helpers for Heat Potentials and Shifting -/

/-- Nonnegative `L¹` gradient scaling constant for the heat kernel on `E`. -/
private lemma exists_nonneg_integral_norm_fderiv_heatKernel_le :
    ∃ K₁ ≥ 0, ∀ t : ℝ, 0 < t →
      ∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : E → ℝ) z‖ ≤ K₁ * t ^ (-1 / 2 : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  have hK₁_nn : 0 ≤ K₁ := by
    have h0 : (0 : ℝ) ≤ ∫ z : E, ‖fderiv ℝ (TauCeti.heatKernel 1 : E → ℝ) z‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have h1 := hK₁ 1 one_pos
    simp only [Nat.cast_one, one_rpow, mul_one, norm_iteratedFDeriv_one] at h1
    exact h0.trans h1
  refine ⟨K₁, hK₁_nn, fun t ht ↦ ?_⟩
  simpa only [Nat.cast_one] using hK₁ t ht

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The shifted forcing `τ ↦ f (t₀ + τ)` preserves joint strong measurability. -/
private lemma stronglyMeasurable_shift_time {f : ℝ → E → ℝ}
    (hf : StronglyMeasurable (Function.uncurry f)) (t₀ : ℝ) :
    StronglyMeasurable (Function.uncurry fun τ y ↦ f (t₀ + τ) y) :=
  hf.comp_measurable (g := fun p : ℝ × E ↦ (t₀ + p.1, p.2)) (by fun_prop)

/-- Rewrites the Duhamel integral in `heatMildExpr` as a shifted `TauCeti.heatDuhamelPotential`. -/
private lemma integral_heatCauchyPotential_eq_heatDuhamelPotential
    {f : ℝ → E → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t) (x : E) :
    (∫ s in t₀..t, TauCeti.heatCauchyPotential (f s) (t - s) x) =
      TauCeti.heatDuhamelPotential (fun τ y ↦ f (t₀ + τ) y) (t - t₀) x := by
  rw [TauCeti.heatDuhamelPotential_def]
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun s ↦ TauCeti.heatCauchyPotential (f s) (t - s) x) (a := 0) (b := t - t₀) t₀
  simp only [add_zero, add_sub_cancel] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le (sub_nonneg.mpr ht), ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hpos : 0 < t - t₀ - τ := sub_pos.mpr hτ.2
  rw [show t - (t₀ + τ) = t - t₀ - τ by ring]
  exact TauCeti.heatCauchyPotential_eq_convolution (f (t₀ + τ)) hpos x

/-- On `t ≥ t₀`, `heatMildExpr` splits into a Cauchy potential plus a shifted
`TauCeti.heatDuhamelPotential`. -/
private lemma heatMildExpr_eq_add_heatDuhamelPotential
    {u₀ : E → ℝ} {f : ℝ → E → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t) (x : E) :
    heatMildExpr u₀ f t₀ t x =
      TauCeti.heatCauchyPotential u₀ (t - t₀) x +
        TauCeti.heatDuhamelPotential (fun τ y ↦ f (t₀ + τ) y) (t - t₀) x := by
  rw [heatMildExpr_def, integral_heatCauchyPotential_eq_heatDuhamelPotential ht x]

/-- Pointwise convolution form of `K_τ ⋆ g`: `(K_τ ⋆ g)(x) = ∫ y, K_τ(x - y) * g y`. -/
private lemma heatKernel_convolution_eq_integral_sub {τ : ℝ} {g : E → ℝ} (x : E) :
    (TauCeti.heatKernel τ ⋆ g) x = ∫ y : E, TauCeti.heatKernel τ (x - y) * g y := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z : E ↦ TauCeti.heatKernel τ z * g (x - z)) volume x).symm

omit [FiniteDimensional ℝ E] in
/-- Measurability of the heat kernel as a function of `(t, x) : ℝ × E`. -/
private lemma measurable_heatKernel_uncurry :
    Measurable (fun q : ℝ × E ↦ TauCeti.heatKernel q.1 q.2) := by
  have heq : (fun q : ℝ × E ↦ TauCeti.heatKernel q.1 q.2) =
      fun q : ℝ × E ↦ (4 * π * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖q.2‖ ^ 2 / (4 * q.1)) :=
    funext fun q ↦ TauCeti.heatKernel_apply q.1 q.2
  rw [heq]
  fun_prop

/-- Time-Lipschitz bound for `K_τ ⋆ g` away from `τ = 0`, using only an `L^∞` bound on `g`. -/
private lemma exists_abs_heatCauchyPotential_sub_le_of_pos :
    ∃ C > 0, ∀ {g : E → ℝ} {M : ℝ}, StronglyMeasurable g → (∀ y, |g y| ≤ M) →
      ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ x : E,
        |TauCeti.heatCauchyPotential g b x - TauCeti.heatCauchyPotential g a x| ≤
          C * M * a⁻¹ * (b - a) := by
  obtain ⟨C₂, hC₂⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  refine ⟨max (Module.finrank ℝ E * C₂) 1, by positivity,
    fun {g M} _hg hM {a b} ha hab x ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hderiv : ∀ r ∈ Icc a b,
      HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential g s x)
        (Δ (TauCeti.heatCauchyPotential g r) x) r := fun r hr ↦
    TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)
      (ha.trans_le hr.1) x
  have hbd : ∀ r ∈ Icc a b,
      ‖deriv (fun s ↦ TauCeti.heatCauchyPotential g s x) r‖ ≤
        max (Module.finrank ℝ E * C₂) 1 * M * a⁻¹ := fun r hr ↦ by
    have hrpos : 0 < r := ha.trans_le hr.1
    rw [(hderiv r hr).deriv, TauCeti.heatCauchyPotential_eq_convolution_fun g hrpos]
    have hlap := TauCeti.norm_laplacian_le (TauCeti.heatKernel r ⋆ g) x
    have h2 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (g := g) hrpos
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y) 2 x
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at hlap
    have hK2 := hC₂ r hrpos
    have hexp : (-(2 : ℕ) : ℝ) / 2 = -1 := by norm_num
    rw [hexp, rpow_neg_one] at hK2
    have hr_inv : r⁻¹ ≤ a⁻¹ := inv_anti₀ ha hr.1
    have hstep : ‖Δ (TauCeti.heatKernel r ⋆ g) x‖ ≤
        (Module.finrank ℝ E : ℝ) * (C₂ * r⁻¹ * M) := by
      calc ‖Δ (TauCeti.heatKernel r ⋆ g) x‖
          ≤ (Module.finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r ⋆ g) x‖ := hlap
        _ ≤ (Module.finrank ℝ E : ℝ) *
            ((∫ z : E, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : E → ℝ) z‖) * M) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ (Module.finrank ℝ E : ℝ) * (C₂ * r⁻¹ * M) := by
          gcongr
    have hC₂_nn : 0 ≤ C₂ := by
      have h0 : (0 : ℝ) ≤ ∫ z : E, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel 1 : E → ℝ) z‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have h1 := hC₂ 1 one_pos
      simp at h1
      linarith
    calc ‖Δ (TauCeti.heatKernel r ⋆ g) x‖
        ≤ (Module.finrank ℝ E : ℝ) * C₂ * M * r⁻¹ := by linarith
      _ ≤ max ((Module.finrank ℝ E : ℝ) * C₂) 1 * M * a⁻¹ := by
        have h1 : (Module.finrank ℝ E : ℝ) * C₂ ≤ max ((Module.finrank ℝ E : ℝ) * C₂) 1 :=
          le_max_left _ _
        have h2' : (Module.finrank ℝ E : ℝ) * C₂ * M ≤
            max ((Module.finrank ℝ E : ℝ) * C₂) 1 * M := mul_le_mul_of_nonneg_right h1 hM0
        exact mul_le_mul h2' hr_inv (inv_nonneg.mpr hrpos.le) (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun r hr ↦ (hderiv r hr).differentiableAt) hbd (convex_Icc a b)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hmvt

/-- Temporal `1/2`-Hölder bound for `heatDuhamelPotential` of a bounded measurable forcing. -/
private lemma exists_abs_heatDuhamelPotential_sub_time_le :
    ∃ C > 0, ∀ {f : ℝ → E → ℝ} {M T : ℝ},
      StronglyMeasurable (Function.uncurry f) →
      (∀ r ∈ Icc 0 T, ∀ y, |f r y| ≤ M) →
      ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : E,
        |TauCeti.heatDuhamelPotential f t x - TauCeti.heatDuhamelPotential f s x| ≤
          C * M * (1 + √T) * √(t - s) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_heatCauchyPotential_sub_le_of_pos (E := E)
  refine ⟨2 * C₀ + 3, by positivity, fun {f M T} hf hM {s t} hs hst htT x ↦ ?_⟩
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp only [sub_self, abs_zero, sqrt_zero, mul_zero, le_refl]
  have hM0 : 0 ≤ M := (abs_nonneg (f 0 0)).trans (hM 0 ⟨le_rfl, hs.trans (hst.trans htT)⟩ 0)
  have hT0 : 0 ≤ T := hs.trans (hst.trans htT)
  set h : ℝ := t - s with hh_def
  have hh_pos : 0 < h := sub_pos.mpr hst_lt
  have hh_le_T : h ≤ T := by linarith
  have hsqrt_h : 0 < √h := sqrt_pos.mpr hh_pos
  have hsqrt_le : √h ≤ √T := sqrt_le_sqrt hh_le_T
  have hbd_M : ∀ r ∈ Icc 0 T, ∀ y, ‖f r y‖ ≤ M := fun r hr y ↦ by
    simpa [Real.norm_eq_abs] using hM r hr y
  have hint_t : IntervalIntegrable (fun r ↦ TauCeti.heatCauchyPotential (f r) (t - r) x)
      volume 0 t :=
    TauCeti.intervalIntegrable_heatDuhamelPotential_integrand hf hbd_M ⟨hs.trans hst, htT⟩ t x
  have hint_s : IntervalIntegrable (fun r ↦ TauCeti.heatCauchyPotential (f r) (s - r) x)
      volume 0 s :=
    TauCeti.intervalIntegrable_heatDuhamelPotential_integrand hf hbd_M ⟨hs, hst.trans htT⟩ s x
  rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential (hs.trans hst) x,
    TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hs x]
  -- Case 1: `s ≤ h` — both integrals are at most `M * (t) ≤ 2 M h ≤ 2 M √T √h`.
  by_cases hsh : s ≤ h
  · have h1 : |∫ r in 0..t, TauCeti.heatCauchyPotential (f r) (t - r) x| ≤ M * t := by
      have := TauCeti.norm_heatDuhamelPotential_le (E := E) (F := ℝ) (f := f) (M := M)
        (hs.trans hst) ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦
          ae_of_all _ fun y ↦ hbd_M r ⟨hr.1.le, hr.2.le.trans htT⟩ y)) x
      simpa [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential (hs.trans hst) x,
        Real.norm_eq_abs] using this
    have h2 : |∫ r in 0..s, TauCeti.heatCauchyPotential (f r) (s - r) x| ≤ M * s := by
      have := TauCeti.norm_heatDuhamelPotential_le (E := E) (F := ℝ) (f := f) (M := M)
        hs ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦
          ae_of_all _ fun y ↦ hbd_M r ⟨hr.1.le, hr.2.le.trans (hst.trans htT)⟩ y)) x
      simpa [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hs x,
        Real.norm_eq_abs] using this
    have hts_le : t + s ≤ 3 * h := by linarith
    have hh_eq : h = √h * √h := (Real.mul_self_sqrt hh_pos.le).symm
    calc |(∫ r in 0..t, TauCeti.heatCauchyPotential (f r) (t - r) x) -
            ∫ r in 0..s, TauCeti.heatCauchyPotential (f r) (s - r) x|
        ≤ M * t + M * s := (abs_sub _ _).trans (add_le_add h1 h2)
      _ = M * (t + s) := by ring
      _ ≤ M * (3 * h) := mul_le_mul_of_nonneg_left hts_le hM0
      _ = 3 * M * (√h * √h) := by rw [← hh_eq]; ring
      _ ≤ 3 * M * (√T * √h) := by gcongr
      _ ≤ (2 * C₀ + 3) * M * (1 + √T) * √h := by
        have : 0 ≤ 2 * C₀ * M * (1 + √T) * √h := by positivity
        have : 0 ≤ 3 * M * √h := by positivity
        nlinarith
  -- Case 2: `h < s` — split `[0, s]` at `s - h`.
  push Not at hsh
  set a : ℝ := s - h with ha_def
  have ha_pos : 0 < a := sub_pos.mpr hsh
  have has : a ≤ s := by linarith
  have ha_t : a ≤ t := by linarith
  have hint_t0a : IntervalIntegrable (fun r ↦ TauCeti.heatCauchyPotential (f r) (t - r) x)
      volume 0 a :=
    TauCeti.intervalIntegrable_heatDuhamelPotential_integrand hf hbd_M
      ⟨ha_pos.le, ha_t.trans htT⟩ t x
  have hint_s0a : IntervalIntegrable (fun r ↦ TauCeti.heatCauchyPotential (f r) (s - r) x)
      volume 0 a :=
    TauCeti.intervalIntegrable_heatDuhamelPotential_integrand hf hbd_M
      ⟨ha_pos.le, ha_t.trans htT⟩ s x
  have hint_tat : IntervalIntegrable (fun r ↦ TauCeti.heatCauchyPotential (f r) (t - r) x)
      volume a t := hint_t0a.symm.trans hint_t
  have hint_sas : IntervalIntegrable (fun r ↦ TauCeti.heatCauchyPotential (f r) (s - r) x)
      volume a s := hint_s0a.symm.trans hint_s
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_t0a hint_tat,
    ← intervalIntegral.integral_add_adjacent_intervals hint_s0a hint_sas]
  have hsplit : ((∫ r in 0..a, TauCeti.heatCauchyPotential (f r) (t - r) x) +
      ∫ r in a..t, TauCeti.heatCauchyPotential (f r) (t - r) x) -
      ((∫ r in 0..a, TauCeti.heatCauchyPotential (f r) (s - r) x) +
      ∫ r in a..s, TauCeti.heatCauchyPotential (f r) (s - r) x) =
      (∫ r in 0..a, (TauCeti.heatCauchyPotential (f r) (t - r) x -
        TauCeti.heatCauchyPotential (f r) (s - r) x)) +
      ((∫ r in a..t, TauCeti.heatCauchyPotential (f r) (t - r) x) -
        ∫ r in a..s, TauCeti.heatCauchyPotential (f r) (s - r) x) := by
    rw [intervalIntegral.integral_sub hint_t0a hint_s0a]; ring
  rw [hsplit]
  have htail_t : |∫ r in a..t, TauCeti.heatCauchyPotential (f r) (t - r) x| ≤ M * (t - a) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ha_t (g := fun _ ↦ M)
      (ae_of_all _ fun r hr ↦ ?_) intervalIntegrable_const).trans_eq ?_
    · exact TauCeti.norm_heatCauchyPotential_le
        (hbd_M r ⟨ha_pos.le.trans hr.1.le, hr.2.trans htT⟩) (t - r) x
    · simp [mul_comm]
  have htail_s : |∫ r in a..s, TauCeti.heatCauchyPotential (f r) (s - r) x| ≤ M * (s - a) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le has (g := fun _ ↦ M)
      (ae_of_all _ fun r hr ↦ ?_) intervalIntegrable_const).trans_eq ?_
    · exact TauCeti.norm_heatCauchyPotential_le
        (hbd_M r ⟨ha_pos.le.trans hr.1.le, hr.2.trans (hst.trans htT)⟩) (s - r) x
    · simp [mul_comm]
  have htail : |(∫ r in a..t, TauCeti.heatCauchyPotential (f r) (t - r) x) -
      ∫ r in a..s, TauCeti.heatCauchyPotential (f r) (s - r) x| ≤ 3 * M * √T * √h := by
    have hta_sa : t - a + (s - a) = 3 * h := by linarith
    have hh_eq : h = √h * √h := (Real.mul_self_sqrt hh_pos.le).symm
    calc |(∫ r in a..t, TauCeti.heatCauchyPotential (f r) (t - r) x) -
            ∫ r in a..s, TauCeti.heatCauchyPotential (f r) (s - r) x|
        ≤ M * (t - a) + M * (s - a) := (abs_sub _ _).trans (add_le_add htail_t htail_s)
      _ = M * (3 * h) := by rw [← mul_add, hta_sa]
      _ = 3 * M * (√h * √h) := by rw [← hh_eq]; ring
      _ ≤ 3 * M * (√T * √h) := by gcongr
      _ = 3 * M * √T * √h := by ring
  have hfar : |∫ r in 0..a, (TauCeti.heatCauchyPotential (f r) (t - r) x -
      TauCeti.heatCauchyPotential (f r) (s - r) x)| ≤ 2 * C₀ * M * √T * √h := by
    have hint_pow : IntervalIntegrable
        (fun r ↦ C₀ * M * √h * (s - r) ^ (-1 / 2 : ℝ)) volume 0 a := by
      have hi := (TauCeti.intervalIntegrable_sub_rpow (a := 0) (b := s) (r := -1 / 2)
        (by norm_num)).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨ha_pos.le, has⟩))
      exact hi.const_mul (C₀ * M * √h)
    have hpt : ∀ r ∈ Ioc 0 a,
        ‖TauCeti.heatCauchyPotential (f r) (t - r) x -
          TauCeti.heatCauchyPotential (f r) (s - r) x‖ ≤
          C₀ * M * √h * (s - r) ^ (-1 / 2 : ℝ) := fun r hr ↦ by
      have hsr : h ≤ s - r := by linarith [hr.2]
      have hsr_pos : 0 < s - r := hh_pos.trans_le hsr
      have hsr_sqrt : √h ≤ √(s - r) := sqrt_le_sqrt hsr
      have hfr_sm : StronglyMeasurable (f r) := hf.comp_measurable measurable_prodMk_left
      have hstep := hC₀ hfr_sm
        (hM r ⟨hr.1.le, hr.2.trans (has.trans (hst.trans htT))⟩)
        hsr_pos (by linarith : s - r ≤ t - r) x
      rw [show t - r - (s - r) = h by linarith] at hstep
      have hinv : (s - r)⁻¹ * h ≤ √h * (s - r) ^ (-1 / 2 : ℝ) := by
        have hrpow : (s - r) ^ (-1 / 2 : ℝ) = (√(s - r))⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg hsr_pos.le, ← sqrt_eq_rpow]
        rw [hrpow, inv_mul_eq_div, div_le_iff₀ hsr_pos]
        have hsq1 : (s - r) = √(s - r) * √(s - r) := (Real.mul_self_sqrt hsr_pos.le).symm
        have hsq2 : h = √h * √h := (Real.mul_self_sqrt hh_pos.le).symm
        have hne : √(s - r) ≠ 0 := (sqrt_pos.mpr hsr_pos).ne'
        calc h = √h * √h := hsq2
          _ ≤ √h * √(s - r) := mul_le_mul_of_nonneg_left hsr_sqrt hsqrt_h.le
          _ = √h * (√(s - r))⁻¹ * (√(s - r) * √(s - r)) := by field_simp [hne]
          _ = √h * (√(s - r))⁻¹ * (s - r) := by rw [← hsq1]
      rw [Real.norm_eq_abs]
      calc |TauCeti.heatCauchyPotential (f r) (t - r) x -
              TauCeti.heatCauchyPotential (f r) (s - r) x|
          ≤ C₀ * M * ((s - r)⁻¹ * h) := by linarith
        _ ≤ C₀ * M * (√h * (s - r) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = C₀ * M * √h * (s - r) ^ (-1 / 2 : ℝ) := by ring
    have hint_val : ∫ r in 0..a, (s - r) ^ (-1 / 2 : ℝ) ≤ 2 * √T := by
      have hi1 := TauCeti.intervalIntegrable_sub_rpow (a := 0) (b := s) (r := -1 / 2)
        (by norm_num)
      have hi2 := hi1.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨ha_pos.le, has⟩))
      have hi3 := hi1.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨ha_pos.le, has⟩))
      have hnonneg : 0 ≤ ∫ r in a..s, (s - r) ^ (-1 / 2 : ℝ) :=
        intervalIntegral.integral_nonneg has fun r hr ↦ rpow_nonneg (sub_nonneg.mpr hr.2) _
      have hsum := intervalIntegral.integral_add_adjacent_intervals hi2 hi3
      have htot := TauCeti.integral_sub_rpow (a := 0) (b := s) (r := -1 / 2) (by norm_num)
      have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [hhalf, sub_zero, ← sqrt_eq_rpow] at htot
      have htot' : ∫ r in 0..s, (s - r) ^ (-1 / 2 : ℝ) = 2 * √s := by linarith
      have hle_s : ∫ r in 0..a, (s - r) ^ (-1 / 2 : ℝ) ≤ 2 * √s := by linarith
      exact hle_s.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hst.trans htT)) zero_le_two)
    rw [← Real.norm_eq_abs]
    calc ‖∫ r in 0..a, (TauCeti.heatCauchyPotential (f r) (t - r) x -
            TauCeti.heatCauchyPotential (f r) (s - r) x)‖
        ≤ ∫ r in 0..a, C₀ * M * √h * (s - r) ^ (-1 / 2 : ℝ) :=
          intervalIntegral.norm_integral_le_of_norm_le ha_pos.le (ae_of_all _ hpt) hint_pow
      _ = C₀ * M * √h * ∫ r in 0..a, (s - r) ^ (-1 / 2 : ℝ) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C₀ * M * √h * (2 * √T) := mul_le_mul_of_nonneg_left hint_val (by positivity)
      _ = 2 * C₀ * M * √T * √h := by ring
  calc |(∫ r in 0..a, (TauCeti.heatCauchyPotential (f r) (t - r) x -
          TauCeti.heatCauchyPotential (f r) (s - r) x)) +
        ((∫ r in a..t, TauCeti.heatCauchyPotential (f r) (t - r) x) -
          ∫ r in a..s, TauCeti.heatCauchyPotential (f r) (s - r) x)|
      ≤ 2 * C₀ * M * √T * √h + 3 * M * √T * √h := (abs_add_le _ _).trans (add_le_add hfar htail)
    _ = (2 * C₀ + 3) * M * √T * √h := by ring
    _ ≤ (2 * C₀ + 3) * M * (1 + √T) * √h := by
      have : 0 ≤ (2 * C₀ + 3) * M * √h := by positivity
      nlinarith

/-! ### Deliverable 1: Uniform Spatial `C¹` Gradient Bound & Parabolic Equicontinuity -/

/-- **Uniform spatial `C¹` gradient bound and parabolic equicontinuity for bounded mild
solutions.** On any positive subslab $[t_1, T] \times E$ ($t_0 < t_1 \le T$), the spatial gradient
bound $C_1$ and parabolic Hölder constant $C_H$ depend only on $E$, $t_1 - t_0$, $T - t_0$, $M_0$,
and $M_f$. -/
theorem exists_uniform_spatial_fderiv_and_parabolic_holder_of_heatMildExpr
    {t₀ t₁ T M₀ M_f : ℝ} (ht₀₁ : t₀ < t₁) (ht₁T : t₁ ≤ T) (hM₀ : 0 ≤ M₀) (hM_f : 0 ≤ M_f) :
    ∃ C₁ > 0, ∃ C_H : ℝ≥0,
      ∀ {u₀ : E → ℝ} {f : ℝ → E → ℝ} {u : ℝ → E → ℝ},
        StronglyMeasurable u₀ →
        (∀ x, |u₀ x| ≤ M₀) →
        StronglyMeasurable (Function.uncurry f) →
        (∀ s ∈ Icc t₀ T, ∀ y, |f s y| ≤ M_f) →
        (∀ t ∈ Icc t₀ T, ∀ x, u t x = heatMildExpr u₀ f t₀ t x) →
        (∀ t ∈ Icc t₁ T, ContDiff ℝ 1 (u t) ∧ ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C₁) ∧
        (∀ t ∈ Icc t₁ T, ∀ s ∈ Icc t₁ T, ∀ x y : E,
          |u t x - u s y| ≤ (C_H : ℝ) * (‖x - y‖ + √|t - s|)) := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := exists_nonneg_integral_norm_fderiv_heatKernel_le (E := E)
  obtain ⟨K_d, hK_d⟩ := TauCeti.exists_norm_fderiv_heatDuhamelPotential_le (E := E) (F := ℝ)
  obtain ⟨K_t, hK_t_pos, hK_t⟩ := exists_abs_heatCauchyPotential_sub_le_of_pos (E := E)
  obtain ⟨K_dt, hK_dt_pos, hK_dt⟩ := exists_abs_heatDuhamelPotential_sub_time_le (E := E)
  have hK_d_nn : 0 ≤ K_d := by
    have h0 := hK_d (f := fun _ _ ↦ (0 : ℝ)) (M := 1) (t := 1) stronglyMeasurable_const
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by norm_num) one_pos 0
    simp only [mul_one, sqrt_one] at h0
    exact (norm_nonneg _).trans h0
  set δ : ℝ := t₁ - t₀
  set L : ℝ := T - t₀
  have hδ : 0 < δ := sub_pos.mpr ht₀₁
  have hL : 0 < L := by linarith
  set C₁ : ℝ := K₁ * δ ^ (-1 / 2 : ℝ) * M₀ + K_d * M_f * √L + 1 with hC₁_def
  have hC₁_pos : 0 < C₁ := by positivity
  set C_time : ℝ := K_t * M₀ * δ⁻¹ * √L + K_dt * M_f * (1 + √L)
  have hC_time_nn : 0 ≤ C_time := by positivity
  set C_H : ℝ≥0 := (max C₁ C_time).toNNReal
  refine ⟨C₁, hC₁_pos, C_H, fun {u₀ f u} hu₀ hbu₀ hf hbf hu ↦ ?_⟩
  set g : ℝ → E → ℝ := fun τ y ↦ f (t₀ + τ) y
  have hg_sm : StronglyMeasurable (Function.uncurry g) := stronglyMeasurable_shift_time hf t₀
  have hg_bd : ∀ r ∈ Icc 0 L, ∀ y, |g r y| ≤ M_f := fun r hr y ↦
    hbf (t₀ + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ y
  have hg_ae : ∀ {τ : ℝ}, τ ≤ L →
      ∀ᵐ r ∂volume.restrict (Ioo 0 τ), ∀ᵐ y, ‖g r y‖ ≤ M_f := fun {τ} hτ ↦
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun y ↦ by
      simpa [Real.norm_eq_abs] using hg_bd r ⟨hr.1.le, hr.2.le.trans hτ⟩ y)
  have hu_eq : ∀ t ∈ Icc t₁ T, u t =
      (fun x ↦ (TauCeti.heatKernel (t - t₀) ⋆ u₀) x +
        TauCeti.heatDuhamelPotential g (t - t₀) x) := fun t ht ↦ by
    funext x
    have ht_pos : 0 < t - t₀ := by linarith [ht.1]
    rw [hu t ⟨ht₀₁.le.trans ht.1, ht.2⟩ x,
      heatMildExpr_eq_add_heatDuhamelPotential (ht₀₁.le.trans ht.1) x,
      TauCeti.heatCauchyPotential_eq_convolution u₀ ht_pos x]
  have hspatial : ∀ t ∈ Icc t₁ T, ContDiff ℝ 1 (u t) ∧ ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C₁ := by
    intro t ht
    have ht_pos : 0 < t - t₀ := by linarith [ht.1]
    have ht_le_L : t - t₀ ≤ L := by linarith [ht.2]
    have hcd1 : ContDiff ℝ 1 (TauCeti.heatKernel (t - t₀) ⋆ u₀) :=
      (TauCeti.contDiff_heatKernel_convolution ht_pos
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hbu₀ y)).of_le (by simp)
    have hcd2 : ContDiff ℝ 1 (TauCeti.heatDuhamelPotential g (t - t₀)) :=
      TauCeti.contDiff_heatDuhamelPotential hg_sm (hg_ae ht_le_L) ht_pos
    rw [hu_eq t ht]
    refine ⟨hcd1.add hcd2, fun x ↦ ?_⟩
    rw [fderiv_fun_add (hcd1.differentiable one_ne_zero x) (hcd2.differentiable one_ne_zero x)]
    have hb1 : ‖fderiv ℝ (TauCeti.heatKernel (t - t₀) ⋆ u₀) x‖ ≤
        K₁ * δ ^ (-1 / 2 : ℝ) * M₀ := by
      rw [← norm_iteratedFDeriv_one]
      have h1 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (g := u₀) ht_pos
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hbu₀ y) 1 x
      have h2 := hK₁ (t - t₀) ht_pos
      have hpow : (t - t₀) ^ (-1 / 2 : ℝ) ≤ δ ^ (-1 / 2 : ℝ) :=
        rpow_le_rpow_of_nonpos hδ (by linarith [ht.1]) (by norm_num)
      calc ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - t₀) ⋆ u₀) x‖
          ≤ (∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - t₀) : E → ℝ) z‖) * M₀ := h1
        _ ≤ (K₁ * (t - t₀) ^ (-1 / 2 : ℝ)) * M₀ := mul_le_mul_of_nonneg_right h2 hM₀
        _ ≤ (K₁ * δ ^ (-1 / 2 : ℝ)) * M₀ := by gcongr
        _ = K₁ * δ ^ (-1 / 2 : ℝ) * M₀ := by ring
    have hb2 : ‖fderiv ℝ (TauCeti.heatDuhamelPotential g (t - t₀)) x‖ ≤
        K_d * M_f * √L := by
      have h1 := hK_d hg_sm (hg_ae ht_le_L) ht_pos x
      exact h1.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht_le_L) (by positivity))
    calc ‖fderiv ℝ (TauCeti.heatKernel (t - t₀) ⋆ u₀) x +
            fderiv ℝ (TauCeti.heatDuhamelPotential g (t - t₀)) x‖
        ≤ ‖fderiv ℝ (TauCeti.heatKernel (t - t₀) ⋆ u₀) x‖ +
            ‖fderiv ℝ (TauCeti.heatDuhamelPotential g (t - t₀)) x‖ := norm_add_le _ _
      _ ≤ K₁ * δ ^ (-1 / 2 : ℝ) * M₀ + K_d * M_f * √L := add_le_add hb1 hb2
      _ ≤ C₁ := by rw [hC₁_def]; linarith
  refine ⟨hspatial, fun t ht s hs x y ↦ ?_⟩
  -- Triangle inequality: `|u t x - u s y| ≤ |u t x - u t y| + |u t y - u s y|`.
  have hsp : |u t x - u t y| ≤ C₁ * ‖x - y‖ := by
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hspatial t ht).1.differentiable one_ne_zero z)
      (fun z _ ↦ (hspatial t ht).2 z) convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using hm
  have htime_ordered : ∀ {a b : ℝ}, a ∈ Icc t₁ T → b ∈ Icc t₁ T → a ≤ b →
      |u b y - u a y| ≤ C_time * √(b - a) := fun {a b} ha hb hab ↦ by
    have ha_pos : 0 < a - t₀ := by linarith [ha.1]
    have hb_pos : 0 < b - t₀ := by linarith [hb.1]
    rw [hu b ⟨ht₀₁.le.trans hb.1, hb.2⟩ y, hu a ⟨ht₀₁.le.trans ha.1, ha.2⟩ y,
      heatMildExpr_eq_add_heatDuhamelPotential (ht₀₁.le.trans hb.1) y,
      heatMildExpr_eq_add_heatDuhamelPotential (ht₀₁.le.trans ha.1) y]
    have hdiff_eq :
        (TauCeti.heatCauchyPotential u₀ (b - t₀) y + TauCeti.heatDuhamelPotential g (b - t₀) y) -
        (TauCeti.heatCauchyPotential u₀ (a - t₀) y + TauCeti.heatDuhamelPotential g (a - t₀) y) =
        (TauCeti.heatCauchyPotential u₀ (b - t₀) y -
          TauCeti.heatCauchyPotential u₀ (a - t₀) y) +
        (TauCeti.heatDuhamelPotential g (b - t₀) y -
          TauCeti.heatDuhamelPotential g (a - t₀) y) := by
      ring
    rw [hdiff_eq]
    have hba_le : b - a ≤ L := by linarith [hb.2, ha.1]
    have h1 : |TauCeti.heatCauchyPotential u₀ (b - t₀) y -
        TauCeti.heatCauchyPotential u₀ (a - t₀) y| ≤ K_t * M₀ * δ⁻¹ * √L * √(b - a) := by
      have hk := hK_t hu₀ hbu₀ ha_pos (by linarith : a - t₀ ≤ b - t₀) y
      rw [show b - t₀ - (a - t₀) = b - a by ring] at hk
      have hinv : (a - t₀)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith [ha.1])
      have hba_sq : b - a = √(b - a) * √(b - a) := (Real.mul_self_sqrt (sub_nonneg.mpr hab)).symm
      calc |TauCeti.heatCauchyPotential u₀ (b - t₀) y -
              TauCeti.heatCauchyPotential u₀ (a - t₀) y|
          ≤ K_t * M₀ * (a - t₀)⁻¹ * (b - a) := hk
        _ ≤ K_t * M₀ * δ⁻¹ * (b - a) := by
          gcongr
        _ = K_t * M₀ * δ⁻¹ * (√(b - a) * √(b - a)) := by rw [← hba_sq]
        _ ≤ K_t * M₀ * δ⁻¹ * (√L * √(b - a)) := by
          gcongr
        _ = K_t * M₀ * δ⁻¹ * √L * √(b - a) := by ring
    have h2 : |TauCeti.heatDuhamelPotential g (b - t₀) y -
        TauCeti.heatDuhamelPotential g (a - t₀) y| ≤ K_dt * M_f * (1 + √L) * √(b - a) := by
      have hd := hK_dt hg_sm hg_bd ha_pos.le (by linarith : a - t₀ ≤ b - t₀)
        (by linarith [hb.2] : b - t₀ ≤ L) y
      rwa [show b - t₀ - (a - t₀) = b - a by ring] at hd
    calc |(TauCeti.heatCauchyPotential u₀ (b - t₀) y - TauCeti.heatCauchyPotential u₀ (a - t₀) y) +
          (TauCeti.heatDuhamelPotential g (b - t₀) y - TauCeti.heatDuhamelPotential g (a - t₀) y)|
        ≤ K_t * M₀ * δ⁻¹ * √L * √(b - a) + K_dt * M_f * (1 + √L) * √(b - a) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = C_time * √(b - a) := by ring
  have htm : |u t y - u s y| ≤ C_time * √|t - s| := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact htime_ordered hs ht hst
    · rw [abs_sub_comm (u t y), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact htime_ordered ht hs hts
  have hCH_eq : (C_H : ℝ) = max C₁ C_time :=
    Real.coe_toNNReal _ (le_trans hC₁_pos.le (le_max_left _ _))
  rw [hCH_eq]
  calc |u t x - u s y|
      = |(u t x - u t y) + (u t y - u s y)| := by ring_nf
    _ ≤ |u t x - u t y| + |u t y - u s y| := abs_add_le _ _
    _ ≤ C₁ * ‖x - y‖ + C_time * √|t - s| := add_le_add hsp htm
    _ ≤ max C₁ C_time * ‖x - y‖ + max C₁ C_time * √|t - s| :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
    _ = max C₁ C_time * (‖x - y‖ + √|t - s|) := by ring

/-! ### Deliverable 2: Bounded Mild to Classical `C^{1,2}` for Locally Lipschitz Reactions -/

/-- Semigroup property of `heatCauchyPotential` for bounded measurable data. -/
private lemma heatCauchyPotential_add_time {g : E → ℝ} {M a b : ℝ}
    (hg : StronglyMeasurable g) (hM : ∀ y, |g y| ≤ M) (ha : 0 < a) (hb : 0 < b) (x : E) :
    TauCeti.heatCauchyPotential (TauCeti.heatCauchyPotential g a) b x =
      TauCeti.heatCauchyPotential g (a + b) x := by
  have hga : TauCeti.heatCauchyPotential g a = TauCeti.heatKernel a ⋆ g :=
    TauCeti.heatCauchyPotential_eq_convolution_fun g ha
  rw [TauCeti.heatCauchyPotential_eq_convolution _ hb x, hga,
    TauCeti.heatCauchyPotential_eq_convolution _ (add_pos ha hb) x]
  have hassoc := congrFun (convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun r s z ↦ mul_smul r s z)
    (TauCeti.integrable_heatKernel hb) (TauCeti.integrable_heatKernel ha)
    hg.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)) x
  rw [TauCeti.heatKernel_convolution_heatKernel hb ha, add_comm b a] at hassoc
  exact hassoc.symm

/-- Restarting `heatMildExpr` at an intermediate time `t₁ ∈ (t₀, t]`. -/
private lemma heatMildExpr_restart {u₀ : E → ℝ} {f : ℝ → E → ℝ} {t₀ t₁ t M₀ M_f : ℝ}
    (hu₀ : StronglyMeasurable u₀) (hM₀ : ∀ x, |u₀ x| ≤ M₀)
    (hf : StronglyMeasurable (Function.uncurry f))
    (hMf : ∀ s ∈ Icc t₀ t, ∀ y, |f s y| ≤ M_f)
    (ht₀₁ : t₀ < t₁) (ht₁t : t₁ ≤ t) (x : E) :
    heatMildExpr u₀ f t₀ t x = heatMildExpr (heatMildExpr u₀ f t₀ t₁) f t₁ t x := by
  rcases ht₁t.eq_or_lt with rfl | ht₁t_lt
  · simp [heatMildExpr_self]
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (u₀ 0)).trans (hM₀ 0)
  have hMf_nn : 0 ≤ M_f := (abs_nonneg (f t₀ 0)).trans (hMf t₀ ⟨le_rfl, ht₀₁.le.trans ht₁t⟩ 0)
  have hbd_shift : ∀ r ∈ Icc 0 (t - t₀), ∀ y, ‖f (t₀ + r) y‖ ≤ M_f := fun r hr y ↦ by
    simpa [Real.norm_eq_abs] using hMf (t₀ + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ y
  -- Split `∫_{t₀}^t` into `∫_{t₀}^{t₁} + ∫_{t₁}^t`.
  have hint_all : IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (f s) (t - s) x)
      volume t₀ t := by
    have h1 := TauCeti.intervalIntegrable_heatDuhamelPotential_integrand
      (stronglyMeasurable_shift_time hf t₀) hbd_shift ⟨sub_nonneg.mpr (ht₀₁.le.trans ht₁t), le_rfl⟩
      (t - t₀) x
    have h2 : IntervalIntegrable
        (fun s ↦ TauCeti.heatCauchyPotential (f (t₀ + (s - t₀))) (t - t₀ - (s - t₀)) x)
        volume t₀ t := by
      simpa only [zero_add, sub_add_cancel] using h1.comp_sub_right t₀
    refine h2.congr fun s _ ↦ ?_
    rw [add_sub_cancel, show t - t₀ - (s - t₀) = t - s by ring]
  have hint_left : IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (f s) (t - s) x)
      volume t₀ t₁ :=
    hint_all.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨ht₀₁.le, ht₁t⟩))
  have hint_right : IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (f s) (t - s) x)
      volume t₁ t :=
    hint_all.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨ht₀₁.le, ht₁t⟩))
  -- Apply `heatCauchyPotential · (t - t₁)` to `heatMildExpr u₀ f t₀ t₁` and exchange via Fubini.
  have hτ : 0 < t - t₁ := sub_pos.mpr ht₁t_lt
  have hδ : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  have hFubini : TauCeti.heatCauchyPotential
      (fun y ↦ ∫ s in t₀..t₁, TauCeti.heatCauchyPotential (f s) (t₁ - s) y) (t - t₁) x =
      ∫ s in t₀..t₁, TauCeti.heatCauchyPotential (f s) (t - s) x := by
    rw [TauCeti.heatCauchyPotential_eq_convolution _ hτ x, heatKernel_convolution_eq_integral_sub]
    simp_rw [intervalIntegral.integral_of_le ht₀₁.le, integral_Ioc_eq_integral_Ioo]
    set G : E × ℝ → ℝ := fun p ↦
      TauCeti.heatKernel (t - t₁) (x - p.1) * TauCeti.heatCauchyPotential (f p.2) (t₁ - p.2) p.1
    have hG_sm : StronglyMeasurable G := by
      have hK_sm : StronglyMeasurable (fun p : E × ℝ ↦ TauCeti.heatKernel (t - t₁) (x - p.1)) :=
        ((TauCeti.contDiff_heatKernel (k := 0) (t - t₁)).continuous.comp
          (continuous_const.sub continuous_fst)).stronglyMeasurable
      have hP_sm : StronglyMeasurable
          (fun p : E × ℝ ↦ TauCeti.heatCauchyPotential (f p.2) (t₁ - p.2) p.1) := by
        have hinner : StronglyMeasurable
            (fun q : (E × ℝ) × E ↦ TauCeti.heatKernel 1 q.2 *
              f q.1.2 (q.1.1 - √(t₁ - q.1.2) • q.2)) :=
          ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.stronglyMeasurable.comp_measurable
            measurable_snd).mul (hf.comp_measurable
              (g := fun q : (E × ℝ) × E ↦ (q.1.2, q.1.1 - √(t₁ - q.1.2) • q.2)) (by fun_prop))
        simpa [TauCeti.heatCauchyPotential_def] using hinner.integral_prod_right' (ν := volume)
      exact hK_sm.mul hP_sm
    have hG_int : Integrable G (volume.prod (volume.restrict (Ioo t₀ t₁))) := by
      rw [integrable_prod_iff hG_sm.aestronglyMeasurable]
      have hbd_G : ∀ y : E, ∀ s ∈ Ioo t₀ t₁,
          ‖G (y, s)‖ ≤ TauCeti.heatKernel (t - t₁) (x - y) * M_f := fun y s hs ↦ by
        simp only [G, Real.norm_eq_abs, abs_mul,
          abs_of_pos (TauCeti.heatKernel_pos hτ (x - y))]
        have hcp : |TauCeti.heatCauchyPotential (f s) (t₁ - s) y| ≤ M_f :=
          TauCeti.norm_heatCauchyPotential_le
            (fun z ↦ show ‖f s z‖ ≤ M_f by
              rw [Real.norm_eq_abs]; exact hMf s ⟨hs.1.le, hs.2.le.trans ht₁t⟩ z) (t₁ - s) y
        exact mul_le_mul_of_nonneg_left hcp (TauCeti.heatKernel_pos hτ (x - y)).le
      refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
      · refine (integrableOn_const (C := TauCeti.heatKernel (t - t₁) (x - y) * M_f)
          measure_Ioo_lt_top.ne).mono'
          (hG_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hbd_G y s hs
      · refine (((TauCeti.integrable_heatKernel hτ).comp_sub_left x).mul_const
          (M_f * (t₁ - t₀))).mono'
          (hG_sm.norm.integral_prod_right' (ν := volume.restrict (Ioo t₀ t₁))).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ s in Ioo t₀ t₁, ‖G (y, s)‖
            ≤ ∫ _ in Ioo t₀ t₁, TauCeti.heatKernel (t - t₁) (x - y) * M_f := by
              refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioo_lt_top.ne)
                measurableSet_Ioo (fun s hs ↦ hbd_G y s hs)
              exact ((integrableOn_const (C := TauCeti.heatKernel (t - t₁) (x - y) * M_f)
                measure_Ioo_lt_top.ne).mono'
                (hG_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
                ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hbd_G y s hs)).norm
          _ = TauCeti.heatKernel (t - t₁) (x - y) * (M_f * (t₁ - t₀)) := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
                ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
              ring
    have hL : ∫ y : E, TauCeti.heatKernel (t - t₁) (x - y) *
          ∫ s in Ioo t₀ t₁, TauCeti.heatCauchyPotential (f s) (t₁ - s) y =
        ∫ y : E, ∫ s in Ioo t₀ t₁, G (y, s) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [G]
      rw [← integral_const_mul]
    rw [hL, integral_integral_swap hG_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsem := heatCauchyPotential_add_time (g := f s) (M := M_f)
      (hf.comp_measurable measurable_prodMk_left)
      (hMf s ⟨hs.1.le, hs.2.le.trans ht₁t⟩) (sub_pos.mpr hs.2) hτ x
    rw [TauCeti.heatCauchyPotential_eq_convolution _ hτ x, heatKernel_convolution_eq_integral_sub]
      at hsem
    rwa [show t₁ - s + (t - t₁) = t - s by ring] at hsem
  -- Add the Cauchy and Duhamel parts of `heatMildExpr u₀ f t₀ t₁`.
  have hadd_cauchy :
      TauCeti.heatCauchyPotential (heatMildExpr u₀ f t₀ t₁) (t - t₁) x =
        TauCeti.heatCauchyPotential (TauCeti.heatCauchyPotential u₀ (t₁ - t₀)) (t - t₁) x +
        TauCeti.heatCauchyPotential
          (fun y ↦ ∫ s in t₀..t₁, TauCeti.heatCauchyPotential (f s) (t₁ - s) y) (t - t₁) x := by
    rw [TauCeti.heatCauchyPotential_eq_convolution _ hτ x,
      TauCeti.heatCauchyPotential_eq_convolution _ hτ x,
      TauCeti.heatCauchyPotential_eq_convolution _ hτ x,
      heatKernel_convolution_eq_integral_sub, heatKernel_convolution_eq_integral_sub,
      heatKernel_convolution_eq_integral_sub]
    have h1_int : Integrable (fun y ↦ TauCeti.heatKernel (t - t₁) (x - y) *
        TauCeti.heatCauchyPotential u₀ (t₁ - t₀) y) volume := by
      have hsm : StronglyMeasurable (TauCeti.heatCauchyPotential u₀ (t₁ - t₀)) := by
        rw [TauCeti.heatCauchyPotential_eq_convolution_fun u₀ hδ]
        exact (TauCeti.contDiff_heatKernel_convolution hδ
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM₀ y)
          ).continuous.stronglyMeasurable
      refine (((TauCeti.integrable_heatKernel hτ).comp_sub_left x).mul_const M₀).mono'
        ((((TauCeti.contDiff_heatKernel (k := 0) (t - t₁)).continuous.comp
          (continuous_const.sub continuous_id)).stronglyMeasurable.mul hsm).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτ _)]
      have hcp : |TauCeti.heatCauchyPotential u₀ (t₁ - t₀) y| ≤ M₀ :=
        TauCeti.norm_heatCauchyPotential_le
          (fun z ↦ show ‖u₀ z‖ ≤ M₀ by rw [Real.norm_eq_abs]; exact hM₀ z) _ y
      exact mul_le_mul_of_nonneg_left hcp (TauCeti.heatKernel_pos hτ _).le
    have h2_int : Integrable (fun y ↦ TauCeti.heatKernel (t - t₁) (x - y) *
        ∫ s in t₀..t₁, TauCeti.heatCauchyPotential (f s) (t₁ - s) y) volume := by
      have hsm : StronglyMeasurable
          (fun y ↦ ∫ s in t₀..t₁, TauCeti.heatCauchyPotential (f s) (t₁ - s) y) := by
        have heq : (fun y ↦ ∫ s in t₀..t₁, TauCeti.heatCauchyPotential (f s) (t₁ - s) y) =
            fun y ↦ TauCeti.heatDuhamelPotential (fun τ z ↦ f (t₀ + τ) z) (t₁ - t₀) y :=
          funext fun y ↦ integral_heatCauchyPotential_eq_heatDuhamelPotential ht₀₁.le y
        rw [heq]
        exact (TauCeti.contDiff_heatDuhamelPotential (stronglyMeasurable_shift_time hf t₀)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun z ↦
            hbd_shift r ⟨hr.1.le, hr.2.le.trans (by linarith)⟩ z)) hδ).continuous.stronglyMeasurable
      refine (((TauCeti.integrable_heatKernel hτ).comp_sub_left x).mul_const
        (M_f * (t₁ - t₀))).mono'
        ((((TauCeti.contDiff_heatKernel (k := 0) (t - t₁)).continuous.comp
          (continuous_const.sub continuous_id)).stronglyMeasurable.mul hsm).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτ _)]
      refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hτ _).le
      rw [integral_heatCauchyPotential_eq_heatDuhamelPotential ht₀₁.le y]
      exact TauCeti.norm_heatDuhamelPotential_le hδ.le
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun z ↦
          hbd_shift r ⟨hr.1.le, hr.2.le.trans (by linarith)⟩ z)) y
    have hmul : ∀ y, TauCeti.heatKernel (t - t₁) (x - y) * heatMildExpr u₀ f t₀ t₁ y =
        TauCeti.heatKernel (t - t₁) (x - y) * TauCeti.heatCauchyPotential u₀ (t₁ - t₀) y +
        TauCeti.heatKernel (t - t₁) (x - y) *
          ∫ s in t₀..t₁, TauCeti.heatCauchyPotential (f s) (t₁ - s) y := fun y ↦ by
      rw [heatMildExpr_def, mul_add]
    simp_rw [hmul]
    exact integral_add h1_int h2_int
  rw [heatMildExpr_def, heatMildExpr_def, hadd_cauchy,
    heatCauchyPotential_add_time hu₀ hM₀ hδ hτ x,
    show t₁ - t₀ + (t - t₁) = t - t₀ by ring, hFubini,
    ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  ring

/-- **Bounded mild solutions with locally Lipschitz reactions are classical `C^{1,2}`.**
If $F : \mathbb{R} \to \mathbb{R}$ is Lipschitz on $[-M, M]$ and $u$ is a jointly strongly
measurable bounded mild solution ($|u| \le M$) of $\partial_t u - \Delta u = F(u)$ on
$[t_0, T] \times E$, then $u$ is jointly continuous on $(t_0, T) \times E$ and satisfies the
classical PDE $\partial_t u(t, x) - \Delta u(t, x) = F(u(t, x))$ with $u(t, \cdot) \in C^2(E)$
at every $(t, x) \in (t_0, T) \times E$. -/
theorem isClassical_of_heatMildExpr_lipschitz
    {t₀ T M : ℝ} {K : ℝ≥0} {F : ℝ → ℝ} {u : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (hM : 0 ≤ M)
    (hF : LipschitzOnWith K F (Icc (-M) M))
    (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_bdd : ∀ t ∈ Icc t₀ T, ∀ x : E, |u t x| ≤ M)
    (hu_mild : ∀ t ∈ Icc t₀ T, ∀ x : E,
      u t x = heatMildExpr (u t₀) (fun s y ↦ F (u s y)) t₀ t x) :
    ContinuousOn (Function.uncurry u) (Ioo t₀ T ×ˢ univ) ∧
    ∀ t ∈ Ioo t₀ T, ∀ x : E,
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      ContDiff ℝ 2 (u t) ∧
      deriv (fun s ↦ u s x) t - Laplacian.laplacian (u t) x = F (u t x) := by
  have hF_cont : ContinuousOn F (Icc (-M) M) := hF.continuousOn
  obtain ⟨M_f, hM_f_bdd⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  set M_f' : ℝ := max M_f 0
  have hM_f'_nn : 0 ≤ M_f' := le_max_right _ _
  have hF_bdd : ∀ s ∈ Icc t₀ T, ∀ y : E, |F (u s y)| ≤ M_f' := fun s hs y ↦ by
    have hmem : u s y ∈ Icc (-M) M := abs_le.mp (hu_bdd s hs y)
    have h1 : |F (u s y)| ≤ M_f := by
      simpa [Real.norm_eq_abs] using hM_f_bdd (u s y) hmem
    exact h1.trans (le_max_left _ _)
  -- Continuous bounded extension `Ftilde` agreeing with `F` on `[-M, M]`.
  set Ftilde : ℝ → ℝ := fun r ↦ F (max (-M) (min M r))
  have hFtilde_cont : Continuous Ftilde :=
    hF_cont.comp_continuous ((continuous_const.max (continuous_const.min continuous_id))) fun r ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hFtilde_eq : ∀ r ∈ Icc (-M) M, Ftilde r = F r := fun r hr ↦ by
    simp only [Ftilde, min_eq_right hr.2, max_eq_right hr.1]
  set f : ℝ → E → ℝ := fun s y ↦ F (u s y)
  set ftilde : ℝ → E → ℝ := fun s y ↦ Ftilde (u s y)
  have hftilde_sm : StronglyMeasurable (Function.uncurry ftilde) :=
    hFtilde_cont.comp_stronglyMeasurable hu_sm
  have hf_eq_ftilde : ∀ s ∈ Icc t₀ T, ∀ y : E, f s y = ftilde s y := fun s hs y ↦
    (hFtilde_eq (u s y) (abs_le.mp (hu_bdd s hs y))).symm
  have hu_mild_tilde : ∀ t ∈ Icc t₀ T, ∀ x : E,
      u t x = heatMildExpr (u t₀) ftilde t₀ t x := fun t ht x ↦ by
    rw [hu_mild t ht x, heatMildExpr_def, heatMildExpr_def]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hslice : f s = ftilde s := funext (hf_eq_ftilde s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [hslice]
  have hu₀_sm : StronglyMeasurable (u t₀) := hu_sm.comp_measurable measurable_prodMk_left
  have hu₀_bdd : ∀ x, |u t₀ x| ≤ M := hu_bdd t₀ ⟨le_rfl, ht₀T.le⟩
  have hftilde_bdd : ∀ s ∈ Icc t₀ T, ∀ y : E, |ftilde s y| ≤ M_f' := fun s hs y ↦ by
    rw [← hf_eq_ftilde s hs y]; exact hF_bdd s hs y
  have hsubslab : ∀ {t₁ : ℝ}, t₀ < t₁ → t₁ ≤ T →
      ∃ C₁ > 0, ∃ C_H : ℝ≥0,
        (∀ t ∈ Icc t₁ T, ContDiff ℝ 1 (u t) ∧ ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C₁) ∧
        (∀ t ∈ Icc t₁ T, ∀ s ∈ Icc t₁ T, ∀ x y : E,
          |u t x - u s y| ≤ (C_H : ℝ) * (‖x - y‖ + √|t - s|)) := fun {t₁} ht₀₁ ht₁T ↦ by
    obtain ⟨C₁, hC₁, C_H, hreg⟩ :=
      exists_uniform_spatial_fderiv_and_parabolic_holder_of_heatMildExpr (E := E)
        ht₀₁ ht₁T hM hM_f'_nn
    exact ⟨C₁, hC₁, C_H, hreg hu₀_sm hu₀_bdd hftilde_sm hftilde_bdd hu_mild_tilde⟩
  -- Joint continuity on `(t₀, T) × univ`.
  have hcont : ContinuousOn (Function.uncurry u) (Ioo t₀ T ×ˢ univ) := by
    intro ⟨t, x⟩ ⟨ht, _⟩
    set t₁ : ℝ := (t₀ + t) / 2 with ht₁_def
    have ht₀₁ : t₀ < t₁ := by rw [ht₁_def]; linarith [ht.1]
    have ht₁t : t₁ < t := by rw [ht₁_def]; linarith [ht.1]
    obtain ⟨_, _, C_H, _, hhol⟩ := hsubslab ht₀₁ (ht₁t.le.trans ht.2.le)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set C' : ℝ := (C_H : ℝ) + 1
    have hC' : 0 < C' := by positivity
    set δ : ℝ := min (min (t - t₁) (T - t)) (min (ε / (2 * C')) ((ε / (2 * C')) ^ 2))
    have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr ht₁t) (sub_pos.mpr ht.2))
      (lt_min (by positivity) (by positivity))
    refine ⟨δ, hδ, fun ⟨s, y⟩ _ hdist ↦ ?_⟩
    have hts_dist : |s - t| < δ := by
      have h1 : dist s t ≤ dist (s, y) (t, x) := le_max_left _ _
      rw [Real.dist_eq] at h1
      exact h1.trans_lt hdist
    have hxy_dist : ‖y - x‖ < δ := by
      have h2 : dist y x ≤ dist (s, y) (t, x) := le_max_right _ _
      rw [dist_eq_norm] at h2
      exact h2.trans_lt hdist
    have hs_mem : s ∈ Icc t₁ T := by
      have h1 := (abs_lt.mp hts_dist).1
      have h2 := (abs_lt.mp hts_dist).2
      have hδ1 : δ ≤ t - t₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ T - t := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have ht_mem : t ∈ Icc t₁ T := ⟨ht₁t.le, ht.2.le⟩
    have hxy_le : ‖y - x‖ < ε / (2 * C') :=
      hxy_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hts_sqrt : √|s - t| < ε / (2 * C') := by
      have hts_sq : |s - t| < (ε / (2 * C')) ^ 2 :=
        hts_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc √|s - t| < √((ε / (2 * C')) ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) hts_sq
        _ = ε / (2 * C') := Real.sqrt_sq (by positivity)
    rw [Real.dist_eq]
    calc |u s y - u t x|
        ≤ (C_H : ℝ) * (‖y - x‖ + √|s - t|) := hhol s hs_mem t ht_mem y x
      _ ≤ C' * (‖y - x‖ + √|s - t|) := by
          gcongr; linarith
      _ < C' * (ε / (2 * C') + ε / (2 * C')) :=
          mul_lt_mul_of_pos_left (add_lt_add hxy_le hts_sqrt) hC'
      _ = ε := by field_simp [hC'.ne']; ring
  -- Step 2: For each `(t, x) ∈ (t₀, T) × E`, restart at `t₁ = (t₀ + t) / 2`.
  refine ⟨hcont, fun t ht x ↦ ?_⟩
  set t₁ : ℝ := (t₀ + t) / 2 with ht₁_def
  have ht₀₁ : t₀ < t₁ := by rw [ht₁_def]; linarith [ht.1]
  have ht₁t : t₁ < t := by rw [ht₁_def]; linarith [ht.1]
  have ht₁T : t₁ < T := ht₁t.trans ht.2
  obtain ⟨C₁, hC₁, C_H, hsp1, hhol1⟩ := hsubslab ht₀₁ ht₁T.le
  set g : ℝ → E → ℝ := fun τ y ↦ ftilde (t₁ + τ) y
  set L : ℝ := T - t₁
  have hL : 0 < L := sub_pos.mpr ht₁T
  have hg_sm : StronglyMeasurable (Function.uncurry g) :=
    stronglyMeasurable_shift_time hftilde_sm t₁
  have hg_ae_bd : ∀ᵐ τ ∂volume.restrict (Ioo 0 L), ∀ᵐ y, ‖g τ y‖ ≤ M_f' :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun τ hτ ↦ ae_of_all _ fun y ↦ by
      simpa [Real.norm_eq_abs] using
        hftilde_bdd (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ y)
  set H_g : ℝ≥0 := K * C₁.toNNReal
  have hg_lip : ∀ τ ∈ Ioo 0 L, HolderWith H_g 1 (g τ) := fun τ hτ ↦ by
    rw [holderWith_one]
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    have hs_mem : t₁ + τ ∈ Icc t₁ T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hs_mem0 : t₁ + τ ∈ Icc t₀ T := ⟨ht₀₁.le.trans hs_mem.1, hs_mem.2⟩
    have hu_lip : |u (t₁ + τ) y₁ - u (t₁ + τ) y₂| ≤ C₁ * ‖y₁ - y₂‖ := by
      have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hsp1 (t₁ + τ) hs_mem).1.differentiable one_ne_zero z)
        (fun z _ ↦ (hsp1 (t₁ + τ) hs_mem).2 z) convex_univ (mem_univ y₂) (mem_univ y₁)
      simpa [Real.norm_eq_abs] using hm
    have hF_lip : |F (u (t₁ + τ) y₁) - F (u (t₁ + τ) y₂)| ≤
        (K : ℝ) * |u (t₁ + τ) y₁ - u (t₁ + τ) y₂| := by
      simpa [Real.dist_eq] using hF.dist_le_mul
        (u (t₁ + τ) y₁) (abs_le.mp (hu_bdd (t₁ + τ) hs_mem0 y₁))
        (u (t₁ + τ) y₂) (abs_le.mp (hu_bdd (t₁ + τ) hs_mem0 y₂))
    simp only [g, ← hf_eq_ftilde (t₁ + τ) hs_mem0, f, dist_eq_norm, H_g,
      NNReal.coe_mul, Real.coe_toNNReal C₁ hC₁.le]
    calc |F (u (t₁ + τ) y₁) - F (u (t₁ + τ) y₂)|
        ≤ (K : ℝ) * |u (t₁ + τ) y₁ - u (t₁ + τ) y₂| := hF_lip
      _ ≤ (K : ℝ) * (C₁ * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left hu_lip K.coe_nonneg
      _ = (K : ℝ) * C₁ * ‖y₁ - y₂‖ := by ring
  have hg_ae_hol : ∀ᵐ τ ∂volume.restrict (Ioo 0 L), HolderWith H_g 1 (g τ) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hg_lip)
  have hrestart : ∀ s ∈ Icc t₁ T, ∀ y : E,
      u s y = TauCeti.heatCauchyPotential (u t₁) (s - t₁) y +
        TauCeti.heatDuhamelPotential g (s - t₁) y := fun s hs y ↦ by
    have h1 := hu_mild_tilde s ⟨ht₀₁.le.trans hs.1, hs.2⟩ y
    have h2 := heatMildExpr_restart hu₀_sm hu₀_bdd hftilde_sm
      (fun r hr z ↦ hftilde_bdd r ⟨hr.1, hr.2.trans hs.2⟩ z) ht₀₁ hs.1 y
    have hu_t1 : heatMildExpr (u t₀) ftilde t₀ t₁ = u t₁ :=
      funext fun z ↦ (hu_mild_tilde t₁ ⟨ht₀₁.le, ht₁T.le⟩ z).symm
    rw [h1, h2, hu_t1, heatMildExpr_eq_add_heatDuhamelPotential hs.1 y]
  have ht_sub : t - t₁ ∈ Ioo 0 L := ⟨sub_pos.mpr ht₁t, by linarith [ht.2]⟩
  have hu1_bdd : ∀ᵐ y : E, ‖u t₁ y‖ ≤ M := ae_of_all _ fun y ↦ by
    simpa [Real.norm_eq_abs] using hu_bdd t₁ ⟨ht₀₁.le, ht₁T.le⟩ y
  have hcd_cauchy : ContDiff ℝ 2 (TauCeti.heatCauchyPotential (u t₁) (t - t₁)) := by
    rw [TauCeti.heatCauchyPotential_eq_convolution_fun (u t₁) ht_sub.1]
    exact (TauCeti.contDiff_heatKernel_convolution ht_sub.1
      hu1_bdd).of_le (by simp)
  have hcd_duh : ContDiff ℝ 2 (TauCeti.heatDuhamelPotential g (t - t₁)) :=
    TauCeti.contDiff_heatDuhamelPotential_of_holderWith hg_sm
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht_sub.2.le) hg_ae_bd)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht_sub.2.le) hg_ae_hol)
      zero_lt_one ht_sub.1
  have hu_slice : u t = (fun y ↦ TauCeti.heatCauchyPotential (u t₁) (t - t₁) y +
      TauCeti.heatDuhamelPotential g (t - t₁) y) := funext (hrestart t ⟨ht₁t.le, ht.2.le⟩)
  have hcd2 : ContDiff ℝ 2 (u t) := by
    rw [hu_slice]
    exact hcd_cauchy.add hcd_duh
  have hdt_cauchy : HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential (u t₁) (s - t₁) x)
      (Δ (TauCeti.heatCauchyPotential (u t₁) (t - t₁)) x) t := by
    have h1 := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
      hu1_bdd ht_sub.1 x
    simpa [Function.comp_def] using h1.comp_sub_const t t₁
  have hg_contAt : ContinuousAt (fun τ ↦ g τ x) (t - t₁) := by
    have hu_cat : ContinuousAt (Function.uncurry u) (t, x) :=
      (hcont (t, x) ⟨ht, mem_univ _⟩).continuousAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
    have h1 : ContinuousAt (fun s ↦ u s x) t :=
      hu_cat.comp (f := fun s : ℝ ↦ (s, x)) (continuous_id.prodMk continuous_const).continuousAt
    have h2 : ContinuousAt (fun s ↦ Ftilde (u s x)) (t₁ + (t - t₁)) := by
      rw [show t₁ + (t - t₁) = t by ring]
      exact hFtilde_cont.continuousAt.comp h1
    exact h2.comp (f := fun τ : ℝ ↦ t₁ + τ) (continuous_const.add continuous_id).continuousAt
  have hdt_duh : HasDerivAt (fun s ↦ TauCeti.heatDuhamelPotential g (s - t₁) x)
      (Δ (TauCeti.heatDuhamelPotential g (t - t₁)) x + g (t - t₁) x) t := by
    have h1 := TauCeti.hasDerivAt_heatDuhamelPotential hg_sm hg_ae_bd hg_ae_hol
      zero_lt_one (by norm_num : (1 : ℝ≥0) < 2) ht_sub hg_contAt
    simpa [Function.comp_def] using h1.comp_sub_const t t₁
  have hdt_u : HasDerivAt (fun s ↦ u s x)
      (Δ (TauCeti.heatCauchyPotential (u t₁) (t - t₁)) x +
        (Δ (TauCeti.heatDuhamelPotential g (t - t₁)) x + g (t - t₁) x)) t := by
    refine (hdt_cauchy.add hdt_duh).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht₁t ht.2] with s hs
    exact hrestart s hs x
  have hlap_u : Δ (u t) x =
      Δ (TauCeti.heatCauchyPotential (u t₁) (t - t₁)) x +
        Δ (TauCeti.heatDuhamelPotential g (t - t₁)) x := by
    rw [hu_slice]
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (TauCeti.heatCauchyPotential (u t₁) (t - t₁))) x :=
      (hcd_cauchy.fderiv_right (by norm_num)).differentiable one_ne_zero x
    have hf2 : DifferentiableAt ℝ (fderiv ℝ (TauCeti.heatDuhamelPotential g (t - t₁))) x :=
      (hcd_duh.fderiv_right (by norm_num)).differentiable one_ne_zero x
    have hfd_eq : fderiv ℝ (fun y ↦ TauCeti.heatCauchyPotential (u t₁) (t - t₁) y +
        TauCeti.heatDuhamelPotential g (t - t₁) y) =
        fun y ↦ fderiv ℝ (TauCeti.heatCauchyPotential (u t₁) (t - t₁)) y +
          fderiv ℝ (TauCeti.heatDuhamelPotential g (t - t₁)) y := funext fun y ↦
      fderiv_fun_add (hcd_cauchy.differentiable (by norm_num) y)
        (hcd_duh.differentiable (by norm_num) y)
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      hfd_eq, fderiv_fun_add hf1 hf2, map_add]
  have hg_val : g (t - t₁) x = F (u t x) := by
    simp only [g, show t₁ + (t - t₁) = t by ring]
    exact (hf_eq_ftilde t ⟨ht.1.le, ht.2.le⟩ x).symm
  refine ⟨hdt_u.differentiableAt, hcd2, ?_⟩
  rw [hdt_u.deriv, hlap_u, hg_val]
  ring

/-! ### Deliverable 3: Bounded Classical Solutions Satisfy the Mild Identity -/

/-- **Classical-to-mild representation on the whole space.**
Suppose `u` and `f` are continuous and uniformly bounded on `[t₀, T] × E`, and `u` is a classical
$C^{1,2}$ solution of $\partial_t u - \Delta u = f$ on $(t_0, T) \times E$ (with no a priori bounds
on $\nabla u$ or $\Delta u$). Then `u` satisfies the mild/Duhamel representation on
`[t₀, T] × E`. -/
theorem heatMildExpr_of_bounded_classical {t₀ T M M_f : ℝ} (ht₀T : t₀ < T)
    {u f : ℝ → E → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ))
    (hu_bd : ∀ t ∈ Icc t₀ T, ∀ x : E, |u t x| ≤ M)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc t₀ T ×ˢ univ))
    (hf_bd : ∀ t ∈ Icc t₀ T, ∀ x : E, |f t x| ≤ M_f)
    (hdiff : ∀ t ∈ Ioo t₀ T, ∀ x : E, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hcd2 : ∀ t ∈ Ioo t₀ T, ∀ x : E, ContDiffAt ℝ 2 (u t) x)
    (hpde : ∀ t ∈ Ioo t₀ T, ∀ x : E,
      deriv (fun s ↦ u s x) t - Laplacian.laplacian (u t) x = f t x) :
    ∀ t ∈ Icc t₀ T, ∀ x : E, u t x = heatMildExpr (u t₀) f t₀ t x := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hu_bd t₀ ⟨le_rfl, ht₀T.le⟩ 0)
  have hMf₀ : 0 ≤ M_f := (abs_nonneg _).trans (hf_bd t₀ ⟨le_rfl, ht₀T.le⟩ 0)
  have hT0 : 0 < T - t₀ := sub_pos.mpr ht₀T
  -- Truncated/clamped time parameter for global continuity & measurability of `f`.
  let cl : ℝ → ℝ := fun s ↦ max t₀ (min s T)
  have hcl_mem : ∀ s : ℝ, cl s ∈ Icc t₀ T := fun s ↦
    ⟨le_max_left _ _, max_le ht₀T.le (min_le_right _ _)⟩
  have hcl_eq : ∀ {s : ℝ}, s ∈ Icc t₀ T → cl s = s := fun hs ↦ by
    simp [cl, min_eq_left hs.2, max_eq_right hs.1]
  have hcl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  let fc : ℝ → E → ℝ := fun s y ↦ f (cl s) y
  have hfc_cont : Continuous (Function.uncurry fc) :=
    hf_cont.comp_continuous (hcl_cont.prodMap continuous_id) fun p ↦ ⟨hcl_mem p.1, trivial⟩
  have hfc_bd : ∀ s y, |fc s y| ≤ M_f := fun s y ↦ hf_bd (cl s) (hcl_mem s) y
  have hu₀_cont : Continuous (u t₀) :=
    hu_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨⟨le_rfl, ht₀T.le⟩, trivial⟩
  have hu₀_bd : ∀ y, |u t₀ y| ≤ M := hu_bd t₀ ⟨le_rfl, ht₀T.le⟩
  let fδ : ℝ → ℝ → E → ℝ := fun δ s y ↦ TauCeti.heatCauchyPotential (fc s) δ y
  let wδ : ℝ → ℝ → E → ℝ := fun δ t x ↦ heatMildExpr (u t₀) (fδ δ) t₀ t x
  have hfδ_bd : ∀ δ s y, |fδ δ s y| ≤ M_f := fun δ s y ↦ by
    simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le
      (g := fc s) (fun z ↦ by simpa [Real.norm_eq_abs] using hfc_bd s z) δ y
  have hfδ_cont : ∀ δ : ℝ, Continuous (Function.uncurry (fδ δ)) := fun δ ↦ by
    have heq : Function.uncurry (fδ δ) =
        fun p : ℝ × E ↦ ∫ y : E, TauCeti.heatKernel 1 y • fc p.1 (p.2 - √δ • y) :=
      funext fun p ↦ TauCeti.heatCauchyPotential_def (fc p.1) δ p.2
    rw [heq]
    refine continuous_of_dominated (bound := fun y : E ↦ TauCeti.heatKernel 1 y * M_f)
      (fun p ↦ ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.smul
        (hfc_cont.comp (continuous_const.prodMk
          (continuous_const.sub (continuous_const.smul continuous_id))))).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ fun y ↦ ?_)
      ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const M_f)
      (ae_of_all _ fun y ↦ (continuous_const (y := TauCeti.heatKernel 1 y)).smul
        (hfc_cont.comp (continuous_fst.prodMk
          (continuous_snd.sub (continuous_const (y := √δ • y))))))
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
    exact mul_le_mul_of_nonneg_left (hfc_bd p.1 _) (TauCeti.heatKernel_pos one_pos y).le
  have hfδ_holder : ∀ {δ : ℝ}, 0 < δ → ∃ H : ℝ≥0, ∀ s : ℝ, HolderWith H 1 (fδ δ s) := by
    intro δ hδ
    obtain ⟨K₁, hK₁_nn, hK₁⟩ := exists_nonneg_integral_norm_fderiv_heatKernel_le (E := E)
    let H : ℝ≥0 := ⟨K₁ * δ ^ (-1 / 2 : ℝ) * M_f, by positivity⟩
    refine ⟨H, fun s ↦ ?_⟩
    have hcs_bd : ∀ᵐ z : E, ‖fc s z‖ ≤ M_f :=
      ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hfc_bd s z
    have hcd : ContDiff ℝ 1 (fδ δ s) := by
      rw [show fδ δ s = TauCeti.heatKernel δ ⋆ fc s from
        TauCeti.heatCauchyPotential_eq_convolution_fun (fc s) hδ]
      exact (TauCeti.contDiff_heatKernel_convolution hδ hcs_bd).of_le (by simp)
    have hfd : ∀ y : E, ‖fderiv ℝ (fδ δ s) y‖ ≤ (H : ℝ) := fun y ↦ by
      rw [show fδ δ s = TauCeti.heatKernel δ ⋆ fc s from
        TauCeti.heatCauchyPotential_eq_convolution_fun (fc s) hδ, ← norm_iteratedFDeriv_one]
      have h1 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hδ hcs_bd 1 y
      have h2 := hK₁ δ hδ
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hMf₀)
    have hlip : LipschitzWith H (fδ δ s) :=
      lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable one_ne_zero) fun y ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hfd y
    exact hlip.holderWith
  have hwδ_props : ∀ {δ : ℝ}, 0 < δ →
      ContinuousOn (Function.uncurry (wδ δ)) (Icc t₀ T ×ˢ univ) ∧
      (∀ t ∈ Icc t₀ T, ∀ x : E, |wδ δ t x| ≤ M + (T - t₀) * M_f) ∧
      (∀ t ∈ Ioo t₀ T, ∀ x : E,
        DifferentiableAt ℝ (fun s ↦ wδ δ s x) t ∧ ContDiffAt ℝ 2 (wδ δ t) x ∧
        deriv (fun s ↦ wδ δ s x) t - Laplacian.laplacian (wδ δ t) x = fδ δ t x) := by
    intro δ hδ
    obtain ⟨Hδ, hHδ⟩ := hfδ_holder hδ
    let g : ℝ → E → ℝ := fun τ y ↦ fδ δ (t₀ + τ) y
    have hg_cont : Continuous (Function.uncurry g) :=
      (hfδ_cont δ).comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
    have hg_meas : StronglyMeasurable (Function.uncurry g) := hg_cont.stronglyMeasurable
    have hg_bd : ∀ τ y, ‖g τ y‖ ≤ M_f := fun τ y ↦ by
      simpa [Real.norm_eq_abs] using hfδ_bd δ (t₀ + τ) y
    have hg_bd_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 (T - t₀)), ∀ᵐ y : E, ‖g τ y‖ ≤ M_f :=
      ae_of_all _ fun τ ↦ ae_of_all _ fun y ↦ hg_bd τ y
    have hg_H : ∀ᵐ τ ∂volume.restrict (Ioo 0 (T - t₀)), HolderWith Hδ 1 (g τ) :=
      ae_of_all _ fun τ ↦ hHδ (t₀ + τ)
    have hwδ_eq : ∀ t ∈ Icc t₀ T, ∀ x : E,
        wδ δ t x = TauCeti.heatCauchyPotential (u t₀) (t - t₀) x +
          TauCeti.heatDuhamelPotential g (t - t₀) x := fun t ht x ↦
      heatMildExpr_eq_add_heatDuhamelPotential ht.1 x
    have hwδ_cont : ContinuousOn (Function.uncurry (wδ δ)) (Icc t₀ T ×ˢ univ) := by
      have h1 : Continuous (fun p : ℝ × E ↦ TauCeti.heatCauchyPotential (u t₀) (p.1 - t₀) p.2) :=
        (TauCeti.continuous_heatCauchyPotential hu₀_cont
          (fun y ↦ by simpa [Real.norm_eq_abs] using hu₀_bd y)).comp
          ((continuous_fst.sub continuous_const).prodMk continuous_snd)
      let Lnn : ℝ≥0 := ⟨T - t₀, hT0.le⟩
      let Mnn : ℝ≥0 := ⟨M_f, hMf₀⟩
      have h2_hol := TauCeti.holderWith_heatDuhamelPotential (E := E) (F := ℝ) (T := Lnn) (M := Mnn)
        (α := 1) hg_meas (fun r _ y ↦ hg_bd r y) (fun r _ ↦ hHδ (t₀ + r)) zero_lt_one one_le_two
      have h2_cont_slab : Continuous (fun p : TauCeti.ParabolicSpaceTime.slab (E := E) 0 Lnn ↦
          TauCeti.heatDuhamelPotential g (p : TauCeti.ParabolicSpaceTime E).time
            (p : TauCeti.ParabolicSpaceTime E).space) :=
        h2_hol.continuous zero_lt_one
      have h2_on : ContinuousOn (fun p : ℝ × E ↦ TauCeti.heatDuhamelPotential g (p.1 - t₀) p.2)
          (Icc t₀ T ×ˢ univ) := by
        let φ : (Icc t₀ T ×ˢ (univ : Set E)) → TauCeti.ParabolicSpaceTime.slab (E := E) 0 Lnn :=
          fun p ↦ TauCeti.ParabolicSpaceTime.slabMk p.val.2
            ⟨p.val.1 - t₀, sub_nonneg.mpr p.property.1.1, sub_le_sub_right p.property.1.2 t₀⟩
        have hφ_cont : Continuous φ :=
          TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
            ((continuous_snd.comp continuous_subtypeVal).prodMk
              (Continuous.subtype_mk
                ((continuous_fst.comp continuous_subtypeVal).sub continuous_const) _))
        rw [continuousOn_iff_continuous_domRestrict]
        exact (h2_cont_slab.comp hφ_cont).congr fun p ↦ by
          simp [φ, TauCeti.ParabolicSpaceTime.time_slabMk, TauCeti.ParabolicSpaceTime.space_slabMk]
      exact (h1.continuousOn.add h2_on).congr fun p hp ↦ hwδ_eq p.1 hp.1 p.2
    have hwδ_bd : ∀ t ∈ Icc t₀ T, ∀ x : E, |wδ δ t x| ≤ M + (T - t₀) * M_f := by
      intro t ht x
      dsimp only [wδ]
      rw [heatMildExpr]
      have h1 : |TauCeti.heatCauchyPotential (u t₀) (t - t₀) x| ≤ M := by
        simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le
          (g := u t₀) (fun y ↦ by simpa [Real.norm_eq_abs] using hu₀_bd y) (t - t₀) x
      have h2 : |∫ s in t₀..t, TauCeti.heatCauchyPotential (fδ δ s) (t - s) x| ≤
          (T - t₀) * M_f := by
        calc |∫ s in t₀..t, TauCeti.heatCauchyPotential (fδ δ s) (t - s) x|
            = ‖∫ s in t₀..t, TauCeti.heatCauchyPotential (fδ δ s) (t - s) x‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ M_f * |t - t₀| := intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
              simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le
                (g := fδ δ s) (fun y ↦ by simpa [Real.norm_eq_abs] using hfδ_bd δ s y) (t - s) x
          _ = (t - t₀) * M_f := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm]
          _ ≤ (T - t₀) * M_f := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 t₀) hMf₀
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hwδ_pde : ∀ t ∈ Ioo t₀ T, ∀ x : E,
        DifferentiableAt ℝ (fun s ↦ wδ δ s x) t ∧ ContDiffAt ℝ 2 (wδ δ t) x ∧
        deriv (fun s ↦ wδ δ s x) t - Laplacian.laplacian (wδ δ t) x = fδ δ t x := by
      intro t ht x
      have hτ : t - t₀ ∈ Ioo 0 (T - t₀) := ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 t₀⟩
      have hcd1 : ContDiff ℝ 2 (TauCeti.heatCauchyPotential (u t₀) (t - t₀)) := by
        rw [TauCeti.heatCauchyPotential_eq_convolution_fun (u t₀) hτ.1]
        exact (TauCeti.contDiff_heatKernel_convolution hτ.1
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hu₀_bd y)).of_le (by simp)
      have hcd2_duh : ContDiff ℝ 2 (TauCeti.heatDuhamelPotential g (t - t₀)) :=
        TauCeti.contDiff_heatDuhamelPotential_of_holderWith hg_meas
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le) hg_bd_ae)
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le) hg_H)
          one_pos hτ.1
      have hslice : wδ δ t = fun y ↦ TauCeti.heatCauchyPotential (u t₀) (t - t₀) y +
          TauCeti.heatDuhamelPotential g (t - t₀) y :=
        funext fun y ↦ hwδ_eq t ⟨ht.1.le, ht.2.le⟩ y
      have hcd_w : ContDiff ℝ 2 (wδ δ t) := by rw [hslice]; exact hcd1.add hcd2_duh
      have hd1 : HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential (u t₀) (s - t₀) x)
          (Laplacian.laplacian (TauCeti.heatCauchyPotential (u t₀) (t - t₀)) x) t :=
        (TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hu₀_bd y) hτ.1 x).comp_sub_const
          t t₀
      have hgx_cont : ContinuousAt (fun s ↦ g s x) (t - t₀) :=
        (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
      have hd2 : HasDerivAt (fun s ↦ TauCeti.heatDuhamelPotential g (s - t₀) x)
          (Laplacian.laplacian (TauCeti.heatDuhamelPotential g (t - t₀)) x + g (t - t₀) x) t :=
        (TauCeti.hasDerivAt_heatDuhamelPotential hg_meas hg_bd_ae hg_H one_pos
          (by norm_num) hτ hgx_cont).comp_sub_const t t₀
      have hdw : HasDerivAt (fun s ↦ wδ δ s x)
          (Laplacian.laplacian (TauCeti.heatCauchyPotential (u t₀) (t - t₀)) x +
            (Laplacian.laplacian (TauCeti.heatDuhamelPotential g (t - t₀)) x + g (t - t₀) x))
          t :=
        (hd1.add hd2).congr_of_eventuallyEq
          (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ hwδ_eq s hs x)
      have hlap : Laplacian.laplacian (wδ δ t) x =
          Laplacian.laplacian (TauCeti.heatCauchyPotential (u t₀) (t - t₀)) x +
            Laplacian.laplacian (TauCeti.heatDuhamelPotential g (t - t₀)) x := by
        rw [hslice]
        exact hcd1.contDiffAt.laplacian_add hcd2_duh.contDiffAt
      refine ⟨hdw.differentiableAt, hcd_w.contDiffAt, ?_⟩
      rw [hdw.deriv, hlap]
      simp only [g, add_sub_cancel]
      ring
    exact ⟨hwδ_cont, hwδ_bd, hwδ_pde⟩
  intro t_star ht_star x_star
  have hwδ_tendsto : Tendsto (fun δ : ℝ ↦ wδ δ t_star x_star) (𝓝[>] 0)
      (𝓝 (heatMildExpr (u t₀) f t₀ t_star x_star)) := by
    simp only [wδ, heatMildExpr]
    refine tendsto_const_nhds.add ?_
    rw [intervalIntegral.integral_of_le ht_star.1]
    have hEq : ∀ δ : ℝ,
        ∫ s in t₀..t_star, TauCeti.heatCauchyPotential (fδ δ s) (t_star - s) x_star =
          ∫ s in Ioc t₀ t_star, TauCeti.heatCauchyPotential (fδ δ s) (t_star - s) x_star :=
      fun δ ↦ intervalIntegral.integral_of_le ht_star.1
    simp_rw [hEq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_f) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · refine Eventually.of_forall fun δ ↦ ?_
      have hcont_int : Continuous (fun s ↦ TauCeti.heatCauchyPotential (fδ δ s) (t_star - s)
          x_star) := by
        have heq : (fun s : ℝ ↦ TauCeti.heatCauchyPotential (fδ δ s) (t_star - s) x_star) =
            fun s : ℝ ↦ ∫ y : E, TauCeti.heatKernel 1 y • fδ δ s (x_star - √(t_star - s) • y) :=
          funext fun s ↦ TauCeti.heatCauchyPotential_def (fδ δ s) (t_star - s) x_star
        rw [heq]
        refine continuous_of_dominated (bound := fun y : E ↦ TauCeti.heatKernel 1 y * M_f)
          (fun s ↦ ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.smul
            ((hfδ_cont δ).comp (continuous_const.prodMk
              (continuous_const.sub (continuous_const.smul continuous_id))))).aestronglyMeasurable)
          (fun s ↦ ae_of_all _ fun y ↦ ?_)
          ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const M_f)
          (ae_of_all _ fun y ↦ by
            have hc : Continuous (fun s : ℝ ↦ (s, x_star - √(t_star - s) • y)) :=
              continuous_id.prodMk (continuous_const.sub
                ((continuous_sqrt.comp (continuous_const.sub continuous_id)).smul continuous_const))
            exact (continuous_const (y := TauCeti.heatKernel 1 y)).smul ((hfδ_cont δ).comp hc))
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
        exact mul_le_mul_of_nonneg_left (hfδ_bd δ s _) (TauCeti.heatKernel_pos one_pos y).le
      exact hcont_int.aestronglyMeasurable
    · refine Eventually.of_forall fun δ ↦ ae_of_all _ fun s ↦ ?_
      simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le
        (g := fδ δ s) (fun y ↦ by simpa [Real.norm_eq_abs] using hfδ_bd δ s y) (t_star - s) x_star
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.trans ht_star.2⟩
      simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y : E ↦ TauCeti.heatKernel 1 y * M_f) ?_ ?_
        ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const M_f) ?_
      · refine Eventually.of_forall fun δ ↦ ?_
        exact ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul
          ((hfδ_cont δ).comp (continuous_const.prodMk
            (continuous_const.sub (continuous_const.smul continuous_id))))).aestronglyMeasurable
      · refine Eventually.of_forall fun δ ↦ ae_of_all _ fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
        exact mul_le_mul_of_nonneg_left (hfδ_bd δ s _) (TauCeti.heatKernel_pos one_pos y).le
      · refine ae_of_all _ fun y ↦ ?_
        have hpt : Tendsto (fun δ : ℝ ↦ fδ δ s (x_star - √(t_star - s) • y)) (𝓝[>] 0)
            (𝓝 (f s (x_star - √(t_star - s) • y))) := by
          have hcs_cont : Continuous (fc s) :=
            hfc_cont.comp (continuous_const.prodMk continuous_id)
          have hcont_c := (TauCeti.continuous_heatCauchyPotential hcs_cont
            (fun z ↦ by simpa [Real.norm_eq_abs] using hfc_bd s z)).comp
            (continuous_id.prodMk (continuous_const (y := x_star - √(t_star - s) • y)))
          have hlim : Tendsto (fun δ : ℝ ↦ TauCeti.heatCauchyPotential (fc s) δ
              (x_star - √(t_star - s) • y)) (𝓝[>] 0)
              (𝓝 (TauCeti.heatCauchyPotential (fc s) 0 (x_star - √(t_star - s) • y))) :=
            hcont_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa [fδ, fc, hcl_eq hs_Icc, TauCeti.heatCauchyPotential_zero] using hlim
        exact tendsto_const_nhds.mul hpt
  suffices hzero : |u t_star x_star - heatMildExpr (u t₀) f t₀ t_star x_star| = 0 by
    linarith [abs_eq_zero.mp hzero]
  refine le_antisymm ?_ (abs_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set C_ε : ℝ := T - t₀ + 1
  have hCε_pos : 0 < C_ε := by linarith
  set ε' : ℝ := ε / (2 * C_ε)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  set B : ℝ := 2 * M + (T - t₀) * M_f
  have hB_nonneg : 0 ≤ B := by positivity
  set d : ℝ := (finrank ℝ E : ℝ)
  set Qx : ℝ := ‖x_star‖ ^ 2 + 2 * d * (T - t₀) + 1
  have hQx_pos : 0 < Qx := by positivity
  set η : ℝ := ε' / Qx
  have hη_pos : 0 < η := div_pos hε'_pos hQx_pos
  have hη_x : η * (‖x_star‖ ^ 2 + 2 * d * (T - t₀)) ≤ ε' := by
    have h1 : ‖x_star‖ ^ 2 + 2 * d * (T - t₀) ≤ Qx := by linarith
    calc η * (‖x_star‖ ^ 2 + 2 * d * (T - t₀))
        ≤ η * Qx := mul_le_mul_of_nonneg_left h1 hη_pos.le
      _ = ε' := div_mul_cancel₀ ε' hQx_pos.ne'
  set R₁ : ℝ := max (max ‖x_star‖ 1) (√(B / η) + 1)
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  have hx_mem_K : x_star ∈ closedBall (0 : E) R₁ := by
    rw [mem_closedBall_zero_iff]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hR₁_sq : B ≤ η * R₁ ^ 2 := by
    have h1 : √(B / η) ≤ R₁ := by
      have : √(B / η) ≤ √(B / η) + 1 := by linarith
      exact this.trans (le_max_right _ _)
    have h2 : B / η ≤ R₁ ^ 2 := by
      have := sq_le_sq' (by linarith [sqrt_nonneg (B / η)]) h1
      rwa [sq_sqrt (div_nonneg hB_nonneg hη_pos.le)] at this
    exact (div_le_iff₀ hη_pos).mp h2 |> fun h ↦ by linarith
  have hK_uc : UniformContinuousOn (Function.uncurry fc)
      (Icc t₀ T ×ˢ closedBall (0 : E) (R₁ + 1)) :=
    (isCompact_Icc.prod (isCompact_closedBall 0 (R₁ + 1))).uniformContinuousOn_of_continuous
      hfc_cont.continuousOn
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuousOn_iff.mp hK_uc (ε' / 2) (half_pos hε'_pos)
  set r : ℝ := min r₀ 1
  have hr_pos : 0 < r := lt_min hr₀_pos one_pos
  have htail := (TauCeti.tendsto_setIntegral_compl_ball_heatKernel (E := E) hr_pos).const_mul
    (2 * M_f)
  rw [mul_zero] at htail
  have hlim_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |wδ δ t_star x_star - heatMildExpr (u t₀) f t₀ t_star x_star| < ε / 2 :=
    (Metric.tendsto_nhds.mp hwδ_tendsto (ε / 2) (half_pos hε)).mono fun δ hδ ↦ by
      simpa [Real.dist_eq] using hδ
  have htail_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      2 * M_f * ∫ z in (ball (0 : E) r)ᶜ, TauCeti.heatKernel δ z < ε' / 2 :=
    htail.eventually (gt_mem_nhds (half_pos hε'_pos))
  have hall_ev := hlim_ev.and (htail_ev.and self_mem_nhdsWithin)
  obtain ⟨δ, hδ_lim, hδ_tail, hδ_pos⟩ := hall_ev.exists
  have hf_diff : ∀ s ∈ Icc t₀ T, ∀ y ∈ closedBall (0 : E) R₁, |f s y - fδ δ s y| ≤ ε' := by
    intro s hs y hy
    have hconv : fδ δ s y = (TauCeti.heatKernel δ ⋆ fc s) y :=
      TauCeti.heatCauchyPotential_eq_convolution (fc s) hδ_pos y
    have hcs_meas : AEStronglyMeasurable (fc s) :=
      (hfc_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hsub := TauCeti.norm_heatKernel_convolution_sub_le (r := r) hδ_pos hcs_meas
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hfc_bd s z)
      y (f s y) (half_pos hε'_pos).le (fun z hz ↦ ?_)
    · rw [← hconv, Real.norm_eq_abs, abs_sub_comm] at hsub
      have hfy : ‖f s y‖ ≤ M_f := by simpa [Real.norm_eq_abs] using hf_bd s hs y
      have htail_nn : 0 ≤ ∫ z in (ball (0 : E) r)ᶜ, TauCeti.heatKernel δ z :=
        setIntegral_nonneg measurableSet_ball.compl fun z _ ↦ (TauCeti.heatKernel_pos hδ_pos z).le
      have hmul : (M_f + ‖f s y‖) * ∫ z in (ball (0 : E) r)ᶜ, TauCeti.heatKernel δ z ≤
          2 * M_f * ∫ z in (ball (0 : E) r)ᶜ, TauCeti.heatKernel δ z :=
        mul_le_mul_of_nonneg_right (by linarith) htail_nn
      linarith
    · rw [mem_ball_zero_iff] at hz
      have hyz_mem : (s, y - z) ∈ Icc t₀ T ×ˢ closedBall (0 : E) (R₁ + 1) := by
        refine ⟨hs, ?_⟩
        rw [mem_closedBall_zero_iff] at hy ⊢
        calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
          _ ≤ R₁ + r := add_le_add hy hz.le
          _ ≤ R₁ + 1 := add_le_add_right (min_le_right _ _) R₁
      have hy_mem : (s, y) ∈ Icc t₀ T ×ˢ closedBall (0 : E) (R₁ + 1) :=
        ⟨hs, closedBall_subset_closedBall (by linarith) hy⟩
      have hdist : dist (s, y - z) (s, y) < r₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, sub_sub_cancel_left,
          norm_neg]
        exact hz.trans_le (min_le_left _ _)
      have huc := (hr₀ (s, y - z) hyz_mem (s, y) hy_mem hdist).le
      simpa [fc, hcl_eq hs, Real.dist_eq, Real.norm_eq_abs] using huc
  obtain ⟨hwδ_cont, hwδ_bd, hwδ_pde⟩ := hwδ_props hδ_pos
  have hmp : ∀ σ : ℝ, |σ| = 1 →
      σ * (u t_star x_star - wδ δ t_star x_star) ≤
        ε' * (t_star - t₀) + η * (‖x_star‖ ^ 2 + 2 * d * (t_star - t₀)) := by
    intro σ hσ
    let z : ℝ → E → ℝ := fun τ y ↦
      σ * (u (t₀ + τ) y - wδ δ (t₀ + τ) y) - ε' * τ - η * (‖y‖ ^ 2 + 2 * d * τ)
    have hK_cpt : IsCompact (closedBall (0 : E) R₁) := isCompact_closedBall 0 R₁
    have hz_cont : ContinuousOn (Function.uncurry z)
        (Icc 0 (T - t₀) ×ˢ closedBall (0 : E) R₁) := by
      have hshift : MapsTo (fun p : ℝ × E ↦ (t₀ + p.1, p.2))
          (Icc 0 (T - t₀) ×ˢ closedBall (0 : E) R₁) (Icc t₀ T ×ˢ univ) :=
        fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
      have hu_s : ContinuousOn (fun p : ℝ × E ↦ u (t₀ + p.1) p.2)
          (Icc 0 (T - t₀) ×ˢ closedBall (0 : E) R₁) :=
        hu_cont.comp
          ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn hshift
      have hw_s : ContinuousOn (fun p : ℝ × E ↦ wδ δ (t₀ + p.1) p.2)
          (Icc 0 (T - t₀) ×ˢ closedBall (0 : E) R₁) :=
        hwδ_cont.comp
          ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn hshift
      exact ((continuousOn_const.mul (hu_s.sub hw_s)).sub
        (continuousOn_const.mul continuousOn_fst)).sub
        (continuousOn_const.mul ((continuous_norm.pow 2).comp continuous_snd |>.add
          (continuous_const.mul continuous_fst)).continuousOn)
    have hle := TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary (u := z) (m := 0)
      hK_cpt hz_cont
      (fun τ hτ y _ ↦ by
        have ht : t₀ + τ ∈ Ioo t₀ T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hcd_sq : ContDiffAt ℝ 2 (fun w : E ↦ ‖w‖ ^ 2) y :=
          (contDiff_norm_sq ℝ).contDiffAt
        exact ((contDiffAt_const.mul ((hcd2 _ ht y).sub (hwδ_pde _ ht y).2.1)).sub
          contDiffAt_const).sub (contDiffAt_const.mul (hcd_sq.add contDiffAt_const)))
      (fun τ hτ y _ ↦ by
        have ht : t₀ + τ ∈ Ioo t₀ T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hdu : DifferentiableAt ℝ (fun s ↦ u (t₀ + s) y) τ :=
          (hdiff _ ht y).comp τ (differentiableAt_const t₀ |>.add differentiableAt_id)
        have hdw : DifferentiableAt ℝ (fun s ↦ wδ δ (t₀ + s) y) τ :=
          (hwδ_pde _ ht y).1.comp τ (differentiableAt_const t₀ |>.add differentiableAt_id)
        exact (((hdu.sub hdw).const_mul σ).sub (differentiableAt_id.const_mul ε')).sub
          ((differentiableAt_const _ |>.add (differentiableAt_id.const_mul (2 * d))).const_mul η))
      (fun τ hτ y hy ↦ by
        have ht : t₀ + τ ∈ Ioo t₀ T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hyK : y ∈ closedBall (0 : E) R₁ := interior_subset hy
        have hdu : HasDerivAt (fun s ↦ u (t₀ + s) y) (deriv (fun s ↦ u s y) (t₀ + τ)) τ := by
          simpa using (hdiff _ ht y).hasDerivAt.comp_const_add t₀ τ
        have hdw : HasDerivAt (fun s ↦ wδ δ (t₀ + s) y)
            (deriv (fun s ↦ wδ δ s y) (t₀ + τ)) τ := by
          simpa using (hwδ_pde _ ht y).1.hasDerivAt.comp_const_add t₀ τ
        have hdz : HasDerivAt (fun s ↦ z s y)
            (σ * (deriv (fun s ↦ u s y) (t₀ + τ) - deriv (fun s ↦ wδ δ s y) (t₀ + τ)) -
              ε' - η * (2 * d)) τ := by
          have h1 := ((hdu.sub hdw).const_mul σ).sub (by simpa using (hasDerivAt_id τ).const_mul ε')
          have h2 : HasDerivAt (fun s ↦ η * (‖y‖ ^ 2 + 2 * d * s)) (η * (2 * d)) τ := by
            simpa using ((hasDerivAt_const τ (‖y‖ ^ 2)).add
              (by simpa using (hasDerivAt_id τ).const_mul (2 * d))).const_mul η
          exact h1.sub h2
        have hlap_z : Laplacian.laplacian (z τ) y =
            σ * (Laplacian.laplacian (u (t₀ + τ)) y - Laplacian.laplacian (wδ δ (t₀ + τ)) y) -
              η * (2 * d) := by
          have hcd_u := hcd2 _ ht y
          have hcd_w := (hwδ_pde _ ht y).2.1
          have hcd_sq : ContDiffAt ℝ 2 (fun w : E ↦ ‖w‖ ^ 2) y :=
            (contDiff_norm_sq ℝ).contDiffAt
          let f1 : E → ℝ := fun w ↦ σ * (u (t₀ + τ) w - wδ δ (t₀ + τ) w) - ε' * τ
          let fbar : E → ℝ := fun w ↦ η * (‖w‖ ^ 2 + 2 * d * τ)
          have hcd_bar : ContDiffAt ℝ 2 fbar y :=
            contDiffAt_const.mul (hcd_sq.add contDiffAt_const)
          have hcd_1 : ContDiffAt ℝ 2 f1 y :=
            (contDiffAt_const.mul (hcd_u.sub hcd_w)).sub contDiffAt_const
          have h1 : Laplacian.laplacian (z τ) y =
              Laplacian.laplacian f1 y - Laplacian.laplacian fbar y :=
            hcd_1.laplacian_sub hcd_bar
          have h2 : Laplacian.laplacian f1 y =
              σ * (Laplacian.laplacian (u (t₀ + τ)) y - Laplacian.laplacian (wδ δ (t₀ + τ)) y) := by
            let g0 : E → ℝ := fun w ↦ σ * (u (t₀ + τ) w - wδ δ (t₀ + τ) w)
            have ha : Laplacian.laplacian f1 y =
                Laplacian.laplacian g0 y - Laplacian.laplacian (fun _ : E ↦ ε' * τ) y :=
              ((contDiffAt_const (c := σ)).mul (hcd_u.sub hcd_w)).laplacian_sub contDiffAt_const
            have hb : Laplacian.laplacian g0 y =
                σ * Laplacian.laplacian (fun w ↦ u (t₀ + τ) w - wδ δ (t₀ + τ) w) y := by
              simpa [g0, Pi.smul_def, smul_eq_mul] using
                InnerProductSpace.laplacian_smul σ (hcd_u.sub hcd_w)
            have hc : Laplacian.laplacian (fun w ↦ u (t₀ + τ) w - wδ δ (t₀ + τ) w) y =
                Laplacian.laplacian (u (t₀ + τ)) y - Laplacian.laplacian (wδ δ (t₀ + τ)) y :=
              hcd_u.laplacian_sub hcd_w
            rw [ha, hb, hc, congrFun InnerProductSpace.laplacian_const y, Pi.zero_apply, sub_zero]
          have h3 : Laplacian.laplacian fbar y = η * (2 * d) := by
            let q : E → ℝ := fun w ↦ ‖w‖ ^ 2
            let c0 : E → ℝ := fun _ ↦ 2 * d * τ
            have ha : Laplacian.laplacian fbar y =
                η * Laplacian.laplacian (fun w ↦ q w + c0 w) y := by
              simpa [fbar, q, c0, Pi.smul_def, smul_eq_mul] using
                InnerProductSpace.laplacian_smul η (hcd_sq.add (contDiffAt_const (c := 2 * d * τ)))
            have hb : Laplacian.laplacian (fun w ↦ q w + c0 w) y =
                Laplacian.laplacian q y + Laplacian.laplacian c0 y :=
              hcd_sq.laplacian_add contDiffAt_const
            rw [ha, hb, show Laplacian.laplacian q y = 2 * d from TauCeti.laplacian_norm_sq y,
              congrFun InnerProductSpace.laplacian_const y, Pi.zero_apply, add_zero]
          rw [h1, h2, h3]
        rw [hdz.deriv, hlap_z]
        have hpde_u := hpde _ ht y
        have hpde_w := (hwδ_pde _ ht y).2.2
        have hfd := hf_diff (t₀ + τ) ⟨ht.1.le, ht.2.le⟩ y hyK
        have hσ_abs : σ * (f (t₀ + τ) y - fδ δ (t₀ + τ) y) ≤ ε' := by
          calc σ * (f (t₀ + τ) y - fδ δ (t₀ + τ) y)
              ≤ |σ * (f (t₀ + τ) y - fδ δ (t₀ + τ) y)| := le_abs_self _
            _ = |σ| * |f (t₀ + τ) y - fδ δ (t₀ + τ) y| := abs_mul _ _
            _ = |f (t₀ + τ) y - fδ δ (t₀ + τ) y| := by rw [hσ, one_mul]
            _ ≤ ε' := hfd
        have heq_rhs : σ * (deriv (fun s ↦ u s y) (t₀ + τ) - deriv (fun s ↦ wδ δ s y) (t₀ + τ)) -
            σ * (Laplacian.laplacian (u (t₀ + τ)) y - Laplacian.laplacian (wδ δ (t₀ + τ)) y) =
            σ * (f (t₀ + τ) y - fδ δ (t₀ + τ) y) := by
          calc _ = σ * ((deriv (fun s ↦ u s y) (t₀ + τ) - Laplacian.laplacian (u (t₀ + τ)) y) -
                (deriv (fun s ↦ wδ δ s y) (t₀ + τ) - Laplacian.laplacian (wδ δ (t₀ + τ)) y)) := by
                ring
            _ = σ * (f (t₀ + τ) y - fδ δ (t₀ + τ) y) := by rw [hpde_u, hpde_w]
        linarith)
      (fun y _ ↦ by
        simp only [z, add_zero, wδ, heatMildExpr_self, sub_self, mul_zero, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg hη_pos.le (sq_nonneg _)))
      (fun τ hτ y hy ↦ by
        have ht : t₀ + τ ∈ Icc t₀ T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hy_not_ball : y ∉ ball (0 : E) R₁ := fun hball ↦
          hy.2 (interior_mono ball_subset_closedBall
            ((isOpen_ball (x := (0 : E)) (ε := R₁)).interior_eq.symm ▸ hball))
        have hR₁_le_y : R₁ ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy_not_ball)
        have hdiff_le : σ * (u (t₀ + τ) y - wδ δ (t₀ + τ) y) ≤ B := by
          calc σ * (u (t₀ + τ) y - wδ δ (t₀ + τ) y)
              ≤ |σ * (u (t₀ + τ) y - wδ δ (t₀ + τ) y)| := le_abs_self _
            _ = |u (t₀ + τ) y - wδ δ (t₀ + τ) y| := by rw [abs_mul, hσ, one_mul]
            _ ≤ |u (t₀ + τ) y| + |wδ δ (t₀ + τ) y| := abs_sub _ _
            _ ≤ M + (M + (T - t₀) * M_f) := add_le_add (hu_bd _ ht y) (hwδ_bd _ ht y)
            _ = B := by ring
        have hsq_le : R₁ ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith) hR₁_le_y
        have hbar_ge : B ≤ η * (‖y‖ ^ 2 + 2 * d * τ) := by
          have : 0 ≤ 2 * d * τ := by positivity [hτ.1]
          nlinarith [hR₁_sq, hsq_le, hη_pos]
        dsimp only [z]
        nlinarith [hτ.1, hε'_pos])
      ⟨sub_nonneg.mpr ht_star.1, sub_le_sub_right ht_star.2 t₀⟩ hx_mem_K
    have ht_eq : t₀ + (t_star - t₀) = t_star := by ring
    simp only [z, ht_eq] at hle
    linarith
  have hpos_mp := hmp 1 (by simp)
  have hneg_mp := hmp (-1) (by simp)
  have habs_uw : |u t_star x_star - wδ δ t_star x_star| ≤
      ε' * (t_star - t₀) + η * (‖x_star‖ ^ 2 + 2 * d * (t_star - t₀)) := by
    rw [abs_le]
    constructor <;> linarith
  have h1 : ε' * (t_star - t₀) + η * (‖x_star‖ ^ 2 + 2 * d * (t_star - t₀)) ≤ ε / 2 := by
    have ht_le : t_star - t₀ ≤ T - t₀ := sub_le_sub_right ht_star.2 t₀
    have hη_t : η * (‖x_star‖ ^ 2 + 2 * d * (t_star - t₀)) ≤ ε' := by
      calc η * (‖x_star‖ ^ 2 + 2 * d * (t_star - t₀))
          ≤ η * (‖x_star‖ ^ 2 + 2 * d * (T - t₀)) := by gcongr
        _ ≤ ε' := hη_x
    have hε'_sum : ε' * (T - t₀) + ε' = ε / 2 := by
      have : ε' * (T - t₀) + ε' = ε' * C_ε := by ring
      rw [this, show ε' * C_ε = (ε / (2 * C_ε)) * C_ε from rfl]
      field_simp [hCε_pos.ne']
    nlinarith [hε'_pos]
  calc |u t_star x_star - heatMildExpr (u t₀) f t₀ t_star x_star|
      ≤ |u t_star x_star - wδ δ t_star x_star| +
        |wδ δ t_star x_star - heatMildExpr (u t₀) f t₀ t_star x_star| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (habs_uw.trans h1) hδ_lim.le
    _ = ε := add_halves ε

end WholeSpace

end TauCeti.PDE
