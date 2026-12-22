module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Schwarz Function and Reflection Across Analytic Curves

This module develops regular analytic curves and arcs in `ℂ`, reflection domains equipped with a
holomorphic Schwarz function `S`, the Schwarz reflection principle across a regular analytic curve,
and canonical benchmark examples (the real axis and the unit circle).

## Main declarations

* `Complex.IsRegularAnalyticCurve`, `Complex.isRegularAnalyticCurve_def`: local holomorphic chart
  characterization of a regular analytic curve or arc in `ℂ`.
* `Complex.isRegularAnalyticCurve_of_real_interval_image`,
  `Complex.isRegularAnalyticCurve_of_circle_image`,
  `Complex.isRegularAnalyticCurve_of_circle_arc_image`: injective holomorphic images with
  nonvanishing derivative of open real intervals, the unit circle, and open circular arcs are
  regular analytic curves.
* `Complex.IsReflectionDomain`: structure packaging an open domain `Ω = Ω_pos ∪ Γ ∪ Ω_neg` split
  by a regular analytic curve `Γ` together with a holomorphic Schwarz function `S` on `Ω` whose
  antiholomorphic reflection `z ↦ conj (S z)` fixes `Γ`, swaps `Ω_pos` and `Ω_neg`, and is
  involutive on `Ω`.
* `Complex.schwarzFunctionReflection`, `Complex.schwarzFunctionReflection_def`: Schwarz reflection
  extension across `Γ` via `z ↦ conj (f (conj (S z)))`.
* `Complex.differentiableOn_schwarzFunctionReflection`,
  `Complex.analyticOnNhd_schwarzFunctionReflection`,
  `Complex.eqOn_schwarzFunctionReflection_pos_union_curve`,
  `Complex.schwarzFunctionReflection_reflect`: Schwarz reflection principle across a regular
  analytic curve.
* `Complex.eqOn_schwarzFunctionReflection_of_connected`: uniqueness of the holomorphic extension on
  a preconnected reflection domain with nonempty `Ω_pos`.
* `Complex.isReflectionDomain_realAxis`, `Complex.isReflectionDomain_unitCircle_annulus`,
  `Complex.isReflectionDomain_unitCircle`: canonical real-axis (`S(z) = z`) and unit-circle
  (`S(z) = z⁻¹`) reflection domains, together with explicit holomorphic reflection witnesses.

## References

* Yuji Nakatsukasa, Lloyd N. Trefethen, *Applications of AAA rational approximation*,
  arXiv:2510.16237 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Metric Set Topology
open scoped ComplexConjugate

section RegularAnalyticCurve

/-- A subset `Γ ⊆ ℂ` is a regular analytic curve (or arc) if around every point `z₀ ∈ Γ` there
is a biholomorphic chart `φ` from an open disc `Metric.ball 0 r` onto an open neighbourhood `V` of
`z₀` sending `0` to `z₀` with `deriv φ 0 ≠ 0` and mapping the real diameter
`Metric.ball 0 r ∩ {w : ℂ | w.im = 0}` onto `V ∩ Γ`. -/
def IsRegularAnalyticCurve (Γ : Set ℂ) : Prop :=
  ∀ z₀ ∈ Γ, ∃ (r : ℝ) (V : Set ℂ) (φ : ℂ → ℂ),
    0 < r ∧ IsOpen V ∧ z₀ ∈ V ∧
      DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r) ∧
      φ 0 = z₀ ∧ deriv φ 0 ≠ 0 ∧
      Set.BijOn φ (Metric.ball (0 : ℂ) r) V ∧
      V ∩ Γ = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0})

/-- Unfolded characterization of `IsRegularAnalyticCurve`. -/
theorem isRegularAnalyticCurve_def (Γ : Set ℂ) :
    IsRegularAnalyticCurve Γ ↔
      ∀ z₀ ∈ Γ, ∃ (r : ℝ) (V : Set ℂ) (φ : ℂ → ℂ),
        0 < r ∧ IsOpen V ∧ z₀ ∈ V ∧
          DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r) ∧
          φ 0 = z₀ ∧ deriv φ 0 ≠ 0 ∧
          Set.BijOn φ (Metric.ball (0 : ℂ) r) V ∧
          V ∩ Γ = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0}) :=
  Iff.rfl

private lemma isOpen_image_of_differentiableOn_injOn {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r))
    (hinj : Set.InjOn φ (Metric.ball (0 : ℂ) r)) :
    IsOpen (φ '' Metric.ball (0 : ℂ) r) := by
  rcases (hdiff.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) r).isPreconnected with ⟨w, hw⟩ | hopen
  · have h1 : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have heq : ((r / 2 : ℝ) : ℂ) = 0 :=
      hinj h1 (mem_ball_self hr) ((hw _ h1).trans (hw _ (mem_ball_self hr)).symm)
    exact absurd heq (ofReal_ne_zero.mpr (half_pos hr).ne')
  · exact hopen (Metric.ball (0 : ℂ) r) Subset.rfl isOpen_ball

private lemma injOn_mul_exp_I_ball {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) :
    Set.InjOn (fun w : ℂ ↦ ζ₀ * Complex.exp (Complex.I * w)) (Metric.ball (0 : ℂ) 1) := by
  intro w₁ hw₁ w₂ hw₂ h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hζ₀ h)
  have hnorm : ‖Complex.I * w₁ - Complex.I * w₂‖ < 2 := by
    have h1 : ‖w₁‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw₁
    have h2 : ‖w₂‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw₂
    calc ‖Complex.I * w₁ - Complex.I * w₂‖ = ‖Complex.I * (w₁ - w₂)‖ := by ring_nf
      _ = ‖w₁ - w₂‖ := by simp
      _ ≤ ‖w₁‖ + ‖w₂‖ := norm_sub_le _ _
      _ < 2 := by linarith
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have hk_norm : 2 * Real.pi ≤ ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      nlinarith [Real.two_le_pi]
    have heq : Complex.I * w₁ - Complex.I * w₂ = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hk
    rw [← heq] at hk_norm; linarith [Real.two_le_pi]
  exact mul_left_cancel₀ Complex.I_ne_zero (by rw [hk, hk0, Int.cast_zero, zero_mul, add_zero])

private lemma norm_mul_exp_I_eq_one_iff {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) (w : ℂ) :
    ‖ζ₀ * Complex.exp (Complex.I * w)‖ = 1 ↔ w.im = 0 := by
  rw [norm_mul, hζ₀, one_mul, mul_comm Complex.I w, Complex.norm_exp_mul_I, Real.exp_eq_one_iff,
    neg_eq_zero]

private lemma add_re_mem_Ioo_of_norm_lt {a b t₀ r₂ : ℝ} {w : ℂ}
    (hr₂Ioo : Metric.ball t₀ r₂ ⊆ Set.Ioo a b) (hw : ‖w‖ < r₂) :
    t₀ + w.re ∈ Set.Ioo a b := by
  refine hr₂Ioo ?_
  rw [Real.ball_eq_Ioo, Set.mem_Ioo]
  have hwnorm : |w.re| < r₂ := (Complex.abs_re_le_norm w).trans_lt hw
  rw [abs_lt] at hwnorm
  constructor <;> linarith

/-- The image of an open real interval under an injective holomorphic map with nonvanishing
derivative on an open neighbourhood is a regular analytic curve. -/
theorem isRegularAnalyticCurve_of_real_interval_image {U : Set ℂ} {a b : ℝ} {ψ : ℂ → ℂ}
    (hU : IsOpen U) (hIU : ((↑) : ℝ → ℂ) '' Set.Ioo a b ⊆ U)
    (hψ : DifferentiableOn ℂ ψ U) (hinj : Set.InjOn ψ U)
    (hderiv : ∀ t ∈ Set.Ioo a b, deriv ψ (t : ℂ) ≠ 0) :
    IsRegularAnalyticCurve (ψ '' (((↑) : ℝ → ℂ) '' Set.Ioo a b)) := by
  rintro z₀ ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩
  obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.mp hU (t₀ : ℂ) (hIU ⟨t₀, ht₀, rfl⟩)
  obtain ⟨r₂, hr₂, hr₂Ioo⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let φ : ℂ → ℂ := fun w ↦ ψ ((t₀ : ℂ) + w)
  have hmaps : MapsTo (fun w : ℂ ↦ (t₀ : ℂ) + w) (Metric.ball (0 : ℂ) r) U := fun w hw ↦
    hballU (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
               exact mem_ball_zero_iff.mp (Metric.ball_subset_ball (min_le_left _ _) hw))
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r) :=
    hψ.comp (differentiable_id.const_add (t₀ : ℂ)).differentiableOn hmaps
  have hφ_inj : Set.InjOn φ (Metric.ball (0 : ℂ) r) := fun _ hw₁ _ hw₂ h ↦
    add_left_cancel (hinj (hmaps hw₁) (hmaps hw₂) h)
  refine ⟨r, φ '' Metric.ball (0 : ℂ) r, φ, hr,
    isOpen_image_of_differentiableOn_injOn hr hφ_diff hφ_inj,
    ⟨0, mem_ball_self hr, by simp [φ]⟩, hφ_diff, by simp [φ], ?_, hφ_inj.bijOn_image, ?_⟩
  · have hψat : DifferentiableAt ℂ ψ ((t₀ : ℂ) + 0) := by
      rw [add_zero]; exact hψ.differentiableAt (hU.mem_nhds (hIU ⟨t₀, ht₀, rfl⟩))
    have hid : HasDerivAt (fun w : ℂ ↦ (t₀ : ℂ) + w) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (t₀ : ℂ)
    have hcomp : deriv φ 0 = deriv ψ (t₀ : ℂ) := by
      simpa [φ, Function.comp_def] using (hψat.hasDerivAt.comp 0 hid).deriv
    exact hcomp ▸ hderiv t₀ ht₀
  · ext y; constructor
    · rintro ⟨⟨w, hw, rfl⟩, ⟨_, ⟨t, ht, rfl⟩, hy⟩⟩
      have heq : (t₀ : ℂ) + w = (t : ℂ) := hinj (hmaps hw) (hIU ⟨t, ht, rfl⟩) hy.symm
      exact ⟨w, ⟨hw, by simpa using congrArg Complex.im heq⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwim⟩, rfl⟩
      rw [Set.mem_ofPred_eq] at hwim
      have hwr : ‖w‖ < r₂ := (mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _)
      refine ⟨⟨w, hw, rfl⟩, ⟨(t₀ : ℂ) + w, ⟨t₀ + w.re,
        add_re_mem_Ioo_of_norm_lt hr₂Ioo hwr, by apply Complex.ext <;> simp [hwim]⟩, rfl⟩⟩

/-- The image of an open arc `{Complex.exp (Complex.I * t) | t ∈ Set.Ioo a b}` of the unit
circle under an injective holomorphic map with nonvanishing derivative on an open neighbourhood is
a regular analytic curve. -/
theorem isRegularAnalyticCurve_of_circle_arc_image {U : Set ℂ} {a b : ℝ} {ψ : ℂ → ℂ}
    (hU : IsOpen U)
    (harcU : (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) '' Set.Ioo a b ⊆ U)
    (hψ : DifferentiableOn ℂ ψ U) (hinj : Set.InjOn ψ U)
    (hderiv : ∀ t ∈ Set.Ioo a b, deriv ψ (Complex.exp (Complex.I * (t : ℂ))) ≠ 0) :
    IsRegularAnalyticCurve
      (ψ '' ((fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) '' Set.Ioo a b)) := by
  rintro z₀ ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩
  let γ : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.exp (Complex.I * w)
  have hγ0 : γ 0 = Complex.exp (Complex.I * (t₀ : ℂ)) := by simp [γ]
  have hζ₀_norm : ‖Complex.exp (Complex.I * (t₀ : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal t₀
  have hζ₀_ne : Complex.exp (Complex.I * (t₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp (hU.preimage (by fun_prop : Continuous γ)) 0
    (by simpa [γ] using harcU ⟨t₀, ht₀, rfl⟩)
  obtain ⟨r₂, hr₂, hr₂Ioo⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
  set r := min (min r₁ r₂) 1
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) zero_lt_one
  let φ : ℂ → ℂ := ψ ∘ γ
  have hmaps : MapsTo γ (Metric.ball (0 : ℂ) r) U := fun w hw ↦
    hr₁U (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r) :=
    hψ.comp (fun _ _ ↦ (Differentiable.const_mul (Complex.differentiable_exp.comp
      (differentiable_id.const_mul Complex.I)) _).differentiableAt.differentiableWithinAt) hmaps
  have hφ_inj : Set.InjOn φ (Metric.ball (0 : ℂ) r) := fun _ hw₁ _ hw₂ h ↦
    injOn_mul_exp_I_ball hζ₀_ne (Metric.ball_subset_ball (min_le_right _ _) hw₁)
      (Metric.ball_subset_ball (min_le_right _ _) hw₂) (hinj (hmaps hw₁) (hmaps hw₂) h)
  refine ⟨r, φ '' Metric.ball (0 : ℂ) r, φ, hr,
    isOpen_image_of_differentiableOn_injOn hr hφ_diff hφ_inj,
    ⟨0, mem_ball_self hr, by simp [φ, hγ0]⟩, hφ_diff, by simp [φ, hγ0], ?_,
    hφ_inj.bijOn_image, ?_⟩
  · have hψat : DifferentiableAt ℂ ψ (γ 0) := by
      rw [hγ0]; exact hψ.differentiableAt (hU.mem_nhds (harcU ⟨t₀, ht₀, rfl⟩))
    have hγat : HasDerivAt γ (Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.I) 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
      have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * w)) Complex.I 0 := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp (Complex.I * 0)).comp 0 h1
      simpa [γ] using h2.const_mul (Complex.exp (Complex.I * (t₀ : ℂ)))
    have hderiv_φ : deriv φ 0 =
        deriv ψ (Complex.exp (Complex.I * (t₀ : ℂ))) *
          (Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.I) := by
      simpa [φ, hγ0] using (hψat.hasDerivAt.comp 0 hγat).deriv
    rw [hderiv_φ]
    exact mul_ne_zero (hderiv t₀ ht₀) (mul_ne_zero hζ₀_ne Complex.I_ne_zero)
  · ext y; constructor
    · rintro ⟨⟨w, hw, rfl⟩, ⟨_, ⟨t, ht, rfl⟩, hy⟩⟩
      have hγt : γ w = Complex.exp (Complex.I * (t : ℂ)) :=
        hinj (hmaps hw) (harcU ⟨t, ht, rfl⟩) hy.symm
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      rw [Set.mem_ofPred_eq, ← norm_mul_exp_I_eq_one_iff hζ₀_norm]
      exact (congrArg norm hγt).trans (Complex.norm_exp_I_mul_ofReal t)
    · rintro ⟨w, ⟨hw, hwim⟩, rfl⟩
      rw [Set.mem_ofPred_eq] at hwim
      have hwreal : w = (w.re : ℂ) := Complex.ext rfl (by simp [hwim])
      have hwr : ‖w‖ < r₂ :=
        (mem_ball_zero_iff.mp hw).trans_le ((min_le_left (min r₁ r₂) 1).trans (min_le_right r₁ r₂))
      refine ⟨⟨w, hw, rfl⟩, ⟨Complex.exp (Complex.I * ((t₀ + w.re : ℝ) : ℂ)),
        ⟨t₀ + w.re, add_re_mem_Ioo_of_norm_lt hr₂Ioo hwr, rfl⟩, ?_⟩⟩
      change ψ (Complex.exp (Complex.I * ((t₀ + w.re : ℝ) : ℂ))) = ψ (γ w)
      congr 1; dsimp only [γ]; conv_rhs => rw [hwreal]
      rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The image of the unit circle under an injective holomorphic map with nonvanishing derivative on
an open neighbourhood is a regular analytic curve. -/
theorem isRegularAnalyticCurve_of_circle_image {U : Set ℂ} {ψ : ℂ → ℂ}
    (hU : IsOpen U) (hSU : Metric.sphere (0 : ℂ) 1 ⊆ U)
    (hψ : DifferentiableOn ℂ ψ U) (hinj : Set.InjOn ψ U)
    (hderiv : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, deriv ψ ζ ≠ 0) :
    IsRegularAnalyticCurve (ψ '' Metric.sphere (0 : ℂ) 1) := by
  have hcircle : Metric.sphere (0 : ℂ) 1 =
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) '' Set.Ioo (-Real.pi - 1) (Real.pi + 1) := by
    ext ζ; constructor
    · intro hζ
      rw [mem_sphere_zero_iff_norm] at hζ
      refine ⟨Complex.arg ζ, ⟨by linarith [Complex.neg_pi_lt_arg ζ],
        by linarith [Complex.arg_le_pi ζ]⟩, ?_⟩
      have hmul := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, ofReal_one, one_mul, mul_comm] at hmul; exact hmul
    · rintro ⟨t, _, rfl⟩
      rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_I_mul_ofReal t
  rw [hcircle]
  exact isRegularAnalyticCurve_of_circle_arc_image hU (hcircle ▸ hSU) hψ hinj
    (fun t _ ↦ hderiv _ (by rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_I_mul_ofReal t))

end RegularAnalyticCurve

section ReflectionDomain

/-- A reflection domain `(Ω, Ω_pos, Ω_neg, Γ, S)` consists of an open set `Ω ⊆ ℂ` partitioned
into two disjoint open subsets `Ω_pos`, `Ω_neg` separated by a regular analytic curve `Γ`,
together with a holomorphic Schwarz function `S : ℂ → ℂ` on `Ω` whose antiholomorphic reflection
`z ↦ conj (S z)` fixes `Γ` pointwise, exchanges `Ω_pos` and `Ω_neg`, and is involutive on `Ω`. -/
structure IsReflectionDomain (Ω Ω_pos Ω_neg Γ : Set ℂ) (S : ℂ → ℂ) : Prop where
  /-- The ambient reflection domain `Ω` is open. -/
  isOpen_domain : IsOpen Ω
  /-- The positive side `Ω_pos` is open. -/
  isOpen_pos : IsOpen Ω_pos
  /-- The negative side `Ω_neg` is open. -/
  isOpen_neg : IsOpen Ω_neg
  /-- The separating curve `Γ` is a regular analytic curve. -/
  isRegularAnalyticCurve : IsRegularAnalyticCurve Γ
  /-- The separating curve `Γ` lies in `Ω`. -/
  subset_domain : Γ ⊆ Ω
  /-- The positive side `Ω_pos` lies in `Ω`. -/
  pos_subset : Ω_pos ⊆ Ω
  /-- The negative side `Ω_neg` lies in `Ω`. -/
  neg_subset : Ω_neg ⊆ Ω
  /-- The domain `Ω` is the union of `Ω_pos`, `Γ`, and `Ω_neg`. -/
  union_eq : Ω_pos ∪ Γ ∪ Ω_neg = Ω
  /-- `Ω_pos` and `Ω_neg` are disjoint. -/
  disjoint_pos_neg : Disjoint Ω_pos Ω_neg
  /-- `Ω_pos` and `Γ` are disjoint. -/
  disjoint_pos_curve : Disjoint Ω_pos Γ
  /-- `Ω_neg` and `Γ` are disjoint. -/
  disjoint_neg_curve : Disjoint Ω_neg Γ
  /-- The Schwarz function `S` is holomorphic on `Ω`. -/
  differentiableOn_S : DifferentiableOn ℂ S Ω
  /-- On `Γ`, `S z = conj z`. -/
  S_eq_conj_on_curve : ∀ z ∈ Γ, S z = starRingEnd ℂ z
  /-- The reflection `z ↦ conj (S z)` maps `Ω_pos` onto `Ω_neg`. -/
  reflect_pos_eq_neg : (fun z ↦ starRingEnd ℂ (S z)) '' Ω_pos = Ω_neg
  /-- The reflection `z ↦ conj (S z)` maps `Ω_neg` onto `Ω_pos`. -/
  reflect_neg_eq_pos : (fun z ↦ starRingEnd ℂ (S z)) '' Ω_neg = Ω_pos
  /-- The reflection `z ↦ conj (S z)` is an involution on `Ω`. -/
  reflect_involutive : ∀ z ∈ Ω, starRingEnd ℂ (S (starRingEnd ℂ (S z))) = z

namespace IsReflectionDomain

variable {Ω Ω_pos Ω_neg Γ : Set ℂ} {S : ℂ → ℂ}

/-- On `Γ`, the antiholomorphic reflection `z ↦ conj (S z)` fixes every point. -/
theorem reflect_eq_self_on_curve (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    {z : ℂ} (hz : z ∈ Γ) :
    starRingEnd ℂ (S z) = z := by
  rw [hdom.S_eq_conj_on_curve z hz, starRingEnd_self_apply]

/-- Reflection sends points of `Ω_pos` into `Ω_neg`. -/
theorem reflect_mem_neg (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    {z : ℂ} (hz : z ∈ Ω_pos) :
    starRingEnd ℂ (S z) ∈ Ω_neg := by
  rw [← hdom.reflect_pos_eq_neg]
  exact mem_image_of_mem _ hz

/-- Reflection sends points of `Ω_neg` into `Ω_pos`. -/
theorem reflect_mem_pos (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    {z : ℂ} (hz : z ∈ Ω_neg) :
    starRingEnd ℂ (S z) ∈ Ω_pos := by
  rw [← hdom.reflect_neg_eq_pos]
  exact mem_image_of_mem _ hz

/-- Reflection preserves the ambient domain `Ω`. -/
theorem reflect_mem_domain (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    {z : ℂ} (hz : z ∈ Ω) :
    starRingEnd ℂ (S z) ∈ Ω := by
  rw [← hdom.union_eq] at hz
  rcases hz with (hz | hz) | hz
  · exact hdom.neg_subset (hdom.reflect_mem_neg hz)
  · rw [hdom.reflect_eq_self_on_curve hz]
    exact hdom.subset_domain hz
  · exact hdom.pos_subset (hdom.reflect_mem_pos hz)

/-- Points of `Ω_neg` do not lie in `Ω_pos ∪ Γ`. -/
theorem not_mem_pos_union_curve_of_mem_neg (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    {z : ℂ} (hz : z ∈ Ω_neg) :
    z ∉ Ω_pos ∪ Γ := by
  rintro (hz' | hz')
  · exact hdom.disjoint_pos_neg.notMem_of_mem_left hz' hz
  · exact hdom.disjoint_neg_curve.notMem_of_mem_left hz hz'

end IsReflectionDomain

/-- The Schwarz reflection extension of `f` across `Γ` via the Schwarz function `S`: equal to
`f z` on `Ω_pos ∪ Γ` and `conj (f (conj (S z)))` elsewhere. -/
noncomputable def schwarzFunctionReflection
    (Ω_pos Γ : Set ℂ) (S f : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical exact if z ∈ Ω_pos ∪ Γ then f z else starRingEnd ℂ (f (starRingEnd ℂ (S z)))

/-- The defining piecewise formula for `schwarzFunctionReflection`. -/
theorem schwarzFunctionReflection_def
    (Ω_pos Γ : Set ℂ) (S f : ℂ → ℂ) (z : ℂ) :
    schwarzFunctionReflection Ω_pos Γ S f z = by
      classical exact if z ∈ Ω_pos ∪ Γ then f z else starRingEnd ℂ (f (starRingEnd ℂ (S z))) :=
  rfl

/-- On `Ω_pos ∪ Γ`, `schwarzFunctionReflection` agrees with `f`. -/
@[simp]
theorem schwarzFunctionReflection_of_mem
    (Ω_pos Γ : Set ℂ) (S f : ℂ → ℂ) {z : ℂ} (hz : z ∈ Ω_pos ∪ Γ) :
    schwarzFunctionReflection Ω_pos Γ S f z = f z := by
  classical
  simp [schwarzFunctionReflection, hz]

/-- Outside `Ω_pos ∪ Γ`, `schwarzFunctionReflection` equals `conj (f (conj (S z)))`. -/
@[simp]
theorem schwarzFunctionReflection_of_not_mem
    (Ω_pos Γ : Set ℂ) (S f : ℂ → ℂ) {z : ℂ} (hz : z ∉ Ω_pos ∪ Γ) :
    schwarzFunctionReflection Ω_pos Γ S f z = starRingEnd ℂ (f (starRingEnd ℂ (S z))) := by
  classical
  simp [schwarzFunctionReflection, hz]

/-- On `Ω_pos`, `schwarzFunctionReflection` agrees with `f`. -/
theorem schwarzFunctionReflection_of_mem_pos
    (Ω_pos Γ : Set ℂ) (S f : ℂ → ℂ) {z : ℂ} (hz : z ∈ Ω_pos) :
    schwarzFunctionReflection Ω_pos Γ S f z = f z :=
  schwarzFunctionReflection_of_mem Ω_pos Γ S f (Or.inl hz)

/-- On `Γ`, `schwarzFunctionReflection` agrees with `f`. -/
theorem schwarzFunctionReflection_of_mem_curve
    (Ω_pos Γ : Set ℂ) (S f : ℂ → ℂ) {z : ℂ} (hz : z ∈ Γ) :
    schwarzFunctionReflection Ω_pos Γ S f z = f z :=
  schwarzFunctionReflection_of_mem Ω_pos Γ S f (Or.inr hz)

/-- On `Ω_neg`, `schwarzFunctionReflection` equals `conj (f (conj (S z)))`. -/
theorem schwarzFunctionReflection_of_mem_neg
    {Ω Ω_pos Ω_neg Γ : Set ℂ} {S : ℂ → ℂ} (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ Ω_neg) :
    schwarzFunctionReflection Ω_pos Γ S f z = starRingEnd ℂ (f (starRingEnd ℂ (S z))) :=
  schwarzFunctionReflection_of_not_mem Ω_pos Γ S f
    (hdom.not_mem_pos_union_curve_of_mem_neg hz)

/-- On `Ω_pos ∪ Γ`, `schwarzFunctionReflection` agrees with `f`. -/
theorem eqOn_schwarzFunctionReflection_pos_union_curve
    (Ω_pos Γ : Set ℂ) (S f : ℂ → ℂ) :
    Set.EqOn (schwarzFunctionReflection Ω_pos Γ S f) f (Ω_pos ∪ Γ) :=
  fun _ hz ↦ schwarzFunctionReflection_of_mem Ω_pos Γ S f hz

/-- If `f` is real-valued on `Γ`, then `schwarzFunctionReflection` intertwines the reflection
`z ↦ conj (S z)` with complex conjugation everywhere on `Ω`. -/
theorem schwarzFunctionReflection_reflect
    {Ω Ω_pos Ω_neg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (hreal : ∀ z ∈ Γ, (f z).im = 0) {z : ℂ} (hz : z ∈ Ω) :
    schwarzFunctionReflection Ω_pos Γ S f (starRingEnd ℂ (S z)) =
      starRingEnd ℂ (schwarzFunctionReflection Ω_pos Γ S f z) := by
  rw [← hdom.union_eq] at hz
  rcases hz with (hz | hz) | hz
  · have hneg : starRingEnd ℂ (S z) ∈ Ω_neg := hdom.reflect_mem_neg hz
    rw [schwarzFunctionReflection_of_mem_neg hdom f hneg,
      schwarzFunctionReflection_of_mem_pos Ω_pos Γ S f hz,
      hdom.reflect_involutive z (hdom.pos_subset hz)]
  · have hfix : starRingEnd ℂ (S z) = z := hdom.reflect_eq_self_on_curve hz
    rw [hfix, schwarzFunctionReflection_of_mem_curve Ω_pos Γ S f hz,
      Complex.conj_eq_iff_im.mpr (hreal z hz)]
  · have hpos : starRingEnd ℂ (S z) ∈ Ω_pos := hdom.reflect_mem_pos hz
    rw [schwarzFunctionReflection_of_mem_pos Ω_pos Γ S f hpos,
      schwarzFunctionReflection_of_mem_neg hdom f hz,
      starRingEnd_self_apply]

end ReflectionDomain

section ReflectionPrinciple

private lemma differentiableAt_of_local_reflection_chart
    {Ω Ω_pos Ω_neg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (hf_holo : DifferentiableOn ℂ f Ω_pos)
    (hf_cont : ContinuousOn f (Ω_pos ∪ Γ))
    (hf_real : ∀ z ∈ Γ, (f z).im = 0)
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {φ ψ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) ρ))
    (hψ_diff : DifferentiableAt ℂ ψ z₀)
    (hψ0 : ψ z₀ = 0)
    (hφψ : ∀ᶠ z in 𝓝 z₀, φ (ψ z) = z)
    (hpos_map : φ '' (Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | 0 < w.im}) ⊆ Ω_pos)
    (hcurve_map : φ '' (Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | w.im = 0}) ⊆ Γ)
    (hintertwine : ∀ w ∈ Metric.ball (0 : ℂ) ρ, starRingEnd ℂ (S (φ w)) = φ (starRingEnd ℂ w)) :
    DifferentiableAt ℂ (schwarzFunctionReflection Ω_pos Γ S f) z₀ := by
  have hBallSymm : MapsTo (starRingEnd ℂ) (Metric.ball (0 : ℂ) ρ) (Metric.ball (0 : ℂ) ρ) :=
    fun w hw ↦ by rwa [mem_ball, ← map_zero (starRingEnd ℂ), Complex.dist_conj_conj]
  have hmaps_nonneg : MapsTo φ (Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | 0 ≤ w.im}) (Ω_pos ∪ Γ) := by
    rintro w ⟨hw, hwim⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w.im from hwim) with hzero | hpos
    · exact Or.inr (hcurve_map ⟨w, ⟨hw, hzero.symm⟩, rfl⟩)
    · exact Or.inl (hpos_map ⟨w, ⟨hw, hpos⟩, rfl⟩)
  have hrefl_diff : DifferentiableOn ℂ (TauCeti.schwarzReflection (f ∘ φ))
      (Metric.ball (0 : ℂ) ρ) :=
    TauCeti.differentiableOn_schwarzReflection_of_symmetric Metric.isOpen_ball hBallSymm
      (hf_cont.comp (hφ_diff.continuousOn.mono inter_subset_left) hmaps_nonneg)
      (hf_holo.comp (hφ_diff.mono inter_subset_left) (fun _ hw ↦ hpos_map ⟨_, hw, rfl⟩))
      (fun w hw hwim ↦ hf_real (φ w) (hcurve_map ⟨w, ⟨hw, hwim⟩, rfl⟩))
  have hagree : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      schwarzFunctionReflection Ω_pos Γ S f (φ w) = TauCeti.schwarzReflection (f ∘ φ) w := by
    intro w hw
    rcases lt_trichotomy w.im 0 with hwneg | hwzero | hwpos
    · have hwconj_pos : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) ρ ∩ {u : ℂ | 0 < u.im} :=
        ⟨hBallSymm hw, by
          rw [Set.mem_ofPred_eq, starRingEnd_apply, Complex.star_def, Complex.conj_im]
          exact neg_pos.mpr hwneg⟩
      have hφ_neg : φ w ∈ Ω_neg := by
        have hinv : starRingEnd ℂ (S (φ (starRingEnd ℂ w))) = φ w := by
          rw [hintertwine (starRingEnd ℂ w) (hBallSymm hw), starRingEnd_self_apply]
        rw [← hinv]
        exact hdom.reflect_mem_neg (hpos_map ⟨_, hwconj_pos, rfl⟩)
      rw [TauCeti.schwarzReflection_of_im_neg hwneg,
        schwarzFunctionReflection_of_mem_neg hdom f hφ_neg, hintertwine w hw]; rfl
    · rw [TauCeti.schwarzReflection_of_im_zero hwzero,
        schwarzFunctionReflection_of_mem_curve Ω_pos Γ S f (hcurve_map ⟨w, ⟨hw, hwzero⟩, rfl⟩)]
      rfl
    · rw [TauCeti.schwarzReflection_of_im_nonneg hwpos.le,
        schwarzFunctionReflection_of_mem_pos Ω_pos Γ S f (hpos_map ⟨w, ⟨hw, hwpos⟩, rfl⟩)]; rfl
  have hcomp_diff : DifferentiableAt ℂ (schwarzFunctionReflection Ω_pos Γ S f ∘ φ) 0 :=
    (hrefl_diff.differentiableAt (Metric.ball_mem_nhds 0 hρ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρ) hagree)
  have hFψ_diff : DifferentiableAt ℂ (fun z ↦ (schwarzFunctionReflection Ω_pos Γ S f ∘ φ) (ψ z))
      z₀ := by rw [← hψ0] at hcomp_diff; exact hcomp_diff.comp z₀ hψ_diff
  refine hFψ_diff.congr_of_eventuallyEq (hφψ.mono fun z hz ↦ ?_)
  change schwarzFunctionReflection Ω_pos Γ S f z =
    schwarzFunctionReflection Ω_pos Γ S f (φ (ψ z))
  rw [hz]

private lemma reflect_chart_intertwine
    {Ω Ω_pos Ω_neg Γ : Set ℂ} {S φ ψ : ℂ → ℂ} {ρ : ℝ}
    (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S) (hρ : 0 < ρ)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) ρ))
    (hφ_Ω : ∀ w ∈ Metric.ball (0 : ℂ) ρ, φ w ∈ Ω)
    (hψ_diff : ∀ w ∈ Metric.ball (0 : ℂ) ρ, DifferentiableAt ℂ ψ (starRingEnd ℂ (S (φ w))))
    (hψ_left : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ → ψ (φ (t : ℂ)) = (t : ℂ))
    (hψ_right : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      φ (ψ (starRingEnd ℂ (S (φ w)))) = starRingEnd ℂ (S (φ w)))
    (hφ_curve : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ → φ (t : ℂ) ∈ Γ) :
    ∀ w ∈ Metric.ball (0 : ℂ) ρ, starRingEnd ℂ (S (φ w)) = φ (starRingEnd ℂ w) := by
  let σ : ℂ → ℂ := fun w ↦ starRingEnd ℂ (ψ (starRingEnd ℂ (S (φ w))))
  have hσ_diff : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) ρ) := fun w hw ↦ by
    have hφ_w := hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    have hS_w := hdom.differentiableOn_S.differentiableAt (hdom.isOpen_domain.mem_nhds (hφ_Ω w hw))
    have hconj_w : DifferentiableAt ℂ (starRingEnd ℂ ∘ ψ ∘ starRingEnd ℂ) (S (φ w)) :=
      differentiableAt_conj_conj_iff.mpr (by simpa using hψ_diff w hw)
    exact (hconj_w.comp w (hS_w.comp w hφ_w)).differentiableWithinAt
  have hσ_eq_id : Set.EqOn σ id (Metric.ball (0 : ℂ) ρ) := by
    refine (hσ_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_id (convex_ball (0 : ℂ) ρ).isPreconnected (Metric.mem_ball_self hρ) ?_
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let t : ℝ := min ε ρ / 2
    have ht0 : 0 < t := half_pos (lt_min hε hρ)
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      dsimp only [t]; linarith [min_le_right ε ρ]
    refine ⟨(t : ℂ), hεs ⟨by
      simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      dsimp only [t]; linarith [min_le_left ε ρ], by simp [ht0.ne']⟩, ?_⟩
    simp only [σ, hdom.reflect_eq_self_on_curve (hφ_curve t ht_ball), id]
    rw [hψ_left t ht_ball, Complex.conj_ofReal]
  intro w hw
  have hψ_eq : ψ (starRingEnd ℂ (S (φ w))) = starRingEnd ℂ w := by
    simpa [σ] using congrArg (starRingEnd ℂ) (hσ_eq_id hw)
  have hright := hψ_right w hw; rw [hψ_eq] at hright; exact hright.symm

private lemma differentiableAt_on_curve_of_reflectionDomain
    {Ω Ω_pos Ω_neg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (hf_holo : DifferentiableOn ℂ f Ω_pos)
    (hf_cont : ContinuousOn f (Ω_pos ∪ Γ))
    (hf_real : ∀ z ∈ Γ, (f z).im = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Γ) :
    DifferentiableAt ℂ (schwarzFunctionReflection Ω_pos Γ S f) z₀ := by
  obtain ⟨r, V, φ, hr, hVopen, hz₀V, hφ_diff, hφ0, hφ'0, hφ_bij, hVΓ⟩ :=
    hdom.isRegularAnalyticCurve z₀ hz₀
  have hφ_at : AnalyticAt ℂ φ 0 :=
    (hφ_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr)
  let R : OpenPartialHomeomorph ℂ ℂ :=
    (hφ_at.hasStrictDerivAt : HasStrictDerivAt φ (deriv φ 0) 0).hasStrictFDerivAt_equiv hφ'0
      |>.toOpenPartialHomeomorph φ
  have h0R : (0 : ℂ) ∈ R.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hz₀R : z₀ ∈ R.target := by
    rw [← hφ0]; exact HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target _
  have hR_symm_an : AnalyticAt ℂ R.symm z₀ := by
    have heq : R.symm = (hφ_at.hasStrictDerivAt).localInverse φ (deriv φ 0) 0 hφ'0 := rfl
    rw [heq, ← hφ0]; exact hφ_at.analyticAt_localInverse hφ'0
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.isOpen_iff.mp
    ((isOpen_analyticAt ℂ R.symm).inter (R.open_target.inter (hVopen.inter hdom.isOpen_domain)))
    z₀ ⟨hR_symm_an, hz₀R, hz₀V, hdom.subset_domain hz₀⟩
  have hφ_cont : ContinuousAt φ 0 :=
    hφ_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)
  have hRrefl_cont : ContinuousAt (fun w : ℂ ↦ starRingEnd ℂ (S (φ w))) 0 := by
    have hS_cont : ContinuousAt S (φ 0) := by
      rw [hφ0]; exact hdom.differentiableOn_S.continuousOn.continuousAt
        (hdom.isOpen_domain.mem_nhds (hdom.subset_domain hz₀))
    exact Complex.continuous_conj.continuousAt.comp (hS_cont.comp hφ_cont)
  have hRrefl0 : starRingEnd ℂ (S (φ 0)) = z₀ := by
    rw [hφ0, hdom.reflect_eq_self_on_curve hz₀]
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Metric.ball_mem_nhds 0 hr) <|
      Filter.inter_mem (R.open_source.mem_nhds h0R) <| Filter.inter_mem
        (hφ_cont.preimage_mem_nhds (by rw [hφ0]; exact Metric.ball_mem_nhds z₀ hδ))
        (hRrefl_cont.preimage_mem_nhds (by rw [hRrefl0]; exact Metric.ball_mem_nhds z₀ hδ))
  have hBall_r : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r := fun w hw ↦ (hρ_sub hw).1
  have hφ_diff_ρ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) ρ) := hφ_diff.mono hBall_r
  have hintertwine : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      starRingEnd ℂ (S (φ w)) = φ (starRingEnd ℂ w) :=
    reflect_chart_intertwine hdom hρ hφ_diff_ρ
      (fun w hw ↦ (hδ_prop (hρ_sub hw).2.2.1).2.2.2)
      (fun w hw ↦ (hδ_prop (hρ_sub hw).2.2.2).1.differentiableAt)
      (fun t ht ↦ R.left_inv (hρ_sub ht).2.1)
      (fun w hw ↦ R.right_inv (hδ_prop (hρ_sub hw).2.2.2).2.1)
      (fun t ht ↦ (show φ (t : ℂ) ∈ V ∩ Γ by
        rw [hVΓ]; exact ⟨(t : ℂ), ⟨hBall_r ht, Complex.ofReal_im t⟩, rfl⟩).2)
  let B_pos : Set ℂ := Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | 0 < w.im}
  have hBpos_conn : IsPreconnected B_pos :=
    ((convex_ball (0 : ℂ) ρ).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected
  have hφ_Bpos_sub : φ '' B_pos ⊆ Ω_pos ∪ Ω_neg := by
    rintro _ ⟨w, ⟨hw, hwim⟩, rfl⟩
    have hnotΓ : φ w ∉ Γ := fun hwΓ ↦ by
      have hmem : φ w ∈ V ∩ Γ := ⟨hφ_bij.mapsTo (hBall_r hw), hwΓ⟩
      rw [hVΓ] at hmem
      obtain ⟨u, ⟨hu_r, huim⟩, hu_eq⟩ := hmem
      have huw : u = w := hφ_bij.injOn hu_r (hBall_r hw) hu_eq
      rw [Set.mem_ofPred_eq] at huim hwim; rw [huw] at huim; linarith
    have hφwΩ : φ w ∈ Ω := (hδ_prop (hρ_sub hw).2.2.1).2.2.2
    rw [← hdom.union_eq] at hφwΩ
    rcases hφwΩ with (h | h) | h
    · exact Or.inl h
    · exact absurd h hnotΓ
    · exact Or.inr h
  have hcurve_map : φ '' (Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | w.im = 0}) ⊆ Γ := by
    rintro _ ⟨w, ⟨hw, hwim⟩, rfl⟩
    exact (show φ w ∈ V ∩ Γ by rw [hVΓ]; exact ⟨w, ⟨hBall_r hw, hwim⟩, rfl⟩).2
  have hφψ : ∀ᶠ z in 𝓝 z₀, φ (R.symm z) = z :=
    Filter.eventually_of_mem (R.open_target.mem_nhds hz₀R) fun _ hz ↦ R.right_inv hz
  have hRsymm_diff : DifferentiableAt ℂ R.symm z₀ := hR_symm_an.differentiableAt
  have hRsymm_0 : R.symm z₀ = 0 := by rw [← hφ0]; exact R.left_inv h0R
  rcases (hBpos_conn.image φ (hφ_diff_ρ.continuousOn.mono inter_subset_left)).subset_or_subset
      hdom.isOpen_pos hdom.isOpen_neg hdom.disjoint_pos_neg hφ_Bpos_sub with hpos_case | hneg_case
  · exact differentiableAt_of_local_reflection_chart hdom hf_holo hf_cont hf_real hρ
      hφ_diff_ρ hRsymm_diff hRsymm_0 hφψ hpos_case hcurve_map hintertwine
  · let φ' : ℂ → ℂ := fun w ↦ φ (-w)
    have hBallNeg : MapsTo Neg.neg (Metric.ball (0 : ℂ) ρ) (Metric.ball (0 : ℂ) ρ) :=
      fun w hw ↦ by simpa [mem_ball, dist_zero_right] using hw
    have hpos_case' : φ' '' B_pos ⊆ Ω_pos := by
      rintro _ ⟨w, ⟨hw, hwim⟩, rfl⟩
      have hconj_pos : starRingEnd ℂ (-w) ∈ B_pos := ⟨by simpa [mem_ball, dist_zero_right] using hw,
        by rw [Set.mem_ofPred_eq, starRingEnd_apply, Complex.star_def, Complex.conj_im,
             Complex.neg_im, neg_neg]; exact hwim⟩
      have hinv : starRingEnd ℂ (S (φ (starRingEnd ℂ (-w)))) = φ (-w) := by
        rw [hintertwine (starRingEnd ℂ (-w)) hconj_pos.1, starRingEnd_self_apply]
      change φ (-w) ∈ Ω_pos; rw [← hinv]
      exact hdom.reflect_mem_pos (hneg_case ⟨_, hconj_pos, rfl⟩)
    have hcurve_map' : φ' '' (Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | w.im = 0}) ⊆ Γ := by
      rintro _ ⟨w, ⟨hw, hwim⟩, rfl⟩
      exact hcurve_map ⟨-w, ⟨hBallNeg hw, by
        rw [Set.mem_ofPred_eq] at hwim ⊢; simp [hwim]⟩, rfl⟩
    exact differentiableAt_of_local_reflection_chart hdom hf_holo hf_cont hf_real hρ
      (hφ_diff_ρ.comp differentiable_neg.differentiableOn hBallNeg) hRsymm_diff.neg
      (by simp [hRsymm_0]) (hφψ.mono fun z hz ↦ by simpa [φ'] using hz) hpos_case' hcurve_map'
      (fun w hw ↦ by simpa [φ', map_neg] using hintertwine (-w) (hBallNeg hw))

/-- **Schwarz reflection principle across a regular analytic curve.** On a reflection domain
`(Ω, Ω_pos, Ω_neg, Γ, S)`, if `f` is holomorphic on `Ω_pos`, continuous on `Ω_pos ∪ Γ`, and
real-valued on `Γ`, then `schwarzFunctionReflection Ω_pos Γ S f` is holomorphic on all of `Ω`. -/
theorem differentiableOn_schwarzFunctionReflection
    {Ω Ω_pos Ω_neg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (hf_holo : DifferentiableOn ℂ f Ω_pos)
    (hf_cont : ContinuousOn f (Ω_pos ∪ Γ))
    (hf_real : ∀ z ∈ Γ, (f z).im = 0) :
    DifferentiableOn ℂ (schwarzFunctionReflection Ω_pos Γ S f) Ω := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [← hdom.union_eq] at hz₀
  rcases hz₀ with (hz₀ | hz₀) | hz₀
  · exact (hf_holo.differentiableAt (hdom.isOpen_pos.mem_nhds hz₀)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (hdom.isOpen_pos.mem_nhds hz₀) fun z hz ↦
        schwarzFunctionReflection_of_mem_pos Ω_pos Γ S f hz
  · exact differentiableAt_on_curve_of_reflectionDomain hdom hf_holo hf_cont hf_real hz₀
  · have hS_at := hdom.differentiableOn_S.differentiableAt
      (hdom.isOpen_domain.mem_nhds (hdom.neg_subset hz₀))
    have hf_at := hf_holo.differentiableAt (hdom.isOpen_pos.mem_nhds (hdom.reflect_mem_pos hz₀))
    have hconj_at : DifferentiableAt ℂ (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) (S z₀) :=
      differentiableAt_conj_conj_iff.mpr (by simpa using hf_at)
    exact (hconj_at.comp z₀ hS_at).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (hdom.isOpen_neg.mem_nhds hz₀) fun z hz ↦
        schwarzFunctionReflection_of_mem_neg hdom f hz

/-- On a reflection domain `(Ω, Ω_pos, Ω_neg, Γ, S)`, the Schwarz reflection extension of a
function holomorphic on `Ω_pos`, continuous on `Ω_pos ∪ Γ`, and real-valued on `Γ` is complex
analytic on `Ω`. -/
theorem analyticOnNhd_schwarzFunctionReflection
    {Ω Ω_pos Ω_neg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (hf_holo : DifferentiableOn ℂ f Ω_pos)
    (hf_cont : ContinuousOn f (Ω_pos ∪ Γ))
    (hf_real : ∀ z ∈ Γ, (f z).im = 0) :
    AnalyticOnNhd ℂ (schwarzFunctionReflection Ω_pos Γ S f) Ω :=
  (differentiableOn_schwarzFunctionReflection hdom hf_holo hf_cont hf_real).analyticOnNhd
    hdom.isOpen_domain

/-- **Uniqueness of Schwarz reflection across an analytic curve.** If `Ω` is preconnected and
`Ω_pos` is nonempty, then any holomorphic function `G` on `Ω` agreeing with `f` on `Ω_pos` agrees
with `schwarzFunctionReflection Ω_pos Γ S f` on all of `Ω`. -/
theorem eqOn_schwarzFunctionReflection_of_connected
    {Ω Ω_pos Ω_neg Γ : Set ℂ} {S f G : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (hΩconn : IsPreconnected Ω) (hpos_ne : Ω_pos.Nonempty)
    (hf_holo : DifferentiableOn ℂ f Ω_pos)
    (hf_cont : ContinuousOn f (Ω_pos ∪ Γ))
    (hf_real : ∀ z ∈ Γ, (f z).im = 0)
    (hG : DifferentiableOn ℂ G Ω) (hG_eq : Set.EqOn G f Ω_pos) :
    Set.EqOn G (schwarzFunctionReflection Ω_pos Γ S f) Ω := by
  obtain ⟨z₀, hz₀⟩ := hpos_ne
  refine (hG.analyticOnNhd hdom.isOpen_domain).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_schwarzFunctionReflection hdom hf_holo hf_cont hf_real)
    hΩconn (hdom.pos_subset hz₀) ?_
  have hev : ∀ᶠ z in 𝓝[≠] z₀, G z = schwarzFunctionReflection Ω_pos Γ S f z := by
    filter_upwards [nhdsWithin_le_nhds (hdom.isOpen_pos.mem_nhds hz₀)] with z hz
    rw [hG_eq hz, schwarzFunctionReflection_of_mem_pos Ω_pos Γ S f hz]
  exact hev.frequently

end ReflectionPrinciple

section Benchmarks

/-- **Benchmark 1: the real axis.** Any conjugation-symmetric open set `Ω ⊆ ℂ` forms a reflection
domain across `Ω ∩ {z | z.im = 0}` with Schwarz function `S = id`. -/
theorem isReflectionDomain_realAxis {Ω : Set ℂ}
    (hΩopen : IsOpen Ω) (hΩsymm : Set.MapsTo (starRingEnd ℂ) Ω Ω) :
    IsReflectionDomain Ω (Ω ∩ {z : ℂ | 0 < z.im}) (Ω ∩ {z : ℂ | z.im < 0})
      (Ω ∩ {z : ℂ | z.im = 0}) id where
  isOpen_domain := hΩopen
  isOpen_pos := hΩopen.inter (isOpen_lt continuous_const Complex.continuous_im)
  isOpen_neg := hΩopen.inter (isOpen_lt Complex.continuous_im continuous_const)
  isRegularAnalyticCurve := by
    intro z₀ ⟨hz₀Ω, hz₀im⟩
    obtain ⟨r, hr, hballΩ⟩ := Metric.isOpen_iff.mp hΩopen z₀ hz₀Ω
    let φ : ℂ → ℂ := fun w ↦ z₀ + w
    have hbij : Set.BijOn φ (Metric.ball (0 : ℂ) r) (Metric.ball z₀ r) :=
      ⟨fun w hw ↦ by simpa [φ, Metric.mem_ball, dist_eq_norm] using hw,
       fun _ _ _ _ h ↦ add_left_cancel h,
       fun z hz ↦ ⟨z - z₀, by simpa [Metric.mem_ball, dist_eq_norm] using hz, by simp [φ]⟩⟩
    refine ⟨r, Metric.ball z₀ r, φ, hr, Metric.isOpen_ball, Metric.mem_ball_self hr,
      (differentiable_id.const_add z₀).differentiableOn, by simp [φ], ?_, hbij, ?_⟩
    · have hid : HasDerivAt φ 1 0 := by simpa [φ] using (hasDerivAt_id (0 : ℂ)).const_add z₀
      simp [hid.deriv]
    · ext z; simp only [Set.mem_ofPred_eq] at hz₀im; constructor
      · rintro ⟨hzB, _, hzim⟩
        refine ⟨z - z₀, ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hzB, ?_⟩, by simp [φ]⟩
        simpa [Set.mem_ofPred_eq, Complex.sub_im, hz₀im] using hzim
      · rintro ⟨w, ⟨hwB, hwim⟩, rfl⟩
        have hmem : φ w ∈ Metric.ball z₀ r := hbij.mapsTo hwB
        refine ⟨hmem, hballΩ hmem, ?_⟩
        simp only [Set.mem_ofPred_eq] at hwim ⊢; simp [φ, Complex.add_im, hz₀im, hwim]
  subset_domain := inter_subset_left
  pos_subset := inter_subset_left
  neg_subset := inter_subset_left
  union_eq := by
    ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]; constructor
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl (Or.inr ⟨hz, h⟩)
      · exact Or.inl (Or.inl ⟨hz, h⟩)
  disjoint_pos_neg := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    lt_asymm (show (0 : ℝ) < _ from h₁.2) (show _ < (0 : ℝ) from h₂.2)
  disjoint_pos_curve := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (show (0 : ℝ) < _ from h₁.2).ne' h₂.2
  disjoint_neg_curve := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (show _ < (0 : ℝ) from h₁.2).ne h₂.2
  differentiableOn_S := differentiable_id.differentiableOn
  S_eq_conj_on_curve := fun _ hz ↦ (Complex.conj_eq_iff_im.mpr hz.2).symm
  reflect_pos_eq_neg := TauCeti.image_conj_inter_im_pos_of_symmetric hΩsymm
  reflect_neg_eq_pos := TauCeti.image_conj_inter_im_neg_of_symmetric hΩsymm
  reflect_involutive := fun z _ ↦ starRingEnd_self_apply z

private lemma image_conj_inv_annulus {a b c d : ℝ}
    (h_fwd : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → c < ‖z‖⁻¹ ∧ ‖z‖⁻¹ < d)
    (h_bwd : ∀ w : ℂ, c < ‖w‖ → ‖w‖ < d → a < ‖w‖⁻¹ ∧ ‖w‖⁻¹ < b) :
    (fun z : ℂ ↦ starRingEnd ℂ z⁻¹) '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} =
      {w : ℂ | c < ‖w‖ ∧ ‖w‖ < d} := by
  ext w; simp only [mem_image, mem_ofPred_eq, map_inv₀]; constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩; rw [norm_inv, Complex.norm_conj]; exact h_fwd z hz1 hz2
  · rintro ⟨hw1, hw2⟩
    refine ⟨(starRingEnd ℂ w)⁻¹, ?_, by simp⟩
    rw [norm_inv, Complex.norm_conj]; exact h_bwd w hw1 hw2

/-- **Benchmark 2 (general annulus): the unit circle.** For any `0 < r < 1`, the symmetric
annulus `{z : ℂ | r < ‖z‖ ∧ ‖z‖ < r⁻¹}` forms a reflection domain across `Metric.sphere 0 1`
with Schwarz function `S(z) = z⁻¹`. -/
theorem isReflectionDomain_unitCircle_annulus {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsReflectionDomain
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r⁻¹}
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}
      {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < r⁻¹}
      (Metric.sphere (0 : ℂ) 1)
      Inv.inv where
  isOpen_domain := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  isOpen_pos := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  isOpen_neg := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  isRegularAnalyticCurve := by
    have heq : Metric.sphere (0 : ℂ) 1 = id '' Metric.sphere (0 : ℂ) 1 := by simp
    rw [heq]
    exact isRegularAnalyticCurve_of_circle_image isOpen_univ (subset_univ _)
      differentiable_id.differentiableOn (injOn_id univ) (fun _ _ ↦ by simp)
  subset_domain := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hr1, hz ▸ (one_lt_inv₀ hr0).mpr hr1⟩
  pos_subset := fun _ hz ↦ ⟨hz.1, hz.2.trans ((one_lt_inv₀ hr0).mpr hr1)⟩
  neg_subset := fun _ hz ↦ ⟨hr1.trans hz.1, hz.2⟩
  union_eq := by
    ext z; simp only [mem_union, mem_ofPred_eq, mem_sphere_zero_iff_norm]
    refine ⟨?_, fun ⟨hr, hr'⟩ ↦ ?_⟩
    · rintro ((⟨hr, h1⟩ | h1) | ⟨h1, hr⟩)
      · exact ⟨hr, h1.trans ((one_lt_inv₀ hr0).mpr hr1)⟩
      · exact ⟨h1 ▸ hr1, h1 ▸ (one_lt_inv₀ hr0).mpr hr1⟩
      · exact ⟨hr1.trans h1, hr⟩
    · rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · exact Or.inl (Or.inl ⟨hr, h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h, hr'⟩
  disjoint_pos_neg := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    lt_asymm (show ‖_‖ < 1 from h₁.2) (show 1 < ‖_‖ from h₂.1)
  disjoint_pos_curve := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (show ‖_‖ < 1 from h₁.2).ne (mem_sphere_zero_iff_norm.mp h₂)
  disjoint_neg_curve := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (show 1 < ‖_‖ from h₁.1).ne' (mem_sphere_zero_iff_norm.mp h₂)
  differentiableOn_S := fun _ hz ↦
    (differentiableAt_inv (norm_pos_iff.mp (hr0.trans hz.1))).differentiableWithinAt
  S_eq_conj_on_curve := fun z hz ↦ by
    have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, ofReal_one]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  reflect_pos_eq_neg := image_conj_inv_annulus
    (fun z hz1 hz2 ↦ ⟨(one_lt_inv₀ (hr0.trans hz1)).mpr hz2,
      (inv_lt_inv₀ (hr0.trans hz1) hr0).mpr hz1⟩)
    (fun w hw1 hw2 ↦ ⟨(lt_inv_comm₀ (zero_lt_one.trans hw1) hr0).mp hw2,
      inv_lt_one_of_one_lt₀ hw1⟩)
  reflect_neg_eq_pos := image_conj_inv_annulus
    (fun z hz1 hz2 ↦ ⟨(lt_inv_comm₀ (zero_lt_one.trans hz1) hr0).mp hz2,
      inv_lt_one_of_one_lt₀ hz1⟩)
    (fun w hw1 hw2 ↦ ⟨(one_lt_inv₀ (hr0.trans hw1)).mpr hw2,
      (inv_lt_inv₀ (hr0.trans hw1) hr0).mpr hw1⟩)
  reflect_involutive := fun _ _ ↦ by simp

/-- **Benchmark 2: the unit circle.** On `{z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}`, the unit circle
`Metric.sphere 0 1` defines a reflection domain with Schwarz function `S(z) = z⁻¹`. -/
theorem isReflectionDomain_unitCircle :
    IsReflectionDomain
      {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2}
      {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
      {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}
      (Metric.sphere (0 : ℂ) 1)
      Inv.inv := by
  simpa [show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num] using
    isReflectionDomain_unitCircle_annulus (r := 1 / 2) (by norm_num) (by norm_num)

/-- Non-vacuity witness on the real-axis reflection domain: `f(z) = z ^ 2` extends holomorphically
across the real diameter of the unit disc via `schwarzFunctionReflection`. -/
theorem differentiableOn_schwarzFunctionReflection_realAxis_witness :
    DifferentiableOn ℂ
      (schwarzFunctionReflection
        (Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im})
        (Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | z.im = 0})
        id (fun z : ℂ ↦ z ^ 2))
      (Metric.ball (0 : ℂ) 1) := by
  have hdom := isReflectionDomain_realAxis (Ω := Metric.ball (0 : ℂ) 1) Metric.isOpen_ball
    (fun z hz ↦ by rwa [mem_ball, ← map_zero (starRingEnd ℂ), Complex.dist_conj_conj])
  exact differentiableOn_schwarzFunctionReflection hdom
    (differentiable_id.pow 2).differentiableOn (continuous_id.pow 2).continuousOn
    (fun z hz ↦ by
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz.2)
      rw [hzr]; norm_cast)

/-- Non-vacuity witness on the unit-circle reflection domain: `f(z) = z + z⁻¹` is real-valued on
the unit circle and extends holomorphically across it to the annulus `1 / 2 < ‖z‖ < 2` via
`schwarzFunctionReflection`. -/
theorem differentiableOn_schwarzFunctionReflection_unitCircle_witness :
    DifferentiableOn ℂ
      (schwarzFunctionReflection
        {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
        (Metric.sphere (0 : ℂ) 1)
        Inv.inv (fun z : ℂ ↦ z + z⁻¹))
      {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2} := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z + z⁻¹)
      ({z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1} ∪ Metric.sphere (0 : ℂ) 1) := by
    rintro z (h | h)
    · exact (differentiableAt_id.add
        (differentiableAt_inv (norm_pos_iff.mp (by linarith [h.1])))).differentiableWithinAt
    · rw [mem_sphere_zero_iff_norm] at h
      exact (differentiableAt_id.add
        (differentiableAt_inv (norm_pos_iff.mp (h ▸ zero_lt_one)))).differentiableWithinAt
  refine differentiableOn_schwarzFunctionReflection isReflectionDomain_unitCircle
    (hdiff.mono subset_union_left) hdiff.continuousOn ?_
  intro z hz; rw [isReflectionDomain_unitCircle.S_eq_conj_on_curve z hz]; simp

end Benchmarks

end Complex
