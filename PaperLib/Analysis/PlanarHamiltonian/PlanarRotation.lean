/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Planar Polar Lifts, Circle Degree, and Rotation Number Equivalences

Reusable planar winding theory for continuous and `C¹` curves `γ : ℝ → ℝ × ℝ` avoiding a
point `S : ℝ × ℝ`:

* Normalization onto `Circle`: `ODE.unitCircleOfProd` and periodic loop `ODE.periodCircleLoop`.
* Global continuous polar angle lift `θ : ℝ → ℝ`: `ODE.exists_polarLift`, exact derivative
  `ODE.hasDerivAt_polarLift`, and degree-controlled period shift `ODE.polarLift_add_period_eq`.
* Monotonicity from planar cross product and rotation-number equivalences:
  `ODE.polarLift_strictMono_of_cross_pos`, `ODE.polarLift_strictAnti_of_cross_neg`,
  `ODE.rotation_lt_nat_iff`, `ODE.rotation_eq_nat_iff`, `ODE.rotation_gt_nat_iff`,
  `ODE.rotation_anti_lt_nat_iff`, `ODE.rotation_anti_eq_nat_iff`,
  `ODE.rotation_anti_gt_nat_iff`, and `ODE.circleDegree_eq_of_coord_sign`.

## Main declarations

* `ODE.unitCircleOfProd`, `ODE.unitCircleOfProd_zero`, `ODE.unitCircleOfProd_coe`,
  `ODE.continuousAt_unitCircleOfProd`, `ODE.exp_eq_unitCircleOfProd_iff`, `ODE.periodCircleLoop`,
  `ODE.exists_polarLift`, `ODE.hasDerivAt_polarLift`, `ODE.polarLift_add_period_eq`,
  `ODE.rotation_lt_nat_iff`, `ODE.rotation_eq_nat_iff`, `ODE.rotation_gt_nat_iff`,
  `ODE.rotation_anti_lt_nat_iff`, `ODE.rotation_anti_eq_nat_iff`,
  `ODE.rotation_anti_gt_nat_iff`, `ODE.polarLift_strictMono_of_cross_pos`,
  `ODE.polarLift_strictAnti_of_cross_neg`, `ODE.circleDegree_eq_of_coord_sign`.

## References

* Marina Pireddu, *Chaotic dynamics in the presence of medical malpractice litigation: A
  topological proof via linked twist maps for two evolutionary game theoretic contexts*,
  arXiv:2012.02835 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped unitInterval

namespace ODE

private lemma sq_add_sq_pos_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < p.1 ^ 2 + p.2 ^ 2 := by
  rcases not_and_or.mp (mt (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2) hp) with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)

private lemma norm_toComplex_eq (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_add_mul_I]

/-- Normalization of a nonzero planar vector `p : ℝ × ℝ` onto `Circle` (returning `1` at `0`). -/
noncomputable def unitCircleOfProd (p : ℝ × ℝ) : Circle := by
  classical
  exact if hp : p = 0 then 1 else
    ⟨((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2),
      mem_sphere_zero_iff_norm.mpr (by
        have hpos := sq_add_sq_pos_of_ne_zero hp
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_toComplex_eq, div_self (Real.sqrt_pos.mpr hpos).ne'])⟩

@[simp] theorem unitCircleOfProd_zero : unitCircleOfProd 0 = 1 := by
  classical rw [unitCircleOfProd]; simp

theorem unitCircleOfProd_coe {p : ℝ × ℝ} (hp : p ≠ 0) :
    (unitCircleOfProd p : ℂ) =
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  classical rw [unitCircleOfProd]; simp [hp]

theorem continuousAt_unitCircleOfProd {p : ℝ × ℝ} (hp : p ≠ 0) :
    ContinuousAt unitCircleOfProd p := by
  have hcont_on : ContinuousOn unitCircleOfProd {q : ℝ × ℝ | q ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hnum : Continuous (fun q : {q : ℝ × ℝ // q ≠ 0} ↦
        ((q.val.1 : ℂ) + (q.val.2 : ℂ) * Complex.I) /
          (Real.sqrt (q.val.1 ^ 2 + q.val.2 ^ 2) : ℂ)) :=
      (by fun_prop : Continuous fun q : {q : ℝ × ℝ // q ≠ 0} ↦
          (q.val.1 : ℂ) + (q.val.2 : ℂ) * Complex.I).div
        (Complex.continuous_ofReal.comp
          (((continuous_fst.comp continuous_subtypeVal).pow 2).add
            ((continuous_snd.comp continuous_subtypeVal).pow 2)).sqrt)
        fun q ↦
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero q.property)).ne'
    have hsub : Continuous (fun q : {q : ℝ × ℝ // q ≠ 0} ↦
        (⟨((q.val.1 : ℂ) + (q.val.2 : ℂ) * Complex.I) / Real.sqrt (q.val.1 ^ 2 + q.val.2 ^ 2),
          mem_sphere_zero_iff_norm.mpr (by
            have hpos := sq_add_sq_pos_of_ne_zero q.property
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              norm_toComplex_eq, div_self (Real.sqrt_pos.mpr hpos).ne'])⟩ : Circle)) :=
      hnum.subtype_mk _
    exact hsub.congr fun q ↦ Subtype.ext (unitCircleOfProd_coe q.property).symm
  exact hcont_on.continuousAt (isOpen_ne.mem_nhds hp)

theorem exp_eq_unitCircleOfProd_iff {p : ℝ × ℝ} (hp : p ≠ 0) (θ : ℝ) :
    Circle.exp θ = unitCircleOfProd p ↔
      p.1 = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.cos θ ∧
        p.2 = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.sin θ := by
  have hr : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hp)).ne'
  rw [Circle.ext_iff, unitCircleOfProd_coe hp, Circle.coe_exp, Complex.exp_mul_I, Complex.ext_iff,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Complex.div_ofReal_re, Complex.div_ofReal_im]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, mul_div_cancel₀ _ hr], by rw [h2, mul_div_cancel₀ _ hr]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [eq_div_iff hr, mul_comm, ← h1], by rw [eq_div_iff hr, mul_comm, ← h2]⟩⟩

/-- One-period directional loop `s ↦ unitCircleOfProd (γ (s * τ) - S)` on `Circle`. -/
noncomputable def periodCircleLoop (γ : ℝ → ℝ × ℝ) (S : ℝ × ℝ) (τ : ℝ)
    (hγ : Continuous γ) (hper : Function.Periodic γ τ) (havoid : ∀ t, γ t ≠ S) :
    Path (unitCircleOfProd (γ 0 - S)) (unitCircleOfProd (γ 0 - S)) where
  toFun u := unitCircleOfProd (γ (u * τ) - S)
  continuous_toFun := continuous_iff_continuousAt.mpr fun u ↦
    ContinuousAt.comp (g := unitCircleOfProd)
      (continuousAt_unitCircleOfProd (sub_ne_zero.mpr (havoid _)))
      (Continuous.continuousAt (by fun_prop : Continuous fun v : I ↦ γ (v * τ) - S))
  source' := by simp
  target' := by simpa using congrArg (fun p ↦ unitCircleOfProd (p - S)) (hper 0)

@[simp, grind =] theorem periodCircleLoop_apply (γ : ℝ → ℝ × ℝ) (S : ℝ × ℝ) (τ : ℝ)
    (hγ : Continuous γ) (hper : Function.Periodic γ τ) (havoid : ∀ t, γ t ≠ S) (u : I) :
    periodCircleLoop γ S τ hγ hper havoid u = unitCircleOfProd (γ (u * τ) - S) := rfl

/-- Any continuous planar curve `γ : ℝ → ℝ × ℝ` avoiding `S` admits a global continuous polar angle
lift `θ : ℝ → ℝ`. -/
theorem exists_polarLift {γ : ℝ → ℝ × ℝ} {S : ℝ × ℝ}
    (hγ : Continuous γ) (havoid : ∀ t, γ t ≠ S) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t, (γ t - S).1 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.cos (θ t) ∧
        (γ t - S).2 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.sin (θ t) := by
  let f : C(ℝ, Circle) := ⟨fun t ↦ unitCircleOfProd (γ t - S), continuous_iff_continuousAt.mpr
    fun t ↦ ContinuousAt.comp (g := unitCircleOfProd)
      (continuousAt_unitCircleOfProd (sub_ne_zero.mpr (havoid t)))
      (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ ↦ γ s - S))⟩
  obtain ⟨Θ, ⟨_, hΘ⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.arg (f 0)) (Circle.exp_arg (f 0))
  refine ⟨Θ, Θ.continuous, fun t ↦ ?_⟩
  exact (exp_eq_unitCircleOfProd_iff (sub_ne_zero.mpr (havoid t)) (Θ t)).mp (congrFun hΘ t)

/-- Derivative of a continuous polar angle lift `θ` along a differentiable curve `γ` avoiding `S`:
`θ'(t) = ((γ t - S).1 * (γ' t).2 - (γ t - S).2 * (γ' t).1) / ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2)`.
-/
theorem hasDerivAt_polarLift {γ γ' : ℝ → ℝ × ℝ} {S : ℝ × ℝ} {θ : ℝ → ℝ} {t₀ : ℝ}
    (hγ : HasDerivAt γ (γ' t₀) t₀) (havoid : ∀ t, γ t ≠ S) (hθ_cont : ContinuousAt θ t₀)
    (hlift : ∀ t, (γ t - S).1 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.cos (θ t) ∧
      (γ t - S).2 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.sin (θ t)) :
    HasDerivAt θ (((γ t₀ - S).1 * (γ' t₀).2 - (γ t₀ - S).2 * (γ' t₀).1) /
      ((γ t₀ - S).1 ^ 2 + (γ t₀ - S).2 ^ 2)) t₀ := by
  let p : ℝ → ℝ × ℝ := fun t ↦ γ t - S
  have hr2_pos := sq_add_sq_pos_of_ne_zero (sub_ne_zero.mpr (havoid t₀))
  set r₀ := Real.sqrt ((p t₀).1 ^ 2 + (p t₀).2 ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr2_pos
  let u₁ : ℝ → ℝ := fun t ↦ (p t).1 * Real.cos (θ t₀) + (p t).2 * Real.sin (θ t₀)
  let u₂ : ℝ → ℝ := fun t ↦ -(p t).1 * Real.sin (θ t₀) + (p t).2 * Real.cos (θ t₀)
  have hu₁_eq : ∀ t, u₁ t = Real.sqrt ((p t).1 ^ 2 + (p t).2 ^ 2) * Real.cos (θ t - θ t₀) :=
    fun t ↦ by
      set r := Real.sqrt ((p t).1 ^ 2 + (p t).2 ^ 2)
      obtain ⟨h1, h2⟩ := hlift t
      have h1' : (p t).1 = r * Real.cos (θ t) := h1
      have h2' : (p t).2 = r * Real.sin (θ t) := h2
      dsimp only [u₁]; rw [h1', h2', Real.cos_sub]; ring
  have hu₂_eq : ∀ t, u₂ t = Real.sqrt ((p t).1 ^ 2 + (p t).2 ^ 2) * Real.sin (θ t - θ t₀) :=
    fun t ↦ by
      set r := Real.sqrt ((p t).1 ^ 2 + (p t).2 ^ 2)
      obtain ⟨h1, h2⟩ := hlift t
      have h1' : (p t).1 = r * Real.cos (θ t) := h1
      have h2' : (p t).2 = r * Real.sin (θ t) := h2
      dsimp only [u₂]; rw [h1', h2', Real.sin_sub]; ring
  have hδ : ∀ᶠ t in 𝓝 t₀, θ t - θ t₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    refine (hθ_cont.sub continuousAt_const).eventually (Ioo_mem_nhds ?_ ?_)
    · change θ t₀ - θ t₀ > -(Real.pi / 2); rw [sub_self]; linarith [Real.pi_pos]
    · change θ t₀ - θ t₀ < Real.pi / 2; rw [sub_self]; positivity
  have hev : θ =ᶠ[𝓝 t₀] fun t ↦ θ t₀ + Real.arctan (u₂ t / u₁ t) := by
    filter_upwards [hδ] with t ht
    have hr_pos : 0 < Real.sqrt ((p t).1 ^ 2 + (p t).2 ^ 2) :=
      Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero (sub_ne_zero.mpr (havoid t)))
    rw [hu₂_eq t, hu₁_eq t, mul_div_mul_left _ _ hr_pos.ne', ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan ht.1 ht.2, add_sub_cancel]
  have hp₁ : HasDerivAt (fun t ↦ (p t).1) (γ' t₀).1 t₀ := hγ.fst.sub_const S.1
  have hp₂ : HasDerivAt (fun t ↦ (p t).2) (γ' t₀).2 t₀ := hγ.snd.sub_const S.2
  have hu₁_der : HasDerivAt u₁ ((γ' t₀).1 * Real.cos (θ t₀) + (γ' t₀).2 * Real.sin (θ t₀)) t₀ :=
    (hp₁.mul_const (Real.cos (θ t₀))).add (hp₂.mul_const (Real.sin (θ t₀)))
  have hu₂_der : HasDerivAt u₂ (-(γ' t₀).1 * Real.sin (θ t₀) + (γ' t₀).2 * Real.cos (θ t₀)) t₀ :=
    (hp₁.neg.mul_const (Real.sin (θ t₀))).add (hp₂.mul_const (Real.cos (θ t₀)))
  have hu₁0 : u₁ t₀ = r₀ := by rw [hu₁_eq t₀, sub_self, Real.cos_zero, mul_one]
  have hu₂0 : u₂ t₀ = 0 := by rw [hu₂_eq t₀, sub_self, Real.sin_zero, mul_zero]
  have harctan := ((hu₂_der.div hu₁_der (by rw [hu₁0]; exact hr₀_pos.ne')).arctan).const_add (θ t₀)
  refine (harctan.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.div_apply]
  rw [hu₁0, hu₂0, zero_div, zero_pow two_ne_zero, add_zero, div_one, one_mul, zero_mul, sub_zero]
  obtain ⟨hx₀, hy₀⟩ := hlift t₀
  have hcos_eq : Real.cos (θ t₀) = (p t₀).1 / r₀ := by rw [hx₀, mul_div_cancel_left₀ _ hr₀_pos.ne']
  have hsin_eq : Real.sin (θ t₀) = (p t₀).2 / r₀ := by rw [hy₀, mul_div_cancel_left₀ _ hr₀_pos.ne']
  rw [hcos_eq, hsin_eq]
  have hr₀_sq : r₀ ^ 2 = (p t₀).1 ^ 2 + (p t₀).2 ^ 2 := Real.sq_sqrt hr2_pos.le
  field_simp [hr₀_pos.ne']; rw [← hr₀_sq]; ring

/-- Period shift formula for any continuous polar angle lift `θ` of a `τ`-periodic curve `γ`
avoiding `S`: `θ (t + τ) = θ t + Circle.degree (periodCircleLoop γ S τ ...) * (2 * π)`. -/
theorem polarLift_add_period_eq {γ : ℝ → ℝ × ℝ} {S : ℝ × ℝ} {τ : ℝ} {θ : ℝ → ℝ}
    (hγ : Continuous γ) (hper : Function.Periodic γ τ) (havoid : ∀ t, γ t ≠ S) (hθ : Continuous θ)
    (hlift : ∀ t, (γ t - S).1 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.cos (θ t) ∧
      (γ t - S).2 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.sin (θ t)) (t : ℝ) :
    θ (t + τ) = θ t + Circle.degree (periodCircleLoop γ S τ hγ hper havoid) * (2 * Real.pi) := by
  let loop₀ := periodCircleLoop γ S τ hγ hper havoid
  let loopₜ : Path (unitCircleOfProd (γ t - S)) (unitCircleOfProd (γ t - S)) :=
    { toFun u := unitCircleOfProd (γ (t + u * τ) - S)
      continuous_toFun := continuous_iff_continuousAt.mpr fun u ↦
        ContinuousAt.comp (g := unitCircleOfProd)
          (continuousAt_unitCircleOfProd (sub_ne_zero.mpr (havoid _)))
          (Continuous.continuousAt (by fun_prop : Continuous fun v : I ↦ γ (t + v * τ) - S))
      source' := by simp
      target' := by simpa using congrArg (fun p ↦ unitCircleOfProd (p - S)) (hper t) }
  let H : C(I × I, Circle) :=
    { toFun p := unitCircleOfProd (γ (p.1 * t + p.2 * τ) - S)
      continuous_toFun := continuous_iff_continuousAt.mpr fun p ↦
        ContinuousAt.comp (g := unitCircleOfProd)
          (continuousAt_unitCircleOfProd (sub_ne_zero.mpr (havoid _)))
          (Continuous.continuousAt
            (by fun_prop : Continuous fun q : I × I ↦ γ (q.1 * t + q.2 * τ) - S)) }
  have hdeg : Circle.degree loop₀ = Circle.degree loopₜ :=
    Circle.degree_eq_of_homotopy loop₀ loopₜ H
      (fun u ↦ by simp [H, loop₀]) (fun u ↦ by simp [H, loopₜ]) (fun s ↦ by
        change unitCircleOfProd (γ ((s : ℝ) * t + (0 : ℝ) * τ) - S) =
          unitCircleOfProd (γ ((s : ℝ) * t + (1 : ℝ) * τ) - S)
        simpa [zero_mul, one_mul, add_zero] using
          congrArg (fun p ↦ unitCircleOfProd (p - S)) (hper ((s : ℝ) * t)).symm)
  have hsub := Circle.sub_eq_degree_mul loopₜ (θ := fun u ↦ θ (t + u * τ))
    (hθ.comp (continuous_const.add (continuous_subtypeVal.mul continuous_const)))
    fun u ↦ (exp_eq_unitCircleOfProd_iff (sub_ne_zero.mpr (havoid _)) _).mpr (hlift _)
  simp only [Set.Icc.coe_one, one_mul, Set.Icc.coe_zero, zero_mul, add_zero] at hsub
  rw [← hdeg] at hsub; linarith

private lemma angle_add_nat_mul {θ : ℝ → ℝ} {τ : ℝ}
    (hshift : ∀ t, θ (t + τ) = θ t + 2 * Real.pi) (m : ℕ) :
    θ (m * τ) = θ 0 + m * (2 * Real.pi) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hshift, ih]; ring

/-- Rotation-number strict `< n` equivalence for a strictly increasing angle function `θ`. -/
theorem rotation_lt_nat_iff {θ : ℝ → ℝ} {τ : ℝ} (hmono : StrictMono θ)
    (hshift : ∀ t, θ (t + τ) = θ t + 2 * Real.pi) (t : ℝ) (n : ℕ) :
    (θ t - θ 0) / (2 * Real.pi) < n ↔ t < n * τ := by
  rw [div_lt_iff₀ (by positivity), sub_lt_iff_lt_add', ← angle_add_nat_mul hshift n]
  exact hmono.lt_iff_lt

/-- Rotation-number equality `= n` equivalence for a strictly increasing angle function `θ`. -/
theorem rotation_eq_nat_iff {θ : ℝ → ℝ} {τ : ℝ} (hmono : StrictMono θ)
    (hshift : ∀ t, θ (t + τ) = θ t + 2 * Real.pi) (t : ℝ) (n : ℕ) :
    (θ t - θ 0) / (2 * Real.pi) = n ↔ t = n * τ := by
  rw [div_eq_iff (by positivity : (2 * Real.pi) ≠ 0), sub_eq_iff_eq_add',
    ← angle_add_nat_mul hshift n]
  exact hmono.injective.eq_iff

/-- Rotation-number strict `> n` equivalence for a strictly increasing angle function `θ`. -/
theorem rotation_gt_nat_iff {θ : ℝ → ℝ} {τ : ℝ} (hmono : StrictMono θ)
    (hshift : ∀ t, θ (t + τ) = θ t + 2 * Real.pi) (t : ℝ) (n : ℕ) :
    n < (θ t - θ 0) / (2 * Real.pi) ↔ n * τ < t := by
  rw [lt_div_iff₀ (by positivity), lt_sub_iff_add_lt', ← angle_add_nat_mul hshift n]
  exact hmono.lt_iff_lt

/-- Clockwise rotation-number strict `< n` equivalence for a strictly decreasing angle function `θ`.
-/
theorem rotation_anti_lt_nat_iff {θ : ℝ → ℝ} {τ : ℝ} (hanti : StrictAnti θ)
    (hshift : ∀ t, θ (t + τ) = θ t - 2 * Real.pi) (t : ℝ) (n : ℕ) :
    (θ 0 - θ t) / (2 * Real.pi) < n ↔ t < n * τ := by
  simpa [sub_eq_add_neg, add_comm] using
    rotation_lt_nat_iff (fun _ _ h ↦ neg_lt_neg (hanti h))
      (fun u ↦ by simp [hshift u]; ring) t n

/-- Clockwise rotation-number equality `= n` equivalence for a strictly decreasing angle function
`θ`. -/
theorem rotation_anti_eq_nat_iff {θ : ℝ → ℝ} {τ : ℝ} (hanti : StrictAnti θ)
    (hshift : ∀ t, θ (t + τ) = θ t - 2 * Real.pi) (t : ℝ) (n : ℕ) :
    (θ 0 - θ t) / (2 * Real.pi) = n ↔ t = n * τ := by
  simpa [sub_eq_add_neg, add_comm] using
    rotation_eq_nat_iff (fun _ _ h ↦ neg_lt_neg (hanti h))
      (fun u ↦ by simp [hshift u]; ring) t n

/-- Clockwise rotation-number strict `> n` equivalence for a strictly decreasing angle function `θ`.
-/
theorem rotation_anti_gt_nat_iff {θ : ℝ → ℝ} {τ : ℝ} (hanti : StrictAnti θ)
    (hshift : ∀ t, θ (t + τ) = θ t - 2 * Real.pi) (t : ℝ) (n : ℕ) :
    n < (θ 0 - θ t) / (2 * Real.pi) ↔ n * τ < t := by
  simpa [sub_eq_add_neg, add_comm] using
    rotation_gt_nat_iff (fun _ _ h ↦ neg_lt_neg (hanti h))
      (fun u ↦ by simp [hshift u]; ring) t n

/-- Strict monotonicity of a continuous polar lift `θ` of a `C¹` curve with positive cross product
`(γ t - S).1 * (γ' t).2 - (γ t - S).2 * (γ' t).1 > 0`. -/
theorem polarLift_strictMono_of_cross_pos {γ γ' : ℝ → ℝ × ℝ} {S : ℝ × ℝ} {θ : ℝ → ℝ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (havoid : ∀ t, γ t ≠ S) (hθ : Continuous θ)
    (hlift : ∀ t, (γ t - S).1 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.cos (θ t) ∧
      (γ t - S).2 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.sin (θ t))
    (hcross : ∀ t, 0 < (γ t - S).1 * (γ' t).2 - (γ t - S).2 * (γ' t).1) : StrictMono θ :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_polarLift (hγ t) havoid hθ.continuousAt hlift).deriv]
    exact div_pos (hcross t) (sq_add_sq_pos_of_ne_zero (sub_ne_zero.mpr (havoid t)))

/-- Strict antitonicity of a continuous polar lift `θ` of a `C¹` curve with negative cross product
`(γ t - S).1 * (γ' t).2 - (γ t - S).2 * (γ' t).1 < 0`. -/
theorem polarLift_strictAnti_of_cross_neg {γ γ' : ℝ → ℝ × ℝ} {S : ℝ × ℝ} {θ : ℝ → ℝ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (havoid : ∀ t, γ t ≠ S) (hθ : Continuous θ)
    (hlift : ∀ t, (γ t - S).1 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.cos (θ t) ∧
      (γ t - S).2 = Real.sqrt ((γ t - S).1 ^ 2 + (γ t - S).2 ^ 2) * Real.sin (θ t))
    (hcross : ∀ t, (γ t - S).1 * (γ' t).2 - (γ t - S).2 * (γ' t).1 < 0) : StrictAnti θ :=
  strictAnti_of_deriv_neg fun t ↦ by
    rw [(hasDerivAt_polarLift (hγ t) havoid hθ.continuousAt hlift).deriv]
    exact div_neg_of_neg_of_pos (hcross t) (sq_add_sq_pos_of_ne_zero (sub_ne_zero.mpr (havoid t)))

/-- Straight-line homotopy invariance of `Circle.degree` between two nonvanishing loops in `ℝ × ℝ`
whose corresponding coordinates have nonnegative product everywhere. -/
theorem circleDegree_eq_of_coord_sign {p q : I → ℝ × ℝ}
    (hp_cont : Continuous p) (hq_cont : Continuous q) (hp_per : p 0 = p 1) (hq_per : q 0 = q 1)
    (hp0 : ∀ u, p u ≠ 0) (hq0 : ∀ u, q u ≠ 0)
    (hsign₁ : ∀ u, 0 ≤ (p u).1 * (q u).1)
    (hsign₂ : ∀ u, 0 ≤ (p u).2 * (q u).2) :
    Circle.degree ⟨⟨fun u ↦ unitCircleOfProd (p u), continuous_iff_continuousAt.mpr fun u ↦
        (continuousAt_unitCircleOfProd (hp0 u)).comp hp_cont.continuousAt⟩, rfl,
        by simp [hp_per]⟩ =
      Circle.degree ⟨⟨fun u ↦ unitCircleOfProd (q u), continuous_iff_continuousAt.mpr fun u ↦
        (continuousAt_unitCircleOfProd (hq0 u)).comp hq_cont.continuousAt⟩, rfl,
        by simp [hq_per]⟩ := by
  let L : I × I → ℝ × ℝ := fun s ↦ ((1 - (s.1 : ℝ)) * (p s.2).1 + (s.1 : ℝ) * (q s.2).1,
    (1 - (s.1 : ℝ)) * (p s.2).2 + (s.1 : ℝ) * (q s.2).2)
  have hL0 : ∀ s : I × I, L s ≠ 0 := fun s ↦ by
    rcases eq_or_lt_of_le s.1.property.1 with h0 | hs0
    · intro h; apply hp0 s.2
      exact Prod.ext (by have := congrArg Prod.fst h; simp only [L, ← h0] at this; linarith)
        (by have := congrArg Prod.snd h; simp only [L, ← h0] at this; linarith)
    rcases eq_or_lt_of_le s.1.property.2 with h1 | hs1
    · intro h; apply hq0 s.2
      exact Prod.ext (by have := congrArg Prod.fst h; simp only [L, h1] at this; linarith)
        (by have := congrArg Prod.snd h; simp only [L, h1] at this; linarith)
    have hcoord : ∀ {a b : ℝ}, 0 ≤ a * b →
        (1 - (s.1 : ℝ)) * a + (s.1 : ℝ) * b = 0 → a = 0 := fun {a b} hab hlin ↦ by
      have hsq : (1 - (s.1 : ℝ)) * a ^ 2 + (s.1 : ℝ) * (a * b) = 0 := by linear_combination a * hlin
      have h1s : 0 < 1 - (s.1 : ℝ) := sub_pos.mpr hs1
      have ha2 : a ^ 2 = 0 := by nlinarith [mul_nonneg hs0.le hab, sq_nonneg a]
      exact sq_eq_zero_iff.mp ha2
    intro h
    exact hp0 s.2 (Prod.ext (hcoord (hsign₁ s.2) (congrArg Prod.fst h))
      (hcoord (hsign₂ s.2) (congrArg Prod.snd h)))
  let H : C(I × I, Circle) :=
    { toFun s := unitCircleOfProd (L s)
      continuous_toFun := continuous_iff_continuousAt.mpr fun s ↦
        (continuousAt_unitCircleOfProd (hL0 s)).comp (Continuous.continuousAt (by fun_prop)) }
  exact Circle.degree_eq_of_homotopy _ _ H (fun u ↦ by simp [H, L]) (fun u ↦ by simp [H, L])
    (fun s ↦ by simp [H, L, hp_per, hq_per])

end ODE
