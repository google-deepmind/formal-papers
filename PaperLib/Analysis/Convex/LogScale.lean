/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Log Transformations and Convexity Preservation

This module develops the theory of the log-log transformation
`logLogTransform f s = Real.log (f (Real.exp s))` on positive real domains `S ⊆ Set.Ioi 0`:

1. **Definition, algebraic identities, and domain/monotonicity transport**: `logLogTransform_def`,
   `logLogTransform_apply`, `logLogTransform_log`, evaluation on power laws
   `logLogTransform_const_mul_rpow`, convexity of `Real.log '' S` whenever `S ⊆ Set.Ioi 0` is
   convex (`convex_log_image_of_convex`), and `iff` transport of `AntitoneOn`, `MonotoneOn`,
   `StrictAntiOn`, and `StrictMonoOn` between `f` on `S` and `logLogTransform f` on `Real.log '' S`.
2. **Convexity preservation from log-log to linear coordinates**: if `S ⊆ Set.Ioi 0` is convex,
   `f` is positive and antitone on `S`, and `logLogTransform f` is convex on `Real.log '' S`, then
   `f` is convex on `S` (`convexOn_of_logLogTransform_convexOn_of_antitoneOn`), proved via the
   two-term weighted AM-GM inequality `Real.geom_mean_le_arith_mean2_weighted`. Under
   `StrictAntiOn f S`, strict convexity holds on `S` even when `logLogTransform f` is only
   weakly convex (`strictConvexOn_of_logLogTransform_convexOn_of_strictAntiOn`).
3. **Smooth first- and second-derivative bridges**: `hasDerivAt_logLogTransform` and
   `hasDerivAt_deriv_logLogTransform` express the first and second derivatives of
   `logLogTransform f` at `Real.log x` in terms of `x`, `f x`, `f' x`, and `f''`.
4. **Sharpness and converse counterexamples**:
   * Positive witness: `x ↦ x⁻¹` on `Set.Ioi 0` is both strictly convex linearly and affine
     (hence convex) in log-log coordinates.
   * Converse failure (`not_convexOn_logLogTransform_one_sub_sq`): `x ↦ (1 - x) ^ 2` is strictly
     convex, strictly antitone, and strictly positive on `Set.Ioo 0 1`, yet its log-log transform
     is not convex on `Real.log '' Set.Ioo 0 1`.
   * Affine failure (`not_convexOn_logLogTransform_one_sub`): `x ↦ 1 - x` is convex (affine),
     strictly antitone, and strictly positive on `Set.Ioo 0 1`, yet its log-log transform fails to
     be convex.
   * Antitonicity sharpness (`convexOn_logLogTransform_sqrt`, `not_convexOn_sqrt_Ioi`):
     `Real.sqrt` is positive and log-log convex on `Set.Ioi 0`, yet not convex on `Set.Ioi 0`.

## Main declarations

* Definition & API: `Convex.logLogTransform`, `Convex.logLogTransform_def`,
  `Convex.logLogTransform_apply`, `Convex.logLogTransform_log`,
  `Convex.logLogTransform_const_mul_rpow`, `Convex.convex_log_image_of_convex`,
  `Convex.antitoneOn_logLogTransform_iff`, `Convex.antitoneOn_logLogTransform`,
  `Convex.monotoneOn_logLogTransform_iff`, `Convex.monotoneOn_logLogTransform`,
  `Convex.strictAntiOn_logLogTransform_iff`, `Convex.strictAntiOn_logLogTransform`,
  `Convex.strictMonoOn_logLogTransform_iff`, `Convex.strictMonoOn_logLogTransform`.
* Convexity preservation: `Convex.convexOn_of_logLogTransform_convexOn_of_antitoneOn`,
  `Convex.strictConvexOn_of_logLogTransform_convexOn_of_strictAntiOn`.
* Derivative bridges: `Convex.hasDerivAt_logLogTransform`,
  `Convex.hasDerivAt_deriv_logLogTransform`.
* Witnesses & counterexamples: `Convex.convexOn_logLogTransform_inv`,
  `Convex.strictConvexOn_inv_Ioi`, `Convex.convexOn_inv_Ioi`,
  `Convex.strictConvexOn_one_sub_sq_Ioo`, `Convex.strictAntiOn_one_sub_sq_Ioo`,
  `Convex.not_convexOn_logLogTransform_one_sub_sq`, `Convex.convexOn_one_sub_Ioo`,
  `Convex.strictAntiOn_one_sub_Ioo`, `Convex.not_convexOn_logLogTransform_one_sub`,
  `Convex.convexOn_logLogTransform_sqrt`, `Convex.not_convexOn_sqrt_Ioi`.

## References

* Junaid Akhter, Paul David Fährmann, Konstantin Sonntag, Sebastian Peitz, Daniel Schwietert,
  *Common pitfalls to avoid while using multiobjective optimization in machine learning*,
  arXiv:2405.01480 (2024) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped Topology

namespace Convex

/-! ### 1. Definition, Algebraic API, and Domain / Monotonicity Transport -/

section Basic

/-- The log-log transformation of `f : ℝ → ℝ`, sending `s` to `Real.log (f (Real.exp s))`. -/
@[expose] public noncomputable def logLogTransform (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.log (f (Real.exp s))

/-- Definitional expansion of `logLogTransform` as a function. -/
public theorem logLogTransform_def (f : ℝ → ℝ) :
    logLogTransform f = fun s ↦ Real.log (f (Real.exp s)) :=
  rfl

@[simp, grind =]
public theorem logLogTransform_apply (f : ℝ → ℝ) (s : ℝ) :
    logLogTransform f s = Real.log (f (Real.exp s)) :=
  rfl

/-- Inverting `logLogTransform` at `Real.log x` recovers `f x` whenever `0 < x` and
`0 < f x`. -/
public theorem logLogTransform_log {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hfx : 0 < f x) :
    Real.exp (logLogTransform f (Real.log x)) = f x := by
  rw [logLogTransform_apply, Real.exp_log hx, Real.exp_log hfx]

/-- A power law `x ↦ c * x ^ p` with `0 < c` transforms to the affine function
`s ↦ p * s + Real.log c`. -/
public theorem logLogTransform_const_mul_rpow {c p : ℝ} (hc : 0 < c) (s : ℝ) :
    logLogTransform (fun x ↦ c * x ^ p) s = p * s + Real.log c := by
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hpow : 0 < (Real.exp s) ^ p := Real.rpow_pos_of_pos hexp p
  rw [logLogTransform_apply, Real.log_mul hc.ne' hpow.ne',
    Real.rpow_def_of_pos hexp, Real.log_exp, Real.log_exp]
  ring

/-- The image under `Real.log` of a convex subset `S ⊆ Set.Ioi 0` is convex in `ℝ`. -/
public theorem convex_log_image_of_convex {S : Set ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hS : Convex ℝ S) :
    Convex ℝ (Real.log '' S) := by
  refine convex_iff_forall_pos.mpr ?_
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
  have hx₁_pos : 0 < x₁ := hS_pos hx₁
  have hx₂_pos : 0 < x₂ := hS_pos hx₂
  have hmin_pos : 0 < min x₁ x₂ := lt_min hx₁_pos hx₂_pos
  have hmax_pos : 0 < max x₁ x₂ := lt_max_of_lt_left hx₁_pos
  let u : ℝ := a * Real.log x₁ + b * Real.log x₂
  have hmin_le : Real.log (min x₁ x₂) ≤ u := by
    have h₁ := Real.log_le_log hmin_pos (min_le_left x₁ x₂)
    have h₂ := Real.log_le_log hmin_pos (min_le_right x₁ x₂)
    calc
      Real.log (min x₁ x₂) = a * Real.log (min x₁ x₂) + b * Real.log (min x₁ x₂) := by
        rw [← add_mul, hab, one_mul]
      _ ≤ u := by dsimp [u]; gcongr
  have hle_max : u ≤ Real.log (max x₁ x₂) := by
    have h₁ := Real.log_le_log hx₁_pos (le_max_left x₁ x₂)
    have h₂ := Real.log_le_log hx₂_pos (le_max_right x₁ x₂)
    calc
      u ≤ a * Real.log (max x₁ x₂) + b * Real.log (max x₁ x₂) := by dsimp [u]; gcongr
      _ = Real.log (max x₁ x₂) := by rw [← add_mul, hab, one_mul]
  have hexp_mem : Real.exp u ∈ Icc (min x₁ x₂) (max x₁ x₂) := by
    refine ⟨?_, ?_⟩
    · calc
        min x₁ x₂ = Real.exp (Real.log (min x₁ x₂)) := (Real.exp_log hmin_pos).symm
        _ ≤ Real.exp u := Real.exp_le_exp.mpr hmin_le
    · calc
        Real.exp u ≤ Real.exp (Real.log (max x₁ x₂)) := Real.exp_le_exp.mpr hle_max
        _ = max x₁ x₂ := Real.exp_log hmax_pos
  have hmin_mem : min x₁ x₂ ∈ S := by
    rcases le_total x₁ x₂ with h | h
    · simpa [min_eq_left h] using hx₁
    · simpa [min_eq_right h] using hx₂
  have hmax_mem : max x₁ x₂ ∈ S := by
    rcases le_total x₁ x₂ with h | h
    · simpa [max_eq_right h] using hx₂
    · simpa [max_eq_left h] using hx₁
  refine ⟨Real.exp u, hS.ordConnected.out hmin_mem hmax_mem hexp_mem, ?_⟩
  rw [Real.log_exp]
  simp [u, smul_eq_mul]

/-- For positive `f` on `S ⊆ Set.Ioi 0`, `logLogTransform f` is antitone on `Real.log '' S` if
and only if `f` is antitone on `S`. -/
public theorem antitoneOn_logLogTransform_iff {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x) :
    AntitoneOn (logLogTransform f) (Real.log '' S) ↔ AntitoneOn f S := by
  constructor
  · intro hanti x₁ hx₁ x₂ hx₂ hle
    have hlog_f :=
      hanti ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ (Real.log_le_log (hS_pos hx₁) hle)
    simp only [logLogTransform_apply, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)] at hlog_f
    exact (Real.log_le_log_iff (hf_pos x₂ hx₂) (hf_pos x₁ hx₁)).mp hlog_f
  · rintro hanti _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hle
    have hx_le : x₁ ≤ x₂ := (Real.log_le_log_iff (hS_pos hx₁) (hS_pos hx₂)).mp hle
    simp only [logLogTransform_apply, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)]
    exact Real.log_le_log (hf_pos x₂ hx₂) (hanti hx₁ hx₂ hx_le)

/-- Transport `AntitoneOn f S` to `AntitoneOn (logLogTransform f) (Real.log '' S)` when
`S ⊆ Set.Ioi 0` and `f` is positive on `S`. -/
public theorem antitoneOn_logLogTransform {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x) (hf : AntitoneOn f S) :
    AntitoneOn (logLogTransform f) (Real.log '' S) :=
  (antitoneOn_logLogTransform_iff hS_pos hf_pos).mpr hf

/-- For positive `f` on `S ⊆ Set.Ioi 0`, `logLogTransform f` is monotone on `Real.log '' S` if
and only if `f` is monotone on `S`. -/
public theorem monotoneOn_logLogTransform_iff {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x) :
    MonotoneOn (logLogTransform f) (Real.log '' S) ↔ MonotoneOn f S := by
  constructor
  · intro hmono x₁ hx₁ x₂ hx₂ hle
    have hlog_f :=
      hmono ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ (Real.log_le_log (hS_pos hx₁) hle)
    simp only [logLogTransform_apply, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)] at hlog_f
    exact (Real.log_le_log_iff (hf_pos x₁ hx₁) (hf_pos x₂ hx₂)).mp hlog_f
  · rintro hmono _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hle
    have hx_le : x₁ ≤ x₂ := (Real.log_le_log_iff (hS_pos hx₁) (hS_pos hx₂)).mp hle
    simp only [logLogTransform_apply, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)]
    exact Real.log_le_log (hf_pos x₁ hx₁) (hmono hx₁ hx₂ hx_le)

/-- Transport `MonotoneOn f S` to `MonotoneOn (logLogTransform f) (Real.log '' S)` when
`S ⊆ Set.Ioi 0` and `f` is positive on `S`. -/
public theorem monotoneOn_logLogTransform {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x) (hf : MonotoneOn f S) :
    MonotoneOn (logLogTransform f) (Real.log '' S) :=
  (monotoneOn_logLogTransform_iff hS_pos hf_pos).mpr hf

/-- For positive `f` on `S ⊆ Set.Ioi 0`, `logLogTransform f` is strictly antitone on
`Real.log '' S` if and only if `f` is strictly antitone on `S`. -/
public theorem strictAntiOn_logLogTransform_iff {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x) :
    StrictAntiOn (logLogTransform f) (Real.log '' S) ↔ StrictAntiOn f S := by
  constructor
  · intro hanti x₁ hx₁ x₂ hx₂ hlt
    have hlog_f :=
      hanti ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ (Real.log_lt_log (hS_pos hx₁) hlt)
    simp only [logLogTransform_apply, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)] at hlog_f
    exact (Real.log_lt_log_iff (hf_pos x₂ hx₂) (hf_pos x₁ hx₁)).mp hlog_f
  · rintro hanti _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
    have hx_lt : x₁ < x₂ := (Real.log_lt_log_iff (hS_pos hx₁) (hS_pos hx₂)).mp hlt
    simp only [logLogTransform_apply, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)]
    exact Real.log_lt_log (hf_pos x₂ hx₂) (hanti hx₁ hx₂ hx_lt)

/-- Transport `StrictAntiOn f S` to `StrictAntiOn (logLogTransform f) (Real.log '' S)` when
`S ⊆ Set.Ioi 0` and `f` is positive on `S`. -/
public theorem strictAntiOn_logLogTransform {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x) (hf : StrictAntiOn f S) :
    StrictAntiOn (logLogTransform f) (Real.log '' S) :=
  (strictAntiOn_logLogTransform_iff hS_pos hf_pos).mpr hf

/-- For positive `f` on `S ⊆ Set.Ioi 0`, `logLogTransform f` is strictly monotone on
`Real.log '' S` if and only if `f` is strictly monotone on `S`. -/
public theorem strictMonoOn_logLogTransform_iff {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x) :
    StrictMonoOn (logLogTransform f) (Real.log '' S) ↔ StrictMonoOn f S := by
  constructor
  · intro hmono x₁ hx₁ x₂ hx₂ hlt
    have hlog_f :=
      hmono ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ (Real.log_lt_log (hS_pos hx₁) hlt)
    simp only [logLogTransform_apply, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)] at hlog_f
    exact (Real.log_lt_log_iff (hf_pos x₁ hx₁) (hf_pos x₂ hx₂)).mp hlog_f
  · rintro hmono _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
    have hx_lt : x₁ < x₂ := (Real.log_lt_log_iff (hS_pos hx₁) (hS_pos hx₂)).mp hlt
    simp only [logLogTransform_apply, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)]
    exact Real.log_lt_log (hf_pos x₁ hx₁) (hmono hx₁ hx₂ hx_lt)

/-- Transport `StrictMonoOn f S` to `StrictMonoOn (logLogTransform f) (Real.log '' S)` when
`S ⊆ Set.Ioi 0` and `f` is positive on `S`. -/
public theorem strictMonoOn_logLogTransform {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x) (hf : StrictMonoOn f S) :
    StrictMonoOn (logLogTransform f) (Real.log '' S) :=
  (strictMonoOn_logLogTransform_iff hS_pos hf_pos).mpr hf

end Basic

/-! ### 2. Convexity Preservation from Log-Log to Linear Coordinates -/

section Preservation

private lemma exp_weighted_log_eq_rpow_mul {x₁ x₂ a b : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    Real.exp (a * Real.log x₁ + b * Real.log x₂) = x₁ ^ a * x₂ ^ b := by
  rw [Real.exp_add, Real.rpow_def_of_pos hx₁, Real.rpow_def_of_pos hx₂, mul_comm a, mul_comm b]

private lemma exp_weighted_log_mem {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hconv : ConvexOn ℝ (Real.log '' S) (logLogTransform f))
    {x₁ x₂ a b : ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.exp (a * Real.log x₁ + b * Real.log x₂) ∈ S := by
  have hu_mem : a • Real.log x₁ + b • Real.log x₂ ∈ Real.log '' S :=
    hconv.1 ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ha hb hab
  rcases hu_mem with ⟨z, hz, hzu⟩
  rw [smul_eq_mul, smul_eq_mul] at hzu
  rwa [← hzu, Real.exp_log (hS_pos hz)]

private lemma logLog_ineq_step {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ S, 0 < f x)
    (hconv : ConvexOn ℝ (Real.log '' S) (logLogTransform f))
    {x₁ x₂ a b : ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hz : Real.exp (a * Real.log x₁ + b * Real.log x₂) ∈ S) :
    f (Real.exp (a * Real.log x₁ + b * Real.log x₂)) ≤ a * f x₁ + b * f x₂ := by
  have hlog_le :
      logLogTransform f (a • Real.log x₁ + b • Real.log x₂) ≤
        a • logLogTransform f (Real.log x₁) + b • logLogTransform f (Real.log x₂) :=
    hconv.2 ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ha hb hab
  have hfx₁ : 0 < f x₁ := hf_pos x₁ hx₁
  have hfx₂ : 0 < f x₂ := hf_pos x₂ hx₂
  have hfz : 0 < f (Real.exp (a * Real.log x₁ + b * Real.log x₂)) := hf_pos _ hz
  have hlog_le' :
      Real.log (f (Real.exp (a * Real.log x₁ + b * Real.log x₂))) ≤
        a * Real.log (f x₁) + b * Real.log (f x₂) := by
    simpa [logLogTransform_apply, smul_eq_mul, Real.exp_log (hS_pos hx₁),
      Real.exp_log (hS_pos hx₂)] using hlog_le
  calc
    f (Real.exp (a * Real.log x₁ + b * Real.log x₂))
      = Real.exp (Real.log (f (Real.exp (a * Real.log x₁ + b * Real.log x₂)))) :=
        (Real.exp_log hfz).symm
    _ ≤ Real.exp (a * Real.log (f x₁) + b * Real.log (f x₂)) := Real.exp_le_exp.mpr hlog_le'
    _ = f x₁ ^ a * f x₂ ^ b := exp_weighted_log_eq_rpow_mul hfx₁ hfx₂
    _ ≤ a * f x₁ + b * f x₂ :=
        Real.geom_mean_le_arith_mean2_weighted ha hb hfx₁.le hfx₂.le hab

/-- If `S ⊆ Set.Ioi 0` is convex, `f` is positive and antitone on `S`, and `logLogTransform f` is
convex on `Real.log '' S`, then `f` is convex on `S`. -/
public theorem convexOn_of_logLogTransform_convexOn_of_antitoneOn {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hS : Convex ℝ S) (hf_anti : AntitoneOn f S)
    (hf_pos : ∀ x ∈ S, 0 < f x) (hconv : ConvexOn ℝ (Real.log '' S) (logLogTransform f)) :
    ConvexOn ℝ S f := by
  refine ⟨hS, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hx₁_pos : 0 < x₁ := hS_pos hx₁
  have hx₂_pos : 0 < x₂ := hS_pos hx₂
  have hz_mem : Real.exp (a * Real.log x₁ + b * Real.log x₂) ∈ S :=
    exp_weighted_log_mem hS_pos hconv hx₁ hx₂ ha hb hab
  have hcomb_mem : a • x₁ + b • x₂ ∈ S := hS hx₁ hx₂ ha hb hab
  have hgeom_le : Real.exp (a * Real.log x₁ + b * Real.log x₂) ≤ a • x₁ + b • x₂ := by
    rw [exp_weighted_log_eq_rpow_mul hx₁_pos hx₂_pos, smul_eq_mul, smul_eq_mul]
    exact Real.geom_mean_le_arith_mean2_weighted ha hb hx₁_pos.le hx₂_pos.le hab
  have hf_le :
      f (a • x₁ + b • x₂) ≤ f (Real.exp (a * Real.log x₁ + b * Real.log x₂)) :=
    hf_anti hz_mem hcomb_mem hgeom_le
  exact hf_le.trans (by
    simpa [smul_eq_mul] using
      logLog_ineq_step hS_pos hf_pos hconv hx₁ hx₂ ha hb hab hz_mem)

/-- If `S ⊆ Set.Ioi 0` is convex, `f` is positive and strictly antitone on `S`, and
`logLogTransform f` is convex on `Real.log '' S`, then `f` is strictly convex on `S`. -/
public theorem strictConvexOn_of_logLogTransform_convexOn_of_strictAntiOn
    {S : Set ℝ} {f : ℝ → ℝ}
    (hS_pos : S ⊆ Set.Ioi 0) (hS : Convex ℝ S) (hf_anti : StrictAntiOn f S)
    (hf_pos : ∀ x ∈ S, 0 < f x) (hconv : ConvexOn ℝ (Real.log '' S) (logLogTransform f)) :
    StrictConvexOn ℝ S f := by
  refine ⟨hS, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  have hx₁_pos : 0 < x₁ := hS_pos hx₁
  have hx₂_pos : 0 < x₂ := hS_pos hx₂
  have hz_mem : Real.exp (a * Real.log x₁ + b * Real.log x₂) ∈ S :=
    exp_weighted_log_mem hS_pos hconv hx₁ hx₂ ha.le hb.le hab
  have hcomb_mem : a • x₁ + b • x₂ ∈ S := hS hx₁ hx₂ ha.le hb.le hab
  have hgeom_le : Real.exp (a * Real.log x₁ + b * Real.log x₂) ≤ a • x₁ + b • x₂ := by
    rw [exp_weighted_log_eq_rpow_mul hx₁_pos hx₂_pos, smul_eq_mul, smul_eq_mul]
    exact Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx₁_pos.le hx₂_pos.le hab
  have hgeom_ne : Real.exp (a * Real.log x₁ + b * Real.log x₂) ≠ a • x₁ + b • x₂ := by
    rw [exp_weighted_log_eq_rpow_mul hx₁_pos hx₂_pos, smul_eq_mul, smul_eq_mul]
    exact mt (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos
      ha hb hx₁_pos.le hx₂_pos.le hab).mp hne
  have hf_lt : f (a • x₁ + b • x₂) < f (Real.exp (a * Real.log x₁ + b * Real.log x₂)) :=
    hf_anti hz_mem hcomb_mem (lt_of_le_of_ne hgeom_le hgeom_ne)
  exact hf_lt.trans_le (by
    simpa [smul_eq_mul] using
      logLog_ineq_step hS_pos hf_pos hconv hx₁ hx₂ ha.le hb.le hab hz_mem)

end Preservation

/-! ### 3. Smooth First- and Second-Derivative Bridges -/

section Derivatives

/-- First derivative of `logLogTransform f` at `Real.log x` for `0 < x` and `0 < f x`:
`(logLogTransform f)'(log x) = x * f' / f x`. -/
public theorem hasDerivAt_logLogTransform {f : ℝ → ℝ} {f' x : ℝ}
    (hx : 0 < x) (hfx : 0 < f x) (hf : HasDerivAt f f' x) :
    HasDerivAt (logLogTransform f) (x * f' / f x) (Real.log x) := by
  have hexp : HasDerivAt Real.exp x (Real.log x) := by
    simpa [Real.exp_log hx] using Real.hasDerivAt_exp (Real.log x)
  have hf_comp : HasDerivAt (fun s ↦ f (Real.exp s)) (f' * x) (Real.log x) := by
    have hf_exp : HasDerivAt f f' (Real.exp (Real.log x)) := by
      simpa [Real.exp_log hx] using hf
    exact hf_exp.comp (Real.log x) hexp
  have hlog :
      HasDerivAt (fun s ↦ Real.log (f (Real.exp s))) (f' * x / f (Real.exp (Real.log x)))
        (Real.log x) :=
    hf_comp.log (by simpa [Real.exp_log hx] using hfx.ne')
  simpa [logLogTransform_def, Real.exp_log hx, mul_comm f' x] using hlog

/-- Second derivative of `logLogTransform f` at `Real.log x` for `0 < x` and `0 < f x` when `f`
is differentiable near `x` with derivative `f'` and `f'` has derivative `f''` at `x`:
`(logLogTransform f)''(log x) = (x * f x * f' x + x ^ 2 * (f x * f'' - f' x ^ 2)) / f x ^ 2`. -/
public theorem hasDerivAt_deriv_logLogTransform {f f' : ℝ → ℝ} {f'' x : ℝ}
    (hx : 0 < x) (hfx : 0 < f x)
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x) :
    HasDerivAt (deriv (logLogTransform f))
      ((x * f x * f' x + x ^ 2 * (f x * f'' - f' x ^ 2)) / f x ^ 2) (Real.log x) := by
  have hf_at : HasDerivAt f (f' x) x := hf.self_of_nhds
  have hf_pos_nhds : ∀ᶠ y in 𝓝 x, 0 < f y :=
    hf_at.continuousAt.eventually (Ioi_mem_nhds hfx)
  have hexp_tendsto : Tendsto Real.exp (𝓝 (Real.log x)) (𝓝 x) := by
    have h := (Real.continuous_exp.continuousAt (x := Real.log x)).tendsto
    rwa [Real.exp_log hx] at h
  have hderiv_eq :
      deriv (logLogTransform f) =ᶠ[𝓝 (Real.log x)]
        fun s ↦ Real.exp s * f' (Real.exp s) / f (Real.exp s) := by
    filter_upwards [hexp_tendsto.eventually hf, hexp_tendsto.eventually hf_pos_nhds] with s hfs hpos
    have hderiv_s := hasDerivAt_logLogTransform (Real.exp_pos s) hpos hfs
    simpa [Real.log_exp] using hderiv_s.deriv
  have hu_num : HasDerivAt (fun y ↦ y * f' y) (1 * f' x + x * f'') x :=
    (hasDerivAt_id x).mul hf'
  have hu :
      HasDerivAt (fun y ↦ y * f' y / f y)
        (((1 * f' x + x * f'') * f x - x * f' x * f' x) / f x ^ 2) x :=
    hu_num.div hf_at hfx.ne'
  have hexp_at : HasDerivAt Real.exp x (Real.log x) := by
    simpa [Real.exp_log hx] using Real.hasDerivAt_exp (Real.log x)
  have hu_comp :
      HasDerivAt (fun s ↦ Real.exp s * f' (Real.exp s) / f (Real.exp s))
        ((((1 * f' x + x * f'') * f x - x * f' x * f' x) / f x ^ 2) * x) (Real.log x) := by
    have hu_exp :
        HasDerivAt (fun y ↦ y * f' y / f y)
          (((1 * f' x + x * f'') * f x - x * f' x * f' x) / f x ^ 2) (Real.exp (Real.log x)) := by
      simpa [Real.exp_log hx] using hu
    exact hu_exp.comp (Real.log x) hexp_at
  have hres := hu_comp.congr_of_eventuallyEq hderiv_eq
  convert hres using 1
  ring

end Derivatives

/-! ### 4. Sharpness and Converse Counterexamples -/

section Witnesses

/-- On `Real.log '' Set.Ioi 0`, the log-log transform of `x ↦ x⁻¹` is `s ↦ -s`, hence
convex. -/
public theorem convexOn_logLogTransform_inv :
    ConvexOn ℝ (Real.log '' Set.Ioi (0 : ℝ)) (logLogTransform fun x ↦ x⁻¹) := by
  have hconv : ConvexOn ℝ (Real.log '' Set.Ioi (0 : ℝ)) (fun s : ℝ ↦ -s) := by
    refine ⟨convex_log_image_of_convex Subset.rfl (convex_Ioi 0), fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  refine hconv.congr fun s _ ↦ ?_
  simp [logLogTransform_apply, Real.log_inv, Real.log_exp]

/-- Positive witness: `x ↦ x⁻¹` is strictly convex on `Set.Ioi 0`, deduced directly from
log-log convexity and strict antitonicity. -/
public theorem strictConvexOn_inv_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ x⁻¹) := by
  refine strictConvexOn_of_logLogTransform_convexOn_of_strictAntiOn
    Subset.rfl (convex_Ioi 0) ?_ (fun x hx ↦ inv_pos.mpr hx) convexOn_logLogTransform_inv
  intro x hx y _ hxy
  exact inv_strictAnti₀ hx hxy

/-- Positive witness: `x ↦ x⁻¹` is convex on `Set.Ioi 0` alongside its log-log transform. -/
public theorem convexOn_inv_Ioi :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ x⁻¹) :=
  strictConvexOn_inv_Ioi.convexOn

/-- The quadratic `x ↦ (1 - x) ^ 2` is strictly convex on `Set.Ioo 0 1`. -/
public theorem strictConvexOn_one_sub_sq_Ioo :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun x ↦ (1 - x) ^ 2) := by
  refine ⟨convex_Ioo 0 1, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hdiff : 0 < a * (1 - a) * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  simp only [smul_eq_mul]
  linarith [show a * (1 - x) ^ 2 + (1 - a) * (1 - y) ^ 2 - (1 - (a * x + (1 - a) * y)) ^ 2 =
    a * (1 - a) * (x - y) ^ 2 by ring]

/-- The quadratic `x ↦ (1 - x) ^ 2` is strictly antitone on `Set.Ioo 0 1`. -/
public theorem strictAntiOn_one_sub_sq_Ioo :
    StrictAntiOn (fun x : ℝ ↦ (1 - x) ^ 2) (Set.Ioo 0 1) := by
  intro x _ y hy hxy
  have h1 : 0 < 1 - y := sub_pos.mpr hy.2
  have h2 : 1 - y < 1 - x := sub_lt_sub_left hxy 1
  nlinarith

/-- Converse failure: `x ↦ (1 - x) ^ 2` is strictly convex, strictly antitone, and strictly
positive on `Set.Ioo 0 1`, yet its log-log transform is not convex on
`Real.log '' Set.Ioo 0 1`. -/
public theorem not_convexOn_logLogTransform_one_sub_sq :
    ¬ ConvexOn ℝ (Real.log '' Set.Ioo (0 : ℝ) 1) (logLogTransform fun x ↦ (1 - x) ^ 2) := by
  intro hconv
  have hx₁ : (1 / 9 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hx₂ : (4 / 9 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hineq := hconv.2 ⟨1 / 9, hx₁, rfl⟩ ⟨4 / 9, hx₂, rfl⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • Real.log (1 / 9 : ℝ) + (1 / 2 : ℝ) • Real.log (4 / 9 : ℝ) =
      Real.log (2 / 9 : ℝ) := by
    have hsum : Real.log (1 / 9 : ℝ) + Real.log (4 / 9 : ℝ) = 2 * Real.log (2 / 9 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      have hsq : (1 / 9 : ℝ) * (4 / 9) = (2 / 9) ^ 2 := by norm_num
      rw [hsq, Real.log_pow]
      ring
    simp only [smul_eq_mul]
    linarith
  rw [hmid] at hineq
  simp only [logLogTransform_apply, smul_eq_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 9),
    Real.exp_log (by norm_num : (0 : ℝ) < 4 / 9),
    Real.exp_log (by norm_num : (0 : ℝ) < 2 / 9)] at hineq
  have hrhs :
      (1 / 2 : ℝ) * Real.log ((1 - (1 / 9 : ℝ)) ^ 2) +
          (1 / 2 : ℝ) * Real.log ((1 - (4 / 9 : ℝ)) ^ 2) =
        Real.log (40 / 81 : ℝ) := by
    have h1 : (1 - (1 / 9 : ℝ)) ^ 2 = (8 / 9 : ℝ) ^ 2 := by norm_num
    have h2 : (1 - (4 / 9 : ℝ)) ^ 2 = (5 / 9 : ℝ) ^ 2 := by norm_num
    rw [h1, h2, Real.log_pow, Real.log_pow]
    have hprod : Real.log (8 / 9 : ℝ) + Real.log (5 / 9 : ℝ) = Real.log (40 / 81 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlhs : Real.log ((1 - (2 / 9 : ℝ)) ^ 2) = Real.log (49 / 81 : ℝ) := by norm_num
  rw [hlhs, hrhs] at hineq
  have hlt : Real.log (40 / 81 : ℝ) < Real.log (49 / 81 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- The affine map `x ↦ 1 - x` is convex on `Set.Ioo 0 1`. -/
public theorem convexOn_one_sub_Ioo :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun x ↦ 1 - x) := by
  refine ⟨convex_Ioo 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  linarith

/-- The affine map `x ↦ 1 - x` is strictly antitone on `Set.Ioo 0 1`. -/
public theorem strictAntiOn_one_sub_Ioo :
    StrictAntiOn (fun x : ℝ ↦ 1 - x) (Set.Ioo 0 1) :=
  fun _ _ _ _ hxy ↦ sub_lt_sub_left hxy 1

/-- Affine failure: `x ↦ 1 - x` is convex (affine), strictly antitone, and strictly positive on
`Set.Ioo 0 1`, yet its log-log transform is not convex on `Real.log '' Set.Ioo 0 1`. -/
public theorem not_convexOn_logLogTransform_one_sub :
    ¬ ConvexOn ℝ (Real.log '' Set.Ioo (0 : ℝ) 1) (logLogTransform fun x ↦ 1 - x) := by
  intro hconv
  refine not_convexOn_logLogTransform_one_sub_sq ?_
  refine (hconv.smul (by norm_num : (0 : ℝ) ≤ 2)).congr ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [smul_eq_mul, logLogTransform_apply, Real.exp_log hx.1]
  rw [Real.log_pow]
  norm_num

/-- The log-log transform of `Real.sqrt` is `s ↦ (1 / 2 : ℝ) * s`, hence convex on
`Real.log '' Set.Ioi 0`. -/
public theorem convexOn_logLogTransform_sqrt :
    ConvexOn ℝ (Real.log '' Set.Ioi (0 : ℝ)) (logLogTransform Real.sqrt) := by
  have hconv :
      ConvexOn ℝ (Real.log '' Set.Ioi (0 : ℝ)) (fun s : ℝ ↦ (1 / 2 : ℝ) * s) := by
    refine ⟨convex_log_image_of_convex Subset.rfl (convex_Ioi 0), fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  refine hconv.congr fun s _ ↦ ?_
  rw [logLogTransform_apply, Real.sqrt_eq_rpow]
  have h := logLogTransform_const_mul_rpow (c := (1 : ℝ)) (p := 1 / 2) one_pos s
  simp only [logLogTransform_apply, one_mul, Real.log_one, add_zero] at h
  exact h.symm

/-- Sharpness of `AntitoneOn`: `Real.sqrt` is positive on `Set.Ioi 0` and has a convex log-log
transform, yet `Real.sqrt` is not convex on `Set.Ioi 0`. -/
public theorem not_convexOn_sqrt_Ioi :
    ¬ ConvexOn ℝ (Set.Ioi (0 : ℝ)) Real.sqrt := by
  intro hconv
  have hineq := hconv.2 (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (9 : ℝ) ∈ Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  have hmid : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 9 = 5 := by norm_num
  have h1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hmid, h1, h9] at hineq
  have h5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end Witnesses

end Convex
