/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quasi-Normed Disc Hardy Spaces $H^p(\mathbb{D})$ ($0 < p < \infty$)

This module extends the core one-variable Hardy-space interface `Complex.DiskHardySpace p`
from `PaperLib.Analysis.Complex.DiskSpace.Basic` to the full quasi-normed range
$0 < p < \infty$ (in particular $0 < p < 1$):

1. **Bridges with `PolydiscHardy p 1`**: `Complex.DiskHardySpace.ofPolydisc`,
   `Complex.DiskHardySpace.polydiscEquiv`,
   `Complex.DiskHardySpace.radialMean_eq_polydiscRadialMean`,
   `Complex.DiskHardySpace.satisfiesHardyBound_iff_polydisc`, and `[Fact (0 < p)]` norm/limit APIs
   (`Complex.DiskHardySpace.radialMean_le_norm_rpow_pos`,
   `Complex.DiskHardySpace.norm_rpow_eq_iSup_pos`,
   `Complex.DiskHardySpace.tendsto_radialMean_pos`,
   `Complex.DiskHardySpace.norm_le_of_forall_radialMean_le_pos`,
   `Complex.DiskHardySpace.norm_le_of_forall_apply_le_pos`,
   `PolydiscHardy.norm_le_of_forall_apply_le_one_dim`).
2. **Rotation invariance**: `Complex.DiskHardySpace.radialMean_comp_mul_of_norm_eq_one`,
   `Complex.DiskHardySpace.satisfiesHardyBound_comp_mul_of_norm_eq_one`,
   `PolydiscHardy.compUnitCircle`, `PolydiscHardy.norm_compUnitCircle`,
   `Complex.DiskHardySpace.compUnitCircle`, `Complex.DiskHardySpace.norm_compUnitCircle`, and
   reflections `PolydiscHardy.compNeg` / `Complex.DiskHardySpace.compNeg` at `u = -1`.
3. **Squaring composition isometry**: `Complex.DiskHardySpace.radialMean_comp_sq`,
   `Complex.DiskHardySpace.satisfiesHardyBound_comp_sq`, `PolydiscHardy.compSq`,
   `PolydiscHardy.norm_compSq`, `Complex.DiskHardySpace.compSq`, and
   `Complex.DiskHardySpace.norm_compSq`.
4. **Power functions $(1 - z)^{-s}$ for all $0 < p < \infty$**:
   `Complex.DiskHardySpace.satisfiesHardyBound_one_sub_cpow_of_re_lt`,
   `Complex.DiskHardySpace.not_satisfiesHardyBound_one_sub_cpow_of_le`,
   `PolydiscHardy.powerSubOne`, `Complex.DiskHardySpace.powerSubOneOfPos`, and sharp `p < 1`
   characterizations `PolydiscHardy.satisfiesPolydiscHardyBound_inv_one_sub_iff` and
   `Complex.DiskHardySpace.satisfiesHardyBound_inv_one_sub_iff` for $(1 - z)^{-1}$.
5. **Boundary radial-mean limit for $\varphi(z) / (1 - z)$ ($0 < p < 1$)**:
   `Complex.DiskHardySpace.tendsto_radialMean_continuous_div_one_sub` via dominated convergence
   from uniform lower bounds on $|1 - r e^{i\theta}|$, and strict positivity
   `Complex.DiskHardySpace.integral_norm_one_sub_exp_rpow_pos`.

## Main declarations

* `Complex.DiskHardySpace.ofPolydisc`, `Complex.DiskHardySpace.polydiscEquiv`,
  `Complex.DiskHardySpace.radialMean_eq_polydiscRadialMean`,
  `Complex.DiskHardySpace.satisfiesHardyBound_iff_polydisc`,
  `Complex.DiskHardySpace.radialMean_le_norm_rpow_pos`,
  `Complex.DiskHardySpace.norm_rpow_eq_iSup_pos`,
  `Complex.DiskHardySpace.tendsto_radialMean_pos`,
  `Complex.DiskHardySpace.norm_le_of_forall_radialMean_le_pos`,
  `Complex.DiskHardySpace.norm_le_of_forall_apply_le_pos`,
  `PolydiscHardy.norm_le_of_forall_apply_le_one_dim`
* `Complex.DiskHardySpace.radialMean_comp_mul_of_norm_eq_one`,
  `Complex.DiskHardySpace.satisfiesHardyBound_comp_mul_of_norm_eq_one`,
  `PolydiscHardy.compUnitCircle`, `PolydiscHardy.norm_compUnitCircle`,
  `Complex.DiskHardySpace.compUnitCircle`, `Complex.DiskHardySpace.norm_compUnitCircle`,
  `PolydiscHardy.compNeg`, `Complex.DiskHardySpace.compNeg`
* `Complex.DiskHardySpace.radialMean_comp_sq`,
  `Complex.DiskHardySpace.satisfiesHardyBound_comp_sq`,
  `PolydiscHardy.compSq`, `PolydiscHardy.norm_compSq`,
  `Complex.DiskHardySpace.compSq`, `Complex.DiskHardySpace.norm_compSq`
* `Complex.DiskHardySpace.satisfiesHardyBound_one_sub_cpow_of_re_lt`,
  `Complex.DiskHardySpace.not_satisfiesHardyBound_one_sub_cpow_of_le`,
  `PolydiscHardy.powerSubOne`, `Complex.DiskHardySpace.powerSubOneOfPos`,
  `PolydiscHardy.satisfiesPolydiscHardyBound_inv_one_sub_iff`,
  `Complex.DiskHardySpace.satisfiesHardyBound_inv_one_sub_iff`
* `Complex.DiskHardySpace.tendsto_radialMean_continuous_div_one_sub`,
  `Complex.DiskHardySpace.integral_norm_one_sub_exp_rpow_pos`

## References

* Iván Jiménez, Dragan Vukotić, *Non-normable spaces of analytic functions*, arXiv:2407.21212
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Bridges Between `Complex.DiskHardySpace p` and `PolydiscHardy p 1` -/

namespace Complex.DiskHardySpace

section PolydiscBridge

variable {p : ℝ}

private lemma integral_polydiscTorusMeasure_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : (Fin 1 → AddCircle (1 : ℝ)) → E) :
    ∫ θ, g θ ∂polydiscTorusMeasure 1 =
      ∫ θ₀, g (fun _ : Fin 1 ↦ θ₀) ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  exact (hmp.symm.integral_comp' g).symm

private lemma polydiscRadialMean_one_eq_radialMean (p : ℝ) (f : (Fin 1 → ℂ) → ℂ)
    (r : Fin 1 → ℝ) :
    polydiscRadialMean p f r = radialMean p (fun z ↦ f (fun _ ↦ z)) (r 0) := by
  rw [polydiscRadialMean_def, radialMean_def, integral_polydiscTorusMeasure_one]
  congr 1; funext θ₀
  have hpt : polydiscRadialPoint r (fun _ : Fin 1 ↦ θ₀) =
      fun _ : Fin 1 ↦ (r 0 : ℂ) * PolydiscHardyCore.circleChar θ₀ := by
    ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
  rw [hpt]

private lemma radialMean_eq_polydiscRadialMean_fun (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    radialMean p f r = polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ f (z 0)) (fun _ ↦ r) :=
  (polydiscRadialMean_one_eq_radialMean p (fun z : Fin 1 → ℂ ↦ f (z 0)) (fun _ ↦ r)).symm

private lemma mem_ball_of_mem_unitPolydisc_one {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    z 0 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  exact (mem_unitPolydisc_iff.mp hz) 0

private lemma fin_one_const_apply (z : Fin 1 → ℂ) : (fun _ : Fin 1 ↦ z 0) = z := by
  ext i; fin_cases i; rfl

/-- Wrap a one-variable polydisc Hardy function `f : PolydiscHardy p 1` as an element of
`Complex.DiskHardySpace p`. -/
def ofPolydisc (f : PolydiscHardy p 1) : DiskHardySpace p := ⟨f⟩

@[simp]
theorem toPolydisc_ofPolydisc (f : PolydiscHardy p 1) : (ofPolydisc f).toPolydisc = f := rfl

@[simp]
theorem ofPolydisc_toPolydisc (f : DiskHardySpace p) : ofPolydisc f.toPolydisc = f := rfl

@[simp]
theorem ofPolydisc_apply (f : PolydiscHardy p 1) (z : ℂ) : ofPolydisc f z = f (fun _ ↦ z) := rfl

@[simp]
theorem norm_ofPolydisc (f : PolydiscHardy p 1) : ‖ofPolydisc f‖ = ‖f‖ := rfl

/-- Nonnegativity of the `DiskHardySpace p` quasi-norm for all `p : ℝ`. -/
theorem norm_nonneg (f : DiskHardySpace p) : 0 ≤ ‖f‖ := by
  rw [norm_eq_toPolydisc]
  exact PolydiscHardy.norm_nonneg f.toPolydisc

/-- Canonical equivalence between `Complex.DiskHardySpace p` and `PolydiscHardy p 1`. -/
def polydiscEquiv (p : ℝ) : DiskHardySpace p ≃ PolydiscHardy p 1 where
  toFun := toPolydisc
  invFun := ofPolydisc
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem polydiscEquiv_apply (p : ℝ) (f : DiskHardySpace p) :
    polydiscEquiv p f = f.toPolydisc := rfl

@[simp]
theorem polydiscEquiv_symm_apply (p : ℝ) (f : PolydiscHardy p 1) :
    (polydiscEquiv p).symm f = ofPolydisc f := rfl

/-- The radial $p$-th mean of `f : DiskHardySpace p` at radius `r` equals the polydisc radial
mean of `f.toPolydisc` at `(fun _ ↦ r)`. -/
theorem radialMean_eq_polydiscRadialMean (p : ℝ) (f : DiskHardySpace p) (r : ℝ) :
    radialMean p f r = polydiscRadialMean p f.toPolydisc (fun _ ↦ r) :=
  (polydiscRadialMean_one_eq_radialMean p f.toPolydisc (fun _ ↦ r)).symm

/-- `SatisfiesHardyBound p f` is equivalent to `SatisfiesPolydiscHardyBound p 1` for the lifted
one-variable function `z ↦ f (z 0)`. -/
theorem satisfiesHardyBound_iff_polydisc (p : ℝ) (f : ℂ → ℂ) :
    SatisfiesHardyBound p f ↔
      SatisfiesPolydiscHardyBound p 1 (fun z : Fin 1 → ℂ ↦ f (z 0)) := by
  rw [satisfiesHardyBound_iff, satisfiesPolydiscHardyBound_iff]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun r hr ↦ (polydiscRadialMean_one_eq_radialMean p _ r).trans_le (hM (r 0) (hr 0))⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, fun r hr ↦
      (radialMean_eq_polydiscRadialMean_fun p f r).trans_le (hM (fun _ ↦ r) (fun _ ↦ hr))⟩

end PolydiscBridge

end Complex.DiskHardySpace

namespace PolydiscHardy

section OneDimBridge

/-- `SatisfiesPolydiscHardyBound p 1 f` is equivalent to `SatisfiesHardyBound p` for the
restriction `z ↦ f (fun _ ↦ z)`. -/
theorem satisfiesPolydiscHardyBound_one_iff (p : ℝ) (f : (Fin 1 → ℂ) → ℂ) :
    SatisfiesPolydiscHardyBound p 1 f ↔
      Complex.DiskHardySpace.SatisfiesHardyBound p (fun z ↦ f (fun _ ↦ z)) := by
  rw [Complex.DiskHardySpace.satisfiesHardyBound_iff_polydisc]
  have hEq : (fun z : Fin 1 → ℂ ↦ f (fun _ ↦ z 0)) = f := by
    funext z
    congr 1
    ext i; fin_cases i; rfl
  rw [hEq]

/-- A uniform pointwise bound on `unitPolydisc 1` implies the corresponding `PolydiscHardy p 1`
quasi-norm bound for all `0 < p`. -/
theorem norm_le_of_forall_apply_le_one_dim {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 1)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ unitPolydisc 1, ‖f z‖ ≤ M) : ‖f‖ ≤ M := by
  have hp : 0 < p := Fact.out
  have hrpow : ‖f‖ ^ p ≤ M ^ p := by
    rw [norm_rpow_eq_iSup]
    have : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
    rw [polydiscRadialMean_def]
    have hcont : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖f (polydiscRadialPoint r θ)‖ ^ p) :=
      ((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
        (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦ Or.inr hp.le
    calc ∫ θ, ‖f (polydiscRadialPoint r θ)‖ ^ p ∂polydiscTorusMeasure 1
        ≤ ∫ _ : Fin 1 → AddCircle (1 : ℝ), M ^ p ∂polydiscTorusMeasure 1 :=
          integral_mono
            (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun θ ↦
            Real.rpow_le_rpow (_root_.norm_nonneg _)
              (h _ (polydiscRadialPoint_mem_unitPolydisc hr θ)) hp.le
      _ = M ^ p := by simp [MeasureTheory.probReal_univ]
  calc ‖f‖ = (‖f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg f) p) hrpow (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one]

end OneDimBridge

end PolydiscHardy

namespace Complex.DiskHardySpace

section QuasiNormedPos

variable {p : ℝ} [Fact (0 < p)]

/-- Every radial mean of `f : DiskHardySpace p` on `[0, 1)` is bounded by `‖f‖ ^ p` for
every `0 < p`. -/
theorem radialMean_le_norm_rpow_pos (f : DiskHardySpace p) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : radialMean p f r ≤ ‖f‖ ^ p := by
  rw [radialMean_eq_polydiscRadialMean, norm_eq_toPolydisc]
  exact PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc (fun _ ↦ hr)

/-- The $p$-th power of the `DiskHardySpace p` quasi-norm equals
`⨆ r ∈ [0, 1), radialMean p f r` for every `0 < p`. -/
theorem norm_rpow_eq_iSup_pos (f : DiskHardySpace p) :
    ‖f‖ ^ p = ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, radialMean p f r.val := by
  rw [norm_eq_toPolydisc, PolydiscHardy.norm_rpow_eq_iSup]
  let e : {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} ≃
      {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} :=
    { toFun := fun r ↦ ⟨r.val 0, r.property 0⟩
      invFun := fun r ↦ ⟨fun _ ↦ r.val, fun _ ↦ r.property⟩
      left_inv := fun r ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl }
  rw [← e.iSup_comp]
  congr 1; funext r
  rw [radialMean_eq_polydiscRadialMean]
  congr 1; ext i; fin_cases i; rfl

/-- As `r → 1⁻`, `radialMean p f r` converges to `‖f‖ ^ p` for every `0 < p`. -/
theorem tendsto_radialMean_pos (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ radialMean p f r) (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  have h := PolydiscHardy.tendsto_polydiscRadialMean_diag f.toPolydisc
  rwa [show (fun t : ℝ ↦ polydiscRadialMean p f.toPolydisc (fun _ ↦ t)) =
      fun r : ℝ ↦ radialMean p f r from funext fun r ↦
    (radialMean_eq_polydiscRadialMean p f r).symm, ← norm_eq_toPolydisc] at h

/-- Bounding `‖f‖` from a uniform upper bound `radialMean p f r ≤ M ^ p` for every `0 < p`. -/
theorem norm_le_of_forall_radialMean_le_pos (f : DiskHardySpace p) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → radialMean p f r ≤ M ^ p) : ‖f‖ ≤ M := by
  have hp0 : 0 < p := Fact.out
  have hrpow : ‖f‖ ^ p ≤ M ^ p := norm_rpow_eq_iSup_pos f ▸ ciSup_le fun r ↦ h r.val r.property
  calc ‖f‖ = (‖f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg f) p) hrpow (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- A uniform pointwise bound on `Metric.ball (0 : ℂ) 1` implies a quasi-norm bound in
`DiskHardySpace p` for every `0 < p`. -/
theorem norm_le_of_forall_apply_le_pos (f : DiskHardySpace p) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) : ‖f‖ ≤ M := by
  rw [norm_eq_toPolydisc]
  refine PolydiscHardy.norm_le_of_forall_apply_le_one_dim f.toPolydisc hM fun z hz ↦ ?_
  rw [← fin_one_const_apply z, ← apply_eq_toPolydisc]
  exact h (z 0) (mem_ball_of_mem_unitPolydisc_one hz)

end QuasiNormedPos

/-! ### Section 2: Rotation Invariance (`‖u‖ = 1` and `u = -1`) -/

section RotationInvariance

private lemma exp_I_mul_arg_eq_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul, mul_comm (Complex.arg u : ℂ) Complex.I] at h
  exact h

private lemma exp_I_mul_periodic (r : ℝ) (p : ℝ) (f : ℂ → ℂ) :
    Function.Periodic
      (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) (2 * Real.pi) :=
  fun θ ↦ by
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hexp]

/-- Rotation invariance of radial $p$-th means for any `u : ℂ` with `‖u‖ = 1`. -/
theorem radialMean_comp_mul_of_norm_eq_one (p : ℝ) (f : ℂ → ℂ) (r : ℝ)
    {u : ℂ} (hu : ‖u‖ = 1) :
    radialMean p (fun z ↦ f (u * z)) r = radialMean p f r := by
  rw [radialMean_eq_intervalIntegral, radialMean_eq_intervalIntegral]
  congr 1
  set α : ℝ := Complex.arg u
  have hu_exp : u = Complex.exp (Complex.I * (α : ℂ)) :=
    (exp_I_mul_arg_eq_of_norm_eq_one hu).symm
  let g : ℝ → ℝ := fun θ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
  have hrew : ∀ θ : ℝ,
      ‖f (u * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p = g (θ + α) := fun θ ↦ by
    dsimp [g]
    rw [hu_exp, show Complex.exp (Complex.I * (α : ℂ)) *
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        (r : ℂ) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring]
  simp_rw [hrew, intervalIntegral.integral_comp_add_right g α, zero_add]
  rw [add_comm (2 * Real.pi) α]
  exact (exp_I_mul_periodic r p f).intervalIntegral_add_eq α 0 |>.trans (by rw [zero_add])

/-- Radial mean invariance under the reflection `z ↦ -z`. -/
theorem radialMean_comp_neg (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    radialMean p (fun z ↦ f (-z)) r = radialMean p f r := by
  simpa only [neg_one_mul] using
    radialMean_comp_mul_of_norm_eq_one p f r (u := -1) (by simp)

/-- Rotation by `u` with `‖u‖ = 1` preserves `SatisfiesHardyBound p`. -/
theorem satisfiesHardyBound_comp_mul_of_norm_eq_one {p : ℝ} {f : ℂ → ℂ} {u : ℂ}
    (hu : ‖u‖ = 1) (hf : SatisfiesHardyBound p f) :
    SatisfiesHardyBound p (fun z ↦ f (u * z)) := by
  rw [satisfiesHardyBound_iff] at hf ⊢
  simpa only [radialMean_comp_mul_of_norm_eq_one p f _ hu] using hf

/-- Reflection `z ↦ -z` preserves `SatisfiesHardyBound p`. -/
theorem satisfiesHardyBound_comp_neg {p : ℝ} {f : ℂ → ℂ} (hf : SatisfiesHardyBound p f) :
    SatisfiesHardyBound p (fun z ↦ f (-z)) := by
  simpa only [neg_one_mul] using
    satisfiesHardyBound_comp_mul_of_norm_eq_one (u := -1) (by simp) hf

end RotationInvariance

end Complex.DiskHardySpace

namespace PolydiscHardy

section RotationOperator

private lemma mul_mem_unitPolydisc_one_iff {u : ℂ} (hu : ‖u‖ = 1) {z : Fin 1 → ℂ} :
    (fun _ : Fin 1 ↦ u * z 0) ∈ unitPolydisc 1 ↔ z ∈ unitPolydisc 1 := by
  simp only [mem_unitPolydisc_iff, norm_mul, hu, one_mul]
  constructor
  · intro h i; fin_cases i; exact h 0
  · intro h _; exact h 0

/-- Rotation composition operator `f ↦ (z ↦ f (fun _ ↦ u * z 0))` on `PolydiscHardy p 1` for
`‖u‖ = 1` and `0 < p`. -/
noncomputable def compUnitCircle (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1) :
    PolydiscHardy p 1 →ₗ[ℂ] PolydiscHardy p 1 where
  toFun f :=
    mkOfDifferentiableOn (fun z : Fin 1 → ℂ ↦ f (fun _ ↦ u * z 0))
      (f.differentiableOn.comp (differentiable_pi.mpr fun _ ↦
        (differentiable_const u).mul (differentiable_apply 0)).differentiableOn
        (by exact fun z hz ↦ (mul_mem_unitPolydisc_one_iff hu).mpr hz))
      ((satisfiesPolydiscHardyBound_one_iff p _).mpr <|
        Complex.DiskHardySpace.satisfiesHardyBound_comp_mul_of_norm_eq_one hu
          ((satisfiesPolydiscHardyBound_one_iff p f).mp f.hardyBound))
  map_add' f g := ext fun z hz ↦ by
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hz, add_apply, add_apply,
      mkOfDifferentiableOn_apply_of_mem _ _ hz, mkOfDifferentiableOn_apply_of_mem _ _ hz]
  map_smul' c f := ext fun z hz ↦ by
    rw [RingHom.id_apply, mkOfDifferentiableOn_apply_of_mem _ _ hz, smul_apply, smul_apply,
      mkOfDifferentiableOn_apply_of_mem _ _ hz]

@[simp]
theorem compUnitCircle_apply_of_mem (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : PolydiscHardy p 1) {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    compUnitCircle p u hu f z = f (fun _ ↦ u * z 0) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem compUnitCircle_apply_of_notMem (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : PolydiscHardy p 1) {z : Fin 1 → ℂ} (hz : z ∉ unitPolydisc 1) :
    compUnitCircle p u hu f z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Global evaluation identity for `PolydiscHardy.compUnitCircle` on all of `Fin 1 → ℂ`. -/
theorem compUnitCircle_apply (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : PolydiscHardy p 1) (z : Fin 1 → ℂ) :
    compUnitCircle p u hu f z = f (fun _ ↦ u * z 0) := by
  by_cases hz : z ∈ unitPolydisc 1
  · exact compUnitCircle_apply_of_mem p u hu f hz
  · rw [compUnitCircle_apply_of_notMem p u hu f hz,
      f.eq_zero_of_notMem (mt (mul_mem_unitPolydisc_one_iff hu).mp hz)]

private lemma polydiscRadialMean_compUnitCircle (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : PolydiscHardy p 1) (r : Fin 1 → ℝ) :
    polydiscRadialMean p (compUnitCircle p u hu f) r = polydiscRadialMean p f r := by
  have hcongr : polydiscRadialMean p (compUnitCircle p u hu f) r =
      polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ f (fun _ ↦ u * z 0)) r := by
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [compUnitCircle_apply]
  rw [hcongr, Complex.DiskHardySpace.polydiscRadialMean_one_eq_radialMean]
  change Complex.DiskHardySpace.radialMean p (fun w ↦ f (fun _ ↦ u * w)) (r 0) =
    polydiscRadialMean p f r
  rw [Complex.DiskHardySpace.radialMean_comp_mul_of_norm_eq_one p (fun w ↦ f (fun _ ↦ w)) (r 0) hu,
    ← Complex.DiskHardySpace.polydiscRadialMean_one_eq_radialMean]

/-- `PolydiscHardy.compUnitCircle` is an isometry on `PolydiscHardy p 1` for every `0 < p`. -/
@[simp]
theorem norm_compUnitCircle (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : PolydiscHardy p 1) : ‖compUnitCircle p u hu f‖ = ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hrpow : ‖compUnitCircle p u hu f‖ ^ p = ‖f‖ ^ p := by
    rw [norm_rpow_eq_iSup, norm_rpow_eq_iSup]
    congr 1; funext r
    exact polydiscRadialMean_compUnitCircle p u hu f r.val
  calc ‖compUnitCircle p u hu f‖ = (‖compUnitCircle p u hu f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (‖f‖ ^ p) ^ (1 / p) := by rw [hrpow]
    _ = ‖f‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Reflection linear isometry `f ↦ (z ↦ f (-z))` on `PolydiscHardy p 1` (specialization of
`compUnitCircle` at `u = -1`). -/
noncomputable def compNeg (p : ℝ) [Fact (0 < p)] :
    PolydiscHardy p 1 →ₗ[ℂ] PolydiscHardy p 1 :=
  compUnitCircle p (-1) (by simp)

@[simp]
theorem compNeg_apply_of_mem (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1)
    {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    compNeg p f z = f (fun _ ↦ -z 0) := by
  simpa [compNeg] using compUnitCircle_apply_of_mem p (-1) (by simp) f hz

@[simp]
theorem compNeg_apply_of_notMem (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1)
    {z : Fin 1 → ℂ} (hz : z ∉ unitPolydisc 1) :
    compNeg p f z = 0 := by
  simpa [compNeg] using compUnitCircle_apply_of_notMem p (-1) (by simp) f hz

/-- Global evaluation identity for `PolydiscHardy.compNeg`. -/
theorem compNeg_apply (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1) (z : Fin 1 → ℂ) :
    compNeg p f z = f (fun _ ↦ -z 0) := by
  simpa [compNeg] using compUnitCircle_apply p (-1) (by simp) f z

/-- `PolydiscHardy.compNeg` is an isometry on `PolydiscHardy p 1` for every `0 < p`. -/
@[simp]
theorem norm_compNeg (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1) :
    ‖compNeg p f‖ = ‖f‖ :=
  norm_compUnitCircle p (-1) (by simp) f

/-- `PolydiscHardy.compNeg` is an involution on `PolydiscHardy p 1`. -/
@[simp]
theorem compNeg_compNeg (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1) :
    compNeg p (compNeg p f) = f :=
  ext fun z hz ↦ by
    have hneg : (fun _ : Fin 1 ↦ -z 0) ∈ unitPolydisc 1 := by
      simpa [mem_unitPolydisc_iff] using hz
    rw [compNeg_apply_of_mem p _ hz, compNeg_apply_of_mem p _ hneg, neg_neg]
    congr 1; ext i; fin_cases i; rfl

end RotationOperator

end PolydiscHardy

namespace Complex.DiskHardySpace

section RotationDisk

/-- Rotation composition `f ↦ (z ↦ f (u * z))` on `DiskHardySpace p` for `‖u‖ = 1` and `0 < p`. -/
noncomputable def compUnitCircle (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : DiskHardySpace p) : DiskHardySpace p :=
  ofPolydisc (PolydiscHardy.compUnitCircle p u hu f.toPolydisc)

@[simp]
theorem compUnitCircle_apply_of_mem (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    compUnitCircle p u hu f z = f (u * z) := by
  rw [compUnitCircle, ofPolydisc_apply,
    PolydiscHardy.compUnitCircle_apply_of_mem p u hu f.toPolydisc (mem_unitPolydisc_one_iff.mpr hz),
    apply_eq_toPolydisc]

@[simp]
theorem compUnitCircle_apply_of_notMem (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    compUnitCircle p u hu f z = 0 := by
  rw [compUnitCircle, ofPolydisc_apply,
    PolydiscHardy.compUnitCircle_apply_of_notMem p u hu f.toPolydisc
      (mt mem_unitPolydisc_one_iff.mp hz)]

/-- Global evaluation identity for `DiskHardySpace.compUnitCircle`. -/
theorem compUnitCircle_apply (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : DiskHardySpace p) (z : ℂ) :
    compUnitCircle p u hu f z = f (u * z) := by
  rw [compUnitCircle, ofPolydisc_apply, PolydiscHardy.compUnitCircle_apply, apply_eq_toPolydisc]

@[simp]
theorem toPolydisc_compUnitCircle (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : DiskHardySpace p) :
    (compUnitCircle p u hu f).toPolydisc = PolydiscHardy.compUnitCircle p u hu f.toPolydisc :=
  rfl

/-- `DiskHardySpace.compUnitCircle` is an isometry for every `0 < p`. -/
@[simp]
theorem norm_compUnitCircle (p : ℝ) [Fact (0 < p)] (u : ℂ) (hu : ‖u‖ = 1)
    (f : DiskHardySpace p) : ‖compUnitCircle p u hu f‖ = ‖f‖ := by
  rw [compUnitCircle, norm_ofPolydisc, PolydiscHardy.norm_compUnitCircle, ← norm_eq_toPolydisc]

/-- Reflection `f ↦ (z ↦ f (-z))` on `DiskHardySpace p` (specialization at `u = -1`). -/
noncomputable def compNeg (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) : DiskHardySpace p :=
  compUnitCircle p (-1) (by simp) f

@[simp]
theorem toPolydisc_compNeg (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) :
    (compNeg p f).toPolydisc = PolydiscHardy.compNeg p f.toPolydisc :=
  rfl

@[simp]
theorem compNeg_apply_of_mem (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : compNeg p f z = f (-z) := by
  simpa [compNeg] using compUnitCircle_apply_of_mem p (-1) (by simp) f hz

@[simp]
theorem compNeg_apply_of_notMem (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : compNeg p f z = 0 := by
  simpa [compNeg] using compUnitCircle_apply_of_notMem p (-1) (by simp) f hz

/-- Global evaluation identity for `DiskHardySpace.compNeg`. -/
theorem compNeg_apply (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) (z : ℂ) :
    compNeg p f z = f (-z) := by
  simpa [compNeg] using compUnitCircle_apply p (-1) (by simp) f z

/-- `DiskHardySpace.compNeg` is an isometry for every `0 < p`. -/
@[simp]
theorem norm_compNeg (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) : ‖compNeg p f‖ = ‖f‖ :=
  norm_compUnitCircle p (-1) (by simp) f

/-- `DiskHardySpace.compNeg` is an involution on `DiskHardySpace p`. -/
@[simp]
theorem compNeg_compNeg (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) :
    compNeg p (compNeg p f) = f := by
  apply (polydiscEquiv p).injective
  simpa only [polydiscEquiv_apply, toPolydisc_compNeg] using
    PolydiscHardy.compNeg_compNeg p f.toPolydisc

end RotationDisk

/-! ### Section 3: Squaring Composition Isometry ($z \mapsto z^2$) -/

section SquaringIsometry

/-- Squaring the argument scales the radius of the radial $p$-th mean:
`radialMean p (fun z ↦ f (z ^ 2)) r = radialMean p f (r ^ 2)`. -/
theorem radialMean_comp_sq (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    radialMean p (fun z ↦ f (z ^ 2)) r = radialMean p f (r ^ 2) := by
  rw [radialMean_eq_intervalIntegral, radialMean_eq_intervalIntegral]
  congr 1
  let g : ℝ → ℝ := fun θ ↦ ‖f (((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
  have hper : Function.Periodic g (2 * Real.pi) := exp_I_mul_periodic (r ^ 2) p f
  have hrew : ∀ θ : ℝ,
      ‖f (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2)‖ ^ p = g (2 * θ) := fun θ ↦ by
    dsimp [g]
    have hexp : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 =
        ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
      rw [mul_pow, ← Complex.ofReal_pow, ← exp_natCast_mul]
      congr 2; push_cast; ring
    rw [hexp]
  simp_rw [hrew]
  by_cases hgi : IntervalIntegrable g volume 0 (2 * Real.pi)
  · have hg_all : ∀ a₁ a₂ : ℝ, IntervalIntegrable g volume a₁ a₂ :=
      hper.intervalIntegrable₀ Real.two_pi_pos.ne' hgi
    have hcomp := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 2 * Real.pi)
      (c := (2 : ℝ)) two_ne_zero
    rw [mul_zero] at hcomp
    have hadd := hper.intervalIntegral_add_zsmul_eq (2 : ℤ) 0 hg_all
    simp_rw [zero_add, zsmul_eq_mul, Int.cast_ofNat] at hadd
    rw [hcomp, hadd, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  · have hnot : ¬ IntervalIntegrable (fun θ ↦ g (2 * θ)) volume 0 (2 * Real.pi) := by
      intro hcomp
      have hiff := (IntervalIntegrable.comp_mul_left_iff (f := g)
        (a := (0 : ℝ)) (b := 2 * (2 * Real.pi)) (c := (2 : ℝ)) two_ne_zero).mp (by
        simpa [zero_div, mul_div_cancel_left₀ _ two_ne_zero] using hcomp)
      refine hgi (hiff.mono_set ?_)
      rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
    rw [intervalIntegral.integral_undef hnot, intervalIntegral.integral_undef hgi]

/-- Squaring `z ↦ f (z ^ 2)` preserves `SatisfiesHardyBound p`. -/
theorem satisfiesHardyBound_comp_sq {p : ℝ} {f : ℂ → ℂ} (hf : SatisfiesHardyBound p f) :
    SatisfiesHardyBound p (fun z ↦ f (z ^ 2)) := by
  rw [satisfiesHardyBound_iff] at hf ⊢
  rcases hf with ⟨M, hM⟩
  refine ⟨M, fun r hr ↦ ?_⟩
  rw [radialMean_comp_sq]
  refine hM (r ^ 2) ⟨sq_nonneg r, ?_⟩
  nlinarith [hr.1, hr.2]

end SquaringIsometry

end Complex.DiskHardySpace

namespace PolydiscHardy

section SquaringOperator

private lemma sq_mem_unitPolydisc_one {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    (fun _ : Fin 1 ↦ z 0 ^ 2) ∈ unitPolydisc 1 :=
  mem_unitPolydisc_iff.mpr fun _ ↦ by
    rw [norm_pow]
    have h0 : ‖z 0‖ < 1 := mem_unitPolydisc_iff.mp hz 0
    nlinarith [_root_.norm_nonneg (z 0)]

private lemma not_sq_mem_unitPolydisc_one {z : Fin 1 → ℂ} (hz : z ∉ unitPolydisc 1) :
    (fun _ : Fin 1 ↦ z 0 ^ 2) ∉ unitPolydisc 1 := by
  intro hmem
  apply hz
  refine mem_unitPolydisc_iff.mpr fun i ↦ ?_
  fin_cases i
  have hsq : ‖z 0‖ ^ 2 < 1 := by simpa [norm_pow] using mem_unitPolydisc_iff.mp hmem 0
  change ‖z 0‖ < 1
  nlinarith [_root_.norm_nonneg (z 0)]

/-- Squaring composition operator `f ↦ (z ↦ f (fun _ ↦ z 0 ^ 2))` on `PolydiscHardy p 1` for
`0 < p`. -/
noncomputable def compSq (p : ℝ) [Fact (0 < p)] :
    PolydiscHardy p 1 →ₗ[ℂ] PolydiscHardy p 1 where
  toFun f :=
    mkOfDifferentiableOn (fun z : Fin 1 → ℂ ↦ f (fun _ ↦ z 0 ^ 2))
      (by
        exact f.differentiableOn.comp (differentiable_pi.mpr fun _ ↦
          (differentiable_apply 0).pow 2).differentiableOn
          (fun _ hz ↦ sq_mem_unitPolydisc_one hz))
      ((Complex.DiskHardySpace.satisfiesHardyBound_iff_polydisc p _).mp <|
        Complex.DiskHardySpace.satisfiesHardyBound_comp_sq
          ((satisfiesPolydiscHardyBound_one_iff p f).mp f.hardyBound))
  map_add' f g := ext fun z hz ↦ by
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hz, add_apply, add_apply,
      mkOfDifferentiableOn_apply_of_mem _ _ hz, mkOfDifferentiableOn_apply_of_mem _ _ hz]
  map_smul' c f := ext fun z hz ↦ by
    rw [RingHom.id_apply, mkOfDifferentiableOn_apply_of_mem _ _ hz, smul_apply, smul_apply,
      mkOfDifferentiableOn_apply_of_mem _ _ hz]

@[simp]
theorem compSq_apply_of_mem (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1)
    {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    compSq p f z = f (fun _ ↦ z 0 ^ 2) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem compSq_apply_of_notMem (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1)
    {z : Fin 1 → ℂ} (hz : z ∉ unitPolydisc 1) :
    compSq p f z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Global evaluation identity for `PolydiscHardy.compSq` on all of `Fin 1 → ℂ`. -/
theorem compSq_apply (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1) (z : Fin 1 → ℂ) :
    compSq p f z = f (fun _ ↦ z 0 ^ 2) := by
  by_cases hz : z ∈ unitPolydisc 1
  · exact compSq_apply_of_mem p f hz
  · rw [compSq_apply_of_notMem p f hz, f.eq_zero_of_notMem (not_sq_mem_unitPolydisc_one hz)]

private lemma polydiscRadialMean_compSq (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1)
    (r : Fin 1 → ℝ) :
    polydiscRadialMean p (compSq p f) r = polydiscRadialMean p f (fun _ ↦ r 0 ^ 2) := by
  have hcongr : polydiscRadialMean p (compSq p f) r =
      polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ f (fun _ ↦ z 0 ^ 2)) r := by
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [compSq_apply]
  rw [hcongr, Complex.DiskHardySpace.polydiscRadialMean_one_eq_radialMean]
  change Complex.DiskHardySpace.radialMean p (fun w ↦ f (fun _ ↦ w ^ 2)) (r 0) =
    polydiscRadialMean p f (fun _ ↦ r 0 ^ 2)
  rw [Complex.DiskHardySpace.radialMean_comp_sq p (fun w ↦ f (fun _ ↦ w)) (r 0),
    ← Complex.DiskHardySpace.polydiscRadialMean_one_eq_radialMean p f (fun _ ↦ r 0 ^ 2)]

/-- `PolydiscHardy.compSq` is an isometry on `PolydiscHardy p 1` for every `0 < p`. -/
@[simp]
theorem norm_compSq (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1) :
    ‖compSq p f‖ = ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hle : ‖compSq p f‖ ^ p ≤ ‖f‖ ^ p := by
    rw [norm_rpow_eq_iSup]
    have : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
    rw [polydiscRadialMean_compSq]
    refine polydiscRadialMean_le_norm_rpow f fun _ ↦ ⟨sq_nonneg (r 0), ?_⟩
    nlinarith [(hr 0).1, (hr 0).2]
  have hge : ‖f‖ ^ p ≤ ‖compSq p f‖ ^ p := by
    rw [norm_rpow_eq_iSup]
    have : Nonempty {s : Fin 1 → ℝ // ∀ i, s i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    set t : ℝ := Real.sqrt (s 0)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have htsq : t ^ 2 = s 0 := Real.sq_sqrt (hs 0).1
    have ht1 : t < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt (hs 0).1 (hs 0).2
    have hmean : polydiscRadialMean p f s =
        polydiscRadialMean p (compSq p f) (fun _ ↦ t) := by
      rw [polydiscRadialMean_compSq, htsq]
      congr 1; ext i; fin_cases i; rfl
    rw [hmean]
    exact polydiscRadialMean_le_norm_rpow (compSq p f) fun _ ↦ ⟨ht0, ht1⟩
  have hrpow : ‖compSq p f‖ ^ p = ‖f‖ ^ p := le_antisymm hle hge
  calc ‖compSq p f‖ = (‖compSq p f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (‖f‖ ^ p) ^ (1 / p) := by rw [hrpow]
    _ = ‖f‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

end SquaringOperator

end PolydiscHardy

namespace Complex.DiskHardySpace

section SquaringDisk

/-- Squaring composition `f ↦ (z ↦ f (z ^ 2))` on `DiskHardySpace p` for `0 < p`. -/
noncomputable def compSq (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) : DiskHardySpace p :=
  ofPolydisc (PolydiscHardy.compSq p f.toPolydisc)

@[simp]
theorem compSq_apply_of_mem (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : compSq p f z = f (z ^ 2) := by
  rw [compSq, ofPolydisc_apply,
    PolydiscHardy.compSq_apply_of_mem p f.toPolydisc (mem_unitPolydisc_one_iff.mpr hz),
    apply_eq_toPolydisc]

@[simp]
theorem compSq_apply_of_notMem (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : compSq p f z = 0 := by
  rw [compSq, ofPolydisc_apply,
    PolydiscHardy.compSq_apply_of_notMem p f.toPolydisc (mt mem_unitPolydisc_one_iff.mp hz)]

/-- Global evaluation identity for `DiskHardySpace.compSq`. -/
theorem compSq_apply (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) (z : ℂ) :
    compSq p f z = f (z ^ 2) := by
  rw [compSq, ofPolydisc_apply, PolydiscHardy.compSq_apply, apply_eq_toPolydisc]

@[simp]
theorem toPolydisc_compSq (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) :
    (compSq p f).toPolydisc = PolydiscHardy.compSq p f.toPolydisc :=
  rfl

/-- `DiskHardySpace.compSq` is an isometry for every `0 < p`. -/
@[simp]
theorem norm_compSq (p : ℝ) [Fact (0 < p)] (f : DiskHardySpace p) : ‖compSq p f‖ = ‖f‖ := by
  rw [compSq, norm_ofPolydisc, PolydiscHardy.norm_compSq, ← norm_eq_toPolydisc]

end SquaringDisk

/-! ### Section 4: Power Functions $(1 - z)^{-s}$ for all $0 < p < \infty$ -/

section PowerFunctionsPos

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  left
  have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp [hre]

private lemma norm_one_sub_mul_exp_sq (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_comm Complex.I (θ : ℂ)]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (1 - (r * Real.cos θ - 0 * Real.sin θ)) * (1 - (r * Real.cos θ - 0 * Real.sin θ)) +
        (0 - (r * Real.sin θ + 0 * Real.cos θ)) * (0 - (r * Real.sin θ + 0 * Real.cos θ))
      = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 1 - 2 * r * (1 - 2 * Real.sin (θ / 2) ^ 2) + r ^ 2 * 1 := by rw [hsc, hcos]
    _ = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by ring

private lemma norm_one_sub_mul_exp_ge (r : ℝ) (hr0 : 0 ≤ r) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (r * (2 / Real.pi) ^ 2) * |θ| ^ 2 ≤
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
  have hsin : (1 / Real.pi) * |θ| ≤ |Real.sin (θ / 2)| := by
    have habs : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
        div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2)]
      exact abs_le.mpr hθ
    have h := Real.mul_le_sin (abs_nonneg (θ / 2)) habs
    have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
      rcases le_or_gt 0 (θ / 2) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [hθ.2]))]
      · rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          h0.le (by linarith [hθ.1]))]
    rw [hsin_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    linarith [show 2 / Real.pi * (|θ| / 2) = 1 / Real.pi * |θ| by ring]
  have hsin_sq : (1 / Real.pi) ^ 2 * |θ| ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    simpa only [mul_pow, sq_abs] using
      pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg θ)) hsin 2
  rw [norm_one_sub_mul_exp_sq]
  have h4 : 4 * r * ((1 / Real.pi) ^ 2 * |θ| ^ 2) = r * (2 / Real.pi) ^ 2 * |θ| ^ 2 := by ring
  nlinarith [sq_nonneg (1 - r), mul_le_mul_of_nonneg_left hsin_sq (by linarith : 0 ≤ 4 * r)]

private lemma norm_one_sub_mul_exp_ge_half {r : ℝ} (hr : 1 / 2 ≤ r) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.sqrt (1 / 2) * (2 / Real.pi) * |θ| ≤
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
  set c₀ : ℝ := Real.sqrt (1 / 2) * (2 / Real.pi)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hsq : (c₀ * |θ|) ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
    have h1 := norm_one_sub_mul_exp_ge r (by linarith) θ hθ
    have hc : c₀ ^ 2 = (1 / 2) * (2 / Real.pi) ^ 2 := by
      dsimp [c₀]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [mul_pow, hc]
    nlinarith [sq_nonneg (2 / Real.pi), sq_nonneg |θ|]
  nlinarith [mul_nonneg hc₀_pos.le (abs_nonneg θ),
    _root_.norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))]

private lemma norm_one_sub_mul_exp_le (r : ℝ) (hr1 : r < 1) (θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ (1 - r) + |θ| := by
  have hle_sq :
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ ((1 - r) + |θ|) ^ 2 := by
    rw [norm_one_sub_mul_exp_sq]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ |θ| ^ 2 / 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
      rw [sq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_pow] at h1; linarith
    have hr_le : 4 * r * Real.sin (θ / 2) ^ 2 ≤ |θ| ^ 2 := by
      have h1 : 4 * r * Real.sin (θ / 2) ^ 2 ≤ 4 * 1 * (|θ| ^ 2 / 4) :=
        mul_le_mul (by linarith) hsin (sq_nonneg _) (by positivity)
      linarith
    nlinarith [sub_nonneg.mpr hr1.le, abs_nonneg θ]
  nlinarith [_root_.norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))),
    sub_nonneg.mpr hr1.le, abs_nonneg θ]

private lemma norm_one_sub_cpow_neg_le (s : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(1 - z) ^ (-s)‖ ≤ Real.exp (Real.pi * |s.im|) * ‖1 - z‖ ^ (-s.re) := by
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  rw [Complex.norm_cpow_of_ne_zero hne, Complex.neg_re, Complex.neg_im, mul_neg, div_eq_mul_inv,
    ← Real.exp_neg, neg_neg, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Real.rpow_nonneg (_root_.norm_nonneg _) _)
  calc (1 - z).arg * s.im ≤ |(1 - z).arg * s.im| := le_abs_self _
    _ = |(1 - z).arg| * |s.im| := abs_mul _ _
    _ ≤ Real.pi * |s.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)

private lemma differentiableOn_one_sub_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (-s)) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
    fun _ hz ↦ one_sub_mem_slitPlane_of_mem_ball hz

private lemma continuous_one_sub_cpow_circle {p : ℝ} (hp0 : 0 < p) (s : ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦
      ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p) :=
  (((differentiableOn_one_sub_cpow s).continuousOn.comp_continuous
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
    fun θ ↦ by
      change (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1).norm).rpow_const fun _ ↦ Or.inr hp0.le

private lemma radialMean_one_sub_cpow_le_of_half_le {p : ℝ} (hp : 0 < p) (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1 / p) {r : ℝ} (hr_hi : 1 / 2 ≤ r) (hr1 : r < 1) :
    radialMean p (fun z : ℂ ↦ (1 - z) ^ (-s)) r ≤
      Real.pi⁻¹ * (Real.exp (Real.pi * |s.im|) ^ p *
        (Real.sqrt (1 / 2) * (2 / Real.pi)) ^ (-(s.re * p)) *
        (Real.pi ^ (1 - s.re * p) / (1 - s.re * p))) := by
  set E : ℝ := Real.exp (Real.pi * |s.im|) ^ p
  have hE_pos : 0 < E := by dsimp [E]; positivity
  set α : ℝ := s.re * p
  have hα0 : 0 < α := mul_pos hs0 hp
  have hα1 : α < 1 := by
    have hmul := (mul_lt_mul_iff_of_pos_right hp).mpr hs1
    rwa [one_div_mul_cancel hp.ne'] at hmul
  set c₀ : ℝ := Real.sqrt (1 / 2) * (2 / Real.pi)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hr0 : 0 ≤ r := by linarith
  rw [radialMean_eq_intervalIntegral]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p)
      (2 * Real.pi) := fun θ ↦ by
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hexp]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p =
      ∫ θ in (-Real.pi)..Real.pi,
        ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h; exact h.symm
  rw [hshift]
  have hcont_all := continuous_one_sub_cpow_circle hp s hr0 hr1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (hcont_all.intervalIntegrable _ _) (hcont_all.intervalIntegrable _ _)]
  have hpt_bd : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ≠ 0 →
      ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p ≤
        E * c₀ ^ (-α) * |θ| ^ (-α) := fun θ hθ hθ0 ↦ by
    have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hpt_pow : ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p ≤
        E * ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-α) := by
      calc ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p
          ≤ (Real.exp (Real.pi * |s.im|) *
              ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s.re)) ^ p :=
            Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_one_sub_cpow_neg_le s hz) hp.le
        _ = E * ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-α) := by
            rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (_root_.norm_nonneg _) _),
              ← Real.rpow_mul (_root_.norm_nonneg _)]
            simp only [E, α, neg_mul]
    have hlb : c₀ * |θ| ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ :=
      norm_one_sub_mul_exp_ge_half hr_hi hθ
    calc ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p
        ≤ E * ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-α) := hpt_pow
      _ ≤ E * (c₀ * |θ|) ^ (-α) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (mul_pos hc₀_pos (abs_pos.mpr hθ0)) hlb
            (neg_nonpos.mpr hα0.le)) hE_pos.le
      _ = E * c₀ ^ (-α) * |θ| ^ (-α) := by
          rw [Real.mul_rpow hc₀_pos.le (abs_nonneg θ), mul_assoc]
  have hint_rpow : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (-α)) volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hrpow_eval : ∫ θ in (0 : ℝ)..Real.pi, (E * c₀ ^ (-α)) * θ ^ (-α) =
      E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, show -α + 1 = 1 - α by ring]
  have hne0 : ∀ᵐ θ ∂volume.restrict (Set.Icc (0 : ℝ) Real.pi), θ ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hpos_int : ∫ θ in (0 : ℝ)..Real.pi,
      ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p ≤
      E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)) := by
    rw [← hrpow_eval]
    refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
      (hcont_all.intervalIntegrable _ _) (hint_rpow.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with θ hθ hθ0
    have hle := hpt_bd θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hθ0
    rwa [abs_of_pos (lt_of_le_of_ne hθ.1 hθ0.symm)] at hle
  have hneg_int : ∫ θ in (-Real.pi)..(0 : ℝ),
      ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p ≤
      E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun θ : ℝ ↦ ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p)
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hcomp
    rw [← hcomp, ← hrpow_eval]
    refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
      ((hcont_all.comp continuous_neg).intervalIntegrable _ _) (hint_rpow.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with θ hθ hθ0
    have hle := hpt_bd (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩
      (neg_ne_zero.mpr hθ0)
    simpa [abs_neg, abs_of_pos (lt_of_le_of_ne hθ.1 hθ0.symm)] using hle
  calc (2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(0 : ℝ),
          ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p) +
          ∫ θ in (0 : ℝ)..Real.pi,
          ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-s)‖ ^ p)
      ≤ (2 * Real.pi)⁻¹ * (E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)) +
          E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α))) :=
        mul_le_mul_of_nonneg_left (add_le_add hneg_int hpos_int)
          (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = Real.pi⁻¹ * (E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α))) := by
        field_simp [Real.pi_ne_zero]; ring

/-- For every `0 < p` and every `s : ℂ` with `s.re < 1 / p`, the power function
`z ↦ (1 - z) ^ (-s)` satisfies `SatisfiesHardyBound p`. -/
theorem satisfiesHardyBound_one_sub_cpow_of_re_lt {p : ℝ} (hp : 0 < p) (s : ℂ)
    (hs : s.re < 1 / p) :
    SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z) ^ (-s)) := by
  rw [satisfiesHardyBound_iff]
  have hdiff_s := differentiableOn_one_sub_cpow s
  set E : ℝ := Real.exp (Real.pi * |s.im|) ^ p
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hpt_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(1 - z) ^ (-s)‖ ^ p ≤ E * ‖1 - z‖ ^ (-s.re * p) := fun z hz ↦ by
    calc ‖(1 - z) ^ (-s)‖ ^ p
        ≤ (Real.exp (Real.pi * |s.im|) * ‖1 - z‖ ^ (-s.re)) ^ p :=
          Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_one_sub_cpow_neg_le s hz) hp.le
      _ = E * ‖1 - z‖ ^ (-s.re * p) := by
          rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (_root_.norm_nonneg _) _),
            ← Real.rpow_mul (_root_.norm_nonneg _)]
  have hmean_of_pt : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ C : ℝ,
      (∀ z ∈ Metric.sphere (0 : ℂ) r, ‖(1 - z) ^ (-s)‖ ^ p ≤ C) →
      radialMean p (fun z : ℂ ↦ (1 - z) ^ (-s)) r ≤ C := fun r hr C hC ↦ by
    have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        ‖(1 - (r : ℂ) * PolydiscHardyCore.circleChar θ) ^ (-s)‖ ^ p) :=
      ((hdiff_s.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
          change (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm).rpow_const
        fun _ ↦ Or.inr hp.le
    rw [radialMean_def]
    calc ∫ θ, ‖(1 - (r : ℂ) * PolydiscHardyCore.circleChar θ) ^ (-s)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure
        ≤ ∫ _ : AddCircle (1 : ℝ), C ∂PolydiscHardyCore.unitCircleMeasure :=
          integral_mono
            (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun θ ↦ hC _ (by
              rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hr.1, PolydiscHardyCore.norm_circleChar, mul_one])
      _ = C := by simp [MeasureTheory.probReal_univ]
  rcases le_or_gt s.re 0 with hs0 | hs0
  · refine ⟨E * (2 : ℝ) ^ (-s.re * p), fun r hr ↦ hmean_of_pt r hr _ fun z hz ↦ ?_⟩
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr.2
    have hhi : ‖1 - z‖ ≤ 2 :=
      (norm_sub_le 1 z).trans (by rw [norm_one, hzr]; linarith [hr.2])
    exact (hpt_pow z hz1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (_root_.norm_nonneg _) hhi
        (mul_nonneg (neg_nonneg.mpr hs0) hp.le)) hE_pos.le)
  · set α : ℝ := s.re * p
    have hα0 : 0 < α := mul_pos hs0 hp
    set M_lo : ℝ := E * (1 / 2 : ℝ) ^ (-α)
    set M_hi : ℝ := Real.pi⁻¹ * (E * (Real.sqrt (1 / 2) * (2 / Real.pi)) ^ (-α) *
      (Real.pi ^ (1 - α) / (1 - α)))
    refine ⟨max M_lo M_hi, fun r hr ↦ ?_⟩
    rcases lt_or_ge r (1 / 2) with hr_lo | hr_hi
    · refine (hmean_of_pt r hr M_lo fun z hz ↦ ?_).trans (le_max_left _ _)
      have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr.2
      have hlo : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, hzr] at htri; linarith
      refine (hpt_pow z hz1).trans ?_
      rw [show -s.re * p = -α by dsimp [α]; ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo (neg_nonpos.mpr hα0.le)) hE_pos.le
    · exact (radialMean_one_sub_cpow_le_of_half_le hp s hs0 hs hr_hi hr.2).trans
        (le_max_right _ _)

/-- Sharpness of the power-function threshold for all `0 < p`: whenever `1 / p ≤ α`, the function
`z ↦ (1 - z) ^ (-(α : ℂ))` fails `SatisfiesHardyBound p`. -/
theorem not_satisfiesHardyBound_one_sub_cpow_of_le {p : ℝ} (hp : 0 < p) {α : ℝ}
    (hα : 1 / p ≤ α) :
    ¬ SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z) ^ (-(α : ℂ))) := by
  rintro ⟨M, hM⟩
  have hαp : 1 ≤ α * p := by
    have hmul := mul_le_mul_of_nonneg_right hα hp.le
    rwa [one_div_mul_cancel hp.ne'] at hmul
  set K : ℝ := (2 : ℝ) ^ (1 - α * p)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set δ : ℝ := Real.exp (-((2 * Real.pi) * (max (M / K) 0 + 1)))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, le_max_right (M / K) 0])
  set r : ℝ := 1 - δ
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 1 - r = δ := by dsimp [r]; ring
  have hle : radialMean p (fun z : ℂ ↦ (1 - z) ^ (-(α : ℂ))) r ≤ M := hM r ⟨hr0, hr1⟩
  rw [radialMean_eq_intervalIntegral] at hle
  have hcont_all := continuous_one_sub_cpow_circle hp (α : ℂ) hr0 hr1
  have hsub_ge : K * ∫ θ in (0 : ℝ)..(1 : ℝ), (δ + θ)⁻¹ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(α : ℂ))‖ ^ p := by
    have hge1 : ∫ θ in (0 : ℝ)..(1 : ℝ),
        ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(α : ℂ))‖ ^ p ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(α : ℂ))‖ ^ p := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := (1 : ℝ))
        (c := 2 * Real.pi) (hcont_all.intervalIntegrable _ _) (hcont_all.intervalIntegrable _ _)]
      have hnn : 0 ≤ ∫ θ in (1 : ℝ)..(2 * Real.pi),
          ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(α : ℂ))‖ ^ p :=
        intervalIntegral.integral_nonneg (by linarith [Real.two_le_pi])
          fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
      linarith
    refine le_trans ?_ hge1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuousOn_const.add continuousOn_id).inv₀ fun θ hθ ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hθ
        change δ + θ ≠ 0; linarith [hθ.1]).const_mul K).intervalIntegrable
      (hcont_all.intervalIntegrable _ _) fun θ hθ ↦ ?_
    set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hw_ne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hw_ball)
    have hnorm_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr hw_ne
    have hnorm_le2 : ‖1 - w‖ ≤ 2 :=
      (norm_sub_le 1 w).trans (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hw_ball])
    have hhalf_le1 : ‖1 - w‖ / 2 ≤ 1 := by linarith
    have hexp_cmp : (‖1 - w‖ / 2) ^ (-1 : ℝ) ≤ (‖1 - w‖ / 2) ^ (-(α * p)) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hhalf_le1 (by linarith)
    rw [Real.div_rpow hnorm_pos.le zero_le_two, Real.div_rpow hnorm_pos.le zero_le_two,
      div_le_div_iff₀ (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _)] at hexp_cmp
    have hpow_cmp : K * ‖1 - w‖⁻¹ ≤ ‖(1 - w) ^ (-(α : ℂ))‖ ^ p := by
      rw [← Complex.ofReal_neg, Complex.norm_cpow_real, ← Real.rpow_mul hnorm_pos.le,
        neg_mul]
      have hmul_pow : (2 : ℝ) ^ (-(α * p)) * ‖1 - w‖ ^ (-1 : ℝ) ≤
          (2 : ℝ) ^ (-1 : ℝ) * ‖1 - w‖ ^ (-(α * p)) := by
        simpa only [mul_comm] using hexp_cmp
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos two_pos _
      calc K * ‖1 - w‖⁻¹
          = (2 : ℝ) ^ (1 - α * p) * ‖1 - w‖ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = ((2 : ℝ) ^ (-1 : ℝ))⁻¹ * ((2 : ℝ) ^ (-(α * p)) * ‖1 - w‖ ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one (2 : ℝ), inv_inv, show (1 - α * p : ℝ) = 1 + -(α * p) by ring,
                Real.rpow_add two_pos, Real.rpow_one, mul_assoc]
        _ ≤ ((2 : ℝ) ^ (-1 : ℝ))⁻¹ * ((2 : ℝ) ^ (-1 : ℝ) * ‖1 - w‖ ^ (-(α * p))) :=
              mul_le_mul_of_nonneg_left hmul_pow (inv_nonneg.mpr h2_pos.le)
        _ = ‖1 - w‖ ^ (-(α * p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ h2_pos.ne', one_mul]
    have hbd := norm_one_sub_mul_exp_le r hr1 θ
    rw [h1r, abs_of_nonneg hθ.1] at hbd
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hnorm_pos hbd) hK_pos.le).trans hpow_cmp
  have hint_eval : ∫ θ in (0 : ℝ)..(1 : ℝ), (δ + θ)⁻¹ = Real.log ((δ + 1) / δ) := by
    have hcomp := intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x⁻¹) δ
      (a := (0 : ℝ)) (b := 1)
    rw [add_zero] at hcomp; rw [hcomp, integral_inv_of_pos hδ_pos (by linarith)]
  have hlog_gt : (2 * Real.pi) * (max (M / K) 0 + 1) < Real.log ((δ + 1) / δ) := by
    have h2 : Real.log (1 / δ) = (2 * Real.pi) * (max (M / K) 0 + 1) := by
      rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    rw [← h2]
    exact Real.log_lt_log (one_div_pos.mpr hδ_pos) (div_lt_div_of_pos_right (by linarith) hδ_pos)
  have hM_lt : max (M / K) 0 + 1 < M / K := by
    have h1 : (2 * Real.pi)⁻¹ * (K * ((2 * Real.pi) * (max (M / K) 0 + 1))) < M := by
      calc (2 * Real.pi)⁻¹ * (K * ((2 * Real.pi) * (max (M / K) 0 + 1)))
          < (2 * Real.pi)⁻¹ * (K * Real.log ((δ + 1) / δ)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlog_gt hK_pos)
              (inv_pos.mpr Real.two_pi_pos)
        _ = (2 * Real.pi)⁻¹ * (K * ∫ θ in (0 : ℝ)..(1 : ℝ), (δ + θ)⁻¹) := by rw [hint_eval]
        _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(α : ℂ))‖ ^ p :=
            mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr Real.two_pi_pos.le)
        _ ≤ M := hle
    have h2 : K * (max (M / K) 0 + 1) < M := by
      rwa [show (2 * Real.pi)⁻¹ * (K * ((2 * Real.pi) * (max (M / K) 0 + 1))) =
        ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (K * (max (M / K) 0 + 1)) by ring,
        inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at h1
    exact (lt_div_iff₀' hK_pos).mpr h2
  linarith [le_max_left (M / K) 0]

/-- Canonical power function `z ↦ (1 - z) ^ (-s)` in `DiskHardySpace p` for any `0 < p` and
`s.re < 1 / p`. -/
noncomputable def powerSubOneOfPos (p : ℝ) (hp : 0 < p) (s : ℂ) (hs : s.re < 1 / p) :
    DiskHardySpace p :=
  mkOfDifferentiableOn (fun z : ℂ ↦ (1 - z) ^ (-s))
    (by exact differentiableOn_one_sub_cpow s)
    (satisfiesHardyBound_one_sub_cpow_of_re_lt hp s hs)

@[simp]
theorem powerSubOneOfPos_apply_of_mem (p : ℝ) (hp : 0 < p) (s : ℂ) (hs : s.re < 1 / p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    powerSubOneOfPos p hp s hs z = (1 - z) ^ (-s) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem powerSubOneOfPos_apply_of_notMem (p : ℝ) (hp : 0 < p) (s : ℂ) (hs : s.re < 1 / p)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    powerSubOneOfPos p hp s hs z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ hz

private lemma satisfiesHardyBound_inv_one_sub_iff_cpow (p : ℝ) :
    SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z)⁻¹) ↔
      SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z) ^ (-(1 : ℂ))) := by
  have heq : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      radialMean p (fun z : ℂ ↦ (1 - z)⁻¹) r =
        radialMean p (fun z : ℂ ↦ (1 - z) ^ (-(1 : ℂ))) r := fun r hr ↦ by
    rw [radialMean_def, radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [Complex.cpow_neg_one]
  rw [satisfiesHardyBound_iff, satisfiesHardyBound_iff]
  constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨M, fun r hr ↦ ?_⟩
  · rw [← heq r hr]; exact hM r hr
  · rw [heq r hr]; exact hM r hr

/-- Membership of `z ↦ (1 - z)⁻¹` in `H^p(𝔻)` (`0 < p`) holds if and only if `p < 1`. -/
theorem satisfiesHardyBound_inv_one_sub_iff {p : ℝ} (hp : 0 < p) :
    SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z)⁻¹) ↔ p < 1 := by
  rw [satisfiesHardyBound_inv_one_sub_iff_cpow]
  constructor
  · intro hb
    by_contra hge
    have h1p : (1 : ℝ) / p ≤ 1 := (div_le_one hp).mpr (not_lt.mp hge)
    exact not_satisfiesHardyBound_one_sub_cpow_of_le hp h1p (by simpa using hb)
  · intro hp1
    refine satisfiesHardyBound_one_sub_cpow_of_re_lt hp 1 ?_
    simpa only [Complex.one_re] using one_lt_one_div hp hp1

end PowerFunctionsPos

end Complex.DiskHardySpace

namespace PolydiscHardy

section PowerFunctionsPolydisc

/-- Canonical power function `z ↦ (1 - z 0) ^ (-s)` in `PolydiscHardy p 1` for `[Fact (0 < p)]`
and `s.re < 1 / p`. -/
noncomputable def powerSubOne (p : ℝ) [Fact (0 < p)] (s : ℂ) (hs : s.re < 1 / p) :
    PolydiscHardy p 1 :=
  (Complex.DiskHardySpace.powerSubOneOfPos p Fact.out s hs).toPolydisc

@[simp]
theorem powerSubOne_apply_of_mem (p : ℝ) [Fact (0 < p)] (s : ℂ) (hs : s.re < 1 / p)
    {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    powerSubOne p s hs z = (1 - z 0) ^ (-s) := by
  have hz' : z 0 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (mem_unitPolydisc_iff.mp hz) 0
  have hzf : z = fun _ : Fin 1 ↦ z 0 := by ext i; fin_cases i; rfl
  rw [powerSubOne, hzf, ← Complex.DiskHardySpace.apply_eq_toPolydisc,
    Complex.DiskHardySpace.powerSubOneOfPos_apply_of_mem p Fact.out s hs hz']

@[simp]
theorem powerSubOne_apply_of_notMem (p : ℝ) [Fact (0 < p)] (s : ℂ) (hs : s.re < 1 / p)
    {z : Fin 1 → ℂ} (hz : z ∉ unitPolydisc 1) :
    powerSubOne p s hs z = 0 :=
  (powerSubOne p s hs).eq_zero_of_notMem hz

/-- Characterization of `SatisfiesPolydiscHardyBound p 1` for `z ↦ (1 - z 0)⁻¹`: it holds for
`0 < p` if and only if `p < 1`. -/
theorem satisfiesPolydiscHardyBound_inv_one_sub_iff {p : ℝ} (hp : 0 < p) :
    SatisfiesPolydiscHardyBound p 1 (fun z : Fin 1 → ℂ ↦ (1 - z 0)⁻¹) ↔ p < 1 := by
  rw [← Complex.DiskHardySpace.satisfiesHardyBound_iff_polydisc p (fun w ↦ (1 - w)⁻¹)]
  exact Complex.DiskHardySpace.satisfiesHardyBound_inv_one_sub_iff hp

end PowerFunctionsPolydisc

end PolydiscHardy

/-! ### Section 5: Boundary Limit for $\varphi(z) / (1 - z)$ ($0 < p < 1$) -/

namespace Complex.DiskHardySpace

section BoundaryLimit

private lemma intervalIntegrable_abs_rpow_neg {p : ℝ} (hp1 : p < 1) :
    IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ (-p)) volume (-Real.pi) Real.pi := by
  have hint0 : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (-p)) volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpos : IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ (-p)) volume 0 Real.pi := by
    refine hint0.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_pos hθ.1]
  have hneg : IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ (-p)) volume (-Real.pi) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (f := fun θ : ℝ ↦ |θ| ^ (-p))).mp hpos
    simpa only [neg_zero, abs_neg] using h.symm
  exact hneg.trans hpos

private lemma ae_mem_Ioc_ne_zero :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ θ ≠ 0 := by
  have hmem : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      θ ∈ Set.Ioc (-Real.pi) Real.pi := ae_restrict_mem measurableSet_Ioc
  have hne : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), θ ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  exact hmem.and hne

private lemma continuous_exp_I_mul_ofReal :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma mul_exp_mem_closedBall {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr0, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

private lemma one_sub_mul_exp_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball (by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1))

private lemma one_sub_exp_ne_zero_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) :
    (1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
  have hlb := norm_one_sub_mul_exp_ge_half (r := 1) (by norm_num) hθ
  simp only [Complex.ofReal_one, one_mul] at hlb
  have hpos : 0 < Real.sqrt (1 / 2) * (2 / Real.pi) * |θ| :=
    mul_pos (by positivity) (abs_pos.mpr hθ0)
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le hpos hlb).ne'

/-- **Boundary radial-mean limit for $\varphi(z) / (1 - z)$ ($0 < p < 1$)**: for any
`0 < p < 1` and any function `φ : ℂ → ℂ` continuous on `Metric.closedBall (0 : ℂ) 1`,
the radial $p$-th means of `z ↦ φ z / (1 - z)` converge as `r → 1⁻` to
`(2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖φ (exp (I * θ)) / (1 - exp (I * θ))‖ ^ p`. -/
theorem tendsto_radialMean_continuous_div_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ (Metric.closedBall (0 : ℂ) 1)) :
    Tendsto (fun r : ℝ ↦ radialMean p (fun z ↦ φ z / (1 - z)) r) (𝓝[<] (1 : ℝ))
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ‖φ (Complex.exp (Complex.I * (θ : ℂ))) /
          (1 - Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)) := by
  let F : ℝ → ℝ → ℝ := fun r θ ↦
    ‖φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
      (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
  let Flim : ℝ → ℝ := fun θ ↦
    ‖φ (Complex.exp (Complex.I * (θ : ℂ))) / (1 - Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
  have hmean_eq : ∀ r : ℝ,
      radialMean p (fun z ↦ φ z / (1 - z)) r =
        (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, F r θ := fun r ↦ by
    rw [radialMean_eq_intervalIntegral]
    congr 1
    have hper : Function.Periodic (F r) (2 * Real.pi) :=
      exp_I_mul_periodic r p (fun z ↦ φ z / (1 - z))
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    exact h.symm
  simp_rw [hmean_eq]
  refine tendsto_const_nhds.mul ?_
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp_rw [intervalIntegral.integral_of_le hpi_le]
  set c₀ : ℝ := Real.sqrt (1 / 2) * (2 / Real.pi)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hφ
  set C : ℝ := max M 0 ^ p * c₀ ^ (-p)
  let bound : ℝ → ℝ := fun θ ↦ C * |θ| ^ (-p)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    have h1 : IntervalIntegrable bound volume (-Real.pi) Real.pi :=
      (intervalIntegrable_abs_rpow_neg hp1).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mp h1
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hcont_r : Continuous (F r) := by
      have hφ_circ : Continuous (fun θ : ℝ ↦ φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        hφ.comp_continuous (continuous_const.mul continuous_exp_I_mul_ofReal)
          (mul_exp_mem_closedBall hr0 hr.2.le)
      have hden : Continuous (fun θ : ℝ ↦
          (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
        continuous_const.sub (continuous_const.mul continuous_exp_I_mul_ofReal)
      exact ((hφ_circ.div hden (one_sub_mul_exp_ne_zero hr0 hr.2)).norm).rpow_const
        fun _ ↦ Or.inr hp0.le
    exact hcont_r.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    filter_upwards [ae_mem_Ioc_ne_zero] with θ ⟨hθ_ioc, hθ0⟩
    have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := Set.Ioc_subset_Icc_self hθ_ioc
    have hmem : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 :=
      mul_exp_mem_closedBall hr0 hr.2.le θ
    have hnum_le : ‖φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤ max M 0 ^ p :=
      Real.rpow_le_rpow (_root_.norm_nonneg _) ((hM _ hmem).trans (le_max_left _ _)) hp0.le
    have hden_lb : c₀ * |θ| ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ :=
      norm_one_sub_mul_exp_ge_half hr.1.le hθ_icc
    have hden_le : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) ≤
        c₀ ^ (-p) * |θ| ^ (-p) := by
      calc ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p)
          ≤ (c₀ * |θ|) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hc₀_pos (abs_pos.mpr hθ0)) hden_lb
              (neg_nonpos.mpr hp0.le)
        _ = c₀ ^ (-p) * |θ| ^ (-p) := Real.mul_rpow hc₀_pos.le (abs_nonneg θ)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    dsimp only [F, bound, C]
    rw [norm_div, div_eq_mul_inv,
      Real.mul_rpow (_root_.norm_nonneg _) (inv_nonneg.mpr (_root_.norm_nonneg _)),
      Real.inv_rpow (_root_.norm_nonneg _), ← Real.rpow_neg (_root_.norm_nonneg _), mul_assoc]
    exact mul_le_mul hnum_le hden_le (Real.rpow_nonneg (_root_.norm_nonneg _) _)
      (Real.rpow_nonneg (le_max_right M 0) p)
  · filter_upwards [ae_mem_Ioc_ne_zero] with θ ⟨hθ_ioc, hθ0⟩
    have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := Set.Ioc_subset_Icc_self hθ_ioc
    have hden_ne : (1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
      one_sub_exp_ne_zero_of_mem_Icc hθ_icc hθ0
    have hexp_mem : Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa only [Complex.ofReal_one, one_mul] using mul_exp_mem_closedBall zero_le_one le_rfl θ
    have harg : Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝[Metric.closedBall (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
            (𝓝 (1 : ℝ)) (𝓝 (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
          ((Complex.continuous_ofReal.mul continuous_const).tendsto 1)
        simpa only [Complex.ofReal_one, one_mul] using h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact mul_exp_mem_closedBall hr.1.le hr.2.le θ
    have hnum_tend : Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (𝓝[<] (1 : ℝ)) (𝓝 (φ (Complex.exp (Complex.I * (θ : ℂ))))) :=
      (hφ _ hexp_mem).tendsto.comp harg
    have hden_tend : Tendsto (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)))) := by
      have h1 : Tendsto (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          (𝓝 (1 : ℝ)) (𝓝 ((1 : ℂ) - ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).tendsto 1
      simpa only [Complex.ofReal_one, one_mul] using h1.mono_left nhdsWithin_le_nhds
    have hdiv_tend := hnum_tend.div hden_tend hden_ne
    exact ((continuous_id.rpow_const (p := p) fun _ ↦ Or.inr hp0.le).tendsto _).comp hdiv_tend.norm

/-- Strict positivity of the boundary integral
`∫ θ in (-Real.pi)..Real.pi, ‖1 - Complex.exp (Complex.I * θ)‖ ^ (-p)` for `0 < p < 1`. -/
theorem integral_norm_one_sub_exp_rpow_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ∫ θ in (-Real.pi)..Real.pi,
      ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) := by
  set f : ℝ → ℝ := fun θ ↦ ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p)
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  set c₀ : ℝ := Real.sqrt (1 / 2) * (2 / Real.pi)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (((continuous_const.sub continuous_exp_I_mul_ofReal).norm.measurable).pow
      measurable_const).aestronglyMeasurable
  have hdom_int : Integrable (fun θ : ℝ ↦ c₀ ^ (-p) * |θ| ^ (-p))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mp
      ((intervalIntegrable_abs_rpow_neg hp1).const_mul (c₀ ^ (-p)))
  have hfi : IntervalIntegrable f volume (-Real.pi) Real.pi := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr ?_
    refine hdom_int.mono' hf_meas ?_
    filter_upwards [ae_mem_Ioc_ne_zero] with θ ⟨hθ_ioc, hθ0⟩
    have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := Set.Ioc_subset_Icc_self hθ_ioc
    have hlb : c₀ * |θ| ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ := by
      simpa only [Complex.ofReal_one, one_mul] using
        norm_one_sub_mul_exp_ge_half (r := 1) (by norm_num) hθ_icc
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    calc f θ ≤ (c₀ * |θ|) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hc₀_pos (abs_pos.mpr hθ0)) hlb
            (neg_nonpos.mpr hp0.le)
      _ = c₀ ^ (-p) * |θ| ^ (-p) := Real.mul_rpow hc₀_pos.le (abs_nonneg θ)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _) hfi]
  refine ⟨by linarith [Real.pi_pos], ?_⟩
  have hsub : Set.Ioo (0 : ℝ) Real.pi ⊆ Function.support f ∩ Set.Ioc (-Real.pi) Real.pi := by
    intro θ hθ
    have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    have hne := one_sub_exp_ne_zero_of_mem_Icc hθ_icc hθ.1.ne'
    refine ⟨Function.mem_support.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) (-p)).ne',
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩⟩
  exact ((Measure.measure_Ioo_pos volume).mpr Real.pi_pos).trans_le (measure_mono hsub)

end BoundaryLimit

end Complex.DiskHardySpace
