module

public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation.Basic
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation.Sharpness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spatial Lift and Interpolation Helpers for Parabolic Continuation

Provides self-contained spatial lifting, Hölder interpolation, and uniform lattice-bump
derivative bounds used by the parabolic continuation proof modules without importing
`ParabolicEllipticSchauder.NeumannSpaces`:

* `TauCeti.PDE.pcRpowInterpBound`: $C^0$/Lipschitz-to-$C^\delta$ interpolation at scale $s > 0$.
* `TauCeti.PDE.pcLatticeBumpConst`, `TauCeti.PDE.one_le_pcLatticeBumpConst`, and
  `TauCeti.PDE.norm_fderiv*_pcLatticeBump_le`: uniform $C^3$ bounds for `TauCeti.latticeBump n`.
* `TauCeti.PDE.pcHolderWith_of_norm_sub_le_rpow`, `TauCeti.PDE.pcLiftSpatialHolder`, and
  `TauCeti.PDE.pcLiftSpatialC2`: time-independent spatial lifts into `HolderSpace` and
  `ParabolicC2HolderSpace`.

## Main declarations

* `TauCeti.PDE.pcRpowInterpBound`: `C^0`/Lipschitz-to-`C^δ` interpolation at scale `s > 0`.
* `TauCeti.PDE.pcLatticeBumpConst`, `TauCeti.PDE.one_le_pcLatticeBumpConst`, and
  `TauCeti.PDE.norm_fderiv*_pcLatticeBump_le`: uniform `C^3` derivative bounds for `latticeBump n`.
* `TauCeti.PDE.pcHolderWith_of_norm_sub_le_rpow`, `TauCeti.PDE.pcLiftSpatialHolder`, and
  `TauCeti.PDE.pcLiftSpatialC2`: time-independent spatial lifts into `HolderSpace` and
  `ParabolicC2HolderSpace` with norm bounds.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

/-! ### Section 1: Hölder interpolation and uniform lattice-bump derivative bounds -/

section LatticeAndInterpolation

/-- Elementary $C^0$/Lipschitz-to-$C^\delta$ interpolation at scale $s > 0$. -/
theorem pcRpowInterpBound {δ s A d val : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hs : 0 < s) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hlip : val ≤ A * s⁻¹ * d) (hsup : val ≤ 2 * A) :
    val ≤ 2 * A * s⁻¹ ^ δ * d ^ δ := by
  have hrpow_eq : (d / s) ^ δ = s⁻¹ ^ δ * d ^ δ := by
    rw [div_eq_mul_inv, Real.mul_rpow hd (inv_nonneg.mpr hs.le), mul_comm]
  rcases le_or_gt d s with hle | hgt
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · rw [mul_zero] at hlip
      exact hlip.trans (by positivity)
    · have hfrac_pos : 0 < d / s := div_pos hd_pos hs
      have hfrac_le : d / s ≤ 1 := (div_le_one hs).mpr hle
      have hpow : d / s ≤ (d / s) ^ δ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hfrac_pos hfrac_le hδ₁
      calc val ≤ A * s⁻¹ * d := hlip
        _ = A * (d / s) := by rw [div_eq_mul_inv]; ring
        _ ≤ A * (d / s) ^ δ := mul_le_mul_of_nonneg_left hpow hA
        _ ≤ 2 * A * (d / s) ^ δ := by
            have hnn : 0 ≤ (d / s) ^ δ := Real.rpow_nonneg hfrac_pos.le _
            nlinarith
        _ = 2 * A * s⁻¹ ^ δ * d ^ δ := by rw [hrpow_eq]; ring
  · have hge : 1 ≤ d / s := (one_le_div hs).mpr hgt.le
    have hpow : 1 ≤ (d / s) ^ δ := Real.one_le_rpow hge hδ₀.le
    calc val ≤ 2 * A := hsup
      _ = 2 * A * 1 := by ring
      _ ≤ 2 * A * (d / s) ^ δ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * A * s⁻¹ ^ δ * d ^ δ := by rw [hrpow_eq]; ring

private lemma exists_pcLatticeBumpConst (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (latticeBump n) x‖ ≤ B) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fderiv ℝ (latticeBump n)) x‖ ≤ B) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (latticeBump n))) x‖ ≤ B) := by
  have hcs : HasCompactSupport (latticeBump n) := hasCompactSupport_latticeBump
  have hcd : ContDiff ℝ ∞ (latticeBump n) := contDiff_latticeBump
  have h1_cd : ContDiff ℝ ∞ (fderiv ℝ (latticeBump n)) := hcd.fderiv_right (by simp)
  have h2_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (latticeBump n))) := h1_cd.fderiv_right (by simp)
  have h3_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ (latticeBump n)))) :=
    h2_cd.fderiv_right (by simp)
  obtain ⟨B₁, hB₁⟩ := h1_cd.continuous.bounded_above_of_compact_support (hcs.fderiv ℝ)
  obtain ⟨B₂, hB₂⟩ := h2_cd.continuous.bounded_above_of_compact_support ((hcs.fderiv ℝ).fderiv ℝ)
  obtain ⟨B₃, hB₃⟩ := h3_cd.continuous.bounded_above_of_compact_support
    (((hcs.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  refine ⟨max 1 (max B₁ (max B₂ B₃)), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hB₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB₂ x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hB₃ x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Uniform dimensional constant $\ge 1$ bounding the first three derivatives of `latticeBump n`. -/
def pcLatticeBumpConst (n : ℕ) : ℝ :=
  Classical.choose (exists_pcLatticeBumpConst n)

/-- Lower bound `1 ≤ pcLatticeBumpConst n`. -/
theorem one_le_pcLatticeBumpConst (n : ℕ) : 1 ≤ pcLatticeBumpConst n :=
  (Classical.choose_spec (exists_pcLatticeBumpConst n)).1

/-- Uniform first-derivative bound `‖fderiv ℝ (latticeBump n) x‖ ≤ pcLatticeBumpConst n`. -/
theorem norm_fderiv_pcLatticeBump_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (latticeBump n) x‖ ≤ pcLatticeBumpConst n :=
  (Classical.choose_spec (exists_pcLatticeBumpConst n)).2.1 x

/-- Uniform second-derivative bound for `latticeBump n` via `pcLatticeBumpConst n`. -/
theorem norm_fderiv_fderiv_pcLatticeBump_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (latticeBump n)) x‖ ≤ pcLatticeBumpConst n :=
  (Classical.choose_spec (exists_pcLatticeBumpConst n)).2.2.1 x

/-- Uniform third-derivative bound for `latticeBump n` via `pcLatticeBumpConst n`. -/
theorem norm_fderiv3_pcLatticeBump_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (latticeBump n))) x‖ ≤ pcLatticeBumpConst n :=
  (Classical.choose_spec (exists_pcLatticeBumpConst n)).2.2.2 x

end LatticeAndInterpolation

/-! ### Section 2: Spatial Hölder and `ParabolicC2HolderSpace` lifts -/

section SpatialLifts

variable {n : ℕ}

private local instance instNormedGrad (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance instNormedSpaceGrad (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance instNormedHess (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance instNormedSpaceHess (n : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

/-- Convenience criterion for `HolderWith` from a pointwise `‖f a - f b‖ ≤ C * dist a b ^ α`
bound. -/
theorem pcHolderWith_of_norm_sub_le_rpow {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {α : ℝ≥0} {f : X → Y} {C : ℝ≥0}
    (h : ∀ a b, ‖f a - f b‖ ≤ (C : ℝ) * dist a b ^ (α : ℝ)) : HolderWith C α f := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h a b)

/-- Lift a bounded `α`-Hölder spatial field on `ℝⁿ` to a time-independent `HolderSpace` field
on `slab 0 τ`. -/
def pcLiftSpatialHolder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M) (hK : HolderWith K α F) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y :=
  let gBCF : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ F p.val.space)
      (hF_cont.comp ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
        continuous_subtypeVal)) M
      fun p ↦ hM p.val.space
  have hgH : HolderWith K α (gBCF : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → Y) := by
    intro p q
    have h1 := hK p.val.space q.val.space
    have h2 : edist p.val.space q.val.space ≤ edist p q := by
      have hlip := lipschitzWith_slabSpace (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ) p q
      simpa using hlip
    have h3 : edist p.val.space q.val.space ^ (α : ℝ) ≤ edist p q ^ (α : ℝ) :=
      ENNReal.rpow_le_rpow h2 α.coe_nonneg
    exact h1.trans (by gcongr)
  HolderSpace.ofBoundedContinuousFunction gBCF hgH.memHolder

/-- Pointwise evaluation of `pcLiftSpatialHolder`. -/
@[simp] theorem pcLiftSpatialHolder_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M) (hK : HolderWith K α F)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    pcLiftSpatialHolder F M K hF_cont hM hK p = F p.val.space := by
  simp [pcLiftSpatialHolder]

/-- Norm bound `‖pcLiftSpatialHolder F M K ...‖ ≤ M + K`. -/
theorem norm_pcLiftSpatialHolder_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hM0 : 0 ≤ M) (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M)
    (hK : HolderWith K α F) :
    ‖pcLiftSpatialHolder (τ := τ) F M K hF_cont hM hK‖ ≤ M + K := by
  refine HolderSpace.norm_le_of_norm_le_of_holderWith hM0
    (fun p ↦ by rw [pcLiftSpatialHolder_apply]; exact hM _) fun p q ↦ ?_
  rw [pcLiftSpatialHolder_apply, pcLiftSpatialHolder_apply]
  have h1 := hK p.val.space q.val.space
  have h2 : edist p.val.space q.val.space ≤ edist p q := by
    simpa using lipschitzWith_slabSpace (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ) p q
  have h3 : edist p.val.space q.val.space ^ (α : ℝ) ≤ edist p q ^ (α : ℝ) :=
    ENNReal.rpow_le_rpow h2 α.coe_nonneg
  exact h1.trans (by gcongr)

/-- Lift a bounded spatial $C^{2,\alpha}$ cutoff $\zeta : \mathbb{R}^n \to \mathbb{R}$ with
$|\zeta| \le 1$ to a time-independent element of `ParabolicC2HolderSpace`. -/
def pcLiftSpatialC2 {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  ParabolicC2HolderSpace.mk
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.val.space)
      (hcd.continuous.comp ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
        continuous_subtypeVal))
      1 fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.val.space)
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ fderiv ℝ ζ p.val.space)
      ((hcd.continuous_fderiv (by norm_num)).comp
        ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp continuous_subtypeVal))
      M fun p ↦ hD1 p.val.space)
    (pcLiftSpatialHolder (fderiv ℝ (fderiv ℝ ζ)) M ⟨M, hM⟩
      ((hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
      hD2
      (pcHolderWith_of_norm_sub_le_rpow fun a b ↦ by rw [dist_eq_norm]; exact hH2 a b))
    0
    (fun t x ↦ by
      have hfun :
          (fun y ↦ BoundedContinuousFunction.ofNormedAddCommGroup
            (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.val.space)
            (hcd.continuous.comp ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
              continuous_subtypeVal))
            1 (fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.val.space) (slabMk y t)) = ζ := by
        funext y; simp [space_slabMk]
      rw [hfun]
      simpa [space_slabMk] using (hcd.differentiable (by norm_num) x).hasFDerivAt)
    (fun t x ↦ by
      have hfun :
          (fun y ↦ BoundedContinuousFunction.ofNormedAddCommGroup
            (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ fderiv ℝ ζ p.val.space)
            ((hcd.continuous_fderiv (by norm_num)).comp
              ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp continuous_subtypeVal))
            M (fun p ↦ hD1 p.val.space) (slabMk y t)) = fderiv ℝ ζ := by
        funext y; simp [space_slabMk]
      rw [hfun]
      convert ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
        using 1
      exact (pcLiftSpatialHolder_apply (α := α) (τ := τ) (fderiv ℝ (fderiv ℝ ζ)) M ⟨M, hM⟩
        ((hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
        hD2 (pcHolderWith_of_norm_sub_le_rpow fun a b ↦ by rw [dist_eq_norm]; exact hH2 a b)
        (slabMk x t)).trans (by rw [space_slabMk]))
    (fun x t ↦ by
      have hfun :
          timeExtension hτ.le
            (BoundedContinuousFunction.ofNormedAddCommGroup
              (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.val.space)
              (hcd.continuous.comp ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
                continuous_subtypeVal))
              1 (fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.val.space)) x =
            fun _ ↦ ζ x := by
        funext s; simp [timeExtension_def, space_slabMk]
      rw [hfun]
      simpa using hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) τ) (ζ x))

/-- Pointwise value evaluation of `pcLiftSpatialC2`. -/
@[simp] theorem pcLiftSpatialC2_apply {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2 p = ζ p.val.space := by
  simp [pcLiftSpatialC2]

/-- Spatial Fréchet derivative evaluation of `pcLiftSpatialC2`. -/
@[simp] theorem spatialFDerivL_pcLiftSpatialC2 {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    spatialFDerivL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2) p = fderiv ℝ ζ p.val.space := by
  simp [pcLiftSpatialC2]

/-- Time derivative of time-independent `pcLiftSpatialC2` vanishes identically. -/
@[simp] theorem timeDerivL_pcLiftSpatialC2 {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    timeDerivL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2) = 0 := by
  simp [pcLiftSpatialC2]

/-- Spatial second-derivative `HolderSpace` norm bound `‖D²(pcLiftSpatialC2 ...)‖ ≤ 2 * M`. -/
theorem norm_spatialSecondFDerivL_pcLiftSpatialC2_le {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖spatialSecondFDerivL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 2 * M := by
  rw [pcLiftSpatialC2, spatialSecondFDerivL_mk]
  exact (norm_pcLiftSpatialHolder_le _ _ _ hM _ _ _).trans (by
    change M + M ≤ 2 * M; linarith)

/-- `ParabolicC2HolderSpace` norm bound `‖pcLiftSpatialC2 ...‖ ≤ 1 + 3 * M`. -/
theorem norm_pcLiftSpatialC2_le {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2‖ ≤ 1 + 3 * M := by
  have hval : ‖valueL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 1 := by
    rw [pcLiftSpatialC2, valueL_mk]
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun p ↦ by
      simpa [Real.norm_eq_abs] using hζ p.val.space
  have hgrad : ‖spatialFDerivL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ M := by
    rw [pcLiftSpatialC2, spatialFDerivL_mk]
    exact (BoundedContinuousFunction.norm_le hM).mpr fun p ↦ by simpa using hD1 p.val.space
  have hhess := norm_spatialSecondFDerivL_pcLiftSpatialC2_le hτ ζ M hM hcd hζ hD1 hD2 hH2
  have htd : ‖timeDerivL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ = 0 := by
    rw [timeDerivL_pcLiftSpatialC2, norm_zero]
  rw [ParabolicC2HolderSpace.norm_eq]
  linarith

/-- `HolderSpace α` norm bound for `valueHolderL hα₁.le (pcLiftSpatialC2 ...)`. -/
theorem norm_valueHolderL_pcLiftSpatialC2_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖valueHolderL hα₁.le (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤
      1 + 2 * max 1 M := by
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := 1)
    (K := ⟨2 * max 1 M, by positivity⟩) zero_le_one ?_ ?_).trans_eq (by rfl)
  · intro p
    simpa [valueHolderL_apply, pcLiftSpatialC2_apply, Real.norm_eq_abs] using hζ p.val.space
  · refine pcHolderWith_of_norm_sub_le_rpow fun p q ↦ ?_
    simp only [valueHolderL_apply, pcLiftSpatialC2_apply]
    have hsp : ‖p.val.space - q.val.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.val q.val
    have hsp_pow : ‖p.val.space - q.val.space‖ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg
    have hmv : ‖ζ p.val.space - ζ q.val.space‖ ≤ M * ‖p.val.space - q.val.space‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hcd.differentiable (by norm_num) x) (fun x _ ↦ hD1 x)
        (mem_univ q.val.space) (mem_univ p.val.space)
    have hlip : ‖ζ p.val.space - ζ q.val.space‖ ≤
        max 1 M * (1 : ℝ)⁻¹ * ‖p.val.space - q.val.space‖ := by
      rw [inv_one, mul_one]
      exact hmv.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) (norm_nonneg _))
    have hsup : ‖ζ p.val.space - ζ q.val.space‖ ≤ 2 * max 1 M := by
      rw [Real.norm_eq_abs]
      have h1 : |ζ p.val.space - ζ q.val.space| ≤ |ζ p.val.space| + |ζ q.val.space| := abs_sub _ _
      linarith [hζ p.val.space, hζ q.val.space, le_max_left 1 M]
    have hi := pcRpowInterpBound (show (0 : ℝ) < (α : ℝ) from hα₀)
      (show (α : ℝ) ≤ 1 from hα₁.le) one_pos (by positivity) (norm_nonneg _) hlip hsup
    rw [inv_one, Real.one_rpow, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hsp_pow (by positivity))

/-- `HolderSpace α` norm bound for `spatialFDerivHolderL hα₁.le (pcLiftSpatialC2 ...)`. -/
theorem norm_spatialFDerivHolderL_pcLiftSpatialC2_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖spatialFDerivHolderL hα₁.le (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 3 * M := by
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := M)
    (K := ⟨2 * M, by positivity⟩) hM ?_ ?_).trans_eq (by change M + 2 * M = 3 * M; ring)
  · intro p
    simpa [spatialFDerivHolderL_apply, spatialFDerivL_pcLiftSpatialC2] using hD1 p.val.space
  · refine pcHolderWith_of_norm_sub_le_rpow fun p q ↦ ?_
    simp only [spatialFDerivHolderL_apply, spatialFDerivL_pcLiftSpatialC2]
    have hsp : ‖p.val.space - q.val.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.val q.val
    have hsp_pow : ‖p.val.space - q.val.space‖ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg
    have hmv : ‖fderiv ℝ ζ p.val.space - fderiv ℝ ζ q.val.space‖ ≤
      M * ‖p.val.space - q.val.space‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (fun x _ ↦ hD2 x) (mem_univ q.val.space) (mem_univ p.val.space)
    have hlip : ‖fderiv ℝ ζ p.val.space - fderiv ℝ ζ q.val.space‖ ≤
        M * (1 : ℝ)⁻¹ * ‖p.val.space - q.val.space‖ := by
      simpa using hmv
    have hsup : ‖fderiv ℝ ζ p.val.space - fderiv ℝ ζ q.val.space‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hD1 p.val.space, hD1 q.val.space])
    have hi := pcRpowInterpBound (show (0 : ℝ) < (α : ℝ) from hα₀)
      (show (α : ℝ) ≤ 1 from hα₁.le) one_pos hM (norm_nonneg _) hlip hsup
    rw [inv_one, Real.one_rpow, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hsp_pow (by positivity))

end SpatialLifts

end TauCeti.PDE
