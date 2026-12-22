module

public import
PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SpatialBootstrapCommon
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.TimeBootstrapHelpers
public import TauCeti.Analysis.PDE.Parabolic.Holder.Translation

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Space-Time PDE Hierarchy and Commutation for the Spatial Bootstrap

Provides the space-time derivative commutation on open sets, the `ΦStep` time-differentiated
forcing, and the `LowerGrid` / `lowerPDEForcing` recursive space-time PDE hierarchy shared by
the interior and boundary spatial regularity bootstrap modules:

1. `BootJet4`, `jet4Of`, `bootJetOf`, and `ParabolicC2HolderSpace` bounds on `jet4Of`.
2. `timeDeriv_jet_comm_open`: time-space commutation of `(w, ∇w, D²w)` on open sets.
3. `LowerGrid`, `evalLowerGrid`, `lowerPDEForcing`, and `lowerPDEForcing_eq_on_open`.

## Main declarations

* `TauCeti.PDE.BootJet4`
* `TauCeti.PDE.jet4Of`
* `TauCeti.PDE.bootJetOf`
* `TauCeti.PDE.timeDeriv_jet_comm_open`
* `TauCeti.PDE.LowerGrid`
* `TauCeti.PDE.evalLowerGrid`
* `TauCeti.PDE.lowerPDEForcing`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

/-! ### Section 1: Spatial 2-jets and time-space commutation on open sets -/

section JetCommutation

variable {n : ℕ}

/-- Operator norm bound `‖gradOfCLM L‖ ≤ ‖L‖` via Riesz representation. -/
lemma norm_gradOfCLM_le (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖gradOfCLM L‖ ≤ ‖L‖ := by
  rw [gradOfCLM_def]; simp

/-- Coordinate evaluation of the Riesz gradient `gradOfCLM L`. -/
@[simp] lemma gradOfCLM_apply (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (k : Fin n) :
    (gradOfCLM L) k = L (EuclideanSpace.single k (1 : ℝ)) := by
  have h1 : inner ℝ (EuclideanSpace.single k (1 : ℝ)) (gradOfCLM L) =
      L (EuclideanSpace.single k (1 : ℝ)) := by
    rw [gradOfCLM_def]
    change inner ℝ (EuclideanSpace.single k (1 : ℝ))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) =
      L (EuclideanSpace.single k (1 : ℝ))
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have h2 : inner ℝ (EuclideanSpace.single k (1 : ℝ)) (gradOfCLM L) = (gradOfCLM L) k := by
    rw [PiLp.inner_apply]; simp [PiLp.single_apply]
  exact h2.symm.trans h1

/-- Evaluates a bilinear form on standard basis vectors to produce a `Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] def hessOfCLM :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
  { toFun := fun B ↦ Matrix.of fun i j ↦
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := fun B₁ B₂ ↦ by ext i j; simp
    map_smul' := fun c B ↦ by ext i j; simp
    cont := by
      refine continuous_iff_continuousAt.mpr fun B₀ ↦ ?_
      change Filter.Tendsto (fun B ↦ Matrix.of fun i j ↦
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (𝓝 B₀) _
      exact continuous_pi (fun i ↦ continuous_pi (fun j ↦
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (ContinuousLinearMap.apply ℝ _
            (EuclideanSpace.single i (1 : ℝ))).continuous)) |>.continuousAt }

/-- Matrix-entry evaluation of `hessOfCLM B`. -/
@[simp] lemma hessOfCLM_apply
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i j : Fin n) :
    hessOfCLM B i j = B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Spatial 2-jet `(u, ∇u, D²u)` of a `ParabolicC2HolderSpace` function at `(x, t)`. -/
abbrev BootJet4 (n : ℕ) :=
  ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ

/-- Evaluates the spatial 2-jet `(w(x, t), ∇w(x, t), D²w(x, t))` of `w`. -/
@[expose] def jet4Of {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) : BootJet4 n :=
  (w (slabMk x t), gradient (fun y ↦ w (slabMk y t)) x, hessianMatrix (fun y ↦ w (slabMk y t)) x)

/-- Tuple expansion of `jet4Of w x t`. -/
@[simp] lemma jet4Of_apply {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    jet4Of w x t = (w (slabMk x t), gradient (fun y ↦ w (slabMk y t)) x,
      hessianMatrix (fun y ↦ w (slabMk y t)) x) :=
  rfl

/-- Evaluates the full 2-jet `(x, w(x, t), ∇w(x, t), D²w(x, t))` of `w`. -/
@[expose] def bootJetOf {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    EuclideanSpace ℝ (Fin n) × BootJet4 n :=
  (x, jet4Of w x t)

/-- Tuple expansion of `bootJetOf w x t`. -/
@[simp] lemma bootJetOf_apply {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    bootJetOf w x t = (x, jet4Of w x t) := rfl

/-- Additivity of the spatial 2-jet map `jet4Of`. -/
lemma jet4Of_add {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    jet4Of (w₁ + w₂) x t = jet4Of w₁ x t + jet4Of w₂ x t := by
  have hd1 : DifferentiableAt ℝ (fun y ↦ w₁ (slabMk y t)) x :=
    (w₁.hasSpatialFDerivAt t x).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y ↦ w₂ (slabMk y t)) x :=
    (w₂.hasSpatialFDerivAt t x).differentiableAt
  have hd_fd1 : DifferentiableAt ℝ (fun y ↦ spatialFDerivL w₁ (slabMk y t)) x :=
    (w₁.hasSpatialSecondFDerivAt t x).differentiableAt
  have hd_fd2 : DifferentiableAt ℝ (fun y ↦ spatialFDerivL w₂ (slabMk y t)) x :=
    (w₂.hasSpatialSecondFDerivAt t x).differentiableAt
  have heq_fn : (fun y ↦ (w₁ + w₂) (slabMk y t)) =
      (fun y ↦ w₁ (slabMk y t)) + (fun y ↦ w₂ (slabMk y t)) := by
    ext y; simp
  have hg : gradient (fun y ↦ (w₁ + w₂) (slabMk y t)) x =
      gradient (fun y ↦ w₁ (slabMk y t)) x + gradient (fun y ↦ w₂ (slabMk y t)) x := by
    rw [heq_fn, gradient_add hd1 hd2]
  have hh : hessianMatrix (fun y ↦ (w₁ + w₂) (slabMk y t)) x =
      hessianMatrix (fun y ↦ w₁ (slabMk y t)) x + hessianMatrix (fun y ↦ w₂ (slabMk y t)) x := by
    ext i j
    rw [Matrix.add_apply, hessianMatrix_apply, hessianMatrix_apply, hessianMatrix_apply]
    have hfd_eq : fderiv ℝ (fun z ↦ (w₁ + w₂) (slabMk z t)) =
        (fun y ↦ spatialFDerivL w₁ (slabMk y t)) +
          (fun y ↦ spatialFDerivL w₂ (slabMk y t)) := by
      ext y v
      rw [heq_fn, fderiv_add (w₁.hasSpatialFDerivAt t y).differentiableAt
        (w₂.hasSpatialFDerivAt t y).differentiableAt]
      simp [(w₁.hasSpatialFDerivAt t y).fderiv, (w₂.hasSpatialFDerivAt t y).fderiv]
    have hfd1_eq : fderiv ℝ (fun y ↦ w₁ (slabMk y t)) =
        fun y ↦ spatialFDerivL w₁ (slabMk y t) :=
      funext fun y ↦ (w₁.hasSpatialFDerivAt t y).fderiv
    have hfd2_eq : fderiv ℝ (fun y ↦ w₂ (slabMk y t)) =
        fun y ↦ spatialFDerivL w₂ (slabMk y t) :=
      funext fun y ↦ (w₂.hasSpatialFDerivAt t y).fderiv
    rw [hfd_eq, fderiv_add hd_fd1 hd_fd2, hfd1_eq, hfd2_eq,
      (w₁.hasSpatialSecondFDerivAt t x).fderiv, (w₂.hasSpatialSecondFDerivAt t x).fderiv]
    simp
  rw [jet4Of, jet4Of, jet4Of, ParabolicC2HolderSpace.add_apply, hg, hh]
  rfl

/-- Scalar homogeneity of the spatial 2-jet map `jet4Of`. -/
lemma jet4Of_smul {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ} (c : ℝ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    jet4Of (c • w) x t = c • jet4Of w x t := by
  have heq_fn : (fun y ↦ (c • w) (slabMk y t)) = c • (fun y ↦ w (slabMk y t)) := by
    ext y; simp [smul_eq_mul]
  have hg : gradient (fun y ↦ (c • w) (slabMk y t)) x =
      c • gradient (fun y ↦ w (slabMk y t)) x := by
    rw [← gradOfCLM_fderiv, ← gradOfCLM_fderiv, heq_fn,
      fderiv_const_smul (w.hasSpatialFDerivAt t x).differentiableAt, map_smul]
  have hh : hessianMatrix (fun y ↦ (c • w) (slabMk y t)) x =
      c • hessianMatrix (fun y ↦ w (slabMk y t)) x := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, hessianMatrix_apply, hessianMatrix_apply]
    have hfd_eq : fderiv ℝ (fun z ↦ (c • w) (slabMk z t)) =
        c • (fun y ↦ spatialFDerivL w (slabMk y t)) := by
      ext y v
      rw [heq_fn, fderiv_const_smul (w.hasSpatialFDerivAt t y).differentiableAt]
      simp [(w.hasSpatialFDerivAt t y).fderiv]
    rw [hfd_eq, fderiv_const_smul (w.hasSpatialSecondFDerivAt t x).differentiableAt,
      (w.hasSpatialSecondFDerivAt t x).fderiv]
    simp [smul_eq_mul]
  rw [jet4Of, jet4Of, ParabolicC2HolderSpace.smul_apply, smul_eq_mul, hg, hh]
  rfl

/-- Subtractivity of the spatial 2-jet map `jet4Of`. -/
lemma jet4Of_sub {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    jet4Of (w₁ - w₂) x t = jet4Of w₁ x t - jet4Of w₂ x t := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w₂, jet4Of_add, jet4Of_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Spatial translation covariance
`jet4Of (translateLIE α ℝ hτ v w) x t = jet4Of w (x + v) t`. -/
lemma jet4Of_translateLIE {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (v : EuclideanSpace ℝ (Fin n))
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    jet4Of (translateLIE α ℝ hτ v w) x t = jet4Of w (x + v) t := by
  have hval : ∀ y, translateLIE α ℝ hτ v w (slabMk y t) = w (slabMk (y + v) t) := fun y ↦ by
    change valueL (translateLIE α ℝ hτ v w) (slabMk y t) = valueL w (slabMk (y + v) t)
    rw [translateLIE_apply, slabSpaceMap_slabMk]
    rfl
  have hfd_fn : ∀ y, fderiv ℝ (fun z ↦ translateLIE α ℝ hτ v w (slabMk z t)) y =
      fderiv ℝ (fun z ↦ w (slabMk z t)) (y + v) := fun y ↦ by
    rw [((translateLIE α ℝ hτ v w).hasSpatialFDerivAt t y).fderiv,
      spatialFDerivL_translateLIE, slabSpaceMap_slabMk, (w.hasSpatialFDerivAt t (y + v)).fderiv]
    rfl
  have h2 : gradient (fun y ↦ translateLIE α ℝ hτ v w (slabMk y t)) x =
      gradient (fun y ↦ w (slabMk y t)) (x + v) := by
    rw [← gradOfCLM_fderiv, ← gradOfCLM_fderiv, hfd_fn x]
  have h3 : hessianMatrix (fun y ↦ translateLIE α ℝ hτ v w (slabMk y t)) x =
      hessianMatrix (fun y ↦ w (slabMk y t)) (x + v) := by
    ext i j
    have hfd_tr : fderiv ℝ (fun z ↦ translateLIE α ℝ hτ v w (slabMk z t)) =
        fun y ↦ spatialFDerivL (translateLIE α ℝ hτ v w) (slabMk y t) :=
      funext fun y ↦ ((translateLIE α ℝ hτ v w).hasSpatialFDerivAt t y).fderiv
    have hfd_w : fderiv ℝ (fun z ↦ w (slabMk z t)) =
        fun y ↦ spatialFDerivL w (slabMk y t) :=
      funext fun y ↦ (w.hasSpatialFDerivAt t y).fderiv
    rw [hessianMatrix_apply, hessianMatrix_apply, hfd_tr, hfd_w,
      ((translateLIE α ℝ hτ v w).hasSpatialSecondFDerivAt t x).fderiv,
      spatialSecondFDerivL_translateLIE, slabSpaceMap_slabMk,
      (w.hasSpatialSecondFDerivAt t (x + v)).fderiv]
    rfl
  rw [jet4Of, jet4Of, hval x, h2, h3]

/-- Pointwise bound `‖jet4Of w x t‖ ≤ (n + 2) * ‖w‖` for
`w ∈ ParabolicC2HolderSpace (1 / 2)`. -/
lemma norm_jet4Of_le_of_parabolicC2 {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    ‖jet4Of w x t‖ ≤ ((n : ℝ) + 2) * ‖w‖ := by
  have hval : |w (slabMk x t)| ≤ ‖w‖ :=
    ((valueL w).norm_coe_le_norm (slabMk x t)).trans (norm_valueL_le w)
  have hnorm_dx : ‖spatialFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
      norm_nonneg (timeDerivL w)]
  have hfd_norm : ‖fderiv ℝ (fun y ↦ w (slabMk y t)) x‖ ≤ ‖w‖ := by
    rw [(w.hasSpatialFDerivAt t x).fderiv]
    exact ((spatialFDerivL w).norm_coe_le_norm (slabMk x t)).trans hnorm_dx
  have hgrad : ‖gradient (fun y ↦ w (slabMk y t)) x‖ ≤ ‖w‖ := by
    rw [← gradOfCLM_fderiv]
    exact (norm_gradOfCLM_le _).trans hfd_norm
  have hdxx_norm : ‖fderiv ℝ (fderiv ℝ (fun y ↦ w (slabMk y t))) x‖ ≤ ‖w‖ := by
    have hfd_eq : fderiv ℝ (fun y ↦ w (slabMk y t)) = fun y ↦ spatialFDerivL w (slabMk y t) :=
      funext fun y ↦ (w.hasSpatialFDerivAt t y).fderiv
    rw [hfd_eq, (w.hasSpatialSecondFDerivAt t x).fderiv]
    exact ((spatialSecondFDerivL w).norm_apply_le (slabMk x t)).trans
      (norm_spatialSecondFDerivL_le w)
  have hhess : ‖hessianMatrix (fun y ↦ w (slabMk y t)) x‖ ≤ (n : ℝ) * ‖w‖ := by
    refine Matrix.norm_le_iff (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) |>.mpr fun i j ↦ ?_
    rw [Real.norm_eq_abs, hessianMatrix_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ (fun y ↦ w (slabMk y t))) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ w (slabMk y t))) x‖ *
            ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ *
            ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ‖w‖ * 1 * 1 := by gcongr <;> simp
      _ = ‖w‖ := by ring
      _ ≤ (n : ℝ) * ‖w‖ := by
          by_cases hn0 : n = 0
          · subst hn0; exact Fin.elim0 i
          · exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hn0)
  rw [jet4Of, Prod.norm_def, Prod.norm_def]
  exact max_le (by simpa [Real.norm_eq_abs] using hval.trans (by nlinarith [norm_nonneg w]))
    (max_le (hgrad.trans (by nlinarith [norm_nonneg w]))
      (hhess.trans (by nlinarith [norm_nonneg w])))

private lemma val_holder_le_two_mul {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : Icc (0 : ℝ) τ) :
    |w (slabMk x₁ t₁) - w (slabMk x₂ t₂)| ≤
      2 * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) := by
  have hnorm_v : ‖valueL w‖ ≤ ‖w‖ := norm_valueL_le w
  have hnorm_dx : ‖spatialFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
      norm_nonneg (timeDerivL w)]
  have hnorm_dt : ‖(timeDerivL w).toBoundedContinuousFunction‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
      norm_nonneg (spatialSecondFDerivL w).toBoundedContinuousFunction,
      NNReal.coe_nonneg (nnHolderNorm (1 / 2 : ℝ≥0)
        ((spatialSecondFDerivL w).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg (nnHolderNorm (1 / 2 : ℝ≥0)
        ((timeDerivL w).toBoundedContinuousFunction : _ → _))]
  by_cases h1 : 1 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val)
  · have htr : |w (slabMk x₁ t₁) - w (slabMk x₂ t₂)| ≤ 2 * ‖w‖ := by
      have h1' : |w (slabMk x₁ t₁)| ≤ ‖w‖ :=
        ((valueL w).norm_coe_le_norm (slabMk x₁ t₁)).trans hnorm_v
      have h2' : |w (slabMk x₂ t₂)| ≤ ‖w‖ :=
        ((valueL w).norm_coe_le_norm (slabMk x₂ t₂)).trans hnorm_v
      exact (abs_sub _ _).trans (by linarith)
    exact htr.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 (by norm_num)))
  · push Not at h1
    have hd_nn : 0 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := parabolicDist_nonneg _ _
    have hsp : |w (slabMk x₁ t₁) - w (slabMk x₂ t₁)| ≤ ‖spatialFDerivL w‖ * ‖x₁ - x₂‖ := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun y ↦ w (slabMk y t₁)) (f' := fun y ↦ spatialFDerivL w (slabMk y t₁))
          (s := univ) (C := ‖spatialFDerivL w‖)
          (fun y _ ↦ (w.hasSpatialFDerivAt t₁ y).hasFDerivWithinAt)
          (fun y _ ↦ (spatialFDerivL w).norm_coe_le_norm _)
          convex_univ (mem_univ x₂) (mem_univ x₁)
    have htm : |w (slabMk x₂ t₁) - w (slabMk x₂ t₂)| ≤
        ‖(timeDerivL w).toBoundedContinuousFunction‖ * |t₁.val - t₂.val| := by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := timeExtension hτ.le w x₂) (f' := timeExtension hτ.le (timeDerivL w) x₂)
        (s := Icc 0 τ) (C := ‖(timeDerivL w).toBoundedContinuousFunction‖)
        (fun s hs ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le hs] using
            w.hasTimeDerivWithinAt x₂ ⟨s, hs⟩)
        (fun s _ ↦ by
          simpa [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply] using
            (timeDerivL w).toBoundedContinuousFunction.norm_coe_le_norm _)
        (convex_Icc 0 τ) t₂.property t₁.property
      simpa [timeExtension_def, projIcc_of_mem hτ.le t₁.property, projIcc_of_mem hτ.le t₂.property,
        Real.norm_eq_abs] using hm
    have hdx_le : ‖x₁ - x₂‖ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      rw [parabolicDist_def, ← dist_eq_norm]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hsqrt_le : √|t₁.val - t₂.val| ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      rw [parabolicDist_def]
      exact le_add_of_nonneg_left (norm_nonneg _)
    have hdt_le : |t₁.val - t₂.val| ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ 2 := by
      calc |t₁.val - t₂.val| = (√|t₁.val - t₂.val|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
        _ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg |t₁.val - t₂.val|]) hsqrt_le
    have hsq_le : parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ 2 ≤
        parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      nlinarith [hd_nn, h1]
    have hd_rpow : parabolicDist (x₁, t₁.val) (x₂, t₂.val) ≤
        parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) := by
      calc parabolicDist (x₁, t₁.val) (x₂, t₂.val)
            = parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
        _ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hd_nn h1.le (by norm_num) (by norm_num)
    have hsp' : |w (slabMk x₁ t₁) - w (slabMk x₂ t₁)| ≤
        ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) :=
      hsp.trans (mul_le_mul hnorm_dx hdx_le (norm_nonneg _) (norm_nonneg _))
    have htm' : |w (slabMk x₂ t₁) - w (slabMk x₂ t₂)| ≤
        ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) :=
      htm.trans (mul_le_mul hnorm_dt (hdt_le.trans hsq_le) (abs_nonneg _) (norm_nonneg _))
    have hsum : |w (slabMk x₁ t₁) - w (slabMk x₂ t₂)| ≤
        2 * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) :=
      (abs_sub_le _ (w (slabMk x₂ t₁)) _).trans (by linarith)
    exact hsum.trans (mul_le_mul_of_nonneg_left hd_rpow (by positivity))

private lemma grad_holder_le_two_mul {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : Icc (0 : ℝ) τ) :
    ‖gradient (fun y ↦ w (slabMk y t₁)) x₁ - gradient (fun y ↦ w (slabMk y t₂)) x₂‖ ≤
      2 * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) := by
  have hnorm_dx : ‖spatialFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
      norm_nonneg (timeDerivL w)]
  have hnorm_dxx : ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
      NNReal.coe_nonneg (nnHolderNorm (1 / 2 : ℝ≥0)
        ((spatialSecondFDerivL w).toBoundedContinuousFunction : _ → _)),
      norm_nonneg (timeDerivL w).toBoundedContinuousFunction,
      NNReal.coe_nonneg (nnHolderNorm (1 / 2 : ℝ≥0)
        ((timeDerivL w).toBoundedContinuousFunction : _ → _))]
  rw [← gradOfCLM_fderiv, ← gradOfCLM_fderiv, ← map_sub,
    (w.hasSpatialFDerivAt t₁ x₁).fderiv, (w.hasSpatialFDerivAt t₂ x₂).fderiv]
  refine (norm_gradOfCLM_le _).trans ?_
  by_cases h1 : 1 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val)
  · have htr : ‖spatialFDerivL w (slabMk x₁ t₁) - spatialFDerivL w (slabMk x₂ t₂)‖ ≤
        2 * ‖w‖ :=
      (norm_sub_le _ _).trans (by
        linarith [((spatialFDerivL w).norm_coe_le_norm (slabMk x₁ t₁)).trans hnorm_dx,
          ((spatialFDerivL w).norm_coe_le_norm (slabMk x₂ t₂)).trans hnorm_dx])
    exact htr.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 (by norm_num)))
  · push Not at h1
    have hd_nn : 0 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := parabolicDist_nonneg _ _
    have hsp : ‖spatialFDerivL w (slabMk x₁ t₁) - spatialFDerivL w (slabMk x₂ t₁)‖ ≤
        ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ * ‖x₁ - x₂‖ := by
      simpa [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun y ↦ spatialFDerivL w (slabMk y t₁))
        (f' := fun y ↦ spatialSecondFDerivL w (slabMk y t₁))
        (s := univ) (C := ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖)
        (fun y _ ↦ (w.hasSpatialSecondFDerivAt t₁ y).hasFDerivWithinAt)
        (fun y _ ↦ by
          rw [← HolderSpace.toBoundedContinuousFunction_apply]
          exact (spatialSecondFDerivL w).toBoundedContinuousFunction.norm_coe_le_norm _)
        convex_univ (mem_univ x₂) (mem_univ x₁)
    let H₂ := nnHolderNorm (1 / 2 : ℝ≥0)
      ((spatialSecondFDerivL w).toBoundedContinuousFunction : _ → _)
    let Hₜ := nnHolderNorm (1 / 2 : ℝ≥0)
      ((timeDerivL w).toBoundedContinuousFunction : _ → _)
    have hK_time : timeEHolderNorm (((1 : ℝ≥0) + (1 / 2 : ℝ≥0)) / 2)
        (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦
          timeExtension hτ.le (spatialFDerivL w) p.val.space (slabTime p)) ≤
        ((H₂ + Hₜ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      have ht_le := timeEHolderNorm_le_eHolderNorm_add_eHolderNorm (1 / 2 : ℝ≥0)
        (a := 0) (b := τ)
        (u := fun y s ↦ timeExtension hτ.le w y s)
        (u' := fun y s ↦ timeExtension hτ.le (spatialFDerivL w) y s)
        (u'' := fun y s ↦ timeExtension hτ.le (spatialSecondFDerivL w) y s)
        (uₜ := fun y s ↦ timeExtension hτ.le (timeDerivL w) y s)
        (fun t ht y ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using
            w.hasSpatialFDerivAt ⟨t, ht⟩ y)
        (fun t ht y ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using
            w.hasSpatialSecondFDerivAt ⟨t, ht⟩ y)
        (fun y t ht ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using
            w.hasTimeDerivWithinAt y ⟨t, ht⟩)
      refine ht_le.trans (add_le_add ?_ ?_)
      · rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
          (spatialSecondFDerivL w).memHolder.coe_nnHolderNorm_eq_eHolderNorm]
      · rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
          (timeDerivL w).memHolder.coe_nnHolderNorm_eq_eHolderNorm]
    have htm : ‖spatialFDerivL w (slabMk x₂ t₁) - spatialFDerivL w (slabMk x₂ t₂)‖ ≤
        ((H₂ + Hₜ : ℝ≥0) : ℝ) * |t₁.val - t₂.val| ^ (3 / 4 : ℝ) := by
      have h_est := timeEHolderNorm_le_iff.mp hK_time x₂ t₁ t₂
      simp only [timeExtension_of_mem, space_slabMk, slabTime_slabMk] at h_est
      have h_ed : edist (spatialFDerivL w (slabMk x₂ t₁)) (spatialFDerivL w (slabMk x₂ t₂)) ≤ _ :=
        h_est
      rw [edist_dist, dist_eq_norm] at h_ed
      have hrhs : (↑(H₂ + Hₜ) : ℝ≥0∞) * edist t₁ t₂ ^ ((((1 : ℝ≥0) + 1 / 2) / 2 : ℝ≥0) : ℝ) =
          ENNReal.ofReal (((H₂ + Hₜ : ℝ≥0) : ℝ) * |t₁.val - t₂.val| ^ (3 / 4 : ℝ)) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          Subtype.edist_eq, edist_dist, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        congr 2; norm_num
      rw [hrhs] at h_ed
      exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp h_ed
    have hH_le : ((H₂ + Hₜ : ℝ≥0) : ℝ) ≤ ‖w‖ := by
      rw [ParabolicC2HolderSpace.norm_def]
      push_cast
      linarith [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
        norm_nonneg (spatialSecondFDerivL w).toBoundedContinuousFunction,
        norm_nonneg (timeDerivL w).toBoundedContinuousFunction]
    have hdx_le : ‖x₁ - x₂‖ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      rw [parabolicDist_def, ← dist_eq_norm]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hsqrt_le : √|t₁.val - t₂.val| ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
    have hdt_34 : |t₁.val - t₂.val| ^ (3 / 4 : ℝ) ≤
        parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) := by
      have h_abs_le1 : |t₁.val - t₂.val| ≤ 1 := by
        have hsq1 : (√|t₁.val - t₂.val|) ^ 2 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg |t₁.val - t₂.val|]) hsqrt_le
        rw [Real.sq_sqrt (abs_nonneg _)] at hsq1
        exact hsq1.trans (by nlinarith [hd_nn, h1])
      have h_14 : |t₁.val - t₂.val| ^ (3 / 4 : ℝ) ≤ |t₁.val - t₂.val| ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h_abs_le1 (by norm_num) (by norm_num)
      have h_eq14 : |t₁.val - t₂.val| ^ (1 / 4 : ℝ) = (√|t₁.val - t₂.val|) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; norm_num
      rw [h_eq14] at h_14
      exact h_14.trans (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le (by norm_num))
    have hd_rpow : parabolicDist (x₁, t₁.val) (x₂, t₂.val) ≤
        parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) := by
      calc parabolicDist (x₁, t₁.val) (x₂, t₂.val)
            = parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
        _ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hd_nn h1.le (by norm_num) (by norm_num)
    have hsp' : ‖spatialFDerivL w (slabMk x₁ t₁) - spatialFDerivL w (slabMk x₂ t₁)‖ ≤
        ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) :=
      hsp.trans (mul_le_mul hnorm_dxx (hdx_le.trans hd_rpow) (norm_nonneg _) (norm_nonneg _))
    have htm' : ‖spatialFDerivL w (slabMk x₂ t₁) - spatialFDerivL w (slabMk x₂ t₂)‖ ≤
        ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) :=
      htm.trans (mul_le_mul hH_le hdt_34 (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (spatialFDerivL w (slabMk x₂ t₁)) _).trans
      (by linarith)

/-- Parabolic `1/2`-Hölder bound on `jet4Of w` for
`w ∈ ParabolicC2HolderSpace (1 / 2)`. -/
lemma holder_jet4Of_le_of_parabolicC2 {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : Icc (0 : ℝ) τ) :
    ‖jet4Of w x₁ t₁ - jet4Of w x₂ t₂‖ ≤
      ((n : ℝ) + 6) * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) := by
  have hdist : dist (slabMk x₁ t₁) (slabMk x₂ t₂) = parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
    simp [dist_slab_eq_parabolicDist]
  have hval := val_holder_le_two_mul w x₁ x₂ t₁ t₂
  have hgrad := grad_holder_le_two_mul w x₁ x₂ t₁ t₂
  have hhess : ‖hessianMatrix (fun y ↦ w (slabMk y t₁)) x₁ -
      hessianMatrix (fun y ↦ w (slabMk y t₂)) x₂‖ ≤
      ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) := by
    have hfd_eq : ∀ t, fderiv ℝ (fun y ↦ w (slabMk y t)) = fun y ↦ spatialFDerivL w (slabMk y t) :=
      fun t ↦ funext fun y ↦ (w.hasSpatialFDerivAt t y).fderiv
    have h1 := holderSpace_norm_sub_le (spatialSecondFDerivL w) (slabMk x₁ t₁) (slabMk x₂ t₂)
    rw [hdist] at h1
    refine Matrix.norm_le_iff (mul_nonneg (norm_nonneg w)
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)) |>.mpr fun i j ↦ ?_
    rw [Real.norm_eq_abs, Matrix.sub_apply, hessianMatrix_apply, hessianMatrix_apply,
      hfd_eq t₁, hfd_eq t₂, (w.hasSpatialSecondFDerivAt t₁ x₁).fderiv,
      (w.hasSpatialSecondFDerivAt t₂ x₂).fderiv]
    have hsub : |(spatialSecondFDerivL w (slabMk x₁ t₁) -
        spatialSecondFDerivL w (slabMk x₂ t₂))
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ‖spatialSecondFDerivL w (slabMk x₁ t₁) - spatialSecondFDerivL w (slabMk x₂ t₂)‖ *
          ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ *
          ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm₂ _ _ _
    simp only [_root_.sub_apply] at hsub
    have h1e : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ = 1 := by simp
    have h2e : ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ = 1 := by simp
    rw [h1e, h2e, mul_one, mul_one] at hsub
    exact hsub.trans (h1.trans (mul_le_mul_of_nonneg_right (norm_spatialSecondFDerivL_le w)
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
  rw [jet4Of, jet4Of, Prod.norm_def, Prod.norm_def]
  have h2_le : 2 * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) ≤
      ((n : ℝ) + 6) * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg w])
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  have h1_le : ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) ≤
      ((n : ℝ) + 6) * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg w])
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  exact max_le (by simpa [Real.norm_eq_abs] using hval.trans h2_le)
    (max_le (hgrad.trans h2_le) (hhess.trans h1_le))

/-- On an open set `U_op ⊆ ℝⁿ`, if `w₁ = timeDerivL w` on `U_op × [0, τ]`, then the spatial
2-jet `t ↦ jet4Of w x t` is differentiable within `[0, τ]` with derivative `jet4Of w₁ x t`. -/
theorem timeDeriv_jet_comm_open
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_op) {τ : ℝ} {hτ : 0 < τ}
    {w w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t)) :
    ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      HasDerivWithinAt (timeExtension hτ.le w x) (w₁ (slabMk x t)) (Icc 0 τ) t.val ∧
      HasDerivWithinAt (timeExtension hτ.le (spatialFDerivL w) x)
        (spatialFDerivL w₁ (slabMk x t)) (Icc 0 τ) t.val ∧
      HasDerivWithinAt (timeExtension hτ.le (spatialSecondFDerivL w) x)
        (spatialSecondFDerivL w₁ (slabMk x t)) (Icc 0 τ) t.val := fun x hx t ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hcl_sub : closure (ball x (r / 2)) ⊆ U_op :=
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans hball
  exact hasDerivWithinAt_jet_of_timeDerivL_eq isOpen_ball
    (fun y hy s ↦ hw₁ y (hcl_sub hy) s) x (subset_closure (mem_ball_self (half_pos hr))) t

/-- Time derivative `HasDerivWithinAt` identity for the clamped spatial 2-jet `jet4Of w x`. -/
lemma hasDerivWithinAt_jet4Of_of_timeDerivL_eq
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_op) {τ : ℝ} {hτ : 0 < τ}
    {w w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U_op) (t : Icc (0 : ℝ) τ) :
    HasDerivWithinAt (fun s : ℝ ↦ jet4Of w x (projIcc 0 τ hτ.le s))
      (jet4Of w₁ x t) (Icc 0 τ) t.val := by
  obtain ⟨hd_v, hd_dx, hd_dxx⟩ := timeDeriv_jet_comm_open hU hw₁ x hx t
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ w (slabMk x (projIcc 0 τ hτ.le s)))
      (w₁ (slabMk x t)) (Icc 0 τ) t.val := by
    simpa [timeExtension_def] using hd_v
  have h2 : HasDerivWithinAt
      (fun s : ℝ ↦ gradient (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le s))) x)
      (gradient (fun y ↦ w₁ (slabMk y t)) x) (Icc 0 τ) t.val := by
    have heq : (fun s : ℝ ↦
          gradient (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le s))) x) =
        fun s ↦ gradOfCLM (timeExtension hτ.le (spatialFDerivL w) x s) := by
      ext s i
      rw [← gradOfCLM_fderiv, timeExtension_def, (w.hasSpatialFDerivAt _ x).fderiv]
    rw [heq, ← gradOfCLM_fderiv, (w₁.hasSpatialFDerivAt t x).fderiv]
    exact (gradOfCLM (n := n)).hasFDerivAt.comp_hasDerivWithinAt t.val hd_dx
  have h3 : HasDerivWithinAt
      (fun s : ℝ ↦
        hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le s))) x)
      (hessianMatrix (fun y ↦ w₁ (slabMk y t)) x) (Icc 0 τ) t.val := by
    have hfd_w : ∀ s : ℝ, fderiv ℝ (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le s))) =
        fun y ↦ spatialFDerivL w (slabMk y (projIcc 0 τ hτ.le s)) := fun s ↦
      funext fun y ↦ (w.hasSpatialFDerivAt _ y).fderiv
    have hfd_w₁ : fderiv ℝ (fun y ↦ w₁ (slabMk y t)) =
        fun y ↦ spatialFDerivL w₁ (slabMk y t) :=
      funext fun y ↦ (w₁.hasSpatialFDerivAt t y).fderiv
    have hij : ∀ i j : Fin n,
        HasDerivWithinAt (fun s : ℝ ↦
            hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le s))) x i j)
          (hessianMatrix (fun y ↦ w₁ (slabMk y t)) x i j) (Icc 0 τ) t.val := fun i j ↦ by
      have heq_ij : (fun s : ℝ ↦
            hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le s))) x i j) =
          fun s ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))
            ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
              (timeExtension hτ.le (spatialSecondFDerivL w) x s)) := funext fun s ↦ by
        rw [hessianMatrix_apply, hfd_w s, (w.hasSpatialSecondFDerivAt _ x).fderiv,
          timeExtension_def]
        rfl
      have hrhs_ij : hessianMatrix (fun y ↦ w₁ (slabMk y t)) x i j =
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))
            ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
              (spatialSecondFDerivL w₁ (slabMk x t))) := by
        rw [hessianMatrix_apply, hfd_w₁, (w₁.hasSpatialSecondFDerivAt t x).fderiv]
        rfl
      rw [heq_ij, hrhs_ij]
      have hd1 : HasDerivWithinAt (fun s : ℝ ↦
            timeExtension hτ.le (spatialSecondFDerivL w) x s (EuclideanSpace.single i 1))
          (spatialSecondFDerivL w₁ (slabMk x t) (EuclideanSpace.single i 1)) (Icc 0 τ) t.val := by
        simpa using (hd_dxx.hasFDerivWithinAt.clm_apply
          (hasDerivWithinAt_const t.val (Icc 0 τ)
            (EuclideanSpace.single i (1 : ℝ))).hasFDerivWithinAt).hasDerivWithinAt
      simpa using (hd1.hasFDerivWithinAt.clm_apply
        (hasDerivWithinAt_const t.val (Icc 0 τ)
          (EuclideanSpace.single j (1 : ℝ))).hasFDerivWithinAt).hasDerivWithinAt
    let ofL : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply j).comp (continuous_apply i) }
    exact ofL.hasFDerivAt.comp_hasDerivWithinAt t.val
      (hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ hij i j)
  exact h1.prodMk (h2.prodMk h3)

end JetCommutation

/-! ### Section 2: `LowerGrid` and recursive space-time PDE forcing -/

section LowerGridPDE

variable {n : ℕ}

/-- Ambient finite-dimensional product holding all lower-order space-time 2-jets needed for the
PDE satisfied by `∂_x^L ∂_t^k u`:
- `x : ℝⁿ`
- `A l σ j = jet4Of (∂_x^σ ∂_t^j u)` for `l ≤ d`, `j < k`
- `B l σ = jet4Of (∂_x^σ ∂_t^k u)` for `l < d`. -/
abbrev LowerGrid (n d k : ℕ) :=
  EuclideanSpace ℝ (Fin n) ×
  ((l : Fin (d + 1)) → (Fin l.val → Fin n) → Fin k → BootJet4 n) ×
  ((l : Fin d) → (Fin l.val → Fin n) → BootJet4 n)

/-- Evaluates a family `W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2)` into
`LowerGrid n d k` at `(x, t)`. -/
@[expose] def evalLowerGrid {τ : ℝ} {hτ : 0 < τ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) : LowerGrid n d k :=
  (x, fun _l σ j ↦ jet4Of (W (List.ofFn σ) j.val) x t,
    fun _l σ ↦ jet4Of (W (List.ofFn σ) k) x t)

/-- Coordinate evaluation of `evalLowerGrid W d k x t`. -/
@[simp] lemma evalLowerGrid_apply {τ : ℝ} {hτ : 0 < τ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    evalLowerGrid W d k x t =
      (x, fun _l σ j ↦ jet4Of (W (List.ofFn σ) j.val) x t,
        fun _l σ ↦ jet4Of (W (List.ofFn σ) k) x t) := rfl

/-- Continuous linear restriction map from `LowerGrid n (d + 1) k` to `LowerGrid n d k`. -/
@[expose] def lowerRestrictL (n d k : ℕ) : LowerGrid n (d + 1) k →L[ℝ] LowerGrid n d k :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((LinearMap.toContinuousLinearMap
      ({ toFun := fun g (l : Fin (d + 1)) σ j ↦ g.2.1 l.castSucc σ j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        LowerGrid n (d + 1) k →ₗ[ℝ]
          ((l : Fin (d + 1)) → (Fin l.val → Fin n) → Fin k → BootJet4 n))).prod
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun g (l : Fin d) σ ↦ g.2.2 l.castSucc σ
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          LowerGrid n (d + 1) k →ₗ[ℝ]
            ((l : Fin d) → (Fin l.val → Fin n) → BootJet4 n)))))

/-- Coordinate evaluation of the restriction map `lowerRestrictL`. -/
@[simp] lemma lowerRestrictL_apply (n d k : ℕ) (g : LowerGrid n (d + 1) k) :
    lowerRestrictL n d k g =
      (g.1, fun l σ j ↦ g.2.1 l.castSucc σ j, fun l σ ↦ g.2.2 l.castSucc σ) := rfl

/-- Continuous linear directional shift `∂_{x_i}` on `LowerGrid n (d + 1) k`. -/
@[expose] def lowerShiftCLM (n d k : ℕ) (i : Fin n) :
    LowerGrid n (d + 1) k →L[ℝ] LowerGrid n d k :=
  (0 : LowerGrid n (d + 1) k →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
    (((LinearMap.toContinuousLinearMap
      ({ toFun := fun g (l : Fin (d + 1)) σ j ↦ g.2.1 l.succ (Fin.cons i σ) j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        LowerGrid n (d + 1) k →ₗ[ℝ]
          ((l : Fin (d + 1)) → (Fin l.val → Fin n) → Fin k → BootJet4 n))).prod
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun g (l : Fin d) σ ↦ g.2.2 l.succ (Fin.cons i σ)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          LowerGrid n (d + 1) k →ₗ[ℝ]
            ((l : Fin d) → (Fin l.val → Fin n) → BootJet4 n)))))

/-- Basis vector in the spatial slot of `LowerGrid n d k` corresponding to coordinate `i`. -/
@[expose] def lowerShiftVec (n d k : ℕ) (i : Fin n) : LowerGrid n d k :=
  (EuclideanSpace.single i 1, 0, 0)

/-- Smooth lower-order forcing polynomial `lowerPDEForcing F_ext k L hk` on `LowerGrid n L.length k`
such that `∂_x^L ∂_t^{k+1} u = fderiv F_ext J₀ (0, J_{L,k}) + lowerPDEForcing ... (evalLowerGrid)`
whenever `(k, L) ≠ (0, [])`. -/
@[expose] def lowerPDEForcing (F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ) :
    (k : ℕ) → (L : List (Fin n)) → (k = 0 → 0 < L.length) → LowerGrid n L.length k → ℝ
  | 0, [], hk => False.elim (Nat.lt_irrefl 0 (hk rfl))
  | 0, [i], _ => fun g ↦
      fderiv ℝ F_ext (g.1, g.2.2 ⟨0, by simp⟩ Fin.elim0) (EuclideanSpace.single i 1, 0)
  | 0, i :: i' :: L', _ => fun g ↦
      let G' := lowerPDEForcing F_ext 0 (i' :: L') (by simp)
      fderiv ℝ (fderiv ℝ F_ext)
        (g.1, g.2.2 ⟨0, by simp⟩ Fin.elim0)
        (EuclideanSpace.single i 1, g.2.2 ⟨1, by simp⟩ (fun _ ↦ i))
        (0, g.2.2 ⟨(i' :: L').length, by simp⟩ (fun r ↦ (i' :: L').get ⟨r.val, r.isLt⟩)) +
      fderiv ℝ G' (lowerRestrictL n (i' :: L').length 0 g)
        (lowerShiftVec n (i' :: L').length 0 i + lowerShiftCLM n (i' :: L').length 0 i g)
  | k' + 1, [], _ => fun g ↦
      ΦStep F_ext (k' + 1)
        (fun j : Fin (k' + 1) ↦ (if j.val = 0 then g.1 else 0, g.2.1 0 Fin.elim0 j))
  | k' + 1, i :: L', _ => fun g ↦
      let G' := lowerPDEForcing F_ext (k' + 1) L' (by simp)
      fderiv ℝ (fderiv ℝ F_ext)
        (g.1, g.2.1 0 Fin.elim0 0)
        (EuclideanSpace.single i 1, g.2.1 ⟨1, by simp⟩ (fun _ ↦ i) 0)
        (0, g.2.2 ⟨L'.length, by simp⟩ (fun r ↦ L'.get ⟨r.val, r.isLt⟩)) +
      fderiv ℝ G' (lowerRestrictL n L'.length (k' + 1) g)
        (lowerShiftVec n L'.length (k' + 1) i + lowerShiftCLM n L'.length (k' + 1) i g)

/-- Global `C^∞` smoothness of `lowerPDEForcing` for `k = 0 → 0 < L.length`. -/
lemma contDiff_lowerPDEForcing {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF : ContDiff ℝ ∞ F_ext)
    (k : ℕ) (L : List (Fin n)) (hk : k = 0 → 0 < L.length) :
    ContDiff ℝ ∞ (lowerPDEForcing F_ext k L hk) := by
  have hfd1 := hF.fderiv_right (m := ∞) (by simp)
  have hfd2 := hfd1.fderiv_right (m := ∞) (by simp)
  cases k with
  | zero =>
    induction L with
    | nil => exact False.elim (Nat.lt_irrefl 0 (hk rfl))
    | cons i L' ih =>
      cases L' with
      | nil =>
        have harg : ContDiff ℝ ∞ (fun g : LowerGrid n [i].length 0 ↦
            (g.1, g.2.2 (0 : Fin 1) Fin.elim0)) :=
          contDiff_fst.prodMk
            (LinearMap.toContinuousLinearMap
              ({ toFun := fun g : LowerGrid n [i].length 0 ↦ g.2.2 (0 : Fin 1) Fin.elim0
                 map_add' := fun _ _ ↦ rfl
                 map_smul' := fun _ _ ↦ rfl } :
                LowerGrid n [i].length 0 →ₗ[ℝ] BootJet4 n)).contDiff
        exact (hfd1.comp harg).clm_apply contDiff_const
      | cons i' L'' =>
        have ih' := ih (by simp)
        let d' := (i' :: L'').length
        have hx : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) 0 ↦
            (g.1, g.2.2 (⟨0, Nat.zero_lt_succ d'⟩ : Fin (d' + 1)) Fin.elim0)) :=
          contDiff_fst.prodMk
            (LinearMap.toContinuousLinearMap
              ({ toFun := fun g : LowerGrid n (d' + 1) 0 ↦
                    g.2.2 (⟨0, Nat.zero_lt_succ d'⟩ : Fin (d' + 1)) Fin.elim0
                 map_add' := fun _ _ ↦ rfl
                 map_smul' := fun _ _ ↦ rfl } :
                LowerGrid n (d' + 1) 0 →ₗ[ℝ] BootJet4 n)).contDiff
        have hv1 : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) 0 ↦
            (EuclideanSpace.single i (1 : ℝ),
              g.2.2 (⟨1, by simp [d']⟩ : Fin (d' + 1)) (fun _ ↦ i))) :=
          contDiff_const.prodMk
            (LinearMap.toContinuousLinearMap
              ({ toFun := fun g : LowerGrid n (d' + 1) 0 ↦
                    g.2.2 (⟨1, by simp [d']⟩ : Fin (d' + 1)) (fun _ ↦ i)
                 map_add' := fun _ _ ↦ rfl
                 map_smul' := fun _ _ ↦ rfl } :
                LowerGrid n (d' + 1) 0 →ₗ[ℝ] BootJet4 n)).contDiff
        have hv2 : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) 0 ↦
            ((0 : EuclideanSpace ℝ (Fin n)),
              g.2.2 (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1))
                (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩))) :=
          contDiff_const.prodMk
            (LinearMap.toContinuousLinearMap
              ({ toFun := fun g : LowerGrid n (d' + 1) 0 ↦
                    g.2.2 (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1))
                      (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩)
                 map_add' := fun _ _ ↦ rfl
                 map_smul' := fun _ _ ↦ rfl } :
                LowerGrid n (d' + 1) 0 →ₗ[ℝ] BootJet4 n)).contDiff
        have h1 : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) 0 ↦
            fderiv ℝ (fderiv ℝ F_ext)
              (g.1, g.2.2 ⟨0, by simp⟩ Fin.elim0)
              (EuclideanSpace.single i 1, g.2.2 ⟨1, by simp [d']⟩ (fun _ ↦ i))
              (0, g.2.2 ⟨d', by simp [d']⟩ (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩))) := by
          change ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) 0 ↦
            fderiv ℝ (fderiv ℝ F_ext)
              (g.1, g.2.2 (⟨0, Nat.zero_lt_succ d'⟩ : Fin (d' + 1)) Fin.elim0)
              (EuclideanSpace.single i 1, g.2.2 (⟨1, by simp [d']⟩ : Fin (d' + 1)) (fun _ ↦ i))
              (0, g.2.2 (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1))
                (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩)))
          exact ((hfd2.comp hx).clm_apply hv1).clm_apply hv2
        have h2 : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) 0 ↦
            fderiv ℝ (lowerPDEForcing F_ext 0 (i' :: L'') (by simp))
              (lowerRestrictL n d' 0 g)
              (lowerShiftVec n d' 0 i + lowerShiftCLM n d' 0 i g)) :=
          (((ih'.fderiv_right (m := ∞) (by simp)).comp (lowerRestrictL n d' 0).contDiff).clm_apply
            (contDiff_const.add (lowerShiftCLM n d' 0 i).contDiff))
        exact h1.add h2
  | succ k' =>
    induction L with
    | nil =>
      have harg : ContDiff ℝ ∞ (fun g : LowerGrid n ([] : List (Fin n)).length (k' + 1) ↦
          fun j : Fin (k' + 1) ↦ (if j.val = 0 then g.1 else 0, g.2.1 0 Fin.elim0 j)) := by
        refine contDiff_pi.mpr fun j ↦ ?_
        have h_fst : ContDiff ℝ ∞ (fun g : LowerGrid n ([] : List (Fin n)).length (k' + 1) ↦
            if j.val = 0 then g.1 else 0) := by
          by_cases hj : j.val = 0
          · simpa [hj] using contDiff_fst
          · simpa [hj] using contDiff_const
        refine h_fst.prodMk ?_
        exact (LinearMap.toContinuousLinearMap
          ({ toFun := fun g : LowerGrid n ([] : List (Fin n)).length (k' + 1) ↦ g.2.1 0 Fin.elim0 j
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } :
            LowerGrid n ([] : List (Fin n)).length (k' + 1) →ₗ[ℝ] BootJet4 n)).contDiff
      exact (contDiff_ΦStep hF (k' + 1)).comp harg
    | cons i L' ih =>
      have ih' := ih (by simp)
      let d' := L'.length
      have hx : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) (k' + 1) ↦
          (g.1, g.2.1 (0 : Fin (d' + 2)) Fin.elim0 0)) :=
        contDiff_fst.prodMk
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun g : LowerGrid n (d' + 1) (k' + 1) ↦
                  g.2.1 (0 : Fin (d' + 2)) Fin.elim0 0
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } :
              LowerGrid n (d' + 1) (k' + 1) →ₗ[ℝ] BootJet4 n)).contDiff
      have hv1 : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) (k' + 1) ↦
          (EuclideanSpace.single i (1 : ℝ),
            g.2.1 (⟨1, by simp [d']⟩ : Fin (d' + 2)) (fun _ ↦ i) 0)) :=
        contDiff_const.prodMk
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun g : LowerGrid n (d' + 1) (k' + 1) ↦
                  g.2.1 (⟨1, by simp [d']⟩ : Fin (d' + 2)) (fun _ ↦ i) 0
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } :
              LowerGrid n (d' + 1) (k' + 1) →ₗ[ℝ] BootJet4 n)).contDiff
      have hv2 : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) (k' + 1) ↦
          ((0 : EuclideanSpace ℝ (Fin n)),
            g.2.2 (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1))
              (fun r ↦ L'.get ⟨r.val, r.isLt⟩))) :=
        contDiff_const.prodMk
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun g : LowerGrid n (d' + 1) (k' + 1) ↦
                  g.2.2 (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1))
                    (fun r ↦ L'.get ⟨r.val, r.isLt⟩)
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } :
              LowerGrid n (d' + 1) (k' + 1) →ₗ[ℝ] BootJet4 n)).contDiff
      have h1 : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) (k' + 1) ↦
          fderiv ℝ (fderiv ℝ F_ext)
            (g.1, g.2.1 0 Fin.elim0 0)
            (EuclideanSpace.single i 1, g.2.1 ⟨1, by simp⟩ (fun _ ↦ i) 0)
            (0, g.2.2 ⟨d', by simp [d']⟩ (fun r ↦ L'.get ⟨r.val, r.isLt⟩))) :=
        ((hfd2.comp hx).clm_apply hv1).clm_apply hv2
      have h2 : ContDiff ℝ ∞ (fun g : LowerGrid n (d' + 1) (k' + 1) ↦
          fderiv ℝ (lowerPDEForcing F_ext (k' + 1) L' (by simp))
            (lowerRestrictL n d' (k' + 1) g)
            (lowerShiftVec n d' (k' + 1) i + lowerShiftCLM n d' (k' + 1) i g)) :=
        (((ih'.fderiv_right (m := ∞) (by simp)).comp
          (lowerRestrictL n d' (k' + 1)).contDiff).clm_apply
          (contDiff_const.add (lowerShiftCLM n d' (k' + 1) i).contDiff))
      exact h1.add h2

/-- Directional derivative of `x ↦ jet4Of w x t` along `e_i` on an open set `U_op` equals
`jet4Of w_i x t` whenever `w_p = ∂_{e_p} w` on `U_op × [0, τ]` for all `p : Fin n`. -/
lemma hasDerivAt_jet4Of_of_coordDerivs
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_op) {τ : ℝ} {hτ : 0 < τ}
    {w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    {w_d : Fin n → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw_d : ∀ p : Fin n, ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      w_d p (slabMk x t) = spatialFDerivL w (slabMk x t) (EuclideanSpace.single p 1))
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U_op) (t : Icc (0 : ℝ) τ) :
    HasDerivAt (fun s : ℝ ↦ jet4Of w (x + s • EuclideanSpace.single i 1) t)
      (jet4Of (w_d i) x t) 0 := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun p ↦ EuclideanSpace.single p 1
  have hsymm_w : ∀ y, ∀ u₁ u₂,
      spatialSecondFDerivL w (slabMk y t) u₁ u₂ = spatialSecondFDerivL w (slabMk y t) u₂ u₁ :=
    fun y u₁ u₂ ↦ by
      simpa [w.fderiv_fderiv_eq t y] using
        ((w.contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp) u₁ u₂
  have hsymm_wd : ∀ p y u₁ u₂,
      spatialSecondFDerivL (w_d p) (slabMk y t) u₁ u₂ =
        spatialSecondFDerivL (w_d p) (slabMk y t) u₂ u₁ :=
    fun p y u₁ u₂ ↦ by
      simpa [(w_d p).fderiv_fderiv_eq t y] using
        (((w_d p).contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp) u₁ u₂
  have hfd_wd : ∀ p, ∀ y ∈ U_op, ∀ v,
      spatialFDerivL (w_d p) (slabMk y t) v = spatialSecondFDerivL w (slabMk y t) (e p) v := by
    intro p y hy v
    have hev : (fun z ↦ w_d p (slabMk z t)) =ᶠ[𝓝 y]
        fun z ↦ spatialFDerivL w (slabMk z t) (e p) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hw_d p z hz t
    have h1 := (w_d p).hasSpatialFDerivAt t y
    have hev' :
        (fun z ↦ (ContinuousLinearMap.apply ℝ ℝ (e p)) (spatialFDerivL w (slabMk z t))) =ᶠ[𝓝 y]
        fun z ↦ w_d p (slabMk z t) := hev.symm
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ (e p)).hasFDerivAt.comp y
      (w.hasSpatialSecondFDerivAt t y)).congr_of_eventuallyEq hev'.symm
    have heq := h1.unique h2
    have h3 : spatialFDerivL (w_d p) (slabMk y t) v =
        spatialSecondFDerivL w (slabMk y t) v (e p) := by
      simpa using DFunLike.congr_fun heq v
    exact h3.trans (hsymm_w y v (e p))
  have h1 : HasDerivAt (fun s : ℝ ↦ w (slabMk (x + s • e i) t)) (w_d i (slabMk x t)) 0 := by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • e i) (e i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
    have hfd := w.hasSpatialFDerivAt t x
    rw [show x = x + (0 : ℝ) • e i by simp] at hfd
    have hcomp := hfd.comp_hasDerivAt 0 hl
    exact hcomp.congr_deriv (by simp [hw_d i x hx t, e])
  have h2 : HasDerivAt (fun s : ℝ ↦ gradient (fun y ↦ w (slabMk y t)) (x + s • e i))
      (gradient (fun y ↦ w_d i (slabMk y t)) x) 0 := by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • e i) (e i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
    have hfd_grad : HasFDerivAt (fun y ↦ gradient (fun z ↦ w (slabMk z t)) y)
        (gradOfCLM.comp (spatialSecondFDerivL w (slabMk x t))) x := by
      have heq_g : (fun y ↦ gradient (fun z ↦ w (slabMk z t)) y) =
          fun y ↦ gradOfCLM (spatialFDerivL w (slabMk y t)) := by
        ext y k; rw [← gradOfCLM_fderiv, (w.hasSpatialFDerivAt t y).fderiv]
      rw [heq_g]
      exact gradOfCLM.hasFDerivAt.comp x (w.hasSpatialSecondFDerivAt t x)
    have hrhs : gradOfCLM (spatialSecondFDerivL w (slabMk x t) (e i)) =
        gradient (fun y ↦ w_d i (slabMk y t)) x := by
      rw [← gradOfCLM_fderiv, ((w_d i).hasSpatialFDerivAt t x).fderiv]
      congr 1; ext v; exact (hfd_wd i x hx v).symm
    rw [show x = x + (0 : ℝ) • e i by simp] at hfd_grad
    have hcomp := hfd_grad.comp_hasDerivAt 0 hl
    exact hcomp.congr_deriv (by simp [hrhs])
  have h3 : HasDerivAt (fun s : ℝ ↦ hessianMatrix (fun y ↦ w (slabMk y t)) (x + s • e i))
      (hessianMatrix (fun y ↦ w_d i (slabMk y t)) x) 0 := by
    have hpi : ∀ p q : Fin n,
        HasDerivAt (fun s : ℝ ↦ hessianMatrix (fun y ↦ w (slabMk y t)) (x + s • e i) p q)
          (hessianMatrix (fun y ↦ w_d i (slabMk y t)) x p q) 0 := fun p q ↦ by
      have hev_p : (fun y ↦ hessianMatrix (fun z ↦ w (slabMk z t)) y p q) =ᶠ[𝓝 x]
          fun y ↦ spatialFDerivL (w_d p) (slabMk y t) (e q) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
          have hfd_eq : fderiv ℝ (fun z ↦ w (slabMk z t)) = fun z ↦ spatialFDerivL w (slabMk z t) :=
            funext fun z ↦ (w.hasSpatialFDerivAt t z).fderiv
          change hessianMatrix (fun z ↦ w (slabMk z t)) y p q =
            spatialFDerivL (w_d p) (slabMk y t) (e q)
          rw [hessianMatrix_apply, hfd_eq, (w.hasSpatialSecondFDerivAt t y).fderiv, hfd_wd p y hy]
      have hl : HasDerivAt (fun s : ℝ ↦ x + s • e i) (e i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
      have hd_wp : HasDerivAt (fun s : ℝ ↦ spatialFDerivL (w_d p) (slabMk (x + s • e i) t) (e q))
          (spatialSecondFDerivL (w_d p) (slabMk x t) (e i) (e q)) 0 := by
        have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (e q)).hasFDerivAt.comp x
          ((w_d p).hasSpatialSecondFDerivAt t x))
        rw [show x = x + (0 : ℝ) • e i by simp] at hcomp
        have h1' := hcomp.comp_hasDerivAt 0 hl
        simpa [Function.comp_def, zero_smul, add_zero] using h1'
      have hev_s : (fun s : ℝ ↦ hessianMatrix (fun y ↦ w (slabMk y t)) (x + s • e i) p q) =ᶠ[𝓝 0]
          fun s ↦ spatialFDerivL (w_d p) (slabMk (x + s • e i) t) (e q) := by
        have hcont : Filter.Tendsto (fun s : ℝ ↦ x + s • e i) (𝓝 0) (𝓝 x) := by
          simpa using hl.continuousAt.tendsto
        exact hcont.eventually hev_p
      have hev_eq_d : (fun y ↦ spatialFDerivL (w_d p) (slabMk y t) (e i)) =ᶠ[𝓝 x]
          fun y ↦ spatialFDerivL (w_d i) (slabMk y t) (e p) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
          dsimp only
          rw [hfd_wd p y hy (e i), hfd_wd i y hy (e p), hsymm_w y (e p) (e i)]
      have hd1 := ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x
        ((w_d p).hasSpatialSecondFDerivAt t x)).congr_of_eventuallyEq
          (by simpa [Function.comp_def] using hev_eq_d.symm)
      have hd2 := ((ContinuousLinearMap.apply ℝ ℝ (e p)).hasFDerivAt.comp x
        ((w_d i).hasSpatialSecondFDerivAt t x))
      have hcomm : spatialSecondFDerivL (w_d p) (slabMk x t) (e q) (e i) =
          spatialSecondFDerivL (w_d i) (slabMk x t) (e q) (e p) := by
        simpa using DFunLike.congr_fun (hd1.unique hd2) (e q)
      have hrhs : spatialSecondFDerivL (w_d p) (slabMk x t) (e i) (e q) =
          hessianMatrix (fun y ↦ w_d i (slabMk y t)) x p q := by
        rw [hsymm_wd p x (e i) (e q), hcomm, hsymm_wd i x (e q) (e p)]
        have hfd_eq : fderiv ℝ (fun z ↦ w_d i (slabMk z t)) =
            fun z ↦ spatialFDerivL (w_d i) (slabMk z t) :=
          funext fun z ↦ ((w_d i).hasSpatialFDerivAt t z).fderiv
        rw [hessianMatrix_apply, hfd_eq, ((w_d i).hasSpatialSecondFDerivAt t x).fderiv]
      rw [hrhs] at hd_wp
      exact hd_wp.congr_of_eventuallyEq hev_s
    let ofL : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun p ↦ continuous_pi fun q ↦
          (continuous_apply q).comp (continuous_apply p) }
    exact ofL.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun p ↦ hasDerivAt_pi.mpr fun q ↦ hpi p q)
  exact h1.prodMk (h2.prodMk h3)

private lemma lowerPDEForcing_base_k
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_op) {τ : ℝ} {hτ : 0 < τ}
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF : ContDiff ℝ ∞ F_ext)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {M K : ℕ}
    (hW_dt : ∀ L, L.length ≤ M → ∀ j, L.length + j ≤ M + K →
      ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
        W L (j + 1) (slabMk x t) = timeDerivL (W L j) (slabMk x t))
    (hW_base : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      W [] 1 (slabMk x t) = F_ext (bootJetOf (W [] 0) x t)) :
    ∀ k, k ≤ M + K → ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      W [] (k + 1) (slabMk x t) =
        if k = 0 then F_ext (bootJetOf (W [] 0) x t)
        else fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W [] k) x t) +
          ΦStep F_ext k (fun j : Fin k ↦
            (if j.val = 0 then x else 0, jet4Of (W [] j.val) x t)) := by
  intro k hk x hx t
  induction k generalizing t with
  | zero => simpa using hW_base x hx t
  | succ k' ih =>
    have hpr : projIcc 0 τ hτ.le t.val = t := projIcc_of_mem hτ.le t.property
    rcases k' with _ | k''
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hd_lhs : HasDerivWithinAt (fun s : ℝ ↦
          W [] 1 (slabMk x (projIcc 0 τ hτ.le s)))
          (W [] 2 (slabMk x t)) (Icc 0 τ) t.val := by
        have := (timeDeriv_jet_comm_open hU (hW_dt [] (Nat.zero_le M) 1 (by simpa using hk))
          x hx t).left
        simpa [timeExtension_def] using this
      have hd_jet0 : HasDerivWithinAt (fun s : ℝ ↦
          bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s))
          (0, jet4Of (W [] 1) x t) (Icc 0 τ) t.val :=
        (hasDerivWithinAt_const t.val (Icc 0 τ) x).prodMk
          (hasDerivWithinAt_jet4Of_of_timeDerivL_eq hU
            (hW_dt [] (Nat.zero_le M) 0 (by simp)) hx t)
      have hd_rhs := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t.val
        hd_jet0)
      have heq_on : EqOn (fun s ↦ W [] 1 (slabMk x (projIcc 0 τ hτ.le s)))
          (fun s ↦ F_ext (bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s)))
          (Icc 0 τ) := fun s _ ↦ hW_base x hx (projIcc 0 τ hτ.le s)
      have hd_rhs' : HasDerivWithinAt (fun s ↦ W [] 1 (slabMk x (projIcc 0 τ hτ.le s)))
          ((fderiv ℝ F_ext (bootJetOf (W [] 0) x t)) (0, jet4Of (W [] 1) x t))
          (Icc 0 τ) t.val := by
        have hd_rhs'' := (hd_rhs.congr heq_on (heq_on t.property)).congr_deriv (by rw [hpr])
        exact hd_rhs''
      simpa using (uniqueDiffOn_Icc hτ _ t.property).eq_deriv (Icc 0 τ) hd_lhs hd_rhs'
    · have ih' := ih (by omega)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih' ⊢
      have hd_lhs : HasDerivWithinAt (fun s : ℝ ↦
          W [] (k'' + 2) (slabMk x (projIcc 0 τ hτ.le s)))
          (W [] (k'' + 3) (slabMk x t)) (Icc 0 τ) t.val := by
        have := (timeDeriv_jet_comm_open hU
          (hW_dt [] (Nat.zero_le M) (k'' + 2) (by simp only [List.length_nil, zero_add]; omega))
          x hx t).left
        simpa [timeExtension_def] using this
      have hd_jet : ∀ j ≤ k'' + 1, HasDerivWithinAt (fun s : ℝ ↦
          ((if j = 0 then x else 0,
            jet4Of (W [] j) x (projIcc 0 τ hτ.le s)) : EuclideanSpace ℝ (Fin n) × BootJet4 n))
          (0, jet4Of (W [] (j + 1)) x t) (Icc 0 τ) t.val := fun j hj ↦
        (hasDerivWithinAt_const t.val (Icc 0 τ) (if j = 0 then x else 0)).prodMk
          (hasDerivWithinAt_jet4Of_of_timeDerivL_eq hU
            (hW_dt [] (Nat.zero_le M) j (by simp only [List.length_nil, zero_add]; omega)) hx t)
      have hfd1_d : HasDerivWithinAt (fun s : ℝ ↦
          fderiv ℝ F_ext (bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s)))
          (fderiv ℝ (fderiv ℝ F_ext) (bootJetOf (W [] 0) x t) (0, jet4Of (W [] 1) x t))
          (Icc 0 τ) t.val := by
        have h1 := (((hF.fderiv_right (m := ∞) le_rfl).differentiable
          (by decide) _).hasFDerivAt).comp_hasDerivWithinAt t.val (hd_jet 0 (Nat.zero_le _))
        exact h1.congr_deriv (by rw [bootJetOf_apply, hpr]; rfl)
      have hterm1 : HasDerivWithinAt
          (fun s : ℝ ↦
            fderiv ℝ F_ext (bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s))
              (0, jet4Of (W [] (k'' + 1)) x (projIcc 0 τ hτ.le s)))
          (fderiv ℝ (fderiv ℝ F_ext) (bootJetOf (W [] 0) x t) (0, jet4Of (W [] 1) x t)
              (0, jet4Of (W [] (k'' + 1)) x t) +
            fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W [] (k'' + 2)) x t))
          (Icc 0 τ) t.val := by
        have hif0 : (if k'' + 1 = 0 then x else (0 : EuclideanSpace ℝ (Fin n))) = 0 :=
          ite_eq_right fun h ↦ absurd h (Nat.succ_ne_zero k'')
        have hd_jet_k : HasDerivWithinAt (fun s : ℝ ↦
            ((0, jet4Of (W [] (k'' + 1)) x (projIcc 0 τ hτ.le s)) :
              EuclideanSpace ℝ (Fin n) × BootJet4 n))
            (0, jet4Of (W [] (k'' + 2)) x t) (Icc 0 τ) t.val := by
          simpa only [hif0] using hd_jet (k'' + 1) (le_refl _)
        have hc := hfd1_d.clm_apply hd_jet_k
        refine hc.congr_deriv ?_
        simp only [hpr]; rfl
      have hterm2 : HasDerivWithinAt
          (fun s : ℝ ↦ ΦStep F_ext (k'' + 1) (fun j : Fin (k'' + 1) ↦
            ((if j.val = 0 then x else 0,
              jet4Of (W [] j.val) x (projIcc 0 τ hτ.le s)) :
                EuclideanSpace ℝ (Fin n) × BootJet4 n)))
          (fderiv ℝ (ΦStep F_ext (k'' + 1))
            (fun j : Fin (k'' + 1) ↦ (if j.val = 0 then x else 0, jet4Of (W [] j.val) x t))
            (fun j : Fin (k'' + 1) ↦ (0, jet4Of (W [] (j.val + 1)) x t)))
          (Icc 0 τ) t.val := by
        have hpi : HasDerivWithinAt
            (fun s : ℝ ↦ fun j : Fin (k'' + 1) ↦
              ((if j.val = 0 then x else 0,
                jet4Of (W [] j.val) x (projIcc 0 τ hτ.le s)) :
                  EuclideanSpace ℝ (Fin n) × BootJet4 n))
            (fun j : Fin (k'' + 1) ↦ (0, jet4Of (W [] (j.val + 1)) x t))
            (Icc 0 τ) t.val :=
          hasDerivWithinAt_pi.mpr fun j : Fin (k'' + 1) ↦ hd_jet j.val (by omega)
        have hc := ((contDiff_ΦStep hF (k'' + 1)).differentiable (by decide) _).hasFDerivAt
          |>.comp_hasDerivWithinAt t.val hpi
        refine hc.congr_deriv ?_
        simp only [hpr]; rfl
      have heq_on : EqOn (fun s ↦
          W [] (k'' + 2) (slabMk x (projIcc 0 τ hτ.le s)))
          (fun s ↦ fderiv ℝ F_ext
              (bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s))
              (0, jet4Of (W [] (k'' + 1)) x (projIcc 0 τ hτ.le s)) +
            ΦStep F_ext (k'' + 1) (fun j : Fin (k'' + 1) ↦
              ((if j.val = 0 then x else 0,
                jet4Of (W [] j.val) x (projIcc 0 τ hτ.le s)) :
                  EuclideanSpace ℝ (Fin n) × BootJet4 n)))
          (Icc 0 τ) := fun s _ ↦ by
        simpa [bootJetOf_apply, Nat.add_assoc] using ih' (projIcc 0 τ hτ.le s)
      have hsum := (hterm1.add hterm2).congr heq_on (heq_on t.property)
      have heq_val := (uniqueDiffOn_Icc hτ _ t.property).eq_deriv (Icc 0 τ) hd_lhs hsum
      rw [heq_val, ΦStep_add_two]
      have h_rhs0 : (if (0 : Fin (k'' + 2)).val = 0 then x else 0,
          jet4Of (W [] (0 : Fin (k'' + 2)).val) x t) = bootJetOf (W [] 0) x t := rfl
      have h_rhs1 : (if (⟨1, by omega⟩ : Fin (k'' + 2)).val = 0 then x else 0,
          jet4Of (W [] (⟨1, by omega⟩ : Fin (k'' + 2)).val) x t) =
          (0, jet4Of (W [] 1) x t) := rfl
      have h_rhsk : (if (⟨k'' + 1, by omega⟩ : Fin (k'' + 2)).val = 0 then x else 0,
          jet4Of (W [] (⟨k'' + 1, by omega⟩ : Fin (k'' + 2)).val) x t) =
          (0, jet4Of (W [] (k'' + 1)) x t) :=
        Prod.ext (by simp) rfl
      have h_lam0 : (fun j : Fin (k'' + 1) ↦
          (if (⟨j.val, by omega⟩ : Fin (k'' + 2)).val = 0 then x else 0,
            jet4Of (W [] (⟨j.val, by omega⟩ : Fin (k'' + 2)).val) x t)) =
          fun j : Fin (k'' + 1) ↦ (if j.val = 0 then x else 0, jet4Of (W [] j.val) x t) := rfl
      have h_lam1 : (fun j : Fin (k'' + 1) ↦
          (if (⟨j.val + 1, by omega⟩ : Fin (k'' + 2)).val = 0 then x else 0,
            jet4Of (W [] (⟨j.val + 1, by omega⟩ : Fin (k'' + 2)).val) x t)) =
          fun j : Fin (k'' + 1) ↦ (0, jet4Of (W [] (j.val + 1)) x t) :=
        funext fun j ↦ Prod.ext (by simp) rfl
      rw [h_rhs0, h_rhs1, h_rhsk, h_lam0, h_lam1, show k'' + 1 + 1 = k'' + 2 from rfl]
      simp only [add_assoc]
      exact add_left_comm _ _ _

private lemma hasFDerivAt_evalLowerGrid
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_op) {τ : ℝ} {hτ : 0 < τ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {M K : ℕ}
    (hW_dx : ∀ L, L.length < M → ∀ j, L.length + j ≤ M + K → ∀ p : Fin n,
      ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
        W (p :: L) j (slabMk x t) =
          spatialFDerivL (W L j) (slabMk x t) (EuclideanSpace.single p 1)) :
    ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      ∀ d' k', d' < M → k' ≤ K → ∀ i : Fin n,
      HasFDerivAt (fun s : ℝ ↦ evalLowerGrid W d' k' (x + s • EuclideanSpace.single i 1) t)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (lowerShiftVec n d' k' i + lowerShiftCLM n d' k' i
          (evalLowerGrid W (d' + 1) k' x t))) 0 := by
  intro x hx t d' k' hdM hk' i
  have hx_d : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hA_d : HasDerivAt (fun s : ℝ ↦ fun (l : Fin (d' + 1)) (σ : Fin l.val → Fin n)
        (j : Fin k') ↦ jet4Of (W (List.ofFn σ) j.val) (x + s • EuclideanSpace.single i 1) t)
      (fun l σ j ↦ jet4Of (W (i :: List.ofFn σ) j.val) x t) 0 :=
    hasDerivAt_pi.mpr fun (l : Fin (d' + 1)) ↦
      hasDerivAt_pi.mpr fun (σ : Fin l.val → Fin n) ↦
      hasDerivAt_pi.mpr fun (j : Fin k') ↦
        hasDerivAt_jet4Of_of_coordDerivs hU
          (fun p ↦ hW_dx (List.ofFn σ) (by simp; omega) j.val (by simp; omega) p) hx t
          (i := i)
  have hB_d : HasDerivAt (fun s : ℝ ↦ fun (l : Fin d') (σ : Fin l.val → Fin n) ↦
        jet4Of (W (List.ofFn σ) k') (x + s • EuclideanSpace.single i 1) t)
      (fun l σ ↦ jet4Of (W (i :: List.ofFn σ) k') x t) 0 :=
    hasDerivAt_pi.mpr fun (l : Fin d') ↦
      hasDerivAt_pi.mpr fun (σ : Fin l.val → Fin n) ↦
        hasDerivAt_jet4Of_of_coordDerivs hU
          (fun p ↦ hW_dx (List.ofFn σ) (by simp; omega) k' (by simp; omega) p) hx t
          (i := i)
  have h_deriv : HasDerivAt
      (fun s : ℝ ↦ evalLowerGrid W d' k' (x + s • EuclideanSpace.single i 1) t)
      (lowerShiftVec n d' k' i + lowerShiftCLM n d' k' i
        (evalLowerGrid W (d' + 1) k' x t)) 0 := by
    refine (hx_d.prodMk (hA_d.prodMk hB_d)).congr_deriv ?_
    apply Prod.ext
    · simp [lowerShiftVec, lowerShiftCLM]
    · apply Prod.ext
      · funext l σ j
        simp only [Prod.snd_add, lowerShiftVec, lowerShiftCLM, evalLowerGrid]
        change jet4Of (W (i :: List.ofFn σ) j.val) x t =
          0 + jet4Of (W (List.ofFn (Fin.cons i σ)) j.val) x t
        rw [zero_add, List.ofFn_succ]; rfl
      · funext l σ
        simp only [Prod.snd_add, lowerShiftVec, lowerShiftCLM, evalLowerGrid]
        change jet4Of (W (i :: List.ofFn σ) k') x t =
          0 + jet4Of (W (List.ofFn (Fin.cons i σ)) k') x t
        rw [zero_add, List.ofFn_succ]; rfl
  exact h_deriv.hasFDerivAt.congr_fderiv (by ext1; simp)

/-- Recursive space-time PDE identity for `W L (k + 1)` on an open set `U_op`. -/
lemma lowerPDEForcing_eq_on_open
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_op) {τ : ℝ} {hτ : 0 < τ}
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF : ContDiff ℝ ∞ F_ext)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {M K : ℕ}
    (hW_dt : ∀ L, L.length ≤ M → ∀ j, L.length + j ≤ M + K →
      ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
        W L (j + 1) (slabMk x t) = timeDerivL (W L j) (slabMk x t))
    (hW_dx : ∀ L, L.length < M → ∀ j, L.length + j ≤ M + K → ∀ p : Fin n,
      ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
        W (p :: L) j (slabMk x t) = spatialFDerivL (W L j) (slabMk x t) (EuclideanSpace.single p 1))
    (hW_base : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      W [] 1 (slabMk x t) = F_ext (bootJetOf (W [] 0) x t)) :
    ∀ L, L.length ≤ M → ∀ k ≤ K, ∀ hk : (k = 0 → 0 < L.length),
      ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
        W L (k + 1) (slabMk x t) =
          fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W L k) x t) +
          lowerPDEForcing F_ext k L hk (evalLowerGrid W L.length k x t) := by
  have hbase_k := lowerPDEForcing_base_k hU hF W hW_dt hW_base
  have heval_deriv := hasFDerivAt_evalLowerGrid hU W hW_dx
  intro L hLM k hkK hk x hx t
  cases k with
  | zero =>
    induction L generalizing x with
    | nil => exact False.elim (Nat.lt_irrefl 0 (hk rfl))
    | cons i L' ih =>
      cases L' with
      | nil =>
        have hl : HasDerivAt (fun s : ℝ ↦ W [] 1 (slabMk (x + s • EuclideanSpace.single i 1) t))
            (W [i] 1 (slabMk x t)) 0 := by
          have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single i (1 : ℝ))).const_add x
          have hfd := (W [] 1).hasSpatialFDerivAt t x
          rw [show x = x + (0 : ℝ) • EuclideanSpace.single i 1 by simp] at hfd
          have h1 := hfd.comp_hasDerivAt 0 hl0
          simp only [Function.comp_def, zero_smul, add_zero] at h1
          simp only [List.length_cons, List.length_nil] at hLM
          rw [hW_dx [] (by simp only [List.length_nil]; omega) 1
            (by simp only [List.length_nil, zero_add]; omega) i x hx t]
          exact h1
        have hr_jet : HasDerivAt (fun s : ℝ ↦
            bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
            (EuclideanSpace.single i 1, jet4Of (W [i] 0) x t) 0 := by
          have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single i (1 : ℝ))).const_add x
          simp only [List.length_cons, List.length_nil] at hLM
          exact hl0.prodMk (hasDerivAt_jet4Of_of_coordDerivs (i := i) hU
            (fun p ↦ hW_dx [] (by simp only [List.length_nil]; omega) 0 (by simp) p) hx t)
        have hr := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hr_jet)
        have hev : (fun s : ℝ ↦ W [] 1 (slabMk (x + s • EuclideanSpace.single i 1) t)) =ᶠ[𝓝 0]
            fun s ↦ F_ext (bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t) := by
          have hl_cont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          have hmem0 : (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 ∈ U_op := by
            simpa using hx
          exact (hl_cont.eventually (hU.mem_nhds hmem0)).mono fun s hs ↦ hW_base _ hs t
        have heq := hl.unique (hr.congr_of_eventuallyEq hev)
        simp only [zero_smul, add_zero] at heq
        rw [heq, show (EuclideanSpace.single i (1 : ℝ), jet4Of (W [i] 0) x t) =
            (0, jet4Of (W [i] 0) x t) + (EuclideanSpace.single i 1, 0) by ext <;> simp, map_add]
        simp only [lowerPDEForcing, evalLowerGrid, bootJetOf, List.length_cons, List.length_nil]
        rfl
      | cons i' L'' =>
        let L_tail := i' :: L''
        have hLM_tail : L_tail.length < M := by
          dsimp only [L_tail]; simp only [List.length_cons] at hLM ⊢; omega
        have ih' : ∀ y ∈ U_op, W L_tail 1 (slabMk y t) =
            fderiv ℝ F_ext (bootJetOf (W [] 0) y t) (0, jet4Of (W L_tail 0) y t) +
              lowerPDEForcing F_ext 0 L_tail (by simp [L_tail])
                (evalLowerGrid W L_tail.length 0 y t) := fun y hy ↦
          ih hLM_tail.le y hy (by simp)
        have hl : HasDerivAt (fun s : ℝ ↦
            W L_tail 1 (slabMk (x + s • EuclideanSpace.single i 1) t))
            (W (i :: L_tail) 1 (slabMk x t)) 0 := by
          have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single i (1 : ℝ))).const_add x
          have hfd := (W L_tail 1).hasSpatialFDerivAt t x
          rw [show x = x + (0 : ℝ) • EuclideanSpace.single i 1 by simp] at hfd
          have h1 := hfd.comp_hasDerivAt 0 hl0
          simp only [Function.comp_def, zero_smul, add_zero] at h1
          rw [hW_dx L_tail hLM_tail 1 (by omega) i x hx t]
          exact h1
        have hr_jet0 : HasDerivAt (fun s : ℝ ↦
            bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
            (EuclideanSpace.single i 1, jet4Of (W [i] 0) x t) 0 := by
          have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single i (1 : ℝ))).const_add x
          exact hl0.prodMk (hasDerivAt_jet4Of_of_coordDerivs (i := i) hU
            (fun p ↦ hW_dx [] (by dsimp only [L_tail] at hLM_tail; simp; omega) 0
              (by simp) p) hx t)
        have hr_jetL : HasDerivAt (fun s : ℝ ↦
            ((0 : EuclideanSpace ℝ (Fin n)), jet4Of (W L_tail 0)
              (x + s • EuclideanSpace.single i 1) t))
            (0, jet4Of (W (i :: L_tail) 0) x t) 0 := by
          have hdL : HasDerivAt (fun s : ℝ ↦ jet4Of (W L_tail 0)
              (x + s • EuclideanSpace.single i 1) t) (jet4Of (W (i :: L_tail) 0) x t) 0 :=
            hasDerivAt_jet4Of_of_coordDerivs (w := W L_tail 0) (w_d := fun p ↦ W (p :: L_tail) 0)
              (i := i) hU (fun p ↦ hW_dx L_tail hLM_tail 0 (by omega) p) hx t
          exact (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))).prodMk hdL
        have hfd1_d := ((hF.fderiv_right (m := ∞) (by simp)).differentiable
          (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hr_jet0
        have hr1 := hfd1_d.clm_apply hr_jetL
        have hr2 := ((contDiff_lowerPDEForcing hF 0 L_tail (by simp [L_tail])).differentiable
          (by simp) _).hasFDerivAt.comp_hasDerivAt 0
          (heval_deriv x hx t L_tail.length 0 hLM_tail hkK i).hasDerivAt
        have hev : (fun s : ℝ ↦ W L_tail 1 (slabMk (x + s • EuclideanSpace.single i 1) t)) =ᶠ[𝓝 0]
            fun s ↦ fderiv ℝ F_ext (bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
                (0, jet4Of (W L_tail 0) (x + s • EuclideanSpace.single i 1) t) +
              lowerPDEForcing F_ext 0 L_tail (by simp [L_tail])
                (evalLowerGrid W L_tail.length 0 (x + s • EuclideanSpace.single i 1) t) := by
          have hl_cont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          have hmem0 : (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 ∈ U_op := by
            simpa using hx
          exact (hl_cont.eventually (hU.mem_nhds hmem0)).mono fun s hs ↦ ih' _ hs
        have heq := hl.unique ((hr1.add hr2).congr_of_eventuallyEq hev)
        have h_restr : lowerRestrictL n (i' :: L'').length 0
            (evalLowerGrid W (i :: i' :: L'').length 0 x t) =
            evalLowerGrid W (i' :: L'').length 0 x t := by
          simp only [lowerRestrictL, evalLowerGrid]
          apply Prod.ext
          · rfl
          · apply Prod.ext <;> rfl
        have hg0 : ((evalLowerGrid W (i :: i' :: L'').length 0 x t).1,
            (evalLowerGrid W (i :: i' :: L'').length 0 x t).2.2
              ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0) =
            bootJetOf (W [] 0) x t := rfl
        have hg1 : (EuclideanSpace.single i (1 : ℝ),
            (evalLowerGrid W (i :: i' :: L'').length 0 x t).2.2
              ⟨1, by simp⟩ (fun _ ↦ i)) =
            (EuclideanSpace.single i 1, jet4Of (W [i] 0) x t) := rfl
        have hg2 : ((0 : EuclideanSpace ℝ (Fin n)),
            (evalLowerGrid W (i :: i' :: L'').length 0 x t).2.2
              ⟨(i' :: L'').length, Nat.lt_succ_self (i' :: L'').length⟩
              (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩)) =
            (0, jet4Of (W (i' :: L'') 0) x t) := by
          dsimp only [evalLowerGrid]
          congr 1
          change jet4Of (W (List.ofFn fun r : Fin (i' :: L'').length ↦
              (i' :: L'').get ⟨r.val, r.isLt⟩) 0) x t =
            jet4Of (W (i' :: L'') 0) x t
          rw [List.ofFn_get]
        simp only [zero_smul, add_zero, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, one_smul] at heq
        rw [heq]
        dsimp only [lowerPDEForcing, L_tail]
        rw [h_restr, hg0, hg1, hg2]
        simp only [List.length_cons, add_assoc]
        exact add_left_comm _ _ _
  | succ k' =>
    induction L generalizing x with
    | nil =>
      have hb := hbase_k (k' + 1) (by simp only [List.length_nil] at hLM; omega) x hx t
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hb
      rw [hb]
      rfl
    | cons i L' ih =>
      have hLM' : L'.length < M := by simp only [List.length_cons] at hLM; omega
      have ih' : ∀ y ∈ U_op, W L' (k' + 2) (slabMk y t) =
          fderiv ℝ F_ext (bootJetOf (W [] 0) y t) (0, jet4Of (W L' (k' + 1)) y t) +
            lowerPDEForcing F_ext (k' + 1) L' (by simp)
              (evalLowerGrid W L'.length (k' + 1) y t) := fun y hy ↦
        ih hLM'.le y hy (by simp)
      have hl : HasDerivAt (fun s : ℝ ↦
          W L' (k' + 2) (slabMk (x + s • EuclideanSpace.single i 1) t))
          (W (i :: L') (k' + 2) (slabMk x t)) 0 := by
        have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single i (1 : ℝ))).const_add x
        have hfd := (W L' (k' + 2)).hasSpatialFDerivAt t x
        rw [show x = x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) by simp] at hfd
        have h1 := hfd.comp_hasDerivAt 0 hl0
        simp only [Function.comp_def, zero_smul, add_zero] at h1
        rw [hW_dx L' hLM' (k' + 2) (by omega) i x hx t]
        exact h1
      have hr_jet0 : HasDerivAt (fun s : ℝ ↦
          bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
          (EuclideanSpace.single i 1, jet4Of (W [i] 0) x t) 0 := by
        have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single i (1 : ℝ))).const_add x
        exact hl0.prodMk (hasDerivAt_jet4Of_of_coordDerivs (i := i) hU
          (fun p ↦ hW_dx [] (by simp only [List.length_nil]; omega) 0
            (by simp only [List.length_nil]; omega) p) hx t)
      have hr_jetL : HasDerivAt (fun s : ℝ ↦
          ((0 : EuclideanSpace ℝ (Fin n)), jet4Of (W L' (k' + 1))
            (x + s • EuclideanSpace.single i 1) t))
          (0, jet4Of (W (i :: L') (k' + 1)) x t) 0 := by
        have hdL : HasDerivAt (fun s : ℝ ↦ jet4Of (W L' (k' + 1))
            (x + s • EuclideanSpace.single i 1) t) (jet4Of (W (i :: L') (k' + 1)) x t) 0 :=
          hasDerivAt_jet4Of_of_coordDerivs (w := W L' (k' + 1))
            (w_d := fun p ↦ W (p :: L') (k' + 1)) (i := i) hU
            (fun p ↦ hW_dx L' hLM' (k' + 1) (by omega) p) hx t
        exact (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))).prodMk hdL
      have hfd1_d := ((hF.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hr_jet0
      have hr1 := hfd1_d.clm_apply hr_jetL
      have hr2 := ((contDiff_lowerPDEForcing hF (k' + 1) L' (by simp)).differentiable
        (by simp) _).hasFDerivAt.comp_hasDerivAt 0
        (heval_deriv x hx t L'.length (k' + 1) hLM' hkK i).hasDerivAt
      have hev : (fun s : ℝ ↦ W L' (k' + 2) (slabMk (x + s • EuclideanSpace.single i 1) t)) =ᶠ[𝓝 0]
          fun s ↦ fderiv ℝ F_ext (bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
              (0, jet4Of (W L' (k' + 1)) (x + s • EuclideanSpace.single i 1) t) +
            lowerPDEForcing F_ext (k' + 1) L' (by simp)
              (evalLowerGrid W L'.length (k' + 1) (x + s • EuclideanSpace.single i 1) t) := by
        have hl_cont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hmem0 : (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 ∈ U_op := by
          simpa using hx
        exact (hl_cont.eventually (hU.mem_nhds hmem0)).mono fun s hs ↦ ih' _ hs
      have heq := hl.unique ((hr1.add hr2).congr_of_eventuallyEq hev)
      have h_restr : lowerRestrictL n L'.length (k' + 1)
          (evalLowerGrid W (i :: L').length (k' + 1) x t) =
          evalLowerGrid W L'.length (k' + 1) x t := by
        simp only [lowerRestrictL, evalLowerGrid]
        apply Prod.ext
        · rfl
        · apply Prod.ext <;> rfl
      have hg0 : ((evalLowerGrid W (i :: L').length (k' + 1) x t).1,
          (evalLowerGrid W (i :: L').length (k' + 1) x t).2.1 0 Fin.elim0 0) =
          bootJetOf (W [] 0) x t := rfl
      have hg1 : (EuclideanSpace.single i (1 : ℝ),
          (evalLowerGrid W (i :: L').length (k' + 1) x t).2.1
            ⟨1, by simp⟩ (fun _ ↦ i) 0) =
          (EuclideanSpace.single i 1, jet4Of (W [i] 0) x t) := rfl
      have hg2 : ((0 : EuclideanSpace ℝ (Fin n)),
          (evalLowerGrid W (i :: L').length (k' + 1) x t).2.2
            ⟨L'.length, Nat.lt_succ_self L'.length⟩ (fun r ↦ L'.get ⟨r.val, r.isLt⟩)) =
          (0, jet4Of (W L' (k' + 1)) x t) := by
        dsimp only [evalLowerGrid]
        congr 1
        change jet4Of (W (List.ofFn fun r : Fin L'.length ↦ L'.get ⟨r.val, r.isLt⟩) (k' + 1)) x t =
          jet4Of (W L' (k' + 1)) x t
        rw [List.ofFn_get]
      simp only [zero_smul, add_zero, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, one_smul] at heq
      rw [heq]
      dsimp only [lowerPDEForcing]
      rw [h_restr, hg0, hg1, hg2]
      simp only [List.length_cons, add_assoc]
      exact add_left_comm _ _ _

end LowerGridPDE

end TauCeti.PDE

end
