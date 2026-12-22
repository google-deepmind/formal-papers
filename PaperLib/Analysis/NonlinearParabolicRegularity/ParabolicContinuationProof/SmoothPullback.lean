module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicMollifier
public import TauCeti.Analysis.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation.Basic
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
import TauCeti.Analysis.PDE.Parabolic.Holder.Localization
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder

/-!
# Smooth Spatial Pullback and Parabolic Hölder Localization Bounds

Constructs the global `C^∞` compactly-supported spatial pullback `compSmoothC2` on
`ParabolicC2HolderSpace α ℝⁿ ℝ hτ` together with the zero-initial Hessian sup decay, localized
coefficient difference estimates, and finite-overlap `HolderSpace α` sum bounds used in
domain-level linear parabolic Schauder solvability.

## Main declarations

* `TauCeti.PDE.hsEvenAbs`, `TauCeti.PDE.centeredBump`, `TauCeti.PDE.bumpExtendAt`
* `TauCeti.PDE.compSmoothC2`, `TauCeti.PDE.exists_norm_compSmoothC2_le`
* `TauCeti.PDE.norm_spatialSecondFDerivL_bcf_le_of_zero_init`
* `TauCeti.PDE.norm_lsmul_cutoff_sub_const_compHolder₂_le`, `TauCeti.PDE.norm_sum_finiteOverlap_le`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology Finset TauCeti ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := inferInstance

private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := inferInstance

private local instance : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  inferInstance

private local instance : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  inferInstance

/-! ### Section 1: Half-space even reflection and smooth bump helpers -/

section ReflectionAndBumps

/-- Coordinatewise even reflection across `{y | y_{n-1} = 0}`: replaces the last coordinate
`y_{n-1}` by `|y_{n-1}|`. -/
@[expose] def hsEvenAbs (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i = lastIdx hn then |y i| else y i

/-- Coordinatewise evaluation of the even reflection `hsEvenAbs`. -/
@[simp] lemma hsEvenAbs_apply (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hsEvenAbs hn y i = if i = lastIdx hn then |y i| else y i := rfl

/-- Value of `hsEvenAbs hn y` in the reflected last coordinate `lastIdx hn`. -/
lemma hsEvenAbs_last (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    hsEvenAbs hn y (lastIdx hn) = |y (lastIdx hn)| := by simp

/-- Nonnegativity of `hsEvenAbs hn y` in the last coordinate `lastIdx hn`. -/
lemma hsEvenAbs_last_nonneg (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hsEvenAbs hn y (lastIdx hn) := by simp [abs_nonneg]

/-- Identity `hsEvenAbs hn y = y` on the upper half-space `{y | 0 ≤ y (lastIdx hn)}`. -/
lemma hsEvenAbs_of_nonneg (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : 0 ≤ y (lastIdx hn)) : hsEvenAbs hn y = y := by
  ext i; by_cases hi : i = lastIdx hn <;> simp [hi, abs_of_nonneg hy]

/-- Global `1`-Lipschitz property of `hsEvenAbs hn` on `EuclideanSpace ℝ (Fin n)`. -/
lemma lipschitzWith_hsEvenAbs (hn : 0 < n) : LipschitzWith 1 (hsEvenAbs hn) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, hsEvenAbs_apply, Real.norm_eq_abs, sq_abs]
  split_ifs
  · exact sq_le_sq.mpr (by simpa only [abs_abs] using abs_abs_sub_abs_le (y₁ i) (y₂ i))
  · exact le_rfl

/-- Centered `ContDiffBump` equal to `1` on `closedBall c rIn` and `0` outside `ball c rOut`. -/
@[expose] def centeredBump (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hlt : rIn < rOut) : ContDiffBump c :=
  ⟨rIn, rOut, hrIn, hlt⟩

/-- Centered smooth truncation `(centeredBump c rIn rOut hrIn hlt x) • f x`. -/
@[expose] def bumpExtendAt {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) : EuclideanSpace ℝ (Fin n) → F :=
  fun x ↦ centeredBump c rIn rOut hrIn hlt x • f x

/-- Agreement `bumpExtendAt c rIn rOut hrIn hlt f x = f x` on `closedBall c rIn`. -/
lemma bumpExtendAt_eq_of_mem_closedBall {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall c rIn) :
    bumpExtendAt c rIn rOut hrIn hlt f x = f x := by
  dsimp only [bumpExtendAt]
  rw [(centeredBump c rIn rOut hrIn hlt).one_of_mem_closedBall hx, one_smul]

/-- Vanishing of `bumpExtendAt c rIn rOut hrIn hlt f` outside `ball c rOut`. -/
lemma bumpExtendAt_eq_zero_of_not_mem_ball {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ ball c rOut) :
    bumpExtendAt c rIn rOut hrIn hlt f x = 0 := by
  dsimp only [bumpExtendAt]
  have hle : (centeredBump c rIn rOut hrIn hlt).rOut ≤ dist x c :=
    not_lt.mp (mem_ball.not.mp hx)
  rw [(centeredBump c rIn rOut hrIn hlt).zero_of_le_dist hle, zero_smul]

/-- Compact support of `bumpExtendAt c rIn rOut hrIn hlt f` inside `closedBall c rOut`. -/
lemma hasCompactSupport_bumpExtendAt {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hlt : rIn < rOut) (f : EuclideanSpace ℝ (Fin n) → F) :
    HasCompactSupport (bumpExtendAt c rIn rOut hrIn hlt f) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c rOut) fun x hx ↦
    closedBall_subset_closedBall le_rfl <| by
      by_contra hnot
      exact hx (bumpExtendAt_eq_zero_of_not_mem_ball c rIn rOut hrIn hlt f
        (fun hb ↦ hnot (ball_subset_closedBall hb)))

/-- Global `C^∞` smoothness of `bumpExtendAt` when `f` is smooth on `ball c (2 * rOut)`. -/
lemma contDiff_bumpExtendAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ∀ x ∈ ball c (2 * rOut), ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (bumpExtendAt c rIn rOut hrIn hlt f) := by
  let χ := centeredBump c rIn rOut hrIn hlt
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ ball c (2 * rOut)
  · exact χ.contDiff.contDiffAt.smul (hf x hx)
  · have hgt : rOut < dist x c := by
      have hge : 2 * rOut ≤ dist x c := not_lt.mp (by simpa [mem_ball] using hx); linarith
    have hev : bumpExtendAt c rIn rOut hrIn hlt f =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        hgt] with z hz
      exact bumpExtendAt_eq_zero_of_not_mem_ball c rIn rOut hrIn hlt f
        (fun hb ↦ (not_lt.mpr (mem_ball.mp hb).le) hz)
    exact contDiffAt_const.congr_of_eventuallyEq hev

end ReflectionAndBumps

/-! ### Section 2: Smooth compactly-supported spatial pullback on `ParabolicC2HolderSpace` -/

section SmoothPullback

private def pbPrecompLeft (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ _ _ _

private lemma norm_pbPrecompLeft_le (n : ℕ) : ‖pbPrecompLeft n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun H A ↦ by
    simpa [pbPrecompLeft] using ContinuousLinearMap.opNorm_comp_le H A

private def pbPrecompRight (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  (LinearMap.mk₂ ℝ
    (fun (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
         (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).flip B).comp K)
    (fun _ _ _ ↦ by ext _ _; simp) (fun _ _ _ ↦ by ext _ _; simp)
    (fun _ _ _ ↦ by ext _ _; simp) (fun _ _ _ ↦ by ext _ _; simp)).mkContinuous₂ 1 fun K B ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      calc ‖K u (B v)‖ ≤ ‖K‖ * ‖u‖ * ‖B v‖ := K.le_opNorm₂ u (B v)
        _ ≤ ‖K‖ * ‖u‖ * (‖B‖ * ‖v‖) := by gcongr; exact B.le_opNorm v
        _ = 1 * ‖K‖ * ‖B‖ * ‖u‖ * ‖v‖ := by ring

private lemma norm_pbPrecompRight_le (n : ℕ) : ‖pbPrecompRight n‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private def pbPostcomp (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  (LinearMap.mk₂ ℝ
    (fun (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
         (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
           EuclideanSpace ℝ (Fin n)) ↦
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ L).comp T)
    (fun _ _ _ ↦ by ext _ _; simp) (fun _ _ _ ↦ by ext _ _; simp)
    (fun _ _ _ ↦ by ext _ _; simp) (fun _ _ _ ↦ by ext _ _; simp)).mkContinuous₂ 1 fun L T ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      calc ‖L (T u v)‖ ≤ ‖L‖ * ‖T u v‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (‖T‖ * ‖u‖ * ‖v‖) := by gcongr; exact T.le_opNorm₂ u v
        _ = 1 * ‖L‖ * ‖T‖ * ‖u‖ * ‖v‖ := by ring

private lemma norm_pbPostcomp_le (n : ℕ) : ‖pbPostcomp n‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Uniform derivative bounds on a `C^∞` compactly supported map `Φ : ℝⁿ → ℝⁿ`. -/
lemma exists_compactSupport_deriv_bounds (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    ∃ K₁ K₂ : ℝ, 1 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ x, ‖fderiv ℝ Φ x‖ ≤ K₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ K₂) ∧
      (∀ a b, ‖Φ a - Φ b‖ ≤ K₁ * ‖a - b‖) := by
  have h1 := (hΦ_cd.fderiv_right (m := ∞) (by simp)).continuous.bounded_above_of_compact_support
    (hΦ_cs.fderiv ℝ)
  have h2 := ((hΦ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).continuous.bounded_above_of_compact_support ((hΦ_cs.fderiv ℝ).fderiv ℝ)
  have h3 := (((hΦ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).fderiv_right (m := ∞) (by simp)).continuous.bounded_above_of_compact_support
      (((hΦ_cs.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  obtain ⟨B₃, hB₃⟩ := h3
  refine ⟨max 1 B₁, max 0 (max B₂ B₃), le_max_left _ _, le_max_left _ _,
    fun x ↦ (hB₁ x).trans (le_max_right _ _),
    fun x ↦ (hB₂ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x ↦ (hB₃ x).trans ((le_max_right _ _).trans (le_max_right _ _)),
    fun a b ↦ ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hΦ_cd.differentiable (by simp) x)
    (fun x _ ↦ (hB₁ x).trans (le_max_right _ _)) (mem_univ b) (mem_univ a)

private def pbLiftLipSpatial {α : ℝ≥0} (hα₁ : α < 1) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → Y) {M K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith ⟨K, hK⟩ f) (τ : ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y :=
  let fb := BoundedContinuousFunction.ofNormedAddCommGroup f hlip.continuous M hM
  have hmem : MemHolder 1 (fb : EuclideanSpace ℝ (Fin n) → Y) := by
    change MemHolder 1 f
    exact hlip.holderWith.memHolder
  HolderSpace.compSlabSpaceL (HolderSpace.inclusionL hα₁.le
    (HolderSpace.ofBoundedContinuousFunction fb hmem))

private lemma pbLiftLipSpatial_apply {α : ℝ≥0} (hα₁ : α < 1) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → Y) {M K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith ⟨K, hK⟩ f) (τ : ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    pbLiftLipSpatial hα₁ f hK hM hlip τ p = f p.val.space := by
  dsimp only [pbLiftLipSpatial]
  rw [HolderSpace.compSlabSpaceL_apply, HolderSpace.inclusionL_apply,
    HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

private lemma norm_pbLiftLipSpatial_le {α : ℝ≥0} (hα₁ : α < 1) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → Y) {M K : ℝ} (hM0 : 0 ≤ M) (hK : 0 ≤ K)
    (hM : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith ⟨K, hK⟩ f) (τ : ℝ) :
    ‖pbLiftLipSpatial hα₁ f hK hM hlip τ‖ ≤ M + max (2 * M) K := by
  let fb := BoundedContinuousFunction.ofNormedAddCommGroup f hlip.continuous M hM
  have hmem : MemHolder 1 (fb : EuclideanSpace ℝ (Fin n) → Y) := by
    change MemHolder 1 f
    exact hlip.holderWith.memHolder
  let g : HolderSpace 1 (EuclideanSpace ℝ (Fin n)) Y :=
    HolderSpace.ofBoundedContinuousFunction fb hmem
  have hbcf : ‖g.toBoundedContinuousFunction‖ ≤ M := by
    dsimp only [g]
    rw [HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hlip.continuous hM0 hM
  have hgf : (g : EuclideanSpace ℝ (Fin n) → Y) = f := by
    funext x
    exact HolderSpace.ofBoundedContinuousFunction_apply fb hmem x
  have hsemi1 : (nnHolderNorm 1 (g : _ → _) : ℝ) ≤ K := by
    have h1 : nnHolderNorm 1 (g : _ → _) ≤ ⟨K, hK⟩ := by
      rw [hgf]
      exact hlip.holderWith.nnholderNorm_le
    exact_mod_cast h1
  have hsemiα : (nnHolderNorm α (g : _ → _) : ℝ) ≤ max (2 * M) K := by
    have h1 : (nnHolderNorm α (g : _ → _) : ℝ) ≤
        ((max (2 * ‖g.toBoundedContinuousFunction‖₊) (nnHolderNorm 1 (g : _ → _)) : ℝ≥0) : ℝ) := by
      exact_mod_cast HolderSpace.nnHolderNorm_le_max hα₁.le g
    rw [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm] at h1
    exact h1.trans (max_le_max (by linarith) hsemi1)
  calc ‖pbLiftLipSpatial hα₁ f hK hM hlip τ‖
      ≤ ‖HolderSpace.inclusionL hα₁.le g‖ := HolderSpace.norm_compSlabSpaceL_apply_le _
    _ = ‖(HolderSpace.inclusionL hα₁.le g).toBoundedContinuousFunction‖ +
          (nnHolderNorm α ((HolderSpace.inclusionL hα₁.le g).toBoundedContinuousFunction :
            _ → _) : ℝ) := HolderSpace.norm_def _
    _ = ‖g.toBoundedContinuousFunction‖ + (nnHolderNorm α (g : _ → _) : ℝ) := by
          rw [HolderSpace.toBoundedContinuousFunction_inclusionL,
            HolderSpace.coe_toBoundedContinuousFunction]
    _ ≤ M + max (2 * M) K := add_le_add hbcf hsemiα

private def pbD1Holder {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₁ K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hD1 : ∀ x, ‖fderiv ℝ Φ x‖ ≤ K₁) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (τ : ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  pbLiftLipSpatial hα₁ (fderiv ℝ Φ) hK₂ hD1
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (hΦ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
        (fun x _ ↦ hD2 x) (mem_univ b) (mem_univ a))
    τ

private lemma pbD1Holder_apply {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₁ K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hD1 : ∀ x, ‖fderiv ℝ Φ x‖ ≤ K₁) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (τ : ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    pbD1Holder hα₁ Φ hΦ_cd hK₂ hD1 hD2 τ p = fderiv ℝ Φ p.val.space :=
  pbLiftLipSpatial_apply hα₁ _ hK₂ hD1 _ τ p

private lemma norm_pbD1Holder_le {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hD1 : ∀ x, ‖fderiv ℝ Φ x‖ ≤ K₁) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (τ : ℝ) :
    ‖pbD1Holder hα₁ Φ hΦ_cd hK₂ hD1 hD2 τ‖ ≤ 5 * K₁ + 2 * K₂ := by
  have h := norm_pbLiftLipSpatial_le hα₁ (fderiv ℝ Φ) hK₁ hK₂ hD1
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (hΦ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
        (fun x _ ↦ hD2 x) (mem_univ b) (mem_univ a))
    τ
  exact h.trans (by rcases max_cases (2 * K₁) K₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)

private def pbD2Holder {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (hD3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ K₂)
    (τ : ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) :=
  pbLiftLipSpatial hα₁ (fderiv ℝ (fderiv ℝ Φ)) hK₂ hD2
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ ((hΦ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
          (by simp)).differentiable (by simp) x)
        (fun x _ ↦ hD3 x) (mem_univ b) (mem_univ a))
    τ

private lemma pbD2Holder_apply {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (hD3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ K₂)
    (τ : ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    pbD2Holder hα₁ Φ hΦ_cd hK₂ hD2 hD3 τ p = fderiv ℝ (fderiv ℝ Φ) p.val.space :=
  pbLiftLipSpatial_apply hα₁ _ hK₂ hD2 _ τ p

private lemma norm_pbD2Holder_le {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (hD3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ K₂)
    (τ : ℝ) :
    ‖pbD2Holder hα₁ Φ hΦ_cd hK₂ hD2 hD3 τ‖ ≤ 3 * K₂ := by
  have h := norm_pbLiftLipSpatial_le hα₁ (fderiv ℝ (fderiv ℝ Φ)) hK₂ hK₂ hD2
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ ((hΦ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
          (by simp)).differentiable (by simp) x)
        (fun x _ ↦ hD3 x) (mem_univ b) (mem_univ a))
    τ
  exact h.trans (by rcases max_cases (2 * K₂) K₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)

private def pbLipConst (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) : ℝ≥0 :=
  ⟨(exists_compactSupport_deriv_bounds Φ hΦ_cd hΦ_cs).choose,
    by linarith [(exists_compactSupport_deriv_bounds Φ hΦ_cd hΦ_cs).choose_spec.choose_spec.1]⟩

private lemma pbMapLip (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) (τ : ℝ) :
    LipschitzWith (pbLipConst Φ hΦ_cd hΦ_cs) (slabSpaceMap (a := 0) (b := τ) Φ) := by
  let hb := exists_compactSupport_deriv_bounds Φ hΦ_cd hΦ_cs
  have hK₁ : 1 ≤ pbLipConst Φ hΦ_cd hΦ_cs := by
    dsimp only [pbLipConst]
    exact_mod_cast hb.choose_spec.choose_spec.1
  have hΦ_lip : LipschitzWith (pbLipConst Φ hΦ_cd hΦ_cs) Φ :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      change ‖Φ a - Φ b‖ ≤
        (exists_compactSupport_deriv_bounds Φ hΦ_cd hΦ_cs).choose * ‖a - b‖
      exact hb.choose_spec.choose_spec.2.2.2.2.2 a b
  simpa only [max_eq_left hK₁] using lipschitzWith_slabSpaceMap (a := 0) (b := τ) hΦ_lip

private lemma hasSpatialFDerivAt_compSmoothC2 {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d1 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hd1 : ∀ p, d1 p = fderiv ℝ Φ p.val.space)
    (hm : LipschitzWith (pbLipConst Φ hΦ_cd hΦ_cs) (slabSpaceMap (a := 0) (b := τ) Φ))
    (t : Icc (0 : ℝ) τ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun y ↦ ((valueL v).compContinuous ⟨_, hm.continuous⟩) (slabMk y t))
      ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).compHolder₂
          (HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v))
          d1).toBoundedContinuousFunction) (slabMk x t))
      x := by
  have h1 := (v.hasSpatialFDerivAt t (Φ x)).comp x
    (hΦ_cd.differentiable (by simp) x).hasFDerivAt
  refine (h1.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [slabSpaceMap_slabMk]
  · ext w
    rw [HolderSpace.coe_toBoundedContinuousFunction, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      HolderSpace.compLipschitzL_apply, spatialFDerivHolderL_apply, hd1,
      slabSpaceMap_slabMk, space_slabMk]
    rfl

private lemma hasSpatialSecondFDerivAt_compSmoothC2_fderiv_eq {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d1 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (d2 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)))
    (hd1 : ∀ p, d1 p = fderiv ℝ Φ p.val.space)
    (hd2 : ∀ p, d2 p = fderiv ℝ (fderiv ℝ Φ) p.val.space)
    (hm : LipschitzWith (pbLipConst Φ hΦ_cd hΦ_cs) (slabSpaceMap (a := 0) (b := τ) Φ))
    (t : Icc (0 : ℝ) τ) (x : EuclideanSpace ℝ (Fin n)) :
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ).deriv₂
      (spatialFDerivL v (slabMk (Φ x) t), fderiv ℝ Φ x)).comp
      (((spatialSecondFDerivL v (slabMk (Φ x) t)).comp (fderiv ℝ Φ x)).prod
        (fderiv ℝ (fderiv ℝ Φ) x)) =
    ((pbPrecompRight n).compHolder₂
        ((pbPrecompLeft n).compHolder₂
          (HolderSpace.compLipschitzL _ hm (spatialSecondFDerivL v)) d1) d1 +
      (pbPostcomp n).compHolder₂
        (HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v)) d2) (slabMk x t) := by
  ext u w
  have hslp : slabSpaceMap (a := 0) (b := τ) Φ (slabMk x t) = slabMk (Φ x) t := by
    apply Subtype.ext; ext <;> simp [slabSpaceMap_slabMk]
  have hrhs1 : ((pbPrecompRight n).compHolder₂
      ((pbPrecompLeft n).compHolder₂
        (HolderSpace.compLipschitzL _ hm (spatialSecondFDerivL v)) d1) d1) (slabMk x t) u w =
      spatialSecondFDerivL v (slabMk (Φ x) t) (fderiv ℝ Φ x u) (fderiv ℝ Φ x w) := by
    rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.compHolder₂_apply]
    dsimp only [pbPrecompRight, pbPrecompLeft]
    simp only [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    rw [HolderSpace.compLipschitzL_apply, hslp, hd1 (slabMk x t), space_slabMk]
  have hrhs2 : ((pbPostcomp n).compHolder₂
      (HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v)) d2) (slabMk x t) u w =
      spatialFDerivL v (slabMk (Φ x) t) (fderiv ℝ (fderiv ℝ Φ) x u w) := by
    rw [ContinuousLinearMap.compHolder₂_apply]
    dsimp only [pbPostcomp]
    simp only [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
    rw [HolderSpace.compLipschitzL_apply, spatialFDerivHolderL_apply, hslp, hd2 (slabMk x t),
      space_slabMk]
  rw [HolderSpace.add_apply, _root_.add_apply, _root_.add_apply, hrhs1, hrhs2]
  change (spatialFDerivL v (slabMk (Φ x) t)) ((fderiv ℝ (fderiv ℝ Φ) x) u w) +
      ((spatialSecondFDerivL v (slabMk (Φ x) t)).comp (fderiv ℝ Φ x) u) (fderiv ℝ Φ x w) =
    spatialSecondFDerivL v (slabMk (Φ x) t) (fderiv ℝ Φ x u) (fderiv ℝ Φ x w) +
      spatialFDerivL v (slabMk (Φ x) t) (fderiv ℝ (fderiv ℝ Φ) x u w)
  rw [add_comm]; rfl

private lemma hasSpatialSecondFDerivAt_compSmoothC2 {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d1 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (d2 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)))
    (hd1 : ∀ p, d1 p = fderiv ℝ Φ p.val.space)
    (hd2 : ∀ p, d2 p = fderiv ℝ (fderiv ℝ Φ) p.val.space)
    (hm : LipschitzWith (pbLipConst Φ hΦ_cd hΦ_cs) (slabSpaceMap (a := 0) (b := τ) Φ))
    (t : Icc (0 : ℝ) τ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun y ↦ (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).compHolder₂
          (HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v))
          d1).toBoundedContinuousFunction) (slabMk y t))
      (((pbPrecompRight n).compHolder₂
          ((pbPrecompLeft n).compHolder₂
            (HolderSpace.compLipschitzL _ hm (spatialSecondFDerivL v)) d1) d1 +
        (pbPostcomp n).compHolder₂
          (HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v)) d2) (slabMk x t))
      x := by
  have hdg : HasFDerivAt (fun y ↦ spatialFDerivL v (slabMk (Φ y) t))
      ((spatialSecondFDerivL v (slabMk (Φ x) t)).comp (fderiv ℝ Φ x)) x :=
    (v.hasSpatialSecondFDerivAt t (Φ x)).comp x
      (hΦ_cd.differentiable (by simp) x).hasFDerivAt
  have hdf : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
    ((hΦ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hcomp := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt_of_bilinear hdg hdf
  refine (hcomp.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv
    (hasSpatialSecondFDerivAt_compSmoothC2_fderiv_eq hα₁ Φ hΦ_cd hΦ_cs hτ v d1 d2 hd1 hd2 hm t x)
  ext w
  rw [HolderSpace.coe_toBoundedContinuousFunction, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    HolderSpace.compLipschitzL_apply, spatialFDerivHolderL_apply, hd1,
    slabSpaceMap_slabMk, space_slabMk]
  rfl

/-- Smooth spatial pullback `v ↦ v ∘ Φ` in `ParabolicC2HolderSpace α ℝⁿ ℝ hτ` for any `C^∞`
compactly supported spatial map `Φ : ℝⁿ → ℝⁿ`. -/
def compSmoothC2 {α : ℝ≥0} (_hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  let hb := exists_compactSupport_deriv_bounds Φ hΦ_cd hΦ_cs
  let hm := pbMapLip Φ hΦ_cd hΦ_cs τ
  let d1 := pbD1Holder hα₁ Φ hΦ_cd hb.choose_spec.choose_spec.2.1
      hb.choose_spec.choose_spec.2.2.1 hb.choose_spec.choose_spec.2.2.2.1 τ
  let d2 := pbD2Holder hα₁ Φ hΦ_cd hb.choose_spec.choose_spec.2.1
      hb.choose_spec.choose_spec.2.2.2.1 hb.choose_spec.choose_spec.2.2.2.2.1 τ
  let Dv_m := HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v)
  let D2v_m := HolderSpace.compLipschitzL _ hm (spatialSecondFDerivL v)
  let uVal := (valueL v).compContinuous ⟨_, hm.continuous⟩
  let uGrad := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).compHolder₂ Dv_m d1).toBoundedContinuousFunction
  let uHess := (pbPrecompRight n).compHolder₂
      ((pbPrecompLeft n).compHolder₂ D2v_m d1) d1 +
      (pbPostcomp n).compHolder₂ Dv_m d2
  let uTime := HolderSpace.compLipschitzL _ hm (timeDerivL v)
  ParabolicC2HolderSpace.mk uVal uGrad uHess uTime
    (hasSpatialFDerivAt_compSmoothC2 hα₁ Φ hΦ_cd hΦ_cs hτ v d1
      (pbD1Holder_apply hα₁ Φ hΦ_cd _ _ _ τ) hm)
    (hasSpatialSecondFDerivAt_compSmoothC2 hα₁ Φ hΦ_cd hΦ_cs hτ v d1 d2
      (pbD1Holder_apply hα₁ Φ hΦ_cd _ _ _ τ)
      (pbD2Holder_apply hα₁ Φ hΦ_cd _ _ _ τ) hm)
    (fun x t ↦ by
      have h := v.hasTimeDerivWithinAt (Φ x) t
      have hf : timeExtension hτ.le uVal x = timeExtension hτ.le (valueL v) (Φ x) := by
        funext s; simp [uVal, timeExtension_def, slabSpaceMap_slabMk]
      have hd : uTime (slabMk x t) = timeDerivL v (slabMk (Φ x) t) := by
        dsimp only [uTime]; rw [HolderSpace.compLipschitzL_apply, slabSpaceMap_slabMk]
      rw [hf, hd]; exact h)

/-- Pointwise evaluation of the smooth spatial pullback `compSmoothC2`. -/
@[simp] lemma compSmoothC2_apply {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v p = v (slabSpaceMap Φ p) := by
  change valueL (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p = valueL v (slabSpaceMap Φ p)
  rw [compSmoothC2, valueL_mk]; rfl

/-- Time derivative evaluation for the smooth spatial pullback `compSmoothC2`. -/
lemma timeDerivL_compSmoothC2 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    timeDerivL (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p =
      timeDerivL v (slabSpaceMap Φ p) := by
  rw [compSmoothC2, timeDerivL_mk, HolderSpace.compLipschitzL_apply]

/-- First spatial Fréchet derivative evaluation for the smooth spatial pullback `compSmoothC2`. -/
lemma spatialFDerivL_compSmoothC2 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (w : EuclideanSpace ℝ (Fin n)) :
    spatialFDerivL (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p w =
      spatialFDerivL v (slabSpaceMap Φ p) (fderiv ℝ Φ p.val.space w) := by
  rw [compSmoothC2, spatialFDerivL_mk]
  simp only [HolderSpace.coe_toBoundedContinuousFunction, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  rw [HolderSpace.compLipschitzL_apply, spatialFDerivHolderL_apply, pbD1Holder_apply]

/-- Second spatial Fréchet derivative evaluation for the smooth spatial pullback `compSmoothC2`. -/
lemma spatialSecondFDerivL_compSmoothC2 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (u w : EuclideanSpace ℝ (Fin n)) :
    spatialSecondFDerivL (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p u w =
      spatialSecondFDerivL v (slabSpaceMap Φ p)
          (fderiv ℝ Φ p.val.space u) (fderiv ℝ Φ p.val.space w) +
        spatialFDerivL v (slabSpaceMap Φ p) (fderiv ℝ (fderiv ℝ Φ) p.val.space u w) := by
  rw [compSmoothC2, spatialSecondFDerivL_mk]
  dsimp only [pbPrecompRight, pbPrecompLeft, pbPostcomp]
  simp only [HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply, _root_.add_apply,
    LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [HolderSpace.compLipschitzL_apply, HolderSpace.compLipschitzL_apply,
    spatialFDerivHolderL_apply, pbD1Holder_apply, pbD2Holder_apply]

/-- Linearity of `compSmoothC2` under subtraction. -/
lemma compSmoothC2_sub {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v₁ v₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ (v₁ - v₂) =
      compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v₁ -
      compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v₂ := by
  ext p; simp

private lemma norm_spatialFDerivHolderL_compSmoothC2_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) {K₁ D₁ : ℝ}
    (hK₁ : 1 ≤ K₁)
    (hm : LipschitzWith (pbLipConst Φ hΦ_cd hΦ_cs) (slabSpaceMap (a := 0) (b := τ) Φ))
    (d1 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hd1_eq : ∀ p, d1 p = fderiv ℝ Φ p.val.space) (hd1_le : ‖d1‖ ≤ D₁)
    (hcomp_le : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y),
      ‖HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ) hm f‖ ≤ K₁ * ‖f‖) :
    ‖spatialFDerivHolderL hα₁.le (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤
      K₁ * D₁ * ‖spatialFDerivHolderL hα₁.le v‖ := by
  let Bcomp := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
  let Dv_m := HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ) hm
    (spatialFDerivHolderL hα₁.le v)
  have heq : spatialFDerivHolderL hα₁.le (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) =
      Bcomp.compHolder₂ Dv_m d1 := by
    ext p u; rw [spatialFDerivHolderL_apply, ContinuousLinearMap.compHolder₂_apply]
    change spatialFDerivL (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p u = (Dv_m p).comp (d1 p) u
    rw [ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply,
      spatialFDerivHolderL_apply, hd1_eq p]
    exact spatialFDerivL_compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v p u
  rw [heq]
  have hclm : ‖Bcomp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun A B ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
  have hDv_le : ‖Dv_m‖ ≤ K₁ * ‖spatialFDerivHolderL hα₁.le v‖ := hcomp_le _
  have hK₁_nn : 0 ≤ K₁ := by linarith [hK₁]
  calc ‖Bcomp.compHolder₂ Dv_m d1‖ ≤ ‖Bcomp‖ * ‖Dv_m‖ * ‖d1‖ := Bcomp.norm_compHolder₂_apply_le _ _
    _ ≤ 1 * (K₁ * ‖spatialFDerivHolderL hα₁.le v‖) * D₁ :=
        mul_le_mul (mul_le_mul hclm hDv_le (norm_nonneg _) zero_le_one)
          hd1_le (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg hK₁_nn (norm_nonneg _)))
    _ = K₁ * D₁ * ‖spatialFDerivHolderL hα₁.le v‖ := by ring

private lemma norm_spatialSecondFDerivL_compSmoothC2_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) {K₁ D₁ D₂ : ℝ}
    (hm : LipschitzWith (pbLipConst Φ hΦ_cd hΦ_cs) (slabSpaceMap (a := 0) (b := τ) Φ))
    (d1 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (d2 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hd1_eq : ∀ p, d1 p = fderiv ℝ Φ p.val.space)
    (hd2_eq : ∀ p, d2 p = fderiv ℝ (fderiv ℝ Φ) p.val.space)
    (hd1_le : ‖d1‖ ≤ D₁) (hd2_le : ‖d2‖ ≤ D₂)
    (hcomp_le : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y),
      ‖HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ) hm f‖ ≤ K₁ * ‖f‖) :
    ‖spatialSecondFDerivL (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤
      K₁ * D₁ ^ 2 * ‖spatialSecondFDerivL v‖ + K₁ * D₂ * ‖spatialFDerivHolderL hα₁.le v‖ := by
  let hsp := (exists_compactSupport_deriv_bounds Φ hΦ_cd hΦ_cs).choose_spec.choose_spec
  have hd1_def : pbD1Holder hα₁ Φ hΦ_cd hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 τ = d1 := by
    ext p; rw [pbD1Holder_apply, hd1_eq p]
  have hd2_def : pbD2Holder hα₁ Φ hΦ_cd hsp.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 τ = d2 := by
    ext p; rw [pbD2Holder_apply, hd2_eq p]
  rw [compSmoothC2, spatialSecondFDerivL_mk, hd1_def, hd2_def]
  let Dv_m := HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ) hm
    (spatialFDerivHolderL hα₁.le v)
  let D2v_m := HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ) hm
    (spatialSecondFDerivL v)
  have hA2 :=
    (pbPrecompRight n).norm_compHolder₂_apply_le ((pbPrecompLeft n).compHolder₂ D2v_m d1) d1
  have hB := (pbPostcomp n).norm_compHolder₂_apply_le Dv_m d2
  have hbL := norm_pbPrecompLeft_le n
  have hbR := norm_pbPrecompRight_le n
  have hbP := norm_pbPostcomp_le n
  have hDv_le : ‖Dv_m‖ ≤ K₁ * ‖spatialFDerivHolderL hα₁.le v‖ := hcomp_le _
  have hD2_le : ‖D2v_m‖ ≤ K₁ * ‖spatialSecondFDerivL v‖ := hcomp_le _
  have hD1_nn : 0 ≤ D₁ := (norm_nonneg d1).trans hd1_le
  have hK1_nn : 0 ≤ K₁ * ‖spatialSecondFDerivL v‖ := (norm_nonneg D2v_m).trans hD2_le
  have hK1v_nn : 0 ≤ K₁ * ‖spatialFDerivHolderL hα₁.le v‖ := (norm_nonneg Dv_m).trans hDv_le
  have h1 : ‖(pbPrecompRight n).compHolder₂ ((pbPrecompLeft n).compHolder₂ D2v_m d1) d1‖ ≤
      K₁ * D₁ ^ 2 * ‖spatialSecondFDerivL v‖ := by
    calc _ ≤ ‖pbPrecompRight n‖ * ‖(pbPrecompLeft n).compHolder₂ D2v_m d1‖ * ‖d1‖ := hA2
      _ ≤ 1 * (‖pbPrecompLeft n‖ * ‖D2v_m‖ * ‖d1‖) * D₁ := by
          gcongr; exact (pbPrecompLeft n).norm_compHolder₂_apply_le D2v_m d1
      _ ≤ 1 * (1 * (K₁ * ‖spatialSecondFDerivL v‖) * D₁) * D₁ := by gcongr
      _ = K₁ * D₁ ^ 2 * ‖spatialSecondFDerivL v‖ := by ring
  have h2 : ‖(pbPostcomp n).compHolder₂ Dv_m d2‖ ≤ K₁ * D₂ * ‖spatialFDerivHolderL hα₁.le v‖ := by
    calc _ ≤ ‖pbPostcomp n‖ * ‖Dv_m‖ * ‖d2‖ := hB
      _ ≤ 1 * (K₁ * ‖spatialFDerivHolderL hα₁.le v‖) * D₂ := by gcongr
      _ = K₁ * D₂ * ‖spatialFDerivHolderL hα₁.le v‖ := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Uniform operator-style norm bound for `compSmoothC2 Φ v` independent of `τ` and `v`. -/
lemma exists_norm_compSmoothC2_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    ∃ C_pb : ℝ, 0 < C_pb ∧ ∀ {τ : ℝ} (hτ : 0 < τ)
      (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ),
      ‖compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v‖ ≤ C_pb * ‖v‖ ∧
      ‖valueHolderL hα₁.le (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ +
        ‖spatialFDerivHolderL hα₁.le (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤
        C_pb * (‖valueHolderL hα₁.le v‖ + ‖spatialFDerivHolderL hα₁.le v‖) := by
  classical
  let hb := exists_compactSupport_deriv_bounds Φ hΦ_cd hΦ_cs
  let K₁ : ℝ := hb.choose
  let K₂ : ℝ := hb.choose_spec.choose
  have hspec := hb.choose_spec.choose_spec
  have hK₁ : 1 ≤ K₁ := hspec.1
  have hK₂ : 0 ≤ K₂ := hspec.2.1
  have hD1 := hspec.2.2.1
  have hD2 := hspec.2.2.2.1
  have hD3 := hspec.2.2.2.2.1
  let D₁ := 5 * K₁ + 2 * K₂
  let D₂ := 3 * K₂
  have hD₁_pos : 0 < D₁ := by positivity
  let C_pb : ℝ := max (1 + 2 * K₁ + K₁ * D₁ ^ 2 + 24 * K₁ * D₂) (2 * K₁ * D₁ + 1)
  refine ⟨C_pb, by positivity, fun {τ} hτ v ↦ ?_⟩
  let hm := pbMapLip Φ hΦ_cd hΦ_cs τ
  have hcomp_le : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y),
      ‖HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ) hm f‖ ≤ K₁ * ‖f‖ := by
    intro Y _ _ f
    have h1 := (HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ) hm).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le hm) f
    have hKcoe : ((pbLipConst Φ hΦ_cd hΦ_cs : ℝ≥0) : ℝ) = K₁ := rfl
    have h2 : max (1 : ℝ) (((pbLipConst Φ hΦ_cd hΦ_cs : ℝ≥0) : ℝ) ^ (α : ℝ)) ≤ K₁ := by
      rw [hKcoe]
      refine max_le hK₁ ?_
      exact (Real.rpow_le_rpow_of_exponent_le hK₁ (by exact_mod_cast hα₁.le)).trans_eq
        (Real.rpow_one K₁)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg f))
  set w := compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v
  let d1 := pbD1Holder hα₁ Φ hΦ_cd hK₂ hD1 hD2 τ
  let d2 := pbD2Holder hα₁ Φ hΦ_cd hK₂ hD2 hD3 τ
  have hd1_le : ‖d1‖ ≤ D₁ := norm_pbD1Holder_le hα₁ Φ hΦ_cd (by linarith) hK₂ hD1 hD2 τ
  have hd2_le : ‖d2‖ ≤ D₂ := norm_pbD2Holder_le hα₁ Φ hΦ_cd hK₂ hD2 hD3 τ
  have hval_le : ‖valueL w‖ ≤ ‖valueL v‖ := by
    change ‖valueL (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤ ‖valueL v‖
    rw [compSmoothC2, valueL_mk]; exact BoundedContinuousFunction.norm_compContinuous_le _ _
  have hgrad_le : ‖spatialFDerivL w‖ ≤ K₁ * ‖spatialFDerivL v‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    change ‖spatialFDerivL w p‖ ≤ _
    have hpt : spatialFDerivL w p =
        (spatialFDerivL v (slabSpaceMap Φ p)).comp (fderiv ℝ Φ p.val.space) := by
      ext u; exact spatialFDerivL_compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v p u
    rw [hpt]
    calc ‖(spatialFDerivL v (slabSpaceMap Φ p)).comp (fderiv ℝ Φ p.val.space)‖
        ≤ ‖spatialFDerivL v (slabSpaceMap Φ p)‖ * ‖fderiv ℝ Φ p.val.space‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖spatialFDerivL v‖ * K₁ :=
          mul_le_mul ((spatialFDerivL v).norm_coe_le_norm _) (hD1 _) (norm_nonneg _) (norm_nonneg _)
      _ = K₁ * ‖spatialFDerivL v‖ := mul_comm _ _
  have htime_le : ‖timeDerivL w‖ ≤ K₁ * ‖timeDerivL v‖ := by
    change ‖timeDerivL (compSmoothC2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤ _
    rw [compSmoothC2, timeDerivL_mk]; exact hcomp_le (timeDerivL v)
  have hDvh_24 : ‖spatialFDerivHolderL hα₁.le v‖ ≤ 24 * ‖v‖ := by
    have := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα₁.le v
    linarith [norm_nonneg (valueHolderL hα₁.le v)]
  have hhess_le : ‖spatialSecondFDerivL w‖ ≤
      K₁ * D₁ ^ 2 * ‖spatialSecondFDerivL v‖ + K₁ * D₂ * ‖spatialFDerivHolderL hα₁.le v‖ :=
    norm_spatialSecondFDerivL_compSmoothC2_le hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v hm d1 d2
      (pbD1Holder_apply hα₁ Φ hΦ_cd _ _ _ τ) (pbD2Holder_apply hα₁ Φ hΦ_cd _ _ _ τ)
      hd1_le hd2_le hcomp_le
  have hlow_val : ‖valueHolderL hα₁.le w‖ ≤ K₁ * ‖valueHolderL hα₁.le v‖ := by
    have heq : valueHolderL hα₁.le w =
        HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ) hm
          (valueHolderL hα₁.le v) := by
      ext p; dsimp only [w]
      rw [valueHolderL_apply, compSmoothC2_apply,
        HolderSpace.compLipschitzL_apply, valueHolderL_apply]
    rw [heq]; exact hcomp_le _
  have hlow_grad : ‖spatialFDerivHolderL hα₁.le w‖ ≤ K₁ * D₁ * ‖spatialFDerivHolderL hα₁.le v‖ :=
    norm_spatialFDerivHolderL_compSmoothC2_le hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v hK₁ hm d1
      (pbD1Holder_apply hα₁ Φ hΦ_cd _ _ _ τ) hd1_le hcomp_le
  constructor
  · have hnv := ParabolicC2HolderSpace.norm_eq v
    have hV_le : ‖valueL v‖ ≤ ‖v‖ := by
      linarith only [hnv, norm_nonneg (spatialFDerivL v), norm_nonneg (spatialSecondFDerivL v),
        norm_nonneg (timeDerivL v)]
    have hG_le : ‖spatialFDerivL v‖ ≤ ‖v‖ := by
      linarith only [hnv, norm_nonneg (valueL v), norm_nonneg (spatialSecondFDerivL v),
        norm_nonneg (timeDerivL v)]
    have hD2_le : ‖spatialSecondFDerivL v‖ ≤ ‖v‖ := by
      linarith only [hnv, norm_nonneg (valueL v), norm_nonneg (spatialFDerivL v),
        norm_nonneg (timeDerivL v)]
    have hT_le : ‖timeDerivL v‖ ≤ ‖v‖ := by
      linarith only [hnv, norm_nonneg (valueL v), norm_nonneg (spatialFDerivL v),
        norm_nonneg (spatialSecondFDerivL v)]
    calc ‖w‖ = ‖valueL w‖ + ‖spatialFDerivL w‖ + (‖spatialSecondFDerivL w‖ + ‖timeDerivL w‖) :=
          ParabolicC2HolderSpace.norm_eq w
      _ ≤ ‖valueL v‖ + K₁ * ‖spatialFDerivL v‖ +
            ((K₁ * D₁ ^ 2 * ‖spatialSecondFDerivL v‖ + K₁ * D₂ * ‖spatialFDerivHolderL hα₁.le v‖) +
              K₁ * ‖timeDerivL v‖) :=
          add_le_add (add_le_add hval_le hgrad_le) (add_le_add hhess_le htime_le)
      _ ≤ ‖v‖ + K₁ * ‖v‖ + ((K₁ * D₁ ^ 2 * ‖v‖ + 24 * K₁ * D₂ * ‖v‖) + K₁ * ‖v‖) := by
          have h1 : K₁ * ‖spatialFDerivL v‖ ≤ K₁ * ‖v‖ :=
            mul_le_mul_of_nonneg_left hG_le (by linarith only [hK₁])
          have h2 : K₁ * D₁ ^ 2 * ‖spatialSecondFDerivL v‖ ≤ K₁ * D₁ ^ 2 * ‖v‖ :=
            mul_le_mul_of_nonneg_left hD2_le (by positivity)
          have h3 : K₁ * D₂ * ‖spatialFDerivHolderL hα₁.le v‖ ≤ 24 * K₁ * D₂ * ‖v‖ :=
            (mul_le_mul_of_nonneg_left hDvh_24 (by positivity)).trans_eq (by ring)
          have h4 : K₁ * ‖timeDerivL v‖ ≤ K₁ * ‖v‖ :=
            mul_le_mul_of_nonneg_left hT_le (by linarith only [hK₁])
          gcongr
      _ = (1 + 2 * K₁ + K₁ * D₁ ^ 2 + 24 * K₁ * D₂) * ‖v‖ := by ring
      _ ≤ C_pb * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
  · have h_nn : 0 ≤ K₁ * D₁ := by positivity
    have h_cb : K₁ ≤ C_pb := (le_mul_of_one_le_right (by linarith only [hK₁])
      (by change (1 : ℝ) ≤ 5 * K₁ + 2 * K₂; linarith only [hK₁, hK₂])).trans
      ((by linarith only [h_nn] : K₁ * D₁ ≤ 2 * K₁ * D₁ + 1).trans (le_max_right _ _))
    have h_cb2 : K₁ * D₁ ≤ C_pb :=
      (by linarith only [h_nn] : K₁ * D₁ ≤ 2 * K₁ * D₁ + 1).trans (le_max_right _ _)
    have hv_nn := norm_nonneg (valueHolderL hα₁.le v)
    have hg_nn := norm_nonneg (spatialFDerivHolderL hα₁.le v)
    calc ‖valueHolderL hα₁.le w‖ + ‖spatialFDerivHolderL hα₁.le w‖
        ≤ K₁ * ‖valueHolderL hα₁.le v‖ + K₁ * D₁ * ‖spatialFDerivHolderL hα₁.le v‖ :=
          add_le_add hlow_val hlow_grad
      _ ≤ C_pb * ‖valueHolderL hα₁.le v‖ + C_pb * ‖spatialFDerivHolderL hα₁.le v‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h_cb hv_nn)
            (mul_le_mul_of_nonneg_right h_cb2 hg_nn)
      _ = C_pb * (‖valueHolderL hα₁.le v‖ + ‖spatialFDerivHolderL hα₁.le v‖) := by ring

end SmoothPullback

/-! ### Section 3: Parabolic Hölder localization and finite-overlap bounds -/

section HolderLocalization

/-- Zero-initial solutions in `ParabolicC2HolderSpace` satisfy `‖D²v‖_{C⁰} ≤ τ^{α/2} ‖v‖`. -/
lemma norm_spatialSecondFDerivL_bcf_le_of_zero_init {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv0 : ∀ x, v (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ ≤ τ ^ ((α : ℝ) / 2) * ‖v‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  let t₀ : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  have hslice0 : (fun y : EuclideanSpace ℝ (Fin n) ↦ v (slabMk y t₀)) = 0 := by
    funext y; exact hv0 y
  have hgrad0 : (fun y : EuclideanSpace ℝ (Fin n) ↦ spatialFDerivL v (slabMk y t₀)) = 0 := by
    funext y
    rw [← (v.hasSpatialFDerivAt t₀ y).fderiv, hslice0]
    simp
  have hd2_0 : spatialSecondFDerivL v (slabMk x t₀) = 0 := by
    rw [← (v.hasSpatialSecondFDerivAt t₀ x).fderiv, hgrad0]; simp
  have hh := (spatialSecondFDerivL v).holderWith (slabMk x t) (slabMk x t₀)
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
  have hreal : dist (spatialSecondFDerivL v (slabMk x t)) (spatialSecondFDerivL v (slabMk x t₀)) ≤
      (nnHolderNorm α (spatialSecondFDerivL v : _ → _) : ℝ) *
        dist (slabMk x t) (slabMk x t₀) ^ (α : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  rw [hd2_0, dist_zero_right] at hreal
  have hdist : dist (slabMk x t) (slabMk x t₀) ≤ τ ^ (1 / 2 : ℝ) := by
    have he := edist_slabMk (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ) x x t t₀
    rw [edist_self, zero_add, edist_dist, Subtype.edist_eq, edist_dist] at he
    have hdt : dist (t : ℝ) (t₀ : ℝ) ≤ τ := by
      rw [Real.dist_eq]; dsimp only [t₀]
      rw [sub_zero, abs_of_nonneg t.property.1]; exact t.property.2
    have he_le : ENNReal.ofReal (dist (t : ℝ) (t₀ : ℝ) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (τ ^ (1 / 2 : ℝ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg hdt (by norm_num))
    rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at he_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (he.le.trans he_le)
  have hpow : dist (slabMk x t) (slabMk x t₀) ^ (α : ℝ) ≤ τ ^ ((α : ℝ) / 2) := by
    calc dist (slabMk x t) (slabMk x t₀) ^ (α : ℝ)
        ≤ (τ ^ (1 / 2 : ℝ)) ^ (α : ℝ) := Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg
      _ = τ ^ ((1 / 2 : ℝ) * (α : ℝ)) := (Real.rpow_mul hτ.le _ _).symm
      _ = τ ^ ((α : ℝ) / 2) := by ring_nf
  have hnn : (nnHolderNorm α (spatialSecondFDerivL v : _ → _) : ℝ) ≤ ‖v‖ := by
    have h1 : (nnHolderNorm α (spatialSecondFDerivL v : _ → _) : ℝ) ≤
        ‖spatialSecondFDerivL v‖ := by
      simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
        (spatialSecondFDerivL v).nnHolderNorm_le
    have hnv := ParabolicC2HolderSpace.norm_eq v
    have h2 : ‖spatialSecondFDerivL v‖ ≤ ‖v‖ := by
      linarith [hnv, norm_nonneg (valueL v), norm_nonneg (spatialFDerivL v),
        norm_nonneg (timeDerivL v)]
    exact h1.trans h2
  rw [HolderSpace.toBoundedContinuousFunction_apply]
  exact (hreal.trans (mul_le_mul hnn hpow (Real.rpow_nonneg dist_nonneg _)
    (norm_nonneg v))).trans_eq (mul_comm _ _)

/-- Localized cutoff-product estimate for `ζ • (B (φ - const φ₀) M)` where `ζ = 0` outside
`S`, `|ζ| ≤ 1`, and `‖φ p - φ₀‖ ≤ δ` on `S`. -/
lemma norm_lsmul_cutoff_sub_const_compHolder₂_le {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α : ℝ≥0} (B : Y →L[ℝ] Z →L[ℝ] ℝ) {K_B : ℝ} (hKB : ‖B‖ ≤ K_B)
    (φ : HolderSpace α X Y) (φ₀ : Y) (ζ : HolderSpace α X ℝ) (M : HolderSpace α X Z)
    {S : Set X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hζ_le : ∀ p, ‖ζ p‖ ≤ 1) (hζ_supp : ∀ p ∉ S, ζ p = 0)
    (hφ_S : ∀ p ∈ S, ‖φ p - φ₀‖ ≤ δ) :
    ‖B.compHolder₂ (φ - HolderSpace.const φ₀)
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M)‖ ≤
      K_B * (δ * (‖M‖ + (nnHolderNorm α (ζ : _ → _) : ℝ) * ‖M.toBoundedContinuousFunction‖) +
        ‖φ‖ * ‖M.toBoundedContinuousFunction‖) := by
  let L := φ - HolderSpace.const φ₀
  have hKB_nn : 0 ≤ K_B := (norm_nonneg B).trans hKB
  have hG_base : ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M‖ ≤
      ‖M‖ + (nnHolderNorm α (ζ : _ → _) : ℝ) * ‖M.toBoundedContinuousFunction‖ := by
    have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).norm_compHolder₂_apply_le_of_eq_zero ζ M
      (s := Set.univ) (δ := 1) (fun p _ ↦ by simpa using hζ_le p)
      (fun p hp ↦ (hp (mem_univ p)).elim)
    have hl : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Z)‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
    refine h.trans ?_
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by norm_num)
  have hG_bcf : ‖((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂
      ζ M).toBoundedContinuousFunction‖ ≤ ‖M.toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
    rw [HolderSpace.coe_toBoundedContinuousFunction, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.lsmul_apply, norm_smul]
    have hM_le : ‖M p‖ ≤ ‖M.toBoundedContinuousFunction‖ := by
      simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
        M.toBoundedContinuousFunction.norm_coe_le_norm p
    exact (mul_le_mul (hζ_le p) hM_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hG_zero : ∀ p ∉ S, ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M) p = 0 :=
    fun p hp ↦ by
      rw [ContinuousLinearMap.compHolder₂_apply, hζ_supp p hp,
        ContinuousLinearMap.lsmul_apply, zero_smul]
  have hL_semi : (nnHolderNorm α (L : _ → _) : ℝ) ≤ ‖φ‖ := by
    have hhold : HolderWith (nnHolderNorm α (φ : _ → _)) α (L : _ → _) := fun p q ↦ by
      simpa only [L, HolderSpace.sub_apply, HolderSpace.const_apply, edist_sub_right] using
        φ.holderWith p q
    exact (by exact_mod_cast hhold.nnholderNorm_le :
      (nnHolderNorm α (L : _ → _) : ℝ) ≤ (nnHolderNorm α (φ : _ → _) : ℝ)).trans
      (by simpa only [HolderSpace.coe_toBoundedContinuousFunction] using φ.nnHolderNorm_le)
  have hT := B.norm_compHolder₂_apply_le_of_eq_zero L
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M) (s := S) (δ := (⟨δ, hδ⟩ : ℝ≥0))
    (fun p hp ↦ by
      dsimp only [L]; rw [HolderSpace.sub_apply, HolderSpace.const_apply]
      change ‖φ p - φ₀‖ ≤ (⟨δ, hδ⟩ : ℝ≥0); simpa only [NNReal.coe_mk] using hφ_S p hp)
    hG_zero
  calc ‖B.compHolder₂ L ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M)‖
      ≤ ‖B‖ * ((⟨δ, hδ⟩ : ℝ≥0) * ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M‖ +
          (nnHolderNorm α (L : _ → _) : ℝ) * ‖((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂
              ζ M).toBoundedContinuousFunction‖) := hT
    _ ≤ K_B * (δ * (‖M‖ + (nnHolderNorm α (ζ : _ → _) : ℝ) * ‖M.toBoundedContinuousFunction‖) +
          ‖φ‖ * ‖M.toBoundedContinuousFunction‖) :=
        mul_le_mul hKB (add_le_add (mul_le_mul_of_nonneg_left hG_base hδ)
          (mul_le_mul hL_semi hG_bcf (norm_nonneg _) (norm_nonneg _))) (by positivity) hKB_nn

/-- Finite-overlap `HolderSpace α` estimate for `∑ j ∈ J, g j` on `slab 0 τ` when each point
pair within spatial distance `≤ r` intersects at most `N_ov` supports. -/
lemma norm_sum_finiteOverlap_le {ι : Type*} {α : ℝ≥0} {τ : ℝ} {r : ℝ} (hr : 0 < r)
    (J : Finset ι) (g : ι → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (S_set : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hsupp : ∀ j ∈ J, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      p.val.space ∉ S_set j → g j p = 0)
    (N_ov : ℕ)
    (hov : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - y‖ ≤ r →
      ∃ F : Finset ι, F ⊆ J ∧ F.card ≤ N_ov ∧ ∀ j ∈ J, (x ∈ S_set j ∨ y ∈ S_set j) → j ∈ F)
    {M_H M_sup : ℝ} (hMH : 0 ≤ M_H) (hMsup : 0 ≤ M_sup)
    (hnorm : ∀ j ∈ J, ‖g j‖ ≤ M_H)
    (hbcf : ∀ j ∈ J, ‖(g j).toBoundedContinuousFunction‖ ≤ M_sup) :
    ‖∑ j ∈ J, g j‖ ≤ (N_ov : ℝ) * M_H + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (α : ℝ)) * M_sup := by
  set Ssum : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := ∑ j ∈ J, g j
  have hpt : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ, ‖Ssum p‖ ≤ (N_ov : ℝ) * M_sup := by
    intro p
    obtain ⟨F, hFsub, hFcard, hFcov⟩ := hov p.val.space p.val.space (by simp [hr.le])
    rw [show Ssum p = ∑ j ∈ J, g j p from HolderSpace.sum_apply J g p,
      (Finset.sum_subset hFsub fun j hj hjF ↦ hsupp j hj p fun hs ↦
        hjF (hFcov j hj (Or.inl hs))).symm]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ F, ‖g j p‖
        ≤ ∑ _j ∈ F, M_sup := Finset.sum_le_sum fun j hj ↦ by
          rw [← HolderSpace.coe_toBoundedContinuousFunction]
          exact ((g j).toBoundedContinuousFunction.norm_coe_le_norm p).trans (hbcf j (hFsub hj))
      _ = (F.card : ℝ) * M_sup := by simp
      _ ≤ (N_ov : ℝ) * M_sup := mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) hMsup
  set C : ℝ≥0 := ⟨(N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup, by positivity⟩
  have hhold : HolderWith C α (Ssum : _ → _) := by
    intro p q
    rw [edist_dist, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    change ‖Ssum p - Ssum q‖ ≤
      ((N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ)
    rcases le_or_gt (dist p q) r with hle | hgt
    · have hsp0 : ‖p.val.space - q.val.space‖ ≤ dist p q := by
        simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.val q.val
      have hsp : ‖p.val.space - q.val.space‖ ≤ r := hsp0.trans hle
      obtain ⟨F, hFsub, hFcard, hFcov⟩ := hov p.val.space q.val.space hsp
      rw [show Ssum p = ∑ j ∈ J, g j p from HolderSpace.sum_apply J g p,
        show Ssum q = ∑ j ∈ J, g j q from HolderSpace.sum_apply J g q, ← Finset.sum_sub_distrib]
      have hred : ∑ j ∈ J, (g j p - g j q) = ∑ j ∈ F, (g j p - g j q) :=
        (Finset.sum_subset hFsub fun j hj hjF ↦ by
          rw [hsupp j hj p fun hs ↦ hjF (hFcov j hj (Or.inl hs)),
            hsupp j hj q fun hs ↦ hjF (hFcov j hj (Or.inr hs)), sub_self]).symm
      rw [hred]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ F, ‖g j p - g j q‖ ≤ M_H * dist p q ^ (α : ℝ) := fun j hj ↦ by
        have hh := (g j).holderWith p q
        rw [edist_dist, edist_dist, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
        have hreal : ‖g j p - g j q‖ ≤ (nnHolderNorm α (g j : _ → _) : ℝ) * dist p q ^ (α : ℝ) :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
        have hnn : (nnHolderNorm α (g j : _ → _) : ℝ) ≤ M_H := by
          have h1 : (nnHolderNorm α (g j : _ → _) : ℝ) ≤ ‖g j‖ := by
            simpa only [HolderSpace.coe_toBoundedContinuousFunction] using (g j).nnHolderNorm_le
          exact h1.trans (hnorm j (hFsub hj))
        exact hreal.trans (mul_le_mul_of_nonneg_right hnn (Real.rpow_nonneg dist_nonneg _))
      calc ∑ j ∈ F, ‖g j p - g j q‖
          ≤ ∑ _j ∈ F, (M_H * dist p q ^ (α : ℝ)) := Finset.sum_le_sum hterm
        _ = (F.card : ℝ) * (M_H * dist p q ^ (α : ℝ)) := by simp
        _ ≤ (N_ov : ℝ) * M_H * dist p q ^ (α : ℝ) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) (by positivity)
        _ ≤ ((N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by
            have hnn : 0 ≤ 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup * dist p q ^ (α : ℝ) := by
              positivity
            linarith
    · have hpow : 1 ≤ r⁻¹ ^ (α : ℝ) * dist p q ^ (α : ℝ) := by
        have h1 : 1 ≤ (dist p q / r) ^ (α : ℝ) :=
          Real.one_le_rpow ((one_le_div hr).mpr hgt.le) α.coe_nonneg
        rwa [div_eq_mul_inv, Real.mul_rpow dist_nonneg (inv_nonneg.mpr hr.le), mul_comm] at h1
      have htri : ‖Ssum p - Ssum q‖ ≤ 2 * (N_ov : ℝ) * M_sup :=
        (norm_sub_le _ _).trans (by linarith [hpt p, hpt q])
      calc ‖Ssum p - Ssum q‖ ≤ (2 * (N_ov : ℝ) * M_sup) * 1 := by linarith
        _ ≤ (2 * (N_ov : ℝ) * M_sup) * (r⁻¹ ^ (α : ℝ) * dist p q ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by ring
        _ ≤ ((N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by
            have hnn : 0 ≤ (N_ov : ℝ) * M_H * dist p q ^ (α : ℝ) := by positivity
            linarith
  exact (HolderSpace.norm_le_of_norm_le_of_holderWith (M := (N_ov : ℝ) * M_sup) (K := C)
    (by positivity) hpt hhold).trans_eq (by
      change (N_ov : ℝ) * M_sup + ((N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) = _
      ring)

end HolderLocalization

end TauCeti.PDE
