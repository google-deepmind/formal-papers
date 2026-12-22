/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Pseudomeasure.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Space-Time Pseudomeasure and Time-Integrated Parabolic Spaces

This module constructs the zero-mean space-time pseudomeasure Banach space `Fourier.SpaceTimePM`
($\mathcal{PM}^b$), the Chemin–Lerner time-integrated parabolic space `Fourier.SpaceTimeZ`
($\mathcal{Z}^c$), and their two-norm intersection Banach space `Fourier.SpaceTimePMZ`
($X_{b,c} = \mathcal{PM}^b \cap \mathcal{Z}^c$) on $[0, \infty) \times \mathbb{T}^d$, together with
the periodic heat semigroup `Fourier.heatSemigroupCLM` and its exact parabolic norm identities.

## Main declarations

* `Fourier.MemSpaceTimePM`, `Fourier.SpaceTimePM`, `Fourier.SpaceTimePM.norm_def`,
  `Fourier.SpaceTimePM.mul_norm_fourierCoeff_le_norm`, `Fourier.norm_spaceTimePM_le_iff`,
  `Fourier.SpaceTimePM.slice`, `Fourier.SpaceTimePM.norm_slice_le`,
  `Fourier.SpaceTimePM.norm_eq_sSup_norm_slice`: space-time pseudomeasure Banach space
  $\mathcal{PM}^b$, time-slice map into `ZeroMeanPM`, interchange of suprema, and completeness.
* `Fourier.MemSpaceTimeZ`, `Fourier.memSpaceTimeZ_iff_lintegral_lt_top`, `Fourier.SpaceTimeZ`,
  `Fourier.SpaceTimeZ.norm_def`, `Fourier.integral_mul_norm_fourierCoeff_le_norm`,
  `Fourier.norm_spaceTimeZ_le_iff`: modewise $L^1(0, \infty)$ space $\mathcal{Z}^c$,
  $\mathbb{R}_{\ge 0}^\infty$ Lebesgue-integral characterization, and seminormed space structure.
* `Fourier.SpaceTimePMZ`, `Fourier.SpaceTimePMZ.toSpaceTimePM`, `Fourier.SpaceTimePMZ.toSpaceTimeZ`,
  `Fourier.SpaceTimePMZ.norm_def`, `Fourier.norm_toSpaceTimePM_le`, `Fourier.norm_toSpaceTimeZ_le`,
  `Fourier.SpaceTimePMZ.toSpaceTimePMCLM`, `Fourier.SpaceTimePMZ.toSpaceTimeZCLM`,
  `Fourier.SpaceTimePMZ.ofModeTraj`, `Fourier.isClosed_continuousOn_slice_Ioi`: parabolic
  intersection Banach space $X_{b,c}$, completeness, mode-trajectory synthesis, and closedness of
  $(0, \infty)$-continuous slice trajectories.
* `Fourier.heatSemigroupTraj`, `Fourier.heatSemigroupCLM`,
  `Fourier.norm_toSpaceTimePM_heatSemigroupTraj`, `Fourier.norm_toSpaceTimeZ_heatSemigroupTraj`,
  `Fourier.norm_heatSemigroupTraj`, `Fourier.norm_heatSemigroupCLM`,
  `Fourier.continuousOn_slice_heatSemigroupTraj_Ioi`: heat semigroup trajectory and exact norm
  identities $\|e^{\mu t \Delta} v_0\|_{\mathcal{PM}^b} = \|v_0\|_{PM^b}$,
  $\|e^{\mu t \Delta} v_0\|_{\mathcal{Z}^{b+2}} = \|v_0\|_{PM^b} / \mu$, and
  $\|e^{\mu t \Delta} v_0\|_{X_{b,b+2}} = (1 + \mu^{-1}) \|v_0\|_{PM^b}$.

## References

* David M. Ambrose, Milton C. Lopes Filho, Helena J. Nussenzveig Lopes, *Improved regularity and
  analyticity of Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the
  torus*, arXiv:2402.01038 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Fourier

private def nonzeroFreq (d : ℕ) [NeZero d] : Fin d → ℤ :=
  fun j ↦ if j = ⟨0, NeZero.pos d⟩ then 1 else 0

private theorem nonzeroFreq_ne_zero (d : ℕ) [NeZero d] : nonzeroFreq d ≠ 0 := fun h ↦ by
  have := congrFun h ⟨0, NeZero.pos d⟩; simp [nonzeroFreq] at this

/-! ### 1. Space-Time Zero-Mean Pseudomeasure Space `SpaceTimePM` ($\mathcal{PM}^b$) -/

/-- Membership predicate for $\mathcal{PM}^b$: zero spatial mean at every `t : NNReal`, modewise
strong measurability on `(0, ∞)`, and uniform boundedness of
`‖intVec k‖ ^ b * ‖fourierCoeffDist (f t) k‖` over `k ≠ 0` and `t : NNReal`. -/
def MemSpaceTimePM {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : ℝ) (f : NNReal → PeriodicDist d E) : Prop :=
  (∀ t : NNReal, fourierCoeffDist (f t) 0 = 0) ∧
    (∀ k : Fin d → ℤ, AEStronglyMeasurable
      (fun t : ℝ ↦ fourierCoeffDist (f (Real.toNNReal t)) k) (volume.restrict (Ioi 0))) ∧
    BddAbove { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (t : NNReal),
      r = ‖intVec k‖ ^ b * ‖fourierCoeffDist (f t) k‖ }

/-- Definitional unfolding of `MemSpaceTimePM`. -/
theorem memSpaceTimePM_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : ℝ} {f : NNReal → PeriodicDist d E} :
    MemSpaceTimePM b f ↔ (∀ t : NNReal, fourierCoeffDist (f t) 0 = 0) ∧
      (∀ k : Fin d → ℤ, AEStronglyMeasurable
        (fun t : ℝ ↦ fourierCoeffDist (f (Real.toNNReal t)) k) (volume.restrict (Ioi 0))) ∧
      BddAbove { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (t : NNReal),
        r = ‖intVec k‖ ^ b * ‖fourierCoeffDist (f t) k‖ } := Iff.rfl

section MemSpaceTimePMLemmas
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Zero trajectory belongs to `MemSpaceTimePM b`. -/
theorem MemSpaceTimePM.zero (b : ℝ) : MemSpaceTimePM b (0 : NNReal → PeriodicDist d E) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simpa using aestronglyMeasurable_const,
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; simp⟩⟩

/-- Negation preserves `MemSpaceTimePM b`. -/
theorem MemSpaceTimePM.neg {b : ℝ} {f : NNReal → PeriodicDist d E} (hf : MemSpaceTimePM b f) :
    MemSpaceTimePM b (-f) := by
  obtain ⟨h0, hmeas, M, hM⟩ := hf; refine ⟨fun t ↦ by simp [h0 t], fun k ↦ ?_, M, ?_⟩
  · simp only [Pi.neg_apply, fourierCoeffDist_neg]; exact (hmeas k).neg
  · rintro _ ⟨k, hk, t, rfl⟩; simpa using hM ⟨k, hk, t, rfl⟩

/-- Addition preserves `MemSpaceTimePM b`. -/
theorem MemSpaceTimePM.add {b : ℝ} {f g : NNReal → PeriodicDist d E}
    (hf : MemSpaceTimePM b f) (hg : MemSpaceTimePM b g) : MemSpaceTimePM b (f + g) := by
  obtain ⟨hf0, hfm, M₁, hM₁⟩ := hf; obtain ⟨hg0, hgm, M₂, hM₂⟩ := hg
  refine ⟨fun t ↦ by simp [hf0 t, hg0 t], fun k ↦ ?_, M₁ + M₂, ?_⟩
  · simp only [Pi.add_apply, fourierCoeffDist_add]; exact (hfm k).add (hgm k)
  · rintro _ ⟨k, hk, t, rfl⟩; simp only [Pi.add_apply, fourierCoeffDist_add]
    have htri := mul_le_mul_of_nonneg_left
      (norm_add_le (fourierCoeffDist (f t) k) (fourierCoeffDist (g t) k))
      (Real.rpow_nonneg (norm_nonneg (intVec k)) b)
    rw [mul_add] at htri; exact htri.trans (add_le_add (hM₁ ⟨k, hk, t, rfl⟩) (hM₂ ⟨k, hk, t, rfl⟩))

/-- Subtraction preserves `MemSpaceTimePM b`. -/
theorem MemSpaceTimePM.sub {b : ℝ} {f g : NNReal → PeriodicDist d E}
    (hf : MemSpaceTimePM b f) (hg : MemSpaceTimePM b g) : MemSpaceTimePM b (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Complex scalar multiplication preserves `MemSpaceTimePM b`. -/
theorem MemSpaceTimePM.smul {b : ℝ} (c : ℂ) {f : NNReal → PeriodicDist d E}
    (hf : MemSpaceTimePM b f) : MemSpaceTimePM b (c • f) := by
  obtain ⟨h0, hmeas, M, hM⟩ := hf; refine ⟨fun t ↦ by simp [h0 t], fun k ↦ ?_, ‖c‖ * M, ?_⟩
  · simp only [Pi.smul_apply, fourierCoeffDist_smul]; exact (hmeas k).const_smul c
  · rintro _ ⟨k, hk, t, rfl⟩; simp only [Pi.smul_apply, fourierCoeffDist_smul, norm_smul,
      mul_left_comm]; exact mul_le_mul_of_nonneg_left (hM ⟨k, hk, t, rfl⟩) (norm_nonneg c)
end MemSpaceTimePMLemmas

/-- The zero-mean space-time pseudomeasure space $\mathcal{PM}^b([0, \infty) \times \mathbb{T}^d)$
of trajectories `toFun : NNReal → PeriodicDist d E` satisfying `MemSpaceTimePM b toFun`. -/
@[ext]
structure SpaceTimePM (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (b : ℝ) where
  /-- The underlying time-indexed periodic distribution trajectory on `[0, ∞)`. -/
  toFun : NNReal → PeriodicDist d E
  /-- Zero-mean, modewise measurability on `(0, ∞)`, and space-time supremum boundedness. -/
  mem_pm : MemSpaceTimePM b toFun

namespace SpaceTimePM
section Algebra
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b : ℝ}
/-- Function-like coercion evaluating `F : SpaceTimePM d E b` at `t : NNReal`. -/
instance instFunLike : FunLike (SpaceTimePM d E b) NNReal (PeriodicDist d E) :=
  { coe := fun F ↦ F.toFun, coe_injective := fun _ _ h ↦ by ext1; exact h }

@[simp] theorem toFun_eq_coe (F : SpaceTimePM d E b) : F.toFun = F := rfl

@[simp] theorem coe_mk (f) (hf : MemSpaceTimePM b f) : ⇑(⟨f, hf⟩ : SpaceTimePM d E b) = f := rfl

@[simp] theorem fourierCoeffDist_zero_mode (F : SpaceTimePM d E b) (t) :
    fourierCoeffDist (F t) 0 = 0 := F.mem_pm.1 t

/-- Modewise strong measurability on `(0, ∞)` for `F : SpaceTimePM d E b`. -/
theorem aestronglyMeasurable_fourierCoeffDist (F : SpaceTimePM d E b) (k : Fin d → ℤ) :
    AEStronglyMeasurable (fun t : ℝ ↦ fourierCoeffDist (F (Real.toNNReal t)) k)
      (volume.restrict (Ioi 0)) := F.mem_pm.2.1 k

/-- Zero element of `SpaceTimePM d E b`. -/
instance instZero : Zero (SpaceTimePM d E b) := ⟨⟨0, .zero b⟩⟩

/-- Addition on `SpaceTimePM d E b`. -/
instance instAdd : Add (SpaceTimePM d E b) := ⟨fun F G ↦ ⟨F + G, F.mem_pm.add G.mem_pm⟩⟩

/-- Negation on `SpaceTimePM d E b`. -/
instance instNeg : Neg (SpaceTimePM d E b) := ⟨fun F ↦ ⟨-F, F.mem_pm.neg⟩⟩

/-- Subtraction on `SpaceTimePM d E b`. -/
instance instSub : Sub (SpaceTimePM d E b) := ⟨fun F G ↦ ⟨F - G, F.mem_pm.sub G.mem_pm⟩⟩

/-- Complex scalar multiplication on `SpaceTimePM d E b`. -/
instance instSMulComplex : SMul ℂ (SpaceTimePM d E b) := ⟨fun c F ↦ ⟨c • F, F.mem_pm.smul c⟩⟩

@[simp, grind =] theorem zero_apply (t : NNReal) : (0 : SpaceTimePM d E b) t = 0 := rfl

@[simp, grind =] theorem add_apply (F G : SpaceTimePM d E b) (t) : (F + G) t = F t + G t := rfl

@[simp, grind =] theorem neg_apply (F : SpaceTimePM d E b) (t) : (-F) t = -F t := rfl

@[simp, grind =] theorem sub_apply (F G : SpaceTimePM d E b) (t) : (F - G) t = F t - G t := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (F : SpaceTimePM d E b) (t) : (c • F) t = c • F t := rfl

/-- Additive commutative group structure on `SpaceTimePM d E b`. -/
instance instAddCommGroup : AddCommGroup (SpaceTimePM d E b) :=
  { add_assoc := fun _ _ _ ↦ by ext1; exact add_assoc _ _ _,
    zero_add := fun _ ↦ by ext1; exact zero_add _, add_zero := fun _ ↦ by ext1; exact add_zero _,
    neg_add_cancel := fun _ ↦ by ext1; exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext1; exact add_comm _ _,
    sub_eq_add_neg := fun _ _ ↦ by ext1; exact sub_eq_add_neg _ _,
    nsmul := nsmulRec, zsmul := zsmulRec }

/-- Complex vector space structure on `SpaceTimePM d E b`. -/
instance instModuleComplex : Module ℂ (SpaceTimePM d E b) :=
  { one_smul := fun F ↦ by ext1; exact one_smul ℂ F.toFun,
    mul_smul := fun a c F ↦ by ext1; exact mul_smul a c F.toFun,
    smul_zero := fun c ↦ by ext1; exact smul_zero c,
    smul_add := fun c F G ↦ by ext1; exact smul_add c F.toFun G.toFun,
    add_smul := fun a c F ↦ by ext1; exact add_smul a c F.toFun,
    zero_smul := fun F ↦ by ext1; exact zero_smul ℂ F.toFun }

@[simp] theorem real_smul_apply (r : ℝ) (F : SpaceTimePM d E b) (t) : (r • F) t = r • F t := by
  rw [← algebraMap_smul ℂ r F, smul_apply, algebraMap_smul]

/-- Time-slice evaluation of `F : SpaceTimePM d E b` at `t : NNReal` into `ZeroMeanPM d E b`. -/
def slice (F : SpaceTimePM d E b) (t : NNReal) : ZeroMeanPM d E b where
  toDist := F t
  mean_zero := F.mem_pm.1 t
  mem_pm := by
    obtain ⟨M, hM⟩ := F.mem_pm.2.2; refine ⟨max M 0, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only
    by_cases hk : k = 0; · subst hk; simp
    exact (hM ⟨k, hk, t, rfl⟩).trans (le_max_left M 0)

/-- Definitional characterization of `(F.slice t).toDist`. -/
theorem toDist_slice_def (F : SpaceTimePM d E b) (t : NNReal) : (F.slice t).toDist = F t := rfl

@[simp, grind =] theorem toDist_slice (F : SpaceTimePM d E b) (t) : (F.slice t).toDist = F t := rfl

@[simp] theorem slice_zero (t : NNReal) : (0 : SpaceTimePM d E b).slice t = 0 := by ext1; rfl

@[simp] theorem slice_add (F G : SpaceTimePM d E b) (t) :
    (F + G).slice t = F.slice t + G.slice t := by ext1; rfl

@[simp] theorem slice_neg (F : SpaceTimePM d E b) (t) : (-F).slice t = -F.slice t := by ext1; rfl

@[simp] theorem slice_sub (F G : SpaceTimePM d E b) (t) :
    (F - G).slice t = F.slice t - G.slice t := by ext1; rfl

@[simp] theorem slice_smul (c : ℂ) (F : SpaceTimePM d E b) (t) :
    (c • F).slice t = c • F.slice t := by ext1; rfl
end Algebra

section Normed
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b : ℝ}
/-- Norm on `SpaceTimePM d E b`: supremum over `k ≠ 0` and `t : NNReal` of
`‖intVec k‖ ^ b * ‖fourierCoeffDist (F t) k‖`. -/
instance instNorm : Norm (SpaceTimePM d E b) where
  norm F := sSup { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (t : NNReal),
    r = ‖intVec k‖ ^ b * ‖fourierCoeffDist (F t) k‖ }

/-- Definitional formula for the norm on `SpaceTimePM d E b`. -/
theorem norm_def (F : SpaceTimePM d E b) :
    ‖F‖ = sSup { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (t : NNReal),
      r = ‖intVec k‖ ^ b * ‖fourierCoeffDist (F t) k‖ } := rfl

/-- Every nonzero-mode weighted Fourier norm at time `t` is bounded by `‖F‖`. -/
theorem mul_norm_fourierCoeff_le_norm (F : SpaceTimePM d E b) {k : Fin d → ℤ}
    (hk : k ≠ 0) (t : NNReal) : ‖intVec k‖ ^ b * ‖fourierCoeffDist (F t) k‖ ≤ ‖F‖ :=
  le_csSup F.mem_pm.2.2 ⟨k, hk, t, rfl⟩

/-- Core normed space axioms for `SpaceTimePM d E b`. -/
protected theorem normedSpaceCore [NeZero d] : NormedSpace.Core ℂ (SpaceTimePM d E b) where
  norm_nonneg F :=
    le_trans (by positivity) (F.mul_norm_fourierCoeff_le_norm (nonzeroFreq_ne_zero d) 0)
  norm_eq_zero_iff F := ⟨fun hF ↦ DFunLike.ext F 0 fun t ↦ PeriodicDist.ext_fourierCoeff fun k ↦ by
    rw [zero_apply, fourierCoeffDist_zero]
    by_cases hk : k = 0; · subst hk; exact F.mem_pm.1 t
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right
      ((F.mul_norm_fourierCoeff_le_norm hk t).trans_eq hF)
      (Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) b)) (norm_nonneg _)),
    fun hF ↦ by
      subst hF; rw [norm_def]
      exact le_antisymm (Real.sSup_le (by rintro _ ⟨_, _, _, rfl⟩; simp) le_rfl) (le_csSup
        (0 : SpaceTimePM d E b).mem_pm.2.2 ⟨nonzeroFreq d, nonzeroFreq_ne_zero d, 0, by simp⟩)⟩
  norm_smul c F := by
    rw [norm_def, norm_def]
    have hset : { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (t : NNReal),
        r = ‖intVec k‖ ^ b * ‖fourierCoeffDist ((c • F) t) k‖ } =
        ‖c‖ • { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (t : NNReal),
          r = ‖intVec k‖ ^ b * ‖fourierCoeffDist (F t) k‖ } := by
      ext r; simp only [Set.mem_ofPred_eq, mem_smul_set, smul_apply, fourierCoeffDist_smul,
        norm_smul, smul_eq_mul]
      exact ⟨fun ⟨k, hk, t, hr⟩ ↦ ⟨_, ⟨k, hk, t, rfl⟩, by rw [hr]; ring⟩,
        fun ⟨_, ⟨k, hk, t, rfl⟩, hr⟩ ↦ ⟨k, hk, t, by rw [← hr]; ring⟩⟩
    rw [hset, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]
  norm_triangle F G := by
    rw [norm_def]; refine csSup_le ⟨_, nonzeroFreq d, nonzeroFreq_ne_zero d, 0, rfl⟩ ?_
    rintro _ ⟨k, hk, t, rfl⟩; rw [add_apply, fourierCoeffDist_add]
    have h1 := mul_le_mul_of_nonneg_left
      (norm_add_le (fourierCoeffDist (F t) k) (fourierCoeffDist (G t) k))
      (Real.rpow_nonneg (norm_nonneg (intVec k)) b)
    rw [mul_add] at h1; exact h1.trans (add_le_add (F.mul_norm_fourierCoeff_le_norm hk t)
      (G.mul_norm_fourierCoeff_le_norm hk t))

/-- Normed additive commutative group structure on `SpaceTimePM d E b`. -/
instance instNormedAddCommGroup [NeZero d] : NormedAddCommGroup (SpaceTimePM d E b) :=
  .ofCore SpaceTimePM.normedSpaceCore

/-- Complex normed space structure on `SpaceTimePM d E b` (inducing `NormedSpace ℝ`). -/
instance instNormedSpaceComplex [NeZero d] : NormedSpace ℂ (SpaceTimePM d E b) :=
  .ofCore SpaceTimePM.normedSpaceCore
end Normed
end SpaceTimePM

section SpaceTimePMAPI
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b : ℝ}
/-- Upper-bound characterization of `‖F‖` on `SpaceTimePM d E b` for `0 ≤ M`. -/
theorem norm_spaceTimePM_le_iff {M : ℝ} {F : SpaceTimePM d E b} (hM : 0 ≤ M) :
    ‖F‖ ≤ M ↔ ∀ k : Fin d → ℤ, k ≠ 0 → ∀ t : NNReal,
      ‖intVec k‖ ^ b * ‖fourierCoeffDist (F t) k‖ ≤ M :=
  ⟨fun h _ hk t ↦ (F.mul_norm_fourierCoeff_le_norm hk t).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨k, hk, t, rfl⟩; exact h k hk t) hM⟩
variable [NeZero d]
/-- Every time-slice `F.slice t` of `F : SpaceTimePM d E b` has `ZeroMeanPM` norm at most `‖F‖`. -/
theorem SpaceTimePM.norm_slice_le (F : SpaceTimePM d E b) (t : NNReal) : ‖F.slice t‖ ≤ ‖F‖ :=
  (norm_zeroMeanPM_le_iff (norm_nonneg F)).2 fun _ hk ↦ F.mul_norm_fourierCoeff_le_norm hk t

/-- Interchange of suprema: `‖F‖` equals the supremum over `t : NNReal` of `‖F.slice t‖`. -/
theorem SpaceTimePM.norm_eq_sSup_norm_slice (F : SpaceTimePM d E b) :
    ‖F‖ = sSup (range fun t : NNReal ↦ ‖F.slice t‖) := by
  have hbdd : BddAbove (range fun t : NNReal ↦ ‖F.slice t‖) :=
    ⟨‖F‖, by rintro _ ⟨t, rfl⟩; exact F.norm_slice_le t⟩
  exact le_antisymm ((norm_spaceTimePM_le_iff
      ((norm_nonneg (F.slice 0)).trans (le_csSup hbdd ⟨0, rfl⟩))).2 fun _ hk t ↦
      (Fourier.mul_norm_fourierCoeff_le_norm (F.slice t) hk).trans (le_csSup hbdd ⟨t, rfl⟩))
    (csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact F.norm_slice_le t))

/-- Banach completeness of `SpaceTimePM d E b` when `E` is complete. -/
instance SpaceTimePM.instCompleteSpace [CompleteSpace E] : CompleteSpace (SpaceTimePM d E b) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_; rw [Metric.cauchySeq_iff] at hu
  have hcauchy (t : NNReal) (k : Fin d → ℤ) : CauchySeq fun n ↦ fourierCoeffDist (u n t) k := by
    by_cases hk : k = 0; · subst hk; simp [cauchySeq_const]
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hw : 0 < ‖intVec k‖ ^ b := Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) b
    obtain ⟨N, hN⟩ := hu (‖intVec k‖ ^ b * ε) (mul_pos hw hε)
    refine ⟨N, fun m hm n hn ↦ lt_of_mul_lt_mul_left ?_ hw.le⟩
    rw [dist_eq_norm, ← fourierCoeffDist_sub, ← SpaceTimePM.sub_apply]
    exact ((u m - u n).mul_norm_fourierCoeff_le_norm hk t).trans_lt
      (by simpa [dist_eq_norm] using hN m hm n hn)
  choose g hg using fun t k ↦ cauchySeq_tendsto_of_complete (hcauchy t k)
  have hg0 (t : NNReal) : g t 0 = 0 := tendsto_nhds_unique (hg t 0) (by simp)
  obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
  have hdiff (n : ℕ) {δ : ℝ} (hδ : ∀ m ≥ n, dist (u n) (u m) < δ) {k : Fin d → ℤ} (hk : k ≠ 0)
      (t : NNReal) : ‖intVec k‖ ^ b * ‖fourierCoeffDist (u n t) k - g t k‖ ≤ δ :=
    le_of_tendsto ((((hg t k).const_sub (fourierCoeffDist (u n t) k)).norm).const_mul _)
      (eventually_atTop.2 ⟨n, fun m hm ↦ by
        rw [← fourierCoeffDist_sub, ← SpaceTimePM.sub_apply]
        exact ((u n - u m).mul_norm_fourierCoeff_le_norm hk t).trans
          (by simpa [dist_eq_norm] using (hδ m hm).le)⟩)
  have hg_bdd {k : Fin d → ℤ} (hk : k ≠ 0) (t : NNReal) :
      ‖intVec k‖ ^ b * ‖g t k‖ ≤ ‖u N₁‖ + 1 := by
    have htri := (congrArg norm (by abel : g t k = fourierCoeffDist (u N₁ t) k -
      (fourierCoeffDist (u N₁ t) k - g t k))).trans_le (norm_sub_le _ _)
    have h1 := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (norm_nonneg (intVec k)) b)
    rw [mul_add] at h1; exact h1.trans (add_le_add ((u N₁).mul_norm_fourierCoeff_le_norm hk t)
      (hdiff N₁ (fun m hm ↦ hN₁ N₁ le_rfl m hm) hk t))
  let Gfun (t : NNReal) : PeriodicDist d E :=
    PeriodicDist.ofFourierCoeffs (g t) (isTemperateFourier_of_rpow_norm_le fun _ hk ↦ hg_bdd hk t)
  have hG_meas (k : Fin d → ℤ) : AEStronglyMeasurable
      (fun t : ℝ ↦ fourierCoeffDist (Gfun (Real.toNNReal t)) k) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (u n).aestronglyMeasurable_fourierCoeffDist k)
      (Eventually.of_forall fun t ↦ by simpa [Gfun] using hg (Real.toNNReal t) k)
  let G : SpaceTimePM d E b := ⟨Gfun, ⟨fun t ↦ by simp [Gfun, hg0 t], hG_meas,
    ⟨‖u N₁‖ + 1, by rintro _ ⟨k, hk, t, rfl⟩; simpa [Gfun] using hg_bdd hk t⟩⟩⟩
  refine ⟨G, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  refine ((norm_spaceTimePM_le_iff (half_pos hε).le).2 fun k hk t ↦ ?_).trans_lt (half_lt_self hε)
  have hGt : fourierCoeffDist (G t) k = g t k := by
    change fourierCoeffDist (Gfun t) k = g t k; exact fourierCoeffDist_ofFourierCoeffs (g t) _ k
  rw [SpaceTimePM.sub_apply, fourierCoeffDist_sub, hGt]
  exact hdiff n (fun m hm ↦ hN n hn m (hn.trans hm)) hk t
end SpaceTimePMAPI

/-! ### 2. Time-Integrated Parabolic Space `SpaceTimeZ` ($\mathcal{Z}^c$) -/

/-- Membership predicate for $\mathcal{Z}^c$: zero spatial mean at every `t : NNReal`, Bochner
integrability on `(0, ∞)` of every nonzero mode, and uniform boundedness over `k ≠ 0` of
`∫ t in Ioi 0, ‖intVec k‖ ^ c * ‖fourierCoeffDist (f (Real.toNNReal t)) k‖`. -/
def MemSpaceTimeZ {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (f : NNReal → PeriodicDist d E) : Prop :=
  (∀ t : NNReal, fourierCoeffDist (f t) 0 = 0) ∧
    (∀ k : Fin d → ℤ, k ≠ 0 →
      IntegrableOn (fun t : ℝ ↦ fourierCoeffDist (f (Real.toNNReal t)) k) (Ioi 0) volume) ∧
    BddAbove { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
      r = ∫ t in Ioi (0 : ℝ), ‖intVec k‖ ^ c * ‖fourierCoeffDist (f (Real.toNNReal t)) k‖ }

/-- Definitional unfolding of `MemSpaceTimeZ`. -/
theorem memSpaceTimeZ_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℝ} {f : NNReal → PeriodicDist d E} :
    MemSpaceTimeZ c f ↔ (∀ t : NNReal, fourierCoeffDist (f t) 0 = 0) ∧
      (∀ k : Fin d → ℤ, k ≠ 0 →
        IntegrableOn (fun t : ℝ ↦ fourierCoeffDist (f (Real.toNNReal t)) k) (Ioi 0) volume) ∧
      BddAbove { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
        r = ∫ t in Ioi (0 : ℝ),
          ‖intVec k‖ ^ c * ‖fourierCoeffDist (f (Real.toNNReal t)) k‖ } := Iff.rfl

/-- Characterization of `MemSpaceTimeZ` via a uniform `ℝ≥0` bound on the `ℝ≥0∞` Lebesgue integrals
of the weighted nonzero Fourier modes, for zero-mean modewise strongly measurable trajectories. -/
theorem memSpaceTimeZ_iff_lintegral_lt_top {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {c : ℝ} {f : NNReal → PeriodicDist d E}
    (h0 : ∀ t : NNReal, fourierCoeffDist (f t) 0 = 0)
    (hmeas : ∀ k : Fin d → ℤ, AEStronglyMeasurable
      (fun t : ℝ ↦ fourierCoeffDist (f (Real.toNNReal t)) k) (volume.restrict (Ioi 0))) :
    MemSpaceTimeZ c f ↔ ∃ M : ℝ≥0, ∀ k : Fin d → ℤ, k ≠ 0 →
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (‖intVec k‖ ^ c * ‖fourierCoeffDist (f (Real.toNNReal t)) k‖) ≤ M := by
  refine ⟨fun ⟨_, hint, B, hB⟩ ↦ ⟨Real.toNNReal B, fun k hk ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (((hint k hk).norm).const_mul _)
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact (ENNReal.ofReal_le_ofReal ((hB ⟨k, hk, rfl⟩).trans (Real.le_coe_toNNReal B))).trans_eq
      ENNReal.ofReal_coe_nnreal
  · have hint (k : Fin d → ℤ) (hk : k ≠ 0) :
        IntegrableOn (fun t : ℝ ↦ fourierCoeffDist (f (Real.toNNReal t)) k) (Ioi 0) volume := by
      refine ⟨hmeas k, ?_⟩
      have hw : 0 < ‖intVec k‖ ^ c := Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) c
      have heq (t : ℝ) : (‖fourierCoeffDist (f (Real.toNNReal t)) k‖₊ : ℝ≥0∞) =
          ENNReal.ofReal (‖intVec k‖ ^ c)⁻¹ *
            ENNReal.ofReal (‖intVec k‖ ^ c * ‖fourierCoeffDist (f (Real.toNNReal t)) k‖) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_mul (inv_nonneg.2 hw.le),
          inv_mul_cancel_left₀ hw.ne']
      rw [hasFiniteIntegral_def]; simp_rw [eNorm_eq_nnNorm, heq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hM k hk).trans_lt ENNReal.coe_lt_top)
    refine ⟨h0, hint, (M : ℝ), ?_⟩; rintro _ ⟨k, hk, rfl⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      (((hint k hk).norm).const_mul _).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top (hM k hk)).trans_eq (ENNReal.coe_toReal M)

section MemSpaceTimeZLemmas
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Zero trajectory belongs to `MemSpaceTimeZ c`. -/
theorem MemSpaceTimeZ.zero (c : ℝ) : MemSpaceTimeZ c (0 : NNReal → PeriodicDist d E) :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ integrableOn_zero, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩⟩

/-- Negation preserves `MemSpaceTimeZ c`. -/
theorem MemSpaceTimeZ.neg {c : ℝ} {f : NNReal → PeriodicDist d E} (hf : MemSpaceTimeZ c f) :
    MemSpaceTimeZ c (-f) := by
  obtain ⟨h0, hint, M, hM⟩ := hf
  refine ⟨fun t ↦ by simp [h0 t], fun k hk ↦ by simpa using (hint k hk).neg, M, ?_⟩
  rintro _ ⟨k, hk, rfl⟩; simpa using hM ⟨k, hk, rfl⟩

/-- Addition preserves `MemSpaceTimeZ c`. -/
theorem MemSpaceTimeZ.add {c : ℝ} {f g : NNReal → PeriodicDist d E}
    (hf : MemSpaceTimeZ c f) (hg : MemSpaceTimeZ c g) : MemSpaceTimeZ c (f + g) := by
  obtain ⟨hf0, hfi, M₁, hM₁⟩ := hf; obtain ⟨hg0, hgi, M₂, hM₂⟩ := hg
  refine ⟨fun t ↦ by simp [hf0 t, hg0 t], fun k hk ↦ (hfi k hk).add (hgi k hk), M₁ + M₂, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have h1 := ((hfi k hk).norm).const_mul (‖intVec k‖ ^ c)
  have h2 := ((hgi k hk).norm).const_mul (‖intVec k‖ ^ c)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) (h1.add h2)
    (Eventually.of_forall fun t ↦ ?_)).trans
    ((integral_add h1 h2).trans_le (add_le_add (hM₁ ⟨k, hk, rfl⟩) (hM₂ ⟨k, hk, rfl⟩)))
  dsimp only [Pi.add_apply]; rw [fourierCoeffDist_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (norm_nonneg _) c)

/-- Subtraction preserves `MemSpaceTimeZ c`. -/
theorem MemSpaceTimeZ.sub {c : ℝ} {f g : NNReal → PeriodicDist d E}
    (hf : MemSpaceTimeZ c f) (hg : MemSpaceTimeZ c g) : MemSpaceTimeZ c (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Complex scalar multiplication preserves `MemSpaceTimeZ c`. -/
theorem MemSpaceTimeZ.smul {c : ℝ} (α : ℂ) {f : NNReal → PeriodicDist d E}
    (hf : MemSpaceTimeZ c f) : MemSpaceTimeZ c (α • f) := by
  obtain ⟨h0, hint, M, hM⟩ := hf
  refine ⟨fun t ↦ by simp [h0 t], fun k hk ↦ (hint k hk).smul α, ‖α‖ * M, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have heq : (fun t : ℝ ↦ ‖intVec k‖ ^ c * ‖fourierCoeffDist ((α • f) (Real.toNNReal t)) k‖) =
      fun t : ℝ ↦ ‖α‖ * (‖intVec k‖ ^ c * ‖fourierCoeffDist (f (Real.toNNReal t)) k‖) := by
    funext t; simp only [Pi.smul_apply, fourierCoeffDist_smul, norm_smul]; ring
  rw [heq, integral_const_mul]; exact mul_le_mul_of_nonneg_left (hM ⟨k, hk, rfl⟩) (norm_nonneg α)
end MemSpaceTimeZLemmas

/-- The zero-mean time-integrated parabolic space $\mathcal{Z}^c([0, \infty) \times \mathbb{T}^d)$
of trajectories `toFun : NNReal → PeriodicDist d E` satisfying `MemSpaceTimeZ c toFun`. -/
@[ext]
structure SpaceTimeZ (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℝ) where
  /-- The underlying time-indexed periodic distribution trajectory on `[0, ∞)`. -/
  toFun : NNReal → PeriodicDist d E
  /-- Zero-mean, modewise Bochner integrability on `(0, ∞)`, and uniform weighted $L^1$ bound. -/
  mem_z : MemSpaceTimeZ c toFun

namespace SpaceTimeZ
section Algebra
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℝ}
/-- Function-like coercion evaluating `F : SpaceTimeZ d E c` at `t : NNReal`. -/
instance instFunLike : FunLike (SpaceTimeZ d E c) NNReal (PeriodicDist d E) :=
  { coe := fun F ↦ F.toFun, coe_injective := fun _ _ h ↦ by ext1; exact h }

@[simp] theorem toFun_eq_coe (F : SpaceTimeZ d E c) : F.toFun = F := rfl

@[simp] theorem coe_mk (f) (hf : MemSpaceTimeZ c f) : ⇑(⟨f, hf⟩ : SpaceTimeZ d E c) = f := rfl

@[simp] theorem fourierCoeffDist_zero_mode (F : SpaceTimeZ d E c) (t) :
    fourierCoeffDist (F t) 0 = 0 := F.mem_z.1 t

/-- Modewise Bochner integrability on `(0, ∞)` of every nonzero mode of `F : SpaceTimeZ d E c`. -/
theorem integrableOn_fourierCoeffDist (F : SpaceTimeZ d E c) {k : Fin d → ℤ} (hk : k ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ fourierCoeffDist (F (Real.toNNReal t)) k) (Ioi 0) volume :=
  F.mem_z.2.1 k hk

/-- Zero element of `SpaceTimeZ d E c`. -/
instance instZero : Zero (SpaceTimeZ d E c) := ⟨⟨0, .zero c⟩⟩

/-- Addition on `SpaceTimeZ d E c`. -/
instance instAdd : Add (SpaceTimeZ d E c) := ⟨fun F G ↦ ⟨F + G, F.mem_z.add G.mem_z⟩⟩

/-- Negation on `SpaceTimeZ d E c`. -/
instance instNeg : Neg (SpaceTimeZ d E c) := ⟨fun F ↦ ⟨-F, F.mem_z.neg⟩⟩

/-- Subtraction on `SpaceTimeZ d E c`. -/
instance instSub : Sub (SpaceTimeZ d E c) := ⟨fun F G ↦ ⟨F - G, F.mem_z.sub G.mem_z⟩⟩

/-- Complex scalar multiplication on `SpaceTimeZ d E c`. -/
instance instSMulComplex : SMul ℂ (SpaceTimeZ d E c) := ⟨fun α F ↦ ⟨α • F, F.mem_z.smul α⟩⟩

@[simp, grind =] theorem zero_apply (t : NNReal) : (0 : SpaceTimeZ d E c) t = 0 := rfl

@[simp, grind =] theorem add_apply (F G : SpaceTimeZ d E c) (t) : (F + G) t = F t + G t := rfl

@[simp, grind =] theorem neg_apply (F : SpaceTimeZ d E c) (t) : (-F) t = -F t := rfl

@[simp, grind =] theorem sub_apply (F G : SpaceTimeZ d E c) (t) : (F - G) t = F t - G t := rfl

@[simp, grind =] theorem smul_apply (α : ℂ) (F : SpaceTimeZ d E c) (t) : (α • F) t = α • F t := rfl

/-- Additive commutative group structure on `SpaceTimeZ d E c`. -/
instance instAddCommGroup : AddCommGroup (SpaceTimeZ d E c) :=
  { add_assoc := fun _ _ _ ↦ by ext1; exact add_assoc _ _ _,
    zero_add := fun _ ↦ by ext1; exact zero_add _, add_zero := fun _ ↦ by ext1; exact add_zero _,
    neg_add_cancel := fun _ ↦ by ext1; exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext1; exact add_comm _ _,
    sub_eq_add_neg := fun _ _ ↦ by ext1; exact sub_eq_add_neg _ _,
    nsmul := nsmulRec, zsmul := zsmulRec }

/-- Complex vector space structure on `SpaceTimeZ d E c`. -/
instance instModuleComplex : Module ℂ (SpaceTimeZ d E c) :=
  { one_smul := fun F ↦ by ext1; exact one_smul ℂ F.toFun,
    mul_smul := fun a b F ↦ by ext1; exact mul_smul a b F.toFun,
    smul_zero := fun α ↦ by ext1; exact smul_zero α,
    smul_add := fun α F G ↦ by ext1; exact smul_add α F.toFun G.toFun,
    add_smul := fun a b F ↦ by ext1; exact add_smul a b F.toFun,
    zero_smul := fun F ↦ by ext1; exact zero_smul ℂ F.toFun }

@[simp] theorem real_smul_apply (r : ℝ) (F : SpaceTimeZ d E c) (t) : (r • F) t = r • F t := by
  rw [← algebraMap_smul ℂ r F, smul_apply, algebraMap_smul]
end Algebra

section Seminormed
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℝ}
/-- Seminorm on `SpaceTimeZ d E c`: supremum over `k ≠ 0` of the time integral on `(0, ∞)` of
`‖intVec k‖ ^ c * ‖fourierCoeffDist (F (Real.toNNReal t)) k‖`. -/
instance instNorm : Norm (SpaceTimeZ d E c) where
  norm F := sSup { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
    r = ∫ t in Ioi (0 : ℝ), ‖intVec k‖ ^ c * ‖fourierCoeffDist (F (Real.toNNReal t)) k‖ }

/-- Definitional formula for the norm on `SpaceTimeZ d E c`. -/
theorem norm_def (F : SpaceTimeZ d E c) :
    ‖F‖ = sSup { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
      r = ∫ t in Ioi (0 : ℝ), ‖intVec k‖ ^ c * ‖fourierCoeffDist (F (Real.toNNReal t)) k‖ } := rfl

/-- Core seminormed space axioms for `SpaceTimeZ d E c`. -/
protected theorem seminormedSpaceCore [NeZero d] : SeminormedSpace.Core ℂ (SpaceTimeZ d E c) where
  norm_nonneg F := (integral_nonneg fun _ ↦ by positivity).trans
    (le_csSup F.mem_z.2.2 ⟨nonzeroFreq d, nonzeroFreq_ne_zero d, rfl⟩)
  norm_smul α F := by
    rw [norm_def, norm_def]
    have hset : { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
        r = ∫ t in Ioi (0 : ℝ),
          ‖intVec k‖ ^ c * ‖fourierCoeffDist ((α • F) (Real.toNNReal t)) k‖ } =
        ‖α‖ • { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
          r = ∫ t in Ioi (0 : ℝ),
            ‖intVec k‖ ^ c * ‖fourierCoeffDist (F (Real.toNNReal t)) k‖ } := by
      ext r; simp only [Set.mem_ofPred_eq, mem_smul_set, smul_eq_mul]
      have hs (k : Fin d → ℤ) :
          (∫ t in Ioi (0 : ℝ),
            ‖intVec k‖ ^ c * ‖fourierCoeffDist ((α • F) (Real.toNNReal t)) k‖) =
            ‖α‖ * ∫ t in Ioi (0 : ℝ),
              ‖intVec k‖ ^ c * ‖fourierCoeffDist (F (Real.toNNReal t)) k‖ :=
        by rw [← integral_const_mul]; congr 1; funext t; simp [norm_smul]; ring
      exact ⟨fun ⟨k, hk, hr⟩ ↦ ⟨_, ⟨k, hk, rfl⟩, by rw [← hs k, ← hr]⟩,
        fun ⟨_, ⟨k, hk, rfl⟩, hr⟩ ↦ ⟨k, hk, by rw [← hr, hs k]⟩⟩
    rw [hset, Real.sSup_smul_of_nonneg (norm_nonneg α), smul_eq_mul]
  norm_triangle F G := by
    rw [norm_def]; refine csSup_le ⟨_, nonzeroFreq d, nonzeroFreq_ne_zero d, rfl⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    have h1 := ((F.integrableOn_fourierCoeffDist hk).norm).const_mul (‖intVec k‖ ^ c)
    have h2 := ((G.integrableOn_fourierCoeffDist hk).norm).const_mul (‖intVec k‖ ^ c)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) (h1.add h2)
      (Eventually.of_forall fun t ↦ ?_)).trans ((integral_add h1 h2).trans_le
      (add_le_add (le_csSup F.mem_z.2.2 ⟨k, hk, rfl⟩) (le_csSup G.mem_z.2.2 ⟨k, hk, rfl⟩)))
    dsimp only [Pi.add_apply]; rw [add_apply, fourierCoeffDist_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (norm_nonneg _) c)

/-- Seminormed additive commutative group structure on `SpaceTimeZ d E c`. -/
instance instSeminormedAddCommGroup [NeZero d] : SeminormedAddCommGroup (SpaceTimeZ d E c) :=
  .ofCore SpaceTimeZ.seminormedSpaceCore

/-- Complex normed space structure on `SpaceTimeZ d E c` (inducing `NormedSpace ℝ`). -/
instance instNormedSpaceComplex [NeZero d] : NormedSpace ℂ (SpaceTimeZ d E c) where
  norm_smul_le α F := (SpaceTimeZ.seminormedSpaceCore.norm_smul α F).le
end Seminormed
end SpaceTimeZ

section SpaceTimeZAPI
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℝ}
/-- Every nonzero-mode weighted time integral on `(0, ∞)` is bounded by `‖F‖`. -/
theorem integral_mul_norm_fourierCoeff_le_norm (F : SpaceTimeZ d E c) {k : Fin d → ℤ}
    (hk : k ≠ 0) :
    (∫ t in Ioi (0 : ℝ), ‖intVec k‖ ^ c * ‖fourierCoeffDist (F (Real.toNNReal t)) k‖) ≤ ‖F‖ :=
  le_csSup F.mem_z.2.2 ⟨k, hk, rfl⟩

/-- Upper-bound characterization of `‖F‖` on `SpaceTimeZ d E c` for `0 ≤ M`. -/
theorem norm_spaceTimeZ_le_iff {M : ℝ} {F : SpaceTimeZ d E c} (hM : 0 ≤ M) :
    ‖F‖ ≤ M ↔ ∀ k : Fin d → ℤ, k ≠ 0 →
      (∫ t in Ioi (0 : ℝ), ‖intVec k‖ ^ c * ‖fourierCoeffDist (F (Real.toNNReal t)) k‖) ≤ M :=
  ⟨fun h _ hk ↦ (integral_mul_norm_fourierCoeff_le_norm F hk).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨k, hk, rfl⟩; exact h k hk) hM⟩
end SpaceTimeZAPI

/-! ### 3. Two-Norm Parabolic Intersection Banach Space `SpaceTimePMZ` ($X_{b,c}$) -/

/-- The two-norm parabolic intersection space $X_{b,c} = \mathcal{PM}^b \cap \mathcal{Z}^c$
consisting of trajectories `toFun : NNReal → PeriodicDist d E` belonging simultaneously to
`MemSpaceTimePM b` and `MemSpaceTimeZ c`. -/
@[ext]
structure SpaceTimePMZ (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (b c : ℝ) where
  /-- The underlying time-indexed periodic distribution trajectory on `[0, ∞)`. -/
  toFun : NNReal → PeriodicDist d E
  /-- Space-time pseudomeasure membership ($\mathcal{PM}^b$). -/
  mem_pm : MemSpaceTimePM b toFun
  /-- Time-integrated parabolic membership ($\mathcal{Z}^c$). -/
  mem_z : MemSpaceTimeZ c toFun

namespace SpaceTimePMZ
section Algebra
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b c : ℝ}
/-- Function-like coercion evaluating `F : SpaceTimePMZ d E b c` at `t : NNReal`. -/
instance instFunLike : FunLike (SpaceTimePMZ d E b c) NNReal (PeriodicDist d E) :=
  { coe := fun F ↦ F.toFun, coe_injective := fun _ _ h ↦ by ext1; exact h }

@[simp] theorem toFun_eq_coe (F : SpaceTimePMZ d E b c) : F.toFun = F := rfl

@[simp] theorem coe_mk (f) (hpm : MemSpaceTimePM b f) (hz : MemSpaceTimeZ c f) :
    ⇑(⟨f, hpm, hz⟩ : SpaceTimePMZ d E b c) = f := rfl

/-- Canonical projection from `SpaceTimePMZ d E b c` into `SpaceTimePM d E b`. -/
def toSpaceTimePM (F : SpaceTimePMZ d E b c) : SpaceTimePM d E b := ⟨F, F.mem_pm⟩

/-- Canonical projection from `SpaceTimePMZ d E b c` into `SpaceTimeZ d E c`. -/
def toSpaceTimeZ (F : SpaceTimePMZ d E b c) : SpaceTimeZ d E c := ⟨F, F.mem_z⟩

@[simp] theorem coe_toSpaceTimePM (F : SpaceTimePMZ d E b c) : ⇑F.toSpaceTimePM = F := rfl

@[simp] theorem coe_toSpaceTimeZ (F : SpaceTimePMZ d E b c) : ⇑F.toSpaceTimeZ = F := rfl

/-- Injectivity of the projection `toSpaceTimePM`. -/
theorem toSpaceTimePM_injective :
    Function.Injective (toSpaceTimePM (d := d) (E := E) (b := b) (c := c)) :=
  fun _ _ h ↦ SpaceTimePMZ.ext (congrArg SpaceTimePM.toFun h)

@[simp] theorem fourierCoeffDist_zero_mode (F : SpaceTimePMZ d E b c) (t) :
    fourierCoeffDist (F t) 0 = 0 := F.mem_pm.1 t

/-- Zero element of `SpaceTimePMZ d E b c`. -/
instance instZero : Zero (SpaceTimePMZ d E b c) := ⟨⟨0, .zero b, .zero c⟩⟩

/-- Addition on `SpaceTimePMZ d E b c`. -/
instance instAdd : Add (SpaceTimePMZ d E b c) :=
  ⟨fun F G ↦ ⟨F + G, F.mem_pm.add G.mem_pm, F.mem_z.add G.mem_z⟩⟩

/-- Negation on `SpaceTimePMZ d E b c`. -/
instance instNeg : Neg (SpaceTimePMZ d E b c) := ⟨fun F ↦ ⟨-F, F.mem_pm.neg, F.mem_z.neg⟩⟩

/-- Subtraction on `SpaceTimePMZ d E b c`. -/
instance instSub : Sub (SpaceTimePMZ d E b c) :=
  ⟨fun F G ↦ ⟨F - G, F.mem_pm.sub G.mem_pm, F.mem_z.sub G.mem_z⟩⟩

/-- Complex scalar multiplication on `SpaceTimePMZ d E b c`. -/
instance instSMulComplex : SMul ℂ (SpaceTimePMZ d E b c) :=
  ⟨fun α F ↦ ⟨α • F, F.mem_pm.smul α, F.mem_z.smul α⟩⟩

@[simp, grind =] theorem zero_apply (t : NNReal) : (0 : SpaceTimePMZ d E b c) t = 0 := rfl

@[simp, grind =] theorem add_apply (F G : SpaceTimePMZ d E b c) (t) : (F + G) t = F t + G t := rfl

@[simp, grind =] theorem neg_apply (F : SpaceTimePMZ d E b c) (t) : (-F) t = -F t := rfl

@[simp, grind =] theorem sub_apply (F G : SpaceTimePMZ d E b c) (t) : (F - G) t = F t - G t := rfl

@[simp, grind =] theorem smul_apply (α : ℂ) (F : SpaceTimePMZ d E b c) (t) :
    (α • F) t = α • F t := rfl

@[simp] theorem toSpaceTimePM_zero : (0 : SpaceTimePMZ d E b c).toSpaceTimePM = 0 := rfl

@[simp] theorem toSpaceTimePM_add (F G : SpaceTimePMZ d E b c) :
    (F + G).toSpaceTimePM = F.toSpaceTimePM + G.toSpaceTimePM := rfl

@[simp] theorem toSpaceTimePM_neg (F : SpaceTimePMZ d E b c) :
    (-F).toSpaceTimePM = -F.toSpaceTimePM := rfl

@[simp] theorem toSpaceTimePM_sub (F G : SpaceTimePMZ d E b c) :
    (F - G).toSpaceTimePM = F.toSpaceTimePM - G.toSpaceTimePM := rfl

@[simp] theorem toSpaceTimePM_smul (α : ℂ) (F : SpaceTimePMZ d E b c) :
    (α • F).toSpaceTimePM = α • F.toSpaceTimePM := rfl

@[simp] theorem toSpaceTimeZ_zero : (0 : SpaceTimePMZ d E b c).toSpaceTimeZ = 0 := rfl

@[simp] theorem toSpaceTimeZ_add (F G : SpaceTimePMZ d E b c) :
    (F + G).toSpaceTimeZ = F.toSpaceTimeZ + G.toSpaceTimeZ := rfl

@[simp] theorem toSpaceTimeZ_neg (F : SpaceTimePMZ d E b c) :
    (-F).toSpaceTimeZ = -F.toSpaceTimeZ := rfl

@[simp] theorem toSpaceTimeZ_sub (F G : SpaceTimePMZ d E b c) :
    (F - G).toSpaceTimeZ = F.toSpaceTimeZ - G.toSpaceTimeZ := rfl

@[simp] theorem toSpaceTimeZ_smul (α : ℂ) (F : SpaceTimePMZ d E b c) :
    (α • F).toSpaceTimeZ = α • F.toSpaceTimeZ := rfl

/-- Additive commutative group structure on `SpaceTimePMZ d E b c`. -/
instance instAddCommGroup : AddCommGroup (SpaceTimePMZ d E b c) :=
  { add_assoc := fun _ _ _ ↦ by ext1; exact add_assoc _ _ _,
    zero_add := fun _ ↦ by ext1; exact zero_add _, add_zero := fun _ ↦ by ext1; exact add_zero _,
    neg_add_cancel := fun _ ↦ by ext1; exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext1; exact add_comm _ _,
    sub_eq_add_neg := fun _ _ ↦ by ext1; exact sub_eq_add_neg _ _,
    nsmul := nsmulRec, zsmul := zsmulRec }

/-- Complex vector space structure on `SpaceTimePMZ d E b c`. -/
instance instModuleComplex : Module ℂ (SpaceTimePMZ d E b c) :=
  { one_smul := fun F ↦ by ext1; exact one_smul ℂ F.toFun,
    mul_smul := fun c₁ c₂ F ↦ by ext1; exact mul_smul c₁ c₂ F.toFun,
    smul_zero := fun α ↦ by ext1; exact smul_zero α,
    smul_add := fun α F G ↦ by ext1; exact smul_add α F.toFun G.toFun,
    add_smul := fun c₁ c₂ F ↦ by ext1; exact add_smul c₁ c₂ F.toFun,
    zero_smul := fun F ↦ by ext1; exact zero_smul ℂ F.toFun }

@[simp] theorem real_smul_apply (r : ℝ) (F : SpaceTimePMZ d E b c) (t) : (r • F) t = r • F t := by
  rw [← algebraMap_smul ℂ r F, smul_apply, algebraMap_smul]
end Algebra

section Normed
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b c : ℝ}
/-- Combined intersection norm `‖F‖ = ‖F.toSpaceTimePM‖ + ‖F.toSpaceTimeZ‖`. -/
instance instNorm : Norm (SpaceTimePMZ d E b c) where
  norm F := ‖F.toSpaceTimePM‖ + ‖F.toSpaceTimeZ‖

/-- Definitional formula for the combined norm on `SpaceTimePMZ d E b c`. -/
theorem norm_def (F : SpaceTimePMZ d E b c) :
    ‖F‖ = ‖F.toSpaceTimePM‖ + ‖F.toSpaceTimeZ‖ := rfl

/-- Core normed space axioms for `SpaceTimePMZ d E b c`. -/
protected theorem normedSpaceCore [NeZero d] : NormedSpace.Core ℂ (SpaceTimePMZ d E b c) where
  norm_nonneg F := add_nonneg (norm_nonneg F.toSpaceTimePM) (norm_nonneg F.toSpaceTimeZ)
  norm_eq_zero_iff F := ⟨fun hF ↦ toSpaceTimePM_injective <| norm_eq_zero.mp <| by
    linarith [norm_def F, norm_nonneg F.toSpaceTimePM, norm_nonneg F.toSpaceTimeZ],
    fun hF ↦ by subst hF; simp [norm_def]⟩
  norm_smul α F := by
    rw [norm_def, norm_def, toSpaceTimePM_smul, toSpaceTimeZ_smul, norm_smul, norm_smul, mul_add]
  norm_triangle F G := by
    rw [norm_def, norm_def, norm_def, add_add_add_comm, toSpaceTimePM_add, toSpaceTimeZ_add]
    exact add_le_add (norm_add_le _ _) (norm_add_le _ _)

/-- Normed additive commutative group structure on `SpaceTimePMZ d E b c`. -/
instance instNormedAddCommGroup [NeZero d] : NormedAddCommGroup (SpaceTimePMZ d E b c) :=
  .ofCore SpaceTimePMZ.normedSpaceCore

/-- Complex normed space structure on `SpaceTimePMZ d E b c` (inducing `NormedSpace ℝ`). -/
instance instNormedSpaceComplex [NeZero d] : NormedSpace ℂ (SpaceTimePMZ d E b c) :=
  .ofCore SpaceTimePMZ.normedSpaceCore
end Normed
end SpaceTimePMZ

section SpaceTimePMZAPI
variable {d : ℕ} [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b c : ℝ}
/-- The projection `toSpaceTimePM` is norm-contractive: `‖F.toSpaceTimePM‖ ≤ ‖F‖`. -/
theorem norm_toSpaceTimePM_le (F : SpaceTimePMZ d E b c) : ‖F.toSpaceTimePM‖ ≤ ‖F‖ := by
  linarith [SpaceTimePMZ.norm_def F, norm_nonneg F.toSpaceTimeZ]

/-- The projection `toSpaceTimeZ` is norm-contractive: `‖F.toSpaceTimeZ‖ ≤ ‖F‖`. -/
theorem norm_toSpaceTimeZ_le (F : SpaceTimePMZ d E b c) : ‖F.toSpaceTimeZ‖ ≤ ‖F‖ := by
  linarith [SpaceTimePMZ.norm_def F, norm_nonneg F.toSpaceTimePM]

/-- Continuous $\mathbb{C}$-linear projection `SpaceTimePMZ d E b c →L[ℂ] SpaceTimePM d E b`. -/
def SpaceTimePMZ.toSpaceTimePMCLM : SpaceTimePMZ d E b c →L[ℂ] SpaceTimePM d E b :=
  LinearMap.mkContinuous
    { toFun := SpaceTimePMZ.toSpaceTimePM, map_add' := SpaceTimePMZ.toSpaceTimePM_add,
      map_smul' := SpaceTimePMZ.toSpaceTimePM_smul }
    1 fun F ↦ by simpa using norm_toSpaceTimePM_le F

@[simp] theorem SpaceTimePMZ.toSpaceTimePMCLM_apply (F : SpaceTimePMZ d E b c) :
    SpaceTimePMZ.toSpaceTimePMCLM F = F.toSpaceTimePM := rfl

/-- Continuous $\mathbb{C}$-linear projection `SpaceTimePMZ d E b c →L[ℂ] SpaceTimeZ d E c`. -/
def SpaceTimePMZ.toSpaceTimeZCLM : SpaceTimePMZ d E b c →L[ℂ] SpaceTimeZ d E c :=
  LinearMap.mkContinuous
    { toFun := SpaceTimePMZ.toSpaceTimeZ, map_add' := SpaceTimePMZ.toSpaceTimeZ_add,
      map_smul' := SpaceTimePMZ.toSpaceTimeZ_smul }
    1 fun F ↦ by simpa using norm_toSpaceTimeZ_le F

@[simp] theorem SpaceTimePMZ.toSpaceTimeZCLM_apply (F : SpaceTimePMZ d E b c) :
    SpaceTimePMZ.toSpaceTimeZCLM F = F.toSpaceTimeZ := rfl

/-- Banach completeness of `SpaceTimePMZ d E b c` when `E` is complete. -/
instance SpaceTimePMZ.instCompleteSpace [CompleteSpace E] :
    CompleteSpace (SpaceTimePMZ d E b c) := by
  set μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_pm : CauchySeq fun n ↦ (u n).toSpaceTimePM := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, ← SpaceTimePMZ.toSpaceTimePM_sub]
    exact (norm_toSpaceTimePM_le (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hu_pm
  have hpt (k : Fin d → ℤ) (hk : k ≠ 0) (t : NNReal) :
      Tendsto (fun m ↦ fourierCoeffDist (u m t) k) atTop (𝓝 (fourierCoeffDist (G t) k)) := by
    have hw : 0 < ‖intVec k‖ ^ b := Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) b
    refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (((tendsto_iff_norm_sub_tendsto_zero.1 hG).const_mul (‖intVec k‖ ^ b)⁻¹).trans_eq (by simp))
    rw [← fourierCoeffDist_sub]; exact (le_inv_mul_iff₀ hw).2
      (by simpa using ((u m).toSpaceTimePM - G).mul_norm_fourierCoeff_le_norm hk t)
  rw [Metric.cauchySeq_iff] at hu
  have hfatou (n : ℕ) {δ : ℝ} (hδ : ∀ m ≥ n, dist (u n) (u m) < δ) {k : Fin d → ℤ} (hk : k ≠ 0) :
      ∫⁻ t, ENNReal.ofReal (‖intVec k‖ ^ c * ‖fourierCoeffDist (u n (Real.toNNReal t)) k -
        fourierCoeffDist (G (Real.toNNReal t)) k‖) ∂μ₀ ≤ ENNReal.ofReal δ := by
    let hm_fn (m : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖intVec k‖ ^ c *
      ‖fourierCoeffDist (u n (Real.toNNReal t)) k - fourierCoeffDist (u m (Real.toNNReal t)) k‖)
    have hmeas_m (m : ℕ) : AEMeasurable (hm_fn m) μ₀ :=
      (((((u n).toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist k).sub
        ((u m).toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist k)).norm.const_mul
        _).aemeasurable).ennreal_ofReal
    have hlim (t : ℝ) : ENNReal.ofReal (‖intVec k‖ ^ c *
        ‖fourierCoeffDist (u n (Real.toNNReal t)) k -
          fourierCoeffDist (G (Real.toNNReal t)) k‖) = liminf (hm_fn · t) atTop :=
      (((ENNReal.continuous_ofReal.tendsto _).comp
        ((((hpt k hk (Real.toNNReal t)).const_sub _).norm).const_mul _)).liminf_eq).symm
    simp_rw [hlim]; refine (lintegral_liminf_le' hmeas_m).trans
      (liminf_le_of_le (by isBoundedDefault) fun y hy ↦ ?_)
    obtain ⟨m, hym, hmn⟩ := (hy.and (eventually_ge_atTop n)).exists
    have hint_nm := (((u n - u m).toSpaceTimeZ.integrableOn_fourierCoeffDist hk).norm).const_mul
      (‖intVec k‖ ^ c)
    have heq_nm := (ofReal_integral_eq_lintegral_ofReal hint_nm
      (Eventually.of_forall fun _ ↦ by positivity)).symm
    exact hym.trans <| heq_nm.trans_le <| ENNReal.ofReal_le_ofReal <|
      (integral_mul_norm_fourierCoeff_le_norm (u n - u m).toSpaceTimeZ hk).trans <|
        (norm_toSpaceTimeZ_le (u n - u m)).trans (by simpa [dist_eq_norm] using (hδ m hmn).le)
  obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
  have hG_z : MemSpaceTimeZ c G := by
    refine (memSpaceTimeZ_iff_lintegral_lt_top G.fourierCoeffDist_zero_mode
      G.aestronglyMeasurable_fourierCoeffDist).2 ⟨Real.toNNReal (‖(u N₁).toSpaceTimeZ‖ + 1),
      fun k hk ↦ ?_⟩
    let f₁ (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal
      (‖intVec k‖ ^ c * ‖fourierCoeffDist (u N₁ (Real.toNNReal t)) k‖)
    let f₂ (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖intVec k‖ ^ c *
      ‖fourierCoeffDist (u N₁ (Real.toNNReal t)) k - fourierCoeffDist (G (Real.toNNReal t)) k‖)
    have hf₁_meas : AEMeasurable f₁ μ₀ :=
      ((((u N₁).toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist k).norm.const_mul
        _).aemeasurable).ennreal_ofReal
    have hpt_le (t : ℝ) : ENNReal.ofReal
        (‖intVec k‖ ^ c * ‖fourierCoeffDist (G (Real.toNNReal t)) k‖) ≤ f₁ t + f₂ t := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (congrArg norm (by abel : fourierCoeffDist (G (Real.toNNReal t)) k =
        fourierCoeffDist (u N₁ (Real.toNNReal t)) k - (fourierCoeffDist (u N₁ (Real.toNNReal t)) k -
          fourierCoeffDist (G (Real.toNNReal t)) k))).trans_le (norm_sub_le _ _)
    have hint_N₁ : Integrable
        (fun t : ℝ ↦ ‖intVec k‖ ^ c * ‖fourierCoeffDist (u N₁ (Real.toNNReal t)) k‖) μ₀ :=
      ((((u N₁).toSpaceTimeZ.integrableOn_fourierCoeffDist hk).norm).const_mul _)
    have hf₁_int : ∫⁻ t, f₁ t ∂μ₀ ≤ ENNReal.ofReal ‖(u N₁).toSpaceTimeZ‖ :=
      (ofReal_integral_eq_lintegral_ofReal hint_N₁
        (Eventually.of_forall fun _ ↦ by positivity)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (integral_mul_norm_fourierCoeff_le_norm (u N₁).toSpaceTimeZ hk))
    calc ∫⁻ t, ENNReal.ofReal (‖intVec k‖ ^ c * ‖fourierCoeffDist (G (Real.toNNReal t)) k‖) ∂μ₀
        ≤ (∫⁻ t, f₁ t ∂μ₀) + ∫⁻ t, f₂ t ∂μ₀ :=
          (lintegral_mono hpt_le).trans_eq (lintegral_add_left' hf₁_meas _)
      _ ≤ ENNReal.ofReal ‖(u N₁).toSpaceTimeZ‖ + ENNReal.ofReal 1 :=
          add_le_add hf₁_int (hfatou N₁ (fun m hm ↦ hN₁ N₁ le_rfl m hm) hk)
      _ ≤ Real.toNNReal (‖(u N₁).toSpaceTimeZ‖ + 1) := by
          rw [← ENNReal.ofReal_add (norm_nonneg _) zero_le_one, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (Real.le_coe_toNNReal _)
  let F : SpaceTimePMZ d E b c := ⟨G, G.mem_pm, hG_z⟩
  have hFG : F.toSpaceTimePM = G := rfl
  refine ⟨F, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁', hN₁'⟩ := Metric.tendsto_atTop.1 hG (ε / 3) (by positivity)
  obtain ⟨N₂', hN₂'⟩ := hu (ε / 3) (by positivity)
  refine ⟨max N₁' N₂', fun n hn ↦ ?_⟩; rw [dist_eq_norm, SpaceTimePMZ.norm_def]
  have hpm_lt : ‖(u n - F).toSpaceTimePM‖ < ε / 3 := by
    rw [SpaceTimePMZ.toSpaceTimePM_sub, hFG]
    simpa [dist_eq_norm] using hN₁' n ((le_max_left _ _).trans hn)
  have hz_le : ‖(u n - F).toSpaceTimeZ‖ ≤ ε / 3 := by
    refine (norm_spaceTimeZ_le_iff (by positivity)).2 fun k hk ↦ ?_
    have hn2 : N₂' ≤ n := (le_max_right _ _).trans hn
    have hof := ofReal_integral_eq_lintegral_ofReal
      ((((u n - F).toSpaceTimeZ.integrableOn_fourierCoeffDist hk).norm).const_mul (‖intVec k‖ ^ c))
      (Eventually.of_forall fun _ ↦ by positivity)
    rw [SpaceTimePMZ.coe_toSpaceTimeZ]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <| hof.trans_le <|
      hfatou n (fun m hm ↦ hN₂' n hn2 m (hn2.trans hm)) hk
  linarith

/-- Closedness in `SpaceTimePMZ d E b c` of the set of trajectories whose slice representation
`t ↦ F.toSpaceTimePM.slice t` is continuous on `(0, ∞)`. -/
theorem isClosed_continuousOn_slice_Ioi :
    IsClosed { F : SpaceTimePMZ d E b c |
      ContinuousOn (fun t : NNReal ↦ F.toSpaceTimePM.slice t) (Ioi 0) } := by
  refine IsSeqClosed.isClosed fun u F hu hF ↦ ?_
  have hunif : TendstoUniformlyOn (fun n (t : NNReal) ↦ (u n).toSpaceTimePM.slice t)
      (fun t : NNReal ↦ F.toSpaceTimePM.slice t) atTop (Ioi 0) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hF ε hε] with n hn t _
    rw [dist_comm, dist_eq_norm, ← SpaceTimePM.slice_sub, ← SpaceTimePMZ.toSpaceTimePM_sub]
    exact (((u n - F).toSpaceTimePM.norm_slice_le t).trans
      (norm_toSpaceTimePM_le (u n - F))).trans_lt (by simpa [dist_eq_norm] using hn)
  exact hunif.continuousOn (Eventually.of_forall hu).frequently
end SpaceTimePMZAPI

section ModeTraj
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {b c : ℝ}
/-- Ergonomic Fourier-mode trajectory constructor into `SpaceTimePMZ d E b c` for `0 ≤ b` from a
zero-mean mode family `uHat : NNReal → (Fin d → ℤ) → E` that is modewise strongly measurable on
`(0, ∞)`, uniformly bounded with weight `‖intVec k‖ ^ b`, and uniformly `ℝ≥0`-integrable with
weight `‖intVec k‖ ^ c`. -/
def SpaceTimePMZ.ofModeTraj (hb : 0 ≤ b) (uHat : NNReal → (Fin d → ℤ) → E)
    (h0 : ∀ t : NNReal, uHat t 0 = 0)
    (hmeas : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fun t : ℝ ↦ uHat (Real.toNNReal t) k) (volume.restrict (Ioi 0)))
    (hpm : ∃ M₁ : ℝ, ∀ k : Fin d → ℤ, k ≠ 0 → ∀ t : NNReal, ‖intVec k‖ ^ b * ‖uHat t k‖ ≤ M₁)
    (hz : ∃ M₂ : ℝ≥0, ∀ k : Fin d → ℤ, k ≠ 0 →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖intVec k‖ ^ c * ‖uHat (Real.toNNReal t) k‖) ≤ M₂) :
    SpaceTimePMZ d E b c where
  toFun t := PeriodicDist.ofFourierCoeffs (uHat t)
    (let ⟨_, hM₁⟩ := hpm; isTemperateFourier_of_nonneg_rpow_le hb (h0 t) fun k hk ↦ hM₁ k hk t)
  mem_pm := by
    obtain ⟨M₁, hM₁⟩ := hpm; refine ⟨fun t ↦ by simp [h0 t], fun k ↦ by simpa using hmeas k, M₁, ?_⟩
    rintro _ ⟨k, hk, t, rfl⟩; simpa using hM₁ k hk t
  mem_z := by
    refine (memSpaceTimeZ_iff_lintegral_lt_top (fun t ↦ by simp [h0 t])
      (fun k ↦ by simpa using hmeas k)).2 ?_
    obtain ⟨M₂, hM₂⟩ := hz; exact ⟨M₂, fun k hk ↦ by simpa using hM₂ k hk⟩

@[simp, grind =] theorem SpaceTimePMZ.fourierCoeffDist_ofModeTraj (hb : 0 ≤ b)
    (uHat : NNReal → (Fin d → ℤ) → E) (h0 : ∀ t : NNReal, uHat t 0 = 0)
    (hmeas : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fun t : ℝ ↦ uHat (Real.toNNReal t) k) (volume.restrict (Ioi 0)))
    (hpm : ∃ M₁ : ℝ, ∀ k : Fin d → ℤ, k ≠ 0 → ∀ t : NNReal, ‖intVec k‖ ^ b * ‖uHat t k‖ ≤ M₁)
    (hz : ∃ M₂ : ℝ≥0, ∀ k : Fin d → ℤ, k ≠ 0 →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖intVec k‖ ^ c * ‖uHat (Real.toNNReal t) k‖) ≤ M₂)
    (t : NNReal) (k : Fin d → ℤ) :
    fourierCoeffDist (SpaceTimePMZ.ofModeTraj hb uHat h0 hmeas hpm hz t) k = uHat t k := by
  dsimp [SpaceTimePMZ.ofModeTraj]; exact fourierCoeffDist_ofFourierCoeffs (uHat t) _ k

section ModeTrajBounds
variable {hb : 0 ≤ b} {uHat : NNReal → (Fin d → ℤ) → E} {h0 : ∀ t : NNReal, uHat t 0 = 0}
  {hmeas : ∀ k : Fin d → ℤ,
    AEStronglyMeasurable (fun t : ℝ ↦ uHat (Real.toNNReal t) k) (volume.restrict (Ioi 0))}
  {hpm : ∃ M₁ : ℝ, ∀ k : Fin d → ℤ, k ≠ 0 → ∀ t : NNReal, ‖intVec k‖ ^ b * ‖uHat t k‖ ≤ M₁}
  {hz : ∃ M₂ : ℝ≥0, ∀ k : Fin d → ℤ, k ≠ 0 →
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖intVec k‖ ^ c * ‖uHat (Real.toNNReal t) k‖) ≤ M₂}
/-- Upper bound `‖F.toSpaceTimePM‖ ≤ max 0 M₁` for `F = SpaceTimePMZ.ofModeTraj ...`. -/
theorem SpaceTimePMZ.norm_toSpaceTimePM_ofModeTraj_le {M₁ : ℝ}
    (hM₁ : ∀ k : Fin d → ℤ, k ≠ 0 → ∀ t : NNReal, ‖intVec k‖ ^ b * ‖uHat t k‖ ≤ M₁) :
    ‖(SpaceTimePMZ.ofModeTraj hb uHat h0 hmeas hpm hz).toSpaceTimePM‖ ≤ max 0 M₁ :=
  (norm_spaceTimePM_le_iff (le_max_left 0 M₁)).2 fun k hk t ↦ by
    simpa using (hM₁ k hk t).trans (le_max_right 0 M₁)

/-- Upper bound `‖F.toSpaceTimeZ‖ ≤ M₂` for `F = SpaceTimePMZ.ofModeTraj ...`. -/
theorem SpaceTimePMZ.norm_toSpaceTimeZ_ofModeTraj_le {M₂ : ℝ≥0}
    (hM₂ : ∀ k : Fin d → ℤ, k ≠ 0 →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖intVec k‖ ^ c * ‖uHat (Real.toNNReal t) k‖) ≤ M₂) :
    ‖(SpaceTimePMZ.ofModeTraj hb uHat h0 hmeas hpm hz).toSpaceTimeZ‖ ≤ M₂ := by
  set F := SpaceTimePMZ.ofModeTraj hb uHat h0 hmeas hpm hz
  refine (norm_spaceTimeZ_le_iff M₂.coe_nonneg).2 fun k hk ↦ ?_
  have hint : Integrable (fun t : ℝ ↦ ‖intVec k‖ ^ c * ‖fourierCoeffDist (F (Real.toNNReal t)) k‖)
      (volume.restrict (Ioi 0)) :=
    ((F.toSpaceTimeZ.integrableOn_fourierCoeffDist hk).norm).const_mul _
  rw [SpaceTimePMZ.coe_toSpaceTimeZ, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ by positivity) hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top (by simpa [F] using hM₂ k hk)).trans_eq
    (ENNReal.coe_toReal M₂)

/-- Combined norm bound `‖F‖ ≤ max 0 M₁ + M₂` for `F = SpaceTimePMZ.ofModeTraj ...`. -/
theorem SpaceTimePMZ.norm_ofModeTraj_le {M₁ : ℝ} {M₂ : ℝ≥0}
    (hM₁ : ∀ k : Fin d → ℤ, k ≠ 0 → ∀ t : NNReal, ‖intVec k‖ ^ b * ‖uHat t k‖ ≤ M₁)
    (hM₂ : ∀ k : Fin d → ℤ, k ≠ 0 →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖intVec k‖ ^ c * ‖uHat (Real.toNNReal t) k‖) ≤ M₂) :
    ‖SpaceTimePMZ.ofModeTraj hb uHat h0 hmeas hpm hz‖ ≤ max 0 M₁ + M₂ :=
  (SpaceTimePMZ.norm_def _).trans_le (add_le_add
    (SpaceTimePMZ.norm_toSpaceTimePM_ofModeTraj_le hM₁)
    (SpaceTimePMZ.norm_toSpaceTimeZ_ofModeTraj_le hM₂))
end ModeTrajBounds
end ModeTraj

/-! ### 4. Linear Heat Semigroup Trajectory and Exact Parabolic Norm Identities -/

section HeatSemigroup
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem integral_heatDist_mode {μ b : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ t in Ioi (0 : ℝ), ‖intVec k‖ ^ (b + 2) *
      ‖fourierCoeffDist (periodicHeatDist hμ.le (Real.toNNReal t).coe_nonneg v₀.toDist) k‖) =
      μ⁻¹ * (‖intVec k‖ ^ b * ‖fourierCoeffDist v₀.toDist k‖) := by
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have hk_sq_pos : 0 < ‖intVec k‖ ^ 2 := pow_pos hk_pos 2
  have hneg : -(μ * ‖intVec k‖ ^ 2) < 0 := neg_neg_of_pos (mul_pos hμ hk_sq_pos)
  have hcongr : EqOn
      (fun t : ℝ ↦ ‖intVec k‖ ^ (b + 2) *
        ‖fourierCoeffDist (periodicHeatDist hμ.le (Real.toNNReal t).coe_nonneg v₀.toDist) k‖)
      (fun t : ℝ ↦ (‖intVec k‖ ^ (b + 2) * ‖fourierCoeffDist v₀.toDist k‖) *
        Real.exp (-(μ * ‖intVec k‖ ^ 2) * t)) (Ioi 0) := fun t ht ↦ by
    dsimp only; rw [fourierCoeffDist_periodicHeatDist, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.coe_toNNReal t (mem_Ioi.1 ht).le]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero, Real.rpow_add hk_pos b 2, Real.rpow_two]
  have hμ_ne : μ ≠ 0 := hμ.ne'; have hsq_ne : ‖intVec k‖ ^ 2 ≠ 0 := hk_sq_pos.ne'
  field_simp [hμ_ne, hsq_ne]

/-- The linear periodic heat semigroup trajectory $t \mapsto e^{\mu t \Delta} v_0$ sending an
initial zero-mean pseudomeasure `v₀ : ZeroMeanPM d E b` into `SpaceTimePMZ d E b (b + 2)` for
`μ > 0`. -/
def heatSemigroupTraj {μ b : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b) :
    SpaceTimePMZ d E b (b + 2) where
  toFun t := periodicHeatDist hμ.le t.coe_nonneg v₀.toDist
  mem_pm := by
    refine ⟨fun t ↦ by simp [v₀.mean_zero], fun k ↦ ?_, ‖v₀‖, ?_⟩
    · refine (Continuous.aestronglyMeasurable
        (f := fun t : ℝ ↦ Real.exp (-μ * t * ‖intVec k‖ ^ 2) • fourierCoeffDist v₀.toDist k)
        (by fun_prop)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [fourierCoeffDist_periodicHeatDist, Real.coe_toNNReal t (mem_Ioi.1 ht).le]
    · rintro _ ⟨k, hk, t, rfl⟩
      rw [fourierCoeffDist_periodicHeatDist, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_left_comm]
      have hprod : 0 ≤ μ * (t : ℝ) * ‖intVec k‖ ^ 2 := by positivity
      exact (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by linarith))).trans
        (mul_norm_fourierCoeff_le_norm v₀ hk)
  mem_z := by
    refine ⟨fun t ↦ by simp [v₀.mean_zero], fun k hk ↦ ?_, μ⁻¹ * ‖v₀‖, ?_⟩
    · have hneg : -(μ * ‖intVec k‖ ^ 2) < 0 :=
        neg_neg_of_pos (mul_pos hμ (pow_pos (norm_intVec_pos_of_ne_zero hk) 2))
      have hint0 : IntegrableOn
          (fun t : ℝ ↦ Real.exp (-(μ * ‖intVec k‖ ^ 2) * t) • fourierCoeffDist v₀.toDist k)
          (Ioi 0) volume := (integrableOn_exp_mul_Ioi hneg 0).smul_const _
      refine hint0.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      dsimp only; rw [fourierCoeffDist_periodicHeatDist, Real.coe_toNNReal t (mem_Ioi.1 ht).le]
      congr 2; ring
    · rintro _ ⟨k, hk, rfl⟩; rw [integral_heatDist_mode hμ v₀ hk]
      exact mul_le_mul_of_nonneg_left (mul_norm_fourierCoeff_le_norm v₀ hk) (inv_nonneg.2 hμ.le)

/-- Definitional evaluation of `heatSemigroupTraj hμ v₀` at time `t : NNReal`. -/
theorem heatSemigroupTraj_def {μ b : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b) (t : NNReal) :
    heatSemigroupTraj hμ v₀ t = periodicHeatDist hμ.le t.coe_nonneg v₀.toDist := rfl

/-- At `t = 0`, `heatSemigroupTraj hμ v₀ 0` recovers the initial distribution `v₀.toDist`. -/
@[simp] theorem heatSemigroupTraj_zero {μ b : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b) :
    heatSemigroupTraj hμ v₀ 0 = v₀.toDist :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by simp [heatSemigroupTraj_def]

/-- Fourier coefficients of `heatSemigroupTraj hμ v₀ t` decay via
`exp (-μ * t * ‖intVec k‖ ^ 2)`. -/
@[simp] theorem fourierCoeffDist_heatSemigroupTraj {μ b : ℝ} (hμ : 0 < μ)
    (v₀ : ZeroMeanPM d E b) (t : NNReal) (k : Fin d → ℤ) :
    fourierCoeffDist (heatSemigroupTraj hμ v₀ t) k =
      Real.exp (-μ * (t : ℝ) * ‖intVec k‖ ^ 2) • fourierCoeffDist v₀.toDist k :=
  fourierCoeffDist_periodicHeatDist hμ.le t.coe_nonneg v₀.toDist k

/-- Norm continuity on `(0, ∞)` of the heat semigroup slice trajectory
`t ↦ (heatSemigroupTraj hμ v₀).toSpaceTimePM.slice t : NNReal → ZeroMeanPM d E b`. -/
theorem continuousOn_slice_heatSemigroupTraj_Ioi {μ b : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b) :
    ContinuousOn (fun t : NNReal ↦ (heatSemigroupTraj hμ v₀).toSpaceTimePM.slice t) (Ioi 0) := by
  intro t₀ ht₀; have ht₀_pos : 0 < (t₀ : ℝ) := by exact_mod_cast mem_Ioi.1 ht₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε ↦ ?_)
  set C : ℝ := 2 / (t₀ : ℝ) * ‖v₀‖ + 1; have hC_pos : 0 < C := by positivity
  refine ⟨min ((t₀ : ℝ) / 2) (ε / C), lt_min (half_pos ht₀_pos) (div_pos hε hC_pos), fun t ht ↦ ?_⟩
  have hdist : |(t : ℝ) - (t₀ : ℝ)| < min ((t₀ : ℝ) / 2) (ε / C) := by
    simpa [NNReal.dist_eq, Real.dist_eq] using ht
  have ht_half : (t₀ : ℝ) / 2 ≤ (t : ℝ) :=
    by linarith [(abs_lt.1 (hdist.trans_le (min_le_left _ _))).1]
  have hslice_le : ‖(heatSemigroupTraj hμ v₀).toSpaceTimePM.slice t -
      (heatSemigroupTraj hμ v₀).toSpaceTimePM.slice t₀‖ ≤
      (2 / (t₀ : ℝ) * ‖v₀‖) * |(t : ℝ) - (t₀ : ℝ)| := by
    refine (norm_zeroMeanPM_le_iff (by positivity)).2 fun k hk ↦ ?_
    set lam : ℝ := μ * ‖intVec k‖ ^ 2
    have hlam_pos : 0 < lam := mul_pos hμ (pow_pos (norm_intVec_pos_of_ne_zero hk) 2)
    have hderiv (s : ℝ) (hs : s ∈ Ici ((t₀ : ℝ) / 2)) :
        HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-lam * r))
          (-lam * Real.exp (-lam * s)) (Ici ((t₀ : ℝ) / 2)) s ∧
          ‖-lam * Real.exp (-lam * s)‖ ≤ 2 / (t₀ : ℝ) := by
      refine ⟨(((hasDerivAt_id s).const_mul (-lam)).exp.congr_deriv
        (by simp only [id_eq]; ring)).hasDerivWithinAt, ?_⟩
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hlam_pos.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      set x : ℝ := lam * ((t₀ : ℝ) / 2)
      have hxe : x * Real.exp (-x) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x] : x ≤ Real.exp x)
          (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
      calc lam * Real.exp (-lam * s) ≤ lam * Real.exp (-x) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by dsimp [x]; nlinarith [mem_Ici.1 hs])) hlam_pos.le
        _ = 2 / (t₀ : ℝ) * (x * Real.exp (-x)) := by dsimp [x]; field_simp [ht₀_pos.ne']
        _ ≤ 2 / (t₀ : ℝ) := (mul_le_mul_of_nonneg_left hxe (by positivity)).trans_eq (mul_one _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv s hs).1) (fun s hs ↦ (hderiv s hs).2)
      (convex_Ici ((t₀ : ℝ) / 2)) (mem_Ici.2 (half_le_self ht₀_pos.le)) (mem_Ici.2 ht_half)
    have hcoeff : fourierCoeffDist (((heatSemigroupTraj hμ v₀).toSpaceTimePM.slice t -
        (heatSemigroupTraj hμ v₀).toSpaceTimePM.slice t₀).toDist) k =
        (Real.exp (-lam * (t : ℝ)) - Real.exp (-lam * (t₀ : ℝ))) •
          fourierCoeffDist v₀.toDist k := by
      simp only [ZeroMeanPM.toDist_sub, SpaceTimePM.toDist_slice, SpaceTimePMZ.coe_toSpaceTimePM,
        fourierCoeffDist_sub, fourierCoeffDist_heatSemigroupTraj, sub_smul]
      have ht1 : -μ * (t : ℝ) * ‖intVec k‖ ^ 2 = -lam * (t : ℝ) := by dsimp [lam]; ring
      have ht2 : -μ * (t₀ : ℝ) * ‖intVec k‖ ^ 2 = -lam * (t₀ : ℝ) := by dsimp [lam]; ring
      rw [ht1, ht2]
    rw [hcoeff, norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact (mul_le_mul hmvt (mul_norm_fourierCoeff_le_norm v₀ hk) (by positivity)
      (by positivity)).trans_eq (by rw [Real.norm_eq_abs]; ring)
  rw [dist_eq_norm]
  exact (hslice_le.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
    (abs_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _))
    hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))
end HeatSemigroup

section HeatSemigroupBounds
variable {d : ℕ} [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {μ b : ℝ}

/-- **Exact $\mathcal{PM}^b$ heat semigroup norm identity**:
`‖(heatSemigroupTraj hμ v₀).toSpaceTimePM‖ = ‖v₀‖`. -/
theorem norm_toSpaceTimePM_heatSemigroupTraj (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b) :
    ‖(heatSemigroupTraj hμ v₀).toSpaceTimePM‖ = ‖v₀‖ := by
  refine le_antisymm ((norm_spaceTimePM_le_iff (norm_nonneg v₀)).2 fun k hk t ↦ ?_) ?_
  · rw [SpaceTimePMZ.coe_toSpaceTimePM, fourierCoeffDist_heatSemigroupTraj, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
    have hprod : 0 ≤ μ * (t : ℝ) * ‖intVec k‖ ^ 2 := by positivity
    exact (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by linarith))).trans
      (mul_norm_fourierCoeff_le_norm v₀ hk)
  · have hslice0 : (heatSemigroupTraj hμ v₀).toSpaceTimePM.slice 0 = v₀ := by ext1; simp
    simpa [hslice0] using (heatSemigroupTraj hμ v₀).toSpaceTimePM.norm_slice_le 0

/-- **Exact $\mathcal{Z}^{b+2}$ heat semigroup norm identity**:
`‖(heatSemigroupTraj hμ v₀).toSpaceTimeZ‖ = ‖v₀‖ / μ`. -/
theorem norm_toSpaceTimeZ_heatSemigroupTraj (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b) :
    ‖(heatSemigroupTraj hμ v₀).toSpaceTimeZ‖ = ‖v₀‖ / μ := by
  rw [SpaceTimeZ.norm_def, norm_zeroMeanPM_eq_sSup_ne_zero v₀, div_eq_inv_mul]
  have hset : { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
      r = ∫ t in Ioi (0 : ℝ), ‖intVec k‖ ^ (b + 2) *
        ‖fourierCoeffDist ((heatSemigroupTraj hμ v₀).toSpaceTimeZ (Real.toNNReal t)) k‖ } =
      μ⁻¹ • { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
        r = ‖intVec k‖ ^ b * ‖fourierCoeffDist v₀.toDist k‖ } := by
    ext r; simp only [Set.mem_ofPred_eq, mem_smul_set, smul_eq_mul, SpaceTimePMZ.coe_toSpaceTimeZ]
    refine ⟨fun ⟨k, hk, hr⟩ ↦ ⟨_, ⟨k, hk, rfl⟩, ?_⟩, fun ⟨_, ⟨k, hk, rfl⟩, hr⟩ ↦ ⟨k, hk, ?_⟩⟩
    · simp_rw [heatSemigroupTraj_def] at hr; rw [hr, integral_heatDist_mode hμ v₀ hk]
    · simp_rw [heatSemigroupTraj_def]; rw [← hr, integral_heatDist_mode hμ v₀ hk]
  rw [hset, Real.sSup_smul_of_nonneg (inv_nonneg.2 hμ.le), smul_eq_mul]

/-- **Exact combined $X_{b,b+2}$ heat semigroup norm identity**:
`‖heatSemigroupTraj hμ v₀‖ = (1 + μ⁻¹) * ‖v₀‖`. -/
theorem norm_heatSemigroupTraj (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b) :
    ‖heatSemigroupTraj hμ v₀‖ = (1 + μ⁻¹) * ‖v₀‖ := by
  rw [SpaceTimePMZ.norm_def, norm_toSpaceTimePM_heatSemigroupTraj,
    norm_toSpaceTimeZ_heatSemigroupTraj, div_eq_inv_mul, add_mul, one_mul]

/-- The linear periodic heat semigroup as a continuous $\mathbb{C}$-linear operator
`ZeroMeanPM d E b →L[ℂ] SpaceTimePMZ d E b (b + 2)` for `μ > 0`. -/
def heatSemigroupCLM (hμ : 0 < μ) : ZeroMeanPM d E b →L[ℂ] SpaceTimePMZ d E b (b + 2) :=
  LinearMap.mkContinuous
    { toFun := heatSemigroupTraj hμ
      map_add' := fun _ _ ↦ by
        ext1; funext t; refine PeriodicDist.ext_fourierCoeff fun k ↦ ?_; simp [smul_add]
      map_smul' := fun _ _ ↦ by
        ext1; funext t; refine PeriodicDist.ext_fourierCoeff fun k ↦ ?_
        simp only [SpaceTimePMZ.toFun_eq_coe, fourierCoeffDist_heatSemigroupTraj,
          ZeroMeanPM.toDist_smul, fourierCoeffDist_smul, RingHom.id_apply, SpaceTimePMZ.smul_apply]
        rw [smul_comm] }
    (1 + μ⁻¹) fun v₀ ↦ (norm_heatSemigroupTraj hμ v₀).le

@[simp, grind =] theorem heatSemigroupCLM_apply (hμ : 0 < μ) (v₀ : ZeroMeanPM d E b) :
    heatSemigroupCLM hμ v₀ = heatSemigroupTraj hμ v₀ := rfl

/-- Operator norm bound `‖heatSemigroupCLM hμ‖ ≤ 1 + μ⁻¹`. -/
theorem norm_heatSemigroupCLM_le (hμ : 0 < μ) :
    ‖heatSemigroupCLM (d := d) (E := E) (b := b) hμ‖ ≤ 1 + μ⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₀ ↦ (norm_heatSemigroupTraj hμ v₀).le

/-- Exact operator norm `‖heatSemigroupCLM hμ‖ = 1 + μ⁻¹` when `E` is nontrivial. -/
theorem norm_heatSemigroupCLM [Nontrivial E] (hμ : 0 < μ) :
    ‖heatSemigroupCLM (d := d) (E := E) (b := b) hμ‖ = 1 + μ⁻¹ := by
  classical
  refine le_antisymm (norm_heatSemigroupCLM_le hμ) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  set k₁ : Fin d → ℤ := nonzeroFreq d; have hk₁ : k₁ ≠ 0 := nonzeroFreq_ne_zero d
  let cseq : (Fin d → ℤ) → E := fun k ↦ if k = k₁ then x else 0
  have hc_temp : IsTemperateFourier cseq :=
    ⟨‖x‖, 0, norm_nonneg x, fun k ↦ by dsimp [cseq]; split_ifs <;> simp⟩
  let v₀ : ZeroMeanPM d E b :=
    { toDist := PeriodicDist.ofFourierCoeffs cseq hc_temp, mean_zero := by simp [cseq, hk₁.symm]
      mem_pm := ⟨max (‖intVec k₁‖ ^ b * ‖x‖) 0, by
        rintro _ ⟨k, rfl⟩; dsimp only; rw [fourierCoeffDist_ofFourierCoeffs]
        dsimp [cseq]; split_ifs with hk; · subst hk; exact le_max_left _ _
        simp⟩ }
  have hv₀_ne : v₀ ≠ 0 := fun hv₀ ↦ hx <| by
    simpa [v₀, cseq] using congrArg (fun w : ZeroMeanPM d E b ↦ fourierCoeffDist w.toDist k₁) hv₀
  have hle := (heatSemigroupCLM hμ).le_opNorm v₀
  rw [heatSemigroupCLM_apply, norm_heatSemigroupTraj] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hv₀_ne)
end HeatSemigroupBounds

end Fourier
