module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Duffin–Schaeffer Frame Algorithm, Optimal Frame Bounds, and Quadratic Perturbations

Operator theory of the Duffin–Schaeffer linear frame algorithm, unit-sphere optimal lower and
upper frame bounds, weighted subfamily Rayleigh bounds, and Christensen quadratic perturbations of
Hilbert and finite frames over `𝕜` (`[RCLike 𝕜]`) under standard Lean axioms.

## Main declarations & source correspondence
(`\label{sec:ips-frame-algorithm}`):
- `\label{def:ips-frame-alg-rate-seq}`, `\label{thm:ips-frame-alg-rate}`:
  `InnerProductSpace.frameAlgRate`, `InnerProductSpace.IsBesselFamily.frameAlgSeq`,
  `InnerProductSpace.frameAlgRate_two_div_eq`, `InnerProductSpace.frameAlgRate_lt_one_iff`,
  `InnerProductSpace.frameAlgRate_opt`, `InnerProductSpace.isLeast_frameAlgRate`.
- `\label{thm:ips-frame-alg-convergence}`:
  `InnerProductSpace.IsBesselFamily.sub_frameAlgSeq_eq_pow`,
  `InnerProductSpace.IsBesselFamily.norm_one_sub_smul_frameCLM_le`,
  `InnerProductSpace.IsHilbertFrame.tendsto_frameAlgSeq`,
  `InnerProductSpace.not_tendsto_frameAlgSeq_unit_sqrtSix`.
- `\label{def:ips-frame-alg-optimal-bounds}`, `\label{thm:ips-frame-alg-optimal-bounds}`:
  `InnerProductSpace.optimalLowerBound`, `InnerProductSpace.optimalUpperBound`,
  `InnerProductSpace.weightedUnionFamily`,
  `InnerProductSpace.IsHilbertFrame.isGreatest_optimalLowerBound`,
  `InnerProductSpace.IsHilbertFrame.isLeast_optimalUpperBound`.
- `\label{thm:ips-frame-alg-weighted-union}`: `InnerProductSpace.IsBesselFamily.subtype`,
  `InnerProductSpace.IsBesselFamily.tsum_weightedUnionFamily`,
  `InnerProductSpace.IsBesselFamily.optimalLowerBound_lt_weightedUnionFamily`,
  `InnerProductSpace.IsBesselFamily.optimalLowerBound_weightedUnionFamily_lt_optimalUpperBound`.
- `\label{thm:ips-frame-alg-perturbation}`:
  `InnerProductSpace.IsHilbertFrame.perturbation`,
  `InnerProductSpace.IsHilbertFrame.exists_perturbation`,
  `FiniteFrame.HasBounds.perturbation`, `FiniteFrame.exists_perturbation_isFrame`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace InnerProductSpace

/-! ### Contraction Rate of the Linear Frame Algorithm -/

section FrameAlgRate

/-- Spectral contraction factor `max |1 - α * A| |1 - α * B|` of the linear frame algorithm. -/
def frameAlgRate (A B α : ℝ) : ℝ := max |1 - α * A| |1 - α * B|

/-- Definitional equation for `InnerProductSpace.frameAlgRate`. -/
theorem frameAlgRate_def (A B α : ℝ) : frameAlgRate A B α = max |1 - α * A| |1 - α * B| := by rfl

/-- Zero step size gives contraction factor `1`. -/
@[simp, grind =] theorem frameAlgRate_zero_right (A B : ℝ) : frameAlgRate A B 0 = 1 := by
  simp [frameAlgRate_def]

/-- Nonnegativity of `frameAlgRate A B α` for all `A, B, α : ℝ`. -/
theorem frameAlgRate_nonneg (A B α : ℝ) : 0 ≤ frameAlgRate A B α :=
  le_max_of_le_left (abs_nonneg _)

/-- For `A ≤ B` and `0 ≤ α`, `frameAlgRate A B α = max (1 - α * A) (α * B - 1)`. -/
theorem frameAlgRate_eq_max_of_le {A B α : ℝ} (hAB : A ≤ B) (hα : 0 ≤ α) :
    frameAlgRate A B α = max (1 - α * A) (α * B - 1) := by
  have hmul : α * A ≤ α * B := mul_le_mul_of_nonneg_left hAB hα
  rw [frameAlgRate_def]
  have h1 : |1 - α * A| ≤ max (1 - α * A) (α * B - 1) :=
    abs_le.mpr ⟨by linarith [le_max_right (1 - α * A) (α * B - 1)], le_max_left _ _⟩
  have h2 : |1 - α * B| ≤ max (1 - α * A) (α * B - 1) :=
    abs_le.mpr ⟨by linarith [le_max_right (1 - α * A) (α * B - 1)],
      by linarith [le_max_left (1 - α * A) (α * B - 1)]⟩
  exact le_antisymm (max_le h1 h2) (max_le ((le_abs_self _).trans (le_max_left _ _))
    ((neg_le_abs (1 - α * B) |>.trans_eq' (by ring)).trans (le_max_right _ _)))

/-- When `A ≤ B`, `0 < S`, and `A + B ≤ S`, step size `2 / S` achieves rate `1 - 2 * A / S`. -/
theorem frameAlgRate_two_div_eq {A B S : ℝ} (hAB : A ≤ B) (hS : 0 < S) (hsum : A + B ≤ S) :
    frameAlgRate A B (2 / S) = 1 - 2 * A / S := by
  have hα : 0 ≤ 2 / S := by positivity
  have hmul : (2 / S) * (A + B) ≤ (2 / S) * S := mul_le_mul_of_nonneg_left hsum hα
  rw [div_mul_cancel₀ 2 hS.ne'] at hmul
  rw [frameAlgRate_eq_max_of_le hAB hα, max_eq_left (by linarith)]; ring

/-- Sub-interval specialization at ambient step size `2 / (A + B)`. -/
theorem frameAlgRate_two_div_add_of_le {A' B' A B : ℝ} (hA'B' : A' ≤ B') (hA : A' ≤ A)
    (hB : B' ≤ B) (hAB : 0 < A + B) :
    frameAlgRate A' B' (2 / (A + B)) = 1 - 2 * A' / (A + B) :=
  frameAlgRate_two_div_eq hA'B' hAB (add_le_add hA hB)

/-- For `0 < A ≤ B`, `frameAlgRate A B α < 1` holds if and only if `0 < α < 2 / B`. -/
theorem frameAlgRate_lt_one_iff {A B α : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    frameAlgRate A B α < 1 ↔ 0 < α ∧ α < 2 / B := by
  have hB : 0 < B := hA.trans_le hAB
  rw [frameAlgRate_def, max_lt_iff, abs_lt, abs_lt]
  refine ⟨fun ⟨⟨_, hA2⟩, ⟨hB1, _⟩⟩ ↦ ⟨pos_of_mul_pos_left (by linarith : 0 < α * A) hA.le,
    (lt_div_iff₀ hB).mpr (by linarith)⟩, fun ⟨hα₀, hαB⟩ ↦ ?_⟩
  have hαB' : α * B < 2 := (lt_div_iff₀ hB).mp hαB
  have hαA_lt : α * A < 2 := (mul_le_mul_of_nonneg_left hAB hα₀.le).trans_lt hαB'
  exact ⟨⟨by linarith [mul_pos hα₀ hB], by linarith [mul_pos hα₀ hA]⟩,
    ⟨by linarith, by linarith [mul_pos hα₀ hB]⟩⟩

/-- Optimal contraction rate `(B - A) / (B + A)` attained at `2 / (A + B)` for `0 < A ≤ B`. -/
theorem frameAlgRate_opt {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    frameAlgRate A B (2 / (A + B)) = (B - A) / (B + A) := by
  rw [frameAlgRate_two_div_eq hAB (by linarith) le_rfl]
  field_simp [(by linarith : A + B ≠ 0), (by linarith : B + A ≠ 0)]; ring

/-- Optimal contraction rate written with denominator `A + B`: `(B - A) / (A + B)`. -/
theorem frameAlgRate_opt_add {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    frameAlgRate A B (2 / (A + B)) = (B - A) / (A + B) := by
  rw [frameAlgRate_opt hA hAB, add_comm B A]

/-- Global lower bound `(B - A) / (B + A) ≤ frameAlgRate A B α` for `0 < A ≤ B`. -/
theorem opt_le_frameAlgRate {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (α : ℝ) :
    (B - A) / (B + A) ≤ frameAlgRate A B α := by
  have hB : 0 < B := hA.trans_le hAB
  have h1 : 1 - α * A ≤ frameAlgRate A B α := (le_abs_self _).trans (le_max_left _ _)
  have h2 : α * B - 1 ≤ frameAlgRate A B α :=
    (neg_le_abs (1 - α * B) |>.trans_eq' (by ring)).trans (le_max_right _ _)
  rw [div_le_iff₀ (by linarith : 0 < B + A)]; nlinarith

/-- For `0 < A ≤ B`, `frameAlgRate A B α = (B - A) / (B + A)` iff `α = 2 / (A + B)`. -/
theorem frameAlgRate_eq_opt_iff {A B α : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    frameAlgRate A B α = (B - A) / (B + A) ↔ α = 2 / (A + B) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ frameAlgRate_opt hA hAB⟩
  have hB : 0 < B := hA.trans_le hAB
  have hsum : 0 < A + B := by linarith
  have hsum' : 0 < B + A := by linarith
  have h1 : (1 - α * A) * (B + A) ≤ B - A :=
    (le_div_iff₀ hsum').mp (((le_abs_self _).trans (le_max_left _ _)).trans_eq h)
  have h2 : (α * B - 1) * (B + A) ≤ B - A := (le_div_iff₀ hsum').mp
    (((neg_le_abs (1 - α * B) |>.trans_eq' (by ring)).trans (le_max_right _ _)).trans_eq h)
  exact eq_div_of_mul_eq hsum.ne' (by nlinarith : α * (A + B) = 2)

/-- `(B - A) / (B + A)` is the least element of `Set.range (frameAlgRate A B)` for `0 < A ≤ B`. -/
theorem isLeast_frameAlgRate {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    IsLeast (Set.range (frameAlgRate A B)) ((B - A) / (B + A)) :=
  ⟨⟨2 / (A + B), frameAlgRate_opt hA hAB⟩,
    by rintro _ ⟨α, rfl⟩; exact opt_le_frameAlgRate hA hAB α⟩

end FrameAlgRate

/-! ### Duffin–Schaeffer Linear Frame Algorithm on Hilbert Spaces -/

section FrameAlgSeq

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Iterates of the Duffin–Schaeffer linear frame algorithm reconstructing `x : H` with step size
`α : ℝ` from a Bessel family `v`: `y_0 = 0` and `y_{k+1} = y_k + (α : 𝕜) • S_v (x - y_k)`. -/
def IsBesselFamily.frameAlgSeq {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) :
    ℕ → H
  | 0 => 0
  | k + 1 => let y := hv.frameAlgSeq α x k; y + (α : 𝕜) • hv.frameCLM (x - y)

/-- Initial iterate `y_0 = 0` of the Duffin–Schaeffer frame algorithm. -/
@[simp, grind =] theorem IsBesselFamily.frameAlgSeq_zero {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) : hv.frameAlgSeq α x 0 = 0 := by rfl

/-- Recursive step `y_{k+1} = y_k + (α : 𝕜) • S_v (x - y_k)` of the frame algorithm. -/
@[simp, grind =] theorem IsBesselFamily.frameAlgSeq_succ {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) (k : ℕ) :
    hv.frameAlgSeq α x (k + 1) =
      hv.frameAlgSeq α x k + (α : 𝕜) • hv.frameCLM (x - hv.frameAlgSeq α x k) := by rfl

/-- Synthesis–analysis representation of the frame algorithm update step. -/
theorem IsBesselFamily.frameAlgSeq_succ_eq_synthesisCLM {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) (k : ℕ) :
    hv.frameAlgSeq α x (k + 1) = hv.frameAlgSeq α x k +
      (α : 𝕜) • hv.synthesisCLM (hv.analysisCLM x - hv.analysisCLM (hv.frameAlgSeq α x k)) := by
  rw [hv.frameAlgSeq_succ, hv.frameCLM_apply, map_sub]

/-- Unconditional series expansion of the increment `y_{k+1} - y_k` in `H`. -/
theorem IsBesselFamily.hasSum_frameAlgSeq_succ {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    (α : ℝ) (x : H) (k : ℕ) :
    HasSum (fun j ↦ ((α : 𝕜) * ⟪v j, x - hv.frameAlgSeq α x k⟫_𝕜) • v j)
      (hv.frameAlgSeq α x (k + 1) - hv.frameAlgSeq α x k) := by
  rw [hv.frameAlgSeq_succ, add_sub_cancel_left, hv.frameCLM_apply]
  have h :=
    (hv.hasSum_synthesisCLM (hv.analysisCLM (x - hv.frameAlgSeq α x k))).const_smul (α : 𝕜)
  simp_rw [hv.analysisCLM_apply, smul_smul] at h; exact h

/-- Explicit finite-sum formula for `y_{k+1}` when the index type `ι` is finite. -/
theorem IsBesselFamily.frameAlgSeq_succ_fintype [Fintype ι] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) (k : ℕ) :
    hv.frameAlgSeq α x (k + 1) =
      hv.frameAlgSeq α x k + ∑ j, ((α : 𝕜) * ⟪v j, x - hv.frameAlgSeq α x k⟫_𝕜) • v j :=
  eq_add_of_sub_eq' ((hv.hasSum_frameAlgSeq_succ α x k).unique (hasSum_fintype _))

/-- Exact operator-power residual formula `x - y_k = (1 - (α : 𝕜) • S_v)^k x`. -/
theorem IsBesselFamily.sub_frameAlgSeq_eq_pow {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    (α : ℝ) (x : H) (k : ℕ) :
    x - hv.frameAlgSeq α x k = (((1 : H →L[𝕜] H) - (α : 𝕜) • hv.frameCLM) ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hv.frameAlgSeq_succ, sub_add_eq_sub_sub, pow_succ', mul_apply_eq_comp, ← ih,
      sub_apply, one_apply_eq_self, smul_apply]

/-- Self-adjoint operator-norm bound `‖1 - (α : 𝕜) • S_v‖ ≤ frameAlgRate A B α` from two-sided
quadratic-form bounds (valid for arbitrary `A, B : ℝ`, including `A = 0`). -/
theorem IsBesselFamily.norm_one_sub_smul_frameCLM_le {v : ι → H} {B₀ A B : ℝ}
    (hv : IsBesselFamily 𝕜 v B₀) (hlow : ∀ u : H, A * ‖u‖ ^ 2 ≤ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2)
    (hupp : ∀ u : H, (∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) ≤ B * ‖u‖ ^ 2) (α : ℝ) :
    ‖(1 : H →L[𝕜] H) - (α : 𝕜) • hv.frameCLM‖ ≤ frameAlgRate A B α := by
  set T : H →L[𝕜] H := (1 : H →L[𝕜] H) - (α : 𝕜) • hv.frameCLM
  have hsa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, star_sub, star_one, star_smul, RCLike.star_def, RCLike.conj_ofReal,
      hv.isSelfAdjoint_frameCLM.star_eq]
  rw [T.norm_eq_iSup_rayleighQuotient hsa.isSymmetric]; refine ciSup_le fun u ↦ ?_
  by_cases hu : u = 0
  · simp [hu, frameAlgRate_nonneg]
  · have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hre : T.reApplyInnerSelf u = ‖u‖ ^ 2 - α * ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2 := by
      simp [T, reApplyInnerSelf_apply, inner_sub_left, inner_smul_left, hv.inner_frameCLM_self]
    have hray : T.rayleighQuotient u = 1 - α * ((∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) / ‖u‖ ^ 2) := by
      rw [ContinuousLinearMap.rayleighQuotient, hre]; field_simp [hpos.ne']
    set q : ℝ := (∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) / ‖u‖ ^ 2
    have hAq : A ≤ q := (le_div_iff₀ hpos).mpr (hlow u)
    have hqB : q ≤ B := (div_le_iff₀ hpos).mpr (hupp u)
    rw [hray, frameAlgRate_def]
    rcases le_or_gt 0 α with hα | hα
    · exact abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans
        ((neg_abs_le _).trans (by nlinarith)),
        (by nlinarith : 1 - α * q ≤ 1 - α * A).trans ((le_abs_self _).trans (le_max_left _ _))⟩
    · exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (by nlinarith)),
        (by nlinarith : 1 - α * q ≤ 1 - α * B).trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- One-step residual contraction `‖x - y_{k+1}‖ ≤ frameAlgRate A B α * ‖x - y_k‖`. -/
theorem IsHilbertFrame.norm_sub_frameAlgSeq_succ_le {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (α : ℝ) (x : H) (k : ℕ) :
    ‖x - hf.isBesselFamily.frameAlgSeq α x (k + 1)‖ ≤
      frameAlgRate A B α * ‖x - hf.isBesselFamily.frameAlgSeq α x k‖ := by
  obtain ⟨_, _, hbounds⟩ := isHilbertFrame_iff.mp hf
  have hstep : x - hf.isBesselFamily.frameAlgSeq α x (k + 1) =
      ((1 : H →L[𝕜] H) - (α : 𝕜) • hf.isBesselFamily.frameCLM)
        (x - hf.isBesselFamily.frameAlgSeq α x k) := by
    rw [hf.isBesselFamily.frameAlgSeq_succ, sub_add_eq_sub_sub, sub_apply, one_apply_eq_self,
      smul_apply]
  rw [hstep]; exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (hf.isBesselFamily.norm_one_sub_smul_frameCLM_le (fun u ↦ (hbounds u).2.1)
      (fun u ↦ (hbounds u).2.2) α) (norm_nonneg _))

/-- Geometric residual bound `‖x - y_k‖ ≤ (frameAlgRate A B α)^k * ‖x‖` for a Hilbert frame. -/
theorem IsHilbertFrame.norm_sub_frameAlgSeq_le {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (α : ℝ) (x : H) (k : ℕ) :
    ‖x - hf.isBesselFamily.frameAlgSeq α x k‖ ≤ frameAlgRate A B α ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact (hf.norm_sub_frameAlgSeq_succ_le α x k).trans
      ((mul_le_mul_of_nonneg_left ih (frameAlgRate_nonneg A B α)).trans_eq
        (by rw [pow_succ', mul_assoc]))

/-- Strong convergence `y_k → x` of the Duffin–Schaeffer frame algorithm on `(0, 2 / B)`. -/
theorem IsHilbertFrame.tendsto_frameAlgSeq {v : ι → H} {A B α : ℝ} (hf : IsHilbertFrame 𝕜 v A B)
    (hα₀ : 0 < α) (hαB : α < 2 / B) (x : H) :
    Tendsto (hf.isBesselFamily.frameAlgSeq α x) atTop (nhds x) := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hr_lt : frameAlgRate A B α < 1 := (frameAlgRate_lt_one_iff hA hAB).mpr ⟨hα₀, hαB⟩
  have hr_tendsto : Tendsto (fun k : ℕ ↦ frameAlgRate A B α ^ k * ‖x‖) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (frameAlgRate_nonneg A B α) hr_lt).mul_const ‖x‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by rw [norm_sub_rev]; exact hf.norm_sub_frameAlgSeq_le α x k) hr_tendsto)

/-- Concrete `(6, 6)`-tight Hilbert frame `Unit → ℝ` sending `()` to `√6`. -/
theorem isHilbertFrame_unit_sqrtSix : IsHilbertFrame ℝ (fun _ : Unit ↦ (√6 : ℝ)) 6 6 := by
  refine isHilbertFrame_iff.mpr ⟨by norm_num, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  have h : (∑' _ : Unit, ‖⟪(√6 : ℝ), x⟫_ℝ‖ ^ 2) = 6 * ‖x‖ ^ 2 := by
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  exact ⟨h.ge, h.le⟩

/-- Sharpness of `α < 2 / B`: on `ℝ` with `fun _ : Unit ↦ √6` (`A = B = 6`), `α = 1 / 2` satisfies
`0 < α < B / 2 = 3` yet `α > 2 / B = 1 / 3`, and the iterates for `x = 1` diverge. -/
theorem not_tendsto_frameAlgSeq_unit_sqrtSix :
    ¬ Tendsto (isHilbertFrame_unit_sqrtSix.isBesselFamily.frameAlgSeq (1 / 2) 1)
      atTop (nhds 1) := by
  set hv := isHilbertFrame_unit_sqrtSix.isBesselFamily
  have hS : ∀ u : ℝ, hv.frameCLM u = 6 * u := fun u ↦ by
    rw [hv.frameCLM_apply_eq_tauCeti_frameOperator, TauCeti.frameOperator_apply,
      Finset.univ_unique, Finset.sum_singleton]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    exact (by ring : (u * √6) * √6 = u * (√6 ^ 2)).trans
      (by rw [Real.sq_sqrt (by norm_num)]; ring)
  have hres : ∀ k : ℕ, 1 - hv.frameAlgSeq (1 / 2) 1 k = (-2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hv.frameAlgSeq_succ, hS, smul_eq_mul]
      exact (by ring : 1 - (hv.frameAlgSeq (1 / 2) 1 k +
          1 / 2 * (6 * (1 - hv.frameAlgSeq (1 / 2) 1 k))) =
        (-2 : ℝ) * (1 - hv.frameAlgSeq (1 / 2) 1 k)).trans (by rw [ih, pow_succ'])
  intro htend
  have h0 : Tendsto (fun k : ℕ ↦ ‖1 - hv.frameAlgSeq (1 / 2) 1 k‖) atTop (nhds 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ ‖1 - hv.frameAlgSeq (1 / 2) 1 k‖ := fun k ↦ by
    rw [hres k, Real.norm_eq_abs, abs_pow, show |(-2 : ℝ)| = 2 by norm_num]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  linarith [ge_of_tendsto h0 (Eventually.of_forall hge)]

end FrameAlgSeq

/-! ### Optimal Lower and Upper Frame Bounds on General Hilbert Spaces -/

/-- On a nontrivial inner product space over `𝕜`, `Metric.sphere (0 : H) 1` is nonempty. -/
theorem nonempty_sphere_zero_one (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Nontrivial H] : (Metric.sphere (0 : H) 1).Nonempty := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H); refine ⟨((‖u‖ : 𝕜)⁻¹) • u, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

section OptimalBounds

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Optimal lower frame bound `inf_{‖u‖ = 1} ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2` of `v : ι → H`. -/
def optimalLowerBound (v : ι → H) : ℝ :=
  sInf ((fun u : H ↦ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) '' Metric.sphere (0 : H) 1)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.optimalLowerBound`. -/
theorem optimalLowerBound_def (v : ι → H) : optimalLowerBound 𝕜 v =
    sInf ((fun u : H ↦ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) '' Metric.sphere (0 : H) 1) := by rfl

variable (𝕜) in
/-- Optimal upper frame (Bessel) bound `sup_{‖u‖ = 1} ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2` of `v : ι → H`. -/
def optimalUpperBound (v : ι → H) : ℝ :=
  sSup ((fun u : H ↦ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) '' Metric.sphere (0 : H) 1)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.optimalUpperBound`. -/
theorem optimalUpperBound_def (v : ι → H) : optimalUpperBound 𝕜 v =
    sSup ((fun u : H ↦ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) '' Metric.sphere (0 : H) 1) := by rfl

variable (𝕜) in
private lemma unitNormalize_mem_sphere {x : H} (hx : x ≠ 0) :
    ((‖x‖ : 𝕜)⁻¹) • x ∈ Metric.sphere (0 : H) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

variable (𝕜) in
private lemma tsum_norm_inner_unitNormalize_sq (v : ι → H) {x : H} :
    (∑' j, ‖⟪v j, ((‖x‖ : 𝕜)⁻¹) • x⟫_𝕜‖ ^ 2) = (‖x‖ ^ 2)⁻¹ * ∑' j, ‖⟪v j, x⟫_𝕜‖ ^ 2 := by
  rw [← tsum_mul_left]; congr 1 with j
  rw [inner_smul_right, norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm, mul_pow, inv_pow]

variable (𝕜) in
/-- The unit-sphere values of `u ↦ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2` are bounded below by `0`. -/
theorem bddBelow_image_sphere_tsum (v : ι → H) :
    BddBelow ((fun u : H ↦ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) '' Metric.sphere (0 : H) 1) :=
  ⟨0, by rintro _ ⟨u, _, rfl⟩; exact tsum_nonneg fun _ ↦ sq_nonneg _⟩

/-- For a `B`-Bessel family `v`, the unit-sphere quadratic values are bounded above by `B`. -/
theorem IsBesselFamily.bddAbove_image_sphere_tsum {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    BddAbove ((fun u : H ↦ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) '' Metric.sphere (0 : H) 1) :=
  ⟨B, by rintro _ ⟨u, hu, rfl⟩; simpa [mem_sphere_zero_iff_norm.mp hu] using hv.tsum_le u⟩

variable (𝕜) in
private lemma optimalLowerBound_le_tsum (v : ι → H) {u : H} (hu : u ∈ Metric.sphere (0 : H) 1) :
    optimalLowerBound 𝕜 v ≤ ∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2 :=
  csInf_le (bddBelow_image_sphere_tsum 𝕜 v) ⟨u, hu, rfl⟩

private lemma tsum_le_optimalUpperBound {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) {u : H}
    (hu : u ∈ Metric.sphere (0 : H) 1) : (∑' j, ‖⟪v j, u⟫_𝕜‖ ^ 2) ≤ optimalUpperBound 𝕜 v :=
  le_csSup hv.bddAbove_image_sphere_tsum ⟨u, hu, rfl⟩

variable (𝕜) in
/-- Nonnegativity `0 ≤ optimalLowerBound 𝕜 v`. -/
theorem optimalLowerBound_nonneg (v : ι → H) : 0 ≤ optimalLowerBound 𝕜 v := by
  rw [optimalLowerBound_def]
  exact Real.sInf_nonneg (by rintro _ ⟨u, _, rfl⟩; exact tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Ordering `optimalLowerBound 𝕜 v ≤ optimalUpperBound 𝕜 v` for any Bessel family `v`. -/
theorem IsBesselFamily.optimalLowerBound_le_optimalUpperBound {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) : optimalLowerBound 𝕜 v ≤ optimalUpperBound 𝕜 v := by
  rcases (Metric.sphere (0 : H) 1).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
  · simp [optimalLowerBound_def, optimalUpperBound_def, hemp]
  · exact (optimalLowerBound_le_tsum 𝕜 v hu).trans (tsum_le_optimalUpperBound hv hu)

/-- Any Bessel bound `B` dominates `optimalUpperBound 𝕜 v`. -/
theorem IsBesselFamily.optimalUpperBound_le {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    optimalUpperBound 𝕜 v ≤ B := by
  rw [optimalUpperBound_def]
  rcases (Metric.sphere (0 : H) 1).eq_empty_or_nonempty with hemp | hne
  · simpa [hemp] using hv.nonneg
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩; simpa [mem_sphere_zero_iff_norm.mp hu] using hv.tsum_le u

variable (𝕜) in
/-- Homogeneous lower quadratic bound `optimalLowerBound 𝕜 v * ‖x‖ ^ 2 ≤ ∑' j, ‖⟪v j, x⟫_𝕜‖ ^ 2`
for all `x : H`. -/
theorem optimalLowerBound_mul_norm_sq_le (v : ι → H) (x : H) :
    optimalLowerBound 𝕜 v * ‖x‖ ^ 2 ≤ ∑' j, ‖⟪v j, x⟫_𝕜‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hle := optimalLowerBound_le_tsum 𝕜 v (unitNormalize_mem_sphere 𝕜 hx)
    rw [tsum_norm_inner_unitNormalize_sq 𝕜] at hle
    rw [mul_comm]; exact (le_inv_mul_iff₀ hpos).mp hle

/-- Homogeneous upper quadratic bound `(∑' j, ‖⟪v j, x⟫_𝕜‖ ^ 2) ≤ optimalUpperBound 𝕜 v * ‖x‖ ^ 2`
for any Bessel family `v`. -/
theorem IsBesselFamily.tsum_le_optimalUpperBound_mul_norm_sq {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (x : H) :
    (∑' j, ‖⟪v j, x⟫_𝕜‖ ^ 2) ≤ optimalUpperBound 𝕜 v * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hle := tsum_le_optimalUpperBound hv (unitNormalize_mem_sphere 𝕜 hx)
    rw [tsum_norm_inner_unitNormalize_sq 𝕜] at hle
    rw [mul_comm (optimalUpperBound 𝕜 v)]; exact (inv_mul_le_iff₀ hpos).mp hle

/-- Every Bessel family has Bessel bound `optimalUpperBound 𝕜 v`. -/
theorem IsBesselFamily.isBesselFamily_optimalUpperBound {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) : IsBesselFamily 𝕜 v (optimalUpperBound 𝕜 v) :=
  isBesselFamily_iff.mpr ⟨(optimalLowerBound_nonneg 𝕜 v).trans
    hv.optimalLowerBound_le_optimalUpperBound,
    fun x ↦ ⟨hv.summable x, hv.tsum_le_optimalUpperBound_mul_norm_sq x⟩⟩

section NontrivialFrame

variable [Nontrivial H]

/-- On a nontrivial space, every lower frame bound `A` satisfies `A ≤ optimalLowerBound 𝕜 v`. -/
theorem IsHilbertFrame.le_optimalLowerBound {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    A ≤ optimalLowerBound 𝕜 v := by
  obtain ⟨_, _, hbounds⟩ := isHilbertFrame_iff.mp hf
  rw [optimalLowerBound_def]; refine le_csInf ((nonempty_sphere_zero_one 𝕜).image _) ?_
  rintro _ ⟨u, hu, rfl⟩; simpa [mem_sphere_zero_iff_norm.mp hu] using (hbounds u).2.1

/-- Strict positivity `0 < optimalLowerBound 𝕜 v` for a Hilbert frame on a nontrivial space. -/
theorem IsHilbertFrame.optimalLowerBound_pos {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    0 < optimalLowerBound 𝕜 v := (isHilbertFrame_iff.mp hf).1.trans_le hf.le_optimalLowerBound

/-- On a nontrivial space, every Hilbert frame has optimal bounds
`(optimalLowerBound 𝕜 v, optimalUpperBound 𝕜 v)`. -/
theorem IsHilbertFrame.isHilbertFrame_optimalBounds' {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsHilbertFrame 𝕜 v (optimalLowerBound 𝕜 v) (optimalUpperBound 𝕜 v) :=
  isHilbertFrame_iff.mpr ⟨hf.optimalLowerBound_pos,
    hf.isBesselFamily.optimalLowerBound_le_optimalUpperBound,
    fun x ↦ ⟨hf.isBesselFamily.summable x, optimalLowerBound_mul_norm_sq_le 𝕜 v x,
      hf.isBesselFamily.tsum_le_optimalUpperBound_mul_norm_sq x⟩⟩

/-- `optimalLowerBound 𝕜 v` is the greatest lower frame bound of `v` on a nontrivial space. -/
theorem IsHilbertFrame.isGreatest_optimalLowerBound {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsGreatest {A' : ℝ | ∃ B', IsHilbertFrame 𝕜 v A' B'} (optimalLowerBound 𝕜 v) :=
  ⟨⟨optimalUpperBound 𝕜 v, hf.isHilbertFrame_optimalBounds'⟩,
    by rintro A' ⟨B', hf'⟩; exact hf'.le_optimalLowerBound⟩

/-- `optimalUpperBound 𝕜 v` is the least upper frame bound of `v` on a nontrivial space. -/
theorem IsHilbertFrame.isLeast_optimalUpperBound {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsLeast {B' : ℝ | ∃ A', IsHilbertFrame 𝕜 v A' B'} (optimalUpperBound 𝕜 v) :=
  ⟨⟨optimalLowerBound 𝕜 v, hf.isHilbertFrame_optimalBounds'⟩,
    by rintro B' ⟨A', hf'⟩; exact hf'.isBesselFamily.optimalUpperBound_le⟩

end NontrivialFrame

/-! ### Subset Monotonicity and Weighted Subfamily Strict Inequalities -/

variable (𝕜) in
private lemma optimalLowerBound_le_of_forall {ι₁ ι₂ : Type*} (v₁ : ι₁ → H) (v₂ : ι₂ → H)
    (h : ∀ u ∈ Metric.sphere (0 : H) 1, (∑' j, ‖⟪v₁ j, u⟫_𝕜‖ ^ 2) ≤ ∑' j, ‖⟪v₂ j, u⟫_𝕜‖ ^ 2) :
    optimalLowerBound 𝕜 v₁ ≤ optimalLowerBound 𝕜 v₂ := by
  rcases (Metric.sphere (0 : H) 1).eq_empty_or_nonempty with hemp | hne
  · simp [optimalLowerBound_def, hemp]
  · rw [optimalLowerBound_def]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩; exact (optimalLowerBound_le_tsum 𝕜 v₁ hu).trans (h u hu)

private lemma optimalUpperBound_le_of_forall {ι₁ ι₂ : Type*} (v₁ : ι₁ → H) {v₂ : ι₂ → H} {B : ℝ}
    (hv₂ : IsBesselFamily 𝕜 v₂ B)
    (h : ∀ u ∈ Metric.sphere (0 : H) 1, (∑' j, ‖⟪v₁ j, u⟫_𝕜‖ ^ 2) ≤ ∑' j, ‖⟪v₂ j, u⟫_𝕜‖ ^ 2) :
    optimalUpperBound 𝕜 v₁ ≤ optimalUpperBound 𝕜 v₂ := by
  rcases (Metric.sphere (0 : H) 1).eq_empty_or_nonempty with hemp | hne
  · simp [optimalUpperBound_def, hemp]
  · rw [optimalUpperBound_def]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩; exact (h u hu).trans (tsum_le_optimalUpperBound hv₂ hu)

private lemma tsum_subtype_le_of_subset {f : ι → ℝ} (hf_nonneg : ∀ i, 0 ≤ f i) (hf : Summable f)
    {S T : Set ι} (hST : S ⊆ T) : (∑' j : S, f j) ≤ ∑' j : T, f j := by
  rw [tsum_subtype S f, tsum_subtype T f]
  exact (hf.indicator S).tsum_le_tsum
    (fun i ↦ Set.indicator_le_indicator_of_subset hST hf_nonneg i) (hf.indicator T)

private lemma tsum_subtype_le_ambient {f : ι → ℝ} (hf_nonneg : ∀ i, 0 ≤ f i) (hf : Summable f)
    (S : Set ι) : (∑' j : S, f j) ≤ ∑' i : ι, f i := by
  classical rw [tsum_subtype S f]
  exact (hf.indicator S).tsum_le_tsum (fun i ↦ by by_cases hi : i ∈ S <;> simp [hi, hf_nonneg i])
    hf

/-- Restricting a `B`-Bessel family to any index subset `S : Set ι` yields a `B`-Bessel family. -/
theorem IsBesselFamily.subtype {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (S : Set ι) :
    IsBesselFamily 𝕜 (fun j : S ↦ v j) B :=
  isBesselFamily_iff.mpr ⟨hv.nonneg, fun x ↦
    ⟨(hv.summable x).comp_injective Subtype.val_injective,
      (tsum_subtype_le_ambient (fun _ ↦ sq_nonneg _) (hv.summable x) S).trans (hv.tsum_le x)⟩⟩

/-- Subset monotonicity of `optimalLowerBound` for any Bessel family and `S ⊆ T : Set ι`. -/
theorem IsBesselFamily.optimalLowerBound_subtype_mono {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {S T : Set ι} (hST : S ⊆ T) :
    optimalLowerBound 𝕜 (fun j : S ↦ v j) ≤ optimalLowerBound 𝕜 (fun j : T ↦ v j) :=
  optimalLowerBound_le_of_forall 𝕜 _ _ fun u _ ↦
    tsum_subtype_le_of_subset (fun _ ↦ sq_nonneg _) (hv.summable u) hST

/-- Subset monotonicity of `optimalUpperBound` for any Bessel family and `S ⊆ T : Set ι`. -/
theorem IsBesselFamily.optimalUpperBound_subtype_mono {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {S T : Set ι} (hST : S ⊆ T) :
    optimalUpperBound 𝕜 (fun j : S ↦ v j) ≤ optimalUpperBound 𝕜 (fun j : T ↦ v j) :=
  optimalUpperBound_le_of_forall _ (hv.subtype T) fun u _ ↦
    tsum_subtype_le_of_subset (fun _ ↦ sq_nonneg _) (hv.summable u) hST

/-- Every subfamily `S : Set ι` of a Bessel family has `optimalUpperBound` at most that of `v`. -/
theorem IsBesselFamily.optimalUpperBound_subtype_le {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (S : Set ι) :
    optimalUpperBound 𝕜 (fun j : S ↦ v j) ≤ optimalUpperBound 𝕜 v :=
  optimalUpperBound_le_of_forall _ hv fun u _ ↦
    tsum_subtype_le_ambient (fun _ ↦ sq_nonneg _) (hv.summable u) S

variable (𝕜) in
/-- Weighted union subfamily on `↥(S₀ ∪ S₁)` keeping `v j` unweighted for `j ∈ S₀` and scaling
`v j` by `(√(γ j) : 𝕜)` outside `S₀`. -/
def weightedUnionFamily (v : ι → H) (S₀ S₁ : Set ι) (γ : ι → ℝ) (j : ↥(S₀ ∪ S₁)) : H :=
  S₀.indicator v j + S₀ᶜ.indicator (fun i ↦ (√(γ i) : 𝕜) • v i) j

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.weightedUnionFamily`. -/
theorem weightedUnionFamily_def (v : ι → H) (S₀ S₁ : Set ι) (γ : ι → ℝ) :
    weightedUnionFamily 𝕜 v S₀ S₁ γ =
      fun j : ↥(S₀ ∪ S₁) ↦ S₀.indicator v j + S₀ᶜ.indicator (fun i ↦ (√(γ i) : 𝕜) • v i) j := by
  rfl

/-- Pointwise evaluation of `InnerProductSpace.weightedUnionFamily`. -/
@[simp, grind =] theorem weightedUnionFamily_apply (v : ι → H) (S₀ S₁ : Set ι) (γ : ι → ℝ)
    (j : ↥(S₀ ∪ S₁)) : weightedUnionFamily 𝕜 v S₀ S₁ γ j =
      S₀.indicator v j + S₀ᶜ.indicator (fun i ↦ (√(γ i) : 𝕜) • v i) j := by rfl

/-- Evaluation of `weightedUnionFamily` on an index belonging to `S₀`. -/
theorem weightedUnionFamily_of_mem_left (v : ι → H) {S₀ S₁ : Set ι} (γ : ι → ℝ)
    {j : ↥(S₀ ∪ S₁)} (hj : (j : ι) ∈ S₀) : weightedUnionFamily 𝕜 v S₀ S₁ γ j = v j := by simp [hj]

/-- Evaluation of `weightedUnionFamily` on an index belonging to `S₁` when `Disjoint S₀ S₁`. -/
theorem weightedUnionFamily_of_mem_right (v : ι → H) {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁)
    (γ : ι → ℝ) {j : ↥(S₀ ∪ S₁)} (hj : (j : ι) ∈ S₁) :
    weightedUnionFamily 𝕜 v S₀ S₁ γ j = (√(γ j) : 𝕜) • v j := by
  simp [hdisj.notMem_of_mem_right hj]

private lemma tsum_subtype_disjoint_union {f : ι → ℝ} (hf : Summable f) {S₀ S₁ : Set ι}
    (hdisj : Disjoint S₀ S₁) :
    (∑' j : ↥(S₀ ∪ S₁), f j) = (∑' j : S₀, f j) + ∑' j : S₁, f j := by
  rw [tsum_subtype (S₀ ∪ S₁) f, Set.indicator_union_of_disjoint hdisj f]
  dsimp only [Pi.add_apply]
  rw [(hf.indicator S₀).tsum_add (hf.indicator S₁), ← tsum_subtype S₀ f, ← tsum_subtype S₁ f]

/-- Analysis quadratic-form splitting for `weightedUnionFamily` when `0 ≤ γ ≤ 1` on `S₁`. -/
theorem IsBesselFamily.tsum_weightedUnionFamily {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁) {γ : ι → ℝ} (hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j)
    (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1) (x : H) :
    (∑' j : ↥(S₀ ∪ S₁), ‖⟪weightedUnionFamily 𝕜 v S₀ S₁ γ j, x⟫_𝕜‖ ^ 2) =
      (∑' j : S₀, ‖⟪v j, x⟫_𝕜‖ ^ 2) + ∑' j : S₁, γ j * ‖⟪v j, x⟫_𝕜‖ ^ 2 := by
  classical
  set f : ι → ℝ := fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2
  set g : ι → ℝ := fun i ↦ if i ∈ S₀ then f i else γ i * f i
  have hterm : ∀ j : ↥(S₀ ∪ S₁), ‖⟪weightedUnionFamily 𝕜 v S₀ S₁ γ j, x⟫_𝕜‖ ^ 2 = g j :=
    fun j ↦ by
      rcases j.property with hj₀ | hj₁
      · simp [g, f, hj₀]
      · rw [weightedUnionFamily_of_mem_right v hdisj γ hj₁]
        simp [g, hdisj.notMem_of_mem_right hj₁, inner_smul_left, norm_mul, mul_pow,
          Real.sq_sqrt (hγ₀ j hj₁), f]
  simp_rw [hterm]
  have hind : (S₀ ∪ S₁).indicator g = S₀.indicator f + S₁.indicator (fun i ↦ γ i * f i) := by
    ext i; rw [Set.indicator_union_of_disjoint hdisj g, Pi.add_apply]; dsimp only
    by_cases hi₀ : i ∈ S₀
    · simp [g, hi₀, hdisj.notMem_of_mem_left hi₀]
    · by_cases hi₁ : i ∈ S₁ <;> simp [g, hi₀, hi₁]
  have hsum_S1 : Summable (S₁.indicator fun i ↦ γ i * f i) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hv.summable x)
    · by_cases hi : i ∈ S₁
      · rw [Set.indicator_of_mem hi]; exact mul_nonneg (hγ₀ i hi) (sq_nonneg _)
      · simp [hi]
    · by_cases hi : i ∈ S₁
      · rw [Set.indicator_of_mem hi]; exact mul_le_of_le_one_left (sq_nonneg _) (hγ₁ i hi)
      · simp [hi, f]
  rw [tsum_subtype (S₀ ∪ S₁) g, hind]; dsimp only [Pi.add_apply]
  rw [((hv.summable x).indicator S₀).tsum_add hsum_S1, ← tsum_subtype S₀ f,
    ← tsum_subtype S₁ (fun i ↦ γ i * f i)]

private lemma summable_weighted_subtype {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    {S₁ : Set ι} {γ : ι → ℝ} (hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j) (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1) (x : H) :
    Summable (fun j : S₁ ↦ γ j * ‖⟪v j, x⟫_𝕜‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hγ₀ (j : ι) j.property) (sq_nonneg _))
    (fun j ↦ mul_le_of_le_one_left (sq_nonneg _) (hγ₁ (j : ι) j.property))
        ((hv.subtype S₁).summable x)

private lemma tsum_weightedUnionFamily_le_union {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁) {γ : ι → ℝ} (hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j)
    (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1) (x : H) :
    (∑' j : ↥(S₀ ∪ S₁), ‖⟪weightedUnionFamily 𝕜 v S₀ S₁ γ j, x⟫_𝕜‖ ^ 2) ≤
      ∑' j : ↥(S₀ ∪ S₁), ‖⟪v j, x⟫_𝕜‖ ^ 2 := by
  rw [hv.tsum_weightedUnionFamily hdisj hγ₀ hγ₁ x,
    tsum_subtype_disjoint_union (hv.summable x) hdisj]
  linarith [(summable_weighted_subtype hv hγ₀ hγ₁ x).tsum_le_tsum
    (fun (j : S₁) ↦ mul_le_of_le_one_left (sq_nonneg _) (hγ₁ (j : ι) j.property))
    ((hv.subtype S₁).summable x)]

/-- For `0 ≤ γ ≤ 1` on `S₁` and `Disjoint S₀ S₁`, `weightedUnionFamily 𝕜 v S₀ S₁ γ` is a
`B`-Bessel family whenever `v` is. -/
theorem IsBesselFamily.isBesselFamily_weightedUnionFamily {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁) {γ : ι → ℝ}
    (hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j) (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1) :
    IsBesselFamily 𝕜 (weightedUnionFamily 𝕜 v S₀ S₁ γ) B := by
  refine isBesselFamily_iff.mpr ⟨hv.nonneg, fun x ↦ ⟨?_, ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      ((hv.subtype (S₀ ∪ S₁)).summable x)
    rcases j.property with hj₀ | hj₁
    · simp [hj₀]
    · rw [weightedUnionFamily_of_mem_right v hdisj γ hj₁]
      simp only [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow,
        sq_abs, Real.sq_sqrt (hγ₀ (j : ι) hj₁)]
      exact mul_le_of_le_one_left (sq_nonneg _) (hγ₁ (j : ι) hj₁)
  · exact (tsum_weightedUnionFamily_le_union hv hdisj hγ₀ hγ₁ x).trans
      ((hv.subtype (S₀ ∪ S₁)).tsum_le x)

/-- Upper-bound domination `optimalUpperBound 𝕜 w ≤ optimalUpperBound 𝕜 (v|_{S₀ ∪ S₁})`. -/
theorem IsBesselFamily.optimalUpperBound_weightedUnionFamily_le {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁) {γ : ι → ℝ}
    (hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j) (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1) :
    optimalUpperBound 𝕜 (weightedUnionFamily 𝕜 v S₀ S₁ γ) ≤
      optimalUpperBound 𝕜 (fun j : ↥(S₀ ∪ S₁) ↦ v j) :=
  optimalUpperBound_le_of_forall _ (hv.subtype (S₀ ∪ S₁)) fun u _ ↦
    tsum_weightedUnionFamily_le_union hv hdisj hγ₀ hγ₁ u

/-- Upper-bound domination `optimalUpperBound 𝕜 w ≤ optimalUpperBound 𝕜 v`. -/
theorem IsBesselFamily.optimalUpperBound_weightedUnionFamily_le_ambient {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁) {γ : ι → ℝ}
    (hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j) (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1) :
    optimalUpperBound 𝕜 (weightedUnionFamily 𝕜 v S₀ S₁ γ) ≤ optimalUpperBound 𝕜 v :=
  (hv.optimalUpperBound_weightedUnionFamily_le hdisj hγ₀ hγ₁).trans
    (hv.optimalUpperBound_subtype_le (S₀ ∪ S₁))

/-- Lower-bound domination `optimalLowerBound 𝕜 w ≤ optimalLowerBound 𝕜 (v|_{S₀ ∪ S₁})`. -/
theorem IsBesselFamily.optimalLowerBound_weightedUnionFamily_le {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁) {γ : ι → ℝ}
    (hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j) (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1) :
    optimalLowerBound 𝕜 (weightedUnionFamily 𝕜 v S₀ S₁ γ) ≤
      optimalLowerBound 𝕜 (fun j : ↥(S₀ ∪ S₁) ↦ v j) :=
  optimalLowerBound_le_of_forall 𝕜 _ _ fun u _ ↦
    tsum_weightedUnionFamily_le_union hv hdisj hγ₀ hγ₁ u

/-- Strict lower-bound improvement for a finite weighted batch `S₁` with `0 < γ ≤ 1` on `S₁`. -/
theorem IsBesselFamily.optimalLowerBound_lt_weightedUnionFamily {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁) (hfin : S₁.Finite)
    {γ : ι → ℝ} (hγ_pos : ∀ j ∈ S₁, 0 < γ j) (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1)
    (hlt : optimalLowerBound 𝕜 (fun j : S₀ ↦ v j) <
      optimalLowerBound 𝕜 (fun j : ↥(S₀ ∪ S₁) ↦ v j)) :
    optimalLowerBound 𝕜 (fun j : S₀ ↦ v j) <
      optimalLowerBound 𝕜 (weightedUnionFamily 𝕜 v S₀ S₁ γ) := by
  have hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j := fun j hj ↦ (hγ_pos j hj).le
  have hne_sphere : (Metric.sphere (0 : H) 1).Nonempty := by
    rcases (Metric.sphere (0 : H) 1).eq_empty_or_nonempty with hemp | hne
    · exfalso; simp [optimalLowerBound_def, hemp] at hlt
    · exact hne
  have hne_S1 : S₁.Nonempty := by
    rcases S₁.eq_empty_or_nonempty with rfl | hne
    · rw [Set.union_empty] at hlt; exact (lt_irrefl _ hlt).elim
    · exact hne
  have hfin_ne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne_S1
  set γ_min : ℝ := hfin.toFinset.inf' hfin_ne γ
  have hγ_min_pos : 0 < γ_min :=
    (Finset.lt_inf'_iff _).mpr fun j hj ↦ hγ_pos j (hfin.mem_toFinset.mp hj)
  obtain ⟨j₁, hj₁⟩ := hne_S1
  have hγ_min_le : γ_min ≤ 1 := (Finset.inf'_le _ (hfin.mem_toFinset.mpr hj₁)).trans (hγ₁ j₁ hj₁)
  set A₀ := optimalLowerBound 𝕜 (fun j : S₀ ↦ v j)
  set A₁ := optimalLowerBound 𝕜 (fun j : ↥(S₀ ∪ S₁) ↦ v j)
  have hconv : (1 - γ_min) * A₀ + γ_min * A₁ ≤
      optimalLowerBound 𝕜 (weightedUnionFamily 𝕜 v S₀ S₁ γ) := by
    rw [optimalLowerBound_def]; refine le_csInf (hne_sphere.image _) ?_
    rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [hv.tsum_weightedUnionFamily hdisj hγ₀ hγ₁ u]
    have hS1_ge : γ_min * (∑' j : S₁, ‖⟪v j, u⟫_𝕜‖ ^ 2) ≤ ∑' j : S₁, γ j * ‖⟪v j, u⟫_𝕜‖ ^ 2 := by
      rw [← tsum_mul_left]
      exact (((hv.subtype S₁).summable u).mul_left γ_min).tsum_le_tsum
        (fun j ↦ mul_le_mul_of_nonneg_right (Finset.inf'_le _ (hfin.mem_toFinset.mpr j.property))
          (sq_nonneg _)) (summable_weighted_subtype hv hγ₀ hγ₁ u)
    have hQ0 : A₀ ≤ ∑' j : S₀, ‖⟪v j, u⟫_𝕜‖ ^ 2 := optimalLowerBound_le_tsum 𝕜 _ hu
    have hQ01 : A₁ ≤ (∑' j : S₀, ‖⟪v j, u⟫_𝕜‖ ^ 2) + ∑' j : S₁, ‖⟪v j, u⟫_𝕜‖ ^ 2 :=
      (optimalLowerBound_le_tsum 𝕜 _ hu).trans_eq
        (tsum_subtype_disjoint_union (hv.summable u) hdisj)
    nlinarith
  nlinarith

/-- Strict separation `optimalLowerBound 𝕜 w < optimalUpperBound 𝕜 v` whenever `S₁` contains a
nonzero vector `v j₀` with strict weight `γ j₀ < 1`. -/
theorem IsBesselFamily.optimalLowerBound_weightedUnionFamily_lt_optimalUpperBound {v : ι → H}
    {B : ℝ} (hv : IsBesselFamily 𝕜 v B) {S₀ S₁ : Set ι} (hdisj : Disjoint S₀ S₁) {γ : ι → ℝ}
    (hγ₀ : ∀ j ∈ S₁, 0 ≤ γ j) (hγ₁ : ∀ j ∈ S₁, γ j ≤ 1)
    (hstrict : ∃ j₀ ∈ S₁, γ j₀ < 1 ∧ v j₀ ≠ 0) :
    optimalLowerBound 𝕜 (weightedUnionFamily 𝕜 v S₀ S₁ γ) < optimalUpperBound 𝕜 v := by
  obtain ⟨j₀, hj₀, hγ_lt, hv_ne⟩ := hstrict
  set u₀ : H := ((‖v j₀‖ : 𝕜)⁻¹) • v j₀
  have hu₀ : u₀ ∈ Metric.sphere (0 : H) 1 := unitNormalize_mem_sphere 𝕜 hv_ne
  have hlow := optimalLowerBound_le_tsum 𝕜 (weightedUnionFamily 𝕜 v S₀ S₁ γ) hu₀
  have hupp := tsum_le_optimalUpperBound hv hu₀
  have hf_j0 : 0 < ‖⟪v j₀, u₀⟫_𝕜‖ ^ 2 := by
    have hnorm_pos : 0 < ‖v j₀‖ := norm_pos_iff.mpr hv_ne
    have hinner : ‖⟪v j₀, u₀⟫_𝕜‖ = ‖v j₀‖ := by
      simp only [u₀, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_norm, ← RCLike.ofReal_pow, abs_of_nonneg (sq_nonneg ‖v j₀‖)]
      field_simp [hnorm_pos.ne']
    exact hinner ▸ sq_pos_of_pos hnorm_pos
  have hsum_diff : Summable (fun j : S₁ ↦ (1 - γ j) * ‖⟪v j, u₀⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sub_nonneg.mpr (hγ₁ (j : ι) j.property))
        (sq_nonneg _))
      (fun j ↦ mul_le_of_le_one_left (sq_nonneg _) (by linarith [hγ₀ (j : ι) j.property]))
      ((hv.subtype S₁).summable u₀)
  have hdiff_pos : 0 < ∑' j : S₁, (1 - γ j) * ‖⟪v j, u₀⟫_𝕜‖ ^ 2 :=
    (mul_pos (sub_pos.mpr hγ_lt) hf_j0).trans_le (hsum_diff.le_tsum (⟨j₀, hj₀⟩ : S₁) fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hγ₁ (j : ι) j.property)) (sq_nonneg _))
  have hsplit_S1 : (∑' j : S₁, ‖⟪v j, u₀⟫_𝕜‖ ^ 2) =
      (∑' j : S₁, γ j * ‖⟪v j, u₀⟫_𝕜‖ ^ 2) + ∑' j : S₁, (1 - γ j) * ‖⟪v j, u₀⟫_𝕜‖ ^ 2 := by
    rw [← (summable_weighted_subtype hv hγ₀ hγ₁ u₀).tsum_add hsum_diff]; congr 1 with j; ring
  linarith [tsum_subtype_le_ambient (fun _ ↦ sq_nonneg _) (hv.summable u₀) (S₀ ∪ S₁),
    hv.tsum_weightedUnionFamily hdisj hγ₀ hγ₁ u₀,
    tsum_subtype_disjoint_union (hv.summable u₀) hdisj]

end OptimalBounds

/-! ### Christensen Quadratic Perturbation Stability for Hilbert Frames -/

section Perturbation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Quantitative Christensen quadratic perturbation theorem: if `v : ι → H` is an `(A, B)`-Hilbert
frame and `∑' i, ‖v i - w i‖ ^ 2 ≤ R` with `Summable (fun i ↦ ‖v i - w i‖ ^ 2)` and `0 ≤ R < A`,
then `w` is a `((√A - √R) ^ 2, (√B + √R) ^ 2)`-Hilbert frame. -/
theorem IsHilbertFrame.perturbation {v w : ι → H} {A B R : ℝ} (hf : IsHilbertFrame 𝕜 v A B)
    (hsum : Summable (fun i : ι ↦ ‖v i - w i‖ ^ 2)) (hR0 : 0 ≤ R) (hRA : R < A)
    (hle : (∑' i : ι, ‖v i - w i‖ ^ 2) ≤ R) :
    IsHilbertFrame 𝕜 w ((√A - √R) ^ 2) ((√B + √R) ^ 2) := by
  obtain ⟨hA, hAB, hbounds⟩ := isHilbertFrame_iff.mp hf
  have hsub_pos : 0 < √A - √R := sub_pos.mpr (Real.sqrt_lt_sqrt hR0 hRA)
  have hAB_sqrt : √A ≤ √B := Real.sqrt_le_sqrt hAB
  have hd : IsBesselFamily 𝕜 (fun i ↦ v i - w i) R := by
    refine isBesselFamily_iff.mpr ⟨hR0, fun x ↦ ?_⟩
    have hle_term : ∀ i, ‖⟪v i - w i, x⟫_𝕜‖ ^ 2 ≤ ‖v i - w i‖ ^ 2 * ‖x‖ ^ 2 := fun i ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (v i - w i) x) 2).trans_eq
        (mul_pow _ _ _)
    have hs : Summable (fun i ↦ ‖⟪v i - w i, x⟫_𝕜‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_term (hsum.mul_right (‖x‖ ^ 2))
    exact ⟨hs, (hs.tsum_le_tsum hle_term (hsum.mul_right (‖x‖ ^ 2))).trans
      (tsum_mul_right.trans_le (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)))⟩
  refine isHilbertFrame_iff.mpr ⟨sq_pos_of_pos hsub_pos,
    pow_le_pow_left₀ hsub_pos.le (by linarith [Real.sqrt_nonneg R]) 2, fun x ↦ ?_⟩
  set a : lp (fun _ : ι ↦ 𝕜) 2 := hf.isBesselFamily.analysisCLM x
  set d : lp (fun _ : ι ↦ 𝕜) 2 := hd.analysisCLM x
  set b : lp (fun _ : ι ↦ 𝕜) 2 := a - d
  have hb_apply : ∀ i : ι, (b : ι → 𝕜) i = ⟪w i, x⟫_𝕜 := fun i ↦ by
    change (a : ι → 𝕜) i - (d : ι → 𝕜) i = ⟪w i, x⟫_𝕜
    rw [hf.isBesselFamily.analysisCLM_apply, hd.analysisCLM_apply, inner_sub_left, sub_sub_cancel]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hb_sum : Summable (fun i ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) := by
    have h := (lp.memℓp b).summable (by rw [h2]; positivity)
    rw [h2] at h; simpa [Real.rpow_two, hb_apply] using h
  have hb_tsum : ‖b‖ ^ 2 = ∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) b
    rw [h2] at h; simpa [Real.rpow_two, hb_apply] using h
  have hd_hi : ‖d‖ ≤ √R * ‖x‖ := (hd.analysisCLM.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hd.norm_analysisCLM_le (norm_nonneg x))
  have ha_hi : ‖a‖ ≤ √B * ‖x‖ := (hf.isBesselFamily.analysisCLM.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hf.isBesselFamily.norm_analysisCLM_le (norm_nonneg x))
  have ha_lo : √A * ‖x‖ ≤ ‖a‖ := le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt hA.le, hf.isBesselFamily.norm_analysisCLM_apply_sq]
    exact (hbounds x).2.1) (norm_nonneg a)
  have htri_lo : ‖a‖ ≤ ‖b‖ + ‖d‖ := by simpa [b] using norm_add_le (a - d) d
  have htri_hi : ‖b‖ ≤ ‖a‖ + ‖d‖ := norm_sub_le a d
  refine ⟨hb_sum, ?_, ?_⟩
  · rw [← hb_tsum]
    exact (by ring : (√A - √R) ^ 2 * ‖x‖ ^ 2 = ((√A - √R) * ‖x‖) ^ 2).trans_le
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  · rw [← hb_tsum]
    exact (pow_le_pow_left₀ (norm_nonneg b) (by linarith : ‖b‖ ≤ (√B + √R) * ‖x‖) 2).trans_eq
      (by ring)

/-- Openness of Hilbert frames under quadratic perturbations: for every `(A, B)`-Hilbert frame
`v : ι → H`, there exists `ε > 0` such that every `w : ι → H` with
`Summable (fun i ↦ ‖v i - w i‖ ^ 2)` and `(∑' i, ‖v i - w i‖ ^ 2) < ε` is an `(A', B')`-Hilbert
frame for some `A', B'`. -/
theorem IsHilbertFrame.exists_perturbation {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    ∃ ε > 0, ∀ w : ι → H, Summable (fun i ↦ ‖v i - w i‖ ^ 2) →
      (∑' i, ‖v i - w i‖ ^ 2) < ε → ∃ A' B', IsHilbertFrame 𝕜 w A' B' :=
  ⟨A, (isHilbertFrame_iff.mp hf).1, fun _ hsum hlt ↦
    ⟨_, _, hf.perturbation hsum (tsum_nonneg fun _ ↦ sq_nonneg _) hlt le_rfl⟩⟩

end Perturbation
end InnerProductSpace

/-! ### Christensen Quadratic Perturbation Stability for Finite Frames -/

namespace FiniteFrame
section Perturbation
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Quantitative Christensen quadratic perturbation theorem: if `Φ : ι → E` has frame bounds
`(A, B)` and `∑ i, ‖Φ i - Ψ i‖ ^ 2 ≤ R` with `0 ≤ R < A`, then `Ψ` has frame bounds
`((√A - √R) ^ 2, (√B + √R) ^ 2)`. -/
theorem HasBounds.perturbation {A B R : ℝ} {Φ Ψ : ι → E} (hΦ : HasBounds 𝕜 A B Φ)
    (hR₀ : 0 ≤ R) (hRA : R < A) (hΨ : ∑ i, ‖Φ i - Ψ i‖ ^ 2 ≤ R) :
    HasBounds 𝕜 ((√A - √R) ^ 2) ((√B + √R) ^ 2) Ψ :=
  hasBounds_iff_isHilbertFrame.mpr ((hasBounds_iff_isHilbertFrame.mp hΦ).perturbation
    Summable.of_finite hR₀ hRA (by rwa [tsum_fintype]))

/-- Openness of finite frames under quadratic perturbations: for every finite frame `Φ : ι → E`,
there exists `ε > 0` such that every `Ψ : ι → E` with `∑ i, ‖Φ i - Ψ i‖ ^ 2 < ε` is a frame. -/
theorem exists_perturbation_isFrame {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    ∃ ε > 0, ∀ Ψ : ι → E, ∑ i, ‖Φ i - Ψ i‖ ^ 2 < ε → IsFrame 𝕜 Ψ := by
  rcases isFrame_iff.mp hΦ with ⟨A, B, hAB⟩
  exact ⟨A, hAB.pos_lower, fun Ψ hΨ ↦
    (hAB.perturbation (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hΨ le_rfl).isFrame⟩

end Perturbation
end FiniteFrame
