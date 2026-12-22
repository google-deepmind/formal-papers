/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.AdditiveCocycle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import TauCeti.Topology.Algebra.Projectivization.Action

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Group.Convolution.UCB

/-!
# Projective Norm Cocycles, Subspace Nullity, and Haar Support Squares

Reusable infrastructure for the Euclidean projective norm cocycle on
`GL (Fin d) ℝ × ℙ ℝ (Fin d → ℝ)`, proper-subspace nullity of stationary projective probability
measures, and Steinhaus-type open interiors for support squares of Borel probability measures on
`GL (Fin d) ℝ` absolutely continuous with respect to Lebesgue measure on
`Matrix (Fin d) (Fin d) ℝ`, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.matrixBidirNorm`: bidirectional Euclidean operator norm
  `max ‖W‖₂ ‖W⁻¹‖₂` on `GL (Fin d) ℝ`, satisfying `1 ≤ matrixBidirNorm W` for `d ≥ 1`.
* `ProbabilityTheory.projectiveNormCocycle`,
  `ProbabilityTheory.isAdditiveCocycle_projectiveNormCocycle`,
  `ProbabilityTheory.cocycleSupNorm_projectiveNormCocycle_le`,
  `ProbabilityTheory.integrable_cocycleSupNorm_projectiveNormCocycle`: logarithmic Euclidean
  Rayleigh cocycle `(W, [v]) ↦ log (‖W v‖₂ / ‖v‖₂)`, its continuous additive cocycle structure,
  and uniform supremum-norm and `L¹` bounds.
* `ProbabilityTheory.hasUniqueActionStationaryProb_projective_fin_one`,
  `ProbabilityTheory.measure_projectiveSubspace_eq_zero_of_absolutelyContinuous`: unique
  stationarity in dimension one and nullity of every proper projective subspace under any
  stationary measure of an absolutely continuous law on `GL (Fin d) ℝ`.
* `ProbabilityTheory.exists_open_nonempty_subset_of_closed_ae_mul`: nonempty open subset inside
  any closed subset of `GL (Fin d) ℝ` containing `(μ ⊗ μ)`-almost every product `q.1 * q.2` for
  an absolutely continuous probability law `μ`.

## References

* Constantin Kogler, Tassilo Schwarz, Samuel Kittle, *Optimal Initialization in Depth: Lyapunov
  Initialization and Limit Theorems for Deep Leaky ReLU Networks*, arXiv:2602.10949 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology LinearAlgebra.Projectivization
  Matrix MatrixGroups Pointwise

namespace ProbabilityTheory

/-! ### 1. Bidirectional Euclidean Operator Norm and Projective Norm Cocycle -/

section MatrixBidirNormAndProjectiveCocycle

/-- **Bidirectional Euclidean operator norm** of an invertible matrix `W ∈ GL (Fin d) ℝ`, defined
as `max ‖W‖₂ ‖W⁻¹‖₂` with respect to the Euclidean operator norm on
`EuclideanSpace ℝ (Fin d)`. -/
def matrixBidirNorm {d : ℕ} (W : Matrix.GeneralLinearGroup (Fin d) ℝ) : ℝ :=
  max ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (W : Matrix (Fin d) (Fin d) ℝ)‖
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      ((W⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖

theorem matrixBidirNorm_def {d : ℕ} (W : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    matrixBidirNorm W =
      max ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (W : Matrix (Fin d) (Fin d) ℝ)‖
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((W⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ := by
  rfl

@[simp, grind =]
theorem matrixBidirNorm_inv {d : ℕ} (W : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    matrixBidirNorm W⁻¹ = matrixBidirNorm W := by
  rw [matrixBidirNorm_def, matrixBidirNorm_def, inv_inv, max_comm]

/-- For `d ≥ 1`, `1 ≤ matrixBidirNorm W` for every `W ∈ GL (Fin d) ℝ`. -/
theorem one_le_matrixBidirNorm {d : ℕ} [NeZero d] (W : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    1 ≤ matrixBidirNorm W := by
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single (0 : Fin d) (1 : ℝ))
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
  let Tinv := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
    ((W⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
  have hcomp : T.comp Tinv = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (W : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((W⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hprod : 1 ≤ ‖T‖ * ‖Tinv‖ := by
    calc (1 : ℝ) = ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) e₀‖ := by simp [he₀]
      _ = ‖(T.comp Tinv) e₀‖ := by rw [hcomp]
      _ ≤ ‖T.comp Tinv‖ * ‖e₀‖ := (T.comp Tinv).le_opNorm e₀
      _ ≤ ‖T‖ * ‖Tinv‖ := by rw [he₀, mul_one]; exact T.opNorm_comp_le Tinv
  have hnn : 0 ≤ matrixBidirNorm W := le_trans (norm_nonneg _) (le_max_left _ _)
  have hsq : 1 ≤ matrixBidirNorm W * matrixBidirNorm W :=
    hprod.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hnn)
  nlinarith

/-- For `d ≥ 1`, `0 < matrixBidirNorm W` for every `W ∈ GL (Fin d) ℝ`. -/
theorem matrixBidirNorm_pos {d : ℕ} [NeZero d] (W : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    0 < matrixBidirNorm W :=
  lt_of_lt_of_le zero_lt_one (one_le_matrixBidirNorm W)

@[simp, grind =]
theorem matrixBidirNorm_one {d : ℕ} [NeZero d] :
    matrixBidirNorm (1 : Matrix.GeneralLinearGroup (Fin d) ℝ) = 1 := by
  have hid :
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
    rw [map_one]; exact ContinuousLinearMap.norm_id
  rw [matrixBidirNorm_def, inv_one, Units.val_one, hid, max_self]

/-- Submultiplicativity of `matrixBidirNorm` on `GL (Fin d) ℝ`. -/
theorem matrixBidirNorm_mul_le {d : ℕ} (W₁ W₂ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    matrixBidirNorm (W₁ * W₂) ≤ matrixBidirNorm W₁ * matrixBidirNorm W₂ := by
  have hnn₁ : 0 ≤ matrixBidirNorm W₁ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hnn₂ : 0 ≤ matrixBidirNorm W₂ := le_trans (norm_nonneg _) (le_max_left _ _)
  refine max_le ?_ ?_
  · rw [Units.val_mul, map_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) hnn₁)
  · rw [mul_inv_rev, Units.val_mul, map_mul]
    exact (norm_mul_le _ _).trans <|
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) hnn₂).trans_eq
        (mul_comm _ _)

/-- `matrixBidirNorm` is continuous on `GL (Fin d) ℝ`. -/
theorem continuous_matrixBidirNorm {d : ℕ} : Continuous (matrixBidirNorm (d := d)) := by
  have hclm : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖) := by
    open scoped Matrix.Norms.L2Operator in exact continuous_norm
  exact (hclm.comp Units.continuous_val).max
    (hclm.comp (Units.continuous_val.comp continuous_inv))

/-- `matrixBidirNorm` is Borel measurable on `GL (Fin d) ℝ`. -/
theorem measurable_matrixBidirNorm {d : ℕ} : Measurable (matrixBidirNorm (d := d)) :=
  continuous_matrixBidirNorm.measurable

/-- **Projective Euclidean norm cocycle** on `GL (Fin d) ℝ × ℙ ℝ (Fin d → ℝ)`, sending `(W, p)`
to `log (‖W *ᵥ p.rep‖₂ / ‖p.rep‖₂)` using the Euclidean `L²` norm on `Fin d → ℝ`. -/
def projectiveNormCocycle (d : ℕ) (W : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (p : ℙ ℝ (Fin d → ℝ)) : ℝ :=
  Real.log (‖WithLp.toLp 2 ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ p.rep)‖ / ‖WithLp.toLp 2 p.rep‖)

theorem projectiveNormCocycle_def (d : ℕ) :
    projectiveNormCocycle d =
      fun (W : Matrix.GeneralLinearGroup (Fin d) ℝ) (p : ℙ ℝ (Fin d → ℝ)) ↦
        Real.log (‖WithLp.toLp 2 ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ p.rep)‖ /
          ‖WithLp.toLp 2 p.rep‖) := by
  rfl

theorem projectiveNormCocycle_apply (d : ℕ) (W : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (p : ℙ ℝ (Fin d → ℝ)) :
    projectiveNormCocycle d W p =
      Real.log (‖WithLp.toLp 2 ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ p.rep)‖ /
        ‖WithLp.toLp 2 p.rep‖) := by
  rfl

private lemma gl_mulVec_ne_zero {d : ℕ} (W : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    (W : Matrix (Fin d) (Fin d) ℝ) *ᵥ v ≠ 0 := by
  intro h0; apply hv
  calc v = ((↑(W⁻¹) : Matrix (Fin d) (Fin d) ℝ) * (W : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

/-- Evaluation of `projectiveNormCocycle` on a homogeneous representative `mk ℝ v hv` is
independent of the nonzero scalar multiple chosen. -/
@[simp, grind =]
theorem projectiveNormCocycle_mk (d : ℕ) (W : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    projectiveNormCocycle d W (Projectivization.mk ℝ v hv) =
      Real.log (‖WithLp.toLp 2 ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ v)‖ /
        ‖WithLp.toLp 2 v‖) := by
  rw [projectiveNormCocycle_apply]
  let r := (Projectivization.mk ℝ v hv).rep
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff ℝ v r hv
      (Projectivization.rep_ne_zero _)).mp (Projectivization.mk_rep _).symm
  have hc0 : |(c : ℝ)| ≠ 0 := abs_ne_zero.mpr c.ne_zero
  change Real.log (‖WithLp.toLp 2 ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ r)‖ /
    ‖WithLp.toLp 2 r‖) = _
  rw [← hc, Units.smul_def, Matrix.mulVec_smul]
  have h1 : ‖WithLp.toLp 2 ((c : ℝ) • ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ r))‖ =
      |(c : ℝ)| * ‖WithLp.toLp 2 ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ r)‖ := by
    change ‖(c : ℝ) • WithLp.toLp 2 ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ r)‖ = _
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖WithLp.toLp 2 ((c : ℝ) • r)‖ = |(c : ℝ)| * ‖WithLp.toLp 2 r‖ := by
    change ‖(c : ℝ) • WithLp.toLp 2 r‖ = _
    rw [norm_smul, Real.norm_eq_abs]
  rw [h1, h2, mul_div_mul_left _ _ hc0]

@[simp, grind =]
theorem projectiveNormCocycle_one (d : ℕ) (p : ℙ ℝ (Fin d → ℝ)) :
    projectiveNormCocycle d 1 p = 0 := by
  have hv : ‖WithLp.toLp 2 p.rep‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr p.rep_ne_zero)
  rw [projectiveNormCocycle_apply, Units.val_one, Matrix.one_mulVec, div_self hv, Real.log_one]

/-- Additive cocycle identity for `projectiveNormCocycle`. -/
theorem projectiveNormCocycle_mul (d : ℕ) (W₁ W₂ : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (p : ℙ ℝ (Fin d → ℝ)) :
    projectiveNormCocycle d (W₁ * W₂) p =
      projectiveNormCocycle d W₁ (W₂ • p) + projectiveNormCocycle d W₂ p := by
  have hsmul : W₂ • p = Projectivization.mk ℝ ((W₂ : Matrix (Fin d) (Fin d) ℝ) *ᵥ p.rep)
      (gl_mulVec_ne_zero W₂ p.rep_ne_zero) := by
    conv_lhs => rw [← Projectivization.mk_rep p, Projectivization.smul_mk]
    rfl
  rw [hsmul, projectiveNormCocycle_mk, projectiveNormCocycle_apply, projectiveNormCocycle_apply,
    Units.val_mul, ← Matrix.mulVec_mulVec]
  have hn0 : ‖WithLp.toLp 2 p.rep‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr p.rep_ne_zero)
  have hn1 : ‖WithLp.toLp 2 ((W₂ : Matrix (Fin d) (Fin d) ℝ) *ᵥ p.rep)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr (gl_mulVec_ne_zero W₂ p.rep_ne_zero))
  have hn2 : ‖WithLp.toLp 2
      ((W₁ : Matrix (Fin d) (Fin d) ℝ) *ᵥ ((W₂ : Matrix (Fin d) (Fin d) ℝ) *ᵥ p.rep))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr
      (gl_mulVec_ne_zero W₁ (gl_mulVec_ne_zero W₂ p.rep_ne_zero)))
  rw [← Real.log_mul (div_ne_zero hn2 hn1) (div_ne_zero hn1 hn0), div_mul_div_cancel₀ hn1]

/-- `projectiveNormCocycle d` is a continuous additive cocycle on
`GL (Fin d) ℝ × ℙ ℝ (Fin d → ℝ)`. -/
theorem isAdditiveCocycle_projectiveNormCocycle (d : ℕ) :
    IsAdditiveCocycle (projectiveNormCocycle d) where
  continuous_uncurry := by
    rw [(IsOpenQuotientMap.id.prodMap
      Projectivization.isOpenQuotientMap_mk').isQuotientMap.continuous_iff]
    have heq : Function.uncurry (projectiveNormCocycle d) ∘
        Prod.map id (Projectivization.mk' ℝ) =
        fun q : Matrix.GeneralLinearGroup (Fin d) ℝ × {v : Fin d → ℝ // v ≠ 0} ↦
          Real.log (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (q.1 : Matrix (Fin d) (Fin d) ℝ) (WithLp.toLp 2 q.2.val)‖ /
            ‖WithLp.toLp 2 q.2.val‖) := by
      ext ⟨W, v, hv⟩
      change projectiveNormCocycle d W (Projectivization.mk ℝ v hv) = _
      rw [projectiveNormCocycle_mk, Matrix.toEuclideanCLM_toLp]
    rw [heq]
    have hv_cont : Continuous
        (fun q : Matrix.GeneralLinearGroup (Fin d) ℝ × {v : Fin d → ℝ // v ≠ 0} ↦
          WithLp.toLp 2 q.2.val) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
        (continuous_subtypeVal.comp continuous_snd)
    have hnum_cont := (Matrix.continuous_uncurry_toEuclideanCLM.comp
      ((Units.continuous_val.comp continuous_fst).prodMk hv_cont)).norm
    have hden_ne : ∀ q : Matrix.GeneralLinearGroup (Fin d) ℝ × {v : Fin d → ℝ // v ≠ 0},
        ‖WithLp.toLp 2 q.2.val‖ ≠ 0 :=
      fun q ↦ norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr q.2.property)
    refine Continuous.log (hnum_cont.div hv_cont.norm hden_ne) fun q ↦ div_ne_zero ?_ (hden_ne q)
    rw [Matrix.toEuclideanCLM_toLp]
    exact norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr
        (gl_mulVec_ne_zero q.1 q.2.property))
  map_mul := projectiveNormCocycle_mul d

/-- Pointwise bound `|projectiveNormCocycle d W p| ≤ Real.log (matrixBidirNorm W)`. -/
theorem abs_projectiveNormCocycle_le {d : ℕ}
    (W : Matrix.GeneralLinearGroup (Fin d) ℝ) (p : ℙ ℝ (Fin d → ℝ)) :
    |projectiveNormCocycle d W p| ≤ Real.log (matrixBidirNorm W) := by
  have hupper (M : Matrix.GeneralLinearGroup (Fin d) ℝ) (q : ℙ ℝ (Fin d → ℝ)) :
      projectiveNormCocycle d M q ≤ Real.log (matrixBidirNorm M) := by
    rw [projectiveNormCocycle_apply]
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 q.rep
    let y : EuclideanSpace ℝ (Fin d) :=
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M : Matrix (Fin d) (Fin d) ℝ) x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr q.rep_ne_zero)
    have hy_pos : 0 < ‖y‖ := by
      change 0 < ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (M : Matrix (Fin d) (Fin d) ℝ) (WithLp.toLp 2 q.rep)‖
      rw [Matrix.toEuclideanCLM_toLp]
      exact norm_pos_iff.mpr
        ((WithLp.toLp_eq_zero 2).not.mpr (gl_mulVec_ne_zero M q.rep_ne_zero))
    have hdiv_le : ‖y‖ / ‖x‖ ≤ matrixBidirNorm M := by
      rw [div_le_iff₀ hx_pos]
      exact ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (M : Matrix (Fin d) (Fin d) ℝ)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le)
    exact Real.log_le_log (div_pos hy_pos hx_pos) hdiv_le
  rw [abs_le]
  refine ⟨?_, hupper W p⟩
  have hinv : projectiveNormCocycle d W⁻¹ (W • p) + projectiveNormCocycle d W p = 0 := by
    rw [← projectiveNormCocycle_mul, inv_mul_cancel, projectiveNormCocycle_one]
  have h1 := hupper W⁻¹ (W • p)
  rw [matrixBidirNorm_inv] at h1
  linarith

private lemma nonempty_projective_fin (d : ℕ) [NeZero d] : Nonempty (ℙ ℝ (Fin d → ℝ)) :=
  ⟨Projectivization.mk ℝ (Pi.single (0 : Fin d) (1 : ℝ)) fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (0 : Fin d))⟩

/-- Uniform supremum norm bound `cocycleSupNorm (projectiveNormCocycle d) W ≤
Real.log (matrixBidirNorm W)`. -/
theorem cocycleSupNorm_projectiveNormCocycle_le {d : ℕ} [NeZero d]
    (W : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    cocycleSupNorm (projectiveNormCocycle d) W ≤ Real.log (matrixBidirNorm W) := by
  have : Nonempty (ℙ ℝ (Fin d → ℝ)) := nonempty_projective_fin d
  exact ((isAdditiveCocycle_projectiveNormCocycle d).cocycleSupNorm_le_iff).mpr
    (abs_projectiveNormCocycle_le W)

/-- If `W ↦ Real.log (matrixBidirNorm W)` is `μ`-integrable, then
`cocycleSupNorm (projectiveNormCocycle d)` is `μ`-integrable. -/
theorem integrable_cocycleSupNorm_projectiveNormCocycle {d : ℕ} [NeZero d]
    {μ : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ)}
    (hint : Integrable (fun W ↦ Real.log (matrixBidirNorm W)) μ) :
    Integrable (cocycleSupNorm (projectiveNormCocycle d)) μ := by
  have : Nonempty (ℙ ℝ (Fin d → ℝ)) := nonempty_projective_fin d
  have hc := isAdditiveCocycle_projectiveNormCocycle d
  have hmeas : Measurable (cocycleSupNorm (projectiveNormCocycle d)) := by
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense (ℙ ℝ (Fin d → ℝ))
    have : Nonempty s := hs_dense.nonempty.to_subtype
    have : Countable s := hs_cnt
    have heq : cocycleSupNorm (projectiveNormCocycle d) =
        fun W ↦ ⨆ x : s, |projectiveNormCocycle d W x.val| := by
      ext W; rw [cocycleSupNorm_def]
      refine le_antisymm ?_ (ciSup_le fun x ↦ hc.abs_apply_le_cocycleSupNorm W x.val)
      obtain ⟨M, hM⟩ := hc.bddAbove_range_abs W
      have hbdd : BddAbove (range fun x : s ↦ |projectiveNormCocycle d W x.val|) :=
        ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨x.val, rfl⟩⟩
      refine ciSup_le fun p ↦ isClosed_Iic.closure_subset_iff.mpr
        (by rintro _ ⟨q, hqs, rfl⟩; exact le_ciSup hbdd ⟨q, hqs⟩)
        (image_closure_subset_closure_image (hc.continuous_right W).abs
          (mem_image_of_mem _ (hs_dense p)))
    rw [heq]
    exact Measurable.iSup fun x ↦ (hc.continuous_left x.val).abs.measurable
  refine hint.mono' hmeas.aestronglyMeasurable (.of_forall fun W ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hc.cocycleSupNorm_nonneg W)]
  exact cocycleSupNorm_projectiveNormCocycle_le W

end MatrixBidirNormAndProjectiveCocycle

/-! ### 2. Dimension-One Base Case and Proper-Subspace Nullity -/

section ProjectiveSubspaceNullityAndFinOne

private instance instSubsingletonProjectiveFinOne : Subsingleton (ℙ ℝ (Fin 1 → ℝ)) := by
  refine ⟨fun p q ↦ ?_⟩
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q,
    Projectivization.mk_eq_mk_iff]
  have hp0 : p.rep 0 ≠ 0 := fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i; exact h0)
  have hq0 : q.rep 0 ≠ 0 := fun h0 ↦ q.rep_ne_zero (funext fun i ↦ by fin_cases i; exact h0)
  exact ⟨Units.mk0 (p.rep 0 / q.rep 0) (div_ne_zero hp0 hq0),
    funext fun i ↦ by fin_cases i; exact div_mul_cancel₀ (p.rep 0) hq0⟩

/-- **Dimension-one base case**: for `d = 1`, `ℙ ℝ (Fin 1 → ℝ)` is a singleton, so every Borel
probability measure `μ` on `GL (Fin 1) ℝ` admits a unique `μ`-stationary probability measure on
`ℙ ℝ (Fin 1 → ℝ)`. -/
theorem hasUniqueActionStationaryProb_projective_fin_one
    (μ : Measure (Matrix.GeneralLinearGroup (Fin 1) ℝ)) [IsProbabilityMeasure μ] :
    HasUniqueActionStationaryProb μ (ℙ ℝ (Fin 1 → ℝ)) := by
  have : Nonempty (ℙ ℝ (Fin 1 → ℝ)) := nonempty_projective_fin 1
  obtain ⟨ν, hν_prob, hν_stat⟩ :=
    exists_isActionStationary_of_compactSpace (X := ℙ ℝ (Fin 1 → ℝ)) μ
  refine ⟨ν, hν_prob, hν_stat, fun ν' hν'_prob _ ↦ ?_⟩
  ext s _
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    have hs_univ : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    rw [hs_univ, @measure_univ _ _ ν' hν'_prob, @measure_univ _ _ ν hν_prob]
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty, measure_empty]

private lemma mem_submodule_rep_iff {d : ℕ} (V : Submodule ℝ (Fin d → ℝ))
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    (Projectivization.mk ℝ v hv).rep ∈ V ↔ v ∈ V := by
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff ℝ _ _ hv _).mp (Projectivization.mk_rep _).symm
  conv_rhs => rw [← hc]
  exact (Submodule.smul_mem_iff' V c).symm

private lemma isClosed_projectiveSubspace {d : ℕ} (V : Submodule ℝ (Fin d → ℝ)) :
    IsClosed {p : ℙ ℝ (Fin d → ℝ) | p.rep ∈ V} := by
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have hpre : (Projectivization.mk' ℝ) ⁻¹' {p : ℙ ℝ (Fin d → ℝ) | p.rep ∈ V} =
      (Subtype.val : {v : Fin d → ℝ // v ≠ 0} → Fin d → ℝ) ⁻¹' (V : Set (Fin d → ℝ)) := by
    ext ⟨v, hv⟩; exact mem_submodule_rep_iff V hv
  rw [hpre]
  exact V.isClosed_of_finiteDimensional.preimage continuous_subtypeVal

private lemma isAddHaarMeasure_volume_matrix (d : ℕ) :
    (volume : Measure (Matrix (Fin d) (Fin d) ℝ)).IsAddHaarMeasure := by
  open scoped Matrix.Norms.L2Operator in
  let e : (Fin d → Fin d → ℝ) ≃L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.ofLinearEquiv ℝ (m := Fin d) (n := Fin d)).toContinuousLinearEquiv
  rw [(Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ).map_eq.symm]
  exact e.isAddHaarMeasure_map volume

/-- **Proper-subspace nullity**: if `μ` is a Borel probability measure on `GL (Fin d) ℝ` with
`μ.map Units.val ≪ volume` and `ν` is a `μ`-stationary probability measure on
`ℙ ℝ (Fin d → ℝ)`, then `ν {p | p.rep ∈ V} = 0` for every proper linear subspace `V ≠ ⊤`. -/
theorem measure_projectiveSubspace_eq_zero_of_absolutelyContinuous {d : ℕ}
    {μ : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hAC : μ.map
      (Units.val : Matrix.GeneralLinearGroup (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) ≪
      (volume : Measure (Matrix (Fin d) (Fin d) ℝ)))
    {ν : Measure (ℙ ℝ (Fin d → ℝ))} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν)
    (V : Submodule ℝ (Fin d → ℝ)) (hV : V ≠ ⊤) :
    ν {p : ℙ ℝ (Fin d → ℝ) | p.rep ∈ V} = 0 := by
  have : (volume : Measure (Matrix (Fin d) (Fin d) ℝ)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_matrix d
  let S : Set (ℙ ℝ (Fin d → ℝ)) := {p | p.rep ∈ V}
  have hS_meas : MeasurableSet S := (isClosed_projectiveSubspace V).measurableSet
  have hslice_zero (p : ℙ ℝ (Fin d → ℝ)) :
      μ {g : Matrix.GeneralLinearGroup (Fin d) ℝ | g • p ∈ S} = 0 := by
    let v := p.rep
    obtain ⟨j, hj⟩ : ∃ j : Fin d, v j ≠ 0 := Function.ne_iff.mp p.rep_ne_zero
    let Lv : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun W ↦ W *ᵥ v
        map_add' := fun W₁ W₂ ↦ Matrix.add_mulVec W₁ W₂ v
        map_smul' := fun c W ↦ by simp [Matrix.smul_mulVec] }
    have hLv_surj : Function.Surjective Lv := fun y ↦
      ⟨Matrix.of fun i k ↦ if k = j then y i / v j else 0,
        funext fun i ↦ by simp [Lv, Matrix.mulVec, dotProduct, div_mul_cancel₀ (y i) hj]⟩
    let Kv : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) := V.comap Lv
    have hKv_ne_top : Kv ≠ ⊤ := fun htop ↦ hV <| eq_top_iff.mpr fun y _ ↦ by
      obtain ⟨W, rfl⟩ := hLv_surj y
      exact (htop.symm ▸ Submodule.mem_top : W ∈ Kv)
    have hvol : (volume : Measure (Matrix (Fin d) (Fin d) ℝ))
        (Kv : Set (Matrix (Fin d) (Fin d) ℝ)) = 0 := by
      open scoped Matrix.Norms.L2Operator in exact Measure.addHaar_submodule volume Kv hKv_ne_top
    have hKv_meas : MeasurableSet (Kv : Set (Matrix (Fin d) (Fin d) ℝ)) := by
      open scoped Matrix.Norms.L2Operator in exact Kv.isClosed_of_finiteDimensional.measurableSet
    have hmap_zero := hAC hvol
    rw [Measure.map_apply Units.continuous_val.measurable hKv_meas] at hmap_zero
    have heq_set : {g : Matrix.GeneralLinearGroup (Fin d) ℝ | g • p ∈ S} =
        (Units.val : Matrix.GeneralLinearGroup (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) ⁻¹'
          (Kv : Set (Matrix (Fin d) (Fin d) ℝ)) := by
      ext g
      have hsmul : g • p = Projectivization.mk ℝ ((g : Matrix (Fin d) (Fin d) ℝ) *ᵥ v)
          (gl_mulVec_ne_zero g p.rep_ne_zero) := by
        conv_lhs => rw [← Projectivization.mk_rep p, Projectivization.smul_mk]
        rfl
      change (g • p).rep ∈ V ↔ (g : Matrix (Fin d) (Fin d) ℝ) *ᵥ v ∈ V
      rw [hsmul]; exact mem_submodule_rep_iff V _
    rwa [heq_set]
  rw [isActionStationary_iff, ← actionKernel_comp_eq_actionConv] at hν
  calc ν S = ((actionKernel μ) ∘ₘ ν) S := by rw [hν]
    _ = ∫⁻ p, actionKernel μ p S ∂ν := Measure.bind_apply hS_meas (actionKernel μ).aemeasurable
    _ = ∫⁻ p, μ {g | g • p ∈ S} ∂ν :=
        lintegral_congr fun p ↦ actionKernel_apply' μ p hS_meas
    _ = 0 := by simp [hslice_zero]

end ProjectiveSubspaceNullityAndFinOne

/-! ### 3. Haar Positivity and Nonempty Open Subset in Square of Support -/

section HaarPositivityAndOpenProduct

private instance instLocallyCompactMatrix (d : ℕ) :
    LocallyCompactSpace (Matrix (Fin d) (Fin d) ℝ) := by
  open scoped Matrix.Norms.L2Operator in exact inferInstance

private instance instLocallyCompactGL (d : ℕ) :
    LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix (Fin d) (Fin d) ℝ)).locallyCompactSpace

private instance instSecondCountableGL (d : ℕ) :
    SecondCountableTopology (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal
    (M := Matrix (Fin d) (Fin d) ℝ)).isEmbedding.secondCountableTopology

private def matrixLeftMulLin (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → Fin d → ℝ) →ₗ[ℝ] (Fin d → Fin d → ℝ) where
  toFun X i j := ∑ k, M i k * X k j
  map_add' X Y := funext fun i ↦ funext fun j ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := funext fun i ↦ funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private def matrixLeftMulBilin (d : ℕ) :
    (Fin d → Fin d → ℝ) →ₗ[ℝ] ((Fin d → Fin d → ℝ) →ₗ[ℝ] (Fin d → Fin d → ℝ)) where
  toFun A := matrixLeftMulLin d (Matrix.of A)
  map_add' A₁ A₂ := LinearMap.ext fun X ↦ funext fun i ↦ funext fun j ↦ by
    simp only [LinearMap.add_apply, Pi.add_apply, matrixLeftMulLin, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := LinearMap.ext fun X ↦ funext fun i ↦ funext fun j ↦ by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      matrixLeftMulLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, mul_assoc,
      Finset.mul_sum]

private lemma matrixLeftMulLin_mul {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) :
    matrixLeftMulLin d (M₁ * M₂) = matrixLeftMulLin d M₁ * matrixLeftMulLin d M₂ := by
  apply LinearMap.ext; intro X; ext i j
  simp only [mul_apply_eq_comp, matrixLeftMulLin, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _

private lemma matrixLeftMulLin_one {d : ℕ} : matrixLeftMulLin d 1 = 1 := by
  apply LinearMap.ext; intro X; ext i j
  simp [matrixLeftMulLin, Matrix.one_apply]

private def glEntryMap (d : ℕ) (g : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Fin d → Fin d → ℝ :=
  (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ).symm (g : Matrix (Fin d) (Fin d) ℝ)

private lemma continuous_glEntryMap (d : ℕ) : Continuous (glEntryMap d) := by
  have hval : Continuous
      (Units.val : Matrix.GeneralLinearGroup (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    Units.continuous_val
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ hval.matrix_elem i j

private lemma measurableEmbedding_glEntryMap (d : ℕ) : MeasurableEmbedding (glEntryMap d) :=
  (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ).symm.measurableEmbedding.comp
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix (Fin d) (Fin d) ℝ)).measurableEmbedding

private def glComapVolume (d : ℕ) : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
  Measure.comap (glEntryMap d) (volume : Measure (Fin d → Fin d → ℝ))

private def glLeftDetWeight (d : ℕ) (g : Matrix.GeneralLinearGroup (Fin d) ℝ) : ℝ :=
  |LinearMap.det (matrixLeftMulLin d (g : Matrix (Fin d) (Fin d) ℝ))|⁻¹

private lemma matrixLeftMulLin_det_ne_zero {d : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    LinearMap.det (matrixLeftMulLin d (g : Matrix (Fin d) (Fin d) ℝ)) ≠ 0 := by
  intro h0
  have h1 : LinearMap.det (matrixLeftMulLin d (g : Matrix (Fin d) (Fin d) ℝ)) *
      LinearMap.det (matrixLeftMulLin d (↑(g⁻¹) : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    rw [← map_mul, ← matrixLeftMulLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      matrixLeftMulLin_one, map_one LinearMap.det]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma continuous_glLeftDetWeight (d : ℕ) : Continuous (glLeftDetWeight d) := by
  let E₀ := Fin d → Fin d → ℝ
  let ψ : E₀ →ₗ[ℝ] (E₀ →L[ℝ] E₀) :=
    (LinearMap.toContinuousLinearMap : (E₀ →ₗ[ℝ] E₀) ≃ₗ[ℝ] (E₀ →L[ℝ] E₀)).toLinearMap.comp
      (matrixLeftMulBilin d)
  have hdet : Continuous (fun X : E₀ ↦ (ψ X).det) :=
    ContinuousLinearMap.continuous_det.comp ψ.continuous_of_finiteDimensional
  have heq : glLeftDetWeight d = fun g ↦ |(ψ (glEntryMap d g)).det|⁻¹ := by ext g; rfl
  rw [heq]
  exact (hdet.comp (continuous_glEntryMap d)).abs.inv₀
    fun g ↦ abs_ne_zero.mpr (matrixLeftMulLin_det_ne_zero g)

private lemma glLeftDetWeight_pos {d : ℕ} (g : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    0 < glLeftDetWeight d g :=
  inv_pos.mpr (abs_pos.mpr (matrixLeftMulLin_det_ne_zero g))

private def glWeightedLebesgue (d : ℕ) : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
  (glComapVolume d).withDensity (fun g ↦ ENNReal.ofReal (glLeftDetWeight d g))

private instance instIsFiniteMeasureOnCompactsGlWeightedLebesgue (d : ℕ) :
    IsFiniteMeasureOnCompacts (glWeightedLebesgue d) := by
  refine ⟨fun K hK ↦ ?_⟩
  by_cases hKne : K.Nonempty
  · obtain ⟨C, hC⟩ := (hK.image (continuous_glLeftDetWeight d)).bddAbove
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    have hK_comap : glComapVolume d K < ⊤ := by
      rw [glComapVolume, (measurableEmbedding_glEntryMap d).comap_apply]
      exact (hK.image (continuous_glEntryMap d)).measure_lt_top
    rw [glWeightedLebesgue, withDensity_apply _ hK_meas]
    calc ∫⁻ g in K, ENNReal.ofReal (glLeftDetWeight d g) ∂(glComapVolume d)
        ≤ ∫⁻ _ in K, ENNReal.ofReal C ∂(glComapVolume d) :=
          setLIntegral_mono (measurable_const.ennreal_ofReal) fun g hg ↦
            ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hg))
      _ = ENNReal.ofReal C * glComapVolume d K := by
          rw [setLIntegral_const, mul_comm]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_comap
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne, measure_empty]
    exact ENNReal.zero_lt_top

private instance instIsMulLeftInvariantGlWeightedLebesgue (d : ℕ) :
    (glWeightedLebesgue d).IsMulLeftInvariant := by
  refine ⟨fun h ↦ Measure.ext fun T hT ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_mul h) hT]
  have hpre_meas : MeasurableSet ((h * ·) ⁻¹' T) := (measurable_const_mul h) hT
  rw [glWeightedLebesgue, withDensity_apply _ hT, withDensity_apply _ hpre_meas]
  have hemb := measurableEmbedding_glEntryMap d
  have hmap_ν₀ : (glComapVolume d).map (h * ·) =
      ENNReal.ofReal
        |LinearMap.det (matrixLeftMulLin d (↑(h⁻¹) : Matrix (Fin d) (Fin d) ℝ))| •
          glComapVolume d := by
    ext A hA
    rw [Measure.map_apply (measurable_const_mul h) hA, smul_apply, smul_eq_mul,
      glComapVolume, hemb.comap_apply, hemb.comap_apply]
    have himg : glEntryMap d '' ((h * ·) ⁻¹' A) =
        matrixLeftMulLin d (↑(h⁻¹) : Matrix (Fin d) (Fin d) ℝ) '' (glEntryMap d '' A) := by
      ext X; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨g, hgA, rfl⟩
        refine ⟨glEntryMap d (h * g), ⟨h * g, hgA, rfl⟩, ?_⟩
        have hm : (↑(h⁻¹) : Matrix (Fin d) (Fin d) ℝ) *
            ((h : Matrix (Fin d) (Fin d) ℝ) * (g : Matrix (Fin d) (Fin d) ℝ)) =
            (g : Matrix (Fin d) (Fin d) ℝ) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        ext i j; exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hm
      · rintro ⟨_, ⟨g, hgA, rfl⟩, rfl⟩
        exact ⟨h⁻¹ * g, by simpa [mul_assoc] using hgA, rfl⟩
    rw [himg]
    exact Measure.addHaar_image_linearMap (volume : Measure (Fin d → Fin d → ℝ))
      (matrixLeftMulLin d (↑(h⁻¹) : Matrix (Fin d) (Fin d) ℝ)) _
  have hmeas_shift : Measurable
      (fun g' : Matrix.GeneralLinearGroup (Fin d) ℝ ↦
        ENNReal.ofReal (glLeftDetWeight d (h⁻¹ * g'))) :=
    ((continuous_glLeftDetWeight d).comp (continuous_const_mul h⁻¹)).measurable.ennreal_ofReal
  have hset_eq :
      ∫⁻ g in (h * ·) ⁻¹' T, ENNReal.ofReal (glLeftDetWeight d g) ∂(glComapVolume d) =
        ∫⁻ g' in T, ENNReal.ofReal (glLeftDetWeight d (h⁻¹ * g'))
          ∂((glComapVolume d).map (h * ·)) := by
    have hpull := setLIntegral_map hT hmeas_shift (measurable_const_mul h) (μ := glComapVolume d)
    exact (setLIntegral_congr_fun hpre_meas fun g _ ↦ by rw [inv_mul_cancel_left]).trans
      hpull.symm
  rw [hset_eq, hmap_ν₀, setLIntegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hmeas_shift]
  refine setLIntegral_congr_fun hT fun g' _ ↦ ?_
  have hd1 : |LinearMap.det (matrixLeftMulLin d (↑(h⁻¹) : Matrix (Fin d) (Fin d) ℝ))| ≠ 0 :=
    abs_ne_zero.mpr (matrixLeftMulLin_det_ne_zero h⁻¹)
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  simp only [glLeftDetWeight, Units.val_mul, matrixLeftMulLin_mul, map_mul, abs_mul, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ hd1, one_mul]

private lemma haar_ne_zero_of_isCompact_volume_image_ne_zero {d : ℕ}
    (μH : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ)) [μH.IsHaarMeasure]
    {K : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)} (hK : IsCompact K)
    (hvol : (volume : Measure (Matrix (Fin d) (Fin d) ℝ))
      ((Units.val : Matrix.GeneralLinearGroup (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) '' K) ≠ 0) :
    μH K ≠ 0 := by
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hsmul : glWeightedLebesgue d K =
      Measure.haarScalarFactor (glWeightedLebesgue d) μH • μH K :=
    Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure (glWeightedLebesgue d) μH
      (hK.closure_of_subset subset_rfl)
  intro hhaar0
  rw [hhaar0, smul_zero] at hsmul
  rw [glWeightedLebesgue, withDensity_apply _ hK_meas,
    setLIntegral_eq_zero_iff hK_meas
      (continuous_glLeftDetWeight d).measurable.ennreal_ofReal] at hsmul
  have hae : ∀ᵐ x ∂(glComapVolume d), x ∉ K := by
    filter_upwards [hsmul] with x hx hxK
    exact (ENNReal.ofReal_pos.mpr (glLeftDetWeight_pos x)).ne' (hx hxK)
  have hν0 : glComapVolume d K = 0 := by
    rw [ae_iff] at hae; simpa using hae
  have hemb := measurableEmbedding_glEntryMap d
  rw [glComapVolume, hemb.comap_apply] at hν0
  have hvol_eq : (volume : Measure (Matrix (Fin d) (Fin d) ℝ))
      ((Units.val : Matrix.GeneralLinearGroup (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) '' K) =
      (volume : Measure (Fin d → Fin d → ℝ)) (glEntryMap d '' K) := by
    have hmp := (Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ).symm
      (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ)
    rw [← hmp.map_eq, Measure.map_apply
      (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ).symm.measurable
      (hemb.measurableSet_image.mpr hK_meas)]
    congr 1
  exact hvol (hvol_eq.trans hν0)

private lemma exists_open_nonempty_subset_mul_self_of_haar {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μH : Measure G) [μH.IsHaarMeasure]
    {K : Set G} (hK : MeasurableSet K) (hpos : 0 < μH K) (hfin : μH K ≠ ⊤) :
    ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ U ⊆ K * K := by
  let h : Lp ℝ 1 μH := indicatorConstLp 1 hK hfin (1 : ℝ)
  have hmem_inf : MemLp (K.indicator (1 : G → ℝ)) ∞ μH :=
    memLp_indicator_const ∞ hK.nullMeasurableSet (1 : ℝ) (Or.inr hfin)
  let F : G →ᵇ ℝ := (MeasureTheory.Lp.convolutionUCB h (hmem_inf.toLp _) : G →ᵇ ℝ)
  have hF_apply (x : G) :
      F x = ∫ y, K.indicator (1 : G → ℝ) y * K.indicator (1 : G → ℝ) (y⁻¹ * x) ∂μH :=
    MeasureTheory.Lp.convolutionUCB_apply_of_ae_eq indicatorConstLp_coeFn hmem_inf.coeFn_toLp x
  let U : Set G := {x | 0 < F x}
  refine ⟨U, isOpen_lt continuous_const F.continuous, ?_, ?_⟩
  · by_contra hU_empty
    rw [Set.not_nonempty_iff_eq_empty] at hU_empty
    have hF_zero (x : G) : ENNReal.ofReal (F x) = 0 := by
      refine ENNReal.ofReal_eq_zero.mpr (le_of_not_gt fun hx ↦ ?_)
      have hxU : x ∈ U := hx
      rw [hU_empty] at hxU; exact hxU
    have hswap : ∫⁻ x, ENNReal.ofReal (F x) ∂μH = μH K * μH K := by
      have hpoint (x : G) :
          ENNReal.ofReal (F x) =
            ∫⁻ y, ENNReal.ofReal
              (K.indicator (1 : G → ℝ) y * K.indicator (1 : G → ℝ) (y⁻¹ * x)) ∂μH := by
        rw [hF_apply x]
        refine ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun y ↦ mul_nonneg
          (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) (y⁻¹ * x)))
        have hc_ind : Integrable (K.indicator fun _ : G ↦ (1 : ℝ)) μH :=
          (integrable_indicator_iff hK).mpr (integrableOn_const (hs := hfin) (hC := by simp))
        refine hc_ind.mono'
          ((measurable_one.indicator hK).mul ((measurable_one.indicator hK).comp
            (measurable_inv.mul measurable_const))).aestronglyMeasurable (.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) (y⁻¹ * x)))]
        have hle1 : K.indicator (1 : G → ℝ) (y⁻¹ * x) ≤ 1 := by
          by_cases hyx : y⁻¹ * x ∈ K <;> simp [hyx]
        exact mul_le_of_le_one_right (indicator_nonneg (fun _ _ ↦ zero_le_one) y) hle1
      simp_rw [hpoint]
      have hmeas_prod : Measurable (fun q : G × G ↦ ENNReal.ofReal
          (K.indicator (1 : G → ℝ) q.2 * K.indicator (1 : G → ℝ) (q.2⁻¹ * q.1))) :=
        (((measurable_one.indicator hK).comp measurable_snd).mul
          ((measurable_one.indicator hK).comp
            ((measurable_inv.comp measurable_snd).mul measurable_fst))).ennreal_ofReal
      rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      have hinner (y : G) :
          (∫⁻ x, ENNReal.ofReal
              (K.indicator (1 : G → ℝ) y * K.indicator (1 : G → ℝ) (y⁻¹ * x)) ∂μH) =
            K.indicator (1 : G → ℝ≥0∞) y * μH K := by
        have hfactor (x : G) :
            ENNReal.ofReal (K.indicator (1 : G → ℝ) y * K.indicator (1 : G → ℝ) (y⁻¹ * x)) =
              K.indicator (1 : G → ℝ≥0∞) y *
                ((y⁻¹ * ·) ⁻¹' K).indicator (1 : G → ℝ≥0∞) x := by
          by_cases hy : y ∈ K <;> by_cases hx : y⁻¹ * x ∈ K <;> simp [hy, hx]
        simp_rw [hfactor]
        rw [lintegral_const_mul _ (measurable_one.indicator ((measurable_const_mul y⁻¹) hK)),
          lintegral_indicator_one ((measurable_const_mul y⁻¹) hK), measure_preimage_mul]
      simp_rw [hinner]
      rw [lintegral_mul_const _ (measurable_one.indicator hK), lintegral_indicator_one hK]
    simp_rw [hF_zero, lintegral_zero] at hswap
    exact mul_ne_zero hpos.ne' hpos.ne' hswap.symm
  · intro x hx
    change 0 < F x at hx; rw [hF_apply x] at hx
    have hex : ∃ y : G, K.indicator (1 : G → ℝ) y * K.indicator (1 : G → ℝ) (y⁻¹ * x) ≠ 0 := by
      by_contra hall; push Not at hall; simp_rw [hall, integral_zero] at hx; exact lt_irrefl 0 hx
    obtain ⟨y, hy⟩ := hex
    have hy1 : y ∈ K := by by_contra hny; simp [hny] at hy
    have hy2 : y⁻¹ * x ∈ K := by by_contra hny; simp [hny] at hy
    exact ⟨y, hy1, y⁻¹ * x, hy2, mul_inv_cancel_left y x⟩

/-- **Steinhaus-type open interior in `μ ⊗ μ`-full closed product sets**: if `μ` is a Borel
probability measure on `GL (Fin d) ℝ` whose pushforward to `Matrix (Fin d) (Fin d) ℝ` is
absolutely continuous with respect to Lebesgue measure `volume`, and `S` is a closed subset of
`GL (Fin d) ℝ` with `q.1 * q.2 ∈ S` for `(μ.prod μ)`-almost every `q`, then `S` contains a
nonempty open subset `U`. -/
theorem exists_open_nonempty_subset_of_closed_ae_mul {d : ℕ}
    {μ : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hAC : μ.map
      (Units.val : Matrix.GeneralLinearGroup (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) ≪
      (volume : Measure (Matrix (Fin d) (Fin d) ℝ)))
    {S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)} (hS_closed : IsClosed S)
    (hae : ∀ᵐ q ∂(μ.prod μ), q.1 * q.2 ∈ S) :
    ∃ U : Set (Matrix.GeneralLinearGroup (Fin d) ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ S := by
  let G := Matrix.GeneralLinearGroup (Fin d) ℝ
  have hsupp_sub : (μ.prod μ).support ⊆ {q : G × G | q.1 * q.2 ∈ S} :=
    Measure.support_subset_of_isClosed (hS_closed.preimage continuous_mul) hae
  have hmul_sub : μ.support * μ.support ⊆ S := by
    rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    change (g₁, g₂) ∈ {q : G × G | q.1 * q.2 ∈ S}
    refine hsupp_sub ?_
    rw [(nhds_basis_opens (g₁, g₂)).mem_measureSupport]
    intro W ⟨hgW, hWo⟩
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hg₁U, hg₂U, hsub⟩ := isOpen_prod_iff.mp hWo g₁ g₂ hgW
    have hp₁ := ((nhds_basis_opens g₁).mem_measureSupport.mp hg₁) U₁ ⟨hg₁U, hU₁o⟩
    have hp₂ := ((nhds_basis_opens g₂).mem_measureSupport.mp hg₂) U₂ ⟨hg₂U, hU₂o⟩
    exact (pos_iff_ne_zero.mpr (mul_ne_zero hp₁.ne' hp₂.ne')).trans_le
      (by rw [← Measure.prod_prod]; exact measure_mono hsub)
  have hsupp_ne : μ μ.support ≠ 0 := by
    intro h0
    have hcompl0 : μ μ.supportᶜ = 0 := ae_iff.mp (Measure.support_mem_ae (μ := μ))
    have huniv : μ univ = 0 := by
      rw [← union_compl_self μ.support]; exact measure_union_null h0 hcompl0
    rw [measure_univ] at huniv; exact one_ne_zero huniv
  have hex_K : ∃ n : ℕ, μ (μ.support ∩ compactCovering G n) ≠ 0 := by
    by_contra hall; push Not at hall
    have hu : ⋃ n : ℕ, (μ.support ∩ compactCovering G n) = μ.support := by
      rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
    exact hsupp_ne (hu ▸ measure_iUnion_null_iff.mpr hall)
  obtain ⟨n₀, hn₀⟩ := hex_K
  let K : Set G := μ.support ∩ compactCovering G n₀
  have hK_comp : IsCompact K :=
    (isCompact_compactCovering G n₀).inter_left Measure.isClosed_support
  have hK_sub : K ⊆ μ.support := inter_subset_left
  have hvol_ne : (volume : Measure (Matrix (Fin d) (Fin d) ℝ))
      ((Units.val : G → Matrix (Fin d) (Fin d) ℝ) '' K) ≠ 0 := by
    intro hvol0
    have hmap0 := hAC hvol0
    have himg_meas : MeasurableSet ((Units.val : G → Matrix (Fin d) (Fin d) ℝ) '' K) :=
      (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix (Fin d) (Fin d) ℝ)
        ).measurableEmbedding.measurableSet_image.mpr hK_comp.isClosed.measurableSet
    rw [Measure.map_apply Units.continuous_val.measurable himg_meas,
      Units.val_injective.preimage_image] at hmap0
    exact hn₀ hmap0
  have hhaar_pos : 0 < (Measure.haar : Measure G) K :=
    pos_iff_ne_zero.mpr
      (haar_ne_zero_of_isCompact_volume_image_ne_zero Measure.haar hK_comp hvol_ne)
  obtain ⟨U, hU_open, hU_ne, hU_sub⟩ :=
    exists_open_nonempty_subset_mul_self_of_haar (Measure.haar : Measure G)
      hK_comp.isClosed.measurableSet hhaar_pos hK_comp.measure_lt_top.ne
  exact ⟨U, hU_open, hU_ne, hU_sub.trans ((mul_subset_mul hK_sub hK_sub).trans hmul_sub)⟩

end HaarPositivityAndOpenProduct

end ProbabilityTheory
