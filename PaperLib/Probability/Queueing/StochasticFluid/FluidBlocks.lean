module

public import PaperLib.Probability.Queueing.StochasticFluid.Basic

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Stochastic Fluid Processes: Zero-Rate Resolvents, Fluid Blocks, and Riccati Equations

Schur-complemented fluid generator blocks $(Q_{++}(s), Q_{+-}(s), Q_{--}(s), Q_{-+}(s))$,
zero-rate resolvent invertibility and Neumann series on $\mathrm{Re}(s) > 0$ (and $s = 0$ when
$T_{00}$ is invertible), Metzler and row-sum defect properties, complex domination, sign-reversal
duality, algebraic fluid Riccati predicates, and a two-phase on--off witness.

## Main declarations

* `ProbabilityTheory.sfmZeroShift`, `sfmZeroShiftMat`, `isUnit_sub_sfmBlock00_of_re_pos`,
  `hasSum_inv_sub_sfmBlock00_of_re_pos`, `norm_inv_sub_sfmBlock00_apply_le`: zero-rate resolvent.
* `ProbabilityTheory.fluidQpp`..`fluidQmp`, `fluidQppReal`..`fluidQmpReal`, `fluidDiagShiftPos`,
  `fluidDiagShiftNeg`, `fluidDOf`..`fluidJOf`, `sfmRiccatiResidual`, `IsFluidRiccatiSol`,
  `IsFluidDualRiccatiSol`: Schur-complemented fluid blocks and Riccati predicates.
* `ProbabilityTheory.twoPhaseGen`, `twoPhaseStationary`, `twoPhaseSwitchPath`,
  `isFluidRiccatiSol_twoPhaseGen_three_two`: two-phase on--off witness.

## References

* Anna Aksamit, Małgorzata M. O'Reilly, Zbigniew Palmowski, *Sensitivity analysis of Stochastic
  Fluid Models: Stationary and transient quantities with applications*, arXiv:2605.21209 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Matrix NNReal

namespace ProbabilityTheory

/-! ### Zero-rate resolvent, fluid generator blocks, and Riccati equations -/

section Helpers
private lemma map_ofReal_add {m n : Type*} (A B : Matrix m n ℝ) :
    (A + B).map Complex.ofRealHom = A.map Complex.ofRealHom + B.map Complex.ofRealHom
      := by ext i j; simp

private lemma map_ofReal_sub {m n : Type*} (A B : Matrix m n ℝ) :
    (A - B).map Complex.ofRealHom = A.map Complex.ofRealHom - B.map Complex.ofRealHom
      := by ext i j; simp

private lemma map_ofReal_smul_one {n : Type*} [DecidableEq n] (σ : ℝ) :
    (σ • (1 : Matrix n n ℝ)).map Complex.ofRealHom = (σ : ℂ) • (1 : Matrix n n ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma matrix_inv_neg {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_eq_right_inv (by simp [Matrix.mul_nonsing_inv A h])
  · have hn : ¬IsUnit (-A).det := fun hneg ↦ h ((Matrix.isUnit_iff_isUnit_det A).mp
      (by simpa using ((Matrix.isUnit_iff_isUnit_det (-A)).mpr hneg).neg))
    simp [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ hn]

private lemma sfmBlockP0_eq_zero_of_isEmpty {Spos Sneg Szero : Type*} [IsEmpty Szero]
    (M : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ) : sfmBlockP0 M = 0 := by
  ext _ k; exact isEmptyElim k
end Helpers

section ZeroRateResolvent
variable {Spos Sneg Szero : Type*} [Fintype Szero]
  (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)

/-- Uniformization shift $q \coloneqq 1 + \sum_{k \in \mathcal{S}_0} (-T_{00}(k, k)) \ge 1$. -/
def sfmZeroShift : ℝ := 1 + ∑ k : Szero, (-sfmBlock00 T k k)

lemma sfmZeroShift_def : sfmZeroShift T = 1 + ∑ k : Szero, (-sfmBlock00 T k k) := rfl

/-- Shifted nonnegative matrix $B \coloneqq T_{00} + q I_{\mathcal{S}_0}$. -/
def sfmZeroShiftMat [DecidableEq Szero] : Matrix Szero Szero ℝ :=
  sfmBlock00 T + sfmZeroShift T • (1 : Matrix Szero Szero ℝ)

lemma sfmZeroShiftMat_def [DecidableEq Szero] :
    sfmZeroShiftMat T = sfmBlock00 T + sfmZeroShift T • (1 : Matrix Szero Szero ℝ) := rfl

@[simp, grind =] lemma sfmZeroShiftMat_apply [DecidableEq Szero] (k l : Szero) :
    sfmZeroShiftMat T k l = sfmBlock00 T k l + (if k = l then sfmZeroShift T else 0) := by
  simp [sfmZeroShiftMat_def, Matrix.one_apply]

/-- Identity $(T_{00, \mathbb{C}} - s I_0)^{-1} = -(s I_0 - T_{00, \mathbb{C}})^{-1}$. -/
theorem inv_sfmBlock00_sub_eq_neg_inv_sub [DecidableEq Szero] (s : ℂ) :
    ((sfmBlock00 T).map Complex.ofRealHom - s • (1 : Matrix Szero Szero ℂ))⁻¹ =
      -(s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ := by
  rw [← matrix_inv_neg, neg_sub]

variable {T}
private lemma re_add_sfmZeroShift_le_norm {s : ℂ} :
    sfmZeroShift T + s.re ≤ ‖(sfmZeroShift T : ℂ) + s‖ := by
  simpa [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm ((sfmZeroShift T : ℂ) + s)

variable [Fintype Spos] [Fintype Sneg]

lemma one_le_sfmZeroShift (hT : T.IsMarkovGenerator) : 1 ≤ sfmZeroShift T := by
  have hnn : 0 ≤ ∑ k : Szero, (-sfmBlock00 T k k) :=
    Finset.sum_nonneg fun k _ ↦ neg_nonneg.mpr (sfmBlock00_diag_nonpos hT k)
  rw [sfmZeroShift_def]; linarith

lemma sfmZeroShift_pos (hT : T.IsMarkovGenerator) : 0 < sfmZeroShift T :=
  lt_of_lt_of_le zero_lt_one (one_le_sfmZeroShift hT)

private lemma add_sfmZeroShift_ne_zero (hT : T.IsMarkovGenerator) {s : ℂ} (hs : 0 < s.re) :
    (sfmZeroShift T : ℂ) + s ≠ 0 := fun h ↦ by
  have hpos : 0 < sfmZeroShift T + s.re := add_pos (sfmZeroShift_pos hT) hs
  have h0 : ‖(sfmZeroShift T : ℂ) + s‖ = 0 := by simp [h]
  linarith [re_add_sfmZeroShift_le_norm (T := T) (s := s)]

variable [DecidableEq Szero]

theorem isEntrywiseNonneg_sfmZeroShiftMat (hT : T.IsMarkovGenerator) :
    (sfmZeroShiftMat T).IsEntrywiseNonneg := by
  intro k l; by_cases hkl : k = l
  · subst hkl
    have hle := Finset.single_le_sum (fun m _ ↦ neg_nonneg.mpr (sfmBlock00_diag_nonpos hT m))
      (Finset.mem_univ k)
    simp only [sfmZeroShiftMat_apply, ↓reduceIte, sfmZeroShift_def]; linarith
  · simp only [sfmZeroShiftMat_apply, hkl, ↓reduceIte, add_zero]
    exact (sfmBlock00_isMetzler hT).offDiag hkl

theorem sum_sfmZeroShiftMat_row_le (hT : T.IsMarkovGenerator) (k : Szero) :
    ∑ l : Szero, sfmZeroShiftMat T k l ≤ sfmZeroShift T := by
  have h := congr_fun (sfmBlock0P_mulVec_one_add hT) k
  have h1 := (sfmBlock0P_isEntrywiseNonneg hT).mulVec_nonneg (fun _ ↦ zero_le_one) k
  have h2 := (sfmBlock0M_isEntrywiseNonneg hT).mulVec_nonneg (fun _ ↦ zero_le_one) k
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.one_apply,
    mul_one] at h h1 h2
  have hrow00 : ∑ l : Szero, sfmBlock00 T k l ≤ 0 := by linarith
  simp only [sfmZeroShiftMat_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  linarith

private lemma sub_sfmBlock00_eq_smul_one_sub (hT : T.IsMarkovGenerator) {s : ℂ} (hs : 0 < s.re) :
    s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom =
      ((sfmZeroShift T : ℂ) + s) • (1 - ((sfmZeroShift T : ℂ) + s)⁻¹ •
        (sfmZeroShiftMat T).map Complex.ofRealHom) := by
  rw [smul_sub, smul_smul, mul_inv_cancel₀ (add_sfmZeroShift_ne_zero hT hs), one_smul]
  ext k l; by_cases hkl : k = l <;> simp [sfmZeroShiftMat_apply, hkl]; ring

open scoped Matrix.Norms.Operator in
/-- Contractive bound `‖(q + s)⁻¹ • B_ℂ‖ < 1` in the `L∞` operator norm for `0 < s.re`. -/
theorem linfty_opNorm_inv_smul_sfmZeroShiftMat_lt_one (hT : T.IsMarkovGenerator) {s : ℂ}
    (hs : 0 < s.re) :
    ‖((sfmZeroShift T : ℂ) + s)⁻¹ • (sfmZeroShiftMat T).map Complex.ofRealHom‖ < 1 := by
  set q := sfmZeroShift T
  have hqs_re : q + s.re ≤ ‖(q : ℂ) + s‖ := re_add_sfmZeroShift_le_norm
  have hqs_pos : 0 < ‖(q : ℂ) + s‖ := lt_of_lt_of_le (add_pos (sfmZeroShift_pos hT) hs) hqs_re
  let qNN : ℝ≥0 := ⟨q / ‖(q : ℂ) + s‖, div_nonneg (sfmZeroShift_pos hT).le hqs_pos.le⟩
  have hsup : (Finset.univ.sup fun k ↦
      ∑ l : Szero, ‖(((q : ℂ) + s)⁻¹ • (sfmZeroShiftMat T).map Complex.ofRealHom) k l‖₊) ≤ qNN := by
    refine Finset.sup_le fun k _ ↦ ?_; rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    calc ∑ l : Szero, ‖(((q : ℂ) + s)⁻¹ • (sfmZeroShiftMat T).map Complex.ofRealHom) k l‖
        = ‖((q : ℂ) + s)⁻¹‖ * ∑ l : Szero, sfmZeroShiftMat T k l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hnn := isEntrywiseNonneg_sfmZeroShiftMat hT k l
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
            Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ ‖(q : ℂ) + s‖⁻¹ * q := by
          rw [norm_inv]; exact mul_le_mul_of_nonneg_left (sum_sfmZeroShiftMat_row_le hT k)
            (inv_nonneg.mpr hqs_pos.le)
      _ = q / ‖(q : ℂ) + s‖ := by rw [div_eq_inv_mul, mul_comm]
  rw [Matrix.linfty_opNorm_def]
  exact (NNReal.coe_le_coe.mpr hsup).trans_lt ((div_lt_one hqs_pos).mpr (by linarith))

/-- Invertibility of $s I_0 - T_{00, \mathbb{C}}$ on $\mathrm{Re}(s) > 0$. -/
theorem isUnit_sub_sfmBlock00_of_re_pos (hT : T.IsMarkovGenerator) {s : ℂ} (hs : 0 < s.re) :
    IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom) := by
  open scoped Matrix.Norms.Operator in
  set q : ℂ := (sfmZeroShift T : ℂ)
  have hqs := add_sfmZeroShift_ne_zero hT hs
  have huq : IsUnit ((q + s) • (1 : Matrix Szero Szero ℂ)) :=
    ⟨⟨(q + s) • 1, (q + s)⁻¹ • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hqs,
        one_smul],
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hqs,
        one_smul]⟩,
      rfl⟩
  rw [sub_sfmBlock00_eq_smul_one_sub hT hs, ← Matrix.one_mul (1 - _), ← Matrix.smul_mul]
  exact huq.mul
    (_root_.isUnit_one_sub_of_norm_lt_one (linfty_opNorm_inv_smul_sfmZeroShiftMat_lt_one hT hs))

/-- Invertibility of $T_{00, \mathbb{C}} - s I_0$ on $\mathrm{Re}(s) > 0$. -/
theorem isUnit_sfmBlock00_sub_of_re_pos (hT : T.IsMarkovGenerator) {s : ℂ} (hs : 0 < s.re) :
    IsUnit ((sfmBlock00 T).map Complex.ofRealHom - s • (1 : Matrix Szero Szero ℂ)) := by
  simpa [neg_sub] using (isUnit_sub_sfmBlock00_of_re_pos hT hs).neg

/-- Complex Neumann series $(s I_0 - T_{00, \mathbb{C}})^{-1} = \sum_{n=0}^\infty (q + s)^{-(n+1)}
B_{\mathbb{C}}^n$ for $\mathrm{Re}(s) > 0$. -/
theorem hasSum_inv_sub_sfmBlock00_of_re_pos (hT : T.IsMarkovGenerator) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ ↦
      ((sfmZeroShift T : ℂ) + s)⁻¹ ^ (n + 1) • ((sfmZeroShiftMat T).map Complex.ofRealHom) ^ n)
      (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ := by
  open scoped Matrix.Norms.Operator in
  set q : ℂ := (sfmZeroShift T : ℂ)
  set A : Matrix Szero Szero ℂ := (q + s)⁻¹ • (sfmZeroShiftMat T).map Complex.ofRealHom
  have hnorm : ‖A‖ < 1 := linfty_opNorm_inv_smul_sfmZeroShiftMat_lt_one hT hs
  have hgeom : HasSum (fun n : ℕ ↦ A ^ n) (1 - A)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]; exact hasSum_geom_series_inverse A hnorm
  have hinv : (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ =
      (q + s)⁻¹ • (1 - A)⁻¹ := by
    rw [sub_sfmBlock00_eq_smul_one_sub hT hs]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (add_sfmZeroShift_ne_zero hT hs),
      one_smul]
    exact Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det _).mp
      (_root_.isUnit_one_sub_of_norm_lt_one hnorm))
  rw [hinv]; refine (hgeom.const_smul (q + s)⁻¹).congr_fun fun n ↦ ?_
  rw [smul_pow, smul_smul, pow_succ', mul_comm]

/-- Real invertibility of $\sigma I_0 - T_{00}$ for $\sigma > 0$. -/
theorem isUnit_sub_sfmBlock00_real_of_pos (hT : T.IsMarkovGenerator) {σ : ℝ} (hσ : 0 < σ) :
    IsUnit (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T) := by
  have hc := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_sub_sfmBlock00_of_re_pos hT (s := (σ : ℂ)) (by simpa using hσ))
  rw [← map_ofReal_smul_one, ← map_ofReal_sub, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hc
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr fun hd ↦ (isUnit_iff_ne_zero.mp hc) (by simp [hd])

/-- Real Neumann series $(\sigma I_0 - T_{00})^{-1} = \sum_{n=0}^\infty (q + \sigma)^{-(n+1)}
B^n$ for $\sigma > 0$. -/
theorem hasSum_inv_sub_sfmBlock00_real_of_pos (hT : T.IsMarkovGenerator) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦ (sfmZeroShift T + σ)⁻¹ ^ (n + 1) • (sfmZeroShiftMat T) ^ n)
      (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ := by
  have hc := hasSum_inv_sub_sfmBlock00_of_re_pos hT (s := (σ : ℂ)) (by simpa using hσ)
  have hpi := Complex.isometry_ofReal.isEmbedding.isInducing.matrix_map (m := Szero) (n := Szero)
  have hmap : ((Complex.ofRealHom : ℝ →+ ℂ).mapMatrix
      (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹) =
      ((σ : ℂ) • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ := by
    change (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹.map Complex.ofRealHom = _
    rw [Matrix.map_nonsing_inv, map_ofReal_sub, map_ofReal_smul_one]
  rw [← hpi.hasSum_iff (g := (Complex.ofRealHom : ℝ →+ ℂ).mapMatrix), hmap]
  refine hc.congr_fun fun n ↦ ?_; ext k l
  have hpow := congr_fun (congr_fun ((sfmZeroShiftMat T).map_pow Complex.ofRealHom n) k) l
  simp only [AddMonoidHom.mapMatrix_apply, Function.comp_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, AddMonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_add]
  rw [← hpow]; rfl

/-- Entrywise nonnegativity of $(\sigma I_0 - T_{00})^{-1}$ for $\sigma > 0$. -/
theorem isEntrywiseNonneg_inv_sub_sfmBlock00_real_of_pos (hT : T.IsMarkovGenerator) {σ : ℝ}
    (hσ : 0 < σ) : ((σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹).IsEntrywiseNonneg := by
  have hs := hasSum_inv_sub_sfmBlock00_real_of_pos hT hσ; rw [← hs.tsum_eq]
  exact Matrix.isEntrywiseNonneg_tsum hs.summable fun n
    ↦ ((isEntrywiseNonneg_sfmZeroShiftMat hT).pow
    n).smul (pow_nonneg (inv_nonneg.mpr (add_pos (sfmZeroShift_pos hT) hσ).le) _)

/-- Exact conservation identity on $\mathcal{S}_0$ for $\sigma > 0$. -/
theorem inv_sub_sfmBlock00_real_mulVec_one_conservation (hT : T.IsMarkovGenerator) {σ : ℝ}
    (hσ : 0 < σ) :
    (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *ᵥ (sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1) +
      σ • ((σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *ᵥ 1) = 1 := by
  have hsum : sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1 + σ • (1 : Szero → ℝ) =
      (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T) *ᵥ 1 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, eq_sub_iff_add_eq]
    calc sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1 + σ • 1 + sfmBlock00 T *ᵥ 1
        = (sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1 + sfmBlock00 T *ᵥ 1) + σ • 1 := by abel
      _ = σ • 1 := by rw [sfmBlock0P_mulVec_one_add hT, zero_add]
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, hsum, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_sub_sfmBlock00_real_of_pos hT hσ)), Matrix.one_mulVec]

/-- Entrywise complex modulus bound
$|((s I_0 - T_{00, \mathbb{C}})^{-1})_{kl}| \le ((\mathrm{Re}(s) I_0 - T_{00})^{-1})_{kl}$. -/
theorem norm_inv_sub_sfmBlock00_apply_le (hT : T.IsMarkovGenerator) {s : ℂ} (hs : 0 < s.re)
    (k l : Szero) :
    ‖(s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ k l‖ ≤
      (s.re • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ k l := by
  have hce := (hasSum_inv_sub_sfmBlock00_of_re_pos hT hs).map
    (Matrix.entryAddMonoidHom ℂ k l) (continuous_id.matrix_elem k l)
  have hre := (hasSum_inv_sub_sfmBlock00_real_of_pos hT hs).map
    (Matrix.entryAddMonoidHom ℝ k l) (continuous_id.matrix_elem k l)
  change HasSum (fun n : ℕ ↦
      (((sfmZeroShift T : ℂ) + s)⁻¹ ^ (n + 1) • ((sfmZeroShiftMat T).map Complex.ofRealHom) ^ n)
        k l) ((s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ k l)
    at hce
  change HasSum (fun n : ℕ ↦ ((sfmZeroShift T + s.re)⁻¹ ^ (n + 1) • sfmZeroShiftMat T ^ n) k l)
      ((s.re • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ k l) at hre
  have hterm : ∀ n : ℕ, ‖(((sfmZeroShift T : ℂ) + s)⁻¹ ^ (n + 1) •
      ((sfmZeroShiftMat T).map Complex.ofRealHom) ^ n) k l‖ ≤
      ((sfmZeroShift T + s.re)⁻¹ ^ (n + 1) • sfmZeroShiftMat T ^ n) k l := fun n ↦ by
    have hpow := congr_fun (congr_fun ((sfmZeroShiftMat T).map_pow Complex.ofRealHom n) k) l
    have hnn := (isEntrywiseNonneg_sfmZeroShiftMat hT).pow n k l
    have hinv : ‖((sfmZeroShift T : ℂ) + s)⁻¹‖ ≤ (sfmZeroShift T + s.re)⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ (add_pos (sfmZeroShift_pos hT) hs) re_add_sfmZeroShift_le_norm
    simp only [Matrix.smul_apply, smul_eq_mul, ← hpow, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hinv _) hnn
  have hsn : Summable fun n ↦ ‖(((sfmZeroShift T : ℂ) + s)⁻¹ ^ (n + 1) •
      ((sfmZeroShiftMat T).map Complex.ofRealHom) ^ n) k l‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hre.summable
  rw [← hce.tsum_eq, ← hre.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm hre.summable)

/-- Entrywise nonnegativity of $(-T_{00})^{-1}$ when $T_{00}$ is invertible over $\mathbb{R}$. -/
theorem isEntrywiseNonneg_neg_inv_sfmBlock00_of_isUnit (hT : T.IsMarkovGenerator)
    (hu : IsUnit (sfmBlock00 T)) : ((-sfmBlock00 T)⁻¹).IsEntrywiseNonneg := by
  have hdet : (-sfmBlock00 T).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu.neg)
  have hcont : ContinuousAt (Inv.inv : Matrix Szero Szero ℝ → Matrix Szero Szero ℝ) (-sfmBlock00 T)
    :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hc : Continuous (fun σ : ℝ ↦ σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T) :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hlin : Tendsto (fun σ : ℝ ↦ σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)
      (𝓝[>] 0) (𝓝 (-sfmBlock00 T)) := by
    simpa [zero_smul, zero_sub] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine Matrix.isEntrywiseNonneg_of_tendsto (hcont.tendsto.comp hlin) ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact isEntrywiseNonneg_inv_sub_sfmBlock00_real_of_pos hT hσ

/-- Row-sum conservation at $s = 0$ whenever $T_{00}$ is invertible. -/
theorem neg_inv_sfmBlock00_mulVec_one_conservation (hT : T.IsMarkovGenerator)
    (hu : IsUnit (sfmBlock00 T)) :
    (-sfmBlock00 T)⁻¹ *ᵥ (sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1) = 1 := by
  have hsum : sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1 = (-sfmBlock00 T) *ᵥ 1 := by
    rw [Matrix.neg_mulVec]; exact eq_neg_of_add_eq_zero_left (sfmBlock0P_mulVec_one_add hT)
  rw [hsum, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu.neg), Matrix.one_mulVec]

end ZeroRateResolvent

section FluidGeneratorBlocks
variable {Spos Sneg Szero : Type*} [Fintype Szero] [DecidableEq Szero]
  (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)

/-- Real positive-to-positive fluid generator block $Q^{\mathbb{R}}_{++}(\sigma)$. -/
def fluidQppReal [Fintype Spos] [DecidableEq Spos] (cPos : Spos → ℝ) (σ : ℝ) :
    Matrix Spos Spos ℝ :=
  (fluidCPos cPos)⁻¹ * ((sfmBlockPP T - σ • (1 : Matrix Spos Spos ℝ)) +
    sfmBlockP0 T * (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ * sfmBlock0P T)

/-- Real positive-to-negative fluid generator block $Q^{\mathbb{R}}_{+-}(\sigma)$. -/
def fluidQpmReal [Fintype Spos] [DecidableEq Spos] (cPos : Spos → ℝ) (σ : ℝ) :
    Matrix Spos Sneg ℝ :=
  (fluidCPos cPos)⁻¹ *
    (sfmBlockPM T + sfmBlockP0 T * (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ * sfmBlock0M T)

/-- Real negative-to-negative fluid generator block $Q^{\mathbb{R}}_{--}(\sigma)$. -/
def fluidQmmReal [Fintype Sneg] [DecidableEq Sneg] (cNeg : Sneg → ℝ) (σ : ℝ) :
    Matrix Sneg Sneg ℝ :=
  (fluidAbsCNeg cNeg)⁻¹ * ((sfmBlockMM T - σ • (1 : Matrix Sneg Sneg ℝ)) +
    sfmBlockM0 T * (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ * sfmBlock0M T)

/-- Real negative-to-positive fluid generator block $Q^{\mathbb{R}}_{-+}(\sigma)$. -/
def fluidQmpReal [Fintype Sneg] [DecidableEq Sneg] (cNeg : Sneg → ℝ) (σ : ℝ) :
    Matrix Sneg Spos ℝ :=
  (fluidAbsCNeg cNeg)⁻¹ *
    (sfmBlockMP T + sfmBlockM0 T * (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ * sfmBlock0P T)

/-- Complex positive-to-positive fluid generator block $Q_{++}(s)$. -/
def fluidQpp [Fintype Spos] [DecidableEq Spos] (cPos : Spos → ℝ) (s : ℂ) :
    Matrix Spos Spos ℂ :=
  ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ *
    (((sfmBlockPP T).map Complex.ofRealHom - s • (1 : Matrix Spos Spos ℂ)) +
      (sfmBlockP0 T).map Complex.ofRealHom *
        (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ *
        (sfmBlock0P T).map Complex.ofRealHom)

/-- Complex positive-to-negative fluid generator block $Q_{+-}(s)$. -/
def fluidQpm [Fintype Spos] [DecidableEq Spos] (cPos : Spos → ℝ) (s : ℂ) :
    Matrix Spos Sneg ℂ :=
  ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ *
    ((sfmBlockPM T).map Complex.ofRealHom + (sfmBlockP0 T).map Complex.ofRealHom *
      (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ *
      (sfmBlock0M T).map Complex.ofRealHom)

/-- Complex negative-to-negative fluid generator block $Q_{--}(s)$. -/
def fluidQmm [Fintype Sneg] [DecidableEq Sneg] (cNeg : Sneg → ℝ) (s : ℂ) :
    Matrix Sneg Sneg ℂ :=
  ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ *
    (((sfmBlockMM T).map Complex.ofRealHom - s • (1 : Matrix Sneg Sneg ℂ)) +
      (sfmBlockM0 T).map Complex.ofRealHom *
        (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ *
        (sfmBlock0M T).map Complex.ofRealHom)

/-- Complex negative-to-positive fluid generator block $Q_{-+}(s)$. -/
def fluidQmp [Fintype Sneg] [DecidableEq Sneg] (cNeg : Sneg → ℝ) (s : ℂ) :
    Matrix Sneg Spos ℂ :=
  ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ *
    ((sfmBlockMP T).map Complex.ofRealHom + (sfmBlockM0 T).map Complex.ofRealHom *
      (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ *
      (sfmBlock0P T).map Complex.ofRealHom)

section FluidBlockPosAPI
variable [Fintype Spos] [DecidableEq Spos] (cPos : Spos → ℝ) (σ : ℝ) (s : ℂ)
lemma fluidQppReal_def : fluidQppReal T cPos σ = (fluidCPos cPos)⁻¹ * ((sfmBlockPP T - σ • 1) +
    sfmBlockP0 T * (σ • 1 - sfmBlock00 T)⁻¹ * sfmBlock0P T) := rfl

lemma fluidQpmReal_def : fluidQpmReal T cPos σ = (fluidCPos cPos)⁻¹ *
    (sfmBlockPM T + sfmBlockP0 T * (σ • 1 - sfmBlock00 T)⁻¹ * sfmBlock0M T) := rfl

lemma fluidQpp_def : fluidQpp T cPos s = ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ *
    (((sfmBlockPP T).map Complex.ofRealHom - s • 1) + (sfmBlockP0 T).map Complex.ofRealHom *
      (s • 1 - (sfmBlock00 T).map Complex.ofRealHom)⁻¹
        * (sfmBlock0P T).map Complex.ofRealHom) := rfl

lemma fluidQpm_def : fluidQpm T cPos s = ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ *
    ((sfmBlockPM T).map Complex.ofRealHom + (sfmBlockP0 T).map Complex.ofRealHom *
      (s • 1 - (sfmBlock00 T).map Complex.ofRealHom)⁻¹
        * (sfmBlock0M T).map Complex.ofRealHom) := rfl

@[simp, grind =] lemma fluidQppReal_map_ofReal :
    (fluidQppReal T cPos σ).map Complex.ofRealHom = fluidQpp T cPos (σ : ℂ) := by
  rw [fluidQppReal_def, fluidQpp_def]
  simp only [Matrix.map_mul, Matrix.map_nonsing_inv, map_ofReal_add, map_ofReal_sub,
    map_ofReal_smul_one]

@[simp, grind =] lemma fluidQpmReal_map_ofReal :
    (fluidQpmReal T cPos σ).map Complex.ofRealHom = fluidQpm T cPos (σ : ℂ) := by
  rw [fluidQpmReal_def, fluidQpm_def]
  simp only [Matrix.map_mul, Matrix.map_nonsing_inv, map_ofReal_add, map_ofReal_sub,
    map_ofReal_smul_one]

lemma fluidQpp_of_isEmpty [IsEmpty Szero] : fluidQpp T cPos s =
    ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ * ((sfmBlockPP T).map Complex.ofRealHom
      - s • 1) := by
  rw [fluidQpp_def, sfmBlockP0_eq_zero_of_isEmpty]; simp

lemma fluidQpm_of_isEmpty [IsEmpty Szero] : fluidQpm T cPos s =
    ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ * (sfmBlockPM T).map Complex.ofRealHom := by
  rw [fluidQpm_def, sfmBlockP0_eq_zero_of_isEmpty]; simp

lemma fluidQppReal_of_isEmpty [IsEmpty Szero] :
    fluidQppReal T cPos σ = (fluidCPos cPos)⁻¹ * (sfmBlockPP T - σ • 1) := by
  rw [fluidQppReal_def, sfmBlockP0_eq_zero_of_isEmpty]; simp

lemma fluidQpmReal_of_isEmpty [IsEmpty Szero] :
    fluidQpmReal T cPos σ = (fluidCPos cPos)⁻¹ * sfmBlockPM T := by
  rw [fluidQpmReal_def, sfmBlockP0_eq_zero_of_isEmpty]; simp
end FluidBlockPosAPI

section FluidBlockNegAPI
variable [Fintype Sneg] [DecidableEq Sneg] (cNeg : Sneg → ℝ) (σ : ℝ) (s : ℂ)
lemma fluidQmmReal_def : fluidQmmReal T cNeg σ = (fluidAbsCNeg cNeg)⁻¹ * ((sfmBlockMM T - σ • 1) +
    sfmBlockM0 T * (σ • 1 - sfmBlock00 T)⁻¹ * sfmBlock0M T) := rfl

lemma fluidQmpReal_def : fluidQmpReal T cNeg σ = (fluidAbsCNeg cNeg)⁻¹ *
    (sfmBlockMP T + sfmBlockM0 T * (σ • 1 - sfmBlock00 T)⁻¹ * sfmBlock0P T) := rfl

lemma fluidQmm_def : fluidQmm T cNeg s = ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ *
    (((sfmBlockMM T).map Complex.ofRealHom - s • 1) + (sfmBlockM0 T).map Complex.ofRealHom *
      (s • 1 - (sfmBlock00 T).map Complex.ofRealHom)⁻¹
        * (sfmBlock0M T).map Complex.ofRealHom) := rfl

lemma fluidQmp_def : fluidQmp T cNeg s = ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ *
    ((sfmBlockMP T).map Complex.ofRealHom + (sfmBlockM0 T).map Complex.ofRealHom *
      (s • 1 - (sfmBlock00 T).map Complex.ofRealHom)⁻¹
        * (sfmBlock0P T).map Complex.ofRealHom) := rfl

@[simp, grind =] lemma fluidQmmReal_map_ofReal :
    (fluidQmmReal T cNeg σ).map Complex.ofRealHom = fluidQmm T cNeg (σ : ℂ) := by
  rw [fluidQmmReal_def, fluidQmm_def]
  simp only [Matrix.map_mul, Matrix.map_nonsing_inv, map_ofReal_add, map_ofReal_sub,
    map_ofReal_smul_one]

@[simp, grind =] lemma fluidQmpReal_map_ofReal :
    (fluidQmpReal T cNeg σ).map Complex.ofRealHom = fluidQmp T cNeg (σ : ℂ) := by
  rw [fluidQmpReal_def, fluidQmp_def]
  simp only [Matrix.map_mul, Matrix.map_nonsing_inv, map_ofReal_add, map_ofReal_sub,
    map_ofReal_smul_one]

@[simp, grind =] lemma fluidQppReal_sfmDualGen :
    fluidQppReal (sfmDualGen T) (sfmDualCPos cNeg) σ = fluidQmmReal T cNeg σ := by
  rw [fluidQppReal_def, fluidQmmReal_def, fluidCPos_sfmDualCPos]; simp

@[simp, grind =] lemma fluidQpmReal_sfmDualGen :
    fluidQpmReal (sfmDualGen T) (sfmDualCPos cNeg) σ = fluidQmpReal T cNeg σ := by
  rw [fluidQpmReal_def, fluidQmpReal_def, fluidCPos_sfmDualCPos]; simp

@[simp, grind =] lemma fluidQpp_sfmDualGen :
    fluidQpp (sfmDualGen T) (sfmDualCPos cNeg) s = fluidQmm T cNeg s := by
  rw [fluidQpp_def, fluidQmm_def, fluidCPos_sfmDualCPos]; simp

@[simp, grind =] lemma fluidQpm_sfmDualGen :
    fluidQpm (sfmDualGen T) (sfmDualCPos cNeg) s = fluidQmp T cNeg s := by
  rw [fluidQpm_def, fluidQmp_def, fluidCPos_sfmDualCPos]; simp

lemma fluidQmm_of_isEmpty [IsEmpty Szero] : fluidQmm T cNeg s =
    ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ * ((sfmBlockMM T).map Complex.ofRealHom
      - s • 1) := by
  rw [← fluidQpp_sfmDualGen, fluidQpp_of_isEmpty]; simp [fluidCPos_sfmDualCPos]

lemma fluidQmp_of_isEmpty [IsEmpty Szero] : fluidQmp T cNeg s =
    ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ * (sfmBlockMP T).map Complex.ofRealHom := by
  rw [← fluidQpm_sfmDualGen, fluidQpm_of_isEmpty]; simp [fluidCPos_sfmDualCPos]

lemma fluidQmmReal_of_isEmpty [IsEmpty Szero] :
    fluidQmmReal T cNeg σ = (fluidAbsCNeg cNeg)⁻¹ * (sfmBlockMM T - σ • 1) := by
  rw [← fluidQppReal_sfmDualGen, fluidQppReal_of_isEmpty]; simp [fluidCPos_sfmDualCPos]

lemma fluidQmpReal_of_isEmpty [IsEmpty Szero] :
    fluidQmpReal T cNeg σ = (fluidAbsCNeg cNeg)⁻¹ * sfmBlockMP T := by
  rw [← fluidQpmReal_sfmDualGen, fluidQpmReal_of_isEmpty]; simp [fluidCPos_sfmDualCPos]
end FluidBlockNegAPI

section FluidBlockDualPosAPI
variable [Fintype Spos] [DecidableEq Spos] (cPos : Spos → ℝ) (σ : ℝ) (s : ℂ)
@[simp, grind =] lemma fluidQmmReal_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidQmmReal (sfmDualGen T) (sfmDualCNeg cPos) σ = fluidQppReal T cPos σ := by
  rw [fluidQmmReal_def, fluidQppReal_def, fluidAbsCNeg_sfmDualCNeg hc]; simp

@[simp, grind =] lemma fluidQmpReal_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidQmpReal (sfmDualGen T) (sfmDualCNeg cPos) σ = fluidQpmReal T cPos σ := by
  rw [fluidQmpReal_def, fluidQpmReal_def, fluidAbsCNeg_sfmDualCNeg hc]; simp

@[simp, grind =] lemma fluidQmm_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidQmm (sfmDualGen T) (sfmDualCNeg cPos) s = fluidQpp T cPos s := by
  rw [fluidQmm_def, fluidQpp_def, fluidAbsCNeg_sfmDualCNeg hc]; simp

@[simp, grind =] lemma fluidQmp_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidQmp (sfmDualGen T) (sfmDualCNeg cPos) s = fluidQpm T cPos s := by
  rw [fluidQmp_def, fluidQpm_def, fluidAbsCNeg_sfmDualCNeg hc]; simp
end FluidBlockDualPosAPI
end FluidGeneratorBlocks

section RealBlockProperties
variable {Spos Sneg Szero : Type*} [Fintype Spos] [Fintype Sneg] [Fintype Szero]
  [DecidableEq Szero] {T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {cPos : Spos → ℝ} {cNeg : Sneg → ℝ}

private lemma isEntrywiseNonneg_resolvent_of_pos_or_isUnit (hT : T.IsMarkovGenerator) {σ : ℝ}
    (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) :
    ((σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹).IsEntrywiseNonneg := by
  rcases hσ with hpos | ⟨rfl, hu⟩
  · exact isEntrywiseNonneg_inv_sub_sfmBlock00_real_of_pos hT hpos
  · simpa only [zero_smul, zero_sub] using isEntrywiseNonneg_neg_inv_sfmBlock00_of_isUnit hT hu

private lemma resolvent_conservation_of_pos_or_isUnit (hT : T.IsMarkovGenerator) {σ : ℝ}
    (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) :
    (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *ᵥ (sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1) +
      σ • ((σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *ᵥ 1) = 1 := by
  rcases hσ with hpos | ⟨rfl, hu⟩
  · exact inv_sub_sfmBlock00_real_mulVec_one_conservation hT hpos
  · simpa only [zero_smul, zero_sub,
    add_zero] using neg_inv_sfmBlock00_mulVec_one_conservation hT hu

section RealBlockPos
variable [DecidableEq Spos]

theorem isEntrywiseNonneg_fluidQpmReal (hT : T.IsMarkovGenerator)
    (hc : IsFluidRateSplit cPos cNeg) {σ : ℝ} (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) :
    (fluidQpmReal T cPos σ).IsEntrywiseNonneg := by
  rw [fluidQpmReal_def]
  exact (isEntrywiseNonneg_inv_fluidCPos hc).mul ((sfmBlockPM_isEntrywiseNonneg hT).add
    (((sfmBlockP0_isEntrywiseNonneg hT).mul
      (isEntrywiseNonneg_resolvent_of_pos_or_isUnit hT hσ)).mul (sfmBlock0M_isEntrywiseNonneg hT)))

theorem isMetzler_fluidQppReal (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {σ : ℝ} (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) :
    (fluidQppReal T cPos σ).IsMetzler := by
  intro i k hik; rw [fluidQppReal_def, inv_fluidCPos_mul_apply fun m ↦ (hc.pos m).ne']
  refine mul_nonneg (inv_nonneg.mpr (hc.pos i).le) (add_nonneg ?_ ?_)
  · simpa [hik] using (sfmBlockPP_isMetzler hT).offDiag hik
  · exact ((sfmBlockP0_isEntrywiseNonneg hT).mul
      (isEntrywiseNonneg_resolvent_of_pos_or_isUnit hT hσ)).mul (sfmBlock0P_isEntrywiseNonneg hT) i
        k

/-- Exact row-sum defect identity on $\mathcal{S}_+$. -/
theorem fluidQppReal_mulVec_one_add_fluidQpmReal_mulVec_one (hT : T.IsMarkovGenerator) {σ : ℝ}
    (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) :
    fluidQppReal T cPos σ *ᵥ 1 + fluidQpmReal T cPos σ *ᵥ 1 =
      (-σ) • ((fluidCPos cPos)⁻¹ *ᵥ
        (1 + sfmBlockP0 T *ᵥ ((σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *ᵥ 1))) := by
  have h1 : sfmBlockPP T *ᵥ 1 + sfmBlockPM T *ᵥ 1 = -(sfmBlockP0 T *ᵥ 1) :=
    eq_neg_of_add_eq_zero_left (sfmBlockPP_mulVec_one_add hT)
  have h2 := eq_sub_of_add_eq (resolvent_conservation_of_pos_or_isUnit hT hσ)
  generalize hR : (σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ = R at h2 ⊢
  rw [fluidQppReal_def, fluidQpmReal_def, hR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_add, ← Matrix.mulVec_smul]; congr 1
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hstep : (sfmBlockPP T *ᵥ 1 - σ • 1 + sfmBlockP0 T *ᵥ (R *ᵥ (sfmBlock0P T *ᵥ 1))) +
      (sfmBlockPM T *ᵥ 1 + sfmBlockP0 T *ᵥ (R *ᵥ (sfmBlock0M T *ᵥ 1))) =
      (sfmBlockPP T *ᵥ 1 + sfmBlockPM T *ᵥ 1 - σ • 1) +
        sfmBlockP0 T *ᵥ (R *ᵥ (sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1)) := by
    simp only [Matrix.mulVec_add]; abel
  rw [hstep, h1, h2, Matrix.mulVec_sub, Matrix.mulVec_smul]; ext i; simp; ring

/-- Row-sum upper bound $(Q^{\mathbb{R}}_{++}(\sigma)\mathbf{1}_+ + Q^{\mathbb{R}}_{+-}(\sigma)
\mathbf{1}_-)_i \le -\sigma\,c_+(i)^{-1}$. -/
theorem fluidQppReal_row_sum_le (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {σ : ℝ} (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) (i : Spos) :
    (fluidQppReal T cPos σ *ᵥ 1 + fluidQpmReal T cPos σ *ᵥ 1) i ≤ -σ * (cPos i)⁻¹ := by
  have hnn_σ : 0 ≤ σ := hσ.elim (fun h ↦ h.le) (fun h ↦ h.1.ge)
  have hcorr : 0 ≤ (sfmBlockP0 T *ᵥ ((σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *ᵥ 1)) i :=
    (sfmBlockP0_isEntrywiseNonneg hT).mulVec_nonneg
      ((isEntrywiseNonneg_resolvent_of_pos_or_isUnit hT hσ).mulVec_nonneg (fun _ ↦ zero_le_one)) i
  have hmul : 0 ≤ σ * ((cPos i)⁻¹ *
      (sfmBlockP0 T *ᵥ ((σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *ᵥ 1)) i) :=
    mul_nonneg hnn_σ (mul_nonneg (inv_nonneg.mpr (hc.pos i).le) hcorr)
  rw [fluidQppReal_mulVec_one_add_fluidQpmReal_mulVec_one hT hσ, Pi.smul_apply, smul_eq_mul,
    inv_fluidCPos fun m ↦ (hc.pos m).ne', Matrix.mulVec_diagonal]
  simp only [Pi.add_apply, Pi.one_apply]; linarith

/-- Diagonal upper bound $Q^{\mathbb{R}}_{++}(\sigma)_{ii} \le -\sigma\,c_+(i)^{-1}$. -/
theorem fluidQppReal_diag_le_neg_div (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {σ : ℝ} (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) (i : Spos) :
    fluidQppReal T cPos σ i i ≤ -σ * (cPos i)⁻¹ := by
  have hsplit : fluidQppReal T cPos σ i i + ∑ k ∈ Finset.univ.erase i, fluidQppReal T cPos σ i k =
      (fluidQppReal T cPos σ *ᵥ 1) i := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase i, fluidQppReal T cPos σ i k :=
    Finset.sum_nonneg fun k hk
      ↦ (isMetzler_fluidQppReal hT hc hσ).offDiag (Finset.ne_of_mem_erase hk).symm
  have hpm := (isEntrywiseNonneg_fluidQpmReal hT hc hσ).mulVec_nonneg (fun _ ↦ zero_le_one) i
  have hrow := fluidQppReal_row_sum_le hT hc hσ i
  have hpm' : 0 ≤ (fluidQpmReal T cPos σ *ᵥ 1) i := hpm
  rw [Pi.add_apply] at hrow
  linarith
end RealBlockPos

section RealBlockNeg
variable [DecidableEq Sneg]
theorem isEntrywiseNonneg_fluidQmpReal (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {σ : ℝ} (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) :
    (fluidQmpReal T cNeg σ).IsEntrywiseNonneg := by
  rw [← fluidQpmReal_sfmDualGen]
  exact isEntrywiseNonneg_fluidQpmReal ((isMarkovGenerator_sfmDualGen_iff T).mpr hT) hc.dual hσ

theorem isMetzler_fluidQmmReal (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {σ : ℝ} (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) : (fluidQmmReal T cNeg σ).IsMetzler := by
  rw [← fluidQppReal_sfmDualGen]
  exact isMetzler_fluidQppReal ((isMarkovGenerator_sfmDualGen_iff T).mpr hT) hc.dual hσ

/-- Exact row-sum defect identity on $\mathcal{S}_-$. -/
theorem fluidQmmReal_mulVec_one_add_fluidQmpReal_mulVec_one (hT : T.IsMarkovGenerator) {σ : ℝ}
    (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) :
    fluidQmmReal T cNeg σ *ᵥ 1 + fluidQmpReal T cNeg σ *ᵥ 1 =
      (-σ) • ((fluidAbsCNeg cNeg)⁻¹ *ᵥ
        (1 + sfmBlockM0 T *ᵥ ((σ • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *ᵥ 1))) := by
  rw [← fluidQppReal_sfmDualGen, ← fluidQpmReal_sfmDualGen]
  exact fluidQppReal_mulVec_one_add_fluidQpmReal_mulVec_one
    ((isMarkovGenerator_sfmDualGen_iff T).mpr hT) hσ

/-- Row-sum upper bound $(Q^{\mathbb{R}}_{--}(\sigma)\mathbf{1}_- + Q^{\mathbb{R}}_{-+}(\sigma)
\mathbf{1}_+)_j \le -\sigma\,|c_-(j)|^{-1}$. -/
theorem fluidQmmReal_row_sum_le (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {σ : ℝ} (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) (j : Sneg) :
    (fluidQmmReal T cNeg σ *ᵥ 1 + fluidQmpReal T cNeg σ *ᵥ 1) j ≤ -σ * |cNeg j|⁻¹ := by
  rw [← fluidQppReal_sfmDualGen, ← fluidQpmReal_sfmDualGen]
  exact fluidQppReal_row_sum_le ((isMarkovGenerator_sfmDualGen_iff T).mpr hT) hc.dual hσ j

/-- Diagonal upper bound $Q^{\mathbb{R}}_{--}(\sigma)_{jj} \le -\sigma\,|c_-(j)|^{-1}$. -/
theorem fluidQmmReal_diag_le_neg_div (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {σ : ℝ} (hσ : 0 < σ ∨ (σ = 0 ∧ IsUnit (sfmBlock00 T))) (j : Sneg) :
    fluidQmmReal T cNeg σ j j ≤ -σ * |cNeg j|⁻¹ := by
  rw [← fluidQppReal_sfmDualGen]
  exact fluidQppReal_diag_le_neg_div ((isMarkovGenerator_sfmDualGen_iff T).mpr hT) hc.dual hσ j
end RealBlockNeg
end RealBlockProperties

section ComplexBlockDomination
variable {Spos Sneg Szero : Type*}
  (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)

/-- Shifted diagonal rate $d_i^+(s) = c_+(i)^{-1}(s - T_{++}(i, i))$ for $\mathcal{S}_+$. -/
def fluidDiagShiftPos (cPos : Spos → ℝ) (s : ℂ) (i : Spos) : ℂ :=
  ((cPos i : ℂ))⁻¹ * (s - Complex.ofReal (sfmBlockPP T i i))

/-- Shifted diagonal rate $d_j^-(s) = |c_-(j)|^{-1}(s - T_{--}(j, j))$ for $\mathcal{S}_-$. -/
def fluidDiagShiftNeg (cNeg : Sneg → ℝ) (s : ℂ) (j : Sneg) : ℂ :=
  (((|cNeg j| : ℝ) : ℂ))⁻¹ * (s - Complex.ofReal (sfmBlockMM T j j))

lemma fluidDiagShiftPos_def (cPos : Spos → ℝ) (s : ℂ) (i : Spos) :
    fluidDiagShiftPos T cPos s i = ((cPos i : ℂ))⁻¹ * (s - Complex.ofReal (sfmBlockPP T i i)) := rfl

lemma fluidDiagShiftNeg_def (cNeg : Sneg → ℝ) (s : ℂ) (j : Sneg) : fluidDiagShiftNeg T cNeg s j =
    (((|cNeg j| : ℝ) : ℂ))⁻¹ * (s - Complex.ofReal (sfmBlockMM T j j)) := rfl

@[simp, grind =] lemma re_fluidDiagShiftPos (cPos : Spos → ℝ) (s : ℂ) (i : Spos) :
    (fluidDiagShiftPos T cPos s i).re = (cPos i)⁻¹ * (s.re - sfmBlockPP T i i) := by
  rw [fluidDiagShiftPos_def, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul,
    sub_zero]

@[simp, grind =] lemma re_fluidDiagShiftNeg (cNeg : Sneg → ℝ) (s : ℂ) (j : Sneg) :
    (fluidDiagShiftNeg T cNeg s j).re = |cNeg j|⁻¹ * (s.re - sfmBlockMM T j j) := by
  rw [fluidDiagShiftNeg_def, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul,
    sub_zero]

@[simp, grind =] lemma fluidDiagShiftPos_ofReal (cPos : Spos → ℝ) (σ : ℝ) (i : Spos) :
    fluidDiagShiftPos T cPos (σ : ℂ) i = (((cPos i)⁻¹ * (σ - sfmBlockPP T i i) : ℝ) : ℂ) := by
  simp [fluidDiagShiftPos_def]

@[simp, grind =] lemma fluidDiagShiftNeg_ofReal (cNeg : Sneg → ℝ) (σ : ℝ) (j : Sneg) :
    fluidDiagShiftNeg T cNeg (σ : ℂ) j = (((|cNeg j|⁻¹ * (σ - sfmBlockMM T j j) : ℝ) : ℂ)) := by
  simp [fluidDiagShiftNeg_def]

@[simp, grind =] lemma fluidDiagShiftPos_sfmDualGen (cNeg : Sneg → ℝ) (s : ℂ) (j : Sneg) :
    fluidDiagShiftPos (sfmDualGen T) (sfmDualCPos cNeg) s j = fluidDiagShiftNeg T cNeg s j := rfl

@[simp, grind =] lemma fluidDiagShiftNeg_sfmDualGen {cPos : Spos → ℝ} (hc : ∀ i, 0 ≤ cPos i)
    (s : ℂ) (i : Spos) :
    fluidDiagShiftNeg (sfmDualGen T) (sfmDualCNeg cPos) s i = fluidDiagShiftPos T cPos s i := by
  simp [fluidDiagShiftNeg_def, fluidDiagShiftPos_def, abs_of_nonneg (hc i)]

variable [Fintype Spos] [Fintype Sneg] [Fintype Szero] {T} {cPos : Spos → ℝ} {cNeg : Sneg → ℝ}

lemma re_fluidDiagShiftPos_pos (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {s : ℂ} (hs : 0 < s.re) (i : Spos) : 0 < (fluidDiagShiftPos T cPos s i).re := by
  rw [re_fluidDiagShiftPos]
  exact mul_pos (inv_pos.mpr (hc.pos i)) (by linarith [sfmBlockPP_diag_nonpos hT i])

lemma re_fluidDiagShiftNeg_pos (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {s : ℂ} (hs : 0 < s.re) (j : Sneg) : 0 < (fluidDiagShiftNeg T cNeg s j).re := by
  rw [re_fluidDiagShiftNeg]
  exact mul_pos (inv_pos.mpr (abs_pos.mpr (hc.neg j).ne))
    (by linarith [sfmBlockMM_diag_nonpos hT j])

variable [DecidableEq Szero]

private lemma norm_schur_triple_le {m n : Type*} (hT : T.IsMarkovGenerator) {s : ℂ}
    (hs : 0 < s.re) {A : Matrix m Szero ℝ} {B : Matrix Szero n ℝ} (hA : A.IsEntrywiseNonneg)
    (hB : B.IsEntrywiseNonneg) (i : m) (j : n) :
    ‖(A.map Complex.ofRealHom *
        (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ *
        B.map Complex.ofRealHom) i j‖ ≤
      (A * (s.re • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ * B) i j := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB l j)]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _
    ↦ ?_)) (hB l j)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i k)]
  exact mul_le_mul_of_nonneg_left (norm_inv_sub_sfmBlock00_apply_le hT hs k l) (hA i k)

section ComplexDomPos
variable [DecidableEq Spos]

theorem norm_fluidQpm_apply_le (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {s : ℂ} (hs : 0 < s.re) (i : Spos) (j : Sneg) :
    ‖fluidQpm T cPos s i j‖ ≤ fluidQpmReal T cPos s.re i j := by
  rw [fluidQpm_def, map_ofReal_inv_fluidCPos_mul_apply fun m ↦ (hc.pos m).ne', fluidQpmReal_def,
    inv_fluidCPos_mul_apply fun m ↦ (hc.pos m).ne', Matrix.add_apply, Matrix.add_apply, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (hc.pos i).le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ (norm_schur_triple_le
    hT hs (sfmBlockP0_isEntrywiseNonneg hT) (sfmBlock0M_isEntrywiseNonneg hT) i j)))
    (inv_nonneg.mpr (hc.pos i).le)
  simpa using (abs_of_nonneg (sfmBlockPM_isEntrywiseNonneg hT i j)).le

theorem norm_fluidQpp_apply_le_of_ne (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {s : ℂ} (hs : 0 < s.re) {i k : Spos} (hik : i ≠ k) :
    ‖fluidQpp T cPos s i k‖ ≤ fluidQppReal T cPos s.re i k := by
  rw [fluidQpp_def, map_ofReal_inv_fluidCPos_mul_apply fun m ↦ (hc.pos m).ne', fluidQppReal_def,
    inv_fluidCPos_mul_apply fun m ↦ (hc.pos m).ne', Matrix.add_apply, Matrix.add_apply, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (hc.pos i).le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ (norm_schur_triple_le
    hT hs (sfmBlockP0_isEntrywiseNonneg hT) (sfmBlock0P_isEntrywiseNonneg hT) i k)))
    (inv_nonneg.mpr (hc.pos i).le)
  simpa [hik] using (abs_of_nonneg ((sfmBlockPP_isMetzler hT).offDiag hik)).le

/-- Shifted complex diagonal domination $|Q_{++}(s)_{ii} + d_i^+(s)| \le
Q^{\mathbb{R}}_{++}(\mathrm{Re}\,s)_{ii} + d_i^+(\mathrm{Re}\,s)$. -/
theorem norm_fluidQpp_diag_add_shift_le (hT : T.IsMarkovGenerator)
    (hc : IsFluidRateSplit cPos cNeg) {s : ℂ} (hs : 0 < s.re) (i : Spos) :
    ‖fluidQpp T cPos s i i + fluidDiagShiftPos T cPos s i‖ ≤
      fluidQppReal T cPos s.re i i + (fluidDiagShiftPos T cPos s i).re := by
  have hC : fluidQpp T cPos s i i + fluidDiagShiftPos T cPos s i =
      ((cPos i : ℂ))⁻¹ * (((sfmBlockP0 T).map Complex.ofRealHom *
        (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ *
        (sfmBlock0P T).map Complex.ofRealHom) i i) := by
    rw [fluidQpp_def, map_ofReal_inv_fluidCPos_mul_apply fun m ↦ (hc.pos m).ne',
      fluidDiagShiftPos_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
  have hR : fluidQppReal T cPos s.re i i + (fluidDiagShiftPos T cPos s i).re =
      (cPos i)⁻¹ * ((sfmBlockP0 T * (s.re • (1 : Matrix Szero Szero ℝ) - sfmBlock00 T)⁻¹ *
        sfmBlock0P T) i i) := by
    rw [fluidQppReal_def, inv_fluidCPos_mul_apply fun m ↦ (hc.pos m).ne', re_fluidDiagShiftPos]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]; ring
  rw [hC, hR, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hc.pos i).le]
  exact mul_le_mul_of_nonneg_left (norm_schur_triple_le hT hs (sfmBlockP0_isEntrywiseNonneg hT)
    (sfmBlock0P_isEntrywiseNonneg hT) i i) (inv_nonneg.mpr (hc.pos i).le)
end ComplexDomPos

section ComplexDomNeg
variable [DecidableEq Sneg]
theorem norm_fluidQmp_apply_le (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {s : ℂ} (hs : 0 < s.re) (j : Sneg) (i : Spos) :
    ‖fluidQmp T cNeg s j i‖ ≤ fluidQmpReal T cNeg s.re j i := by
  rw [← fluidQpm_sfmDualGen, ← fluidQpmReal_sfmDualGen]
  exact norm_fluidQpm_apply_le ((isMarkovGenerator_sfmDualGen_iff T).mpr hT) hc.dual hs j i

theorem norm_fluidQmm_apply_le_of_ne (hT : T.IsMarkovGenerator) (hc : IsFluidRateSplit cPos cNeg)
    {s : ℂ} (hs : 0 < s.re) {j l : Sneg} (hjl : j ≠ l) :
    ‖fluidQmm T cNeg s j l‖ ≤ fluidQmmReal T cNeg s.re j l := by
  rw [← fluidQpp_sfmDualGen, ← fluidQppReal_sfmDualGen]
  exact norm_fluidQpp_apply_le_of_ne ((isMarkovGenerator_sfmDualGen_iff T).mpr hT) hc.dual hs hjl

/-- Shifted complex diagonal domination $|Q_{--}(s)_{jj} + d_j^-(s)| \le
Q^{\mathbb{R}}_{--}(\mathrm{Re}\,s)_{jj} + d_j^-(\mathrm{Re}\,s)$. -/
theorem norm_fluidQmm_diag_add_shift_le (hT : T.IsMarkovGenerator)
    (hc : IsFluidRateSplit cPos cNeg) {s : ℂ} (hs : 0 < s.re) (j : Sneg) :
    ‖fluidQmm T cNeg s j j + fluidDiagShiftNeg T cNeg s j‖ ≤
      fluidQmmReal T cNeg s.re j j + (fluidDiagShiftNeg T cNeg s j).re := by
  rw [← fluidQpp_sfmDualGen, ← fluidQppReal_sfmDualGen, ← fluidDiagShiftPos_sfmDualGen]
  exact norm_fluidQpp_diag_add_shift_le ((isMarkovGenerator_sfmDualGen_iff T).mpr hT) hc.dual hs j
end ComplexDomNeg
end ComplexBlockDomination

section AuxiliaryAndRiccati
variable {Spos Sneg Szero : Type*} [Fintype Szero] [DecidableEq Szero]
  (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)

/-- Auxiliary matrix $D(s; \Psi) = Q_{--}(s) + Q_{-+}(s)\Psi$. -/
def fluidDOf [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg] (cNeg : Sneg → ℝ)
    (s : ℂ) (Ψ : Matrix Spos Sneg ℂ) : Matrix Sneg Sneg ℂ :=
  fluidQmm T cNeg s + fluidQmp T cNeg s * Ψ

/-- Auxiliary matrix $U(s; \Xi) = Q_{++}(s) + Q_{+-}(s)\Xi$. -/
def fluidUOf [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] (cPos : Spos → ℝ)
    (s : ℂ) (Ξ : Matrix Sneg Spos ℂ) : Matrix Spos Spos ℂ :=
  fluidQpp T cPos s + fluidQpm T cPos s * Ξ

/-- Auxiliary matrix $K(s; \Psi) = Q_{++}(s) + \Psi Q_{-+}(s)$. -/
def fluidKOf [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (s : ℂ) (Ψ : Matrix Spos Sneg ℂ) : Matrix Spos Spos ℂ :=
  fluidQpp T cPos s + Ψ * fluidQmp T cNeg s

/-- Auxiliary matrix $J(s; \Xi) = Q_{--}(s) + \Xi Q_{+-}(s)$. -/
def fluidJOf [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (s : ℂ) (Ξ : Matrix Sneg Spos ℂ) : Matrix Sneg Sneg ℂ :=
  fluidQmm T cNeg s + Ξ * fluidQpm T cPos s

/-- Real auxiliary matrix $D_{\mathbb{R}}(\sigma; \Psi)$. -/
def fluidDOfReal [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg] (cNeg : Sneg → ℝ)
    (σ : ℝ) (Ψ : Matrix Spos Sneg ℝ) : Matrix Sneg Sneg ℝ :=
  fluidQmmReal T cNeg σ + fluidQmpReal T cNeg σ * Ψ

/-- Real auxiliary matrix $U_{\mathbb{R}}(\sigma; \Xi)$. -/
def fluidUOfReal [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] (cPos : Spos → ℝ)
    (σ : ℝ) (Ξ : Matrix Sneg Spos ℝ) : Matrix Spos Spos ℝ :=
  fluidQppReal T cPos σ + fluidQpmReal T cPos σ * Ξ

/-- Real auxiliary matrix $K_{\mathbb{R}}(\sigma; \Psi)$. -/
def fluidKOfReal [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (σ : ℝ) (Ψ : Matrix Spos Sneg ℝ) : Matrix Spos Spos ℝ :=
  fluidQppReal T cPos σ + Ψ * fluidQmpReal T cNeg σ

/-- Real auxiliary matrix $J_{\mathbb{R}}(\sigma; \Xi)$. -/
def fluidJOfReal [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (σ : ℝ) (Ξ : Matrix Sneg Spos ℝ) : Matrix Sneg Sneg ℝ :=
  fluidQmmReal T cNeg σ + Ξ * fluidQpmReal T cPos σ

section RiccatiDefs
variable [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
/-- Complex fluid Riccati residual $\mathcal{R}_s(\Psi)$. -/
def sfmRiccatiResidual (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (s : ℂ)
    (Ψ : Matrix Spos Sneg ℂ) : Matrix Spos Sneg ℂ :=
  fluidQpm T cPos s + fluidQpp T cPos s * Ψ + Ψ * fluidQmm T cNeg s + Ψ * fluidQmp T cNeg s * Ψ

/-- Real fluid Riccati residual $\mathcal{R}^{\mathbb{R}}_\sigma(\Psi)$. -/
def sfmRiccatiResidualReal (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (σ : ℝ)
    (Ψ : Matrix Spos Sneg ℝ) : Matrix Spos Sneg ℝ :=
  fluidQpmReal T cPos σ + fluidQppReal T cPos σ * Ψ + Ψ * fluidQmmReal T cNeg σ +
    Ψ * fluidQmpReal T cNeg σ * Ψ

/-- Solution predicate $\mathcal{R}_s(\Psi) = 0$. -/
def IsFluidRiccatiSol (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (s : ℂ) (Ψ : Matrix Spos Sneg ℂ) : Prop :=
  sfmRiccatiResidual T cPos cNeg s Ψ = 0

/-- Dual solution predicate $\mathcal{R}_s^\sharp(\Xi) = 0$. -/
def IsFluidDualRiccatiSol (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (s : ℂ) (Ξ : Matrix Sneg Spos ℂ) :
  Prop :=
  fluidQmp T cNeg s + fluidQmm T cNeg s * Ξ + Ξ * fluidQpp T cPos s + Ξ * fluidQpm T cPos s * Ξ = 0

/-- Real solution predicate $\mathcal{R}^{\mathbb{R}}_\sigma(\Psi) = 0$. -/
def IsFluidRiccatiSolReal (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (σ : ℝ) (Ψ : Matrix Spos Sneg ℝ) :
    Prop := sfmRiccatiResidualReal T cPos cNeg σ Ψ = 0

/-- Dual real solution predicate $\mathcal{R}^{\mathbb{R}, \sharp}_\sigma(\Xi) = 0$. -/
def IsFluidDualRiccatiSolReal (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (σ : ℝ) (Ξ : Matrix Sneg Spos ℝ) :
    Prop :=
  fluidQmpReal T cNeg σ + fluidQmmReal T cNeg σ * Ξ + Ξ * fluidQppReal T cPos σ +
    Ξ * fluidQpmReal T cPos σ * Ξ = 0
end RiccatiDefs

section AuxiliaryDUNegAPI
variable [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg] (cNeg : Sneg → ℝ) (σ : ℝ) (s : ℂ)
  (Ψ : Matrix Spos Sneg ℂ) (ΨR : Matrix Spos Sneg ℝ)
lemma fluidDOf_def : fluidDOf T cNeg s Ψ = fluidQmm T cNeg s + fluidQmp T cNeg s * Ψ := rfl

lemma fluidDOfReal_def :
    fluidDOfReal T cNeg σ ΨR = fluidQmmReal T cNeg σ + fluidQmpReal T cNeg σ * ΨR := rfl

@[simp, grind =] lemma fluidDOfReal_map_ofReal : (fluidDOfReal T cNeg σ ΨR).map Complex.ofRealHom =
    fluidDOf T cNeg (σ : ℂ) (ΨR.map Complex.ofRealHom) := by
  simp [fluidDOfReal_def, fluidDOf_def, map_ofReal_add, Matrix.map_mul]

@[simp, grind =] lemma fluidUOf_sfmDualGen :
    fluidUOf (sfmDualGen T) (sfmDualCPos cNeg) s Ψ = fluidDOf T cNeg s Ψ := by
  change fluidQpp (sfmDualGen T) (sfmDualCPos cNeg) s +
      fluidQpm (sfmDualGen T) (sfmDualCPos cNeg) s * Ψ =
    fluidQmm T cNeg s + fluidQmp T cNeg s * Ψ
  simp

@[simp, grind =] lemma fluidUOfReal_sfmDualGen :
    fluidUOfReal (sfmDualGen T) (sfmDualCPos cNeg) σ ΨR = fluidDOfReal T cNeg σ ΨR := by
  rw [fluidDOfReal_def]; rfl
end AuxiliaryDUNegAPI

section AuxiliaryDUPosAPI
variable [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] (cPos : Spos → ℝ) (σ : ℝ) (s : ℂ)
  (Ξ : Matrix Sneg Spos ℂ) (ΞR : Matrix Sneg Spos ℝ)
lemma fluidUOf_def : fluidUOf T cPos s Ξ = fluidQpp T cPos s + fluidQpm T cPos s * Ξ := rfl

lemma fluidUOfReal_def :
    fluidUOfReal T cPos σ ΞR = fluidQppReal T cPos σ + fluidQpmReal T cPos σ * ΞR := rfl

@[simp, grind =] lemma fluidUOfReal_map_ofReal : (fluidUOfReal T cPos σ ΞR).map Complex.ofRealHom =
    fluidUOf T cPos (σ : ℂ) (ΞR.map Complex.ofRealHom) := by
  simp [fluidUOfReal_def, fluidUOf_def, map_ofReal_add, Matrix.map_mul]

@[simp, grind =] lemma fluidDOf_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidDOf (sfmDualGen T) (sfmDualCNeg cPos) s Ξ = fluidUOf T cPos s Ξ := by
  simp [fluidDOf_def, fluidUOf_def, hc]

@[simp, grind =] lemma fluidDOfReal_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidDOfReal (sfmDualGen T) (sfmDualCNeg cPos) σ ΞR = fluidUOfReal T cPos σ ΞR := by
  simp [fluidDOfReal_def, fluidUOfReal_def, hc]
end AuxiliaryDUPosAPI

section AuxiliaryFullAPI
variable [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg] (cPos : Spos → ℝ)
  (cNeg : Sneg → ℝ) (σ : ℝ) (s : ℂ) (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ)
  (ΨR : Matrix Spos Sneg ℝ) (ΞR : Matrix Sneg Spos ℝ)
lemma fluidKOf_def : fluidKOf T cPos cNeg s Ψ = fluidQpp T cPos s + Ψ * fluidQmp T cNeg s := rfl

lemma fluidJOf_def : fluidJOf T cPos cNeg s Ξ = fluidQmm T cNeg s + Ξ * fluidQpm T cPos s := rfl

lemma fluidKOfReal_def :
    fluidKOfReal T cPos cNeg σ ΨR = fluidQppReal T cPos σ + ΨR * fluidQmpReal T cNeg σ := rfl

lemma fluidJOfReal_def :
    fluidJOfReal T cPos cNeg σ ΞR = fluidQmmReal T cNeg σ + ΞR * fluidQpmReal T cPos σ := rfl

lemma sfmRiccatiResidual_def : sfmRiccatiResidual T cPos cNeg s Ψ =
    fluidQpm T cPos s + fluidQpp T cPos s * Ψ + Ψ * fluidQmm T cNeg s + Ψ * fluidQmp T cNeg s * Ψ :=
  rfl

lemma sfmRiccatiResidualReal_def : sfmRiccatiResidualReal T cPos cNeg σ ΨR =
    fluidQpmReal T cPos σ + fluidQppReal T cPos σ * ΨR + ΨR * fluidQmmReal T cNeg σ +
      ΨR * fluidQmpReal T cNeg σ * ΨR := rfl

lemma isFluidRiccatiSol_iff :
    IsFluidRiccatiSol T cPos cNeg s Ψ ↔ sfmRiccatiResidual T cPos cNeg s Ψ = 0 := Iff.rfl

lemma isFluidDualRiccatiSol_iff : IsFluidDualRiccatiSol T cPos cNeg s Ξ ↔
    fluidQmp T cNeg s + fluidQmm T cNeg s * Ξ + Ξ * fluidQpp T cPos s
      + Ξ * fluidQpm T cPos s * Ξ = 0 :=
  Iff.rfl

lemma isFluidRiccatiSolReal_iff :
    IsFluidRiccatiSolReal T cPos cNeg σ ΨR ↔ sfmRiccatiResidualReal T cPos cNeg σ ΨR = 0 := Iff.rfl

lemma isFluidDualRiccatiSolReal_iff : IsFluidDualRiccatiSolReal T cPos cNeg σ ΞR ↔
    fluidQmpReal T cNeg σ + fluidQmmReal T cNeg σ * ΞR + ΞR * fluidQppReal T cPos σ +
      ΞR * fluidQpmReal T cPos σ * ΞR = 0 := Iff.rfl

@[simp, grind =] lemma fluidKOfReal_map_ofReal : (fluidKOfReal T cPos cNeg σ ΨR).map
  Complex.ofRealHom =
    fluidKOf T cPos cNeg (σ : ℂ) (ΨR.map Complex.ofRealHom) := by
  simp [fluidKOfReal_def, fluidKOf_def, map_ofReal_add, Matrix.map_mul]

@[simp, grind =] lemma fluidJOfReal_map_ofReal : (fluidJOfReal T cPos cNeg σ ΞR).map
  Complex.ofRealHom =
    fluidJOf T cPos cNeg (σ : ℂ) (ΞR.map Complex.ofRealHom) := by
  simp [fluidJOfReal_def, fluidJOf_def, map_ofReal_add, Matrix.map_mul]

@[simp, grind =] lemma sfmRiccatiResidualReal_map_ofReal :
    (sfmRiccatiResidualReal T cPos cNeg σ ΨR).map Complex.ofRealHom =
      sfmRiccatiResidual T cPos cNeg (σ : ℂ) (ΨR.map Complex.ofRealHom) := by
  simp [sfmRiccatiResidualReal_def, sfmRiccatiResidual_def, map_ofReal_add, Matrix.map_mul]

@[simp, grind =] lemma fluidKOf_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidKOf (sfmDualGen T) (sfmDualCPos cNeg) (sfmDualCNeg cPos) s Ξ
      = fluidJOf T cPos cNeg s Ξ := by
  simp [fluidKOf_def, fluidJOf_def, hc]

@[simp, grind =] lemma fluidJOf_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidJOf (sfmDualGen T) (sfmDualCPos cNeg) (sfmDualCNeg cPos) s Ψ
      = fluidKOf T cPos cNeg s Ψ := by
  simp [fluidJOf_def, fluidKOf_def, hc]

@[simp, grind =] lemma fluidKOfReal_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidKOfReal (sfmDualGen T) (sfmDualCPos cNeg) (sfmDualCNeg cPos) σ ΞR =
      fluidJOfReal T cPos cNeg σ ΞR := by simp [fluidKOfReal_def, fluidJOfReal_def, hc]

@[simp, grind =] lemma fluidJOfReal_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    fluidJOfReal (sfmDualGen T) (sfmDualCPos cNeg) (sfmDualCNeg cPos) σ ΨR =
      fluidKOfReal T cPos cNeg σ ΨR := by simp [fluidJOfReal_def, fluidKOfReal_def, hc]

@[simp, grind =] lemma isFluidRiccatiSol_map_ofReal_iff :
    IsFluidRiccatiSol T cPos cNeg (σ : ℂ) (ΨR.map Complex.ofRealHom) ↔
      IsFluidRiccatiSolReal T cPos cNeg σ ΨR := by
  rw [isFluidRiccatiSol_iff, ← sfmRiccatiResidualReal_map_ofReal, isFluidRiccatiSolReal_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j; simpa [Complex.ofRealHom_eq_coe] using congr_fun (congr_fun h i) j

@[simp, grind =] lemma isFluidDualRiccatiSol_iff_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    IsFluidDualRiccatiSol T cPos cNeg s Ξ ↔
      IsFluidRiccatiSol (sfmDualGen T) (sfmDualCPos cNeg) (sfmDualCNeg cPos) s Ξ := by
  simp [isFluidDualRiccatiSol_iff, isFluidRiccatiSol_iff, sfmRiccatiResidual_def, hc]

@[simp, grind =] lemma isFluidDualRiccatiSolReal_iff_sfmDualGen (hc : ∀ i, 0 ≤ cPos i) :
    IsFluidDualRiccatiSolReal T cPos cNeg σ ΞR ↔
      IsFluidRiccatiSolReal (sfmDualGen T) (sfmDualCPos cNeg) (sfmDualCNeg cPos) σ ΞR := by
  simp [isFluidDualRiccatiSolReal_iff, isFluidRiccatiSolReal_iff, sfmRiccatiResidualReal_def, hc]

lemma isFluidDualRiccatiSol_map_ofReal_iff (hc : ∀ i, 0 ≤ cPos i) :
    IsFluidDualRiccatiSol T cPos cNeg (σ : ℂ) (ΞR.map Complex.ofRealHom) ↔
      IsFluidDualRiccatiSolReal T cPos cNeg σ ΞR := by
  rw [isFluidDualRiccatiSol_iff_sfmDualGen (hc := hc), isFluidRiccatiSol_map_ofReal_iff,
    ← isFluidDualRiccatiSolReal_iff_sfmDualGen (hc := hc)]
end AuxiliaryFullAPI

/-- Factored real identity for $K_{\mathbb{R}}(\sigma; \Psi)(\mathbf{1}_+ - \Psi\mathbf{1}_-)$. -/
theorem IsFluidRiccatiSolReal.fluidKOfReal_mulVec_one_sub
    {T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ} [Fintype Spos]
    [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg] {cPos : Spos → ℝ} {cNeg : Sneg → ℝ}
    {σ : ℝ} {Ψ : Matrix Spos Sneg ℝ} (hΨ : IsFluidRiccatiSolReal T cPos cNeg σ Ψ) :
    fluidKOfReal T cPos cNeg σ Ψ *ᵥ (1 - Ψ *ᵥ 1) =
      (fluidQppReal T cPos σ *ᵥ 1 + fluidQpmReal T cPos σ *ᵥ 1) +
        Ψ *ᵥ (fluidQmmReal T cNeg σ *ᵥ 1 + fluidQmpReal T cNeg σ *ᵥ 1) := by
  rw [isFluidRiccatiSolReal_iff, sfmRiccatiResidualReal_def] at hΨ
  have hsum : (fluidQpmReal T cPos σ + Ψ * fluidQmmReal T cNeg σ) +
      (fluidQppReal T cPos σ * Ψ + Ψ * fluidQmpReal T cNeg σ * Ψ) = 0 := by rw [← hΨ]; abel
  calc fluidKOfReal T cPos cNeg σ Ψ *ᵥ (1 - Ψ *ᵥ 1)
      = fluidQppReal T cPos σ *ᵥ 1 + (Ψ * fluidQmpReal T cNeg σ) *ᵥ 1 -
          (fluidQppReal T cPos σ * Ψ + Ψ * fluidQmpReal T cNeg σ * Ψ) *ᵥ 1 := by
        simp only [fluidKOfReal_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.add_mulVec,
          Matrix.add_mul]
    _ = (fluidQppReal T cPos σ *ᵥ 1 + fluidQpmReal T cPos σ *ᵥ 1) +
          Ψ *ᵥ (fluidQmmReal T cNeg σ *ᵥ 1 + fluidQmpReal T cNeg σ *ᵥ 1) := by
        rw [eq_neg_of_add_eq_zero_right hsum, Matrix.neg_mulVec, sub_neg_eq_add]
        simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel

end AuxiliaryAndRiccati

/-! ### 4. Two-phase on--off stochastic fluid witness -/

section TwoPhaseWitness

/-- Two-phase on--off Markov generator $T(a,
  b) = \begin{pmatrix} -a & a \\ b & -b \end{pmatrix}$. -/
def twoPhaseGen (a b : ℝ) : Matrix ((Unit ⊕ Unit) ⊕ Empty) ((Unit ⊕ Unit) ⊕ Empty) ℝ :=
  Matrix.of fun x y ↦ match x, y with
    | .inl (.inl _), .inl (.inl _) => -a | .inl (.inl _), .inl (.inr _) => a
    | .inl (.inr _), .inl (.inl _) => b  | .inl (.inr _), .inl (.inr _) => -b
    | _, _ => 0

lemma twoPhaseGen_def (a b : ℝ) : twoPhaseGen a b = Matrix.of fun x y ↦ match x, y with
    | .inl (.inl _), .inl (.inl _) => -a | .inl (.inl _), .inl (.inr _) => a
    | .inl (.inr _), .inl (.inl _) => b  | .inl (.inr _), .inl (.inr _) => -b
    | _, _ => 0 := rfl

@[simp, grind =] lemma twoPhaseGen_pos_pos (a b : ℝ) (i j : Unit) :
    twoPhaseGen a b (.inl (.inl i)) (.inl (.inl j)) = -a := rfl

@[simp, grind =] lemma twoPhaseGen_pos_neg (a b : ℝ) (i j : Unit) :
    twoPhaseGen a b (.inl (.inl i)) (.inl (.inr j)) = a := rfl

@[simp, grind =] lemma twoPhaseGen_neg_pos (a b : ℝ) (i j : Unit) :
    twoPhaseGen a b (.inl (.inr i)) (.inl (.inl j)) = b := rfl

@[simp, grind =] lemma twoPhaseGen_neg_neg (a b : ℝ) (i j : Unit) :
    twoPhaseGen a b (.inl (.inr i)) (.inl (.inr j)) = -b := rfl

theorem isMarkovGenerator_twoPhaseGen {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (twoPhaseGen a b).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rcases x with (_ | _) | ⟨⟨⟩⟩ <;> rcases y with (_ | _) | ⟨⟨⟩⟩ <;>
      first | exact absurd rfl hxy | exact ha | exact hb
  · rcases x with (_ | _) | ⟨⟨⟩⟩ <;> simp [Fintype.sum_sum_type]

/-- Stationary weight vector $\nu = \bigl(\frac{b}{a+b}, \frac{a}{a+b}\bigr)$ for `twoPhaseGen`. -/
noncomputable def twoPhaseStationary (a b : ℝ) : (Unit ⊕ Unit) ⊕ Empty → ℝ
  | .inl (.inl _) => b / (a + b) | .inl (.inr _) => a / (a + b)

lemma twoPhaseStationary_def (a b : ℝ) (x : (Unit ⊕ Unit) ⊕ Empty) :
    twoPhaseStationary a b x = match x with
      | .inl (.inl _) => b / (a + b) | .inl (.inr _) => a / (a + b) := rfl

@[simp, grind =] lemma twoPhaseStationary_pos (a b : ℝ) (i : Unit) :
    twoPhaseStationary a b (.inl (.inl i)) = b / (a + b) := rfl

@[simp, grind =] lemma twoPhaseStationary_neg (a b : ℝ) (j : Unit) :
    twoPhaseStationary a b (.inl (.inr j)) = a / (a + b) := rfl

theorem twoPhaseStationary_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : (Unit ⊕ Unit) ⊕ Empty) : 0 ≤ twoPhaseStationary a b x := by
  rcases x with (_ | _) | ⟨⟨⟩⟩
  · exact div_nonneg hb (add_nonneg ha hb)
  · exact div_nonneg ha (add_nonneg ha hb)

theorem sum_twoPhaseStationary {a b : ℝ} (hab : a + b ≠ 0) :
    ∑ x : (Unit ⊕ Unit) ⊕ Empty, twoPhaseStationary a b x = 1 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_empty, add_zero, Fintype.sum_unique,
    twoPhaseStationary_pos, twoPhaseStationary_neg]; field_simp [hab]; ring

theorem twoPhaseStationary_vecMul_twoPhaseGen (a b : ℝ) :
    twoPhaseStationary a b ᵥ* twoPhaseGen a b = 0 := by
  ext y; rcases y with (_ | _) | ⟨⟨⟩⟩ <;>
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] <;> ring

theorem sfmDrift_twoPhaseStationary (a b : ℝ) :
    sfmDrift (sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)))
      (twoPhaseStationary a b) = (b - a) / (a + b) := by
  rw [sfmDrift_sfmRateVec]; simp; ring

/-- Switching phase path equal to `.inl (.inr ())` on $(-\infty, 1)$ and `.inl (.inl ())` on $[1,
  \infty)$. -/
noncomputable def twoPhaseSwitchPath (t : ℝ) : (Unit ⊕ Unit) ⊕ Empty :=
  if t < 1 then .inl (.inr ()) else .inl (.inl ())

lemma twoPhaseSwitchPath_def (t : ℝ) :
    twoPhaseSwitchPath t = if t < 1 then .inl (.inr ()) else .inl (.inl ()) := rfl

private lemma sfmUnboundedLevel_twoPhaseSwitchPath_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sfmUnboundedLevel 0 (sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)))
      twoPhaseSwitchPath t = -t := by
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 t →
      sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)) (twoPhaseSwitchPath u) =
        (-1 : ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with u hu1 hu
    rw [Set.uIoc_of_le ht0, Set.mem_Ioc] at hu
    simp [twoPhaseSwitchPath_def, lt_of_le_of_ne (hu.2.trans ht1) (by simpa using hu1)]
  rw [sfmUnboundedLevel_def, zero_add, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma intervalIntegrable_twoPhaseSwitchPath (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (fun u ↦ sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
      (twoPhaseSwitchPath u)) volume 0 T := by
  have h0 : ∀ {a b : ℝ}, a ≤ b → b ≤ 1 → IntervalIntegrable
      (fun u ↦ sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
        (twoPhaseSwitchPath u)) volume a b := fun hab hb1 ↦
    (intervalIntegrable_const (c := (-1 : ℝ))).congr_uIoo fun u hu ↦ by
      rw [Set.uIoo_of_le hab, Set.mem_Ioo] at hu; simp [twoPhaseSwitchPath_def, hu.2.trans_le hb1]
  by_cases hT1 : T ≤ 1
  · exact h0 hT hT1
  · refine (h0 zero_le_one le_rfl).trans
      (IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := (1 : ℝ))) fun u hu ↦ ?_)
    rw [Set.uIoo_of_le (not_le.mp hT1).le, Set.mem_Ioo] at hu
    simp [twoPhaseSwitchPath_def, not_lt.mpr hu.1.le]

theorem sfmReflectedLevel_twoPhaseSwitchPath_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sfmReflectedLevel 0 (sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)))
      twoPhaseSwitchPath t = 0 := by
  have hinf : sfmRunningInf 0 (sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)))
      twoPhaseSwitchPath t = -t := by
    refine le_antisymm ((sfmRunningInf_le_sfmUnboundedLevel ht0 le_rfl
      (intervalIntegrable_twoPhaseSwitchPath t ht0)).trans_eq
        (sfmUnboundedLevel_twoPhaseSwitchPath_le_one ht0 ht1))
      (le_csInf ⟨0, 0, ⟨le_rfl, ht0⟩, by simp [sfmUnboundedLevel_def]⟩ fun _ ⟨u, hu, hEq⟩ ↦ ?_)
    rw [← hEq, sfmUnboundedLevel_twoPhaseSwitchPath_le_one hu.1 (hu.2.trans ht1)]
    linarith [hu.2]
  rw [sfmReflectedLevel_def, sfmUnboundedLevel_twoPhaseSwitchPath_le_one ht0 ht1, hinf,
    min_eq_right (by linarith), sub_self]

theorem sfmReflectedLevel_twoPhaseSwitchPath_ge_one {t : ℝ} (ht1 : 1 ≤ t) :
    sfmReflectedLevel 0 (sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)))
      twoPhaseSwitchPath t = t - 1 := by
  let r := sfmRateVec (Szero := Empty) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
  have hub : ∀ {u}, 1 ≤ u → sfmUnboundedLevel 0 r twoPhaseSwitchPath u = u - 2 := fun {u} hu ↦ by
    have hstep := sfmUnboundedLevel_eq_add_of_const_on_Ico (z := 0) (r := r)
      (φ := twoPhaseSwitchPath) (t := 1) (δ := u + 1) (i := .inl (.inl ()))
      (intervalIntegrable_twoPhaseSwitchPath 1 zero_le_one)
      (fun x hx ↦ by simp [twoPhaseSwitchPath_def, not_lt.mpr hx.1]) ⟨hu, by linarith⟩
    have h1 : sfmUnboundedLevel 0 r twoPhaseSwitchPath 1 = -1 :=
      sfmUnboundedLevel_twoPhaseSwitchPath_le_one zero_le_one le_rfl
    dsimp [r] at hstep h1 ⊢; rw [hstep, h1]; ring
  have hinf : sfmRunningInf 0 r twoPhaseSwitchPath t = -1 := by
    refine le_antisymm ((sfmRunningInf_le_sfmUnboundedLevel zero_le_one ht1
      (intervalIntegrable_twoPhaseSwitchPath t (by linarith))).trans_eq
        (sfmUnboundedLevel_twoPhaseSwitchPath_le_one zero_le_one le_rfl))
      (le_csInf ⟨0, 0, ⟨le_rfl, by linarith⟩, by simp [sfmUnboundedLevel_def]⟩
        fun _ ⟨u, hu, hEq⟩ ↦ ?_)
    rw [← hEq]
    rcases le_total u 1 with hu1 | hu1
    · rw [sfmUnboundedLevel_twoPhaseSwitchPath_le_one hu.1 hu1]; linarith
    · rw [hub hu1]; linarith
  dsimp [r] at hinf ⊢
  rw [sfmReflectedLevel_def, hub ht1, hinf, min_eq_right (by norm_num)]; ring

theorem hasDerivWithinAt_sfmReflectedLevel_twoPhaseSwitchPath_zero :
    HasDerivWithinAt (sfmReflectedLevel 0
      (sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))) twoPhaseSwitchPath)
      0 (Set.Ici 0) 0 := by
  simpa using hasDerivWithinAt_sfmReflectedLevel_of_zero (z := 0) (i := .inl (.inr ()))
    (t := 0) (δ := 1) le_rfl intervalIntegrable_twoPhaseSwitchPath zero_lt_one
    (fun u hu ↦ by simp [twoPhaseSwitchPath_def, (by linarith [hu.2] : u < 1)])
    (sfmReflectedLevel_twoPhaseSwitchPath_le_one le_rfl zero_le_one)

theorem hasDerivWithinAt_sfmReflectedLevel_twoPhaseSwitchPath_one :
    HasDerivWithinAt (sfmReflectedLevel 0
      (sfmRateVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))) twoPhaseSwitchPath)
      1 (Set.Ici 1) 1 := by
  simpa using hasDerivWithinAt_sfmReflectedLevel_of_zero (z := 0) (i := .inl (.inl ()))
    (t := 1) (δ := 1) zero_le_one intervalIntegrable_twoPhaseSwitchPath zero_lt_one
    (fun u hu ↦ by simp [twoPhaseSwitchPath_def, not_lt.mpr hu.1])
    (sfmReflectedLevel_twoPhaseSwitchPath_le_one zero_le_one le_rfl)

theorem hasDerivWithinAt_sfmReflectedLevel_twoPhaseDrainPath :
    HasDerivWithinAt (sfmReflectedLevel 2
      (sfmRateVec (Szero := Empty) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)))
      (fun _ ↦ .inl (.inr ()))) (-1) (Set.Ici 1) 1 := by
  let r := sfmRateVec (Szero := Empty) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
  have hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun _ : ℝ ↦ r (.inl (.inr ()))) volume 0 T :=
    fun _ _ ↦ intervalIntegrable_const
  have hub : ∀ u, sfmUnboundedLevel 2 r (fun _ ↦ .inl (.inr ())) u = 2 - u := fun u ↦ by
    simp [sfmUnboundedLevel_def, r]; ring
  have hinf : sfmRunningInf 2 r (fun _ ↦ .inl (.inr ())) 1 = 1 := by
    refine le_antisymm ((sfmRunningInf_le_sfmUnboundedLevel zero_le_one le_rfl
      (hint 1 zero_le_one)).trans_eq (by rw [hub]; norm_num))
      (le_csInf ⟨2, 0, ⟨le_rfl, zero_le_one⟩, by rw [hub]; norm_num⟩ fun _ ⟨u, hu, hEq⟩ ↦ ?_)
    rw [← hEq, hub]; linarith [hu.2]
  have hval : sfmReflectedLevel 2 r (fun _ ↦ .inl (.inr ())) 1 = 1 := by
    rw [sfmReflectedLevel_def, hub, hinf]; norm_num
  exact hasDerivWithinAt_sfmReflectedLevel_of_pos zero_le_one hint zero_lt_one (fun _ _ ↦ rfl)
    (by linarith [hval])

@[simp, grind =] lemma fluidQpp_twoPhaseGen (a b : ℝ) (s : ℂ) :
    fluidQpp (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) s = Matrix.of (fun _ _ ↦ -(a + s)) := by
  rw [fluidQpp_of_isEmpty]; ext ⟨⟩ ⟨⟩; simp; ring

@[simp, grind =] lemma fluidQpm_twoPhaseGen (a b : ℝ) (s : ℂ) :
    fluidQpm (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) s = Matrix.of (fun _ _ ↦ (a : ℂ)) := by
  rw [fluidQpm_of_isEmpty]; ext ⟨⟩ ⟨⟩; simp

@[simp, grind =] lemma fluidQmm_twoPhaseGen (a b : ℝ) (s : ℂ) :
    fluidQmm (twoPhaseGen a b) (fun _ : Unit ↦ (-1 : ℝ)) s = Matrix.of (fun _ _ ↦ -(b + s)) := by
  rw [fluidQmm_of_isEmpty]; ext ⟨⟩ ⟨⟩; simp; ring

@[simp, grind =] lemma fluidQmp_twoPhaseGen (a b : ℝ) (s : ℂ) :
    fluidQmp (twoPhaseGen a b) (fun _ : Unit ↦ (-1 : ℝ)) s = Matrix.of (fun _ _ ↦ (b : ℂ)) := by
  rw [fluidQmp_of_isEmpty]; ext ⟨⟩ ⟨⟩; simp

/-- Explicit witness $\Psi = (\tfrac{1}{2})$ solving the fluid Riccati equation for $(3, 2, 1)$. -/
theorem isFluidRiccatiSol_twoPhaseGen_three_two :
    IsFluidRiccatiSol (twoPhaseGen 3 2) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)) 1
      (Matrix.of fun _ _ ↦ (1 / 2 : ℂ)) := by
  rw [isFluidRiccatiSol_iff, sfmRiccatiResidual_def, fluidQpp_twoPhaseGen, fluidQpm_twoPhaseGen,
    fluidQmm_twoPhaseGen, fluidQmp_twoPhaseGen]
  ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]; norm_num

end TwoPhaseWitness

end ProbabilityTheory
