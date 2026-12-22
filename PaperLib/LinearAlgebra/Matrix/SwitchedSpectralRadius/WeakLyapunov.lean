module

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.Basic
public import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.CocycleSplitting

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

/-!
# Common Weak Quadratic Lyapunov Matrices, Attainment Submodules, and Power Strictification

Theory of common strict and weak quadratic Lyapunov matrices $P > 0$ for discrete-time switched
linear systems, quadratic Lyapunov norms/co-norms, linear norm-attainment and co-norm-attainment
subspaces, Vaidyanathan--Liu power strictification, and the Dai--Huang--Xiao weak-Lyapunov
finiteness conjecture:
1. Common strict (`Matrix.IsCommonStrictLyapunov`) and weak (`Matrix.IsCommonWeakLyapunov`,
   `Matrix.HasCommonWeakLyapunov`) quadratic Lyapunov matrices and Euclidean paracontractions
   (`Matrix.IsParacontractive`, `Matrix.isCommonWeakLyapunov_one_of_forall_isParacontractive`).
2. Quadratic Lyapunov vector norms (`Matrix.lyapunovVecNorm`), bundled seminorms
   (`Matrix.PosSemidef.toLyapunovSeminorm`), induced operator norms (`Matrix.lyapunovOpNorm`),
   fractional-power Euclidean conjugation (`Matrix.lyapunovOpNorm_eq_norm_posSemidefRpow`), Stein
   contraction equivalences, switched stability bounds, and co-norms (`Matrix.lyapunovCoNorm`).
3. Norm-attaining (`Matrix.PosDef.lyapunovNormAttainingSubmodule`), co-norm-attaining
   (`Matrix.PosDef.lyapunovCoNormAttainingSubmodule`), and isometric
   (`Matrix.PosDef.lyapunovUnitSubmodule`) subspaces, plus spectral attainment $\rho(A) = 1$ under
   invariance (`Matrix.perronRoot_eq_one_of_mapsTo_lyapunovNormAttainingSubmodule`).
4. Vaidyanathan--Liu power strictification
   (`Matrix.posDef_sub_pow_card_conj_of_posSemidef_of_perronRoot_lt_one`) and exponent sharpness
   (`Matrix.vaidyanathanLiu_sharpness_fin_two`,
   `Matrix.exists_posSemidef_sub_conj_not_posDef_pow_pred_of_two_le`).
5. The Dai--Huang--Xiao weak-Lyapunov conjecture (`Matrix.DaiHuangXiaoWeakLyapunovConjectureAt`,
   `Matrix.DaiHuangXiaoWeakLyapunovConjecture`), its spectral-finiteness consequence, and
   unconditional base cases in dimensions $d = 0$ and $d = 1$.

## Main declarations

* `Matrix.IsCommonStrictLyapunov`, `Matrix.IsCommonWeakLyapunov`, `Matrix.HasCommonWeakLyapunov`,
  `Matrix.IsParacontractive`, `Matrix.isCommonWeakLyapunov_one_of_forall_isParacontractive`.
* `Matrix.lyapunovVecNorm`, `Matrix.PosSemidef.toLyapunovSeminorm`, `Matrix.lyapunovOpNorm`,
  `Matrix.lyapunovOpNorm_one`, `Matrix.lyapunovOpNorm_eq_norm_posSemidefRpow`,
  `Matrix.posSemidef_sub_conj_iff_lyapunovOpNorm_le_one`,
  `Matrix.posDef_sub_conj_iff_lyapunovOpNorm_lt_one`, `Matrix.perronRoot_le_lyapunovOpNorm`,
  `Matrix.IsCommonWeakLyapunov.isProductBounded`,
  `Matrix.IsCommonWeakLyapunov.generalizedSpectralRadius_le_one`,
  `Matrix.IsCommonWeakLyapunov.switchedJointSpectralRadius_le_one`,
  `Matrix.IsCommonStrictLyapunov.isAbsolutelyStable`, `Matrix.lyapunovCoNorm`.
* `Matrix.PosDef.lyapunovNormAttainingSubmodule`, `Matrix.PosDef.lyapunovCoNormAttainingSubmodule`,
  `Matrix.PosDef.lyapunovUnitSubmodule`, `Matrix.PosDef.lyapunovUnitSubmodule_eq_bot_iff`,
  `Matrix.map_lyapunovNormAttainingSubmodule_eq_of_mapsTo`,
  `Matrix.perronRoot_eq_one_of_mapsTo_lyapunovNormAttainingSubmodule`.
* `Matrix.posDef_sub_pow_card_conj_of_posSemidef_of_perronRoot_lt_one`,
  `Matrix.lyapunovOpNorm_pow_card_lt_one_of_posSemidef_of_perronRoot_lt_one`,
  `Matrix.vaidyanathanLiu_sharpness_fin_two`,
  `Matrix.exists_posSemidef_sub_conj_not_posDef_pow_pred_of_two_le`.
* `Matrix.DaiHuangXiaoWeakLyapunovConjectureAt`, `Matrix.DaiHuangXiaoWeakLyapunovConjecture`,
  `Matrix.hasSpectralFiniteness_of_daiHuangXiaoWeakLyapunovConjectureAt`,
  `Matrix.daiHuangXiaoWeakLyapunovConjectureAt_zero`,
  `Matrix.daiHuangXiaoWeakLyapunovConjectureAt_one`.

## References

* Xiongping Dai, Yu Huang, Mingqing Xiao, *Stability Criteria via Common Non-strict Lyapunov
  Matrix for Discrete-time Linear Switched Systems*, arXiv:1108.0239 (2011) (source licensed
  under CC BY 3.0).
-/

public section

open Filter Set
open scoped Matrix Topology InnerProductSpace RealInnerProductSpace

namespace Matrix

/-! ### 1. Common Strict and Weak Quadratic Lyapunov Matrices and Paracontractions -/

section LyapunovDefs
variable {κ ι : Type*} [Fintype ι]

/-- `P` is a common strict quadratic Lyapunov matrix for `S : κ → Matrix ι ι ℝ` if `P` is positive
definite and `P - (S k)ᵀ * P * S k` is positive definite for every `k : κ`. -/
def IsCommonStrictLyapunov (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) : Prop :=
  P.PosDef ∧ ∀ k : κ, (P - (S k)ᵀ * P * S k).PosDef

theorem isCommonStrictLyapunov_def (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) :
    IsCommonStrictLyapunov S P = (P.PosDef ∧ ∀ k : κ, (P - (S k)ᵀ * P * S k).PosDef) := by rfl

theorem isCommonStrictLyapunov_iff {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} :
    IsCommonStrictLyapunov S P ↔ P.PosDef ∧ ∀ k : κ, (P - (S k)ᵀ * P * S k).PosDef := Iff.rfl

/-- `P` is a common weak quadratic Lyapunov matrix for `S : κ → Matrix ι ι ℝ` if `P` is positive
definite and `P - (S k)ᵀ * P * S k` is positive semidefinite for every `k : κ`. -/
def IsCommonWeakLyapunov (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) : Prop :=
  P.PosDef ∧ ∀ k : κ, (P - (S k)ᵀ * P * S k).PosSemidef

theorem isCommonWeakLyapunov_def (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) :
    IsCommonWeakLyapunov S P = (P.PosDef ∧ ∀ k : κ, (P - (S k)ᵀ * P * S k).PosSemidef) := by rfl

theorem isCommonWeakLyapunov_iff {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} :
    IsCommonWeakLyapunov S P ↔ P.PosDef ∧ ∀ k : κ, (P - (S k)ᵀ * P * S k).PosSemidef := Iff.rfl

/-- Every common strict quadratic Lyapunov matrix is a common weak quadratic Lyapunov matrix. -/
theorem IsCommonStrictLyapunov.isCommonWeakLyapunov {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (h : IsCommonStrictLyapunov S P) : IsCommonWeakLyapunov S P :=
  ⟨h.1, fun k ↦ (h.2 k).posSemidef⟩

/-- Existence of a common weak quadratic Lyapunov matrix `P > 0` for `S : κ → Matrix ι ι ℝ`. -/
def HasCommonWeakLyapunov (S : κ → Matrix ι ι ℝ) : Prop :=
  ∃ P : Matrix ι ι ℝ, IsCommonWeakLyapunov S P

theorem hasCommonWeakLyapunov_def (S : κ → Matrix ι ι ℝ) :
    HasCommonWeakLyapunov S = ∃ P : Matrix ι ι ℝ, IsCommonWeakLyapunov S P := by rfl

theorem hasCommonWeakLyapunov_iff {S : κ → Matrix ι ι ℝ} :
    HasCommonWeakLyapunov S ↔ ∃ P : Matrix ι ι ℝ, IsCommonWeakLyapunov S P := Iff.rfl

/-- Witness constructor for `Matrix.HasCommonWeakLyapunov`. -/
theorem IsCommonWeakLyapunov.hasCommonWeakLyapunov {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (h : IsCommonWeakLyapunov S P) : HasCommonWeakLyapunov S := ⟨P, h⟩

/-- A real matrix `A : Matrix ι ι ℝ` is Euclidean-paracontractive if `‖A x‖₂ ≤ ‖x‖₂` for all
`x : ι → ℝ` and equality `‖A x‖₂ = ‖x‖₂` holds if and only if `A *ᵥ x = x`. -/
def IsParacontractive (A : Matrix ι ι ℝ) : Prop :=
  (∀ x : ι → ℝ, dotProduct (A *ᵥ x) (A *ᵥ x) ≤ dotProduct x x) ∧
    ∀ x : ι → ℝ, dotProduct (A *ᵥ x) (A *ᵥ x) = dotProduct x x ↔ A *ᵥ x = x

theorem isParacontractive_def (A : Matrix ι ι ℝ) :
    IsParacontractive A =
      ((∀ x : ι → ℝ, dotProduct (A *ᵥ x) (A *ᵥ x) ≤ dotProduct x x) ∧
        ∀ x : ι → ℝ, dotProduct (A *ᵥ x) (A *ᵥ x) = dotProduct x x ↔ A *ᵥ x = x) := by rfl

theorem isParacontractive_iff {A : Matrix ι ι ℝ} :
    IsParacontractive A ↔
      (∀ x : ι → ℝ, dotProduct (A *ᵥ x) (A *ᵥ x) ≤ dotProduct x x) ∧
        ∀ x : ι → ℝ, dotProduct (A *ᵥ x) (A *ᵥ x) = dotProduct x x ↔ A *ᵥ x = x := Iff.rfl

/-- For any family of Euclidean-paracontractive matrices, the identity matrix `1` is a common weak
quadratic Lyapunov matrix. -/
theorem isCommonWeakLyapunov_one_of_forall_isParacontractive [DecidableEq ι]
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k : κ, IsParacontractive (S k)) :
    IsCommonWeakLyapunov S 1 := by
  refine ⟨PosDef.one, fun k ↦ ?_⟩
  rw [mul_one]
  have hherm : (1 - (S k)ᵀ * S k : Matrix ι ι ℝ).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_one.sub (isHermitian_conjTranspose_mul_self (S k))
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, one_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
  exact sub_nonneg.mpr ((hS k).1 x)

end LyapunovDefs

/-! ### 2. Quadratic Lyapunov Vector Norm, Induced Operator Norm, and Co-Norm -/

section LyapunovNorms

private lemma isSchurStable_iff_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} :
    A.IsSchurStable ↔ perronRoot A < 1 := by
  have hmap : A.map Complex.ofRealHom = A.map Complex.ofReal := by rfl
  rw [isSchurStable_iff_spectralRadius_lt_one, hmap,
    ← spectralRadius_map_ofReal_eq_ofReal_perronRoot, ENNReal.ofReal_lt_one]

private lemma perronRoot_smul_real {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) :
    perronRoot (c • A) = |c| * perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  have hmap : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext i j; simp
  rw [hmap, gelfandRadius_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma dotProduct_conj_mulVec {ι : Type*} [Fintype ι] (P A : Matrix ι ι ℝ) (x : ι → ℝ) :
    dotProduct x ((Aᵀ * P * A) *ᵥ x) = dotProduct (A *ᵥ x) (P *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

section VectorNorm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic Lyapunov vector norm `√(x ⬝ᵥ P *ᵥ x)` on `ι → ℝ`, defined via
`Matrix.weightedNorm`. -/
noncomputable def lyapunovVecNorm (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Matrix.weightedNorm P (WithLp.toLp 2 x)

theorem lyapunovVecNorm_def (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    lyapunovVecNorm P x = Matrix.weightedNorm P (WithLp.toLp 2 x) := by rfl

private lemma inner_toLp_toEuclideanLin_eq_dotProduct (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    ⟪WithLp.toLp 2 x, P.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = dotProduct x (P *ᵥ x) := by
  simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, RCLike.inner_apply, conj_trivial,
    dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Explicit quadratic-form formula `lyapunovVecNorm P x = √(x ⬝ᵥ P *ᵥ x)`. -/
theorem lyapunovVecNorm_eq_sqrt_dotProduct (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    lyapunovVecNorm P x = Real.sqrt (dotProduct x (P *ᵥ x)) := by
  rw [lyapunovVecNorm_def, weightedNorm_def, inner_toLp_toEuclideanLin_eq_dotProduct]

/-- `lyapunovVecNorm P x` is nonnegative for all `P` and `x`. -/
theorem lyapunovVecNorm_nonneg (P : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ lyapunovVecNorm P x :=
  weightedNorm_nonneg P (WithLp.toLp 2 x)

@[simp, grind =]
theorem lyapunovVecNorm_zero (P : Matrix ι ι ℝ) : lyapunovVecNorm P 0 = 0 := by
  simp [lyapunovVecNorm_def]

@[simp, grind =]
theorem lyapunovVecNorm_neg (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    lyapunovVecNorm P (-x) = lyapunovVecNorm P x := by simp [lyapunovVecNorm_def]

/-- Absolute homogeneity of `Matrix.lyapunovVecNorm` under scalar multiplication. -/
@[simp, grind =]
theorem lyapunovVecNorm_smul (P : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    lyapunovVecNorm P (c • x) = |c| * lyapunovVecNorm P x := by simp [lyapunovVecNorm_def]

@[simp, grind =]
theorem lyapunovVecNorm_one (x : ι → ℝ) :
    lyapunovVecNorm (1 : Matrix ι ι ℝ) x = ‖WithLp.toLp 2 x‖ := by simp [lyapunovVecNorm_def]

/-- For positive-semidefinite `P`, `lyapunovVecNorm P x ^ 2 = x ⬝ᵥ P *ᵥ x`. -/
theorem lyapunovVecNorm_sq_of_posSemidef {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (x : ι → ℝ) :
    lyapunovVecNorm P x ^ 2 = dotProduct x (P *ᵥ x) := by
  rw [lyapunovVecNorm_def, weightedNorm_sq_of_posSemidef hP,
    inner_toLp_toEuclideanLin_eq_dotProduct]

/-- Triangle inequality for `Matrix.lyapunovVecNorm` when `P` is positive semidefinite. -/
theorem lyapunovVecNorm_add_le_of_posSemidef {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (x y : ι → ℝ) :
    lyapunovVecNorm P (x + y) ≤ lyapunovVecNorm P x + lyapunovVecNorm P y := by
  simpa only [lyapunovVecNorm_def, WithLp.toLp_add] using
    weightedNorm_add_le_of_posSemidef hP (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Definiteness of `Matrix.lyapunovVecNorm` for `P.PosDef`: `lyapunovVecNorm P x = 0 ↔ x = 0`. -/
theorem lyapunovVecNorm_eq_zero_iff_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) {x : ι → ℝ} :
    lyapunovVecNorm P x = 0 ↔ x = 0 := by
  rw [lyapunovVecNorm_def, weightedNorm_eq_zero_iff_of_posDef hP, WithLp.toLp_eq_zero]

private lemma ne_zero_of_lyapunovVecNorm_eq_one {P : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : lyapunovVecNorm P x = 1) : x ≠ 0 :=
  fun hz ↦ zero_ne_one (by rw [← hx, hz, lyapunovVecNorm_zero])

private lemma pos_and_norm_inv_smul_eq_one {P : Matrix ι ι ℝ} (hP : P.PosDef) {x : ι → ℝ}
    (hx : x ≠ 0) :
    0 < lyapunovVecNorm P x ∧ lyapunovVecNorm P ((lyapunovVecNorm P x)⁻¹ • x) = 1 := by
  have hne : lyapunovVecNorm P x ≠ 0 :=
    fun h0 ↦ hx ((lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp h0)
  have hpos : 0 < lyapunovVecNorm P x := lt_of_le_of_ne (lyapunovVecNorm_nonneg P x) hne.symm
  exact ⟨hpos, by simp [lyapunovVecNorm_smul, abs_of_pos hpos, hne]⟩

private lemma dotProduct_stein_eq_sq_sub_sq {P : Matrix ι ι ℝ} (hP : P.PosDef) (A : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    dotProduct x ((P - Aᵀ * P * A) *ᵥ x) =
      lyapunovVecNorm P x ^ 2 - lyapunovVecNorm P (A *ᵥ x) ^ 2 := by
  rw [← steinLinearMap_apply, ← dotProduct_steinLinearMap_mulVec,
    ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
    ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef]

/-- Bundled `Seminorm ℝ (ι → ℝ)` induced by a positive-semidefinite matrix `P`. -/
noncomputable def PosSemidef.toLyapunovSeminorm {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    Seminorm ℝ (ι → ℝ) :=
  Seminorm.ofSMulLE (lyapunovVecNorm P) (lyapunovVecNorm_zero P)
    (lyapunovVecNorm_add_le_of_posSemidef hP) fun r x ↦ by
      rw [lyapunovVecNorm_smul, Real.norm_eq_abs]

theorem PosSemidef.toLyapunovSeminorm_def {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    ⇑hP.toLyapunovSeminorm = lyapunovVecNorm P := by rfl

@[simp, grind =]
theorem PosSemidef.toLyapunovSeminorm_apply {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (x : ι → ℝ) :
    hP.toLyapunovSeminorm x = lyapunovVecNorm P x := by rfl

/-- When `P.PosDef`, `hP.posSemidef.toLyapunovSeminorm` is a definite vector norm on `ι → ℝ`. -/
theorem PosDef.eq_zero_of_toLyapunovSeminorm_eq_zero {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∀ x : ι → ℝ, hP.posSemidef.toLyapunovSeminorm x = 0 → x = 0 :=
  fun _ hx ↦ (lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp hx

private lemma tendsto_lyapunovVecNorm_pow_mulVec_zero {P A : Matrix ι ι ℝ} (hP : P.PosDef)
    (hA : A.IsSchurStable) (x : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ lyapunovVecNorm P ((A ^ n) *ᵥ x)) atTop (𝓝 0) := by
  have hc : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ x := by fun_prop
  have hv : Tendsto (fun n : ℕ ↦ (A ^ n) *ᵥ x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mulVec] using (hc.tendsto 0).comp (isSchurStable_iff.mp hA)
  simpa only [Function.comp_def, PosSemidef.toLyapunovSeminorm_apply, lyapunovVecNorm_zero] using
    (hP.posSemidef.toLyapunovSeminorm.continuous_of_fintype.tendsto 0).comp hv

/-- Induced quadratic Lyapunov matrix operator norm
`sup {lyapunovVecNorm P (A *ᵥ x) | lyapunovVecNorm P x ≤ 1}`. -/
noncomputable def lyapunovOpNorm (P A : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun x : ι → ℝ ↦ lyapunovVecNorm P (A *ᵥ x)) '' {x | lyapunovVecNorm P x ≤ 1})

theorem lyapunovOpNorm_def (P A : Matrix ι ι ℝ) :
    lyapunovOpNorm P A =
      sSup ((fun x : ι → ℝ ↦ lyapunovVecNorm P (A *ᵥ x)) '' {x | lyapunovVecNorm P x ≤ 1}) := by rfl

/-- `hP.toLyapunovSeminorm.matrixOpNorm A` coincides with `lyapunovOpNorm P A`. -/
theorem PosSemidef.matrixOpNorm_eq_lyapunovOpNorm {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix ι ι ℝ) :
    hP.toLyapunovSeminorm.matrixOpNorm A = lyapunovOpNorm P A := by
  rw [Seminorm.matrixOpNorm_def, lyapunovOpNorm_def]; rfl

/-- `lyapunovOpNorm P A` is nonnegative for all `P` and `A`. -/
theorem lyapunovOpNorm_nonneg (P A : Matrix ι ι ℝ) : 0 ≤ lyapunovOpNorm P A := by
  rw [lyapunovOpNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact lyapunovVecNorm_nonneg P (A *ᵥ x)

@[simp, grind =]
theorem lyapunovOpNorm_zero (P : Matrix ι ι ℝ) : lyapunovOpNorm P 0 = 0 := by
  have himg : ((fun x : ι → ℝ ↦ lyapunovVecNorm P ((0 : Matrix ι ι ℝ) *ᵥ x)) ''
      {x | lyapunovVecNorm P x ≤ 1}) = {0} := by
    ext r
    simp only [mem_image, Set.mem_ofPred_eq, zero_mulVec, lyapunovVecNorm_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by simp, hr.symm⟩⟩
  rw [lyapunovOpNorm_def, himg, csSup_singleton]

private lemma lyapunovOpNorm_of_isEmpty [IsEmpty ι] (P A : Matrix ι ι ℝ) :
    lyapunovOpNorm P A = 0 := by
  rw [Subsingleton.elim A 0, lyapunovOpNorm_zero]

@[simp, grind =]
theorem lyapunovOpNorm_neg (P A : Matrix ι ι ℝ) : lyapunovOpNorm P (-A) = lyapunovOpNorm P A := by
  simp only [lyapunovOpNorm_def, neg_mulVec, lyapunovVecNorm_neg]

/-- Submultiplicativity of `Matrix.lyapunovOpNorm` on matrix-vector products for `P.PosDef`. -/
theorem lyapunovVecNorm_mulVec_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (A : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    lyapunovVecNorm P (A *ᵥ x) ≤ lyapunovOpNorm P A * lyapunovVecNorm P x := by
  rw [← hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
  exact hP.posSemidef.toLyapunovSeminorm.apply_mulVec_le_matrixOpNorm
    hP.eq_zero_of_toLyapunovSeminorm_eq_zero A x

/-- Universal upper-bound characterization of `Matrix.lyapunovOpNorm` for `P.PosDef` and `0 ≤ r`. -/
theorem lyapunovOpNorm_le_iff {P : Matrix ι ι ℝ} (hP : P.PosDef) {A : Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 ≤ r) :
    lyapunovOpNorm P A ≤ r ↔
      ∀ x : ι → ℝ, lyapunovVecNorm P (A *ᵥ x) ≤ r * lyapunovVecNorm P x := by
  rw [← hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
  exact hP.posSemidef.toLyapunovSeminorm.matrixOpNorm_le_iff
    hP.eq_zero_of_toLyapunovSeminorm_eq_zero hr

/-- Triangle inequality for `Matrix.lyapunovOpNorm` when `P.PosDef`. -/
theorem lyapunovOpNorm_add_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (A B : Matrix ι ι ℝ) :
    lyapunovOpNorm P (A + B) ≤ lyapunovOpNorm P A + lyapunovOpNorm P B := by
  simp only [← hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
  exact hP.posSemidef.toLyapunovSeminorm.matrixOpNorm_add_le
    hP.eq_zero_of_toLyapunovSeminorm_eq_zero A B

/-- Scalar homogeneity of `Matrix.lyapunovOpNorm` when `P.PosDef`. -/
theorem lyapunovOpNorm_smul {P : Matrix ι ι ℝ} (hP : P.PosDef) (c : ℝ) (A : Matrix ι ι ℝ) :
    lyapunovOpNorm P (c • A) = |c| * lyapunovOpNorm P A := by
  simp only [← hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
  exact hP.posSemidef.toLyapunovSeminorm.matrixOpNorm_smul
    hP.eq_zero_of_toLyapunovSeminorm_eq_zero c A

/-- Submultiplicativity of `Matrix.lyapunovOpNorm` under matrix multiplication when `P.PosDef`. -/
theorem lyapunovOpNorm_mul_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (A B : Matrix ι ι ℝ) :
    lyapunovOpNorm P (A * B) ≤ lyapunovOpNorm P A * lyapunovOpNorm P B := by
  simp only [← hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
  exact hP.posSemidef.toLyapunovSeminorm.matrixOpNorm_mul_le
    hP.eq_zero_of_toLyapunovSeminorm_eq_zero A B

/-- On a nonempty state index `ι`, `lyapunovOpNorm P 1 = 1` for every `P.PosDef`. -/
theorem lyapunovOpNorm_id [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    lyapunovOpNorm P (1 : Matrix ι ι ℝ) = 1 := by
  rw [← hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
  exact hP.posSemidef.toLyapunovSeminorm.matrixOpNorm_one hP.eq_zero_of_toLyapunovSeminorm_eq_zero

/-- At `P = 1`, `lyapunovOpNorm 1 A` coincides with the Euclidean `L²` operator norm `‖A‖`. -/
theorem lyapunovOpNorm_one (A : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in
    lyapunovOpNorm (1 : Matrix ι ι ℝ) A = ‖A‖ := by
  open scoped Matrix.Norms.L2Operator in
  refine le_antisymm ?_ ?_
  · rw [lyapunovOpNorm_le_iff PosDef.one (norm_nonneg A)]
    intro x
    rw [lyapunovVecNorm_one, lyapunovVecNorm_one, ← toEuclideanCLM_toLp, cstar_norm_def]
    exact (toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 x)
  · rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (lyapunovOpNorm_nonneg 1 A) fun y ↦ ?_
    have h := lyapunovVecNorm_mulVec_le PosDef.one A y.ofLp
    rwa [lyapunovVecNorm_one, lyapunovVecNorm_one, WithLp.toLp_ofLp, ← toEuclideanCLM_toLp,
      WithLp.toLp_ofLp] at h

private lemma lyapunovVecNorm_eq_norm_posSemidefRpow_half {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (x : ι → ℝ) :
    lyapunovVecNorm P x = lyapunovVecNorm 1 (posSemidefRpow (1 / 2) P *ᵥ x) := by
  have hsq : (posSemidefRpow (1 / 2) P)ᵀ * posSemidefRpow (1 / 2) P = P := by
    rw [(isSymm_posSemidefRpow (1 / 2) P).eq, posSemidefRpow_mul_posSemidefRpow hP.posSemidef,
      add_halves, posSemidefRpow_one hP.isHermitian]
  rw [lyapunovVecNorm_def, weightedNorm_eq_norm_toEuclideanLin hsq, lyapunovVecNorm_one]; rfl

/-- Fractional-power conjugation identity: for any positive-definite `P`, `lyapunovOpNorm P A`
equals the Euclidean `L²` operator norm `‖P^(1/2) * A * P^(-1/2)‖`. -/
theorem lyapunovOpNorm_eq_norm_posSemidefRpow {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in
    lyapunovOpNorm P A = ‖posSemidefRpow (1 / 2) P * A * posSemidefRpow (-(1 / 2)) P‖ := by
  open scoped Matrix.Norms.L2Operator in
  set S := posSemidefRpow (1 / 2) P
  set Sinv := posSemidefRpow (-(1 / 2)) P
  have hSSinv : S * Sinv = 1 := by
    rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef, add_neg_cancel,
      posSemidefRpow_zero_of_posDef hP]
  have hSinvS : Sinv * S = 1 := by
    rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef, neg_add_cancel,
      posSemidefRpow_zero_of_posDef hP]
  rw [← lyapunovOpNorm_one (S * A * Sinv)]
  refine le_antisymm ?_ ?_
  · rw [lyapunovOpNorm_le_iff hP (lyapunovOpNorm_nonneg 1 _)]
    intro x
    have hmul : S *ᵥ (A *ᵥ x) = (S * A * Sinv) *ᵥ (S *ᵥ x) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x Sinv S, hSinvS,
        one_mulVec]
    rw [lyapunovVecNorm_eq_norm_posSemidefRpow_half hP (A *ᵥ x),
      lyapunovVecNorm_eq_norm_posSemidefRpow_half hP x, hmul]
    exact lyapunovVecNorm_mulVec_le PosDef.one (S * A * Sinv) (S *ᵥ x)
  · rw [lyapunovOpNorm_le_iff PosDef.one (lyapunovOpNorm_nonneg P A)]
    intro y
    have h1 : lyapunovVecNorm 1 ((S * A * Sinv) *ᵥ y) = lyapunovVecNorm P (A *ᵥ (Sinv *ᵥ y)) := by
      rw [lyapunovVecNorm_eq_norm_posSemidefRpow_half hP, Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec]
    have h2 : lyapunovVecNorm 1 y = lyapunovVecNorm P (Sinv *ᵥ y) := by
      rw [lyapunovVecNorm_eq_norm_posSemidefRpow_half hP, mulVec_mulVec, hSSinv, one_mulVec]
    rw [h1, h2]
    exact lyapunovVecNorm_mulVec_le hP A (Sinv *ᵥ y)

/-- Compactness of `{x : ι → ℝ | lyapunovVecNorm P x = 1}` for `P.PosDef`. -/
theorem isCompact_setOf_lyapunovVecNorm_eq_one {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    IsCompact {x : ι → ℝ | lyapunovVecNorm P x = 1} := by
  refine (hP.posSemidef.toLyapunovSeminorm.isCompact_setOf_apply_le_one
    hP.eq_zero_of_toLyapunovSeminorm_eq_zero).of_isClosed_subset ?_ fun _ hx ↦ le_of_eq hx
  exact isClosed_eq hP.posSemidef.toLyapunovSeminorm.continuous_of_fintype continuous_const

/-- Nonemptiness of `{x : ι → ℝ | lyapunovVecNorm P x = 1}` when `ι` is nonempty and `P.PosDef`. -/
theorem nonempty_setOf_lyapunovVecNorm_eq_one [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    {x : ι → ℝ | lyapunovVecNorm P x = 1}.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have he_ne : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 i₀)
  exact ⟨_, (pos_and_norm_inv_smul_eq_one hP he_ne).2⟩

/-- On a nonempty index type `ι`, `lyapunovOpNorm P A` is attained on
`{x | lyapunovVecNorm P x = 1}` whenever `P.PosDef`. -/
theorem exists_lyapunovVecNorm_eq_one_and_lyapunovOpNorm [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    ∃ x : ι → ℝ, lyapunovVecNorm P x = 1 ∧ lyapunovVecNorm P (A *ᵥ x) = lyapunovOpNorm P A := by
  have hcont : Continuous fun x : ι → ℝ ↦ lyapunovVecNorm P (A *ᵥ x) :=
    hP.posSemidef.toLyapunovSeminorm.continuous_of_fintype.comp
      (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨x₀, hx₀1, hx₀max⟩ := (isCompact_setOf_lyapunovVecNorm_eq_one hP).exists_isMaxOn
    (nonempty_setOf_lyapunovVecNorm_eq_one hP) hcont.continuousOn
  have hx₀1' : lyapunovVecNorm P x₀ = 1 := hx₀1
  refine ⟨x₀, hx₀1', le_antisymm ?_ ?_⟩
  · have hle := lyapunovVecNorm_mulVec_le hP A x₀; rwa [hx₀1', mul_one] at hle
  · rw [lyapunovOpNorm_le_iff hP (lyapunovVecNorm_nonneg P (A *ᵥ x₀))]
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · obtain ⟨hny_pos, hu1⟩ := pos_and_norm_inv_smul_eq_one hP hy
      have hmax : lyapunovVecNorm P (A *ᵥ ((lyapunovVecNorm P y)⁻¹ • y)) ≤
          lyapunovVecNorm P (A *ᵥ x₀) := hx₀max hu1
      rw [mulVec_smul, lyapunovVecNorm_smul, abs_of_pos (inv_pos.mpr hny_pos)] at hmax
      rw [mul_comm]
      exact (inv_mul_le_iff₀ hny_pos).mp hmax

/-- Stein positive-semidefinite contraction equivalence: for `P.PosDef`, `(P - Aᵀ * P * A)` is
positive semidefinite if and only if `lyapunovOpNorm P A ≤ 1`. -/
theorem posSemidef_sub_conj_iff_lyapunovOpNorm_le_one {P A : Matrix ι ι ℝ} (hP : P.PosDef) :
    (P - Aᵀ * P * A).PosSemidef ↔ lyapunovOpNorm P A ≤ 1 := by
  have hherm : (P - Aᵀ * P * A).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_steinLinearMap A hP.isHermitian.isSymm)
  rw [posSemidef_iff_dotProduct_mulVec, lyapunovOpNorm_le_iff hP zero_le_one]
  refine ⟨fun ⟨_, hquad⟩ x ↦ ?_, fun hle ↦ ⟨hherm, fun x ↦ ?_⟩⟩
  · have hq := hquad x
    rw [star_trivial, dotProduct_stein_eq_sq_sub_sq hP, sub_nonneg] at hq
    rw [one_mul]; exact le_of_sq_le_sq hq (lyapunovVecNorm_nonneg P x)
  · rw [star_trivial, dotProduct_stein_eq_sq_sub_sq hP, sub_nonneg]
    have hx := hle x; rw [one_mul] at hx
    exact pow_le_pow_left₀ (lyapunovVecNorm_nonneg P (A *ᵥ x)) hx 2

/-- Stein strict contraction equivalence: for `P.PosDef`, `(P - Aᵀ * P * A)` is positive definite
if and only if `lyapunovOpNorm P A < 1`. -/
theorem posDef_sub_conj_iff_lyapunovOpNorm_lt_one {P A : Matrix ι ι ℝ} (hP : P.PosDef) :
    (P - Aᵀ * P * A).PosDef ↔ lyapunovOpNorm P A < 1 := by
  have hherm : (P - Aᵀ * P * A).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_steinLinearMap A hP.isHermitian.isSymm)
  rcases isEmpty_or_nonempty ι with hempty | hne
  · refine ⟨fun _ ↦ by rw [lyapunovOpNorm_of_isEmpty]; exact zero_lt_one,
      fun _ ↦ PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  · refine ⟨fun hPD ↦ ?_, fun hlt ↦ PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_⟩
    · obtain ⟨x₀, hx₀1, hx₀A⟩ := exists_lyapunovVecNorm_eq_one_and_lyapunovOpNorm hP A
      have hpos := hPD.dotProduct_mulVec_pos (ne_zero_of_lyapunovVecNorm_eq_one hx₀1)
      rw [star_trivial, dotProduct_stein_eq_sq_sub_sq hP, hx₀1, hx₀A] at hpos
      nlinarith [lyapunovOpNorm_nonneg P A]
    · obtain ⟨hnx_pos, _⟩ := pos_and_norm_inv_smul_eq_one hP hx
      have hAx_lt : lyapunovVecNorm P (A *ᵥ x) < lyapunovVecNorm P x :=
        (lyapunovVecNorm_mulVec_le hP A x).trans_lt (mul_lt_of_lt_one_left hnx_pos hlt)
      rw [star_trivial, dotProduct_stein_eq_sq_sub_sq hP]
      nlinarith [lyapunovVecNorm_nonneg P (A *ᵥ x)]

private lemma lyapunovOpNorm_pow_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    ∀ k : ℕ, lyapunovOpNorm P (A ^ k) ≤ lyapunovOpNorm P A ^ k
  | 0 => by
    rw [pow_zero, pow_zero]
    rcases isEmpty_or_nonempty ι with hempty | hne
    · rw [lyapunovOpNorm_of_isEmpty]; exact zero_le_one
    · rw [lyapunovOpNorm_id hP]
  | k + 1 => by
    rw [pow_succ', pow_succ']
    exact (lyapunovOpNorm_mul_le hP A (A ^ k)).trans
      (mul_le_mul_of_nonneg_left (lyapunovOpNorm_pow_le hP A k) (lyapunovOpNorm_nonneg P A))

/-- Spectral-radius bound: for every `P.PosDef`, `perronRoot A ≤ lyapunovOpNorm P A`. -/
theorem perronRoot_le_lyapunovOpNorm {P : Matrix ι ι ℝ} (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    perronRoot A ≤ lyapunovOpNorm P A := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
    rw [perronRoot_eq_gelfandRadius, Subsingleton.elim (A.map Complex.ofReal) 0, gelfandRadius_zero]
    exact lyapunovOpNorm_nonneg P A
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let r : ℝ := lyapunovOpNorm P A + ε
    have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (lyapunovOpNorm_nonneg P A) hε
    have hnorm_lt : lyapunovOpNorm P (r⁻¹ • A) < 1 := by
      rw [lyapunovOpNorm_smul hP, abs_of_pos (inv_pos.mpr hr_pos)]
      exact (inv_mul_lt_iff₀ hr_pos).mpr (by dsimp [r]; linarith)
    have hschur : (r⁻¹ • A).IsSchurStable := by
      rw [isSchurStable_iff,
        hP.posSemidef.toLyapunovSeminorm.tendsto_zero_iff_matrixOpNorm_tendsto_zero
          hP.eq_zero_of_toLyapunovSeminorm_eq_zero]
      refine squeeze_zero
        (fun k ↦ by
          rw [hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]; exact lyapunovOpNorm_nonneg _ _)
        (fun k ↦ by
          rw [hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
          exact lyapunovOpNorm_pow_le hP (r⁻¹ • A) k)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (lyapunovOpNorm_nonneg P (r⁻¹ • A)) hnorm_lt)
    have hlt := isSchurStable_iff_perronRoot_lt_one.mp hschur
    rw [perronRoot_smul_real, abs_of_pos (inv_pos.mpr hr_pos)] at hlt
    simpa [r] using (inv_mul_lt_iff₀ hr_pos).mp hlt

end VectorNorm

section StabilityConsequences
variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under a common weak Lyapunov matrix `P`, every finite-word product satisfies
`lyapunovOpNorm P (finWordProd S w) ≤ 1`. -/
theorem IsCommonWeakLyapunov.lyapunovOpNorm_finWordProd_le_one {S : κ → Matrix ι ι ℝ}
    {P : Matrix ι ι ℝ} (h : IsCommonWeakLyapunov S P) :
    ∀ {l : ℕ} (w : Fin l → κ), lyapunovOpNorm P (finWordProd S w) ≤ 1
  | 0, w => by
    rw [finWordProd_zero]
    rcases isEmpty_or_nonempty ι with hempty | hne
    · rw [lyapunovOpNorm_of_isEmpty]; exact zero_le_one
    · rw [lyapunovOpNorm_id h.1]
  | _ + 1, w => by
    rw [finWordProd_succ]
    have hk := (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one h.1).mp (h.2 (w (Fin.last _)))
    exact (lyapunovOpNorm_mul_le h.1 _ _).trans
      ((mul_le_mul hk (h.lyapunovOpNorm_finWordProd_le_one (Fin.init w))
        (lyapunovOpNorm_nonneg P _) zero_le_one).trans_eq (one_mul 1))

/-- Under a common weak Lyapunov matrix `P`, every switched trajectory product satisfies
`lyapunovOpNorm P (switchedProd S σ n) ≤ 1`. -/
theorem IsCommonWeakLyapunov.lyapunovOpNorm_switchedProd_le_one {S : κ → Matrix ι ι ℝ}
    {P : Matrix ι ι ℝ} (h : IsCommonWeakLyapunov S P) (σ : ℕ → κ) (n : ℕ) :
    lyapunovOpNorm P (switchedProd S σ n) ≤ 1 := by
  rw [switchedProd_eq_finWordProd]; exact h.lyapunovOpNorm_finWordProd_le_one _

/-- Under a common weak Lyapunov matrix `P`, `n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x)` is
antitone along every switching signal `σ` and initial state `x`. -/
theorem IsCommonWeakLyapunov.antitone_lyapunovVecNorm_switchedProd {S : κ → Matrix ι ι ℝ}
    {P : Matrix ι ι ℝ} (h : IsCommonWeakLyapunov S P) (σ : ℕ → κ) (x : ι → ℝ) :
    Antitone fun n : ℕ ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hk := (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one h.1).mp (h.2 (σ n))
  calc lyapunovVecNorm P (switchedProd S σ (n + 1) *ᵥ x)
      = lyapunovVecNorm P (S (σ n) *ᵥ (switchedProd S σ n *ᵥ x)) := by
        rw [switchedProd_succ, ← mulVec_mulVec]
    _ ≤ lyapunovOpNorm P (S (σ n)) * lyapunovVecNorm P (switchedProd S σ n *ᵥ x) :=
        lyapunovVecNorm_mulVec_le h.1 _ _
    _ ≤ 1 * lyapunovVecNorm P (switchedProd S σ n *ᵥ x) :=
        mul_le_mul_of_nonneg_right hk (lyapunovVecNorm_nonneg P _)
    _ = lyapunovVecNorm P (switchedProd S σ n *ᵥ x) := one_mul _

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_mul_lyapunovOpNorm {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (M : Matrix ι ι ℝ) :
    ‖M‖ ≤ ‖posSemidefRpow (-(1 / 2)) P‖ * lyapunovOpNorm P M * ‖posSemidefRpow (1 / 2) P‖ := by
  set S := posSemidefRpow (1 / 2) P
  set Sinv := posSemidefRpow (-(1 / 2)) P
  have hSinvS : Sinv * S = 1 := by
    rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef, neg_add_cancel,
      posSemidefRpow_zero_of_posDef hP]
  have hId : Sinv * (S * M * Sinv) * S = M := by
    calc Sinv * (S * M * Sinv) * S
        = (Sinv * S) * M * (Sinv * S) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hSinvS, one_mul, mul_one]
  calc ‖M‖ = ‖Sinv * (S * M * Sinv) * S‖ := by rw [hId]
    _ ≤ ‖Sinv * (S * M * Sinv)‖ * ‖S‖ := norm_mul_le _ _
    _ ≤ ‖Sinv‖ * ‖S * M * Sinv‖ * ‖S‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg S)
    _ = ‖Sinv‖ * lyapunovOpNorm P M * ‖S‖ := by rw [lyapunovOpNorm_eq_norm_posSemidefRpow hP M]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_of_lyapunovOpNorm_le_one {P M : Matrix ι ι ℝ} (hP : P.PosDef)
    (hM : lyapunovOpNorm P M ≤ 1) :
    ‖M‖ ≤ ‖posSemidefRpow (-(1 / 2)) P‖ * ‖posSemidefRpow (1 / 2) P‖ :=
  (l2_opNorm_le_mul_lyapunovOpNorm hP M).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring))

/-- Every matrix family admitting a common weak quadratic Lyapunov matrix is uniformly
product-bounded. -/
theorem IsCommonWeakLyapunov.isProductBounded {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (h : IsCommonWeakLyapunov S P) : IsProductBounded S := by
  open scoped Matrix.Norms.L2Operator in
  exact isProductBounded_iff_exists_bound.mpr ⟨_, fun σ n ↦
    l2_opNorm_le_of_lyapunovOpNorm_le_one h.1 (h.lyapunovOpNorm_switchedProd_le_one σ n)⟩

/-- Over a nonempty switching alphabet `κ`, existence of a common weak quadratic Lyapunov matrix
implies `generalizedSpectralRadius S ≤ 1`. -/
theorem IsCommonWeakLyapunov.generalizedSpectralRadius_le_one [Nonempty κ]
    {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (h : IsCommonWeakLyapunov S P) :
    generalizedSpectralRadius S ≤ 1 := by
  rw [generalizedSpectralRadius_def]
  refine csSup_le (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, _, rfl⟩
  have hmax : maxWordPerronRoot S n ≤ 1 := by
    rw [maxWordPerronRoot_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    exact (perronRoot_le_lyapunovOpNorm h.1 (finWordProd S w)).trans
      (h.lyapunovOpNorm_finWordProd_le_one w)
  exact Real.rpow_le_one (maxWordPerronRoot_nonneg S n) hmax (by positivity)

/-- Over a finite nonempty switching alphabet `κ`, existence of a common weak quadratic Lyapunov
matrix implies `switchedJointSpectralRadius S ≤ 1`. -/
theorem IsCommonWeakLyapunov.switchedJointSpectralRadius_le_one [Finite κ] [Nonempty κ]
    {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (h : IsCommonWeakLyapunov S P) :
    switchedJointSpectralRadius S ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  let C : ℝ := max (‖posSemidefRpow (-(1 / 2)) P‖ * ‖posSemidefRpow (1 / 2) P‖) 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hmax : ∀ n : ℕ, maxWordOpNorm S n ≤ C := fun n ↦ by
    rw [maxWordOpNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    exact (l2_opNorm_le_of_lyapunovOpNorm_le_one h.1
      (h.lyapunovOpNorm_finWordProd_le_one w)).trans (le_max_left _ _)
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrhs : Tendsto (fun n : ℕ ↦ C ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp hinv
  refine le_of_tendsto_of_tendsto (tendsto_maxWordOpNorm_rpow_switchedJointSpectralRadius S) hrhs ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  exact Real.rpow_le_rpow (maxWordOpNorm_nonneg S n) (hmax n) (by positivity)

/-- Over any finite switching alphabet `κ`, existence of a common strict quadratic Lyapunov matrix
implies absolute stability under arbitrary switching. -/
theorem IsCommonStrictLyapunov.isAbsolutelyStable [Finite κ] {S : κ → Matrix ι ι ℝ}
    {P : Matrix ι ι ℝ} (h : IsCommonStrictLyapunov S P) :
    IsAbsolutelyStable S := by
  rcases isEmpty_or_nonempty κ with hempty_k | hne_k
  · rw [isAbsolutelyStable_iff]; intro σ; exact (IsEmpty.false (σ 0)).elim
  · cases nonempty_fintype κ
    let q : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : κ ↦ lyapunovOpNorm P (S k)
    have hq_lt : q < 1 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦
        (posDef_sub_conj_iff_lyapunovOpNorm_lt_one h.1).mp (h.2 k)
    have hq_nonneg : 0 ≤ q :=
      (lyapunovOpNorm_nonneg P (S (Classical.arbitrary κ))).trans
        (Finset.le_sup' (fun k : κ ↦ lyapunovOpNorm P (S k)) (Finset.mem_univ _))
    have hprod_le : ∀ (σ : ℕ → κ) (n : ℕ), lyapunovOpNorm P (switchedProd S σ n) ≤ q ^ n := by
      intro σ n
      induction n with
      | zero =>
        rw [switchedProd_zero, pow_zero]
        rcases isEmpty_or_nonempty ι with hempty_i | hne_i
        · rw [lyapunovOpNorm_of_isEmpty]; exact zero_le_one
        · rw [lyapunovOpNorm_id h.1]
      | succ n ih =>
        rw [switchedProd_succ, pow_succ']
        have hk : lyapunovOpNorm P (S (σ n)) ≤ q :=
          Finset.le_sup' (fun k : κ ↦ lyapunovOpNorm P (S k)) (Finset.mem_univ (σ n))
        exact (lyapunovOpNorm_mul_le h.1 _ _).trans
          (mul_le_mul hk ih (lyapunovOpNorm_nonneg P _) hq_nonneg)
    rw [isAbsolutelyStable_iff]
    intro σ
    rw [isSwitchedStableAt_iff,
      h.1.posSemidef.toLyapunovSeminorm.tendsto_zero_iff_matrixOpNorm_tendsto_zero
        h.1.eq_zero_of_toLyapunovSeminorm_eq_zero]
    refine squeeze_zero
      (fun n ↦ by
        rw [h.1.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]; exact lyapunovOpNorm_nonneg P _)
      (fun n ↦ by
        rw [h.1.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]; exact hprod_le σ n)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt)

end StabilityConsequences

section CoNorm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Induced quadratic Lyapunov co-norm
`inf {lyapunovVecNorm P (A *ᵥ x) | lyapunovVecNorm P x = 1}`. -/
noncomputable def lyapunovCoNorm (P A : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun x : ι → ℝ ↦ lyapunovVecNorm P (A *ᵥ x)) '' {x | lyapunovVecNorm P x = 1})

theorem lyapunovCoNorm_def (P A : Matrix ι ι ℝ) :
    lyapunovCoNorm P A =
      sInf ((fun x : ι → ℝ ↦ lyapunovVecNorm P (A *ᵥ x)) '' {x | lyapunovVecNorm P x = 1}) := by rfl

/-- `lyapunovCoNorm P A` is nonnegative for all `P` and `A`. -/
theorem lyapunovCoNorm_nonneg (P A : Matrix ι ι ℝ) : 0 ≤ lyapunovCoNorm P A := by
  rw [lyapunovCoNorm_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact lyapunovVecNorm_nonneg P (A *ᵥ x)

/-- For `P.PosDef`, `lyapunovCoNorm P A ≤ lyapunovOpNorm P A`. -/
theorem lyapunovCoNorm_le_lyapunovOpNorm {P : Matrix ι ι ℝ} (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    lyapunovCoNorm P A ≤ lyapunovOpNorm P A := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · have himg : ((fun x : ι → ℝ ↦ lyapunovVecNorm P (A *ᵥ x)) ''
        {x | lyapunovVecNorm P x = 1}) = ∅ := by
      ext r
      simp only [mem_image, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _
      exact ne_zero_of_lyapunovVecNorm_eq_one hx (Subsingleton.elim x 0)
    rw [lyapunovCoNorm_def, himg, Real.sInf_empty]
    exact lyapunovOpNorm_nonneg P A
  · obtain ⟨x₀, hx₀1⟩ := nonempty_setOf_lyapunovVecNorm_eq_one hP
    have hx₀' : lyapunovVecNorm P x₀ = 1 := hx₀1
    have h1 : lyapunovCoNorm P A ≤ lyapunovVecNorm P (A *ᵥ x₀) := by
      rw [lyapunovCoNorm_def]
      refine csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀', rfl⟩
      rintro _ ⟨x, _, rfl⟩; exact lyapunovVecNorm_nonneg P (A *ᵥ x)
    have h2 := lyapunovVecNorm_mulVec_le hP A x₀
    rw [hx₀', mul_one] at h2
    exact h1.trans h2

/-- Lower-bound stretching inequality for `Matrix.lyapunovCoNorm` when `P.PosDef`:
`lyapunovCoNorm P A * lyapunovVecNorm P x ≤ lyapunovVecNorm P (A *ᵥ x)`. -/
theorem lyapunovCoNorm_mul_le_lyapunovVecNorm {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    lyapunovCoNorm P A * lyapunovVecNorm P x ≤ lyapunovVecNorm P (A *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨hnx_pos, hu1⟩ := pos_and_norm_inv_smul_eq_one hP hx
    have hle : lyapunovCoNorm P A ≤ lyapunovVecNorm P (A *ᵥ ((lyapunovVecNorm P x)⁻¹ • x)) := by
      rw [lyapunovCoNorm_def]
      refine csInf_le ⟨0, ?_⟩ ⟨_, hu1, rfl⟩
      rintro _ ⟨y, _, rfl⟩; exact lyapunovVecNorm_nonneg P (A *ᵥ y)
    rw [mulVec_smul, lyapunovVecNorm_smul, abs_of_pos (inv_pos.mpr hnx_pos)] at hle
    rw [mul_comm]
    exact (le_inv_mul_iff₀ hnx_pos).mp hle

/-- On a nonempty state index `ι`, `lyapunovCoNorm P A` is attained on
`{x | lyapunovVecNorm P x = 1}` whenever `P.PosDef`. -/
theorem exists_lyapunovVecNorm_eq_one_and_lyapunovCoNorm [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    ∃ x : ι → ℝ, lyapunovVecNorm P x = 1 ∧ lyapunovVecNorm P (A *ᵥ x) = lyapunovCoNorm P A := by
  have hcont : Continuous fun x : ι → ℝ ↦ lyapunovVecNorm P (A *ᵥ x) :=
    hP.posSemidef.toLyapunovSeminorm.continuous_of_fintype.comp
      (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨x₀, hx₀1, hx₀min⟩ := (isCompact_setOf_lyapunovVecNorm_eq_one hP).exists_isMinOn
    (nonempty_setOf_lyapunovVecNorm_eq_one hP) hcont.continuousOn
  have hx₀1' : lyapunovVecNorm P x₀ = 1 := hx₀1
  refine ⟨x₀, hx₀1', le_antisymm ?_ ?_⟩
  · rw [lyapunovCoNorm_def]
    refine le_csInf ((nonempty_setOf_lyapunovVecNorm_eq_one hP).image _) ?_
    rintro _ ⟨y, hy1, rfl⟩; exact hx₀min hy1
  · have h := lyapunovCoNorm_mul_le_lyapunovVecNorm hP A x₀; rwa [hx₀1', mul_one] at h

/-- On a nonempty state index `ι` with `P.PosDef`, `lyapunovCoNorm P A = 0` if and only if
`LinearMap.ker A.mulVecLin ≠ ⊥`. -/
theorem lyapunovCoNorm_eq_zero_iff_ker_ne_bot [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) :
    lyapunovCoNorm P A = 0 ↔ LinearMap.ker A.mulVecLin ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨x, hx_ker, hx_ne⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀1, hx₀co⟩ := exists_lyapunovVecNorm_eq_one_and_lyapunovCoNorm hP A
    exact ⟨x₀, LinearMap.mem_ker.mpr ((lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp
      (hx₀co.trans h0)), ne_zero_of_lyapunovVecNorm_eq_one hx₀1⟩
  · obtain ⟨hnx_pos, _⟩ := pos_and_norm_inv_smul_eq_one hP hx_ne
    have hAx : A *ᵥ x = 0 := LinearMap.mem_ker.mp hx_ker
    have hle := lyapunovCoNorm_mul_le_lyapunovVecNorm hP A x
    rw [hAx, lyapunovVecNorm_zero] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hnx_pos) (lyapunovCoNorm_nonneg P A)

end CoNorm

end LyapunovNorms

/-! ### 3. Attainment Submodules and Spectral Attainment Under Invariance -/

section AttainmentSubmodules
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posSemidef_lyapunovOpNorm_sq_smul_sub_conj {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) :
    (lyapunovOpNorm P A ^ 2 • P - Aᵀ * P * A).PosSemidef := by
  have hherm : (lyapunovOpNorm P A ^ 2 • P - Aᵀ * P * A).IsHermitian := by
    refine (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (sq_nonneg _)) hP.isHermitian).sub ?_
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_mul A hP.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_conj_mulVec, ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
    ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef, sub_nonneg, ← mul_pow]
  exact pow_le_pow_left₀ (lyapunovVecNorm_nonneg P (A *ᵥ x)) (lyapunovVecNorm_mulVec_le hP A x) 2

private lemma posSemidef_conj_sub_lyapunovCoNorm_sq_smul {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) :
    (Aᵀ * P * A - lyapunovCoNorm P A ^ 2 • P).PosSemidef := by
  have hherm : (Aᵀ * P * A - lyapunovCoNorm P A ^ 2 • P).IsHermitian := by
    refine (?_ : (Aᵀ * P * A).IsHermitian).sub
      (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (sq_nonneg _)) hP.isHermitian)
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_mul A hP.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_conj_mulVec, ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
    ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef, sub_nonneg, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (lyapunovCoNorm_nonneg P A) (lyapunovVecNorm_nonneg P x))
    (lyapunovCoNorm_mul_le_lyapunovVecNorm hP A x) 2

/-- Norm-attainment subspace `{x | lyapunovVecNorm P (A *ᵥ x) = lyapunovOpNorm P A *
lyapunovVecNorm P x}` for `P.PosDef`, realized via
`LinearMap.ker ((lyapunovOpNorm P A ^ 2 • P - Aᵀ * P * A).mulVecLin)`. -/
noncomputable def PosDef.lyapunovNormAttainingSubmodule {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) : Submodule ℝ (ι → ℝ) :=
  (LinearMap.ker ((lyapunovOpNorm P A ^ 2 • P - Aᵀ * P * A).mulVecLin)).copy
    {x | lyapunovVecNorm P (A *ᵥ x) = lyapunovOpNorm P A * lyapunovVecNorm P x}
    (Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
      rw [← (posSemidef_lyapunovOpNorm_sq_smul_sub_conj hP A).dotProduct_mulVec_zero_iff,
        star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_conj_mulVec, ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
        ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef, ← mul_pow, sub_eq_zero,
        sq_eq_sq₀ (mul_nonneg (lyapunovOpNorm_nonneg P A) (lyapunovVecNorm_nonneg P x))
          (lyapunovVecNorm_nonneg P _)]
      exact eq_comm)

@[simp, grind =]
theorem mem_lyapunovNormAttainingSubmodule_iff {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {A : Matrix ι ι ℝ} {x : ι → ℝ} :
    x ∈ hP.lyapunovNormAttainingSubmodule A ↔
      lyapunovVecNorm P (A *ᵥ x) = lyapunovOpNorm P A * lyapunovVecNorm P x := Iff.rfl

/-- Kernel formula for `Matrix.PosDef.lyapunovNormAttainingSubmodule`. -/
theorem PosDef.lyapunovNormAttainingSubmodule_eq_ker {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) :
    hP.lyapunovNormAttainingSubmodule A =
      LinearMap.ker ((lyapunovOpNorm P A ^ 2 • P - Aᵀ * P * A).mulVecLin) :=
  Submodule.copy_eq _ _ _

/-- On a nonempty state index `ι`, `hP.lyapunovNormAttainingSubmodule A` is nontrivial (`≠ ⊥`). -/
theorem PosDef.lyapunovNormAttainingSubmodule_ne_bot [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    hP.lyapunovNormAttainingSubmodule A ≠ ⊥ := by
  obtain ⟨x₀, hx₀1, hx₀A⟩ := exists_lyapunovVecNorm_eq_one_and_lyapunovOpNorm hP A
  rw [Submodule.ne_bot_iff]
  refine ⟨x₀, ?_, ne_zero_of_lyapunovVecNorm_eq_one hx₀1⟩
  rw [mem_lyapunovNormAttainingSubmodule_iff, hx₀A, hx₀1, mul_one]

/-- For a Euclidean-paracontractive matrix `A` with `lyapunovOpNorm 1 A = 1`, the Euclidean
norm-attainment subspace coincides with the fixed-point subspace `ker (1 - A)`. -/
theorem IsParacontractive.lyapunovNormAttainingSubmodule_one_eq_ker {A : Matrix ι ι ℝ}
    (hA : IsParacontractive A) (hnorm : lyapunovOpNorm 1 A = 1) :
    PosDef.one.lyapunovNormAttainingSubmodule A = LinearMap.ker ((1 - A).mulVecLin) := by
  ext x
  rw [mem_lyapunovNormAttainingSubmodule_iff, hnorm, one_mul, LinearMap.mem_ker, mulVecLin_apply,
    sub_mulVec, one_mulVec, sub_eq_zero,
    ← sq_eq_sq₀ (lyapunovVecNorm_nonneg 1 _) (lyapunovVecNorm_nonneg 1 _),
    lyapunovVecNorm_sq_of_posSemidef PosSemidef.one,
    lyapunovVecNorm_sq_of_posSemidef PosSemidef.one, one_mulVec, one_mulVec, hA.2 x]
  exact eq_comm

/-- Co-norm-attainment subspace `{x | lyapunovVecNorm P (A *ᵥ x) = lyapunovCoNorm P A *
lyapunovVecNorm P x}` for `P.PosDef`, realized via
`LinearMap.ker ((Aᵀ * P * A - lyapunovCoNorm P A ^ 2 • P).mulVecLin)`. -/
noncomputable def PosDef.lyapunovCoNormAttainingSubmodule {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) : Submodule ℝ (ι → ℝ) :=
  (LinearMap.ker ((Aᵀ * P * A - lyapunovCoNorm P A ^ 2 • P).mulVecLin)).copy
    {x | lyapunovVecNorm P (A *ᵥ x) = lyapunovCoNorm P A * lyapunovVecNorm P x}
    (Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
      rw [← (posSemidef_conj_sub_lyapunovCoNorm_sq_smul hP A).dotProduct_mulVec_zero_iff,
        star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_conj_mulVec, ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
        ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef, ← mul_pow, sub_eq_zero,
        sq_eq_sq₀ (lyapunovVecNorm_nonneg P _)
          (mul_nonneg (lyapunovCoNorm_nonneg P A) (lyapunovVecNorm_nonneg P x))])

@[simp, grind =]
theorem mem_lyapunovCoNormAttainingSubmodule_iff {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {A : Matrix ι ι ℝ} {x : ι → ℝ} :
    x ∈ hP.lyapunovCoNormAttainingSubmodule A ↔
      lyapunovVecNorm P (A *ᵥ x) = lyapunovCoNorm P A * lyapunovVecNorm P x := Iff.rfl

/-- Kernel formula for `Matrix.PosDef.lyapunovCoNormAttainingSubmodule`. -/
theorem PosDef.lyapunovCoNormAttainingSubmodule_eq_ker {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) :
    hP.lyapunovCoNormAttainingSubmodule A =
      LinearMap.ker ((Aᵀ * P * A - lyapunovCoNorm P A ^ 2 • P).mulVecLin) :=
  Submodule.copy_eq _ _ _

/-- On a nonempty state index `ι`, `hP.lyapunovCoNormAttainingSubmodule A` is nontrivial (`≠ ⊥`). -/
theorem PosDef.lyapunovCoNormAttainingSubmodule_ne_bot [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    hP.lyapunovCoNormAttainingSubmodule A ≠ ⊥ := by
  obtain ⟨x₀, hx₀1, hx₀A⟩ := exists_lyapunovVecNorm_eq_one_and_lyapunovCoNorm hP A
  rw [Submodule.ne_bot_iff]
  refine ⟨x₀, ?_, ne_zero_of_lyapunovVecNorm_eq_one hx₀1⟩
  rw [mem_lyapunovCoNormAttainingSubmodule_iff, hx₀A, hx₀1, mul_one]

/-- Isometric (unit-stretching) subspace `{x | lyapunovVecNorm P (A *ᵥ x) = lyapunovVecNorm P x}`
for `P.PosDef` and `(P - Aᵀ * P * A).PosSemidef`, realized via
`LinearMap.ker ((P - Aᵀ * P * A).mulVecLin)`. -/
noncomputable def PosDef.lyapunovUnitSubmodule {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {A : Matrix ι ι ℝ} (hPA : (P - Aᵀ * P * A).PosSemidef) : Submodule ℝ (ι → ℝ) :=
  (LinearMap.ker ((P - Aᵀ * P * A).mulVecLin)).copy
    {x | lyapunovVecNorm P (A *ᵥ x) = lyapunovVecNorm P x}
    (Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
      rw [← hPA.dotProduct_mulVec_zero_iff, star_trivial, dotProduct_stein_eq_sq_sub_sq hP,
        sub_eq_zero, sq_eq_sq₀ (lyapunovVecNorm_nonneg P _) (lyapunovVecNorm_nonneg P _)]
      exact eq_comm)

@[simp, grind =]
theorem mem_lyapunovUnitSubmodule_iff {P : Matrix ι ι ℝ} (hP : P.PosDef) {A : Matrix ι ι ℝ}
    (hPA : (P - Aᵀ * P * A).PosSemidef) {x : ι → ℝ} :
    x ∈ hP.lyapunovUnitSubmodule hPA ↔ lyapunovVecNorm P (A *ᵥ x) = lyapunovVecNorm P x := Iff.rfl

/-- Kernel formula `hP.lyapunovUnitSubmodule hPA = LinearMap.ker ((P - Aᵀ * P * A).mulVecLin)`. -/
theorem PosDef.lyapunovUnitSubmodule_eq_ker {P : Matrix ι ι ℝ} (hP : P.PosDef) {A : Matrix ι ι ℝ}
    (hPA : (P - Aᵀ * P * A).PosSemidef) :
    hP.lyapunovUnitSubmodule hPA = LinearMap.ker ((P - Aᵀ * P * A).mulVecLin) :=
  Submodule.copy_eq _ _ _

/-- The isometric subspace `hP.lyapunovUnitSubmodule hPA` is trivial (`= ⊥`) if and only if
`lyapunovOpNorm P A < 1`. -/
theorem PosDef.lyapunovUnitSubmodule_eq_bot_iff {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {A : Matrix ι ι ℝ} (hPA : (P - Aᵀ * P * A).PosSemidef) :
    hP.lyapunovUnitSubmodule hPA = ⊥ ↔ lyapunovOpNorm P A < 1 := by
  rw [hP.lyapunovUnitSubmodule_eq_ker hPA, LinearMap.ker_eq_bot]
  change Function.Injective (P - Aᵀ * P * A).mulVec ↔ _
  rw [← hPA.posDef_iff_mulVec_injective, posDef_sub_conj_iff_lyapunovOpNorm_lt_one hP]

/-- When `lyapunovOpNorm P A = 1`, `hP.lyapunovUnitSubmodule hPA` coincides with
`hP.lyapunovNormAttainingSubmodule A`. -/
theorem PosDef.lyapunovUnitSubmodule_eq_lyapunovNormAttainingSubmodule {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {A : Matrix ι ι ℝ} (hPA : (P - Aᵀ * P * A).PosSemidef)
    (hnorm : lyapunovOpNorm P A = 1) :
    hP.lyapunovUnitSubmodule hPA = hP.lyapunovNormAttainingSubmodule A := by
  ext x; simp [hnorm]

/-- If `lyapunovOpNorm P A = 1` and `hP.lyapunovNormAttainingSubmodule A` is `A`-invariant, then
`A` maps `hP.lyapunovNormAttainingSubmodule A` bijectively onto itself. -/
theorem map_lyapunovNormAttainingSubmodule_eq_of_mapsTo {P A : Matrix ι ι ℝ} (hP : P.PosDef)
    (hnorm : lyapunovOpNorm P A = 1)
    (hinv : ∀ x ∈ hP.lyapunovNormAttainingSubmodule A,
      A *ᵥ x ∈ hP.lyapunovNormAttainingSubmodule A) :
    Submodule.map A.mulVecLin (hP.lyapunovNormAttainingSubmodule A) =
      hP.lyapunovNormAttainingSubmodule A := by
  set K := hP.lyapunovNormAttainingSubmodule A
  let f : K →ₗ[ℝ] K := A.mulVecLin.restrict hinv
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨x, hx⟩ hfx
    have hAx : A *ᵥ x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hfx)
    have hx' : lyapunovVecNorm P (A *ᵥ x) = 1 * lyapunovVecNorm P x := by
      simpa only [K, mem_lyapunovNormAttainingSubmodule_iff, hnorm] using hx
    rw [hAx, lyapunovVecNorm_zero, one_mul] at hx'
    exact Subtype.ext ((lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp hx'.symm)
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩; exact hinv x hx
  · obtain ⟨⟨x, hx⟩, hxy⟩ := hsurj ⟨y, hy⟩
    exact ⟨x, hx, congrArg Subtype.val hxy⟩

/-- **Spectral Attainment Under Invariance**: if `P.PosDef`, `lyapunovOpNorm P A = 1`, and
`hP.lyapunovNormAttainingSubmodule A` is `A`-invariant, then `perronRoot A = 1`. -/
theorem perronRoot_eq_one_of_mapsTo_lyapunovNormAttainingSubmodule {P A : Matrix ι ι ℝ}
    (hP : P.PosDef) (hnorm : lyapunovOpNorm P A = 1)
    (hinv : ∀ x ∈ hP.lyapunovNormAttainingSubmodule A,
      A *ᵥ x ∈ hP.lyapunovNormAttainingSubmodule A) :
    perronRoot A = 1 := by
  have _ : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    rw [lyapunovOpNorm_of_isEmpty] at hnorm
    exact zero_ne_one hnorm
  refine le_antisymm (hnorm ▸ perronRoot_le_lyapunovOpNorm hP A) ?_
  by_contra! hlt
  have hschur : A.IsSchurStable := isSchurStable_iff_perronRoot_lt_one.mpr hlt
  obtain ⟨x₀, hx₀1, hx₀A⟩ := exists_lyapunovVecNorm_eq_one_and_lyapunovOpNorm hP A
  have hx₀_mem : x₀ ∈ hP.lyapunovNormAttainingSubmodule A := by
    rw [mem_lyapunovNormAttainingSubmodule_iff, hx₀A, hx₀1, mul_one]
  have hpow : ∀ n : ℕ, (A ^ n) *ᵥ x₀ ∈ hP.lyapunovNormAttainingSubmodule A ∧
      lyapunovVecNorm P ((A ^ n) *ᵥ x₀) = 1 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using hx₀_mem, by simpa using hx₀1⟩
    | succ n ih =>
      have hstep : (A ^ (n + 1)) *ᵥ x₀ = A *ᵥ ((A ^ n) *ᵥ x₀) := by rw [pow_succ', ← mulVec_mulVec]
      rw [hstep]
      refine ⟨hinv _ ih.1, ?_⟩
      rw [(mem_lyapunovNormAttainingSubmodule_iff hP).mp ih.1, hnorm, one_mul, ih.2]
  have hconst : Tendsto (fun n : ℕ ↦ lyapunovVecNorm P ((A ^ n) *ᵥ x₀)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ ((hpow n).2).symm
  exact zero_ne_one (tendsto_nhds_unique
    (tendsto_lyapunovVecNorm_pow_mulVec_zero hP hschur x₀) hconst)

end AttainmentSubmodules

/-! ### 4. Vaidyanathan--Liu Power Strictification and Exponent Sharpness -/

section VaidyanathanLiu

section PowerStrictification
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pow_card_eq_sum_lt_card (A : Matrix ι ι ℝ) :
    A ^ Fintype.card ι =
      ∑ i : Fin (Fintype.card ι), (-A.charpoly.coeff i.val) • A ^ i.val := by
  have hlead : A.charpoly.coeff (Fintype.card ι) = 1 :=
    A.charpoly_natDegree_eq_dim ▸ A.charpoly_monic.coeff_natDegree
  have hch : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Finset.sum_range_succ, hlead,
    one_smul, ← Fin.sum_univ_eq_sum_range (fun k ↦ A.charpoly.coeff k • A ^ k) (Fintype.card ι)]
    at hch
  rw [eq_neg_of_add_eq_zero_right hch, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (neg_smul (A.charpoly.coeff i.val) (A ^ i.val)).symm

/-- **Vaidyanathan--Liu Power Strictification Theorem**: if `P.PosDef`, `(P - Aᵀ * P * A)` is
positive semidefinite, and `perronRoot A < 1`, then `(P - (A ^ Fintype.card ι)ᵀ * P *
(A ^ Fintype.card ι))` is strictly positive definite. -/
theorem posDef_sub_pow_card_conj_of_posSemidef_of_perronRoot_lt_one {P A : Matrix ι ι ℝ}
    (hP : P.PosDef) (hPA : (P - Aᵀ * P * A).PosSemidef) (hρ : perronRoot A < 1) :
    (P - (A ^ Fintype.card ι)ᵀ * P * (A ^ Fintype.card ι)).PosDef := by
  set d := Fintype.card ι
  have hAd_psd : (P - (A ^ d)ᵀ * P * (A ^ d)).PosSemidef := by
    rw [transpose_pow, ← sum_conj_steinLinearMap A P d]
    refine posSemidef_sum (Finset.range d) fun k _ ↦ ?_
    rw [steinLinearMap_apply, ← transpose_pow, ← conjTranspose_eq_transpose_of_trivial]
    exact hPA.conjTranspose_mul_mul_same (A ^ k)
  rcases isEmpty_or_nonempty ι with hempty | hne
  · exact PosDef.of_dotProduct_mulVec_pos hAd_psd.isHermitian fun x hx ↦
      (hx (Subsingleton.elim x 0)).elim
  · have hd_pos : 0 < d := Fintype.card_pos
    have hschur : A.IsSchurStable := isSchurStable_iff_perronRoot_lt_one.mpr hρ
    by_contra hnotPD
    rw [hAd_psd.posDef_iff_mulVec_injective] at hnotPD
    have hker_ne : LinearMap.ker (P - (A ^ d)ᵀ * P * (A ^ d)).mulVecLin ≠ ⊥ :=
      fun hbot ↦ hnotPD (LinearMap.ker_eq_bot.mp hbot)
    obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
    have hx₀_zero : (P - (A ^ d)ᵀ * P * (A ^ d)) *ᵥ x₀ = 0 := LinearMap.mem_ker.mp hx₀_ker
    have hsum0 : ∑ k ∈ Finset.range d,
        ((A ^ k) *ᵥ x₀) ⬝ᵥ (steinLinearMap A P *ᵥ ((A ^ k) *ᵥ x₀)) = 0 := by
      rw [sum_dotProduct_steinLinearMap_pow_mulVec, ← dotProduct_conj_mulVec, ← dotProduct_sub,
        ← sub_mulVec, hx₀_zero, dotProduct_zero]
    have hterm0 : ∀ k < d, (A ^ k) *ᵥ x₀ ∈ hP.lyapunovUnitSubmodule hPA := fun k hk ↦ by
      have hk0 : ((A ^ k) *ᵥ x₀) ⬝ᵥ ((P - Aᵀ * P * A) *ᵥ ((A ^ k) *ᵥ x₀)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
          simpa only [steinLinearMap_apply, star_trivial] using
            hPA.dotProduct_mulVec_nonneg ((A ^ j) *ᵥ x₀)).mp hsum0 k (Finset.mem_range.mpr hk)
      rw [PosDef.lyapunovUnitSubmodule_eq_ker, LinearMap.mem_ker, mulVecLin_apply]
      exact hPA.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hk0)
    let f : Fin d → ι → ℝ := fun i ↦ (A ^ i.val) *ᵥ x₀
    let W : Submodule ℝ (ι → ℝ) := Submodule.span ℝ (Set.range f)
    have hW_le : W ≤ hP.lyapunovUnitSubmodule hPA := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hterm0 i.val i.isLt
    have hAd_mem : (A ^ d) *ᵥ x₀ ∈ W := by
      have hexp : (A ^ d) *ᵥ x₀ = ∑ i : Fin d, (-A.charpoly.coeff i.val) • f i := by
        conv_lhs => rw [pow_card_eq_sum_lt_card A]
        rw [sum_mulVec]
        exact Finset.sum_congr rfl fun i _ ↦ smul_mulVec (-A.charpoly.coeff i.val) (A ^ i.val) x₀
      rw [hexp]
      exact Submodule.sum_mem W fun i _ ↦
        Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_range_self i))
    have hW_inv : ∀ w ∈ W, A *ᵥ w ∈ W := fun w hw ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ ihu ihv ↦ by rw [mulVec_add]; exact W.add_mem ihu ihv)
        (fun c u _ ihu ↦ by rw [mulVec_smul]; exact W.smul_mem c ihu) hw
      rintro _ ⟨i, rfl⟩
      dsimp [f]; rw [mulVec_mulVec, ← pow_succ']
      by_cases hlt : i.val + 1 < d
      · exact Submodule.subset_span ⟨⟨i.val + 1, hlt⟩, rfl⟩
      · have heq : i.val + 1 = d := by omega
        rwa [heq]
    have hx₀_W : x₀ ∈ W := by
      have h0 : f ⟨0, hd_pos⟩ ∈ W :=
        Submodule.subset_span (Set.mem_range_self (⟨0, hd_pos⟩ : Fin d))
      simpa [f] using h0
    have hpow : ∀ n : ℕ, (A ^ n) *ᵥ x₀ ∈ W ∧
        lyapunovVecNorm P ((A ^ n) *ᵥ x₀) = lyapunovVecNorm P x₀ := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using hx₀_W, by simp⟩
      | succ n ih =>
        have hstep : (A ^ (n + 1)) *ᵥ x₀ = A *ᵥ ((A ^ n) *ᵥ x₀) := by
          rw [pow_succ', ← mulVec_mulVec]
        rw [hstep]
        exact ⟨hW_inv _ ih.1, by rw [(mem_lyapunovUnitSubmodule_iff hP hPA).mp (hW_le ih.1), ih.2]⟩
    have hconst : Tendsto (fun n : ℕ ↦ lyapunovVecNorm P ((A ^ n) *ᵥ x₀)) atTop
        (𝓝 (lyapunovVecNorm P x₀)) :=
      tendsto_const_nhds.congr fun n ↦ ((hpow n).2).symm
    exact hx₀_ne ((lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp
      (tendsto_nhds_unique hconst (tendsto_lyapunovVecNorm_pow_mulVec_zero hP hschur x₀)))

/-- Operator-norm form of Vaidyanathan--Liu power strictification: if `P.PosDef`,
`(P - Aᵀ * P * A).PosSemidef`, and `perronRoot A < 1`, then
`lyapunovOpNorm P (A ^ Fintype.card ι) < 1`. -/
theorem lyapunovOpNorm_pow_card_lt_one_of_posSemidef_of_perronRoot_lt_one {P A : Matrix ι ι ℝ}
    (hP : P.PosDef) (hPA : (P - Aᵀ * P * A).PosSemidef) (hρ : perronRoot A < 1) :
    lyapunovOpNorm P (A ^ Fintype.card ι) < 1 :=
  (posDef_sub_conj_iff_lyapunovOpNorm_lt_one hP).mp
    (posDef_sub_pow_card_conj_of_posSemidef_of_perronRoot_lt_one hP hPA hρ)

end PowerStrictification

section Sharpness

private def superdiagShift (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0

private lemma superdiagShift_pow_apply (d k : ℕ) (i j : Fin d) :
    (superdiagShift d ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; simp [Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ b : Fin d, (superdiagShift d ^ k) i b * superdiagShift d b j =
        (if i.val + k = b.val then (1 : ℝ) else 0) * if b.val + 1 = j.val then 1 else 0 :=
      fun b ↦ by rw [ih i b]; rfl
    simp_rw [hterm]
    split_ifs with h
    · have hik : i.val + k < d := by omega
      rw [Finset.sum_eq_single (⟨i.val + k, hik⟩ : Fin d)]
      · have h1 : (i.val + k) + 1 = j.val := by omega
        simp [h1]
      · intro b _ hb
        have hb' : i.val + k ≠ b.val := fun heq ↦ hb (Fin.ext heq.symm)
        simp [hb']
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun b _ ↦ by split_ifs <;> first | omega | ring

/-- Concrete `Fin 2` sharpness witness for Vaidyanathan--Liu power strictification: the nilpotent
Jordan block `E₁₂ = [[0, 1], [0, 0]]` satisfies `perronRoot E₁₂ = 0 < 1` and
`(1 - E₁₂ᵀ * 1 * E₁₂).PosSemidef`, yet `lyapunovOpNorm 1 E₁₂ = 1` (`1 - E₁₂ᵀ * 1 * E₁₂` is not
`PosDef`), whereas `(1 - (E₁₂ ^ 2)ᵀ * 1 * (E₁₂ ^ 2)).PosDef` and
`lyapunovOpNorm 1 (E₁₂ ^ 2) = 0 < 1`. -/
theorem vaidyanathanLiu_sharpness_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
    perronRoot E = 0 ∧ (1 - Eᵀ * 1 * E).PosSemidef ∧ ¬ (1 - Eᵀ * 1 * E).PosDef ∧
      lyapunovOpNorm 1 E = 1 ∧ (1 - (E ^ 2)ᵀ * 1 * (E ^ 2)).PosDef ∧
      lyapunovOpNorm 1 (E ^ 2) = 0 := by
  dsimp only
  set E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  have h1_sub : (1 - Eᵀ * 1 * E) = diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  have hpsd : (1 - Eᵀ * 1 * E).PosSemidef := by
    rw [h1_sub]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnot_pd : ¬ (1 - Eᵀ * 1 * E).PosDef := by
    rw [h1_sub, posDef_diagonal_iff]; intro hall; have h1 := hall 1; norm_num at h1
  have hnorm1 : lyapunovOpNorm 1 E = 1 := by
    have hle := (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one PosDef.one).mp hpsd
    have hge : ¬ lyapunovOpNorm 1 E < 1 := fun hlt ↦
      hnot_pd ((posDef_sub_conj_iff_lyapunovOpNorm_lt_one PosDef.one).mpr hlt)
    linarith
  have hE2 : E ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, sq, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨perronRoot_fin_two_nilpotent, hpsd, hnot_pd, hnorm1, ?_, ?_⟩
  · rw [hE2, transpose_zero, zero_mul, mul_zero, sub_zero]; exact PosDef.one
  · rw [hE2, lyapunovOpNorm_zero]

/-- Sharpness of the exponent `d` in Vaidyanathan--Liu power strictification across every dimension
`d ≥ 2`: there exists `J : Matrix (Fin d) (Fin d) ℝ` with `perronRoot J = 0 < 1` and
`(1 - Jᵀ * 1 * J).PosSemidef` such that `(1 - (J ^ d)ᵀ * 1 * (J ^ d)).PosDef`, while
`(1 - (J ^ (d - 1))ᵀ * 1 * (J ^ (d - 1)))` is not positive definite and
`lyapunovOpNorm 1 (J ^ (d - 1)) = 1`. -/
theorem exists_posSemidef_sub_conj_not_posDef_pow_pred_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ J : Matrix (Fin d) (Fin d) ℝ,
      perronRoot J = 0 ∧ (1 - Jᵀ * 1 * J).PosSemidef ∧ (1 - (J ^ d)ᵀ * 1 * (J ^ d)).PosDef ∧
      ¬ (1 - (J ^ (d - 1))ᵀ * 1 * (J ^ (d - 1))).PosDef ∧ lyapunovOpNorm 1 (J ^ (d - 1)) = 1 := by
  have hd_pos : 0 < d := by omega
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let J := superdiagShift d
  have hJd : J ^ d = 0 := by
    ext i j; rw [superdiagShift_pow_apply, Matrix.zero_apply]; split_ifs <;> [omega; rfl]
  have hρ0 : perronRoot J = 0 := by
    have hnn : ∀ i j, 0 ≤ J i j := fun i j ↦ by
      dsimp [J, superdiagShift]; split_ifs <;> norm_num
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (perronRoot_nonneg J)
    rw [zero_add]
    have hrow : ∀ i : Fin d, ∑ j : Fin d, (J ^ d) i j < ε ^ d := fun i ↦ by
      rw [hJd]; simp [pow_pos hε d]
    have hlt := perronRoot_lt_of_pow_rowSum_lt hnn hd_pos hrow
    exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg J) hε.le (by omega)).mp hlt)
  have hJ_psd : (1 - Jᵀ * 1 * J).PosSemidef := by
    have hdiag : 1 - Jᵀ * 1 * J =
        diagonal (fun j : Fin d ↦ if j.val = 0 then (1 : ℝ) else 0) := by
      ext i j
      rw [mul_one, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [transpose_apply, J, superdiagShift, of_apply, ↓reduceIte]
        split_ifs with hi0
        · have hsum : (∑ k : Fin d, (if k.val + 1 = i.val then (1 : ℝ) else 0) *
              if k.val + 1 = i.val then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> first | omega | ring
          linarith
        · have hsum : (∑ k : Fin d, (if k.val + 1 = i.val then (1 : ℝ) else 0) *
              if k.val + 1 = i.val then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin d)]
            · simp [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
            · intro k _ hk
              have hk' : k.val + 1 ≠ i.val := fun heq ↦ hk (Fin.ext (by simp; omega))
              simp [hk']
            · intro habs; exact (habs (Finset.mem_univ _)).elim
          linarith
      · simp only [hij, ↓reduceIte, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [transpose_apply, J, superdiagShift, of_apply]
        split_ifs with hki hkj
        · exact (hij (Fin.ext (by omega))).elim
        · ring
        · ring
        · ring
    rw [hdiag]
    exact PosSemidef.diagonal fun j ↦ by split_ifs <;> norm_num
  have hJd_pd : (1 - (J ^ d)ᵀ * 1 * (J ^ d)).PosDef := by
    rw [hJd, transpose_zero, zero_mul, mul_zero, sub_zero]; exact PosDef.one
  let ed : Fin d → ℝ := Pi.single ⟨d - 1, by omega⟩ 1
  let e0 : Fin d → ℝ := Pi.single ⟨0, hd_pos⟩ 1
  have hJpred_ed : (J ^ (d - 1)) *ᵥ ed = e0 := by
    ext i
    rw [mulVec, dotProduct, Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin d)]
    · rw [superdiagShift_pow_apply]
      simp only [ed, e0, Pi.single_apply, ↓reduceIte, mul_one, Fin.ext_iff]
      split_ifs <;> first | omega | rfl
    · intro k _ hk; simp [ed, Pi.single_eq_of_ne hk]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have hnot_pd : ¬ (1 - (J ^ (d - 1))ᵀ * 1 * (J ^ (d - 1))).PosDef := by
    intro hpd
    have hed_ne : ed ≠ 0 := fun hz ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [ed] using congrFun hz ⟨d - 1, by omega⟩)
    have hpos := hpd.dotProduct_mulVec_pos hed_ne
    rw [star_trivial, mul_one, sub_mulVec, dotProduct_sub, one_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, hJpred_ed] at hpos
    have hed_dot : ed ⬝ᵥ ed = 1 := by simp [ed, dotProduct, Pi.single_apply]
    have he0_dot : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
    linarith
  have hnorm_pred : lyapunovOpNorm 1 (J ^ (d - 1)) = 1 := by
    have hle1 := (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one PosDef.one).mp hJ_psd
    have hpow_le : lyapunovOpNorm 1 (J ^ (d - 1)) ≤ 1 :=
      (lyapunovOpNorm_pow_le PosDef.one J (d - 1)).trans
        ((pow_le_pow_left₀ (lyapunovOpNorm_nonneg 1 J) hle1 (d - 1)).trans_eq (one_pow _))
    have hnot_lt : ¬ lyapunovOpNorm 1 (J ^ (d - 1)) < 1 := fun hlt ↦
      hnot_pd ((posDef_sub_conj_iff_lyapunovOpNorm_lt_one PosDef.one).mpr hlt)
    linarith
  exact ⟨J, hρ0, hJ_psd, hJd_pd, hnot_pd, hnorm_pred⟩

end Sharpness

end VaidyanathanLiu

/-! ### 5. Dai--Huang--Xiao Weak-Lyapunov Conjecture and Base Cases -/

section DaiHuangXiaoConjecture

/-- Dimension-`d` slice of the **Dai--Huang--Xiao Weak-Lyapunov Conjecture** (Dai, Huang, and Xiao,
*IEEE Trans. Automat. Control* 58(7), 1798--1802, 2013): every pair
`S : Fin 2 → Matrix (Fin d) (Fin d) ℝ` admitting a common weak quadratic Lyapunov matrix that is
periodically switched-stable is absolutely stable. -/
def DaiHuangXiaoWeakLyapunovConjectureAt (d : ℕ) : Prop :=
  ∀ S : Fin 2 → Matrix (Fin d) (Fin d) ℝ,
    HasCommonWeakLyapunov S → IsPeriodicallySwitchedStable S → IsAbsolutelyStable S

theorem daiHuangXiaoWeakLyapunovConjectureAt_def (d : ℕ) :
    DaiHuangXiaoWeakLyapunovConjectureAt d =
      (∀ S : Fin 2 → Matrix (Fin d) (Fin d) ℝ,
        HasCommonWeakLyapunov S → IsPeriodicallySwitchedStable S → IsAbsolutelyStable S) := by rfl

@[simp, grind =]
theorem daiHuangXiaoWeakLyapunovConjectureAt_iff {d : ℕ} :
    DaiHuangXiaoWeakLyapunovConjectureAt d ↔
      ∀ S : Fin 2 → Matrix (Fin d) (Fin d) ℝ,
        HasCommonWeakLyapunov S → IsPeriodicallySwitchedStable S → IsAbsolutelyStable S := Iff.rfl

/-- **Dai--Huang--Xiao Weak-Lyapunov Conjecture** (Dai, Huang, and Xiao, *IEEE Trans. Automat.
Control* 58(7), 1798--1802, 2013): for every state-space dimension `d ≥ 4`, every pair of `d × d`
real matrices admitting a common weak quadratic Lyapunov matrix that is periodically
switched-stable is absolutely stable. -/
def DaiHuangXiaoWeakLyapunovConjecture : Prop :=
  ∀ d ≥ 4, DaiHuangXiaoWeakLyapunovConjectureAt d

theorem daiHuangXiaoWeakLyapunovConjecture_def :
    DaiHuangXiaoWeakLyapunovConjecture = ∀ d ≥ 4, DaiHuangXiaoWeakLyapunovConjectureAt d := by rfl

@[simp, grind =]
theorem daiHuangXiaoWeakLyapunovConjecture_iff :
    DaiHuangXiaoWeakLyapunovConjecture ↔ ∀ d ≥ 4, DaiHuangXiaoWeakLyapunovConjectureAt d := Iff.rfl

/-- Conditional elimination of `Matrix.DaiHuangXiaoWeakLyapunovConjecture` in dimension `d ≥ 4`. -/
theorem DaiHuangXiaoWeakLyapunovConjecture.isAbsolutelyStable
    (hconj : DaiHuangXiaoWeakLyapunovConjecture) {d : ℕ} (hd : 4 ≤ d)
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} (hL : HasCommonWeakLyapunov S)
    (hper : IsPeriodicallySwitchedStable S) :
    IsAbsolutelyStable S :=
  hconj d hd S hL hper

/-- Forward implication of the spectral-finiteness equivalence for
`Matrix.DaiHuangXiaoWeakLyapunovConjectureAt`: if `DaiHuangXiaoWeakLyapunovConjectureAt d` holds
(`d ≥ 1`), then every weak-Lyapunov pair `S : Fin 2 → Matrix (Fin d) (Fin d) ℝ` with
`generalizedSpectralRadius S = 1` satisfies `HasSpectralFiniteness S`. -/
theorem hasSpectralFiniteness_of_daiHuangXiaoWeakLyapunovConjectureAt {d : ℕ} (hd : 1 ≤ d)
    (hconj : DaiHuangXiaoWeakLyapunovConjectureAt d)
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} (hL : HasCommonWeakLyapunov S)
    (hρ : generalizedSpectralRadius S = 1) :
    HasSpectralFiniteness S := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  by_contra hnot_fin
  have hper : IsPeriodicallySwitchedStable S := by
    rw [isPeriodicallySwitchedStable_iff]
    intro l hl w
    have hle : perronRoot (finWordProd S w) ≤ 1 := by
      simpa only [hρ, one_pow] using perronRoot_finWordProd_le_generalizedSpectralRadius_pow S hl w
    refine lt_of_le_of_ne hle fun heq ↦ hnot_fin <| hasSpectralFiniteness_iff.mpr ⟨l, hl, w, ?_⟩
    rw [heq, Real.one_rpow, hρ]
  exact (hconj S hL hper).generalizedSpectralRadius_lt_one.ne hρ

/-- Unconditional validity of `DaiHuangXiaoWeakLyapunovConjectureAt 0` on the zero-dimensional
state space. -/
theorem daiHuangXiaoWeakLyapunovConjectureAt_zero : DaiHuangXiaoWeakLyapunovConjectureAt 0 := by
  intro S _ _
  rw [isAbsolutelyStable_iff]
  intro σ
  rw [isSwitchedStableAt_iff]
  exact tendsto_const_nhds.congr fun n ↦ Subsingleton.elim 0 (switchedProd S σ n)

private lemma perronRoot_fin_one_eq_abs (A : Matrix (Fin 1) (Fin 1) ℝ) :
    perronRoot A = |A 0 0| := by
  have hA : A = A 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  have hρ1 : perronRoot (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    perronRoot_eq_one_of_mapsTo_lyapunovNormAttainingSubmodule PosDef.one
      (lyapunovOpNorm_id PosDef.one) fun x hx ↦ by rwa [one_mulVec]
  conv_lhs => rw [hA]
  rw [perronRoot_smul_real, hρ1, mul_one]

/-- In dimension `d = 1`, every periodically switched-stable finite nonempty family
`S : κ → Matrix (Fin 1) (Fin 1) ℝ` is unconditionally absolutely stable. -/
theorem isAbsolutelyStable_of_isPeriodicallySwitchedStable_fin_one {κ : Type*} [Finite κ]
    [Nonempty κ] {S : κ → Matrix (Fin 1) (Fin 1) ℝ} (hper : IsPeriodicallySwitchedStable S) :
    IsAbsolutelyStable S := by
  open scoped Matrix.Norms.L2Operator in
  rw [isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one]
  obtain ⟨w, hw⟩ := exists_finWordProd_norm_eq_maxWordOpNorm S 1
  have hnorm_eq : ‖finWordProd S w‖ = perronRoot (finWordProd S w) := by
    set A := finWordProd S w
    have hA : A = A 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [← lyapunovOpNorm_one, lyapunovOpNorm_id PosDef.one]
    rw [perronRoot_fin_one_eq_abs]
    conv_lhs => rw [hA]
    rw [norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
  have hmax_lt : maxWordOpNorm S 1 < 1 := by
    rw [← hw, hnorm_eq]; exact isPeriodicallySwitchedStable_iff.mp hper le_rfl w
  exact (switchedJointSpectralRadius_le_maxWordOpNorm_rpow S le_rfl).trans_lt
    (by simpa using hmax_lt)

/-- Unconditional validity of `DaiHuangXiaoWeakLyapunovConjectureAt 1`. -/
theorem daiHuangXiaoWeakLyapunovConjectureAt_one : DaiHuangXiaoWeakLyapunovConjectureAt 1 :=
  fun _ _ hper ↦ isAbsolutelyStable_of_isPeriodicallySwitchedStable_fin_one hper

end DaiHuangXiaoConjecture

end Matrix
