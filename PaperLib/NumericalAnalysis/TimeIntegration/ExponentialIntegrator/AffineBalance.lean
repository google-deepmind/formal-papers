module

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradient
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Exponential-$\varphi_1$ Affine Energy Balance, Dissipative Matrices, and EAVF Integrators

Foundational theory for structure-preserving exponential-gradient integrators on finite-dimensional
spaces:

1. **Exponential-$\varphi_1$ reflection and constant-forcing Duhamel identities**:
   unconditional Banach-algebraic identities $\exp(a) \varphi_1(-a) = \varphi_1(a) =
   \varphi_1(-a) \exp(a)$ and the constant-forcing Duhamel step formula.
2. **Dissipative structure matrices and singular-free exponential-$\varphi_1$ energy balance**:
   non-symmetric dissipative matrices `Matrix.IsQuadNonpos` ($x^{\mathsf{T}} J x \le 0$), exact
   singular-free quadratic-linear energy balance along `NumericalAnalysis.expPhiAffineFlow`,
   matrix exponential congruence bounds, and quadratic-linear conservation and dissipation laws.
3. **Two-point discrete gradients, AVF, and EAVF**:
   `NumericalAnalysis.IsTwoPointDiscreteGradient`,
   `NumericalAnalysis.IsSymmetricTwoPointDiscreteGradient`, Quispel–McLaren AVF
   (`NumericalAnalysis.avfDiscreteGradient`), bridges to `NumericalAnalysis.IsDiscreteGradient` and
   `NumericalAnalysis.avgDiscreteGradient`, and EAVF (`NumericalAnalysis.IsEAVFStep`) with exact
   energy balance and unconditional time-reversal.

## Main declarations

- **Section 1**: `NumericalAnalysis.exp_mul_phiSeries_one_neg`,
  `NumericalAnalysis.phiSeries_one_neg_mul_exp`,
  `NumericalAnalysis.matrix_exp_mul_phiSeries_one_neg`,
  `NumericalAnalysis.matrix_phiSeries_one_neg_mul_exp`,
  `NumericalAnalysis.duhamel_const_eq_phiSeries_one`.
- **Section 2**: `Matrix.IsQuadNonpos`, `Matrix.isQuadNonpos_def`, `Matrix.isQuadNonpos_iff`,
  `Matrix.dotProduct_mulVec_self_eq_zero_of_skewSymm`, `Matrix.IsQuadNonpos.of_skewSymm`,
  `Matrix.PosSemidef.isQuadNonpos_of_neg`, `Matrix.IsSymm.isQuadNonpos_iff_posSemidef_neg`,
  `Matrix.isQuadNonpos_iff_posSemidef_neg_transpose_add`,
  `Matrix.exists_isQuadNonpos_not_isSymm_fin_two`, `NumericalAnalysis.expPhiAffineFlow`,
  `NumericalAnalysis.expPhiAffineFlow_def`, `NumericalAnalysis.expPhiAffineFlow_zero`,
  `NumericalAnalysis.expPhiAffineFlow_add`, `NumericalAnalysis.continuous_expPhiAffineFlow`,
  `NumericalAnalysis.hasDerivAt_expPhiAffineFlow`,
  `NumericalAnalysis.quadLinearEnergy_expPhiAffineFlow_sub`,
  `NumericalAnalysis.isSymm_exp_transpose_mul_symm_mul_exp_sub`,
  `NumericalAnalysis.exp_transpose_mul_symm_mul_exp_sub_eq_zero_of_skew`,
  `NumericalAnalysis.posSemidef_neg_exp_transpose_mul_symm_mul_exp_sub_of_isQuadNonpos`,
  `NumericalAnalysis.quadLinearEnergy_expPhiAffineFlow_eq_of_skew`,
  `NumericalAnalysis.quadLinearEnergy_expPhiAffineFlow_le_of_isQuadNonpos`.
- **Section 3**: `NumericalAnalysis.IsTwoPointDiscreteGradient`,
  `NumericalAnalysis.isTwoPointDiscreteGradient_def`,
  `NumericalAnalysis.isTwoPointDiscreteGradient_iff`,
  `NumericalAnalysis.IsTwoPointDiscreteGradient.secant`,
  `NumericalAnalysis.IsTwoPointDiscreteGradient.consistent`,
  `NumericalAnalysis.IsDiscreteGradient.isTwoPointDiscreteGradient`,
  `NumericalAnalysis.IsSymmetricTwoPointDiscreteGradient`,
  `NumericalAnalysis.isSymmetricTwoPointDiscreteGradient_def`,
  `NumericalAnalysis.isSymmetricTwoPointDiscreteGradient_iff`,
  `NumericalAnalysis.IsSymmetricTwoPointDiscreteGradient.toTwoPointDiscreteGradient`,
  `NumericalAnalysis.IsSymmetricTwoPointDiscreteGradient.swap`,
  `NumericalAnalysis.avfDiscreteGradient`, `NumericalAnalysis.avfDiscreteGradient_def`,
  `NumericalAnalysis.avfDiscreteGradient_self`, `NumericalAnalysis.avfDiscreteGradient_swap`,
  `NumericalAnalysis.avfDiscreteGradient_grad_eq_avgDiscreteGradient`,
  `NumericalAnalysis.isSymmetricTwoPointDiscreteGradient_avf`, `NumericalAnalysis.IsEAVFStep`,
  `NumericalAnalysis.isEAVFStep_def`, `NumericalAnalysis.isEAVFStep_iff`,
  `NumericalAnalysis.isEAVFStep_zero_iff`, `NumericalAnalysis.IsEAVFStep.energy_eq_of_skew`,
  `NumericalAnalysis.IsEAVFStep.energy_le_of_isQuadNonpos`,
  `NumericalAnalysis.isEAVFStep_neg_iff_of_swap`,
  `NumericalAnalysis.isEAVFStep_neg_iff_of_isSymmetricTwoPointDiscreteGradient`,
  `NumericalAnalysis.exists_isEAVFStep_conservation_fin_two`.

## References

* Lu Li, *A new symmetric linearly implicit exponential integrator preserving polynomial
  invariants or Lyapunov functions for conservative or dissipative systems*, arXiv:2104.12118
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory NormedSpace
open scoped InnerProductSpace Matrix Topology

open PaperLib

namespace NumericalAnalysis

/-! ### 1. Exponential-$\varphi_1$ Reflection and Constant-Forcing Duhamel Identities -/

section ExpPhiReflection
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Unconditional Banach-algebraic reflection identity: $\exp(a) \varphi_1(-a) = \varphi_1(a)$. -/
theorem exp_mul_phiSeries_one_neg (a : 𝔸) :
    NormedSpace.exp a * phiSeries 1 (-a) = phiSeries 1 a := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h1 := phiSeries_succ_eq_integral_sub 0 (-a)
  have h2 := phiSeries_succ_eq_integral 0 a
  simp only [Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul] at h1 h2
  have hint : IntervalIntegrable (fun θ : ℝ ↦ NormedSpace.exp (θ • (-a))) volume 0 1 :=
    Continuous.intervalIntegrable (differentiable_exp_smul_const ℝ (-a)).continuous 0 1
  let L : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 (NormedSpace.exp a)
  rw [h1, h2]
  change L (∫ θ in (0 : ℝ)..1, NormedSpace.exp (θ • (-a))) =
    ∫ θ in (0 : ℝ)..1, NormedSpace.exp ((1 - θ) • a)
  rw [← L.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change NormedSpace.exp a * NormedSpace.exp (θ • (-a)) = NormedSpace.exp ((1 - θ) • a)
  rw [← NormedSpace.exp_add_of_commute ((Commute.refl a).neg_right.smul_right θ),
    smul_neg, sub_smul, one_smul, sub_eq_add_neg]

/-- Unconditional Banach-algebraic right-reflection: $\varphi_1(-a) \exp(a) = \varphi_1(a)$. -/
theorem phiSeries_one_neg_mul_exp (a : 𝔸) :
    phiSeries 1 (-a) * NormedSpace.exp a = phiSeries 1 a := by
  rw [(commute_phiSeries 1 (Commute.refl a).neg_left).exp_right.eq, exp_mul_phiSeries_one_neg]

end ExpPhiReflection

section MatrixReflection
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Norm-instance-free matrix left-reflection identity: $\exp(M) \varphi_1(-M) = \varphi_1(M)$. -/
theorem matrix_exp_mul_phiSeries_one_neg (M : Matrix ι ι R) :
    NormedSpace.exp M * phiSeries 1 (-M) = phiSeries 1 M :=
  open scoped Matrix.Norms.Operator in exp_mul_phiSeries_one_neg M

/-- Norm-instance-free matrix right-reflection identity: $\varphi_1(-M) \exp(M) = \varphi_1(M)$. -/
theorem matrix_phiSeries_one_neg_mul_exp (M : Matrix ι ι R) :
    phiSeries 1 (-M) * NormedSpace.exp M = phiSeries 1 M :=
  open scoped Matrix.Norms.Operator in phiSeries_one_neg_mul_exp M

end MatrixReflection

section DuhamelConst
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant-forcing Duhamel step identity:
$\int_0^{\Delta t} \exp((\Delta t - s) L) v \, ds = \Delta t \, \varphi_1(\Delta t \, L) v$. -/
theorem duhamel_const_eq_phiSeries_one (L : Matrix ι ι ℝ) (dt : ℝ) (v : ι → ℝ) :
    ∫ s in (0 : ℝ)..dt, NormedSpace.exp ((dt - s) • L) *ᵥ v =
      dt • (phiSeries 1 (dt • L) *ᵥ v) := by
  simpa using duhamelMonomialIntegral_eq L 0 dt v

end DuhamelConst
end NumericalAnalysis

/-! ### 2. Dissipative Structure Matrices and Singular-Free Energy Balance -/

namespace Matrix
section QuadNonpos
variable {n : Type*} [Fintype n]

/-- A real square matrix `J` is *quadratically nonpositive* (dissipative as a structure matrix)
if $x^{\mathsf{T}} J x \le 0$ for all $x \in \mathbb{R}^n$, without requiring symmetry of `J`. -/
@[expose] def IsQuadNonpos (J : Matrix n n ℝ) : Prop := ∀ x : n → ℝ, dotProduct x (J *ᵥ x) ≤ 0

/-- Definitional formula for `Matrix.IsQuadNonpos`. -/
theorem isQuadNonpos_def (J : Matrix n n ℝ) :
    J.IsQuadNonpos = ∀ x : n → ℝ, dotProduct x (J *ᵥ x) ≤ 0 := by rfl

@[grind =] theorem isQuadNonpos_iff {J : Matrix n n ℝ} :
    J.IsQuadNonpos ↔ ∀ x : n → ℝ, dotProduct x (J *ᵥ x) ≤ 0 := Iff.rfl

/-- Skew-symmetric matrices have vanishing quadratic form $x^{\mathsf{T}} J x = 0$. -/
theorem dotProduct_mulVec_self_eq_zero_of_skewSymm {J : Matrix n n ℝ} (hJ : Jᵀ = -J) (x : n → ℝ) :
    dotProduct x (J *ᵥ x) = 0 := by
  have h1 : dotProduct x (J *ᵥ x) = -dotProduct x (J *ᵥ x) := calc
    dotProduct x (J *ᵥ x) = dotProduct (Jᵀ *ᵥ x) x := by rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = dotProduct ((-J) *ᵥ x) x := by rw [hJ]
    _ = -dotProduct x (J *ᵥ x) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Every skew-symmetric real matrix satisfies `Matrix.IsQuadNonpos`. -/
theorem IsQuadNonpos.of_skewSymm {J : Matrix n n ℝ} (hJ : Jᵀ = -J) : J.IsQuadNonpos :=
  fun x ↦ (dotProduct_mulVec_self_eq_zero_of_skewSymm hJ x).le

/-- If `-J` is positive semidefinite, then `J` satisfies `Matrix.IsQuadNonpos`. -/
theorem PosSemidef.isQuadNonpos_of_neg {J : Matrix n n ℝ} (hJ : (-J).PosSemidef) :
    J.IsQuadNonpos := fun x ↦ by
  have hnn : 0 ≤ dotProduct x ((-J) *ᵥ x) := by
    simpa only [star_trivial] using hJ.dotProduct_mulVec_nonneg x
  rw [neg_mulVec, dotProduct_neg] at hnn; linarith

/-- For a symmetric real matrix `J`, `J.IsQuadNonpos` is equivalent to `(-J).PosSemidef`. -/
theorem IsSymm.isQuadNonpos_iff_posSemidef_neg {J : Matrix n n ℝ} (hSymm : J.IsSymm) :
    J.IsQuadNonpos ↔ (-J).PosSemidef := by
  refine ⟨fun hJ ↦ PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_,
    PosSemidef.isQuadNonpos_of_neg⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, hSymm.eq]
  · simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg] using hJ x

/-- Characterization of `Matrix.IsQuadNonpos` via `(-(Jᵀ + J)).PosSemidef`. -/
theorem isQuadNonpos_iff_posSemidef_neg_transpose_add {J : Matrix n n ℝ} :
    J.IsQuadNonpos ↔ (-(Jᵀ + J)).PosSemidef := by
  have hquad : ∀ x : n → ℝ,
      dotProduct x ((-(Jᵀ + J)) *ᵥ x) = -(2 * dotProduct x (J *ᵥ x)) := fun x ↦ by
    have htr : dotProduct x (Jᵀ *ᵥ x) = dotProduct x (J *ᵥ x) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, htr]; ring
  refine ⟨fun hJ ↦ PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_, fun hPSD x ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_add,
      transpose_transpose, add_comm]
  · simp only [star_trivial, hquad]; linarith [hJ x]
  · have hnn : 0 ≤ dotProduct x ((-(Jᵀ + J)) *ᵥ x) := by
      simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg x
    rw [hquad] at hnn; linarith

/-- Concrete `Fin 2` non-symmetric dissipative structure matrix witness. -/
theorem exists_isQuadNonpos_not_isSymm_fin_two :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ, J.IsQuadNonpos ∧ ¬ J.IsSymm ∧ ¬ (-J).PosSemidef := by
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then -1 else if i = 0 then -1 else 1
  have hquad : J.IsQuadNonpos := fun x ↦ by
    have hexp : dotProduct x (J *ᵥ x) = -(x 0) ^ 2 - (x 1) ^ 2 := by
      simp only [J, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]
      norm_num; ring
    rw [hexp]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hnsym : ¬ J.IsSymm := fun hs ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hs.eq
    simp [J] at h01; norm_num at h01
  refine ⟨J, hquad, hnsym, fun hpsd ↦ hnsym ?_⟩
  have hherm : (-J)ᵀ = -J := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian
  rw [transpose_neg] at hherm; exact neg_inj.mp hherm

end QuadNonpos
end Matrix

namespace NumericalAnalysis

private lemma eq_zero_of_isSymm_of_dotProduct_mulVec_eq_zero {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (hquad : ∀ x : n → ℝ, dotProduct x (S *ᵥ x) = 0) :
    S = 0 := by
  classical
  have hbilin : ∀ x y : n → ℝ, dotProduct x (S *ᵥ y) = 0 := fun x y ↦ by
    have hsym : dotProduct y (S *ᵥ x) = dotProduct x (S *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]
    have hxy := hquad (x + y)
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hquad x, hquad y,
      hsym] at hxy; linarith
  ext i j
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
    hbilin (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

private lemma quad_exp_mulVec_sub {n : Type*} [Fintype n] (E M : Matrix n n ℝ) (y : n → ℝ) :
    dotProduct (E *ᵥ y) (M *ᵥ (E *ᵥ y)) - dotProduct y (M *ᵥ y) =
      dotProduct y ((Eᵀ * M * E - M) *ᵥ y) := by
  calc dotProduct (E *ᵥ y) (M *ᵥ (E *ᵥ y)) - dotProduct y (M *ᵥ y)
      = dotProduct y (Eᵀ *ᵥ (M *ᵥ (E *ᵥ y))) - dotProduct y (M *ᵥ y) := by
        rw [dotProduct_comm (E *ᵥ y), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_comm _ y]
    _ = dotProduct y ((Eᵀ * M * E - M) *ᵥ y) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]

section ExpPhiAffineFlow
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact affine-forced exponential-$\varphi_1$ flow solving $z'(t) = J(M z(t) + g)$ from
$z(0) = y$: $\Phi_{J, M, g}(t, y) = \exp(t J M) y + t \, \varphi_1(t J M) (J g)$. -/
@[expose] noncomputable def expPhiAffineFlow
    (J M : Matrix n n ℝ) (y g : n → ℝ) (t : ℝ) : n → ℝ :=
  NormedSpace.exp (t • (J * M)) *ᵥ y + t • (phiSeries 1 (t • (J * M)) *ᵥ (J *ᵥ g))

/-- Definitional formula for `expPhiAffineFlow`. -/
theorem expPhiAffineFlow_def (J M : Matrix n n ℝ) (y g : n → ℝ) (t : ℝ) :
    expPhiAffineFlow J M y g t =
      NormedSpace.exp (t • (J * M)) *ᵥ y + t • (phiSeries 1 (t • (J * M)) *ᵥ (J *ᵥ g)) := by rfl

@[simp, grind =] theorem expPhiAffineFlow_zero (J M : Matrix n n ℝ) (y g : n → ℝ) :
    expPhiAffineFlow J M y g 0 = y := by simp [expPhiAffineFlow_def]

private lemma continuous_exp_smul (L : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • L) := by
  open scoped Matrix.Norms.Operator in exact (differentiable_exp_smul_const ℝ L).continuous

private lemma exp_smul_mulVec_intervalIntegral (L : Matrix n n ℝ) (c a b : ℝ)
    {f : ℝ → n → ℝ} (hf : IntervalIntegrable f volume a b) :
    NormedSpace.exp (c • L) *ᵥ (∫ s in a..b, f s) =
      ∫ s in a..b, NormedSpace.exp (c • L) *ᵥ f s := by
  simpa only [Dynamics.mulVecCLM_apply] using
    ((Dynamics.mulVecCLM (NormedSpace.exp (c • L))).intervalIntegral_comp_comm hf).symm

private lemma exp_smul_add_mul_exp_smul (L : Matrix n n ℝ) (a b : ℝ) :
    NormedSpace.exp (a • L) * NormedSpace.exp (b • L) = NormedSpace.exp ((a + b) • L) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (a • L) (b • L)
    (((Commute.refl L).smul_left a).smul_right b)).symm

private lemma expPhiAffineFlow_eq_duhamel (J M : Matrix n n ℝ) (y g : n → ℝ) (t : ℝ) :
    expPhiAffineFlow J M y g t = NormedSpace.exp (t • (J * M)) *ᵥ y +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • (J * M)) *ᵥ (J *ᵥ g) := by
  rw [expPhiAffineFlow_def, duhamel_const_eq_phiSeries_one]

private lemma continuous_exp_neg_smul_mulVec (L : Matrix n n ℝ) (v : n → ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • L) *ᵥ v := by
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • L) := by
    simpa only [neg_smul, ← smul_neg] using continuous_exp_smul (-L)
  exact continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (hexp.matrix_elem i j).mul continuous_const

private lemma expPhiAffineFlow_eq_factor (J M : Matrix n n ℝ) (y g : n → ℝ) (t : ℝ) :
    expPhiAffineFlow J M y g t = NormedSpace.exp (t • (J * M)) *ᵥ
      (y + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • (J * M)) *ᵥ (J *ᵥ g)) := by
  have hf := (continuous_exp_neg_smul_mulVec (J * M) (J *ᵥ g)).intervalIntegrable (μ := volume) 0 t
  rw [expPhiAffineFlow_eq_duhamel, Matrix.mulVec_add, exp_smul_mulVec_intervalIntegral _ t 0 t hf]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  conv_rhs => rw [Matrix.mulVec_mulVec, exp_smul_add_mul_exp_smul, ← sub_eq_add_neg]

/-- Continuity of `expPhiAffineFlow J M y g` in time $t \in \mathbb{R}$. -/
theorem continuous_expPhiAffineFlow (J M : Matrix n n ℝ) (y g : n → ℝ) :
    Continuous (expPhiAffineFlow J M y g) := by
  rw [show expPhiAffineFlow J M y g = fun t ↦ NormedSpace.exp (t • (J * M)) *ᵥ
      (y + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • (J * M)) *ᵥ (J *ᵥ g)) from
    funext (expPhiAffineFlow_eq_factor J M y g)]
  have hf := continuous_exp_neg_smul_mulVec (J * M) (J *ᵥ g)
  have hint_cont : Continuous fun t : ℝ ↦
      y + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • (J * M)) *ᵥ (J *ᵥ g) :=
    continuous_const.add <| continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
        (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt).continuousAt
  exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_exp_smul (J * M)).matrix_elem i j).mul ((continuous_apply j).comp hint_cont)

/-- Group composition law of `expPhiAffineFlow`:
$\Phi_{J, M, g}(\tau_0 + \tau, y) = \Phi_{J, M, g}(\tau, \Phi_{J, M, g}(\tau_0, y))$. -/
theorem expPhiAffineFlow_add (J M : Matrix n n ℝ) (y g : n → ℝ) (τ₀ τ : ℝ) :
    expPhiAffineFlow J M y g (τ₀ + τ) =
      expPhiAffineFlow J M (expPhiAffineFlow J M y g τ₀) g τ := by
  let L := J * M
  let f : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • L) *ᵥ (J *ᵥ g)
  have hf : Continuous f := continuous_exp_neg_smul_mulVec L (J *ᵥ g)
  have hsplit : ∫ s in (0 : ℝ)..(τ₀ + τ), f s =
      (∫ s in (0 : ℝ)..τ₀, f s) + ∫ s in τ₀..(τ₀ + τ), f s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 τ₀) (hf.intervalIntegrable τ₀ (τ₀ + τ))).symm
  have hshift : ∫ s in τ₀..(τ₀ + τ), f s =
      NormedSpace.exp ((-τ₀) • L) *ᵥ ∫ u in (0 : ℝ)..τ, f u := by
    have hcomp := intervalIntegral.integral_comp_add_left f τ₀ (a := (0 : ℝ)) (b := τ)
    simp only [add_zero] at hcomp
    rw [← hcomp, exp_smul_mulVec_intervalIntegral L (-τ₀) 0 τ (hf.intervalIntegrable 0 τ)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f]; conv_rhs => rw [Matrix.mulVec_mulVec]
    rw [exp_smul_add_mul_exp_smul, show -τ₀ + -u = -(τ₀ + u) by ring]
  rw [expPhiAffineFlow_eq_factor, expPhiAffineFlow_eq_factor J M (expPhiAffineFlow J M y g τ₀) g τ,
    show τ₀ + τ = τ + τ₀ by ring, ← exp_smul_add_mul_exp_smul (J * M) τ τ₀]
  conv_lhs => rw [← Matrix.mulVec_mulVec]
  congr 1
  rw [show τ + τ₀ = τ₀ + τ by ring, hsplit, hshift, ← add_assoc, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, exp_smul_add_mul_exp_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, ← Matrix.mulVec_add,
    ← expPhiAffineFlow_eq_factor]

/-- Exact time derivative: $\frac{d}{dt}\Phi_{J, M, g}(t, y) = J(M \Phi_{J, M, g}(t, y) + g)$
for all $t \in \mathbb{R}$, without invertibility of `J` or `M`. -/
theorem hasDerivAt_expPhiAffineFlow (J M : Matrix n n ℝ) (y g : n → ℝ) (t : ℝ) :
    HasDerivAt (expPhiAffineFlow J M y g) (J *ᵥ (M *ᵥ expPhiAffineFlow J M y g t + g)) t := by
  have hsol : IsSemilinearMatrixODESolution (J * M) (fun _ _ ↦ J *ᵥ g)
      (expPhiAffineFlow J M y g) := by
    rw [isSemilinearMatrixODESolution_iff_duhamel (L := J * M) (N := fun _ _ ↦ J *ᵥ g)
      continuous_const]
    refine ⟨continuous_expPhiAffineFlow J M y g, fun τ₀ τ ↦ ?_⟩
    rw [expPhiAffineFlow_add, expPhiAffineFlow_eq_duhamel]
  simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_add] using hsol t

/-- Exact singular-free quadratic-linear energy balance along `expPhiAffineFlow`: for symmetric `M`,
arbitrary `J`, `y`, `g`, and `s : ℝ`,
$\bigl(\tfrac{1}{2} z(s)^{\mathsf{T}} M z(s) + g^{\mathsf{T}} z(s)\bigr) -
\bigl(\tfrac{1}{2} y^{\mathsf{T}} M y + g^{\mathsf{T}} y\bigr) =
\int_0^s (M z(t) + g)^{\mathsf{T}} J (M z(t) + g)\,dt$. -/
theorem quadLinearEnergy_expPhiAffineFlow_sub {M : Matrix n n ℝ} (hM : M.IsSymm)
    (J : Matrix n n ℝ) (y g : n → ℝ) (s : ℝ) :
    ((1 / 2 : ℝ) * dotProduct (expPhiAffineFlow J M y g s) (M *ᵥ expPhiAffineFlow J M y g s) +
        dotProduct g (expPhiAffineFlow J M y g s)) -
      ((1 / 2 : ℝ) * dotProduct y (M *ᵥ y) + dotProduct g y) =
      ∫ t in (0 : ℝ)..s,
        dotProduct (M *ᵥ expPhiAffineFlow J M y g t + g)
          (J *ᵥ (M *ᵥ expPhiAffineFlow J M y g t + g)) := by
  let z := expPhiAffineFlow J M y g
  let E : (n → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * dotProduct x (M *ᵥ x) + dotProduct g x
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun r ↦ E (z r)) (dotProduct (M *ᵥ z t + g) (J *ᵥ (M *ᵥ z t + g))) t :=
    fun t _ ↦ by
      have hquad := Dynamics.hasFDerivAt_quadraticForm hM.eq (z t)
      have hlin :
          HasFDerivAt (fun x : n → ℝ ↦ dotProduct g x) (Dynamics.dotProductCLM g) (z t) := by
        rw [show (fun x : n → ℝ ↦ dotProduct g x) = Dynamics.dotProductCLM g from
          funext fun x ↦ (Dynamics.dotProductCLM_apply g x).symm]
        exact (Dynamics.dotProductCLM g).hasFDerivAt
      have hE : HasFDerivAt E (Dynamics.dotProductCLM (M *ᵥ z t + g)) (z t) := by
        refine (hquad.fun_add hlin).congr_fderiv ?_
        ext v; simp only [add_apply, Dynamics.dotProductCLM_apply, add_dotProduct]
      exact Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM
        (gradH := fun x ↦ M *ᵥ x + g) (hasDerivAt_expPhiAffineFlow J M y g t) hE
  have hint : IntervalIntegrable
      (fun t ↦ dotProduct (M *ᵥ z t + g) (J *ᵥ (M *ᵥ z t + g))) volume 0 s := by
    have hm : Continuous fun t ↦ M *ᵥ z t + g := by
      rw [show (fun t ↦ M *ᵥ z t + g) = fun t ↦ Dynamics.mulVecCLM M (z t) + g from
        funext fun t ↦ by rw [Dynamics.mulVecCLM_apply]]
      exact ((Dynamics.mulVecCLM M).continuous.comp (continuous_expPhiAffineFlow J M y g)).add
        continuous_const
    have hJm : Continuous fun t ↦ J *ᵥ (M *ᵥ z t + g) := by
      rw [show (fun t ↦ J *ᵥ (M *ᵥ z t + g)) = fun t ↦ Dynamics.mulVecCLM J (M *ᵥ z t + g) from
        funext fun t ↦ (Dynamics.mulVecCLM_apply J _).symm]
      exact (Dynamics.mulVecCLM J).continuous.comp hm
    exact (continuousOn_univ.mp
      (Dynamics.continuousOn_dotProduct hm.continuousOn hJm.continuousOn)).intervalIntegrable 0 s
  simpa only [E, z, expPhiAffineFlow_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Symmetry of $\exp(s J M)^{\mathsf{T}} M \exp(s J M) - M$ whenever `M.IsSymm`. -/
theorem isSymm_exp_transpose_mul_symm_mul_exp_sub {M : Matrix n n ℝ} (hM : M.IsSymm)
    (J : Matrix n n ℝ) (s : ℝ) :
    ((NormedSpace.exp (s • (J * M)))ᵀ * M * NormedSpace.exp (s • (J * M)) - M).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

/-- Conservative exponential congruence identity: if `Jᵀ = -J` and `M.IsSymm`, then
$\exp(s J M)^{\mathsf{T}} M \exp(s J M) - M = 0$ for every $s \in \mathbb{R}$. -/
theorem exp_transpose_mul_symm_mul_exp_sub_eq_zero_of_skew {J M : Matrix n n ℝ} (hJ : Jᵀ = -J)
    (hM : M.IsSymm) (s : ℝ) :
    (NormedSpace.exp (s • (J * M)))ᵀ * M * NormedSpace.exp (s • (J * M)) - M = 0 := by
  refine eq_zero_of_isSymm_of_dotProduct_mulVec_eq_zero
    (isSymm_exp_transpose_mul_symm_mul_exp_sub hM J s) fun y ↦ ?_
  have hbal := quadLinearEnergy_expPhiAffineFlow_sub hM J y 0 s
  have h0 : ∀ t : ℝ, dotProduct (M *ᵥ expPhiAffineFlow J M y 0 t + 0)
      (J *ᵥ (M *ᵥ expPhiAffineFlow J M y 0 t + 0)) = 0 :=
    fun t ↦ Matrix.dotProduct_mulVec_self_eq_zero_of_skewSymm hJ _
  rw [intervalIntegral.integral_congr fun t _ ↦ h0 t, intervalIntegral.integral_zero] at hbal
  simp only [expPhiAffineFlow_def, Matrix.mulVec_zero, smul_zero, add_zero, zero_dotProduct] at hbal
  rw [← quad_exp_mulVec_sub (NormedSpace.exp (s • (J * M))) M y]; linarith

/-- Dissipative exponential congruence identity: if `J.IsQuadNonpos`, `M.IsSymm`, and $0 \le s$,
then $-\bigl(\exp(s J M)^{\mathsf{T}} M \exp(s J M) - M\bigr)$ is positive semidefinite. -/
theorem posSemidef_neg_exp_transpose_mul_symm_mul_exp_sub_of_isQuadNonpos {J M : Matrix n n ℝ}
    (hJ : J.IsQuadNonpos) (hM : M.IsSymm) {s : ℝ} (hs : 0 ≤ s) :
    (-((NormedSpace.exp (s • (J * M)))ᵀ * M * NormedSpace.exp (s • (J * M)) - M)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      (isSymm_exp_transpose_mul_symm_mul_exp_sub hM J s).eq]
  · have hbal := quadLinearEnergy_expPhiAffineFlow_sub hM J y 0 s
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..s,
        -dotProduct (M *ᵥ expPhiAffineFlow J M y 0 t + 0)
          (J *ᵥ (M *ᵥ expPhiAffineFlow J M y 0 t + 0)) :=
      intervalIntegral.integral_nonneg hs fun t _ ↦ neg_nonneg.mpr (hJ _)
    rw [intervalIntegral.integral_neg, neg_nonneg] at hnonneg
    simp only [expPhiAffineFlow_def, Matrix.mulVec_zero, smul_zero, add_zero,
      zero_dotProduct] at hbal hnonneg
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
      ← quad_exp_mulVec_sub (NormedSpace.exp (s • (J * M))) M y]
    linarith

/-- Quadratic-linear energy conservation along `expPhiAffineFlow` when `Jᵀ = -J` and `M.IsSymm`. -/
theorem quadLinearEnergy_expPhiAffineFlow_eq_of_skew {J M : Matrix n n ℝ} (hJ : Jᵀ = -J)
    (hM : M.IsSymm) (y g : n → ℝ) (s : ℝ) :
    (1 / 2 : ℝ) * (dotProduct (expPhiAffineFlow J M y g s) (M *ᵥ expPhiAffineFlow J M y g s) -
        dotProduct y (M *ᵥ y)) +
      dotProduct (expPhiAffineFlow J M y g s - y) g = 0 := by
  have hbal := quadLinearEnergy_expPhiAffineFlow_sub hM J y g s
  have h0 : ∀ t : ℝ, dotProduct (M *ᵥ expPhiAffineFlow J M y g t + g)
      (J *ᵥ (M *ᵥ expPhiAffineFlow J M y g t + g)) = 0 :=
    fun t ↦ Matrix.dotProduct_mulVec_self_eq_zero_of_skewSymm hJ _
  rw [intervalIntegral.integral_congr fun t _ ↦ h0 t, intervalIntegral.integral_zero] at hbal
  rw [sub_dotProduct, dotProduct_comm _ g, dotProduct_comm y g]; linarith

/-- Quadratic-linear energy dissipation along `expPhiAffineFlow` when `J.IsQuadNonpos`,
`M.IsSymm`, and $0 \le s$. -/
theorem quadLinearEnergy_expPhiAffineFlow_le_of_isQuadNonpos {J M : Matrix n n ℝ}
    (hJ : J.IsQuadNonpos) (hM : M.IsSymm) (y g : n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2 : ℝ) * (dotProduct (expPhiAffineFlow J M y g s) (M *ᵥ expPhiAffineFlow J M y g s) -
        dotProduct y (M *ᵥ y)) +
      dotProduct (expPhiAffineFlow J M y g s - y) g ≤ 0 := by
  have hbal := quadLinearEnergy_expPhiAffineFlow_sub hM J y g s
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..s,
      -dotProduct (M *ᵥ expPhiAffineFlow J M y g t + g)
        (J *ᵥ (M *ᵥ expPhiAffineFlow J M y g t + g)) :=
    intervalIntegral.integral_nonneg hs fun t _ ↦ neg_nonneg.mpr (hJ _)
  rw [intervalIntegral.integral_neg, neg_nonneg] at hnonneg
  rw [sub_dotProduct, dotProduct_comm _ g, dotProduct_comm y g]; linarith

end ExpPhiAffineFlow

/-! ### 3. Two-Point Discrete Gradients, Quispel–McLaren AVF, and EAVF -/

section TwoPointDiscreteGradient
variable {n : Type*} [Fintype n]

/-- Two-point discrete gradient predicate over an arbitrary finite index type `n`:
$(y - x)^{\mathsf{T}} \overline{\nabla} U(x, y) = U(y) - U(x)$ and
$\overline{\nabla} U(x, x) = \nabla U(x)$. -/
@[expose] def IsTwoPointDiscreteGradient (U : (n → ℝ) → ℝ) (gradU : (n → ℝ) → (n → ℝ))
    (dg : (n → ℝ) → (n → ℝ) → (n → ℝ)) : Prop :=
  PaperLib.NumericalAnalysis.IsHilbertTwoPointDiscreteGrad
    (fun u : EuclideanSpace ℝ n ↦ U u.ofLp)
    (fun u : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (gradU u.ofLp))
    (fun u v : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (dg u.ofLp v.ofLp))

private lemma inner_toLp_sub (a x y : n → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 y - WithLp.toLp 2 x⟫_ℝ = dotProduct (y - x) a := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

@[grind =] theorem isTwoPointDiscreteGradient_iff {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} :
    IsTwoPointDiscreteGradient U gradU dg ↔
      (∀ x y : n → ℝ, dotProduct (y - x) (dg x y) = U y - U x) ∧
        (∀ x : n → ℝ, dg x x = gradU x) := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun ⟨hsec, hcon⟩ ↦ ⟨fun u v ↦ ?_, fun u ↦ ?_⟩⟩
  · simpa only [inner_toLp_sub] using h.1 (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  · exact congrArg WithLp.ofLp (h.2 (WithLp.toLp 2 x))
  · have hi := inner_toLp_sub (dg u.ofLp v.ofLp) u.ofLp v.ofLp
    rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp] at hi
    rw [hi]
    exact hsec u.ofLp v.ofLp
  · exact congrArg (WithLp.toLp 2) (hcon u.ofLp)

/-- Definitional formula for `IsTwoPointDiscreteGradient`. -/
theorem isTwoPointDiscreteGradient_def (U : (n → ℝ) → ℝ) (gradU : (n → ℝ) → (n → ℝ))
    (dg : (n → ℝ) → (n → ℝ) → (n → ℝ)) : IsTwoPointDiscreteGradient U gradU dg =
      ((∀ x y : n → ℝ, dotProduct (y - x) (dg x y) = U y - U x) ∧
        (∀ x : n → ℝ, dg x x = gradU x)) :=
  propext isTwoPointDiscreteGradient_iff

/-- Secant identity $(y - x)^{\mathsf{T}} \overline{\nabla} U(x, y) = U(y) - U(x)$ for a
two-point discrete gradient. -/
theorem IsTwoPointDiscreteGradient.secant {U : (n → ℝ) → ℝ} {gradU : (n → ℝ) → (n → ℝ)}
    {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} (hdg : IsTwoPointDiscreteGradient U gradU dg)
    (x y : n → ℝ) : dotProduct (y - x) (dg x y) = U y - U x :=
  (isTwoPointDiscreteGradient_iff.mp hdg).1 x y

/-- Diagonal consistency $\overline{\nabla} U(x, x) = \nabla U(x)$ for a two-point discrete
gradient. -/
theorem IsTwoPointDiscreteGradient.consistent {U : (n → ℝ) → ℝ} {gradU : (n → ℝ) → (n → ℝ)}
    {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} (hdg : IsTwoPointDiscreteGradient U gradU dg)
    (x : n → ℝ) : dg x x = gradU x :=
  (isTwoPointDiscreteGradient_iff.mp hdg).2 x

/-- Bridge from `NumericalAnalysis.IsDiscreteGradient` on `Fin m → ℝ` to
`NumericalAnalysis.IsTwoPointDiscreteGradient`. -/
theorem IsDiscreteGradient.isTwoPointDiscreteGradient {m : ℕ} {H : (Fin m → ℝ) → ℝ}
    {dg : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ} (hdg : IsDiscreteGradient H dg) :
    IsTwoPointDiscreteGradient H (Dynamics.grad H) dg :=
  hdg.isHilbertTwoPointDiscreteGrad

/-- Symmetric two-point discrete gradient predicate: `IsTwoPointDiscreteGradient` plus swap
symmetry $\overline{\nabla} U(y, x) = \overline{\nabla} U(x, y)$. -/
@[expose] def IsSymmetricTwoPointDiscreteGradient (U : (n → ℝ) → ℝ) (gradU : (n → ℝ) → (n → ℝ))
    (dg : (n → ℝ) → (n → ℝ) → (n → ℝ)) : Prop :=
  PaperLib.NumericalAnalysis.IsSymmetricHilbertTwoPointDiscreteGrad
    (fun u : EuclideanSpace ℝ n ↦ U u.ofLp)
    (fun u : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (gradU u.ofLp))
    (fun u v : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (dg u.ofLp v.ofLp))

@[grind =] theorem isSymmetricTwoPointDiscreteGradient_iff {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} :
    IsSymmetricTwoPointDiscreteGradient U gradU dg ↔
      IsTwoPointDiscreteGradient U gradU dg ∧ ∀ x y : n → ℝ, dg y x = dg x y :=
  ⟨fun h ↦ ⟨h.1, fun x y ↦ congrArg WithLp.ofLp (h.2 (WithLp.toLp 2 x) (WithLp.toLp 2 y))⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun u v ↦ congrArg (WithLp.toLp 2) (h2 u.ofLp v.ofLp)⟩⟩

/-- Definitional formula for `IsSymmetricTwoPointDiscreteGradient`. -/
theorem isSymmetricTwoPointDiscreteGradient_def (U : (n → ℝ) → ℝ) (gradU : (n → ℝ) → (n → ℝ))
    (dg : (n → ℝ) → (n → ℝ) → (n → ℝ)) : IsSymmetricTwoPointDiscreteGradient U gradU dg =
      (IsTwoPointDiscreteGradient U gradU dg ∧ ∀ x y : n → ℝ, dg y x = dg x y) :=
  propext isSymmetricTwoPointDiscreteGradient_iff

/-- Underlying `IsTwoPointDiscreteGradient` witness of a symmetric two-point discrete gradient. -/
theorem IsSymmetricTwoPointDiscreteGradient.toTwoPointDiscreteGradient {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)}
    (hdg : IsSymmetricTwoPointDiscreteGradient U gradU dg) :
    IsTwoPointDiscreteGradient U gradU dg := hdg.1

/-- Swap symmetry $\overline{\nabla} U(y, x) = \overline{\nabla} U(x, y)$ for a symmetric
two-point discrete gradient. -/
theorem IsSymmetricTwoPointDiscreteGradient.swap {U : (n → ℝ) → ℝ} {gradU : (n → ℝ) → (n → ℝ)}
    {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} (hdg : IsSymmetricTwoPointDiscreteGradient U gradU dg)
    (x y : n → ℝ) : dg y x = dg x y :=
  (isSymmetricTwoPointDiscreteGradient_iff.mp hdg).2 x y

/-- Quispel–McLaren Average Vector Field (AVF) discrete gradient, factored onto
`PaperLib.NumericalAnalysis.avfChord`:
$\overline{\nabla}_{\mathrm{AVF}} U(x, y) = \int_0^1 \nabla U((1 - \xi) x + \xi y)\,d\xi$. -/
@[expose] noncomputable def avfDiscreteGradient (gradU : (n → ℝ) → (n → ℝ))
    (x y : n → ℝ) : n → ℝ :=
  PaperLib.NumericalAnalysis.avfChord gradU x y

/-- Definitional formula for `avfDiscreteGradient`. -/
theorem avfDiscreteGradient_def (gradU : (n → ℝ) → (n → ℝ)) (x y : n → ℝ) :
    avfDiscreteGradient gradU x y = ∫ ξ in (0 : ℝ)..1, gradU ((1 - ξ) • x + ξ • y) :=
  PaperLib.NumericalAnalysis.avfChord_apply gradU x y

@[simp, grind =] theorem avfDiscreteGradient_self (gradU : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    avfDiscreteGradient gradU x x = gradU x :=
  PaperLib.NumericalAnalysis.avfChord_self gradU x

/-- Symmetry of the Quispel–McLaren AVF discrete gradient under swapping endpoints. -/
theorem avfDiscreteGradient_swap (gradU : (n → ℝ) → (n → ℝ)) (x y : n → ℝ) :
    avfDiscreteGradient gradU y x = avfDiscreteGradient gradU x y :=
  PaperLib.NumericalAnalysis.avfChord_comm gradU x y

/-- Compatibility of `avfDiscreteGradient (Dynamics.grad H)` with `avgDiscreteGradient H` on
`Fin m → ℝ` whenever `Dynamics.grad H` is continuous. -/
theorem avfDiscreteGradient_grad_eq_avgDiscreteGradient {m : ℕ} {H : (Fin m → ℝ) → ℝ}
    (hcont : Continuous (Dynamics.grad H)) (x y : Fin m → ℝ) :
    avfDiscreteGradient (Dynamics.grad H) x y = avgDiscreteGradient H x y := by
  ext i
  have hint : IntervalIntegrable
      (fun ξ : ℝ ↦ Dynamics.grad H ((1 - ξ) • x + ξ • y)) volume 0 1 :=
    (hcont.comp (by fun_prop)).intervalIntegrable 0 1
  simpa only [avfDiscreteGradient, avgDiscreteGradient_apply, Dynamics.grad_apply] using
    PaperLib.NumericalAnalysis.avfChord_pi_apply hint i

/-- If `gradU` is continuous and `∀ x, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x`, then
`avfDiscreteGradient gradU` is a symmetric two-point discrete gradient for `(U, gradU)`. -/
theorem isSymmetricTwoPointDiscreteGradient_avf {U : (n → ℝ) → ℝ} {gradU : (n → ℝ) → (n → ℝ)}
    (hcont : Continuous gradU)
    (hU : ∀ x : n → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x) :
    IsSymmetricTwoPointDiscreteGradient U gradU (avfDiscreteGradient gradU) := by
  let e : EuclideanSpace ℝ n ≃L[ℝ] (n → ℝ) := EuclideanSpace.equiv n ℝ
  have hcontₑ : Continuous (fun u : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (gradU u.ofLp)) :=
    e.symm.continuous.comp (hcont.comp e.continuous)
  have hUₑ : ∀ u : EuclideanSpace ℝ n,
      HasFDerivAt (fun w : EuclideanSpace ℝ n ↦ U w.ofLp)
        (innerSL ℝ (WithLp.toLp 2 (gradU u.ofLp))) u := fun u ↦ by
    refine ((hU u.ofLp).comp u e.toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Dynamics.dotProductCLM_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hhilb :=
    PaperLib.NumericalAnalysis.isSymmetricHilbertTwoPointDiscreteGrad_avfChord_of_hasFDerivAt
      hcontₑ hUₑ
  refine ⟨⟨fun u v ↦ ?_, fun u ↦ ?_⟩, fun u v ↦ ?_⟩
  · have hcomp : WithLp.toLp 2 (PaperLib.NumericalAnalysis.avfChord gradU u.ofLp v.ofLp) =
        PaperLib.NumericalAnalysis.avfChord
          (fun w : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (gradU w.ofLp)) u v := by
      have hint : IntervalIntegrable
          (fun ξ : ℝ ↦ gradU ((1 - ξ) • u.ofLp + ξ • v.ofLp)) volume 0 1 :=
        (hcont.comp (by fun_prop)).intervalIntegrable 0 1
      have hcomm := (e.symm.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
      rw [PaperLib.NumericalAnalysis.avfChord_apply, PaperLib.NumericalAnalysis.avfChord_apply]
      simpa [e] using hcomm
    dsimp only [avfDiscreteGradient]
    rw [hcomp]
    exact hhilb.1.1 u v
  · exact congrArg (WithLp.toLp 2) (avfDiscreteGradient_self gradU u.ofLp)
  · exact congrArg (WithLp.toLp 2) (avfDiscreteGradient_swap gradU u.ofLp v.ofLp)

end TwoPointDiscreteGradient

section EAVF
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One-step Exponential Average Vector Field (EAVF) predicate:
$y_1 = \exp(h J M) y_0 + h \, \varphi_1(h J M) (J \, \overline{\nabla} U(y_0, y_1))$. -/
@[expose] def IsEAVFStep (J M : Matrix n n ℝ) (dg : (n → ℝ) → (n → ℝ) → (n → ℝ)) (h : ℝ)
    (y₀ y₁ : n → ℝ) : Prop :=
  y₁ = expPhiAffineFlow J M y₀ (dg y₀ y₁) h

/-- Definitional formula for `IsEAVFStep`. -/
theorem isEAVFStep_def (J M : Matrix n n ℝ) (dg : (n → ℝ) → (n → ℝ) → (n → ℝ)) (h : ℝ)
    (y₀ y₁ : n → ℝ) : IsEAVFStep J M dg h y₀ y₁ = (y₁ = expPhiAffineFlow J M y₀ (dg y₀ y₁) h) :=
  by rfl

@[simp, grind =] theorem isEAVFStep_iff {J M : Matrix n n ℝ}
    {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ : n → ℝ} :
    IsEAVFStep J M dg h y₀ y₁ ↔ y₁ = expPhiAffineFlow J M y₀ (dg y₀ y₁) h := Iff.rfl

/-- At step size $h = 0$, `IsEAVFStep` reduces to $y_1 = y_0$. -/
theorem isEAVFStep_zero_iff {J M : Matrix n n ℝ}
    {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} {y₀ y₁ : n → ℝ} :
    IsEAVFStep J M dg 0 y₀ y₁ ↔ y₁ = y₀ := by simp

/-- Exact energy conservation for `IsEAVFStep` when `Jᵀ = -J`, `M.IsSymm`, and `dg` is a
two-point discrete gradient for `(U, gradU)`. -/
theorem IsEAVFStep.energy_eq_of_skew {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ : n → ℝ}
    (hstep : IsEAVFStep J M dg h y₀ y₁) (hJ : Jᵀ = -J) (hM : M.IsSymm)
    (hdg : IsTwoPointDiscreteGradient U gradU dg) :
    (1 / 2 : ℝ) * dotProduct y₁ (M *ᵥ y₁) + U y₁ =
      (1 / 2 : ℝ) * dotProduct y₀ (M *ᵥ y₀) + U y₀ := by
  rw [isEAVFStep_iff] at hstep
  have hbal := quadLinearEnergy_expPhiAffineFlow_eq_of_skew hJ hM y₀ (dg y₀ y₁) h
  rw [← hstep, hdg.secant y₀ y₁] at hbal; linarith

/-- Exact energy dissipation for `IsEAVFStep` when `J.IsQuadNonpos`, `M.IsSymm`, $0 \le h$, and
`dg` is a two-point discrete gradient for `(U, gradU)`. -/
theorem IsEAVFStep.energy_le_of_isQuadNonpos {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ : n → ℝ}
    (hstep : IsEAVFStep J M dg h y₀ y₁) (hJ : J.IsQuadNonpos) (hM : M.IsSymm) (hh : 0 ≤ h)
    (hdg : IsTwoPointDiscreteGradient U gradU dg) :
    (1 / 2 : ℝ) * dotProduct y₁ (M *ᵥ y₁) + U y₁ ≤
      (1 / 2 : ℝ) * dotProduct y₀ (M *ᵥ y₀) + U y₀ := by
  rw [isEAVFStep_iff] at hstep
  have hbal := quadLinearEnergy_expPhiAffineFlow_le_of_isQuadNonpos hJ hM y₀ (dg y₀ y₁) hh
  rw [← hstep, hdg.secant y₀ y₁] at hbal; linarith

private lemma isEAVFStep_rev_of_swap {J M : Matrix n n ℝ} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)}
    {h : ℝ} {y₀ y₁ : n → ℝ} (hswap : dg y₁ y₀ = dg y₀ y₁) (hstep : IsEAVFStep J M dg h y₀ y₁) :
    IsEAVFStep J M dg (-h) y₁ y₀ := by
  rw [isEAVFStep_iff, expPhiAffineFlow_def] at hstep ⊢
  let L := J * M
  have hmul := congrArg (fun w : n → ℝ ↦ NormedSpace.exp ((-h) • L) *ᵥ w) hstep
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, exp_smul_add_mul_exp_smul, neg_add_cancel,
    zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec] at hmul
  have hrefl : NormedSpace.exp ((-h) • L) * phiSeries 1 (h • L) = phiSeries 1 ((-h) • L) := by
    rw [show h • L = -((-h) • L) by rw [neg_smul, neg_neg]]
    exact matrix_exp_mul_phiSeries_one_neg ((-h) • L)
  rw [hrefl] at hmul; rw [hswap]; ext i; have hi := congrFun hmul i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

/-- Unconditional time-reversal symmetry of `IsEAVFStep` whenever `dg y₁ y₀ = dg y₀ y₁`. -/
theorem isEAVFStep_neg_iff_of_swap {J M : Matrix n n ℝ} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)}
    {h : ℝ} {y₀ y₁ : n → ℝ} (hswap : dg y₁ y₀ = dg y₀ y₁) :
    IsEAVFStep J M dg h y₀ y₁ ↔ IsEAVFStep J M dg (-h) y₁ y₀ :=
  ⟨isEAVFStep_rev_of_swap hswap, fun hs ↦ by
    simpa only [neg_neg] using isEAVFStep_rev_of_swap hswap.symm hs⟩

/-- Time-reversal symmetry of `IsEAVFStep` for any symmetric two-point discrete gradient `dg`. -/
theorem isEAVFStep_neg_iff_of_isSymmetricTwoPointDiscreteGradient {J M : Matrix n n ℝ}
    {U : (n → ℝ) → ℝ} {gradU : (n → ℝ) → (n → ℝ)} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)}
    (hdg : IsSymmetricTwoPointDiscreteGradient U gradU dg) (h : ℝ) (y₀ y₁ : n → ℝ) :
    IsEAVFStep J M dg h y₀ y₁ ↔ IsEAVFStep J M dg (-h) y₁ y₀ :=
  isEAVFStep_neg_iff_of_swap (hdg.swap y₀ y₁)

/-- Concrete `Fin 2` non-vacuity witness for AVF and EAVF conservation and time-reversal. -/
theorem exists_isEAVFStep_conservation_fin_two :
    ∃ (J M : Matrix (Fin 2) (Fin 2) ℝ) (U : (Fin 2 → ℝ) → ℝ) (gradU : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (y₀ : Fin 2 → ℝ),
      Jᵀ = -J ∧ M.IsSymm ∧ J ≠ 0 ∧
      IsSymmetricTwoPointDiscreteGradient U gradU (avfDiscreteGradient gradU) ∧
      ∀ h : ℝ, let y₁ := expPhiAffineFlow J M y₀ (avfDiscreteGradient gradU y₀ y₀) h
        IsEAVFStep J M (avfDiscreteGradient gradU) h y₀ y₁ ∧
        IsEAVFStep J M (avfDiscreteGradient gradU) (-h) y₁ y₀ ∧
        (1 / 2 : ℝ) * dotProduct y₁ (M *ᵥ y₁) + U y₁ =
          (1 / 2 : ℝ) * dotProduct y₀ (M *ᵥ y₀) + U y₀ := by
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let c : Fin 2 → ℝ := ![1, 0]
  let U : (Fin 2 → ℝ) → ℝ := fun x ↦ dotProduct c x
  let gradU : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ c
  let y₀ : Fin 2 → ℝ := ![1, 0]
  have hJ : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJne : J ≠ 0 := fun h0 ↦ by
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) h0; simp [J] at h01
  have hU : ∀ x : Fin 2 → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x := fun x ↦ by
    rw [show U = Dynamics.dotProductCLM c from
      funext fun z ↦ (Dynamics.dotProductCLM_apply c z).symm]
    exact (Dynamics.dotProductCLM c).hasFDerivAt
  have hdg := isSymmetricTwoPointDiscreteGradient_avf (U := U) continuous_const hU
  refine ⟨J, M, U, gradU, y₀, hJ, Matrix.transpose_one, hJne, hdg, fun h ↦ ?_⟩
  have hconst_avf : ∀ x y : Fin 2 → ℝ, avfDiscreteGradient gradU x y = c := fun x y ↦ by
    rw [avfDiscreteGradient_def]; simp [gradU]
  let y₁ := expPhiAffineFlow J M y₀ (avfDiscreteGradient gradU y₀ y₀) h
  have hstep : IsEAVFStep J M (avfDiscreteGradient gradU) h y₀ y₁ := by
    rw [isEAVFStep_iff]; dsimp only [y₁]; rw [hconst_avf y₀ y₀, hconst_avf y₀ _]
  exact ⟨hstep,
    (isEAVFStep_neg_iff_of_isSymmetricTwoPointDiscreteGradient hdg h y₀ y₁).mp hstep,
    hstep.energy_eq_of_skew hJ Matrix.transpose_one hdg.toTwoPointDiscreteGradient⟩

end EAVF

end NumericalAnalysis
