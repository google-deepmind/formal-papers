module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SpectralFunction
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.Exponential.Log

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Quantum Density Matrices, Trace-Exponential Convexity, and the Gibbs Variational Principle

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the convex geometry and isometric invariance of density matrices and von Neumann entropy,
the spectral log-sum-exp sandwich, strict Loewner monotonicity, Fréchet derivative, and strict
convexity of the trace-exponential functional `X ↦ RCLike.re (NormedSpace.exp X).trace`,
density-matrix relative entropy positivity and equality, and the normalized Gibbs variational
principle together with the unnormalized entropy Legendre transform.

## Main declarations

- `Matrix.IsDensityMatrix`, `Matrix.convex_setOf_isDensityMatrix`,
  `Matrix.posDef_inv_card_smul_one`, `Matrix.isDensityMatrix_inv_card_smul_one`,
  `Matrix.vonNeumannEntropy_inv_card_smul_one`.
- `Matrix.trace_conj_of_conjTranspose_mul_self`,
  `Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self`,
  `Matrix.posSemidef_conj_iff_of_conjTranspose_mul_self`,
  `Matrix.cfc_conj_of_conjTranspose_mul_self`,
  `Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self`,
  `Matrix.isDensityMatrix_submatrix_equiv`, `Matrix.vonNeumannEntropy_submatrix_equiv`.
- `Matrix.PosSemidef.re_trace_eq_zero_iff`, `Matrix.PosSemidef.re_trace_pos_of_ne_zero`,
  `Matrix.IsHermitian.cfc_exp`, `Matrix.IsHermitian.trace_exp_eq_ofReal_re`,
  `Matrix.IsHermitian.re_trace_exp_eq_sum_exp_eigenvalues`, `Matrix.IsHermitian.re_trace_exp_pos`,
  `Matrix.IsHermitian.eigenvalues_le_log_re_trace_exp`,
  `Matrix.IsHermitian.maxEigenvalue_le_log_re_trace_exp`,
  `Matrix.IsHermitian.log_re_trace_exp_le_maxEigenvalue_add_log_card`,
  `Matrix.IsHermitian.re_trace_exp_strictMono`,
  `Matrix.reTraceExpFun`, `Matrix.reTraceExpGradCLM`, `Matrix.hasFDerivAt_reTraceExpFun`,
  `Matrix.strictConvexOn_reTraceExpFun`.
- `Matrix.IsDensityMatrix.relativeEntropy_nonneg`,
  `Matrix.IsDensityMatrix.relativeEntropy_eq_zero_iff`.
- `Matrix.gibbsDensity`, `Matrix.gibbsFreeEnergy`, `Matrix.IsHermitian.cfc_log_gibbsDensity`,
  `Matrix.IsHermitian.gibbsState_apply_eq_trace_gibbsDensity_mul`,
  `Matrix.IsHermitian.relativeEntropy_gibbsDensity`, `Matrix.IsHermitian.gibbsFreeEnergy_le`,
  `Matrix.IsHermitian.gibbsFreeEnergy_eq_iff`, `Matrix.entropyLegendre`,
  `Matrix.IsHermitian.le_entropyLegendre`, `Matrix.IsHermitian.eq_entropyLegendre_iff`.
- `Matrix.exists_pauliX_gibbsDensity_strict_freeEnergy`,
  `Matrix.exists_isHermitian_trace_one_not_isDensityMatrix`.

## References

* Junhyung Lyle Kim, George Kollias, Amir Kalev, Ken X. Wei, Anastasios Kyrillidis, *Fast
  quantum state reconstruction via accelerated non-convex programming*, arXiv:2104.07006 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder ContDiff InnerProductSpace Matrix

namespace Matrix

/-! ### Section 1: Quantum Density Matrices, Convexity, and the Maximally Mixed State -/

section DensityMatrixBasic

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- A matrix `ρ` is a *density matrix* (quantum state) if it is positive semidefinite and has unit
trace. -/
def IsDensityMatrix (ρ : Matrix m m 𝕜) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

theorem isDensityMatrix_def (ρ : Matrix m m 𝕜) :
    ρ.IsDensityMatrix = (ρ.PosSemidef ∧ ρ.trace = 1) := by rfl

theorem isDensityMatrix_iff {ρ : Matrix m m 𝕜} :
    ρ.IsDensityMatrix ↔ ρ.PosSemidef ∧ ρ.trace = 1 := by rfl

theorem IsDensityMatrix.posSemidef {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.PosSemidef := hρ.1

theorem IsDensityMatrix.isHermitian {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.IsHermitian := hρ.1.isHermitian

theorem IsDensityMatrix.trace {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.trace = 1 := hρ.2

theorem IsDensityMatrix.re_trace {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    RCLike.re ρ.trace = 1 := by rw [hρ.trace, RCLike.one_re]

/-- The index type of a density matrix is nonempty (`trace = 1 ≠ 0`). -/
theorem IsDensityMatrix.nonempty {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) : Nonempty m := by
  by_contra h; rw [not_nonempty_iff] at h; have htr := hρ.trace; simp [Matrix.trace] at htr

/-- The set of `m × m` density matrices over `𝕜` is convex over `ℝ`. -/
theorem convex_setOf_isDensityMatrix : Convex ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  refine ⟨(hρ₁.posSemidef.smul ha).add (hρ₂.posSemidef.smul hb), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hρ₁.trace, hρ₂.trace, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul, mul_one, mul_one, ← RCLike.ofReal_add, hab, RCLike.ofReal_one]

variable [DecidableEq m]

/-- The von Neumann entropy of a density matrix is nonnegative. -/
theorem IsDensityMatrix.vonNeumannEntropy_nonneg {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    0 ≤ ρ.vonNeumannEntropy := hρ.posSemidef.vonNeumannEntropy_nonneg hρ.re_trace.le

/-- The von Neumann entropy of a density matrix is bounded above by `log (card m)`. -/
theorem IsDensityMatrix.vonNeumannEntropy_le_log_card {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤ Real.log (Fintype.card m) :=
  hρ.posSemidef.vonNeumannEntropy_le_log_card hρ.trace

/-- On a nonempty index type `m`, the maximally mixed state `(card m)⁻¹ • 1` is positive
definite. -/
theorem posDef_inv_card_smul_one [Nonempty m] :
    ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)).PosDef :=
  PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- On a nonempty index type `m`, the maximally mixed state `(card m)⁻¹ • 1` is a density
matrix. -/
theorem isDensityMatrix_inv_card_smul_one [Nonempty m] :
    ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)).IsDensityMatrix := by
  have hcard : (Fintype.card m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨posDef_inv_card_smul_one.posSemidef, ?_⟩
  rw [trace_smul, trace_one, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast,
    inv_mul_cancel₀ hcard]

/-- The maximally mixed state `(card m)⁻¹ • 1` achieves the maximal von Neumann entropy
`log (card m)`. -/
@[simp, grind =]
theorem vonNeumannEntropy_inv_card_smul_one [Nonempty m] :
    ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)).vonNeumannEntropy =
      Real.log (Fintype.card m) := by
  have hcard : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [vonNeumannEntropy_def, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one, trace_smul, trace_one, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, RCLike.natCast_re, Real.negMulLog, Real.log_inv]
  field_simp [hcard]

end DensityMatrixBasic

/-! ### Section 2: Isometric Compression and Embedding Invariance -/

section IsometryInvariance

section ConjBasic

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]

/-- Conjugating any square matrix by an isometry `W` (`Wᴴ * W = 1`) preserves the trace. -/
theorem trace_conj_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    (X : Matrix m m 𝕜) : (W * X * Wᴴ).trace = X.trace := by
  rw [trace_mul_cycle, hW, one_mul]

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves and reflects Hermiticity. -/
theorem isHermitian_conj_iff_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    {ρ : Matrix m m 𝕜} : (W * ρ * Wᴴ).IsHermitian ↔ ρ.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, h.eq,
      Matrix.mul_assoc]⟩
  have h1 : Wᴴ * (W * ρ * Wᴴ)ᴴ * W = Wᴴ * (W * ρ * Wᴴ) * W := by rw [h.eq]
  have hlhs : Wᴴ * (W * ρ * Wᴴ)ᴴ * W = ρᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Wᴴ * (W * (ρᴴ * Wᴴ)) * W = (Wᴴ * W) * ρᴴ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = ρᴴ := by rw [hW, one_mul, mul_one]
  have hrhs : Wᴴ * (W * ρ * Wᴴ) * W = ρ := by
    calc Wᴴ * (W * ρ * Wᴴ) * W = (Wᴴ * W) * ρ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hW, one_mul, mul_one]
  rwa [hlhs, hrhs] at h1

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves and reflects positive
semidefiniteness. -/
theorem posSemidef_conj_iff_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    {ρ : Matrix m m 𝕜} : (W * ρ * Wᴴ).PosSemidef ↔ ρ.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_mul_conjTranspose_same W⟩
  have hback : Wᴴ * (W * ρ * Wᴴ) * W = ρ := by
    calc Wᴴ * (W * ρ * Wᴴ) * W = (Wᴴ * W) * ρ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hW, one_mul, mul_one]
  simpa only [hback] using h.conjTranspose_mul_mul_same W

/-- Conjugating a density matrix by an isometry `W` (`Wᴴ * W = 1`) yields a density matrix. -/
theorem IsDensityMatrix.conj_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) : (W * ρ * Wᴴ).IsDensityMatrix :=
  ⟨hρ.posSemidef.mul_mul_conjTranspose_same W,
    (trace_conj_of_conjTranspose_mul_self hW ρ).trans hρ.trace⟩

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves and reflects density-matrix
membership. -/
theorem isDensityMatrix_conj_iff_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    {ρ : Matrix m m 𝕜} : (W * ρ * Wᴴ).IsDensityMatrix ↔ ρ.IsDensityMatrix := by
  rw [isDensityMatrix_iff, isDensityMatrix_iff, posSemidef_conj_iff_of_conjTranspose_mul_self hW,
    trace_conj_of_conjTranspose_mul_self hW]

end ConjBasic

section ConjCFC

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- For any function `f : ℝ → ℝ` with `f 0 = 0`, the Hermitian functional calculus commutes with
isometric conjugation `ρ ↦ W * ρ * Wᴴ` (`Wᴴ * W = 1`) for every matrix `ρ`. -/
theorem cfc_conj_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (ρ : Matrix m m 𝕜) :
    cfc f (W * ρ * Wᴴ) = W * cfc f ρ * Wᴴ := by
  by_cases hρ : ρ.IsHermitian
  · set B : Matrix n n 𝕜 := W * ρ * Wᴴ
    have hB : B.IsHermitian := (isHermitian_conj_iff_of_conjTranspose_mul_self hW).mpr hρ
    have hBW : B * W = W * ρ := by
      dsimp only [B]; rw [Matrix.mul_assoc, Matrix.mul_assoc, hW, mul_one]
    have hcfcW : cfc f B * W = W * cfc f ρ := hB.cfc_mul_eq_mul_cfc hρ hBW f
    set Q : Matrix n n 𝕜 := 1 - W * Wᴴ
    have hBQ : B * Q = Q * (0 : Matrix n n 𝕜) := by
      dsimp only [B, Q]
      rw [mul_zero, mul_sub, mul_one, Matrix.mul_assoc (W * ρ) Wᴴ (W * Wᴴ),
        ← Matrix.mul_assoc Wᴴ W Wᴴ, hW, Matrix.one_mul, sub_self]
    have hcfcQ : cfc f B * Q = 0 := by
      have h0 := hB.cfc_mul_eq_mul_cfc isHermitian_zero hBQ f
      rw [cfc_apply_zero (R := ℝ), Algebra.algebraMap_eq_smul_one, hf0, zero_smul, mul_zero] at h0
      exact h0
    have hproj : cfc f B = cfc f B * (W * Wᴴ) := by
      simpa only [Q, mul_sub, mul_one, sub_eq_zero] using hcfcQ
    rw [hproj, ← Matrix.mul_assoc, hcfcW]
  · have hB : ¬(W * ρ * Wᴴ).IsHermitian :=
      mt (isHermitian_conj_iff_of_conjTranspose_mul_self hW).mp hρ
    rw [cfc_apply_of_not_predicate (R := ℝ) _ (mt isHermitian_iff_isSelfAdjoint.mpr hB),
      cfc_apply_of_not_predicate (R := ℝ) _ (mt isHermitian_iff_isSelfAdjoint.mpr hρ)]
    simp

/-- The von Neumann entropy is invariant under isometric conjugation `ρ ↦ W * ρ * Wᴴ`
(`Wᴴ * W = 1`) for every matrix `ρ`. -/
theorem vonNeumannEntropy_conj_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    (ρ : Matrix m m 𝕜) : (W * ρ * Wᴴ).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [vonNeumannEntropy_def, vonNeumannEntropy_def,
    cfc_conj_of_conjTranspose_mul_self hW Real.negMulLog_zero ρ,
    trace_conj_of_conjTranspose_mul_self hW]

end ConjCFC

section SubmatrixEquiv

private lemma submatrix_equiv_eq_conj {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (ρ : Matrix m m 𝕜) :
    ρ.submatrix e e =
      let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id; W * ρ * Wᴴ := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

private lemma conjTranspose_mul_self_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [DecidableEq m]
    [Fintype n] (e : n ≃ m) :
    let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id; Wᴴ * W = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [Fintype.sum_eq_single (e.symm i)]
  · simp
  · intro k hk
    have hki : e k ≠ i := fun h ↦ hk (e.injective (by simpa using h))
    simp [hki]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves and reflects
density-matrix membership. -/
@[simp, grind =]
theorem isDensityMatrix_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (e : n ≃ m) {ρ : Matrix m m 𝕜} :
    (ρ.submatrix e e).IsDensityMatrix ↔ ρ.IsDensityMatrix := by
  classical
  rw [submatrix_equiv_eq_conj e ρ]
  exact isDensityMatrix_conj_iff_of_conjTranspose_mul_self
    (conjTranspose_mul_self_submatrix_equiv e)

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves the von Neumann
entropy. -/
@[simp, grind =]
theorem vonNeumannEntropy_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (ρ : Matrix m m 𝕜) :
    (ρ.submatrix e e).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [submatrix_equiv_eq_conj e ρ]
  exact vonNeumannEntropy_conj_of_conjTranspose_mul_self
    (conjTranspose_mul_self_submatrix_equiv e) ρ

end SubmatrixEquiv

end IsometryInvariance

/-! ### Section 3: Trace-Exponential Bounds, Monotonicity, and Strict Convexity -/

section TraceExp

/-- A positive semidefinite matrix has zero real trace if and only if it is the zero matrix. -/
theorem PosSemidef.re_trace_eq_zero_iff {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) : RCLike.re A.trace = 0 ↔ A = 0 := by
  classical
  refine ⟨fun htr ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum : ∑ i, hA.1.eigenvalues i = 0 := by
    simpa [hA.1.trace_eq_sum_eigenvalues] using htr
  have heig : hA.1.eigenvalues = 0 := funext fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hA.eigenvalues_nonneg j).mp hsum i
      (Finset.mem_univ i)
  exact hA.1.eigenvalues_eq_zero_iff.mp heig

/-- A nonzero positive semidefinite matrix has strictly positive real trace. -/
theorem PosSemidef.re_trace_pos_of_ne_zero {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) (hne : A ≠ 0) : 0 < RCLike.re A.trace := by
  classical
  have hnn : 0 ≤ RCLike.re A.trace := by
    rw [hA.1.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hA.eigenvalues_nonneg i
  exact lt_of_le_of_ne hnn (Ne.symm (mt hA.re_trace_eq_zero_iff.mp hne))

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- For a Hermitian matrix `A`, the continuous functional calculus of `Real.exp` agrees with the
normed-space matrix exponential `NormedSpace.exp A`. -/
theorem IsHermitian.cfc_exp {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

/-- The trace of `exp A` for a Hermitian matrix `A` equals the sum of `exp (λᵢ(A))` in `ℝ`. -/
theorem IsHermitian.re_trace_exp_eq_sum_exp_eigenvalues {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    RCLike.re (NormedSpace.exp A).trace = ∑ i, Real.exp (hA.eigenvalues i) := by
  rw [← hA.cfc_exp, hA.trace_cfc, map_sum]; simp only [RCLike.ofReal_re]

/-- For a Hermitian matrix `A`, the trace of `exp A` lies in `ℝ` (`((re Tr (exp A) : ℝ) : 𝕜)`). -/
theorem IsHermitian.trace_exp_eq_ofReal_re {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    (NormedSpace.exp A).trace = ((RCLike.re (NormedSpace.exp A).trace : ℝ) : 𝕜) := by
  rw [hA.re_trace_exp_eq_sum_exp_eigenvalues, ← hA.cfc_exp, hA.trace_cfc, RCLike.ofReal_sum]

/-- On a nonempty index type `m`, `RCLike.re (exp A).trace` is strictly positive for any Hermitian
matrix `A`. -/
theorem IsHermitian.re_trace_exp_pos [Nonempty m] {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    0 < RCLike.re (NormedSpace.exp A).trace := by
  rw [hA.re_trace_exp_eq_sum_exp_eigenvalues]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos (hA.eigenvalues i)) Finset.univ_nonempty

/-- Every eigenvalue `λᵢ(A)` of a Hermitian matrix `A` is bounded above by
`log (RCLike.re (exp A).trace)`. -/
theorem IsHermitian.eigenvalues_le_log_re_trace_exp {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (i : m) : hA.eigenvalues i ≤ Real.log (RCLike.re (NormedSpace.exp A).trace) := by
  have : Nonempty m := ⟨i⟩
  rw [← Real.exp_le_exp, Real.exp_log hA.re_trace_exp_pos, hA.re_trace_exp_eq_sum_exp_eigenvalues]
  exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (hA.eigenvalues j)).le) (Finset.mem_univ i)

/-- Lower log-sum-exp spectral bound: `maxEigenvalue ≤ log (RCLike.re (exp A).trace)`. -/
theorem IsHermitian.maxEigenvalue_le_log_re_trace_exp [Nonempty m] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) :
    hA.maxEigenvalue ≤ Real.log (RCLike.re (NormedSpace.exp A).trace) := by
  obtain ⟨i, hi⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact hi ▸ hA.eigenvalues_le_log_re_trace_exp i

/-- Upper log-sum-exp spectral bound:
`log (RCLike.re (exp A).trace) ≤ maxEigenvalue + log (card m)`. -/
theorem IsHermitian.log_re_trace_exp_le_maxEigenvalue_add_log_card [Nonempty m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    Real.log (RCLike.re (NormedSpace.exp A).trace) ≤
      hA.maxEigenvalue + Real.log (Fintype.card m) := by
  have hcard : 0 < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : RCLike.re (NormedSpace.exp A).trace ≤
      (Fintype.card m : ℝ) * Real.exp hA.maxEigenvalue := by
    rw [hA.re_trace_exp_eq_sum_exp_eigenvalues]
    exact (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦
      Real.exp_le_exp.mpr (hA.eigenvalues_le_maxEigenvalue i)).trans_eq (by simp)
  exact (Real.log_le_log hA.re_trace_exp_pos hsum).trans_eq <| by
    rw [Real.log_mul hcard.ne' (Real.exp_ne_zero _), Real.log_exp, add_comm]

/-- The real trace-exponential functional `X ↦ RCLike.re (exp X).trace` on the real vector space of
self-adjoint `m × m` matrices. -/
def reTraceExpFun (X : selfAdjoint (Matrix m m 𝕜)) : ℝ :=
  RCLike.re (NormedSpace.exp (X : Matrix m m 𝕜)).trace

theorem reTraceExpFun_def (X : selfAdjoint (Matrix m m 𝕜)) :
    reTraceExpFun X = RCLike.re (NormedSpace.exp (X : Matrix m m 𝕜)).trace := by rfl

@[simp, grind =] theorem reTraceExpFun_apply (X : selfAdjoint (Matrix m m 𝕜)) :
    reTraceExpFun X = RCLike.re (NormedSpace.exp (X : Matrix m m 𝕜)).trace := by rfl

/-- The Fréchet derivative `H ↦ RCLike.re (exp X * H).trace` of `Matrix.reTraceExpFun` at `X`. -/
def reTraceExpGradCLM (X : selfAdjoint (Matrix m m 𝕜)) :
    selfAdjoint (Matrix m m 𝕜) →L[ℝ] ℝ :=
  (RCLike.reCLM (K := 𝕜)).comp (traceSpectralGradCLM Real.exp X)

theorem reTraceExpGradCLM_def (X : selfAdjoint (Matrix m m 𝕜)) :
    reTraceExpGradCLM X = (RCLike.reCLM (K := 𝕜)).comp (traceSpectralGradCLM Real.exp X) := by rfl

@[simp, grind =] theorem reTraceExpGradCLM_apply (X H : selfAdjoint (Matrix m m 𝕜)) :
    reTraceExpGradCLM X H =
      RCLike.re (NormedSpace.exp (X : Matrix m m 𝕜) * (H : Matrix m m 𝕜)).trace := by
  have hX : (X : Matrix m m 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr X.property
  rw [reTraceExpGradCLM_def, ContinuousLinearMap.comp_apply, RCLike.reCLM_apply,
    traceSpectralGradCLM_apply, Real.deriv_exp, hX.cfc_exp]

/-- **Fréchet derivative of the real trace-exponential functional**: at every `X`,
`reTraceExpFun` has `ℝ`-Fréchet derivative `H ↦ RCLike.re (exp X * H).trace`. -/
theorem hasFDerivAt_reTraceExpFun (X : selfAdjoint (Matrix m m 𝕜)) :
    HasFDerivAt reTraceExpFun (reTraceExpGradCLM X) X := by
  have hfun : (reTraceExpFun : selfAdjoint (Matrix m m 𝕜) → ℝ) =
      (RCLike.reCLM (K := 𝕜)) ∘ traceSpectralFun Real.exp := by
    ext Y
    have hY : (Y : Matrix m m 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr Y.property
    simp [Function.comp_apply, traceSpectralFun_def, hY.cfc_exp]
  rw [hfun, reTraceExpGradCLM_def]
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp X
    (hasFDerivAt_traceSpectralFun Real.contDiff_exp X)

private lemma hasDerivAt_reTraceExpFun_line (X H : selfAdjoint (Matrix m m 𝕜)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ reTraceExpFun (X + s • H))
      (reTraceExpGradCLM (X + t • H) H) t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  let L : ℝ →L[ℝ] selfAdjoint (Matrix m m 𝕜) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) H
  have hline : HasFDerivAt (fun s : ℝ ↦ X + L s) L t := (L.hasFDerivAt).const_add X
  have hcomp := ((hasFDerivAt_reTraceExpFun (X + L t)).comp t hline).hasDerivAt
  simpa only [Function.comp_def, L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hcomp

/-- **Strict Loewner monotonicity of `Tr ∘ exp`**: if `A` is Hermitian, `B - A` is positive
semidefinite (so `B` is automatically Hermitian), and `A ≠ B`, then
`RCLike.re (exp A).trace < RCLike.re (exp B).trace`. -/
theorem IsHermitian.re_trace_exp_strictMono {A B : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hle : (B - A).PosSemidef) (hne : A ≠ B) :
    RCLike.re (NormedSpace.exp A).trace < RCLike.re (NormedSpace.exp B).trace := by
  let X : selfAdjoint (Matrix m m 𝕜) := ⟨A, isHermitian_iff_isSelfAdjoint.mp hA⟩
  let H : selfAdjoint (Matrix m m 𝕜) := ⟨B - A, isHermitian_iff_isSelfAdjoint.mp hle.isHermitian⟩
  have hHne : (H : Matrix m m 𝕜) ≠ 0 := sub_ne_zero.mpr hne.symm
  let g : ℝ → ℝ := fun t ↦ reTraceExpFun (X + t • H)
  have hg' (t : ℝ) : HasDerivAt g (reTraceExpGradCLM (X + t • H) H) t :=
    hasDerivAt_reTraceExpFun_line X H t
  have hg'_pos (t : ℝ) : 0 < deriv g t := by
    rw [(hg' t).deriv, reTraceExpGradCLM_apply]
    set Z : Matrix m m 𝕜 := ((X + t • H : selfAdjoint (Matrix m m 𝕜)) : Matrix m m 𝕜)
    have hZ : Z.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (X + t • H).property
    set E : Matrix m m 𝕜 := NormedSpace.exp ((1 / 2 : ℝ) • Z)
    have hE_herm : E.IsHermitian := IsHermitian.exp (hZ.smul (IsSelfAdjoint.all (1 / 2 : ℝ)))
    have htr : (NormedSpace.exp Z * (H : Matrix m m 𝕜)).trace =
        (E * (H : Matrix m m 𝕜) * Eᴴ).trace := by
      rw [Matrix.exp_eq_mul_exp_half Z]
      change (E * E * (H : Matrix m m 𝕜)).trace = (E * (H : Matrix m m 𝕜) * Eᴴ).trace
      rw [Matrix.mul_assoc, trace_mul_comm E, hE_herm.eq]
    rw [htr]
    have hM_ne : E * (H : Matrix m m 𝕜) * Eᴴ ≠ 0 := fun hzero ↦ hHne <| by
      have hinv : (H : Matrix m m 𝕜) = NormedSpace.exp (-((1 / 2 : ℝ) • Z)) *
          (E * (H : Matrix m m 𝕜) * Eᴴ) * NormedSpace.exp (-((1 / 2 : ℝ) • Z)) := by
        rw [hE_herm.eq]; dsimp only [E]
        calc (H : Matrix m m 𝕜) =
              (NormedSpace.exp (-((1 / 2 : ℝ) • Z)) * NormedSpace.exp ((1 / 2 : ℝ) • Z)) *
                (H : Matrix m m 𝕜) *
                (NormedSpace.exp ((1 / 2 : ℝ) • Z) * NormedSpace.exp (-((1 / 2 : ℝ) • Z))) := by
              rw [Matrix.exp_neg_mul_exp, Matrix.exp_mul_exp_neg, one_mul, mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hinv, hzero, mul_zero, zero_mul]
    exact (hle.mul_mul_conjTranspose_same E).re_trace_pos_of_ne_zero hM_ne
  have hg0 : g 0 = RCLike.re (NormedSpace.exp A).trace := by simp [g, X]
  have hg1 : g 1 = RCLike.re (NormedSpace.exp B).trace := by simp [g, X, H]
  simpa only [hg0, hg1] using strictMono_of_deriv_pos hg'_pos zero_lt_one

/-- **Strict convexity of the real trace-exponential functional** on `selfAdjoint (Matrix m m 𝕜)`.
-/
theorem strictConvexOn_reTraceExpFun :
    StrictConvexOn ℝ Set.univ (reTraceExpFun (m := m) (𝕜 := 𝕜)) := by
  refine ⟨convex_univ, fun X _ Y _ hXY a b ha hb hab ↦ ?_⟩
  let H : selfAdjoint (Matrix m m 𝕜) := Y - X
  have hHne : (H : Matrix m m 𝕜) ≠ 0 := fun h0 ↦ hXY (Subtype.ext (sub_eq_zero.mp h0).symm)
  let g : ℝ → ℝ := fun t ↦ reTraceExpFun (X + t • H)
  have hg' (t : ℝ) : HasDerivAt g (reTraceExpGradCLM (X + t • H) H) t :=
    hasDerivAt_reTraceExpFun_line X H t
  have hderiv_eq : deriv g = fun t ↦ reTraceExpGradCLM (X + t • H) H :=
    funext fun t ↦ (hg' t).deriv
  have hg'' (t : ℝ) : HasDerivAt (deriv g)
      (RCLike.re (traceSpectralHessianCLM Real.exp (X + t • H) H H)) t := by
    rw [hderiv_eq]
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
    let evalH : (selfAdjoint (Matrix m m 𝕜) →L[ℝ] 𝕜) →L[ℝ] ℝ :=
      (RCLike.reCLM (K := 𝕜)).comp (ContinuousLinearMap.apply ℝ 𝕜 H)
    let L : ℝ →L[ℝ] selfAdjoint (Matrix m m 𝕜) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) H
    have hline : HasFDerivAt (fun s : ℝ ↦ X + L s) L t := (L.hasFDerivAt).const_add X
    have hgrad := evalH.hasFDerivAt.comp (X + L t)
      (hasFDerivAt_traceSpectralGradCLM Real.contDiff_exp (X + L t))
    have hcomp := (hgrad.comp t hline).hasDerivAt
    simpa only [Function.comp_def, evalH, L, reTraceExpGradCLM_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, RCLike.reCLM_apply, one_smul] using hcomp
  have hg''_pos (t : ℝ) : 0 < deriv (deriv g) t := by
    rw [(hg'' t).deriv, re_traceSpectralHessianCLM_self_eq_sum, Real.deriv_exp]
    set hZt : (((X + t • H : selfAdjoint (Matrix m m 𝕜)) : Matrix m m 𝕜)).IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr (X + t • H).property
    set U : Matrix m m 𝕜 := (hZt.eigenvectorUnitary : Matrix m m 𝕜)
    have hUHU_ne : Uᴴ * (H : Matrix m m 𝕜) * U ≠ 0 := fun hzero ↦ hHne <| by
      have hUU : U * Uᴴ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hZt.eigenvectorUnitary
      calc (H : Matrix m m 𝕜) = (U * Uᴴ) * (H : Matrix m m 𝕜) * (U * Uᴴ) := by
            rw [hUU, one_mul, mul_one]
        _ = U * (Uᴴ * (H : Matrix m m 𝕜) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero, mul_zero, zero_mul]
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, (Uᴴ * (H : Matrix m m 𝕜) * U) i j ≠ 0 := by
      by_contra hall
      exact hUHU_ne (Matrix.ext fun i j ↦ by_contra fun h ↦ hall ⟨i, j, h⟩)
    have hterm_pos : 0 < dslope Real.exp (hZt.eigenvalues i₀) (hZt.eigenvalues j₀) *
        ‖(Uᴴ * (H : Matrix m m 𝕜) * U) i₀ j₀‖ ^ 2 :=
      mul_pos (Real.dslope_exp_pos _ _) (pow_pos (norm_pos_iff.mpr hij₀) 2)
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.dslope_exp_pos _ _).le (sq_nonneg _)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (Real.dslope_exp_pos _ _).le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg' t).differentiableAt
  have hg_conv : StrictConvexOn ℝ Set.univ g :=
    (strictMono_of_deriv_pos hg''_pos).strictConvexOn_univ_of_deriv hg_diff.continuous
  have hpt : a • X + b • Y = X + b • H := by
    rw [eq_sub_of_add_eq hab, sub_smul, one_smul]; dsimp only [H]; rw [smul_sub]; abel
  have hineq := hg_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hineq
  have hg0 : g 0 = reTraceExpFun X := by simp [g]
  have hg1 : g 1 = reTraceExpFun Y := by simp [g, H]
  simpa only [g, hpt, hg0, hg1, smul_eq_mul] using hineq

end TraceExp

/-! ### Section 4: Density-Matrix Relative Entropy and the Gibbs Variational Principle -/

section GibbsVariational

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The Umegaki relative entropy between any two density matrices is nonnegative. -/
theorem IsDensityMatrix.relativeEntropy_nonneg {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : 0 ≤ relativeEntropy ρ σ :=
  hρ.posSemidef.relativeEntropy_nonneg hσ.posSemidef (hρ.trace.trans hσ.trace.symm)

/-- The Umegaki relative entropy between two density matrices vanishes if and only if they are
equal. -/
theorem IsDensityMatrix.relativeEntropy_eq_zero_iff {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : relativeEntropy ρ σ = 0 ↔ ρ = σ :=
  hρ.posSemidef.relativeEntropy_eq_zero_iff hσ.posSemidef (hρ.trace.trans hσ.trace.symm)

/-- The *Gibbs density matrix* `(re Tr (exp (-ε⁻¹ • H)))⁻¹ • exp (-ε⁻¹ • H)` of a Hamiltonian `H`
at temperature parameter `ε : ℝ` (with Lean's `0⁻¹ = 0` giving the maximally mixed state at
`ε = 0`). -/
def gibbsDensity (H : Matrix m m 𝕜) (ε : ℝ) : Matrix m m 𝕜 :=
  (RCLike.re (NormedSpace.exp (-(ε⁻¹ • H))).trace)⁻¹ • NormedSpace.exp (-(ε⁻¹ • H))

theorem gibbsDensity_def (H : Matrix m m 𝕜) (ε : ℝ) :
    gibbsDensity H ε =
      (RCLike.re (NormedSpace.exp (-(ε⁻¹ • H))).trace)⁻¹ • NormedSpace.exp (-(ε⁻¹ • H)) := by rfl

/-- The *Gibbs free energy* `-ε * log (re Tr (exp (-ε⁻¹ • H)))` of a Hamiltonian `H` at
temperature parameter `ε : ℝ`. -/
def gibbsFreeEnergy (H : Matrix m m 𝕜) (ε : ℝ) : ℝ :=
  -ε * Real.log (RCLike.re (NormedSpace.exp (-(ε⁻¹ • H))).trace)

theorem gibbsFreeEnergy_def (H : Matrix m m 𝕜) (ε : ℝ) :
    gibbsFreeEnergy H ε = -ε * Real.log (RCLike.re (NormedSpace.exp (-(ε⁻¹ • H))).trace) := by rfl

@[simp, grind =] theorem gibbsFreeEnergy_zero_right (H : Matrix m m 𝕜) :
    gibbsFreeEnergy H 0 = 0 := by simp [gibbsFreeEnergy_def]

@[simp, grind =] theorem gibbsDensity_zero_right (H : Matrix m m 𝕜) :
    gibbsDensity H 0 = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜) := by
  simp [gibbsDensity_def, Matrix.trace_one]

/-- For a Hermitian Hamiltonian `H` on a nonempty index type `m` and any `ε : ℝ`, `gibbsDensity H ε`
is positive definite. -/
theorem IsHermitian.posDef_gibbsDensity [Nonempty m] {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (ε : ℝ) : (gibbsDensity H ε).PosDef := by
  have hK : (-(ε⁻¹ • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all ε⁻¹)).neg
  exact hK.posDef_exp.smul (inv_pos.mpr hK.re_trace_exp_pos)

/-- For a Hermitian Hamiltonian `H` on a nonempty index type `m` and any `ε : ℝ`, `gibbsDensity H ε`
is a density matrix. -/
theorem IsHermitian.isDensityMatrix_gibbsDensity [Nonempty m] {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (ε : ℝ) : (gibbsDensity H ε).IsDensityMatrix := by
  set K : Matrix m m 𝕜 := -(ε⁻¹ • H)
  have hK : K.IsHermitian := (hH.smul (IsSelfAdjoint.all ε⁻¹)).neg
  set Z : ℝ := RCLike.re (NormedSpace.exp K).trace
  refine ⟨(hH.posDef_gibbsDensity ε).posSemidef, ?_⟩
  change (Z⁻¹ • NormedSpace.exp K).trace = 1
  rw [trace_smul, hK.trace_exp_eq_ofReal_re, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ hK.re_trace_exp_pos.ne', RCLike.ofReal_one]

/-- Matrix logarithm of the Gibbs density matrix:
`log (gibbsDensity H ε) = -(ε⁻¹ • H) - log Z • 1`. -/
theorem IsHermitian.cfc_log_gibbsDensity [Nonempty m] {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (ε : ℝ) :
    cfc Real.log (gibbsDensity H ε) =
      -(ε⁻¹ • H) - Real.log (RCLike.re (NormedSpace.exp (-(ε⁻¹ • H))).trace) •
        (1 : Matrix m m 𝕜) := by
  set K : Matrix m m 𝕜 := -(ε⁻¹ • H)
  have hK : K.IsHermitian := (hH.smul (IsSelfAdjoint.all ε⁻¹)).neg
  set Z : ℝ := RCLike.re (NormedSpace.exp K).trace
  have hZ : 0 < Z := hK.re_trace_exp_pos
  have hexp_eq : NormedSpace.exp (K - Real.log Z • (1 : Matrix m m 𝕜)) = gibbsDensity H ε := by
    have hcomm : Commute K (-(Real.log Z • (1 : Matrix m m 𝕜))) :=
      ((Commute.one_right K).smul_right (Real.log Z)).neg_right
    have hsc : (-(Real.log Z • (1 : Matrix m m 𝕜))).IsHermitian :=
      (isHermitian_one.smul (IsSelfAdjoint.all (Real.log Z))).neg
    rw [sub_eq_add_neg, Matrix.exp_add_of_commute _ _ hcomm, ← hsc.cfc_exp, ← neg_smul,
      ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Real.exp_neg, Real.exp_log hZ,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    rfl
  have harg_herm : (K - Real.log Z • (1 : Matrix m m 𝕜)).IsHermitian :=
    hK.sub (isHermitian_one.smul (IsSelfAdjoint.all (Real.log Z)))
  rw [← hexp_eq, harg_herm.cfc_log_exp]

/-- Bridge to `TauCeti`'s C⋆-algebraic `Matrix.gibbsState` over `ℂ`: for every inverse temperature
`β : ℝ` and observable `x : Matrix m m ℂ`, `gibbsState H hH β x = (gibbsDensity H β⁻¹ * x).trace`.
-/
theorem IsHermitian.gibbsState_apply_eq_trace_gibbsDensity_mul [Nonempty m] {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (β : ℝ) (x : Matrix m m ℂ) :
    gibbsState H hH β x = (gibbsDensity H β⁻¹ * x).trace := by
  set K : Matrix m m ℂ := -(β • H)
  have hK : K.IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  set Z : ℝ := RCLike.re (NormedSpace.exp K).trace
  rw [hH.gibbsState_apply, gibbsDensity_def, inv_inv]
  change (NormedSpace.exp K * x).trace / (NormedSpace.exp K).trace =
    (Z⁻¹ • NormedSpace.exp K * x).trace
  rw [smul_mul_assoc, trace_smul, Complex.real_smul, hK.trace_exp_eq_ofReal_re, div_eq_inv_mul,
    Complex.ofReal_inv]
  rfl

/-- **Exact relative-entropy free-energy identity**: for any Hermitian Hamiltonian `H`, temperature
`ε > 0`, and density matrix `ρ`,
`D(ρ ‖ gibbsDensity H ε) = ε⁻¹ * (re Tr (H * ρ) - ε * S(ρ) - gibbsFreeEnergy H ε)`. -/
theorem IsHermitian.relativeEntropy_gibbsDensity {H ρ : Matrix m m 𝕜} (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) (hρ : ρ.IsDensityMatrix) :
    relativeEntropy ρ (gibbsDensity H ε) =
      ((ε⁻¹ * (RCLike.re (H * ρ).trace - ε * ρ.vonNeumannEntropy - gibbsFreeEnergy H ε) : ℝ) :
        EReal) := by
  have : Nonempty m := hρ.nonempty
  have hker : LinearMap.ker (gibbsDensity H ε).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (hH.posDef_gibbsDensity ε).mulVec_injective]; exact bot_le
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
    hH.cfc_log_gibbsDensity ε, EReal.coe_eq_coe_iff]
  set Z : ℝ := RCLike.re (NormedSpace.exp (-(ε⁻¹ • H))).trace
  have htr_calc : RCLike.re (ρ * (-(ε⁻¹ • H) - Real.log Z • (1 : Matrix m m 𝕜))).trace =
      -(ε⁻¹ * RCLike.re (H * ρ).trace) - Real.log Z := by
    simp only [mul_sub, mul_neg, mul_smul_comm, mul_one, trace_sub, trace_neg, trace_smul,
      trace_mul_comm ρ H, map_sub, map_neg, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      hρ.re_trace]
  rw [htr_calc, gibbsFreeEnergy_def]
  dsimp only [Z]
  field_simp [hε.ne']
  ring

/-- **Gibbs variational principle (inequality)**: for any Hermitian Hamiltonian `H`, temperature
`ε > 0`, and density matrix `ρ`, `gibbsFreeEnergy H ε ≤ re Tr (H * ρ) - ε * S(ρ)`. -/
theorem IsHermitian.gibbsFreeEnergy_le {H ρ : Matrix m m 𝕜} (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) (hρ : ρ.IsDensityMatrix) :
    gibbsFreeEnergy H ε ≤ RCLike.re (H * ρ).trace - ε * ρ.vonNeumannEntropy := by
  have : Nonempty m := hρ.nonempty
  have hnn := hρ.relativeEntropy_nonneg (hH.isDensityMatrix_gibbsDensity ε)
  rw [hH.relativeEntropy_gibbsDensity hε hρ, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr hε)] at hnn
  linarith

/-- **Gibbs variational principle (equality characterization)**: for any Hermitian Hamiltonian `H`,
temperature `ε > 0`, and density matrix `ρ`, `re Tr (H * ρ) - ε * S(ρ) = gibbsFreeEnergy H ε`
if and only if `ρ = gibbsDensity H ε`. -/
theorem IsHermitian.gibbsFreeEnergy_eq_iff {H ρ : Matrix m m 𝕜} (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) (hρ : ρ.IsDensityMatrix) :
    RCLike.re (H * ρ).trace - ε * ρ.vonNeumannEntropy = gibbsFreeEnergy H ε ↔
      ρ = gibbsDensity H ε := by
  have : Nonempty m := hρ.nonempty
  rw [← hρ.relativeEntropy_eq_zero_iff (hH.isDensityMatrix_gibbsDensity ε),
    hH.relativeEntropy_gibbsDensity hε hρ, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
    mul_eq_zero, or_iff_right (inv_ne_zero hε.ne'), sub_eq_zero]

/-- Evaluating the Helmholtz free-energy functional at `gibbsDensity H ε` recovers
`gibbsFreeEnergy H ε`. -/
theorem IsHermitian.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy [Nonempty m]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    RCLike.re (H * gibbsDensity H ε).trace - ε * (gibbsDensity H ε).vonNeumannEntropy =
      gibbsFreeEnergy H ε :=
  (hH.gibbsFreeEnergy_eq_iff hε (hH.isDensityMatrix_gibbsDensity ε)).mpr rfl

/-- The unnormalized von Neumann entropy Legendre conjugate
`Y ↦ RCLike.re (exp (Y - 1)).trace` over the positive semidefinite cone. -/
def entropyLegendre (Y : Matrix m m 𝕜) : ℝ := RCLike.re (NormedSpace.exp (Y - 1)).trace

theorem entropyLegendre_def (Y : Matrix m m 𝕜) :
    entropyLegendre Y = RCLike.re (NormedSpace.exp (Y - 1)).trace := by rfl

@[simp, grind =] theorem entropyLegendre_apply (Y : Matrix m m 𝕜) :
    entropyLegendre Y = RCLike.re (NormedSpace.exp (Y - 1)).trace := by rfl

/-- **Unnormalized entropy Legendre inequality**: for any Hermitian matrix `Y` and positive
semidefinite matrix `Γ`, `re Tr (Y * Γ) + S(Γ) ≤ re Tr (exp (Y - 1))`. -/
theorem IsHermitian.le_entropyLegendre {Y Γ : Matrix m m 𝕜} (hY : Y.IsHermitian)
    (hΓ : Γ.PosSemidef) :
    RCLike.re (Y * Γ).trace + Γ.vonNeumannEntropy ≤ entropyLegendre Y := by
  set σ : Matrix m m 𝕜 := NormedSpace.exp (Y - 1)
  have hY1 : (Y - 1).IsHermitian := hY.sub isHermitian_one
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker Γ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hY1.posDef_exp.mulVec_injective]; exact bot_le
  have hklein := hΓ.re_trace_sub_trace_le_relativeEntropy hY1.posDef_exp.posSemidef
  rw [hΓ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hY1.cfc_log_exp,
    EReal.coe_le_coe_iff, mul_sub, mul_one, trace_sub, trace_mul_comm Γ Y, map_sub,
    map_sub] at hklein
  linarith [entropyLegendre_def Y]

/-- **Equality characterization for the unnormalized entropy Legendre transform**: for Hermitian `Y`
and positive semidefinite `Γ`, `re Tr (Y * Γ) + S(Γ) = re Tr (exp (Y - 1))` holds if and only if
`Γ = exp (Y - 1)`. -/
theorem IsHermitian.eq_entropyLegendre_iff {Y Γ : Matrix m m 𝕜} (hY : Y.IsHermitian)
    (hΓ : Γ.PosSemidef) :
    RCLike.re (Y * Γ).trace + Γ.vonNeumannEntropy = entropyLegendre Y ↔
      Γ = NormedSpace.exp (Y - 1) := by
  set σ : Matrix m m 𝕜 := NormedSpace.exp (Y - 1)
  have hY1 : (Y - 1).IsHermitian := hY.sub isHermitian_one
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker Γ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hY1.posDef_exp.mulVec_injective]; exact bot_le
  rw [← hΓ.relativeEntropy_eq_re_trace_sub_trace_iff hY1.posDef_exp.posSemidef,
    hΓ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hY1.cfc_log_exp,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, mul_sub, mul_one, trace_sub, trace_mul_comm Γ Y,
    map_sub, entropyLegendre_def]
  constructor <;> intro h <;> linarith

/-- Temperature-rescaled unnormalized Legendre bound (`ε > 0`): for Hermitian `Y` and positive
semidefinite `Γ`, `re Tr (Y * Γ) + ε * S(Γ) ≤ ε * re Tr (exp (ε⁻¹ • Y - 1))`. -/
theorem IsHermitian.re_trace_mul_add_vonNeumannEntropy_le {Y Γ : Matrix m m 𝕜} (hY : Y.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) (hΓ : Γ.PosSemidef) :
    RCLike.re (Y * Γ).trace + ε * Γ.vonNeumannEntropy ≤
      ε * RCLike.re (NormedSpace.exp (ε⁻¹ • Y - 1)).trace := by
  have hYε : (ε⁻¹ • Y).IsHermitian := hY.smul (IsSelfAdjoint.all ε⁻¹)
  have h1 := mul_le_mul_of_nonneg_left (hYε.le_entropyLegendre hΓ) hε.le
  rw [smul_mul_assoc, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, mul_add,
    ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, entropyLegendre_apply] at h1
  exact h1

/-- Equality characterization for the temperature-rescaled unnormalized Legendre bound (`ε > 0`).
-/
theorem IsHermitian.re_trace_mul_add_vonNeumannEntropy_eq_iff {Y Γ : Matrix m m 𝕜}
    (hY : Y.IsHermitian) {ε : ℝ} (hε : 0 < ε) (hΓ : Γ.PosSemidef) :
    RCLike.re (Y * Γ).trace + ε * Γ.vonNeumannEntropy =
        ε * RCLike.re (NormedSpace.exp (ε⁻¹ • Y - 1)).trace ↔
      Γ = NormedSpace.exp (ε⁻¹ • Y - 1) := by
  have hYε : (ε⁻¹ • Y).IsHermitian := hY.smul (IsSelfAdjoint.all ε⁻¹)
  rw [← hYε.eq_entropyLegendre_iff hΓ, entropyLegendre_apply,
    smul_mul_assoc, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  constructor <;> intro h
  · have hmul := congrArg (ε⁻¹ * ·) h
    field_simp [hε.ne'] at hmul ⊢
    linarith
  · rw [← h]; field_simp [hε.ne']

end GibbsVariational

/-! ### Section 5: Non-Vacuity Witness and Hypothesis-Sharpness Counterexample -/

section Witnesses

/-- **Non-commuting two-level Pauli-X witness**: on `Fin 2` over `ℂ` at temperature `ε = 1`, the
off-diagonal Pauli-X Hamiltonian `H` is Hermitian, its Gibbs density matrix `gibbsDensity H 1` is
positive definite and a density matrix strictly distinct from the maximally mixed state
`(2⁻¹ : ℝ) • 1`, and strictly lowers the free energy below that of `(2⁻¹ : ℝ) • 1`. -/
theorem exists_pauliX_gibbsDensity_strict_freeEnergy :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H.IsHermitian ∧ H 0 1 ≠ 0 ∧ (gibbsDensity H 1).PosDef ∧
      (gibbsDensity H 1).IsDensityMatrix ∧
      gibbsDensity H 1 ≠ (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      gibbsFreeEnergy H 1 <
        RCLike.re (H * ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace -
          ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).vonNeumannEntropy ∧
      RCLike.re (H * ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace -
          ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).vonNeumannEntropy =
        -Real.log 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH01 : H 0 1 ≠ 0 := by simp [H]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ₀ : ρ₀.IsDensityMatrix := by
    simpa [ρ₀] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hne : gibbsDensity H 1 ≠ ρ₀ := fun heq ↦ by
    have hlog := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ cfc Real.log M 0 1) heq
    have hlhs : cfc Real.log (gibbsDensity H 1) 0 1 = -1 := by
      rw [hH.cfc_log_gibbsDensity 1]; simp [H]
    have hrhs : cfc Real.log ρ₀ 0 1 = 0 := by
      dsimp only [ρ₀]
      rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]; simp
    rw [hlhs, hrhs] at hlog
    exact neg_ne_zero.mpr one_ne_zero hlog
  have hlt : gibbsFreeEnergy H 1 < RCLike.re (H * ρ₀).trace - ρ₀.vonNeumannEntropy := by
    have hle := hH.gibbsFreeEnergy_le zero_lt_one hρ₀
    rw [one_mul] at hle
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    exact ((hH.gibbsFreeEnergy_eq_iff zero_lt_one hρ₀).mp (by simpa [one_mul] using heq.symm)).symm
  have hval : RCLike.re (H * ρ₀).trace - ρ₀.vonNeumannEntropy = -Real.log 2 := by
    have htr : (H * ρ₀).trace = 0 := by
      simp [ρ₀, trace, H]
    have hent : ρ₀.vonNeumannEntropy = Real.log 2 := by
      simpa [ρ₀] using (vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
    rw [htr, map_zero, hent, zero_sub]
  exact ⟨H, hH, hH01, hH.posDef_gibbsDensity 1, hH.isDensityMatrix_gibbsDensity 1,
    hne, hlt, hval⟩

/-- **Sharpness counterexample for `PosSemidef` in `IsDensityMatrix`**: the Hermitian diagonal
matrix `diag(2, -1)` on `Fin 2` over `ℂ` has unit trace (`trace = 1`) yet fails to be positive
semidefinite and hence is not a density matrix. -/
theorem exists_isHermitian_trace_one_not_isDensityMatrix :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      M.IsHermitian ∧ M.trace = 1 ∧ ¬M.PosSemidef ∧ ¬M.IsDensityMatrix := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, -1]
  have hM : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have htr : M.trace = 1 := by simp [M, Fin.sum_univ_two]; norm_num
  have hnot_psd : ¬M.PosSemidef := fun hpsd ↦ by
    have hdiag : (0 : ℂ) ≤ -1 := by simpa [M] using hpsd.diag_nonneg (i := 1)
    exact not_le_of_gt zero_lt_one (neg_nonneg.mp hdiag)
  exact ⟨M, hM, htr, hnot_psd, fun hd ↦ hnot_psd hd.posSemidef⟩

end Witnesses

end Matrix
