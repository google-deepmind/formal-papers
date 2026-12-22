module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Array Steering Vectors, UPA Responses, LoS Channels, and Unimodular Phase-Shift Matrices

Foundational complex array-response and reconfigurable intelligent surface (RIS) channel primitives:

1. **Uniform Linear Array (ULA) steering vectors**:
   `PaperLib.InformationTheory.steeringVector` with spatial frequency $\varsigma \in \mathbb{R}$,
   unit-modulus entrywise norm `PaperLib.InformationTheory.norm_steeringVector`, squared norm
   `PaperLib.InformationTheory.normSq_steeringVector`, conjugate-reversal and phase-addition
   identities, and single-element normalization `PaperLib.InformationTheory.steeringVector_one`.
2. **Uniform Planar Array (UPA) steering responses**:
   `PaperLib.InformationTheory.upaResponse` parameterized by element spacing $d$, carrier
   wavelength $\lambda$, azimuth $\mathrm{az}$, elevation $\mathrm{el}$, and horizontal/vertical
   counts $(m_h, m_v)$, with unit-modulus normalization
   `PaperLib.InformationTheory.norm_upaResponse`, single-antenna specialization
   `PaperLib.InformationTheory.upaResponse_one_one`, and Kronecker product factorization
   `PaperLib.InformationTheory.upaResponse_eq_kronecker`.
3. **Line-of-Sight (LoS) MIMO channel matrices**:
   `PaperLib.InformationTheory.losChannelMatrix` with complex path gain $g$, entrywise norm
   `PaperLib.InformationTheory.norm_losChannelMatrix`, and rank-one outer-product factorization
   `PaperLib.InformationTheory.losChannelMatrix_eq_vecMulVec`.
4. **Unimodular diagonal phase-shift matrices**:
   `PaperLib.InformationTheory.IsUnimodularDiag`, `PaperLib.InformationTheory.phaseShiftDiag`,
   closure under multiplication and conjugate transpose
   (`PaperLib.InformationTheory.IsUnimodularDiag.mul`,
   `PaperLib.InformationTheory.IsUnimodularDiag.conjTranspose`,
   `PaperLib.InformationTheory.IsUnimodularDiag.mul_conjTranspose`), and phase parameterization
   `PaperLib.InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag`.
5. **Single-reflection RIS channel and coherent phase alignment**:
   `PaperLib.InformationTheory.singleReflectChannel`, matrix-vector dot-product representation
   `PaperLib.InformationTheory.singleReflectChannel_eq_dotProduct`, triangle-inequality upper
   bound `PaperLib.InformationTheory.norm_singleReflectChannel_le`, coherent phase-shift matrix
   `PaperLib.InformationTheory.optSingleReflectPhase`, and exact norm attainment
   `PaperLib.InformationTheory.norm_singleReflectChannel_optSingleReflectPhase`.

## Main declarations

* `PaperLib.InformationTheory.steeringVector`, `PaperLib.InformationTheory.steeringVector_def`,
  `PaperLib.InformationTheory.steeringVector_apply`,
  `PaperLib.InformationTheory.norm_steeringVector`,
  `PaperLib.InformationTheory.normSq_steeringVector`,
  `PaperLib.InformationTheory.steeringVector_one`.
* `PaperLib.InformationTheory.upaResponse`, `PaperLib.InformationTheory.upaResponse_def`,
  `PaperLib.InformationTheory.upaResponse_apply`, `PaperLib.InformationTheory.norm_upaResponse`,
  `PaperLib.InformationTheory.upaResponse_one_one`,
  `PaperLib.InformationTheory.upaResponse_eq_kronecker`.
* `PaperLib.InformationTheory.losChannelMatrix`,
  `PaperLib.InformationTheory.losChannelMatrix_def`,
  `PaperLib.InformationTheory.losChannelMatrix_apply`,
  `PaperLib.InformationTheory.norm_losChannelMatrix`,
  `PaperLib.InformationTheory.losChannelMatrix_eq_vecMulVec`.
* `PaperLib.InformationTheory.IsUnimodularDiag`,
  `PaperLib.InformationTheory.isUnimodularDiag_def`,
  `PaperLib.InformationTheory.isUnimodularDiag_iff`,
  `PaperLib.InformationTheory.IsUnimodularDiag.norm_diag`,
  `PaperLib.InformationTheory.IsUnimodularDiag.off_diag`,
  `PaperLib.InformationTheory.isUnimodularDiag_one`.
* `PaperLib.InformationTheory.phaseShiftDiag`, `PaperLib.InformationTheory.phaseShiftDiag_def`,
  `PaperLib.InformationTheory.phaseShiftDiag_apply_self`,
  `PaperLib.InformationTheory.phaseShiftDiag_apply_ne`,
  `PaperLib.InformationTheory.isUnimodularDiag_phaseShiftDiag`,
  `PaperLib.InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag`.
* `PaperLib.InformationTheory.singleReflectChannel`,
  `PaperLib.InformationTheory.singleReflectChannel_def`,
  `PaperLib.InformationTheory.singleReflectChannel_eq_dotProduct`,
  `PaperLib.InformationTheory.norm_singleReflectChannel_le`,
  `PaperLib.InformationTheory.optSingleReflectPhase`,
  `PaperLib.InformationTheory.isUnimodularDiag_optSingleReflectPhase`,
  `PaperLib.InformationTheory.norm_singleReflectChannel_optSingleReflectPhase`.

## References

* David Tse and Pramod Viswanath, *Fundamentals of Wireless Communication*, Cambridge Univ.
  Press, 2005, Ch. 7.
* Qingqing Wu and Rui Zhang, *Intelligent Reflecting Surface Enhanced Wireless Network via Joint
  Active and Passive Beamforming*, IEEE Trans. Wireless Commun. 18(11), 2019,
  doi:10.1109/twc.2019.2936025.
* Zhenyu Kang, Changsheng You, Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and
  Capacity Scaling*, arXiv:2105.08495 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace PaperLib.InformationTheory

/-! ### 1. Uniform Linear Array (ULA) Steering Vectors -/

section SteeringVector

/-- Uniform linear array (ULA) steering vector of length `n` with normalized spatial frequency
`ς : ℝ`, given at index `k : Fin n` by `exp (-I * π * k * ς)`. -/
def steeringVector (ς : ℝ) (n : ℕ) : Fin n → ℂ :=
  fun (k : Fin n) ↦ Complex.exp (-Complex.I * Real.pi * (k : ℕ) * ς)

/-- Definitional unfolding of `steeringVector`. -/
theorem steeringVector_def (ς : ℝ) (n : ℕ) :
    steeringVector ς n = fun (k : Fin n) ↦ Complex.exp (-Complex.I * Real.pi * (k : ℕ) * ς) := by
  rfl

/-- Pointwise evaluation of `steeringVector`. -/
theorem steeringVector_apply (ς : ℝ) (n : ℕ) (k : Fin n) :
    steeringVector ς n k = Complex.exp (-Complex.I * Real.pi * (k : ℕ) * ς) := by
  rfl

/-- Every entry of a ULA steering vector has unit Euclidean norm. -/
@[simp]
theorem norm_steeringVector (ς : ℝ) (n : ℕ) (k : Fin n) :
    ‖steeringVector ς n k‖ = 1 := by
  rw [steeringVector_apply]
  have h : (-Complex.I * Real.pi * (k : ℕ) * ς : ℂ) =
      ((-Real.pi * (k : ℕ) * ς : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every entry of a ULA steering vector has unit squared modulus. -/
@[simp]
theorem normSq_steeringVector (ς : ℝ) (n : ℕ) (k : Fin n) :
    Complex.normSq (steeringVector ς n k) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_steeringVector, one_pow]

/-- A single-element ULA steering vector is identically `1`. -/
@[simp]
theorem steeringVector_one (ς : ℝ) : steeringVector ς 1 = 1 := by
  ext k
  simp [steeringVector_apply]

/-- A ULA steering vector at zero spatial frequency is identically `1`. -/
@[simp]
theorem steeringVector_zero (n : ℕ) : steeringVector 0 n = 1 := by
  ext k
  simp [steeringVector_apply]

/-- The zeroth entry of any nonempty ULA steering vector equals `1`. -/
@[simp]
theorem steeringVector_apply_zero (ς : ℝ) (n : ℕ) [NeZero n] :
    steeringVector ς n 0 = 1 := by
  simp [steeringVector_apply]

/-- Complex conjugation reverses the spatial frequency of a ULA steering vector. -/
@[simp]
theorem star_steeringVector (ς : ℝ) (n : ℕ) (k : Fin n) :
    star (steeringVector ς n k) = steeringVector (-ς) n k := by
  rw [steeringVector_apply, steeringVector_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  push_cast
  ring

/-- Entrywise product of a steering vector entry with its conjugate equals `1`. -/
theorem steeringVector_mul_star (ς : ℝ) (n : ℕ) (k : Fin n) :
    steeringVector ς n k * star (steeringVector ς n k) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, normSq_steeringVector, Complex.ofReal_one]

/-- Entrywise product of a conjugated steering vector entry with itself equals `1`. -/
theorem star_mul_steeringVector (ς : ℝ) (n : ℕ) (k : Fin n) :
    star (steeringVector ς n k) * steeringVector ς n k = 1 := by
  rw [mul_comm, steeringVector_mul_star]

/-- Entrywise product of a steering vector entry at `ς` and `-ς` equals `1`. -/
@[simp]
theorem steeringVector_mul_neg (ς : ℝ) (n : ℕ) (k : Fin n) :
    steeringVector ς n k * steeringVector (-ς) n k = 1 := by
  rw [← star_steeringVector, steeringVector_mul_star]

/-- Entrywise product of a steering vector entry at `-ς` and `ς` equals `1`. -/
@[simp]
theorem neg_mul_steeringVector (ς : ℝ) (n : ℕ) (k : Fin n) :
    steeringVector (-ς) n k * steeringVector ς n k = 1 := by
  rw [← star_steeringVector, star_mul_steeringVector]

/-- Spatial-frequency additivity of ULA steering vectors. -/
theorem steeringVector_add (ς₁ ς₂ : ℝ) (n : ℕ) (k : Fin n) :
    steeringVector (ς₁ + ς₂) n k = steeringVector ς₁ n k * steeringVector ς₂ n k := by
  simp only [steeringVector_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end SteeringVector

/-! ### 2. Uniform Planar Array (UPA) Steering Responses -/

section UPAResponse

/-- Uniform planar array (UPA) response vector on `Fin mh × Fin mv` for element spacing `d`,
wavelength `wavelength`, azimuth `az`, and elevation `el`. -/
def upaResponse (d wavelength az el : ℝ) (mh mv : ℕ) : Fin mh × Fin mv → ℂ :=
  fun i ↦
    steeringVector (2 * d / wavelength * Real.cos az * Real.sin el) mh i.1 *
      steeringVector (2 * d / wavelength * Real.cos el) mv i.2

/-- Definitional unfolding of `upaResponse`. -/
theorem upaResponse_def (d wavelength az el : ℝ) (mh mv : ℕ) :
    upaResponse d wavelength az el mh mv = fun i ↦
      steeringVector (2 * d / wavelength * Real.cos az * Real.sin el) mh i.1 *
        steeringVector (2 * d / wavelength * Real.cos el) mv i.2 := by
  rfl

/-- Pointwise evaluation of `upaResponse`. -/
theorem upaResponse_apply (d wavelength az el : ℝ) (mh mv : ℕ) (i : Fin mh × Fin mv) :
    upaResponse d wavelength az el mh mv i =
      steeringVector (2 * d / wavelength * Real.cos az * Real.sin el) mh i.1 *
        steeringVector (2 * d / wavelength * Real.cos el) mv i.2 := by
  rfl

/-- Every entry of a UPA response vector has unit Euclidean norm. -/
@[simp]
theorem norm_upaResponse (d wavelength az el : ℝ) (mh mv : ℕ) (i : Fin mh × Fin mv) :
    ‖upaResponse d wavelength az el mh mv i‖ = 1 := by
  rw [upaResponse_apply, norm_mul, norm_steeringVector, norm_steeringVector, mul_one]

/-- Every entry of a UPA response vector has unit squared modulus. -/
@[simp]
theorem normSq_upaResponse (d wavelength az el : ℝ) (mh mv : ℕ) (i : Fin mh × Fin mv) :
    Complex.normSq (upaResponse d wavelength az el mh mv i) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_upaResponse, one_pow]

/-- A `1 × 1` single-antenna UPA response vector is identically `1`. -/
@[simp]
theorem upaResponse_one_one (d wavelength az el : ℝ) :
    upaResponse d wavelength az el 1 1 = 1 := by
  ext i
  simp [upaResponse_apply, steeringVector_apply]

/-- Kronecker-product factorization of a UPA response vector into horizontal and vertical ULA
steering column matrices. -/
theorem upaResponse_eq_kronecker (d wavelength az el : ℝ) (mh mv : ℕ) :
    Matrix.replicateCol (Fin 1 × Fin 1) (upaResponse d wavelength az el mh mv) =
      Matrix.kroneckerMap (· * ·)
        (Matrix.replicateCol (Fin 1)
          (steeringVector (2 * d / wavelength * Real.cos az * Real.sin el) mh))
        (Matrix.replicateCol (Fin 1)
          (steeringVector (2 * d / wavelength * Real.cos el) mv)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [upaResponse_apply]

/-- Entrywise evaluation of `upaResponse` via the `(0, 0)` column of the Kronecker product of
horizontal and vertical steering column vectors. -/
theorem upaResponse_apply_eq_kronecker (d wavelength az el : ℝ) (mh mv : ℕ)
    (i : Fin mh × Fin mv) :
    upaResponse d wavelength az el mh mv i =
      Matrix.kroneckerMap (· * ·)
        (Matrix.replicateCol (Fin 1)
          (steeringVector (2 * d / wavelength * Real.cos az * Real.sin el) mh))
        (Matrix.replicateCol (Fin 1)
          (steeringVector (2 * d / wavelength * Real.cos el) mv)) i (0, 0) := by
  simp [upaResponse_apply]

end UPAResponse

/-! ### 3. Line-of-Sight (LoS) MIMO Channel Matrices -/

section LoSChannel

/-- Narrowband Line-of-Sight (LoS) MIMO channel matrix between an `mth × mtv` transmit UPA and an
`mrh × mrv` receive UPA with complex path gain `g`. -/
def losChannelMatrix (g : ℂ) (d wavelength azR elR azT elT : ℝ)
    (mrh mrv mth mtv : ℕ) : Matrix (Fin mrh × Fin mrv) (Fin mth × Fin mtv) ℂ :=
  Matrix.of fun i j ↦
    g * upaResponse d wavelength azR elR mrh mrv i *
      star (upaResponse d wavelength azT elT mth mtv j)

/-- Definitional unfolding of `losChannelMatrix`. -/
theorem losChannelMatrix_def (g : ℂ) (d wavelength azR elR azT elT : ℝ)
    (mrh mrv mth mtv : ℕ) :
    losChannelMatrix g d wavelength azR elR azT elT mrh mrv mth mtv =
      Matrix.of fun i j ↦
        g * upaResponse d wavelength azR elR mrh mrv i *
          star (upaResponse d wavelength azT elT mth mtv j) := by
  rfl

/-- Entrywise evaluation of `losChannelMatrix`. -/
theorem losChannelMatrix_apply (g : ℂ) (d wavelength azR elR azT elT : ℝ)
    (mrh mrv mth mtv : ℕ) (i : Fin mrh × Fin mrv) (j : Fin mth × Fin mtv) :
    losChannelMatrix g d wavelength azR elR azT elT mrh mrv mth mtv i j =
      g * upaResponse d wavelength azR elR mrh mrv i *
        star (upaResponse d wavelength azT elT mth mtv j) := by
  rfl

/-- Every entry of `losChannelMatrix` has norm equal to `‖g‖`. -/
@[simp]
theorem norm_losChannelMatrix (g : ℂ) (d wavelength azR elR azT elT : ℝ)
    (mrh mrv mth mtv : ℕ) (i : Fin mrh × Fin mrv) (j : Fin mth × Fin mtv) :
    ‖losChannelMatrix g d wavelength azR elR azT elT mrh mrv mth mtv i j‖ = ‖g‖ := by
  rw [losChannelMatrix_apply, norm_mul, norm_mul, norm_star, norm_upaResponse, norm_upaResponse,
    mul_one, mul_one]

/-- Every entry of `losChannelMatrix` has squared modulus equal to `Complex.normSq g`. -/
@[simp]
theorem normSq_losChannelMatrix (g : ℂ) (d wavelength azR elR azT elT : ℝ)
    (mrh mrv mth mtv : ℕ) (i : Fin mrh × Fin mrv) (j : Fin mth × Fin mtv) :
    Complex.normSq (losChannelMatrix g d wavelength azR elR azT elT mrh mrv mth mtv i j) =
      Complex.normSq g := by
  rw [Complex.normSq_eq_norm_sq, norm_losChannelMatrix, Complex.normSq_eq_norm_sq]

/-- Outer-product (`Matrix.vecMulVec`) rank-one factorization of `losChannelMatrix` for any
splitting `c₁ * c₂ = g` of the complex path gain. -/
theorem losChannelMatrix_eq_vecMulVec {g c₁ c₂ : ℂ} (hc : c₁ * c₂ = g)
    (d wavelength azR elR azT elT : ℝ) (mrh mrv mth mtv : ℕ) :
    losChannelMatrix g d wavelength azR elR azT elT mrh mrv mth mtv =
      Matrix.vecMulVec
        (fun i ↦ c₁ * upaResponse d wavelength azR elR mrh mrv i)
        (fun j ↦ c₂ * star (upaResponse d wavelength azT elT mth mtv j)) := by
  ext i j
  simp only [losChannelMatrix_apply, Matrix.vecMulVec_apply, ← hc]
  ring

/-- A LoS MIMO channel matrix with zero path gain vanishes identically. -/
@[simp]
theorem losChannelMatrix_zero (d wavelength azR elR azT elT : ℝ) (mrh mrv mth mtv : ℕ) :
    losChannelMatrix 0 d wavelength azR elR azT elT mrh mrv mth mtv = 0 := by
  ext i j
  simp [losChannelMatrix_apply]

end LoSChannel

/-! ### 4. Unimodular Diagonal Phase-Shift Matrices -/

section UnimodularDiag

/-- A complex square matrix `Φ : Matrix n n ℂ` is unimodular diagonal if every diagonal entry
has unit norm (`‖Φ i i‖ = 1`) and all off-diagonal entries vanish (`i ≠ j → Φ i j = 0`). -/
def IsUnimodularDiag {n : Type*} (Φ : Matrix n n ℂ) : Prop :=
  (∀ i, ‖Φ i i‖ = 1) ∧ (∀ i j, i ≠ j → Φ i j = 0)

/-- Definitional unfolding of `IsUnimodularDiag`. -/
theorem isUnimodularDiag_def {n : Type*} (Φ : Matrix n n ℂ) :
    IsUnimodularDiag Φ = ((∀ i, ‖Φ i i‖ = 1) ∧ (∀ i j, i ≠ j → Φ i j = 0)) := by
  rfl

/-- Characterization of `IsUnimodularDiag` via diagonal unit-norm and off-diagonal vanishing
conditions. -/
theorem isUnimodularDiag_iff {n : Type*} (Φ : Matrix n n ℂ) :
    IsUnimodularDiag Φ ↔ (∀ i, ‖Φ i i‖ = 1) ∧ (∀ i j, i ≠ j → Φ i j = 0) :=
  Iff.rfl

/-- Diagonal entries of a unimodular diagonal matrix have unit norm. -/
theorem IsUnimodularDiag.norm_diag {n : Type*} {Φ : Matrix n n ℂ}
    (hΦ : IsUnimodularDiag Φ) (i : n) : ‖Φ i i‖ = 1 :=
  hΦ.1 i

/-- Off-diagonal entries of a unimodular diagonal matrix vanish. -/
theorem IsUnimodularDiag.off_diag {n : Type*} {Φ : Matrix n n ℂ}
    (hΦ : IsUnimodularDiag Φ) {i j : n} (hij : i ≠ j) : Φ i j = 0 :=
  hΦ.2 i j hij

/-- The identity matrix is unimodular diagonal. -/
@[simp]
theorem isUnimodularDiag_one {n : Type*} [DecidableEq n] :
    IsUnimodularDiag (1 : Matrix n n ℂ) :=
  ⟨fun i ↦ by simp, fun i j hij ↦ by simp [hij]⟩

/-- The product of two unimodular diagonal matrices is unimodular diagonal. -/
theorem IsUnimodularDiag.mul {n : Type*} [Fintype n]
    {Φ₁ Φ₂ : Matrix n n ℂ} (h₁ : IsUnimodularDiag Φ₁) (h₂ : IsUnimodularDiag Φ₂) :
    IsUnimodularDiag (Φ₁ * Φ₂) := by
  classical
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [norm_mul, h₁.norm_diag i, h₂.norm_diag i, mul_one]
    · intro k _ hki
      rw [h₁.off_diag hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro k _
    by_cases hik : i = k
    · subst hik
      rw [h₂.off_diag hij, mul_zero]
    · rw [h₁.off_diag hik, zero_mul]

/-- The conjugate transpose of a unimodular diagonal matrix is unimodular diagonal. -/
theorem IsUnimodularDiag.conjTranspose {n : Type*}
    {Φ : Matrix n n ℂ} (hΦ : IsUnimodularDiag Φ) :
    IsUnimodularDiag Φᴴ := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Matrix.conjTranspose_apply, norm_star, hΦ.norm_diag i]
  · rw [Matrix.conjTranspose_apply, hΦ.off_diag hij.symm, star_zero]

/-- Every unimodular diagonal matrix satisfies `Φ * Φᴴ = 1`. -/
theorem IsUnimodularDiag.mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix n n ℂ} (hΦ : IsUnimodularDiag Φ) :
    Φ * Φᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
    · rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hΦ.norm_diag i, one_pow, Complex.ofReal_one]
    · intro k _ hki
      rw [hΦ.off_diag hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.one_apply_ne hij, Finset.sum_eq_zero]
    intro k _
    by_cases hik : i = k
    · subst hik
      rw [Matrix.conjTranspose_apply, hΦ.off_diag (Ne.symm hij), star_zero, mul_zero]
    · rw [hΦ.off_diag hik, zero_mul]

/-- Every unimodular diagonal matrix satisfies `Φᴴ * Φ = 1`. -/
theorem IsUnimodularDiag.conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix n n ℂ} (hΦ : IsUnimodularDiag Φ) :
    Φᴴ * Φ = 1 := by
  simpa using hΦ.conjTranspose.mul_conjTranspose

/-- Diagonal phase-shift matrix `diag(exp (I * θ₁), ..., exp (I * θₙ))` parameterized by real
phase angles `θ : n → ℝ`. -/
def phaseShiftDiag {n : Type*} [DecidableEq n] (θ : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * θ i))

/-- Definitional unfolding of `phaseShiftDiag`. -/
theorem phaseShiftDiag_def {n : Type*} [DecidableEq n] (θ : n → ℝ) :
    phaseShiftDiag θ = Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * θ i)) := by
  rfl

/-- General entrywise evaluation of `phaseShiftDiag`. -/
theorem phaseShiftDiag_apply {n : Type*} [DecidableEq n] (θ : n → ℝ) (i j : n) :
    phaseShiftDiag θ i j = if i = j then Complex.exp (Complex.I * θ i) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Diagonal evaluation of `phaseShiftDiag`. -/
@[simp]
theorem phaseShiftDiag_apply_self {n : Type*} [DecidableEq n] (θ : n → ℝ) (i : n) :
    phaseShiftDiag θ i i = Complex.exp (Complex.I * θ i) :=
  Matrix.diagonal_apply_eq _ i

/-- Off-diagonal vanishing of `phaseShiftDiag`. -/
@[simp]
theorem phaseShiftDiag_apply_ne {n : Type*} [DecidableEq n] (θ : n → ℝ) {i j : n}
    (hij : i ≠ j) : phaseShiftDiag θ i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- Zero phase vector yields the identity matrix. -/
@[simp]
theorem phaseShiftDiag_zero {n : Type*} [DecidableEq n] :
    phaseShiftDiag (0 : n → ℝ) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Addition of phase vectors corresponds to matrix multiplication of `phaseShiftDiag`. -/
theorem phaseShiftDiag_add {n : Type*} [Fintype n] [DecidableEq n] (θ₁ θ₂ : n → ℝ) :
    phaseShiftDiag (θ₁ + θ₂) = phaseShiftDiag θ₁ * phaseShiftDiag θ₂ := by
  rw [phaseShiftDiag_def, phaseShiftDiag_def, phaseShiftDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Conjugate transpose of `phaseShiftDiag θ` negates the phase vector. -/
theorem phaseShiftDiag_conjTranspose {n : Type*} [DecidableEq n] (θ : n → ℝ) :
    (phaseShiftDiag θ)ᴴ = phaseShiftDiag (-θ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [← Complex.exp_conj]
  · simp [hij, Ne.symm hij]

/-- Every `phaseShiftDiag θ` is unimodular diagonal. -/
@[simp]
theorem isUnimodularDiag_phaseShiftDiag {n : Type*} [DecidableEq n] (θ : n → ℝ) :
    IsUnimodularDiag (phaseShiftDiag θ) := by
  rw [isUnimodularDiag_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ phaseShiftDiag_apply_ne θ hij⟩
  rw [phaseShiftDiag_apply_self]
  exact Complex.norm_exp_I_mul_ofReal (θ i)

/-- A square complex matrix is unimodular diagonal if and only if it is of the form
`phaseShiftDiag θ` for some phase vector `θ : n → ℝ`. -/
theorem isUnimodularDiag_iff_exists_phaseShiftDiag {n : Type*} [DecidableEq n]
    (Φ : Matrix n n ℂ) :
    IsUnimodularDiag Φ ↔ ∃ θ : n → ℝ, Φ = phaseShiftDiag θ := by
  refine ⟨fun hΦ ↦ ?_, ?_⟩
  · refine ⟨fun i ↦ Complex.arg (Φ i i), ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [phaseShiftDiag_apply_self, mul_comm, ← one_mul (Complex.exp _), ← Complex.ofReal_one,
        ← hΦ.norm_diag i, Complex.norm_mul_exp_arg_mul_I]
    · rw [phaseShiftDiag_apply_ne _ hij, hΦ.off_diag hij]
  · rintro ⟨θ, rfl⟩
    exact isUnimodularDiag_phaseShiftDiag θ

end UnimodularDiag

/-! ### 5. Single-Reflection RIS Channel and Coherent Phase Alignment -/

section SingleReflectChannel

/-- Effective SISO channel induced by a direct LoS link `g₀`, receiver-to-RIS channel `gR`,
RIS-to-transmitter channel `gT`, and reflection matrix `Φ`. -/
def singleReflectChannel {n : Type*} [Fintype n] (g₀ : ℂ) (gR gT : n → ℂ)
    (Φ : Matrix n n ℂ) : ℂ :=
  g₀ + ∑ i : n, star (gR i) * Φ i i * gT i

/-- Definitional unfolding of `singleReflectChannel`. -/
theorem singleReflectChannel_def {n : Type*} [Fintype n] (g₀ : ℂ) (gR gT : n → ℂ)
    (Φ : Matrix n n ℂ) :
    singleReflectChannel g₀ gR gT Φ = g₀ + ∑ i : n, star (gR i) * Φ i i * gT i := by
  rfl

/-- Evaluation of `singleReflectChannel` at a diagonal phase-shift matrix `phaseShiftDiag θ`. -/
theorem singleReflectChannel_phaseShiftDiag {n : Type*} [Fintype n] [DecidableEq n]
    (g₀ : ℂ) (gR gT : n → ℂ) (θ : n → ℝ) :
    singleReflectChannel g₀ gR gT (phaseShiftDiag θ) =
      g₀ + ∑ i : n, star (gR i) * Complex.exp (Complex.I * θ i) * gT i := by
  simp [singleReflectChannel_def]

/-- Action of a unimodular diagonal matrix `Φ` on a column vector `v`. -/
theorem mulVec_of_isUnimodularDiag {n : Type*} [Fintype n]
    {Φ : Matrix n n ℂ} (hΦ : IsUnimodularDiag Φ) (v : n → ℂ) (i : n) :
    (Φ *ᵥ v) i = Φ i i * v i := by
  classical
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single i]
  · intro j _ hji
    rw [hΦ.off_diag hji.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Matrix-vector dot-product representation `g₀ + dotProduct (star gR) (Φ *ᵥ gT)` for any
unimodular diagonal reflection matrix `Φ`. -/
theorem singleReflectChannel_eq_dotProduct {n : Type*} [Fintype n]
    (g₀ : ℂ) (gR gT : n → ℂ) {Φ : Matrix n n ℂ} (hΦ : IsUnimodularDiag Φ) :
    singleReflectChannel g₀ gR gT Φ = g₀ + dotProduct (star gR) (Φ *ᵥ gT) := by
  rw [singleReflectChannel_def, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_of_isUnimodularDiag hΦ, Pi.star_apply, mul_assoc]

/-- Coherent-combining upper bound `‖singleReflectChannel g₀ gR gT Φ‖ ≤ ‖g₀‖ + ∑ i, ‖gR i‖ * ‖gT i‖`
valid for any unimodular diagonal reflection matrix `Φ`. -/
theorem norm_singleReflectChannel_le {n : Type*} [Fintype n]
    (g₀ : ℂ) (gR gT : n → ℂ) {Φ : Matrix n n ℂ} (hΦ : IsUnimodularDiag Φ) :
    ‖singleReflectChannel g₀ gR gT Φ‖ ≤ ‖g₀‖ + ∑ i : n, ‖gR i‖ * ‖gT i‖ := by
  rw [singleReflectChannel_def]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_star, hΦ.norm_diag i, mul_one]

/-- Coherent phase-alignment RIS reflection matrix `optSingleReflectPhase g₀ gR gT`, aligning every
reflected path's phase with `Complex.arg g₀`. -/
def optSingleReflectPhase {n : Type*} [DecidableEq n] (g₀ : ℂ) (gR gT : n → ℂ) :
    Matrix n n ℂ :=
  phaseShiftDiag (fun i ↦ Complex.arg g₀ - Complex.arg (star (gR i)) - Complex.arg (gT i))

/-- Definitional unfolding of `optSingleReflectPhase`. -/
theorem optSingleReflectPhase_def {n : Type*} [DecidableEq n] (g₀ : ℂ) (gR gT : n → ℂ) :
    optSingleReflectPhase g₀ gR gT =
      phaseShiftDiag (fun i ↦ Complex.arg g₀ - Complex.arg (star (gR i)) - Complex.arg (gT i)) := by
  rfl

/-- Diagonal entry of `optSingleReflectPhase`. -/
@[simp]
theorem optSingleReflectPhase_apply_self {n : Type*} [DecidableEq n]
    (g₀ : ℂ) (gR gT : n → ℂ) (i : n) :
    optSingleReflectPhase g₀ gR gT i i =
      Complex.exp
        (Complex.I * ((Complex.arg g₀ - Complex.arg (star (gR i)) - Complex.arg (gT i) : ℝ) : ℂ)) :=
  phaseShiftDiag_apply_self _ i

/-- Off-diagonal vanishing of `optSingleReflectPhase`. -/
@[simp]
theorem optSingleReflectPhase_apply_ne {n : Type*} [DecidableEq n]
    (g₀ : ℂ) (gR gT : n → ℂ) {i j : n} (hij : i ≠ j) :
    optSingleReflectPhase g₀ gR gT i j = 0 :=
  phaseShiftDiag_apply_ne _ hij

/-- `optSingleReflectPhase g₀ gR gT` is unimodular diagonal. -/
@[simp]
theorem isUnimodularDiag_optSingleReflectPhase {n : Type*} [DecidableEq n]
    (g₀ : ℂ) (gR gT : n → ℂ) :
    IsUnimodularDiag (optSingleReflectPhase g₀ gR gT) :=
  isUnimodularDiag_phaseShiftDiag _

private lemma mul_exp_neg_arg_mul_I (z : ℂ) :
    z * Complex.exp (-(Complex.arg z : ℂ) * Complex.I) = ‖z‖ := by
  conv_lhs =>
    lhs
    rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero,
    mul_one]

/-- Exact attainment of the coherent-combining upper bound by `optSingleReflectPhase g₀ gR gT` for
all direct and reflected channel gains (including degenerate zero gains). -/
@[simp]
theorem norm_singleReflectChannel_optSingleReflectPhase {n : Type*} [Fintype n] [DecidableEq n]
    (g₀ : ℂ) (gR gT : n → ℂ) :
    ‖singleReflectChannel g₀ gR gT (optSingleReflectPhase g₀ gR gT)‖ =
      ‖g₀‖ + ∑ i : n, ‖gR i‖ * ‖gT i‖ := by
  have hterm : ∀ i : n,
      star (gR i) * optSingleReflectPhase g₀ gR gT i i * gT i =
        ((‖gR i‖ * ‖gT i‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg g₀ : ℂ) * Complex.I) := by
    intro i
    rw [optSingleReflectPhase_apply_self]
    have hexp :
        Complex.exp
            (Complex.I *
              ((Complex.arg g₀ - Complex.arg (star (gR i)) - Complex.arg (gT i) : ℝ) : ℂ)) =
          Complex.exp ((Complex.arg g₀ : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg (star (gR i)) : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg (gT i) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    calc
      star (gR i) *
          (Complex.exp ((Complex.arg g₀ : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg (star (gR i)) : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg (gT i) : ℂ) * Complex.I)) *
          gT i
        = (star (gR i) * Complex.exp (-(Complex.arg (star (gR i)) : ℂ) * Complex.I)) *
            (gT i * Complex.exp (-(Complex.arg (gT i) : ℂ) * Complex.I)) *
            Complex.exp ((Complex.arg g₀ : ℂ) * Complex.I) := by ring
      _ = ((‖star (gR i)‖ : ℂ) * (‖gT i‖ : ℂ)) *
            Complex.exp ((Complex.arg g₀ : ℂ) * Complex.I) := by
          rw [mul_exp_neg_arg_mul_I (star (gR i)), mul_exp_neg_arg_mul_I (gT i)]
      _ = ((‖gR i‖ * ‖gT i‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg g₀ : ℂ) * Complex.I) := by
          rw [norm_star, Complex.ofReal_mul]
  have hsum :
      singleReflectChannel g₀ gR gT (optSingleReflectPhase g₀ gR gT) =
        ((‖g₀‖ + ∑ i : n, ‖gR i‖ * ‖gT i‖ : ℝ) : ℂ) *
          Complex.exp ((Complex.arg g₀ : ℂ) * Complex.I) := by
    rw [singleReflectChannel_def]
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
    conv_lhs =>
      lhs
      rw [← Complex.norm_mul_exp_arg_mul_I g₀]
    rw [← add_mul, ← Complex.ofReal_add]
  rw [hsum, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg]
  exact add_nonneg (norm_nonneg g₀)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg (gR i)) (norm_nonneg (gT i)))

/-- Global optimality of `optSingleReflectPhase g₀ gR gT` among all unimodular diagonal phase-shift
matrices. -/
theorem norm_singleReflectChannel_le_optSingleReflectPhase {n : Type*} [Fintype n] [DecidableEq n]
    (g₀ : ℂ) (gR gT : n → ℂ) {Φ : Matrix n n ℂ} (hΦ : IsUnimodularDiag Φ) :
    ‖singleReflectChannel g₀ gR gT Φ‖ ≤
      ‖singleReflectChannel g₀ gR gT (optSingleReflectPhase g₀ gR gT)‖ := by
  rw [norm_singleReflectChannel_optSingleReflectPhase]
  exact norm_singleReflectChannel_le g₀ gR gT hΦ

end SingleReflectChannel

end PaperLib.InformationTheory

end
