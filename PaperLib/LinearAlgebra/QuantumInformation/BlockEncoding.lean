module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Quantum Block Encodings, Halmos Hermitian Dilation, Post-Selection, and Pure-State Fidelity

This module formalizes finite-dimensional unitary block encodings of complex and real matrices,
the explicit 1-ancilla Hermitian Halmos unitary dilation for Hermitian contractions, post-selection
vectors and success probabilities, pure-state quantum fidelity with Cauchy–Schwarz saturation, and
concrete positive and negative block-encoding witnesses on `Fin 2`.

## Main declarations

- `QuantumInformation.topLeftBlock`, `QuantumInformation.ancillaKetOp`,
  `QuantumInformation.ancillaLiftVec`: ancilla-conditioned top-left block extraction, isometric
  ancilla-preparation matrix $|a_0\rangle \otimes I_n$, coordinate zero-padded state lifting,
  and algebraic/Euclidean compression identities.
- `QuantumInformation.IsUnitaryBlockEncoding`, `QuantumInformation.IsRealUnitaryBlockEncoding`:
  predicates asserting that a unitary $U$ on $\ell^2(\iota \times n, \mathbb{C})$ encodes
  $\alpha^{-1} A$ in its `anc0` diagonal block for $\alpha > 0$, together with the
  subnormalization bounds $\|A_{\mathrm{top}}\| \le 1$ and $\|A\| \le \alpha$ in the Euclidean
  ($\ell^2$) operator norm (`Matrix.Norms.L2Operator`) and the real-matrix norm preservation
  identity $\|A.\mathrm{map}\,(\mathbb{R} \hookrightarrow \mathbb{C})\| = \|A\|$.
- `QuantumInformation.halmosBlockUnitary`,
  `QuantumInformation.l2_opNorm_le_one_imp_abs_eigenvalue_le_one`,
  `QuantumInformation.halmosBlockUnitary_mem_unitaryGroup`,
  `QuantumInformation.isUnitaryBlockEncoding_halmosBlockUnitary`: explicit 1-ancilla Hermitian
  Halmos block unitary $\begin{pmatrix} B & \sqrt{I - B^2} \\ \sqrt{I - B^2} & -B \end{pmatrix}$
  constructed via the continuous functional calculus, eigenvalue bound $|\mu| \le 1$ from
  $\|B\| \le 1$, unitarity, and unconditional block encoding of any Hermitian matrix $A$ at scale
  $\alpha \ge \|A\|$.
- `QuantumInformation.postSelectVec`, `QuantumInformation.postSelectProb`,
  `QuantumInformation.pureStateFidelity`: post-selected unnormalized output state and success
  probability, probability bounds and scaling formula, pure-state fidelity
  $|\langle u, v \rangle_{\mathbb{C}}|^2$, unnormalized radial formula, and Cauchy–Schwarz
  unit-phase saturation equivalence.
- `QuantumInformation.isUnitaryBlockEncoding_halmos_fin_two_witness`,
  `QuantumInformation.not_isUnitaryBlockEncoding_diag_two_zero_fin_two`: positive Hermitian
  block-encoding witness and negative subnormalization obstruction witness on `Fin 2`.

## References

- P. R. Halmos, *Normal dilations and extensions of operators*, Summa Brasil. Math. **2** (1950),
  125–134.
- A. Gilyén, Y. Su, G. H. Low, and N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*, Proc. 51st ACM STOC (2019), 193–204.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniv. ed.,
  Cambridge University Press (2010), §9.2.
* Krishnan Suresh, *Spectrally Corrected Polynomial Approximation for Quantum Singular Value
  Transformation*, arXiv:2603.03998 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QuantumInformation

section AncillaLifting

/-- Extract the $(a_0, a_0)$ diagonal $n \times n$ block of a matrix indexed by $\iota \times n$. -/
def topLeftBlock {ι n 𝕜 : Type*} (anc0 : ι) (U : Matrix (ι × n) (ι × n) 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ U (anc0, i) (anc0, j)

/-- Definitional matrix representation of `topLeftBlock`. -/
lemma topLeftBlock_def {ι n 𝕜 : Type*} (anc0 : ι) (U : Matrix (ι × n) (ι × n) 𝕜) :
    topLeftBlock anc0 U = Matrix.of fun i j ↦ U (anc0, i) (anc0, j) :=
  rfl

/-- Entrywise evaluation of `topLeftBlock`. -/
@[simp, grind =]
lemma topLeftBlock_apply {ι n 𝕜 : Type*} (anc0 : ι) (U : Matrix (ι × n) (ι × n) 𝕜) (i j : n) :
    topLeftBlock anc0 U i j = U (anc0, i) (anc0, j) :=
  rfl

/-- The $(a_0, a_0)$ block of the identity matrix is the identity matrix. -/
@[simp]
lemma topLeftBlock_one {ι n 𝕜 : Type*} [DecidableEq ι] [DecidableEq n] [Zero 𝕜] [One 𝕜]
    (anc0 : ι) :
    topLeftBlock anc0 (1 : Matrix (ι × n) (ι × n) 𝕜) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Block extraction commutes with scalar multiplication. -/
lemma topLeftBlock_smul {ι n R 𝕜 : Type*} [SMul R 𝕜] (anc0 : ι) (c : R)
    (U : Matrix (ι × n) (ι × n) 𝕜) :
    topLeftBlock anc0 (c • U) = c • topLeftBlock anc0 U :=
  rfl

/-- Block extraction commutes with conjugate transposition. -/
lemma topLeftBlock_conjTranspose {ι n 𝕜 : Type*} [Star 𝕜] (anc0 : ι)
    (U : Matrix (ι × n) (ι × n) 𝕜) :
    topLeftBlock anc0 Uᴴ = (topLeftBlock anc0 U)ᴴ :=
  rfl

/-- Block extraction preserves matrix Hermiticity. -/
lemma isHermitian_topLeftBlock {ι n 𝕜 : Type*} [Star 𝕜] {anc0 : ι}
    {U : Matrix (ι × n) (ι × n) 𝕜} (hU : U.IsHermitian) :
    (topLeftBlock anc0 U).IsHermitian := by
  rw [Matrix.IsHermitian, ← topLeftBlock_conjTranspose, hU.eq]

/-- Block extraction commutes with entrywise maps. -/
lemma topLeftBlock_map {ι n 𝕜 𝕜' : Type*} (anc0 : ι) (U : Matrix (ι × n) (ι × n) 𝕜)
    (f : 𝕜 → 𝕜') :
    topLeftBlock anc0 (U.map f) = (topLeftBlock anc0 U).map f :=
  rfl

/-- The isometric ancilla-lifting matrix $|a_0\rangle \otimes I_n$ from $n$-indexed vectors to
$(\iota \times n)$-indexed vectors, placing $1$ at $((a_0, j), j)$ and $0$ elsewhere. -/
def ancillaKetOp {ι n 𝕜 : Type*} [DecidableEq ι] [DecidableEq n] [Zero 𝕜] [One 𝕜]
    (anc0 : ι) : Matrix (ι × n) n 𝕜 :=
  Matrix.of fun p j ↦ if p.1 = anc0 ∧ p.2 = j then 1 else 0

/-- Definitional matrix representation of `ancillaKetOp`. -/
lemma ancillaKetOp_def {ι n 𝕜 : Type*} [DecidableEq ι] [DecidableEq n] [Zero 𝕜] [One 𝕜]
    (anc0 : ι) :
    ancillaKetOp (𝕜 := 𝕜) (n := n) anc0 =
      Matrix.of fun p j ↦ if p.1 = anc0 ∧ p.2 = j then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `ancillaKetOp`. -/
@[simp, grind =]
lemma ancillaKetOp_apply {ι n 𝕜 : Type*} [DecidableEq ι] [DecidableEq n] [Zero 𝕜] [One 𝕜]
    (anc0 : ι) (p : ι × n) (j : n) :
    (ancillaKetOp anc0 : Matrix (ι × n) n 𝕜) p j = if p.1 = anc0 ∧ p.2 = j then 1 else 0 :=
  rfl

/-- Zero-padded coordinate lifting $v \mapsto |a_0\rangle \otimes v$ on $\iota \times n$. -/
def ancillaLiftVec {ι n 𝕜 : Type*} [DecidableEq ι] [Zero 𝕜] (anc0 : ι) (v : n → 𝕜) :
    ι × n → 𝕜 :=
  fun p ↦ if p.1 = anc0 then v p.2 else 0

/-- Definitional expansion of `ancillaLiftVec`. -/
lemma ancillaLiftVec_def {ι n 𝕜 : Type*} [DecidableEq ι] [Zero 𝕜] (anc0 : ι) (v : n → 𝕜) :
    ancillaLiftVec anc0 v = fun p ↦ if p.1 = anc0 then v p.2 else 0 :=
  rfl

/-- Coordinate evaluation of `ancillaLiftVec`. -/
@[simp, grind =]
lemma ancillaLiftVec_apply {ι n 𝕜 : Type*} [DecidableEq ι] [Zero 𝕜] (anc0 : ι) (v : n → 𝕜)
    (p : ι × n) :
    ancillaLiftVec anc0 v p = if p.1 = anc0 then v p.2 else 0 :=
  rfl

/-- On the `anc0` ancilla slice, `ancillaLiftVec anc0 v` recovers `v`. -/
lemma ancillaLiftVec_apply_same {ι n 𝕜 : Type*} [DecidableEq ι] [Zero 𝕜] (anc0 : ι) (v : n → 𝕜)
    (i : n) :
    ancillaLiftVec anc0 v (anc0, i) = v i := by
  simp

/-- Away from the `anc0` ancilla slice, `ancillaLiftVec anc0 v` vanishes. -/
lemma ancillaLiftVec_apply_of_ne {ι n 𝕜 : Type*} [DecidableEq ι] [Zero 𝕜] {anc0 : ι}
    (v : n → 𝕜) {p : ι × n} (hp : p.1 ≠ anc0) :
    ancillaLiftVec anc0 v p = 0 := by
  simp [hp]

/-- Matrix-vector multiplication by `ancillaKetOp anc0` coincides with `ancillaLiftVec anc0`. -/
lemma ancillaKetOp_mulVec {ι n 𝕜 : Type*} [Fintype n] [DecidableEq ι] [DecidableEq n]
    [NonAssocSemiring 𝕜] (anc0 : ι) (v : n → 𝕜) :
    (ancillaKetOp anc0 : Matrix (ι × n) n 𝕜) *ᵥ v = ancillaLiftVec anc0 v := by
  ext p
  rw [Matrix.mulVec, dotProduct]
  by_cases hp : p.1 = anc0
  · simp [ancillaKetOp_apply, ancillaLiftVec_apply, hp]
  · simp [ancillaKetOp_apply, ancillaLiftVec_apply, hp]

/-- Multiplying a lifted vector on the left by `(ancillaKetOp anc0)ᴴ` extracts its `anc0`
slice. -/
lemma conjTranspose_ancillaKetOp_mulVec {ι n 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] [NonAssocSemiring 𝕜] [StarRing 𝕜] (anc0 : ι) (w : ι × n → 𝕜) (i : n) :
    ((ancillaKetOp anc0 : Matrix (ι × n) n 𝕜)ᴴ *ᵥ w) i = w (anc0, i) := by
  rw [Matrix.mulVec, dotProduct]
  trans ∑ p : ι × n, if p = (anc0, i) then w (anc0, i) else 0
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.conjTranspose_apply, ancillaKetOp_apply]
    by_cases hp : p = (anc0, i)
    · subst hp
      simp
    · have hcond : ¬ (p.1 = anc0 ∧ p.2 = i) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [hp, hcond]
  · simp

/-- Compressing `U` by `ancillaKetOp anc0` yields `topLeftBlock anc0 U`. -/
theorem conjTranspose_ancillaKetOp_mul_mul_ancillaKetOp {ι n 𝕜 : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype n] [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜]
    (anc0 : ι) (U : Matrix (ι × n) (ι × n) 𝕜) :
    (ancillaKetOp anc0 : Matrix (ι × n) n 𝕜)ᴴ * U * ancillaKetOp anc0 = topLeftBlock anc0 U := by
  ext i j
  rw [Matrix.mul_apply]
  trans ∑ q : ι × n,
      if q = (anc0, j) then ((ancillaKetOp anc0 : Matrix (ι × n) n 𝕜)ᴴ * U) i (anc0, j) else 0
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ancillaKetOp_apply]
    by_cases hq : q = (anc0, j)
    · subst hq
      simp
    · have hcond : ¬ (q.1 = anc0 ∧ q.2 = j) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
      simp [hq, hcond]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply,
      Matrix.conjTranspose_apply, ancillaKetOp_apply, topLeftBlock_apply]
    trans ∑ p : ι × n, if p = (anc0, i) then U (anc0, i) (anc0, j) else 0
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p = (anc0, i)
      · subst hp
        simp
      · have hcond : ¬ (p.1 = anc0 ∧ p.2 = i) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
        simp [hp, hcond]
    · simp

/-- The ancilla-lifting matrix is an isometry: `(ancillaKetOp anc0)ᴴ * ancillaKetOp anc0 = 1`. -/
theorem conjTranspose_ancillaKetOp_mul_ancillaKetOp {ι n 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜] (anc0 : ι) :
    (ancillaKetOp (n := n) (𝕜 := 𝕜) anc0)ᴴ * ancillaKetOp (n := n) (𝕜 := 𝕜) anc0 = 1 := by
  have h :=
    conjTranspose_ancillaKetOp_mul_mul_ancillaKetOp (𝕜 := 𝕜) anc0
      (1 : Matrix (ι × n) (ι × n) 𝕜)
  simpa using h

/-- Coordinate lifting preserves the Euclidean $\ell^2$ norm. -/
theorem norm_toLp_ancillaLiftVec {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (anc0 : ι) (b : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (ancillaLiftVec anc0 b.ofLp)‖ = ‖b‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hsum :
      (∑ i : ι, ∑ j : n, ‖ancillaLiftVec anc0 b.ofLp (i, j)‖ ^ 2) =
        ∑ i : ι, if i = anc0 then ∑ j : n, ‖b.ofLp j‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = anc0
    · simp [hi]
    · simp [hi]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Applying `ancillaKetOp anc0` to a vector `b : EuclideanSpace ℂ n` preserves the Euclidean
$\ell^2$ norm. -/
theorem norm_toLp_ancillaKetOp_mulVec {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (anc0 : ι) (b : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 ((ancillaKetOp anc0 : Matrix (ι × n) n ℂ) *ᵥ b)‖ = ‖b‖ := by
  rw [show (b : n → ℂ) = b.ofLp from rfl, ancillaKetOp_mulVec]
  exact norm_toLp_ancillaLiftVec anc0 b

/-- On the `anc0` slice, `U *ᵥ (ancillaKetOp anc0 *ᵥ b)` agrees with `(topLeftBlock anc0 U) *ᵥ b`.
-/
lemma mulVec_ancillaKetOp_apply_same {ι n 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] [NonAssocSemiring 𝕜] (anc0 : ι) (U : Matrix (ι × n) (ι × n) 𝕜)
    (v : n → 𝕜) (i : n) :
    (U *ᵥ ((ancillaKetOp anc0 : Matrix (ι × n) n 𝕜) *ᵥ v)) (anc0, i) =
      (topLeftBlock anc0 U *ᵥ v) i := by
  rw [ancillaKetOp_mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Fintype.sum_prod_type]
  have hslice :
      (∑ a : ι, ∑ j : n, U (anc0, i) (a, j) * ancillaLiftVec anc0 v (a, j)) =
        ∑ a : ι, if a = anc0 then ∑ j : n, topLeftBlock anc0 U i j * v j else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a = anc0
    · subst ha
      simp [topLeftBlock_apply]
    · simp [ha]
  rw [hslice]
  simp

/-- The Euclidean operator of `topLeftBlock anc0 U` agrees with applying `U` to the ancilla-lifted
state and projecting back via `(ancillaKetOp anc0)ᴴ`. -/
theorem toEuclideanLin_topLeftBlock_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (anc0 : ι) (U : Matrix (ι × n) (ι × n) ℂ) (b : EuclideanSpace ℂ n) :
    (topLeftBlock anc0 U).toEuclideanLin b =
      WithLp.toLp 2 ((ancillaKetOp anc0 : Matrix (ι × n) n ℂ)ᴴ *ᵥ
        (U *ᵥ ((ancillaKetOp anc0 : Matrix (ι × n) n ℂ) *ᵥ b))) := by
  ext i
  simp only [conjTranspose_ancillaKetOp_mulVec, mulVec_ancillaKetOp_apply_same]
  rfl

/-- Coordinatewise identification of `(topLeftBlock anc0 U).toEuclideanLin b` with the
`anc0`-slice compression `(ancillaKetOp anc0)ᴴ *ᵥ (U *ᵥ (ancillaKetOp anc0 *ᵥ b))`. -/
lemma toEuclideanLin_topLeftBlock_apply {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (anc0 : ι) (U : Matrix (ι × n) (ι × n) ℂ) (b : EuclideanSpace ℂ n)
    (i : n) :
    ((topLeftBlock anc0 U).toEuclideanLin b).ofLp i =
      ((ancillaKetOp anc0 : Matrix (ι × n) n ℂ)ᴴ *ᵥ
        (U *ᵥ ((ancillaKetOp anc0 : Matrix (ι × n) n ℂ) *ᵥ b))) i := by
  rw [toEuclideanLin_topLeftBlock_eq, WithLp.ofLp_toLp]

end AncillaLifting

section BlockEncoding

/-- A unitary matrix $U$ on $\ell^2(\iota \times n, \mathbb{C})$ is an $(\alpha, a_0)$-unitary
block encoding of $A \in \mathrm{Mat}_{n \times n}(\mathbb{C})$ if $\alpha > 0$, $U$ is unitary,
and the `anc0` diagonal block of $U$ equals $\alpha^{-1} A$. -/
def IsUnitaryBlockEncoding {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (A : Matrix n n ℂ) (α : ℝ) : Prop :=
  0 < α ∧ U ∈ Matrix.unitaryGroup (ι × n) ℂ ∧ topLeftBlock anc0 U = ((α⁻¹ : ℝ) : ℂ) • A

/-- Definitional expansion of `IsUnitaryBlockEncoding`. -/
lemma isUnitaryBlockEncoding_def {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (A : Matrix n n ℂ) (α : ℝ) :
    IsUnitaryBlockEncoding U anc0 A α =
      (0 < α ∧ U ∈ Matrix.unitaryGroup (ι × n) ℂ ∧ topLeftBlock anc0 U = ((α⁻¹ : ℝ) : ℂ) • A) :=
  rfl

/-- Unfolding characterization of `IsUnitaryBlockEncoding`. -/
@[simp, grind =]
lemma isUnitaryBlockEncoding_iff {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (A : Matrix n n ℂ) (α : ℝ) :
    IsUnitaryBlockEncoding U anc0 A α ↔
      0 < α ∧ U ∈ Matrix.unitaryGroup (ι × n) ℂ ∧ topLeftBlock anc0 U = ((α⁻¹ : ℝ) : ℂ) • A :=
  Iff.rfl

/-- Positivity of the subnormalization factor $\alpha > 0$ of a unitary block encoding. -/
lemma IsUnitaryBlockEncoding.pos_alpha {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ} {α : ℝ}
    (h : IsUnitaryBlockEncoding U anc0 A α) :
    0 < α :=
  h.1

/-- Unitarity of the ambient matrix $U$ in a unitary block encoding. -/
lemma IsUnitaryBlockEncoding.mem_unitaryGroup {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ}
    {α : ℝ} (h : IsUnitaryBlockEncoding U anc0 A α) :
    U ∈ Matrix.unitaryGroup (ι × n) ℂ :=
  h.2.1

/-- The `anc0` diagonal block of $U$ equals $\alpha^{-1} A$. -/
lemma IsUnitaryBlockEncoding.topLeftBlock_eq {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ}
    {α : ℝ} (h : IsUnitaryBlockEncoding U anc0 A α) :
    topLeftBlock anc0 U = ((α⁻¹ : ℝ) : ℂ) • A :=
  h.2.2

/-- Rescaling the `anc0` block of $U$ by $\alpha$ recovers $A$. -/
lemma IsUnitaryBlockEncoding.scale_topLeftBlock_eq {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ}
    {α : ℝ} (h : IsUnitaryBlockEncoding U anc0 A α) :
    (α : ℂ) • topLeftBlock anc0 U = A := by
  have hα : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos_alpha.ne'
  rw [h.topLeftBlock_eq, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hα, one_smul]

/-- Unitary block encoding of a real matrix $A \in \mathrm{Mat}_{n \times n}(\mathbb{R})$ viewed in
$\mathrm{Mat}_{n \times n}(\mathbb{C})$. -/
def IsRealUnitaryBlockEncoding {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (A : Matrix n n ℝ)
    (α : ℝ) : Prop :=
  IsUnitaryBlockEncoding U anc0 (A.map Complex.ofReal) α

/-- Definitional expansion of `IsRealUnitaryBlockEncoding`. -/
lemma isRealUnitaryBlockEncoding_def {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (A : Matrix n n ℝ) (α : ℝ) :
    IsRealUnitaryBlockEncoding U anc0 A α =
      IsUnitaryBlockEncoding U anc0 (A.map Complex.ofReal) α :=
  rfl

/-- Unfolding characterization of `IsRealUnitaryBlockEncoding`. -/
@[simp, grind =]
lemma isRealUnitaryBlockEncoding_iff {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (A : Matrix n n ℝ) (α : ℝ) :
    IsRealUnitaryBlockEncoding U anc0 A α ↔
      IsUnitaryBlockEncoding U anc0 (A.map Complex.ofReal) α :=
  Iff.rfl

/-- Positivity of the subnormalization factor $\alpha > 0$ of a real unitary block encoding. -/
lemma IsRealUnitaryBlockEncoding.pos_alpha {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℝ} {α : ℝ}
    (h : IsRealUnitaryBlockEncoding U anc0 A α) :
    0 < α :=
  h.1

/-- Unitarity of the ambient matrix $U$ in a real unitary block encoding. -/
lemma IsRealUnitaryBlockEncoding.mem_unitaryGroup {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℝ}
    {α : ℝ} (h : IsRealUnitaryBlockEncoding U anc0 A α) :
    U ∈ Matrix.unitaryGroup (ι × n) ℂ :=
  h.2.1

/-- The `anc0` diagonal block of $U$ equals $\alpha^{-1} A.\mathrm{map}\,(\mathbb{R}
\hookrightarrow \mathbb{C})$. -/
lemma IsRealUnitaryBlockEncoding.topLeftBlock_eq {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℝ}
    {α : ℝ} (h : IsRealUnitaryBlockEncoding U anc0 A α) :
    topLeftBlock anc0 U = ((α⁻¹ : ℝ) : ℂ) • A.map Complex.ofReal :=
  h.2.2

/-- A unitary matrix acts isometrically on `EuclideanSpace ℂ m`. -/
theorem norm_toEuclideanLin_eq_of_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (v : EuclideanSpace ℂ m) :
    ‖U.toEuclideanLin v‖ = ‖v‖ := by
  have hiso := (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩).norm_map v
  simpa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply] using hiso

/-- **Block contraction bound**: every ancilla diagonal block of a unitary matrix has $\ell^2$
operator norm at most $1$. -/
theorem l2_opNorm_topLeftBlock_le_one {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} (hU : U ∈ Matrix.unitaryGroup (ι × n) ℂ)
    (anc0 : ι) :
    ‖topLeftBlock anc0 U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ ?_
  rw [one_mul]
  change ‖(topLeftBlock anc0 U).toEuclideanLin b‖ ≤ ‖b‖
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let v : EuclideanSpace ℂ (ι × n) := WithLp.toLp 2 (ancillaLiftVec anc0 b.ofLp)
  have hvnorm : ‖U.toEuclideanLin v‖ = ‖b‖ := by
    rw [norm_toEuclideanLin_eq_of_mem_unitaryGroup hU v]
    exact norm_toLp_ancillaLiftVec anc0 b
  calc
    ‖(topLeftBlock anc0 U).toEuclideanLin b‖ ^ 2
      = ∑ i : n, ‖((topLeftBlock anc0 U).toEuclideanLin b).ofLp i‖ ^ 2 :=
          EuclideanSpace.norm_sq_eq _
    _ = ∑ i : n, ‖(U *ᵥ v.ofLp) (anc0, i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [toEuclideanLin_topLeftBlock_apply, conjTranspose_ancillaKetOp_mulVec,
            ancillaKetOp_mulVec]
    _ ≤ ∑ a : ι, ∑ i : n, ‖(U *ᵥ v.ofLp) (a, i)‖ ^ 2 := by
          refine Finset.single_le_sum (f := fun a : ι ↦ ∑ i : n, ‖(U *ᵥ v.ofLp) (a, i)‖ ^ 2)
            (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ anc0)
    _ = ‖U.toEuclideanLin v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          rfl
    _ = ‖b‖ ^ 2 := by rw [hvnorm]

/-- **Subnormalization bound**: if $U$ is an $(\alpha, a_0)$-unitary block encoding of $A$, then
$\|A\| \le \alpha$ in the Euclidean ($\ell^2$) operator norm. -/
theorem IsUnitaryBlockEncoding.l2_opNorm_le {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ} {α : ℝ}
    (h : IsUnitaryBlockEncoding U anc0 A α) :
    ‖A‖ ≤ α := by
  have hblk : ‖topLeftBlock anc0 U‖ ≤ 1 := l2_opNorm_topLeftBlock_le_one h.mem_unitaryGroup anc0
  rw [h.topLeftBlock_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h.pos_alpha)] at hblk
  exact (inv_mul_le_one₀ h.pos_alpha).mp hblk

/-- Embedding a real matrix $A \in \mathrm{Mat}_{m \times n}(\mathbb{R})$ into
$\mathrm{Mat}_{m \times n}(\mathbb{C})$ preserves the Euclidean ($\ell^2$) operator norm. -/
theorem l2_opNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (z.ofLp j).re)
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (z.ofLp j).im)
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, x, y, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have himg (i : m) :
        ((A.map Complex.ofReal).toEuclideanLin z).ofLp i =
          ((A.toEuclideanLin x).ofLp i : ℂ) + Complex.I * ((A.toEuclideanLin y).ofLp i : ℂ) := by
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Matrix.map_apply, x, y, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzj : z.ofLp j = ((z.ofLp j).re : ℂ) + Complex.I * ((z.ofLp j).im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im (z.ofLp j)).symm
      conv_lhs => rw [hzj]
      ring
    have hout :
        ‖(A.map Complex.ofReal).toEuclideanLin z‖ ^ 2 =
          ‖A.toEuclideanLin x‖ ^ 2 + ‖A.toEuclideanLin y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [himg i, Complex.sq_norm, Complex.normSq_apply]
      have hre :
          (((A.toEuclideanLin x).ofLp i : ℂ) + Complex.I * ((A.toEuclideanLin y).ofLp i : ℂ)).re =
            (A.toEuclideanLin x).ofLp i := by
        simp
      have him :
          (((A.toEuclideanLin x).ofLp i : ℂ) + Complex.I * ((A.toEuclideanLin y).ofLp i : ℂ)).im =
            (A.toEuclideanLin y).ofLp i := by
        simp
      rw [hre, him, sq, sq]
    have hxle : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
      simpa [Matrix.toLpLin_apply] using A.l2_opNorm_mulVec x
    have hyle : ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := by
      simpa [Matrix.toLpLin_apply] using A.l2_opNorm_mulVec y
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    calc
      ‖((Matrix.toEuclideanLin (A.map Complex.ofReal)).toContinuousLinearMap z)‖ ^ 2
        = ‖(A.map Complex.ofReal).toEuclideanLin z‖ ^ 2 := rfl
      _ = ‖A.toEuclideanLin x‖ ^ 2 + ‖A.toEuclideanLin y‖ ^ 2 := hout
      _ ≤ (‖A‖ * ‖x‖) ^ 2 + (‖A‖ * ‖y‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) hxle 2)
              (pow_le_pow_left₀ (norm_nonneg _) hyle 2)
      _ = ‖A‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = (‖A‖ * ‖z‖) ^ 2 := by rw [← hz]; ring
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A.map Complex.ofReal)) fun x ↦ ?_
    let xc : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (x.ofLp j : ℂ))
    have hxnorm : ‖xc‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, xc]
    have hout : ‖A.toEuclideanLin x‖ = ‖(A.map Complex.ofReal).toEuclideanLin xc‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq :
          ((A.map Complex.ofReal).toEuclideanLin xc).ofLp i =
            ((A.toEuclideanLin x).ofLp i : ℂ) := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, xc]
      rw [heq, Complex.norm_real]
    calc
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖
        = ‖A.toEuclideanLin x‖ := rfl
      _ = ‖(A.map Complex.ofReal).toEuclideanLin xc‖ := hout
      _ ≤ ‖A.map Complex.ofReal‖ * ‖xc‖ := by
            simpa [Matrix.toLpLin_apply] using (A.map Complex.ofReal).l2_opNorm_mulVec xc
      _ = ‖A.map Complex.ofReal‖ * ‖x‖ := by rw [hxnorm]

/-- Subnormalization bound for a real matrix block-encoded via `A.map Complex.ofReal`. -/
theorem IsUnitaryBlockEncoding.l2_opNorm_real_le {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℝ}
    {α : ℝ} (h : IsUnitaryBlockEncoding U anc0 (A.map Complex.ofReal) α) :
    ‖A‖ ≤ α := by
  simpa [l2_opNorm_map_ofReal A] using h.l2_opNorm_le

/-- Subnormalization bound for `IsRealUnitaryBlockEncoding`: $\|A\| \le \alpha$ in the real
Euclidean ($\ell^2$) operator norm. -/
theorem IsRealUnitaryBlockEncoding.l2_opNorm_le {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℝ}
    {α : ℝ} (h : IsRealUnitaryBlockEncoding U anc0 A α) :
    ‖A‖ ≤ α :=
  IsUnitaryBlockEncoding.l2_opNorm_real_le h

end BlockEncoding

section HalmosBlockEncoding

/-- Explicit 1-ancilla Hermitian Halmos unitary dilation of a complex square matrix $B$:
$\begin{pmatrix} B & S \\ S & -B \end{pmatrix}$ where
$S = \sqrt{\max(0, I - B^2)}$ is computed via the continuous functional calculus. -/
noncomputable def halmosBlockUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  let S : Matrix n n ℂ := cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x ^ 2))) B
  Matrix.of fun p q ↦
    if p.1 = 0 then (if q.1 = 0 then B p.2 q.2 else S p.2 q.2)
    else (if q.1 = 0 then S p.2 q.2 else -B p.2 q.2)

/-- Definitional block matrix formula for `halmosBlockUnitary`. -/
lemma halmosBlockUnitary_def {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    halmosBlockUnitary B =
      let S : Matrix n n ℂ := cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x ^ 2))) B
      Matrix.of fun p q ↦
        if p.1 = 0 then (if q.1 = 0 then B p.2 q.2 else S p.2 q.2)
        else (if q.1 = 0 then S p.2 q.2 else -B p.2 q.2) :=
  rfl

/-- Top-left block entry of `halmosBlockUnitary B`. -/
@[simp, grind =]
lemma halmosBlockUnitary_apply_zero_zero {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (i j : n) :
    halmosBlockUnitary B (0, i) (0, j) = B i j :=
  rfl

/-- Top-right block entry of `halmosBlockUnitary B`. -/
@[simp, grind =]
lemma halmosBlockUnitary_apply_zero_one {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (i j : n) :
    halmosBlockUnitary B (0, i) (1, j) =
      cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x ^ 2))) B i j :=
  rfl

/-- Bottom-left block entry of `halmosBlockUnitary B`. -/
@[simp, grind =]
lemma halmosBlockUnitary_apply_one_zero {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (i j : n) :
    halmosBlockUnitary B (1, i) (0, j) =
      cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x ^ 2))) B i j :=
  rfl

/-- Bottom-right block entry of `halmosBlockUnitary B`. -/
@[simp, grind =]
lemma halmosBlockUnitary_apply_one_one {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (i j : n) :
    halmosBlockUnitary B (1, i) (1, j) = -B i j :=
  rfl

/-- The $(0, 0)$ ancilla block of `halmosBlockUnitary B` is `B`. -/
@[simp]
lemma topLeftBlock_halmosBlockUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) :
    topLeftBlock (0 : Fin 2) (halmosBlockUnitary B) = B := by
  ext i j
  rfl

/-- If $B$ is Hermitian, then its Halmos block matrix `halmosBlockUnitary B` is Hermitian. -/
theorem halmosBlockUnitary_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    (halmosBlockUnitary B).IsHermitian := by
  let S : Matrix n n ℂ := cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x ^ 2))) B
  have hS : S.IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr
      (cfc_predicate (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x ^ 2))) B)
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b
  · simp [hB.apply]
  · simpa [S] using hS.apply i j
  · simpa [S] using hS.apply i j
  · simp [hB.apply]

/-- Every real eigenvalue $\mu \in \mathrm{spec}_{\mathbb{R}}(B)$ of a Hermitian matrix $B$
satisfies $|\mu| \le \|B\|$ in the Euclidean ($\ell^2$) operator norm. -/
theorem abs_le_l2_opNorm_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) {μ : ℝ} (hμ : μ ∈ spectrum ℝ B) :
    |μ| ≤ ‖B‖ := by
  rw [hB.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  let v : EuclideanSpace ℂ n := hB.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.norm_eq_one i
  have heig : B *ᵥ v.ofLp = (hB.eigenvalues i : ℂ) • v.ofLp := by
    simpa [v, RCLike.real_smul_eq_coe_smul] using hB.mulVec_eigenvectorBasis i
  have hbound : ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ≤ ‖B‖ * ‖v‖ := B.l2_opNorm_mulVec v
  have hnorm : ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ = |hB.eigenvalues i| := by
    rw [heig]
    change ‖((hB.eigenvalues i : ℝ) : ℂ) • v‖ = |hB.eigenvalues i|
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv1, mul_one]
  simpa [hnorm, hv1] using hbound

/-- **Spectral contraction bound**: if $B \in \mathrm{Mat}_{n \times n}(\mathbb{C})$ is Hermitian
with $\|B\| \le 1$ in the Euclidean ($\ell^2$) operator norm, then every eigenvalue
$\mu \in \mathrm{spec}_{\mathbb{R}}(B)$ satisfies $|\mu| \le 1$. -/
theorem l2_opNorm_le_one_imp_abs_eigenvalue_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hnorm : ‖B‖ ≤ 1) :
    ∀ μ ∈ spectrum ℝ B, |μ| ≤ 1 :=
  fun _ hμ ↦ (abs_le_l2_opNorm_of_mem_spectrum hB hμ).trans hnorm

/-- A Hermitian contraction $B$ ($\|B\| \le 1$) and $S = \sqrt{I - B^2}$ satisfy
$B^2 + S^2 = I$. -/
theorem sq_add_sq_cfc_sqrt_one_sub_sq {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hnorm : ‖B‖ ≤ 1) :
    B ^ 2 + (cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x ^ 2))) B) ^ 2 = 1 := by
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (max 0 (1 - x ^ 2))
  have hcont_f : ContinuousOn f (spectrum ℝ B) := B.finite_real_spectrum.continuousOn f
  have hcont_sq : ContinuousOn (fun x : ℝ ↦ x ^ 2) (spectrum ℝ B) :=
    B.finite_real_spectrum.continuousOn _
  have hcont_ff : ContinuousOn (fun x : ℝ ↦ f x * f x) (spectrum ℝ B) :=
    B.finite_real_spectrum.continuousOn _
  have hS2 : (cfc f B) ^ 2 = cfc (fun x : ℝ ↦ f x * f x) B := by
    rw [pow_two, ← cfc_mul f f B hcont_f hcont_f]
  have hB2 : B ^ 2 = cfc (fun x : ℝ ↦ x ^ 2) B :=
    (cfc_pow_id B 2 hB.isSelfAdjoint).symm
  rw [hB2, hS2, ← cfc_add B (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ f x * f x) hcont_sq hcont_ff]
  have hcongr : cfc (fun x : ℝ ↦ x ^ 2 + f x * f x) B = cfc (fun _ : ℝ ↦ (1 : ℝ)) B := by
    refine cfc_congr fun μ hμ ↦ ?_
    have hμabs : |μ| ≤ 1 := l2_opNorm_le_one_imp_abs_eigenvalue_le_one hB hnorm μ hμ
    have hμsq : μ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg μ]
    have hnonneg : 0 ≤ 1 - μ ^ 2 := sub_nonneg.mpr hμsq
    have hmax : max 0 (1 - μ ^ 2) = 1 - μ ^ 2 := max_eq_right hnonneg
    dsimp [f]
    rw [hmax, Real.mul_self_sqrt hnonneg]
    ring
  rw [hcongr, cfc_const_one ℝ B]

/-- For any Hermitian contraction $B$ ($\|B\| \le 1$), the Halmos block matrix squares to the
identity: `(halmosBlockUnitary B) * (halmosBlockUnitary B) = 1`. -/
theorem halmosBlockUnitary_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hnorm : ‖B‖ ≤ 1) :
    halmosBlockUnitary B * halmosBlockUnitary B = 1 := by
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (max 0 (1 - x ^ 2))
  let S : Matrix n n ℂ := cfc f B
  have hcomm : B * S = S * B := by
    rw [hB.mul_cfc f, hB.cfc_mul f]
    exact cfc_congr fun x _ ↦ mul_comm x (f x)
  have hsq : B * B + S * S = 1 := by
    simpa [← pow_two, S, f] using sq_add_sq_cfc_sqrt_one_sub_sq hB hnorm
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by
    rcases a with ⟨_ | _ | _, ha⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; omega
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by
      rcases b with ⟨_ | _ | _, hb⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; omega
    · have h00 : (B * B + S * S) i j = (1 : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (0, i) (0, j) := by
        rw [hsq]
        simp [Matrix.one_apply]
      simpa [Matrix.add_apply, Matrix.mul_apply, S, f] using h00
    · have h01 : (B * S - S * B) i j = (1 : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (0, i) (1, j) := by
        rw [hcomm, sub_self]
        simp
      simpa [Matrix.sub_apply, Matrix.mul_apply, sub_eq_add_neg, mul_neg, S, f] using h01
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by
      rcases b with ⟨_ | _ | _, hb⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; omega
    · have h10 : (S * B - B * S) i j = (1 : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (1, i) (0, j) := by
        rw [hcomm, sub_self]
        simp
      simpa [Matrix.sub_apply, Matrix.mul_apply, sub_eq_add_neg, neg_mul, S, f] using h10
    · have h11 : (S * S + B * B) i j = (1 : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (1, i) (1, j) := by
        rw [add_comm, hsq]
        simp [Matrix.one_apply]
      simpa [Matrix.add_apply, Matrix.mul_apply, neg_mul, mul_neg, neg_neg, S, f] using h11

/-- **Unitarity of Halmos dilation**: if $B \in \mathrm{Mat}_{n \times n}(\mathbb{C})$ is
Hermitian and satisfies $\|B\| \le 1$, then `halmosBlockUnitary B` is unitary. -/
theorem halmosBlockUnitary_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hnorm : ‖B‖ ≤ 1) :
    halmosBlockUnitary B ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    (halmosBlockUnitary_isHermitian hB).eq]
  exact halmosBlockUnitary_mul_self hB hnorm

/-- **Explicit 1-ancilla Hermitian Halmos block encoding**: for any Hermitian matrix
$A \in \mathrm{Mat}_{n \times n}(\mathbb{C})$ and $\alpha > 0$ with $\|A\| \le \alpha$,
`halmosBlockUnitary (((α⁻¹ : ℝ) : ℂ) • A)` is a Hermitian $(\alpha, 0)$-unitary block encoding
of $A$. -/
theorem isUnitaryBlockEncoding_halmosBlockUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {α : ℝ} (hα : 0 < α) (hnorm : ‖A‖ ≤ α) :
    IsUnitaryBlockEncoding (halmosBlockUnitary (((α⁻¹ : ℝ) : ℂ) • A)) (0 : Fin 2) A α := by
  have hB : (((α⁻¹ : ℝ) : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]
  have hBnorm : ‖((α⁻¹ : ℝ) : ℂ) • A‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
    exact (inv_mul_le_one₀ hα).mpr hnorm
  exact ⟨hα, halmosBlockUnitary_mem_unitaryGroup hB hBnorm, topLeftBlock_halmosBlockUnitary _⟩

/-- The Halmos block-encoding unitary constructed from a Hermitian matrix $A$ at scale $\alpha$
is itself Hermitian. -/
theorem isHermitian_halmosBlockUnitary_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (α : ℝ) :
    (halmosBlockUnitary (((α⁻¹ : ℝ) : ℂ) • A)).IsHermitian := by
  have hB : (((α⁻¹ : ℝ) : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]
  exact halmosBlockUnitary_isHermitian hB

end HalmosBlockEncoding

section PostSelectionAndFidelity

/-- The unnormalized post-selected state vector obtained by projecting the output of $U$ onto the
ancilla outcome `anc0` on input $b \in \ell^2(n, \mathbb{C})$. -/
def postSelectVec {ι n : Type*} [Fintype n]
    (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (b : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 (topLeftBlock anc0 U *ᵥ b.ofLp)

/-- Definitional representation of `postSelectVec`. -/
lemma postSelectVec_def {ι n : Type*} [Fintype n]
    (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (b : EuclideanSpace ℂ n) :
    postSelectVec U anc0 b = WithLp.toLp 2 (topLeftBlock anc0 U *ᵥ b.ofLp) :=
  rfl

/-- Identification of `postSelectVec` with `Matrix.toEuclideanLin (topLeftBlock anc0 U) b`. -/
lemma postSelectVec_eq_toEuclideanLin {ι n : Type*} [Fintype n]
    [DecidableEq n] (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (b : EuclideanSpace ℂ n) :
    postSelectVec U anc0 b = Matrix.toEuclideanLin (topLeftBlock anc0 U) b :=
  rfl

/-- Coordinate evaluation of `postSelectVec`. -/
@[simp, grind =]
lemma postSelectVec_apply {ι n : Type*} [Fintype n]
    (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (b : EuclideanSpace ℂ n) (i : n) :
    (postSelectVec U anc0 b).ofLp i = (topLeftBlock anc0 U *ᵥ b.ofLp) i :=
  rfl

/-- The post-selection success probability
$\|(\langle a_0| \otimes I_n) U (|a_0\rangle \otimes b)\|^2$ for observing ancilla outcome
`anc0` upon applying $U$ to $|a_0\rangle \otimes b$. -/
noncomputable def postSelectProb {ι n : Type*} [Fintype n]
    (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (b : EuclideanSpace ℂ n) : ℝ :=
  ‖postSelectVec U anc0 b‖ ^ 2

/-- Definitional formula for `postSelectProb`. -/
lemma postSelectProb_def {ι n : Type*} [Fintype n]
    (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (b : EuclideanSpace ℂ n) :
    postSelectProb U anc0 b = ‖postSelectVec U anc0 b‖ ^ 2 :=
  rfl

/-- Unfolding evaluation lemma for `postSelectProb` via `Matrix.toEuclideanLin`. -/
@[simp, grind =]
lemma postSelectProb_apply {ι n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (b : EuclideanSpace ℂ n) :
    postSelectProb U anc0 b = ‖Matrix.toEuclideanLin (topLeftBlock anc0 U) b‖ ^ 2 :=
  rfl

/-- Post-selection success probabilities are nonnegative. -/
lemma postSelectProb_nonneg {ι n : Type*} [Fintype n]
    (U : Matrix (ι × n) (ι × n) ℂ) (anc0 : ι) (b : EuclideanSpace ℂ n) :
    0 ≤ postSelectProb U anc0 b :=
  sq_nonneg _

/-- For any unitary matrix $U$, the post-selection probability at `anc0` is bounded by $\|b\|^2$. -/
theorem postSelectProb_le_norm_sq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} (hU : U ∈ Matrix.unitaryGroup (ι × n) ℂ)
    (anc0 : ι) (b : EuclideanSpace ℂ n) :
    postSelectProb U anc0 b ≤ ‖b‖ ^ 2 := by
  have hmul : ‖(topLeftBlock anc0 U).toEuclideanLin b‖ ≤ ‖topLeftBlock anc0 U‖ * ‖b‖ := by
    simpa [Matrix.toLpLin_apply] using (topLeftBlock anc0 U).l2_opNorm_mulVec b
  have h1 : ‖(topLeftBlock anc0 U).toEuclideanLin b‖ ≤ ‖b‖ :=
    hmul.trans (mul_le_of_le_one_left (norm_nonneg b) (l2_opNorm_topLeftBlock_le_one hU anc0))
  rw [postSelectProb_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- For a unitary matrix $U$ and normalized input state $b$, the post-selection probability is at
most $1$. -/
theorem IsNormalizedState.postSelectProb_le_one {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × n) ℂ) (anc0 : ι) {b : EuclideanSpace ℂ n}
    (hb : IsNormalizedState b) :
    postSelectProb U anc0 b ≤ 1 := by
  simpa [hb.norm_sq_eq_one] using postSelectProb_le_norm_sq hU anc0 b

/-- When the `anc0` block of $U$ equals $\tau^{-1} P$ with $\tau > 0$, the post-selection success
probability on input $b$ equals $\|Pb\|^2 / \tau^2$. -/
theorem postSelectProb_eq_div_sq {ι n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {P : Matrix n n ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hblock : topLeftBlock anc0 U = ((τ⁻¹ : ℝ) : ℂ) • P) (b : EuclideanSpace ℂ n) :
    postSelectProb U anc0 b = ‖P.toEuclideanLin b‖ ^ 2 / τ ^ 2 := by
  rw [postSelectProb_apply, hblock, map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ), mul_pow, inv_pow, div_eq_mul_inv, mul_comm]

/-- Post-selection output identity for a unitary block encoding:
`postSelectVec U anc0 b = ((α⁻¹ : ℝ) : ℂ) • A.toEuclideanLin b`. -/
lemma IsUnitaryBlockEncoding.postSelectVec_eq {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ}
    {α : ℝ} (h : IsUnitaryBlockEncoding U anc0 A α) (b : EuclideanSpace ℂ n) :
    postSelectVec U anc0 b = ((α⁻¹ : ℝ) : ℂ) • A.toEuclideanLin b := by
  rw [postSelectVec_eq_toEuclideanLin, h.topLeftBlock_eq, map_smul, LinearMap.smul_apply]

/-- Post-selection success probability formula for a unitary block encoding:
`postSelectProb U anc0 b = ‖A.toEuclideanLin b‖ ^ 2 / α ^ 2`. -/
theorem IsUnitaryBlockEncoding.postSelectProb_eq_div_sq {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ}
    {α : ℝ} (h : IsUnitaryBlockEncoding U anc0 A α) (b : EuclideanSpace ℂ n) :
    postSelectProb U anc0 b = ‖A.toEuclideanLin b‖ ^ 2 / α ^ 2 :=
  QuantumInformation.postSelectProb_eq_div_sq h.pos_alpha h.topLeftBlock_eq b

/-- Pure-state quantum fidelity $F(u, v) = |\langle u, v \rangle_{\mathbb{C}}|^2$ between two
state vectors $u, v \in \ell^2(n, \mathbb{C})$. -/
noncomputable def pureStateFidelity {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n) : ℝ :=
  ‖⟪u, v⟫_ℂ‖ ^ 2

/-- Definitional expansion of `pureStateFidelity`. -/
@[simp, grind =]
lemma pureStateFidelity_def {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n) :
    pureStateFidelity u v = ‖⟪u, v⟫_ℂ‖ ^ 2 :=
  rfl

/-- Symmetry of pure-state fidelity: $F(u, v) = F(v, u)$. -/
lemma pureStateFidelity_comm {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n) :
    pureStateFidelity u v = pureStateFidelity v u := by
  rw [pureStateFidelity_def, pureStateFidelity_def, norm_inner_symm]

/-- Pure-state fidelity is nonnegative. -/
lemma pureStateFidelity_nonneg {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n) :
    0 ≤ pureStateFidelity u v :=
  sq_nonneg _

/-- Cauchy–Schwarz upper bound on pure-state fidelity: $F(u, v) \le \|u\|^2 \|v\|^2$. -/
theorem pureStateFidelity_le_mul {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n) :
    pureStateFidelity u v ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [pureStateFidelity_def]
  calc
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pow ‖u‖ ‖v‖ 2

/-- For normalized states $u$ and $v$, pure-state fidelity is at most $1$. -/
theorem pureStateFidelity_le_one {n : Type*} [Fintype n] {u v : EuclideanSpace ℂ n}
    (hu : IsNormalizedState u) (hv : IsNormalizedState v) :
    pureStateFidelity u v ≤ 1 := by
  simpa [hu.norm_sq_eq_one, hv.norm_sq_eq_one] using pureStateFidelity_le_mul u v

/-- A normalized state has unit pure-state fidelity with itself: $F(u, u) = 1$. -/
lemma pureStateFidelity_self_eq_one {n : Type*} [Fintype n] {u : EuclideanSpace ℂ n}
    (hu : IsNormalizedState u) :
    pureStateFidelity u u = 1 := by
  rw [pureStateFidelity_def, hu.inner_self_eq_one, norm_one, one_pow]

/-- Pure-state fidelity of normalized nonzero vectors $x / \|x\|$ and $y / \|y\|$ equals
$|\langle x, y \rangle_{\mathbb{C}}|^2 / (\|x\|^2 \|y\|^2)$. -/
theorem pureStateFidelity_smul_inv_norm {n : Type*} [Fintype n] {x y : EuclideanSpace ℂ n}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    pureStateFidelity (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) = ‖⟪x, y⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [pureStateFidelity_def, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
  field_simp [hx0, hy0]

/-- **Cauchy–Schwarz saturation**: two normalized states $u, v \in \ell^2(n, \mathbb{C})$ satisfy
$F(u, v) = 1$ if and only if $v = \theta u$ for some unit-modulus phase $\theta \in \mathbb{C}$
($\|\theta\| = 1$). -/
theorem pureStateFidelity_eq_one_iff_exists_unit_phase {n : Type*} [Fintype n]
    {u v : EuclideanSpace ℂ n} (hu : IsNormalizedState u) (hv : IsNormalizedState v) :
    pureStateFidelity u v = 1 ↔ ∃ θ : ℂ, ‖θ‖ = 1 ∧ v = θ • u := by
  constructor
  · intro hfid
    rw [pureStateFidelity_def] at hfid
    have hnorm : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
      have h1 : ‖⟪u, v⟫_ℂ‖ = 1 := by
        nlinarith [norm_nonneg ⟪u, v⟫_ℂ]
      rw [h1, hu.norm_eq_one, hv.norm_eq_one, mul_one]
    obtain ⟨θ, _, hθ⟩ := (norm_inner_eq_norm_iff hu.ne_zero hv.ne_zero).mp hnorm
    refine ⟨θ, ?_, hθ⟩
    have hvnorm : ‖v‖ = ‖θ‖ * ‖u‖ := by rw [hθ, norm_smul]
    rwa [hv.norm_eq_one, hu.norm_eq_one, mul_one, eq_comm] at hvnorm
  · rintro ⟨θ, hθnorm, rfl⟩
    rw [pureStateFidelity_def, inner_smul_right, hu.inner_self_eq_one, mul_one, hθnorm, one_pow]

end PostSelectionAndFidelity

section BlockEncodingWitnesses

/-- The diagonal $2 \times 2$ complex matrix $\mathrm{diag}(1/2, 1)$ is Hermitian. -/
lemma isHermitian_diag_half_one_fin_two :
    (Matrix.diagonal ![(1 / 2 : ℂ), 1]).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The diagonal $2 \times 2$ complex matrix $\mathrm{diag}(1/2, 1)$ has Euclidean ($\ell^2$)
operator norm at most $1$. -/
lemma l2_opNorm_diag_half_one_fin_two_le_one :
    ‖Matrix.diagonal ![(1 / 2 : ℂ), 1]‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> norm_num

/-- **Positive block-encoding witness on `Fin 2`**: the Halmos unitary block encoding of
$A = \mathrm{diag}(1/2, 1)$ at $\alpha = 1$ with ancilla `0 : Fin 2` is a Hermitian unitary block
encoding. -/
theorem isUnitaryBlockEncoding_halmos_fin_two_witness :
    IsUnitaryBlockEncoding
        (halmosBlockUnitary (((1⁻¹ : ℝ) : ℂ) • Matrix.diagonal ![(1 / 2 : ℂ), 1]))
        (0 : Fin 2) (Matrix.diagonal ![(1 / 2 : ℂ), 1]) 1 ∧
      (halmosBlockUnitary (((1⁻¹ : ℝ) : ℂ) • Matrix.diagonal ![(1 / 2 : ℂ), 1])).IsHermitian :=
  ⟨isUnitaryBlockEncoding_halmosBlockUnitary isHermitian_diag_half_one_fin_two zero_lt_one
      l2_opNorm_diag_half_one_fin_two_le_one,
    isHermitian_halmosBlockUnitary_smul isHermitian_diag_half_one_fin_two 1⟩

/-- **Positive real block-encoding witness on `Fin 2`**: the real matrix $\mathrm{diag}(1/2, 1)$
admits a Hermitian unitary block encoding at $\alpha = 1$. -/
theorem isRealUnitaryBlockEncoding_halmos_fin_two_witness :
    IsRealUnitaryBlockEncoding
      (halmosBlockUnitary (((1⁻¹ : ℝ) : ℂ) • Matrix.diagonal ![(1 / 2 : ℂ), 1]))
      (0 : Fin 2) (Matrix.diagonal ![(1 / 2 : ℝ), 1]) 1 := by
  have hmap :
      (Matrix.diagonal ![(1 / 2 : ℝ), 1]).map Complex.ofReal =
        Matrix.diagonal ![(1 / 2 : ℂ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [isRealUnitaryBlockEncoding_iff, hmap]
  exact isUnitaryBlockEncoding_halmos_fin_two_witness.1

/-- **Negative subnormalization witness on `Fin 2`**: the matrix $A = \mathrm{diag}(2, 0)$ admits
no unitary block encoding at scale $\alpha = 1$ for any ancilla type $\iota$ and index
$a_0 \in \iota$. -/
theorem not_isUnitaryBlockEncoding_diag_two_zero_fin_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (anc0 : ι) (U : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) :
    ¬ IsUnitaryBlockEncoding U anc0 (Matrix.diagonal ![(2 : ℂ), 0]) 1 := by
  intro h
  have hnorm : ‖Matrix.diagonal ![(2 : ℂ), 0]‖ ≤ 1 := h.l2_opNorm_le
  rw [Matrix.l2_opNorm_diagonal] at hnorm
  have h0 : ‖(![(2 : ℂ), 0] : Fin 2 → ℂ) 0‖ ≤ ‖(![(2 : ℂ), 0] : Fin 2 → ℂ)‖ :=
    norm_le_pi_norm _ 0
  have h2 : (2 : ℝ) ≤ 1 := by
    simpa using h0.trans hnorm
  linarith

end BlockEncodingWitnesses

end QuantumInformation
