module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Matrix.PosDef

/-!
# Lindblad Master Equations, Kraus Channels, and Duhamel Propagators

Finite-dimensional density matrices, Kraus channels, complete positivity, trace renormalization,
the Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) master-equation generator and effective
non-Hermitian splitting, two-parameter Dyson propagators, the full Lindblad Duhamel equivalence,
global well-posedness and conservation laws, and concrete `Fin 2` qubit separation witnesses.

## Main declarations

- `QuantumInformation.IsDensityMatrix` (`_def`, `_iff`, `.posSemidef`, `.isHermitian`,
  `.trace_eq_one`, `.nonempty`, `.ne_zero`), `QuantumInformation.not_isDensityMatrix_zero`,
  `QuantumInformation.isDensityMatrix_iff_isDensityOperator_toEuclideanLin`.
- `QuantumInformation.ketbraMatrix` (`_def`, `_apply`),
  `QuantumInformation.posSemidef_ketbraMatrix`,
  `QuantumInformation.isDensityMatrix_ketbraMatrix`,
  `QuantumInformation.toEuclideanLin_ketbraMatrix`.
- `QuantumInformation.krausMap` (`_def`, `_apply`, `_conjTranspose`),
  `Matrix.IsHermitian.krausMap`, `Matrix.PosSemidef.krausMap`, `QuantumInformation.ampliation`,
  `QuantumInformation.IsCompletelyPositive`, `QuantumInformation.isCompletelyPositive_krausMap`,
  `QuantumInformation.trace_krausMap`,
  `QuantumInformation.trace_krausMap_eq_of_sum_conjTranspose_mul_eq_one`,
  `QuantumInformation.isDensityMatrix_krausMap`.
- `QuantumInformation.renormalizeTrace` (`_def`, `_apply`),
  `QuantumInformation.trace_im_eq_zero_and_re_nonneg_of_posSemidef`,
  `QuantumInformation.isHermitian_renormalizeTrace`,
  `QuantumInformation.posSemidef_renormalizeTrace`, `QuantumInformation.trace_renormalizeTrace`,
  `QuantumInformation.isDensityMatrix_renormalizeTrace`.
- `QuantumInformation.lindbladJumpOp`, `QuantumInformation.lindbladian`,
  `QuantumInformation.effectiveHamiltonian`, `QuantumInformation.effectiveNonHermitian`,
  `QuantumInformation.lindbladOp`,
  `QuantumInformation.effectiveNonHermitian_eq_neg_I_smul_effectiveHamiltonian`,
  `QuantumInformation.lindbladOp_eq_effectiveNonHermitian`,
  `QuantumInformation.trace_lindbladOp_eq_zero`, `QuantumInformation.isHermitian_lindbladOp`.
- `QuantumInformation.lindbladFlow` (`_self`, `_cocycle`),
  `QuantumInformation.hasDerivAt_lindbladFlow_left`,
  `QuantumInformation.hasDerivAt_lindbladFlow_right`, `QuantumInformation.eq_lindbladFlow_mul`,
  `QuantumInformation.hasDerivAt_mul_conjTranspose_of_hasDerivAt_effectiveNonHermitian`,
  `QuantumInformation.mul_conjTranspose_eq_lindbladFlow_conj`,
  `QuantumInformation.hasDerivAt_lindbladOp_iff_duhamel`,
  `QuantumInformation.existsUnique_hasDerivAt_lindbladOp`,
  `QuantumInformation.trace_eq_of_hasDerivAt_lindbladOp`,
  `QuantumInformation.isHermitian_of_hasDerivAt_lindbladOp`,
  `QuantumInformation.posSemidef_of_hasDerivAt_lindbladOp`,
  `QuantumInformation.isDensityMatrix_of_hasDerivAt_lindbladOp`.
- `QuantumInformation.exists_isDensityMatrix_fin_two`,
  `QuantumInformation.exists_not_isDensityMatrix_fin_two`,
  `QuantumInformation.not_isCompletelyPositive_transpose_fin_two`,
  `QuantumInformation.exists_lindblad_duhamel_witness_fin_two`.

## References

* Jiuhua Hu, Daniel Appelo, Yingda Cheng, *Gregory Nested Picard Iteration Schemes for Open
  Quantum Systems Governed by the Lindblad Equation*, arXiv:2606.29002 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace QuantumInformation

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Density Matrices and Pure-State Ket-Bra Projectors -/

section DensityMatrices

variable {ι : Type*}

/-- A complex matrix $\rho \in M_\iota(\mathbb{C})$ on finite $\iota$ is a density matrix if it is
positive semidefinite and satisfies $\mathrm{Tr}(\rho) = 1$. -/
def IsDensityMatrix [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

lemma isDensityMatrix_def [Fintype ι] (ρ : Matrix ι ι ℂ) :
    IsDensityMatrix ρ = (ρ.PosSemidef ∧ ρ.trace = 1) := rfl

@[simp, grind =]
lemma isDensityMatrix_iff [Fintype ι] (ρ : Matrix ι ι ℂ) :
    IsDensityMatrix ρ ↔ ρ.PosSemidef ∧ ρ.trace = 1 := Iff.rfl

/-- Every density matrix is positive semidefinite. -/
lemma IsDensityMatrix.posSemidef [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.PosSemidef := hρ.1

/-- Every density matrix is Hermitian. -/
lemma IsDensityMatrix.isHermitian [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.IsHermitian := hρ.1.isHermitian

/-- Every density matrix has trace equal to $1$. -/
lemma IsDensityMatrix.trace_eq_one [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.trace = 1 := hρ.2

/-- Existence of a density matrix on `ι` forces `ι` to be nonempty. -/
lemma IsDensityMatrix.nonempty [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    Nonempty ι := by
  by_contra h; rw [not_nonempty_iff] at h
  exact zero_ne_one ((by simp [Matrix.trace] : ρ.trace = 0).symm.trans hρ.trace_eq_one)

/-- Every density matrix is nonzero. -/
lemma IsDensityMatrix.ne_zero [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : ρ ≠ 0 := by
  rintro rfl; exact zero_ne_one ((Matrix.trace_zero ι ℂ).symm.trans hρ.trace_eq_one)

/-- The zero matrix is never a density matrix. -/
lemma not_isDensityMatrix_zero [Fintype ι] : ¬ IsDensityMatrix (0 : Matrix ι ι ℂ) :=
  fun h ↦ h.ne_zero rfl

/-- A matrix $\rho \in M_\iota(\mathbb{C})$ is a density matrix if and only if
$\rho.\mathrm{toEuclideanLin}$ is a `QuantumInformation.IsDensityOperator`. -/
theorem isDensityMatrix_iff_isDensityOperator_toEuclideanLin
    [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    IsDensityMatrix ρ ↔ IsDensityOperator ρ.toEuclideanLin := by
  rw [isDensityMatrix_iff, isDensityOperator_iff, Matrix.isPositive_toEuclideanLin_iff]
  have htr : LinearMap.trace ℂ (EuclideanSpace ℂ ι) ρ.toEuclideanLin = ρ.trace := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  rw [htr]

/-- The rank-one ket-bra outer-product matrix $|v\rangle\langle v| = v\,v^\dagger$. -/
def ketbraMatrix (v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec v (star v)

lemma ketbraMatrix_def (v : ι → ℂ) : ketbraMatrix v = Matrix.vecMulVec v (star v) := rfl

@[simp, grind =]
lemma ketbraMatrix_apply (v : ι → ℂ) (i j : ι) : ketbraMatrix v i j = v i * star (v j) := rfl

/-- Every ket-bra matrix $|v\rangle\langle v|$ is Hermitian. -/
lemma isHermitian_ketbraMatrix (v : ι → ℂ) : (ketbraMatrix v).IsHermitian := by
  ext i j; simp [mul_comm]

/-- Every ket-bra matrix $|v\rangle\langle v|$ is positive semidefinite. -/
theorem posSemidef_ketbraMatrix (v : ι → ℂ) : (ketbraMatrix v).PosSemidef := by
  refine ⟨isHermitian_ketbraMatrix v, fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ketbraMatrix v i j * xj) =
      star (x.sum fun i xi ↦ star (v i) * xi) * (x.sum fun j xj ↦ star (v j) * xj) := by
    simp only [Finsupp.sum, ketbraMatrix_apply, star_sum, star_mul, star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; exact star_mul_self_nonneg _

/-- The trace of `ketbraMatrix v` equals $\sum_i \|v_i\|^2$. -/
theorem trace_ketbraMatrix [Fintype ι] (v : ι → ℂ) :
    (ketbraMatrix v).trace = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, ketbraMatrix_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- If $\sum_i \|v_i\|^2 = 1$, then $|v\rangle\langle v|$ is a density matrix. -/
theorem isDensityMatrix_ketbraMatrix [Fintype ι] {v : ι → ℂ} (hv : ∑ i : ι, ‖v i‖ ^ 2 = 1) :
    IsDensityMatrix (ketbraMatrix v) :=
  ⟨posSemidef_ketbraMatrix v, by rw [trace_ketbraMatrix, hv, Complex.ofReal_one]⟩

/-- The Euclidean linear map of `ketbraMatrix v` coincides with
`InnerProductSpace.rankOne ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 v)`. -/
theorem toEuclideanLin_ketbraMatrix [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (ketbraMatrix v).toEuclideanLin =
      (InnerProductSpace.rankOne ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 v) :
        EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) := by
  apply Matrix.toEuclideanLin.symm.injective
  rw [LinearEquiv.symm_apply_apply, InnerProductSpace.symm_toEuclideanLin_rankOne]; rfl

end DensityMatrices

/-! ### 2. Kraus Channels and Complete Positivity -/

section KrausChannels

open scoped Kronecker

/-- The Kraus operator-sum superoperator $\Phi_G(\rho) = \sum_{a \in \alpha} G_a \rho G_a^\dagger$.
-/
def krausMap {α m n : Type*} [Fintype α] [Fintype n]
    (G : α → Matrix m n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun ρ := ∑ a, G a * ρ * (G a)ᴴ
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

lemma krausMap_def {α m n : Type*} [Fintype α] [Fintype n]
    (G : α → Matrix m n ℂ) : ⇑(krausMap G) = fun ρ ↦ ∑ a, G a * ρ * (G a)ᴴ := rfl

@[simp, grind =]
lemma krausMap_apply {α m n : Type*} [Fintype α] [Fintype n]
    (G : α → Matrix m n ℂ) (ρ : Matrix n n ℂ) : krausMap G ρ = ∑ a, G a * ρ * (G a)ᴴ := rfl

/-- Kraus maps commute with conjugate transposition. -/
theorem krausMap_conjTranspose {α m n : Type*} [Fintype α] [Fintype n]
    (G : α → Matrix m n ℂ) (ρ : Matrix n n ℂ) : (krausMap G ρ)ᴴ = krausMap G ρᴴ := by
  simp only [krausMap_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Kraus maps preserve Hermitian matrices. -/
theorem _root_.Matrix.IsHermitian.krausMap {α m n : Type*} [Fintype α] [Fintype n]
    (G : α → Matrix m n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (krausMap G ρ).IsHermitian := by rw [Matrix.IsHermitian, krausMap_conjTranspose, hρ.eq]

/-- Kraus maps preserve positive semidefiniteness. -/
theorem _root_.Matrix.PosSemidef.krausMap {α m n : Type*} [Fintype α] [Finite m] [Fintype n]
    (G : α → Matrix m n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (krausMap G ρ).PosSemidef := by
  let : Fintype m := Fintype.ofFinite m
  exact Matrix.posSemidef_sum Finset.univ fun a _ ↦ hρ.mul_mul_conjTranspose_same (G a)

/-- Blockwise ampliation $\mathrm{id}_{M_\kappa(\mathbb{C})} \otimes \Phi$ on
$M_{\kappa \times n}(\mathbb{C})$. -/
def ampliation (κ : Type*) {m n : Type*} (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix (κ × n) (κ × n) ℂ →ₗ[ℂ] Matrix (κ × m) (κ × m) ℂ where
  toFun X := Matrix.of fun (r, i) (s, j) ↦ Φ (Matrix.of fun a b ↦ X (r, a) (s, b)) i j
  map_add' X Y := by
    ext ⟨r, i⟩ ⟨s, j⟩
    have hadd : (Matrix.of fun a b ↦ (X + Y) (r, a) (s, b)) =
        (Matrix.of fun a b ↦ X (r, a) (s, b)) + (Matrix.of fun a b ↦ Y (r, a) (s, b)) := rfl
    calc Φ (Matrix.of fun a b ↦ (X + Y) (r, a) (s, b)) i j
        = (Φ (Matrix.of fun a b ↦ X (r, a) (s, b)) +
            Φ (Matrix.of fun a b ↦ Y (r, a) (s, b))) i j := by rw [hadd, map_add]
      _ = _ := rfl
  map_smul' c X := by
    ext ⟨r, i⟩ ⟨s, j⟩
    have hsmul : (Matrix.of fun a b ↦ (c • X) (r, a) (s, b)) =
        c • (Matrix.of fun a b ↦ X (r, a) (s, b)) := rfl
    calc Φ (Matrix.of fun a b ↦ (c • X) (r, a) (s, b)) i j
        = (c • Φ (Matrix.of fun a b ↦ X (r, a) (s, b))) i j := by rw [hsmul, map_smul]
      _ = _ := rfl

lemma ampliation_def (κ : Type*) {m n : Type*} (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    ⇑(ampliation κ Φ) = fun X ↦
      Matrix.of fun (r, i) (s, j) ↦ Φ (Matrix.of fun a b ↦ X (r, a) (s, b)) i j := rfl

@[simp, grind =]
lemma ampliation_apply (κ : Type*) {m n : Type*} (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (X : Matrix (κ × n) (κ × n) ℂ) (r s : κ) (i j : m) :
    ampliation κ Φ X (r, i) (s, j) = Φ (Matrix.of fun a b ↦ X (r, a) (s, b)) i j := rfl

/-- On a Kronecker product $A \otimes B$, `ampliation κ Φ` acts as $A \otimes \Phi(B)$. -/
theorem ampliation_kronecker (κ : Type*) {m n : Type*} (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (A : Matrix κ κ ℂ) (B : Matrix n n ℂ) : ampliation κ Φ (A ⊗ₖ B) = A ⊗ₖ Φ B := by
  ext ⟨r, i⟩ ⟨s, j⟩
  have hblock : (Matrix.of fun a b ↦ (A ⊗ₖ B) (r, a) (s, b)) = A r s • B := by ext; rfl
  rw [ampliation_apply, hblock, map_smul]; rfl

/-- Ampliating `krausMap G` by `κ` equals the Kraus map with operators $I_\kappa \otimes G_a$. -/
theorem ampliation_krausMap (κ : Type*) [Fintype κ] [DecidableEq κ]
    {α m n : Type*} [Fintype α] [Fintype n]
    (G : α → Matrix m n ℂ) (X : Matrix (κ × n) (κ × n) ℂ) :
    ampliation κ (krausMap G) X = krausMap (fun a ↦ (1 : Matrix κ κ ℂ) ⊗ₖ G a) X := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [ampliation_apply, krausMap_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hleft (r' : κ) (u : n) :
      (if r = r' then (1 : ℂ) else 0) * G a i u = if r = r' then G a i u else 0 := by
    split_ifs <;> simp
  have hright (s' : κ) (v : n) :
      star (if s = s' then G a j v else 0) = if s = s' then star (G a j v) else 0 := by
    split_ifs <;> simp
  simp [hleft, hright, Finset.sum_mul]

/-- A $\mathbb{C}$-linear map $\Phi : M_n(\mathbb{C}) \to_{\mathbb{C}} M_m(\mathbb{C})$ is
completely positive if all ancilla ampliations $\mathrm{id}_{M_k(\mathbb{C})} \otimes \Phi$
($k \in \mathbb{N}$) preserve positive semidefiniteness. -/
def IsCompletelyPositive {m n : Type*} (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k × n) (Fin k × n) ℂ),
    X.PosSemidef → (ampliation (Fin k) Φ X).PosSemidef

@[simp, grind =]
lemma isCompletelyPositive_iff {m n : Type*} (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsCompletelyPositive Φ ↔ ∀ (k : ℕ) (X : Matrix (Fin k × n) (Fin k × n) ℂ),
      X.PosSemidef → (ampliation (Fin k) Φ X).PosSemidef := Iff.rfl

/-- Every completely positive map is positive ($1$-positive). -/
theorem IsCompletelyPositive.posSemidef {m n : Type*} {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦ : IsCompletelyPositive Φ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (Φ ρ).PosSemidef := by
  let e₂ : m ≃ Fin 1 × m := (Equiv.uniqueProd m (Fin 1)).symm
  let X : Matrix (Fin 1 × n) (Fin 1 × n) ℂ := ρ.submatrix Prod.snd Prod.snd
  have hsub : (ampliation (Fin 1) Φ X).submatrix e₂ e₂ = Φ ρ := by
    ext i j
    have hid : (Matrix.of fun a b ↦ X (0, a) (0, b)) = ρ := by ext; rfl
    change ampliation (Fin 1) Φ X (0, i) (0, j) = Φ ρ i j; rw [ampliation_apply, hid]
  exact hsub ▸ (hΦ 1 X (hρ.submatrix Prod.snd)).submatrix e₂

/-- Complete positivity implies positive-semidefiniteness under any finite ancilla ampliation `κ`.
-/
theorem IsCompletelyPositive.posSemidef_ampliation {m n : Type*}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsCompletelyPositive Φ)
    (κ : Type*) [Finite κ] {X : Matrix (κ × n) (κ × n) ℂ} (hX : X.PosSemidef) :
    (ampliation κ Φ X).PosSemidef := by
  let : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let en : (Fin (Fintype.card κ) × n) ≃ (κ × n) := e.symm.prodCongr (Equiv.refl n)
  let em : (κ × m) ≃ (Fin (Fintype.card κ) × m) := e.prodCongr (Equiv.refl m)
  let Y : Matrix (Fin (Fintype.card κ) × n) (Fin (Fintype.card κ) × n) ℂ := X.submatrix en en
  have heq : (ampliation (Fin (Fintype.card κ)) Φ Y).submatrix em em = ampliation κ Φ X := by
    ext ⟨r, i⟩ ⟨s, j⟩
    have hblock : (Matrix.of fun a b ↦ Y (e r, a) (e s, b)) =
        Matrix.of fun a b ↦ X (r, a) (s, b) := by ext; simp [Y, en]
    change ampliation (Fin (Fintype.card κ)) Φ Y (e r, i) (e s, j) = ampliation κ Φ X (r, i) (s, j)
    rw [ampliation_apply, ampliation_apply, hblock]
  exact heq ▸ (hΦ (Fintype.card κ) Y (hX.submatrix en)).submatrix em

/-- Every Kraus map `krausMap G` is completely positive. -/
theorem isCompletelyPositive_krausMap {α m n : Type*} [Fintype α] [Finite m] [Fintype n]
    (G : α → Matrix m n ℂ) : IsCompletelyPositive (krausMap G) := by
  intro k X hX; rw [ampliation_krausMap]; exact hX.krausMap _

/-- Trace identity $\mathrm{Tr}(\Phi_G(\rho)) = \mathrm{Tr}((\sum_a G_a^\dagger G_a)\,\rho)$. -/
theorem trace_krausMap {α m n : Type*} [Fintype α] [Fintype m] [Fintype n]
    (G : α → Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    (krausMap G ρ).trace = ((∑ a, (G a)ᴴ * G a) * ρ).trace := by
  rw [krausMap_apply, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Matrix.trace_mul_comm (G a * ρ) (G a)ᴴ, ← Matrix.mul_assoc]

/-- Trace preservation criterion: if $\sum_a G_a^\dagger G_a = I_n$, then
$\mathrm{Tr}(\Phi_G(\rho)) = \mathrm{Tr}(\rho)$. -/
theorem trace_krausMap_eq_of_sum_conjTranspose_mul_eq_one
    {α m n : Type*} [Fintype α] [Fintype m] [Fintype n] [DecidableEq n]
    {G : α → Matrix m n ℂ} (hG : ∑ a, (G a)ᴴ * G a = 1) (ρ : Matrix n n ℂ) :
    (krausMap G ρ).trace = ρ.trace := by rw [trace_krausMap, hG, Matrix.one_mul]

/-- A trace-preserving Kraus channel ($\sum_a G_a^\dagger G_a = I_n$) preserves density matrices. -/
theorem isDensityMatrix_krausMap {α m n : Type*} [Fintype α] [Fintype m] [Fintype n]
    [DecidableEq n] {G : α → Matrix m n ℂ} (hG : ∑ a, (G a)ᴴ * G a = 1)
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (krausMap G ρ) :=
  ⟨hρ.posSemidef.krausMap G,
    (trace_krausMap_eq_of_sum_conjTranspose_mul_eq_one hG ρ).trans hρ.trace_eq_one⟩

end KrausChannels

/-! ### 3. Trace Renormalization -/

section TraceRenormalization

variable {ι : Type*} [Fintype ι]

/-- Trace renormalization $\rho \mapsto \mathrm{Tr}(\rho)^{-1} \rho$. -/
noncomputable def renormalizeTrace (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := (ρ.trace)⁻¹ • ρ

lemma renormalizeTrace_def (ρ : Matrix ι ι ℂ) : renormalizeTrace ρ = (ρ.trace)⁻¹ • ρ := rfl

@[simp, grind =]
lemma renormalizeTrace_apply (ρ : Matrix ι ι ℂ) (i j : ι) :
    renormalizeTrace ρ i j = (ρ.trace)⁻¹ * ρ i j := rfl

/-- Positive semidefiniteness implies $\mathrm{Im}\,\mathrm{Tr}(\rho) = 0$ and
$0 \le \mathrm{Re}\,\mathrm{Tr}(\rho)$. -/
theorem trace_im_eq_zero_and_re_nonneg_of_posSemidef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ρ.trace.im = 0 ∧ 0 ≤ ρ.trace.re :=
  ⟨(Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm, (Complex.nonneg_iff.mp hρ.trace_nonneg).1⟩

/-- Trace renormalization preserves Hermitian matrices. -/
theorem isHermitian_renormalizeTrace {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (renormalizeTrace ρ).IsHermitian := by
  have htr_star : star ρ.trace = ρ.trace :=
    (Matrix.trace_conjTranspose ρ).symm.trans (by rw [hρ.eq])
  rw [Matrix.IsHermitian, renormalizeTrace_def, Matrix.conjTranspose_smul, star_inv₀, htr_star,
    hρ.eq]

/-- Trace renormalization preserves positive semidefiniteness. -/
theorem posSemidef_renormalizeTrace {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (renormalizeTrace ρ).PosSemidef := by
  rcases trace_im_eq_zero_and_re_nonneg_of_posSemidef hρ with ⟨him, hre⟩
  refine hρ.smul (Complex.nonneg_iff.mpr ⟨?_, ?_⟩)
  · rw [Complex.inv_re]; exact div_nonneg hre (Complex.normSq_nonneg _)
  · simp [Complex.inv_im, him]

/-- If $\mathrm{Tr}(\rho) \ne 0$, then `renormalizeTrace ρ` has trace $1$. -/
theorem trace_renormalizeTrace {ρ : Matrix ι ι ℂ} (h : ρ.trace ≠ 0) :
    (renormalizeTrace ρ).trace = 1 := by
  rw [renormalizeTrace_def, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h]

/-- If $\rho$ is positive semidefinite and $\mathrm{Tr}(\rho) \ne 0$, `renormalizeTrace ρ` is a
density matrix. -/
theorem isDensityMatrix_renormalizeTrace {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace ≠ 0) : IsDensityMatrix (renormalizeTrace ρ) :=
  ⟨posSemidef_renormalizeTrace hρ, trace_renormalizeTrace htr⟩

/-- If $\rho$ is positive semidefinite and nonzero, `renormalizeTrace ρ` is a density matrix. -/
theorem isDensityMatrix_renormalizeTrace_of_ne_zero {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (h0 : ρ ≠ 0) : IsDensityMatrix (renormalizeTrace ρ) :=
  isDensityMatrix_renormalizeTrace hρ (mt hρ.trace_eq_zero_iff.mp h0)

/-- Every density matrix is fixed by `renormalizeTrace`. -/
lemma IsDensityMatrix.renormalizeTrace {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    renormalizeTrace ρ = ρ := by rw [renormalizeTrace_def, hρ.trace_eq_one, inv_one, one_smul]

end TraceRenormalization

/-! ### 4. Lindblad Operators, Effective Hamiltonians, and Algebraic Properties -/

section LindbladOperators

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- The quantum-jump superoperator $\mathcal{J}_L(\rho) = \sum_a L_a \rho L_a^\dagger$. -/
def lindbladJumpOp (L : α → Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := krausMap L

lemma lindbladJumpOp_def (L : α → Matrix ι ι ℂ) : lindbladJumpOp L = krausMap L := rfl

@[simp, grind =]
lemma lindbladJumpOp_apply (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    lindbladJumpOp L ρ = ∑ a, L a * ρ * (L a)ᴴ := rfl

/-- `lindbladJumpOp` commutes with conjugate transposition. -/
theorem lindbladJumpOp_conjTranspose (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (lindbladJumpOp L ρ)ᴴ = lindbladJumpOp L ρᴴ := krausMap_conjTranspose L ρ

/-- `lindbladJumpOp` preserves Hermitian matrices. -/
theorem isHermitian_lindbladJumpOp (L : α → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) : (lindbladJumpOp L ρ).IsHermitian := hρ.krausMap L

/-- `lindbladJumpOp` preserves positive semidefiniteness. -/
theorem posSemidef_lindbladJumpOp (L : α → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (lindbladJumpOp L ρ).PosSemidef := hρ.krausMap L

/-- The dissipative Lindbladian $\mathcal{D}_L(\rho) = \sum_a L_a \rho L_a^\dagger -
\frac{1}{2}\bigl((\sum_a L_a^\dagger L_a)\rho + \rho(\sum_a L_a^\dagger L_a)\bigr)$. -/
noncomputable def lindbladian (L : α → Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := lindbladJumpOp L ρ -
    (1 / 2 : ℂ) • ((∑ a, (L a)ᴴ * L a) * ρ + ρ * (∑ a, (L a)ᴴ * L a))
  map_add' _ _ := by
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, smul_add, sub_add_sub_comm,
      add_add_add_comm]
  map_smul' c _ := by
    simp only [map_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_sub,
      smul_comm c (1 / 2 : ℂ)]

lemma lindbladian_def (L : α → Matrix ι ι ℂ) :
    ⇑(lindbladian L) = fun ρ ↦ lindbladJumpOp L ρ -
      (1 / 2 : ℂ) • ((∑ a, (L a)ᴴ * L a) * ρ + ρ * (∑ a, (L a)ᴴ * L a)) := rfl

@[simp, grind =]
lemma lindbladian_apply (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    lindbladian L ρ = ∑ a, L a * ρ * (L a)ᴴ -
      (1 / 2 : ℂ) • ((∑ a, (L a)ᴴ * L a) * ρ + ρ * (∑ a, (L a)ᴴ * L a)) := rfl

private lemma conjTranspose_sum_conjTranspose_mul (L : α → Matrix ι ι ℂ) :
    (∑ a, (L a)ᴴ * L a)ᴴ = ∑ a, (L a)ᴴ * L a := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The dissipator `lindbladian L` commutes with conjugate transposition. -/
theorem lindbladian_conjTranspose (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (lindbladian L ρ)ᴴ = lindbladian L ρᴴ := by
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [lindbladian_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hhalf,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    conjTranspose_sum_conjTranspose_mul, ← lindbladJumpOp_apply, lindbladJumpOp_conjTranspose,
    add_comm (ρᴴ * _)]
  rfl

/-- `lindbladian L` preserves Hermitian matrices. -/
theorem isHermitian_lindbladian (L : α → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (lindbladian L ρ).IsHermitian := by rw [Matrix.IsHermitian, lindbladian_conjTranspose, hρ.eq]

/-- The dissipator `lindbladian L` is traceless for all $\rho$. -/
theorem trace_lindbladian_eq_zero (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (lindbladian L ρ).trace = 0 := by
  rw [lindbladian_apply, ← lindbladJumpOp_apply, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_mul_comm ρ _, lindbladJumpOp_def, trace_krausMap, smul_eq_mul]
  ring

/-- The non-Hermitian effective Hamiltonian $H_{\mathrm{eff}} = H + \frac{1}{2i} \sum_a
L_a^\dagger L_a$. -/
noncomputable def effectiveHamiltonian (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ := H + (1 / (2 * Complex.I)) • ∑ a, (L a)ᴴ * L a

lemma effectiveHamiltonian_def (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    effectiveHamiltonian H L = H + (1 / (2 * Complex.I)) • ∑ a, (L a)ᴴ * L a := rfl

/-- The effective non-Hermitian Lindblad generator $J = -i H - \frac{1}{2} \sum_a L_a^\dagger L_a$.
-/
noncomputable def effectiveNonHermitian (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ := -Complex.I • H - (1 / 2 : ℂ) • ∑ a, (L a)ᴴ * L a

lemma effectiveNonHermitian_def (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    effectiveNonHermitian H L = -Complex.I • H - (1 / 2 : ℂ) • ∑ a, (L a)ᴴ * L a := rfl

/-- Identification $J = -i H_{\mathrm{eff}}$ between `effectiveNonHermitian` and
`effectiveHamiltonian`. -/
theorem effectiveNonHermitian_eq_neg_I_smul_effectiveHamiltonian
    (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    effectiveNonHermitian H L = -Complex.I • effectiveHamiltonian H L := by
  rw [effectiveNonHermitian_def, effectiveHamiltonian_def, smul_add, smul_smul]
  have hscalar : -Complex.I * (1 / (2 * Complex.I)) = -(1 / 2 : ℂ) := by field_simp
  rw [hscalar]; simp only [neg_smul, sub_eq_add_neg]

/-- Conjugate transpose of `effectiveNonHermitian H L` when $H$ is Hermitian. -/
theorem effectiveNonHermitian_conjTranspose_of_isHermitian {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (L : α → Matrix ι ι ℂ) :
    (effectiveNonHermitian H L)ᴴ = Complex.I • H - (1 / 2 : ℂ) • ∑ a, (L a)ᴴ * L a := by
  have hI : star (-Complex.I) = Complex.I := by simp
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [effectiveNonHermitian_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, hI, hhalf, hH.eq, conjTranspose_sum_conjTranspose_mul]

/-- The full GKSL Lindblad master-equation superoperator
$\mathcal{L}_{H,L}(\rho) = -i(H\rho - \rho H) + \mathcal{D}_L(\rho)$. -/
noncomputable def lindbladOp (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := -Complex.I • (H * ρ - ρ * H) + lindbladian L ρ
  map_add' ρ₁ ρ₂ := by
    have hsub : H * (ρ₁ + ρ₂) - (ρ₁ + ρ₂) * H = (H * ρ₁ - ρ₁ * H) + (H * ρ₂ - ρ₂ * H) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    rw [hsub, smul_add, map_add, add_add_add_comm]
  map_smul' c _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm c (-Complex.I),
      map_smul, RingHom.id_apply, smul_add]

lemma lindbladOp_def (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    ⇑(lindbladOp H L) = fun ρ ↦ -Complex.I • (H * ρ - ρ * H) + lindbladian L ρ := rfl

@[simp, grind =]
lemma lindbladOp_apply (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    lindbladOp H L ρ = -Complex.I • (H * ρ - ρ * H) + lindbladian L ρ := rfl

/-- Effective non-Hermitian splitting: for Hermitian $H$,
$\mathcal{L}_{H,L}(\rho) = J\rho + \rho J^\dagger + \mathcal{J}_L(\rho)$. -/
theorem lindbladOp_eq_effectiveNonHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    lindbladOp H L ρ =
      effectiveNonHermitian H L * ρ + ρ * (effectiveNonHermitian H L)ᴴ + lindbladJumpOp L ρ := by
  ext i j
  rw [lindbladOp_apply, lindbladian_apply, ← lindbladJumpOp_apply,
    effectiveNonHermitian_conjTranspose_of_isHermitian hH, effectiveNonHermitian_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]; ring

/-- The Lindblad generator $\mathcal{L}_{H,L}(\rho)$ has zero trace for all $H, L, \rho$. -/
theorem trace_lindbladOp_eq_zero (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (lindbladOp H L ρ).trace = 0 := by
  rw [lindbladOp_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_add, trace_lindbladian_eq_zero]

/-- For Hermitian $H$, the Lindblad generator commutes with conjugate transposition. -/
theorem lindbladOp_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (lindbladOp H L ρ)ᴴ = lindbladOp H L ρᴴ := by
  have hI : star (-Complex.I) = Complex.I := by simp
  rw [lindbladOp_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hI,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq,
    lindbladian_conjTranspose, lindbladOp_apply]
  have hcomm : Complex.I • (ρᴴ * H - H * ρᴴ) = -Complex.I • (H * ρᴴ - ρᴴ * H) := by
    rw [neg_smul, smul_sub, smul_sub]; abel
  rw [hcomm]

/-- For Hermitian $H$ and Hermitian $\rho$, $\mathcal{L}_{H,L}(\rho)$ is Hermitian. -/
theorem isHermitian_lindbladOp {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : α → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (lindbladOp H L ρ).IsHermitian := by rw [Matrix.IsHermitian, lindbladOp_conjTranspose hH, hρ.eq]

end LindbladOperators

/-! ### 5. Non-Hermitian Lindblad Flow, Duhamel Equivalence, and Well-Posedness -/

section LindbladFlowAndDuhamel

open scoped Topology

section FlowNoDecidable

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- Continuity of $\tau \mapsto \mathrm{effectiveNonHermitian}(H(\tau), L)$ for continuous $H$. -/
theorem continuous_effectiveNonHermitian {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) : Continuous (fun τ ↦ effectiveNonHermitian (H τ) L) := by
  have hc : Continuous (fun τ ↦ (-Complex.I) • H τ - (1 / 2 : ℂ) • ∑ a, (L a)ᴴ * L a) := by
    fun_prop
  simpa only [effectiveNonHermitian_def] using hc

/-- Factor-flow derivative: if $V'(t) = J(t) V(t)$, then $\rho(t) = V(t) V(t)^\dagger$ satisfies
$\rho'(t) = J(t)\rho(t) + \rho(t)J(t)^\dagger$. -/
theorem hasDerivAt_mul_conjTranspose_of_hasDerivAt_effectiveNonHermitian
    {H : ℝ → Matrix ι ι ℂ} {L : α → Matrix ι ι ℂ} {V : ℝ → Matrix ι ι ℂ}
    (hV : ∀ t, HasDerivAt V (effectiveNonHermitian (H t) L * V t) t) (t : ℝ) :
    HasDerivAt (fun τ ↦ V τ * (V τ)ᴴ)
      (effectiveNonHermitian (H t) L * (V t * (V t)ᴴ) +
        (V t * (V t)ᴴ) * (effectiveNonHermitian (H t) L)ᴴ) t := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hVt : HasDerivAt V (effectiveNonHermitian (H t) L * V t) t := hV t
  have hVstar : HasDerivAt (fun τ ↦ (V τ)ᴴ) (effectiveNonHermitian (H t) L * V t)ᴴ t := by
    simpa only [Matrix.star_eq_conjTranspose] using hVt.star
  exact (hVt.mul hVstar).congr_deriv (by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc])

/-- The real continuous linear superoperator $Y \mapsto J Y + Y J^\dagger$ on $M_\iota(\mathbb{C})$.
-/
noncomputable def effectiveConjGenCLM (J : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ J * Y + Y * Jᴴ
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add] }

lemma effectiveConjGenCLM_def (J : Matrix ι ι ℂ) :
    ⇑(effectiveConjGenCLM J) = fun Y ↦ J * Y + Y * Jᴴ := rfl

@[simp, grind =]
lemma effectiveConjGenCLM_apply (J Y : Matrix ι ι ℂ) :
    effectiveConjGenCLM J Y = J * Y + Y * Jᴴ := rfl

/-- Continuity of $\tau \mapsto \mathrm{effectiveConjGenCLM}(J(\tau))$ when $H$ is continuous. -/
theorem continuous_effectiveConjGenCLM {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) :
    Continuous (fun τ ↦ effectiveConjGenCLM (effectiveNonHermitian (H τ) L)) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hJ := continuous_effectiveNonHermitian hH L
  have heq : (fun τ ↦ effectiveConjGenCLM (effectiveNonHermitian (H τ) L)) = fun τ ↦
      ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) (effectiveNonHermitian (H τ) L) +
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip (effectiveNonHermitian (H τ) L)ᴴ := by
    ext τ Y; simp
  rw [heq]
  exact ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).continuous.comp hJ).add
    ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip.continuous.comp hJ.star)

/-- `lindbladOp H L` bundled as a real continuous linear operator on $M_\iota(\mathbb{C})$. -/
noncomputable def lindbladOpCLM (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ := ((lindbladOp H L).restrictScalars ℝ).toContinuousLinearMap

lemma lindbladOpCLM_def (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    ⇑(lindbladOpCLM H L) = ⇑(lindbladOp H L) := rfl

@[simp, grind =]
lemma lindbladOpCLM_apply (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    lindbladOpCLM H L ρ = lindbladOp H L ρ := rfl

/-- Continuity of $t \mapsto \mathrm{lindbladOpCLM}(H(t), L)$ whenever $H$ is continuous. -/
theorem continuous_lindbladOpCLM {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) : Continuous (fun t ↦ lindbladOpCLM (H t) L) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let negICLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ((LinearMap.lsmul ℂ (Matrix ι ι ℂ) (-Complex.I)).restrictScalars ℝ).toContinuousLinearMap
  let dissCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ((lindbladian L).restrictScalars ℝ).toContinuousLinearMap
  have heq : (fun t ↦ lindbladOpCLM (H t) L) = fun t ↦
      negICLM.comp (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) (H t) -
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip (H t)) + dissCLM := by
    ext t ρ : 2
    change -Complex.I • (H t * ρ - ρ * H t) + lindbladian L ρ =
      -Complex.I • (H t * ρ - ρ * H t) + lindbladian L ρ; rfl
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ)
    negICLM).continuous.comp (((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).continuous.comp hH).sub
      ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip.continuous.comp hH))).add continuous_const

/-- Global existence and uniqueness for the Lindblad Cauchy problem
$\rho'(t) = \mathcal{L}_{H(t),L}(\rho(t))$, $\rho(t_0) = \rho_0$, via
`TauCeti.existsUnique_hasDerivAt_clm_add`. -/
theorem existsUnique_hasDerivAt_lindbladOp {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) (t₀ : ℝ) (ρ₀ : Matrix ι ι ℂ) :
    ∃! ρ : ℝ → Matrix ι ι ℂ, ρ t₀ = ρ₀ ∧ ∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t := by
  classical
  open scoped Matrix.Norms.L2Operator in
  simpa only [lindbladOpCLM_apply, Pi.zero_apply, add_zero] using
    TauCeti.existsUnique_hasDerivAt_clm_add (continuous_lindbladOpCLM hH L)
      (continuous_const (y := (0 : Matrix ι ι ℂ))) t₀ ρ₀

/-- Trace conservation along any global solution of the Lindblad master equation. -/
theorem trace_eq_of_hasDerivAt_lindbladOp {H : ℝ → Matrix ι ι ℂ} {L : α → Matrix ι ι ℂ}
    {ρ : ℝ → Matrix ι ι ℂ} (hρ : ∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t) (t s : ℝ) :
    (ρ t).trace = (ρ s).trace := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let trCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
    ((Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  have hd : ∀ τ, HasDerivAt (fun u ↦ (ρ u).trace) 0 τ := fun τ ↦ by
    have htr := trCLM.hasFDerivAt.comp_hasDerivAt τ (hρ τ)
    have h0 : trCLM (lindbladOp (H τ) L (ρ τ)) = 0 := trace_lindbladOp_eq_zero (H τ) L (ρ τ)
    rwa [h0] at htr
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t s

/-- Hermiticity preservation along any global solution of the Lindblad master equation for
continuous Hermitian $H$. -/
theorem isHermitian_of_hasDerivAt_lindbladOp {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hHerm : ∀ t, (H t).IsHermitian) {L : α → Matrix ι ι ℂ} {ρ : ℝ → Matrix ι ι ℂ}
    (hρ : ∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t) {t₀ : ℝ} (h0 : (ρ t₀).IsHermitian)
    (t : ℝ) : (ρ t).IsHermitian := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hstar : ∀ τ, HasDerivAt (fun u ↦ (ρ u)ᴴ) (lindbladOp (H τ) L (ρ τ)ᴴ) τ := fun τ ↦ by
    have hρτ : HasDerivAt ρ (lindbladOp (H τ) L (ρ τ)) τ := hρ τ
    have h1 : HasDerivAt (fun u ↦ (ρ u)ᴴ) (lindbladOp (H τ) L (ρ τ))ᴴ τ := by
      simpa only [Matrix.star_eq_conjTranspose] using hρτ.star
    exact h1.congr_deriv (lindbladOp_conjTranspose (hHerm τ) L (ρ τ))
  obtain ⟨_, _, huniq⟩ := existsUnique_hasDerivAt_lindbladOp hH L t₀ (ρ t₀)
  exact congrFun ((huniq (fun u ↦ (ρ u)ᴴ) ⟨h0.eq, hstar⟩).trans (huniq ρ ⟨rfl, hρ⟩).symm) t

private lemma lindbladOp_one [DecidableEq ι] (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    lindbladOp H L 1 = ∑ a, L a * (L a)ᴴ - ∑ a, (L a)ᴴ * L a := by
  rw [lindbladOp_apply, Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero, zero_add,
    lindbladian_apply, Matrix.mul_one, Matrix.one_mul, ← two_smul ℂ (∑ a, (L a)ᴴ * L a), smul_smul]
  norm_num

private lemma mulVec_eq_zero_conj_row {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {v : ι → ℂ}
    (hv : A *ᵥ v = 0) : star v ᵥ* A = 0 := by
  ext j
  have h0j := congrArg star (congrFun hv j)
  rw [Pi.zero_apply, star_zero] at h0j
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul] at h0j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]; rw [← h0j]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j, Pi.star_apply]

private lemma re_dotProduct_lindbladOp_pos_of_mulVec_eq_zero [DecidableEq ι]
    (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) {X : Matrix ι ι ℂ} (hX : X.PosSemidef)
    {v : ι → ℂ} (hv0 : v ≠ 0) (hXv : X *ᵥ v = 0) {a : ℝ} (ha : 0 < a) :
    (open scoped Matrix.Norms.L2Operator in
      let C : Matrix ι ι ℂ := ∑ b, L b * (L b)ᴴ - ∑ b, (L b)ᴴ * L b
      let μ : ℝ := ‖C‖ + 1
      0 < (star v ⬝ᵥ ((lindbladOp H L X +
        (a : ℂ) • ((μ : ℂ) • (1 : Matrix ι ι ℂ) - C)) *ᵥ v)).re) := by
  open scoped Matrix.Norms.L2Operator in
  let C : Matrix ι ι ℂ := ∑ b, L b * (L b)ᴴ - ∑ b, (L b)ᴴ * L b
  let μ : ℝ := ‖C‖ + 1
  have hvX : star v ᵥ* X = 0 := mulVec_eq_zero_conj_row hX.isHermitian hXv
  have hL_nonneg : 0 ≤ (star v ⬝ᵥ (lindbladOp H L X *ᵥ v)).re := by
    have h1 : star v ⬝ᵥ ((H * X - X * H) *ᵥ v) = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_zero,
        dotProduct_zero, zero_sub, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvX,
        zero_dotProduct, neg_zero]
    have h2 : star v ⬝ᵥ
        (((∑ b, (L b)ᴴ * L b) * X + X * (∑ b, (L b)ᴴ * L b)) *ᵥ v) = 0 := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXv,
        Matrix.mulVec_zero, zero_add, Matrix.dotProduct_mulVec, hvX, zero_dotProduct]
    have hval : star v ⬝ᵥ (lindbladOp H L X *ᵥ v) = star v ⬝ᵥ (lindbladJumpOp L X *ᵥ v) := by
      rw [lindbladOp_apply, lindbladian_apply, ← lindbladJumpOp_apply,
        Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, h1, h2,
        smul_zero, smul_zero, sub_zero, zero_add]
    rw [hval]; exact (hX.krausMap L).re_dotProduct_nonneg v
  have hv_norm_pos : 0 < ‖WithLp.toLp 2 v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hv0 (congrArg WithLp.ofLp h))
  have hdot_v : (star v ⬝ᵥ v).re = ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hi := EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    rw [inner_self_eq_norm_sq_to_K, dotProduct_comm] at hi
    have hcast : ((‖WithLp.toLp 2 v‖ : ℂ) ^ 2).re = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact (congrArg Complex.re hi.symm).trans hcast
  have hC_bound : (star v ⬝ᵥ (C *ᵥ v)).re ≤ ‖C‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hi : star v ⬝ᵥ (C *ᵥ v) =
        ⟪WithLp.toLp 2 v, Matrix.toEuclideanCLM (𝕜 := ℂ) C (WithLp.toLp 2 v)⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    calc (star v ⬝ᵥ (C *ᵥ v)).re ≤ ‖star v ⬝ᵥ (C *ᵥ v)‖ := Complex.re_le_norm _
      _ = ‖⟪WithLp.toLp 2 v, Matrix.toEuclideanCLM (𝕜 := ℂ) C (WithLp.toLp 2 v)⟫_ℂ‖ := by rw [hi]
      _ ≤ ‖WithLp.toLp 2 v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C (WithLp.toLp 2 v)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) C‖ * ‖WithLp.toLp 2 v‖) := by
          gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℂ) C).le_opNorm _
      _ = ‖C‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
  have hrem_pos : 0 < (star v ⬝ᵥ (((μ : ℂ) • (1 : Matrix ι ι ℂ) - C) *ᵥ v)).re := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hdot_v]; linarith
  dsimp only
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul]
  linarith [mul_pos ha hrem_pos]

private lemma posDef_perturbed_of_hasDerivAt_lindbladOp [DecidableEq ι]
    {H : ℝ → Matrix ι ι ℂ} {L : α → Matrix ι ι ℂ} {ρ : ℝ → Matrix ι ι ℂ}
    (hρ : ∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t)
    (hρHerm : ∀ s, (ρ s).IsHermitian) {t₀ : ℝ} (h0 : (ρ t₀).PosSemidef)
    {t : ℝ} (ht : t₀ ≤ t) {ε : ℝ} (hε : 0 < ε) :
    (open scoped Matrix.Norms.L2Operator in
      let C : Matrix ι ι ℂ := ∑ a, L a * (L a)ᴴ - ∑ a, (L a)ᴴ * L a
      let μ : ℝ := ‖C‖ + 1
      (ρ t + ((ε * Real.exp (μ * (t - t₀)) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosDef) := by
  open scoped Matrix.Norms.L2Operator in
  let C : Matrix ι ι ℂ := ∑ a, L a * (L a)ᴴ - ∑ a, (L a)ᴴ * L a
  let μ : ℝ := ‖C‖ + 1
  let X : ℝ → Matrix ι ι ℂ :=
    fun s ↦ ρ s + ((ε * Real.exp (μ * (s - t₀)) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  have hX_cont : Continuous X :=
    (continuous_iff_continuousAt.2 fun s ↦ (hρ s).continuousAt).add (by fun_prop)
  have hX_herm : ∀ s, (X s).IsHermitian := fun s ↦ (hρHerm s).add <| by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hX_deriv : ∀ s, HasDerivAt X
      (lindbladOp (H s) L (X s) +
        ((ε * Real.exp (μ * (s - t₀)) : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix ι ι ℂ) - C)) s := by
    intro s
    have hd1 : HasDerivAt (fun τ ↦ μ * (τ - t₀)) μ s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul μ
    have hr : HasDerivAt (fun τ ↦ ε * Real.exp (μ * (τ - t₀)))
        (μ * (ε * Real.exp (μ * (s - t₀)))) s := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hd1.exp).const_mul ε
    have hc : HasDerivAt (fun τ ↦ ((ε * Real.exp (μ * (τ - t₀)) : ℝ) : ℂ))
        (((μ * (ε * Real.exp (μ * (s - t₀))) : ℝ) : ℂ)) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr
    have hρs : HasDerivAt ρ (lindbladOp (H s) L (ρ s)) s := hρ s
    refine (hρs.add (hc.smul_const 1)).congr_deriv ?_
    have hlin : lindbladOp (H s) L (X s) =
        lindbladOp (H s) L (ρ s) + ((ε * Real.exp (μ * (s - t₀)) : ℝ) : ℂ) • C := by
      change lindbladOp (H s) L
        (ρ s + ((ε * Real.exp (μ * (s - t₀)) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) = _
      rw [LinearMap.map_add, LinearMap.map_smul, lindbladOp_one]
    rw [hlin]; simp only [smul_sub, smul_smul, Complex.ofReal_mul]; rw [mul_comm (μ : ℂ) _]; abel
  have hX_t0 : (X t₀).PosDef :=
    ((Matrix.PosDef.one (R := ℂ)).smul (by exact_mod_cast hε : (0 : ℂ) < ε)).posSemidef_add h0 |>
      fun h ↦ by simpa [X] using h
  let S : Set ℝ := {s ∈ Set.Icc t₀ t | ¬ (X s).PosDef}
  by_contra hnot
  have hSclosed : IsClosed S := by
    let Xsa : ℝ → selfAdjoint (Matrix ι ι ℂ) := fun s ↦
      ⟨X s, Matrix.isHermitian_iff_isSelfAdjoint.mp (hX_herm s)⟩
    have hXsa_cont : Continuous Xsa := Continuous.subtype_mk hX_cont _
    exact isClosed_Icc.inter
      (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hXsa_cont).isClosed_compl
  have hSbdd : BddBelow S := ⟨t₀, fun u hu ↦ hu.1.1⟩
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hSclosed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ hSbdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ ht₁_mem.2 (heq ▸ hX_t0)
  have h_pos_Ico : ∀ s ∈ Set.Ico t₀ t₁, (X s).PosDef := fun s hs ↦ by
    by_contra hns
    exact absurd (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hns⟩) hs.2.not_ge
  have ht₁_psd : (X t₁).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hX_herm t₁) fun x ↦ ?_
    have hc : Continuous fun s ↦ (star x ⬝ᵥ (X s *ᵥ x)).re := by fun_prop
    have hev := Filter.Eventually.mono (Ico_mem_nhdsLT ht₀_lt)
      fun s hs ↦ (h_pos_Ico s hs).posSemidef.re_dotProduct_nonneg x
    exact RCLike.nonneg_iff.mpr
      ⟨ge_of_tendsto hc.continuousAt.continuousWithinAt hev,
        (hX_herm t₁).im_star_dotProduct_mulVec_self x⟩
  obtain ⟨v, hv0, hXv⟩ : ∃ v : ι → ℂ, v ≠ 0 ∧ X t₁ *ᵥ v = 0 := by
    by_contra hno; push Not at hno; apply ht₁_mem.2
    rw [ht₁_psd.posDef_iff_mulVec_injective]; intro u w huw; by_contra hne
    exact hno (u - w) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, huw, sub_self])
  let g : ℝ → ℝ := fun s ↦ (star v ⬝ᵥ (X s *ᵥ v)).re
  let Llin : Matrix ι ι ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (star v ⬝ᵥ (A *ᵥ v)).re
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun (c : ℝ) (A : Matrix ι ι ℂ) ↦ by
        have hsmulA : (c • A) *ᵥ v = (c : ℂ) • (A *ᵥ v) := by
          ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]
        rw [hsmulA, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]; simp }
  have hg_within : HasDerivWithinAt g
      (star v ⬝ᵥ ((lindbladOp (H t₁) L (X t₁) +
        ((ε * Real.exp (μ * (t₁ - t₀)) : ℝ) : ℂ) •
          ((μ : ℂ) • (1 : Matrix ι ι ℂ) - C)) *ᵥ v)).re (Set.Iio t₁) t₁ :=
    (Llin.hasFDerivAt.comp_hasDerivAt t₁ (hX_deriv t₁)).hasDerivWithinAt
  have hdiff_set : Set.Iio t₁ \ {t₁} = Set.Iio t₁ := by
    ext s; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_lt
  have htend := hasDerivWithinAt_iff_tendsto_slope.1 hg_within; rw [hdiff_set] at htend
  have hg_zero : g t₁ = 0 := by simp [g, hXv]
  have hev : ∀ᶠ s in nhdsWithin t₁ (Set.Iio t₁), slope g t₁ s ≤ 0 := by
    refine Filter.Eventually.mono (Ico_mem_nhdsLT ht₀_lt) fun s hs ↦ ?_
    rw [slope_def_field, hg_zero, sub_zero, div_eq_inv_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr hs.2.le))
      ((h_pos_Ico s hs).posSemidef.re_dotProduct_nonneg v)
  exact absurd (le_of_tendsto htend hev) (re_dotProduct_lindbladOp_pos_of_mulVec_eq_zero
    (H t₁) L ht₁_psd hv0 hXv (mul_pos hε (Real.exp_pos (μ * (t₁ - t₀))))).not_ge

/-- Positive-semidefiniteness preservation in forward time along any global solution of the Lindblad
master equation for continuous Hermitian $H$. -/
theorem posSemidef_of_hasDerivAt_lindbladOp {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hHerm : ∀ t, (H t).IsHermitian) {L : α → Matrix ι ι ℂ} {ρ : ℝ → Matrix ι ι ℂ}
    (hρ : ∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t) {t₀ : ℝ} (h0 : (ρ t₀).PosSemidef)
    {t : ℝ} (ht : t₀ ≤ t) : (ρ t).PosSemidef := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · exact ⟨Matrix.IsHermitian.ext fun i _ ↦ isEmptyElim i, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  have hρHerm : ∀ s, (ρ s).IsHermitian :=
    isHermitian_of_hasDerivAt_lindbladOp hH hHerm hρ h0.isHermitian
  let C : Matrix ι ι ℂ := ∑ a, L a * (L a)ᴴ - ∑ a, (L a)ᴴ * L a
  let μ : ℝ := ‖C‖ + 1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hρHerm t) fun x ↦ ?_
  let φ : ℝ → ℝ := fun r ↦ (star x ⬝ᵥ
    ((ρ t + ((r * Real.exp (μ * (t - t₀)) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x)).re
  have hφ_cont : Continuous φ := by fun_prop
  have htend : Filter.Tendsto (fun n : ℕ ↦ φ (1 / ((n : ℝ) + 1))) Filter.atTop
      (𝓝 (star x ⬝ᵥ (ρ t *ᵥ x)).re) := by
    have hφ0 : φ 0 = (star x ⬝ᵥ (ρ t *ᵥ x)).re := by simp [φ]
    rw [← hφ0]; exact (hφ_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : ∀ n : ℕ, 0 ≤ φ (1 / ((n : ℝ) + 1)) := fun n ↦
    (posDef_perturbed_of_hasDerivAt_lindbladOp hρ hρHerm h0 ht
      (ε := 1 / ((n : ℝ) + 1)) (by positivity)).posSemidef.re_dotProduct_nonneg x
  exact RCLike.nonneg_iff.mpr
    ⟨ge_of_tendsto htend (Filter.Eventually.of_forall hev),
      (hρHerm t).im_star_dotProduct_mulVec_self x⟩

/-- Density-matrix preservation in forward time along any global solution of the Lindblad master
equation for continuous Hermitian $H$. -/
theorem isDensityMatrix_of_hasDerivAt_lindbladOp {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hHerm : ∀ t, (H t).IsHermitian) {L : α → Matrix ι ι ℂ} {ρ : ℝ → Matrix ι ι ℂ}
    (hρ : ∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t) {t₀ : ℝ} (h0 : IsDensityMatrix (ρ t₀))
    {t : ℝ} (ht : t₀ ≤ t) : IsDensityMatrix (ρ t) :=
  ⟨posSemidef_of_hasDerivAt_lindbladOp hH hHerm hρ h0.posSemidef ht,
    (trace_eq_of_hasDerivAt_lindbladOp hρ t t₀).trans h0.trace_eq_one⟩

end FlowNoDecidable

section FlowWithDecidable

open scoped Matrix.Norms.L2Operator

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- The two-parameter effective non-Hermitian propagator $U(t, s)$ solving
$\partial_t U(t, s) = J(t) U(t, s)$ with $U(s, s) = I$, defined via `TauCeti.linearPropagator`. -/
noncomputable def lindbladFlow (H : ℝ → Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) (t s : ℝ) :
    Matrix ι ι ℂ :=
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  TauCeti.linearPropagator (fun τ ↦ effectiveNonHermitian (H τ) L) t s

lemma lindbladFlow_def (H : ℝ → Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) (t s : ℝ) :
    lindbladFlow H L t s =
      let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
      TauCeti.linearPropagator (fun τ ↦ effectiveNonHermitian (H τ) L) t s := rfl

/-- At equal times $t = s$, the Lindblad flow operator equals the identity matrix $1$. -/
@[simp]
theorem lindbladFlow_self {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (L : α → Matrix ι ι ℂ)
    (t : ℝ) : lindbladFlow H L t t = 1 := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.linearPropagator_self (continuous_effectiveNonHermitian hH L) t

/-- Chapman–Kolmogorov cocycle identity: $U(t, u) U(u, s) = U(t, s)$ for continuous $H$. -/
theorem lindbladFlow_cocycle {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (L : α → Matrix ι ι ℂ)
    (t u s : ℝ) : lindbladFlow H L t u * lindbladFlow H L u s = lindbladFlow H L t s := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.linearPropagator_mul_linearPropagator (continuous_effectiveNonHermitian hH L) t u s

/-- Time-reversal inverse identity: $U(t, s) U(s, t) = 1$ for continuous $H$. -/
theorem lindbladFlow_mul_swap {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (L : α → Matrix ι ι ℂ)
    (t s : ℝ) : lindbladFlow H L t s * lindbladFlow H L s t = 1 := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.linearPropagator_mul_swap (continuous_effectiveNonHermitian hH L) t s

/-- Every value `lindbladFlow H L t s` of the flow of a continuous Hamiltonian is invertible. -/
theorem isUnit_lindbladFlow {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (L : α → Matrix ι ι ℂ)
    (t s : ℝ) : IsUnit (lindbladFlow H L t s) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.isUnit_linearPropagator (continuous_effectiveNonHermitian hH L) t s

/-- Joint continuity of $(t, s) \mapsto U(t, s)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_lindbladFlow {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) : Continuous (fun q : ℝ × ℝ ↦ lindbladFlow H L q.1 q.2) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.continuous_linearPropagator (continuous_effectiveNonHermitian hH L)

/-- Forward differential equation for `lindbladFlow`: $\partial_t U(t, s) = J(t) U(t, s)$. -/
theorem hasDerivAt_lindbladFlow_left {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) (t s : ℝ) :
    HasDerivAt (fun τ ↦ lindbladFlow H L τ s)
      (effectiveNonHermitian (H t) L * lindbladFlow H L t s) t := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.hasDerivAt_linearPropagator_left (continuous_effectiveNonHermitian hH L) t s

/-- Backward differential equation for `lindbladFlow`: $\partial_s U(t, s) = -U(t, s) J(s)$. -/
theorem hasDerivAt_lindbladFlow_right {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) (t s : ℝ) :
    HasDerivAt (fun σ ↦ lindbladFlow H L t σ)
      (-(lindbladFlow H L t s * effectiveNonHermitian (H s) L)) s := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.hasDerivAt_linearPropagator_right (continuous_effectiveNonHermitian hH L) t s

/-- Autonomous reduction: $\mathrm{lindbladFlow}(\mathrm{const}\,H_0, L, t, s) =
\exp((t - s) \cdot J_0)$. -/
@[simp]
theorem lindbladFlow_const (H₀ : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) (t s : ℝ) :
    lindbladFlow (fun _ ↦ H₀) L t s =
      let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
      NormedSpace.exp ((t - s) • effectiveNonHermitian H₀ L) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.linearPropagator_const (effectiveNonHermitian H₀ L) t s

/-- Factor-flow representation: every global solution $V$ of $V'(t) = J(t) V(t)$ satisfies
$V(t) = U(t, s) V(s)$ for all $t, s \in \mathbb{R}$. -/
theorem eq_lindbladFlow_mul {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (L : α → Matrix ι ι ℂ)
    {V : ℝ → Matrix ι ι ℂ}
    (hV : ∀ t, HasDerivAt V (effectiveNonHermitian (H t) L * V t) t) (t s : ℝ) :
    V t = lindbladFlow H L t s * V s := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  exact TauCeti.eq_linearPropagator_mul (continuous_effectiveNonHermitian hH L) hV t s

/-- Factor-flow congruence identity: for continuous $H$, if $V'(t) = J(t) V(t)$, then
$V(t) V(t)^\dagger = U(t, s)\,(V(s) V(s)^\dagger)\,U(t, s)^\dagger$. -/
theorem mul_conjTranspose_eq_lindbladFlow_conj {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) {V : ℝ → Matrix ι ι ℂ}
    (hV : ∀ t, HasDerivAt V (effectiveNonHermitian (H t) L * V t) t) (t s : ℝ) :
    V t * (V t)ᴴ = lindbladFlow H L t s * (V s * (V s)ᴴ) * (lindbladFlow H L t s)ᴴ := by
  rw [eq_lindbladFlow_mul hH L hV t s, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- Propagator identification for homogeneous conjugation: the `TauCeti.linearPropagator` of
$\tau \mapsto (Y \mapsto J(\tau) Y + Y J(\tau)^\dagger)$ acts as
$Y \mapsto U(t, s) Y U(t, s)^\dagger$. -/
theorem linearPropagator_effectiveConjGenCLM {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (L : α → Matrix ι ι ℂ) (t s : ℝ) (Y : Matrix ι ι ℂ) :
    (let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
    TauCeti.linearPropagator (fun τ ↦ effectiveConjGenCLM (effectiveNonHermitian (H τ) L)) t s Y) =
      lindbladFlow H L t s * Y * (lindbladFlow H L t s)ᴴ := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hw : ∀ τ, HasDerivAt
      (fun u ↦ lindbladFlow H L u s * Y * (lindbladFlow H L u s)ᴴ)
      (effectiveConjGenCLM (effectiveNonHermitian (H τ) L)
        (lindbladFlow H L τ s * Y * (lindbladFlow H L τ s)ᴴ)) τ := fun τ ↦ by
    have hdU := hasDerivAt_lindbladFlow_left hH L τ s
    have hdUstar : HasDerivAt (fun u ↦ (lindbladFlow H L u s)ᴴ)
        (effectiveNonHermitian (H τ) L * lindbladFlow H L τ s)ᴴ τ := by
      simpa only [Matrix.star_eq_conjTranspose] using hdU.star
    exact ((hdU.mul_const Y).mul hdUstar).congr_deriv
      (by simp only [effectiveConjGenCLM_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc])
  have heq := TauCeti.eq_linearPropagator_apply (continuous_effectiveConjGenCLM hH L) hw t s
  simpa [lindbladFlow_self hH L s] using heq.symm

/-- **Full Lindblad Duhamel equivalence.** For continuous Hermitian $H : \mathbb{R} \to
M_\iota(\mathbb{C})$ and continuous $\rho : \mathbb{R} \to M_\iota(\mathbb{C})$, $\rho$ solves
$\rho'(t) = \mathcal{L}_{H(t),L}(\rho(t))$ everywhere iff it satisfies
$\rho(t) = U(t, \tau)\rho(\tau)U(t, \tau)^\dagger + \int_\tau^t U(t, s)\,\mathcal{J}_L(\rho(s))\,
U(t, s)^\dagger\,ds$ for all $t, \tau \in \mathbb{R}$. -/
theorem hasDerivAt_lindbladOp_iff_duhamel {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hHerm : ∀ t, (H t).IsHermitian) {L : α → Matrix ι ι ℂ} {ρ : ℝ → Matrix ι ι ℂ}
    (hρ : Continuous ρ) :
    (∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t) ↔
      ∀ t τ, ρ t = lindbladFlow H L t τ * ρ τ * (lindbladFlow H L t τ)ᴴ +
        ∫ s in τ..t, lindbladFlow H L t s * lindbladJumpOp L (ρ s) * (lindbladFlow H L t s)ᴴ := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let M : ℝ → Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    fun τ ↦ effectiveConjGenCLM (effectiveNonHermitian (H τ) L)
  have hM : Continuous M := continuous_effectiveConjGenCLM hH L
  let f : ℝ → Matrix ι ι ℂ := fun s ↦ lindbladJumpOp L (ρ s)
  have hf : Continuous f := by
    have hcont : Continuous (fun s ↦ ∑ a, L a * ρ s * (L a)ᴴ) := by fun_prop
    simpa only [f, lindbladJumpOp_apply] using hcont
  have hrewrite : ∀ t, lindbladOp (H t) L (ρ t) = M t (ρ t) + f t := fun t ↦ by
    rw [lindbladOp_eq_effectiveNonHermitian (hHerm t) L (ρ t)]; rfl
  have hint_eq : ∀ u τ, (∫ s in τ..u, TauCeti.linearPropagator M u s (f s)) =
      ∫ s in τ..u, lindbladFlow H L u s * lindbladJumpOp L (ρ s) * (lindbladFlow H L u s)ᴴ :=
    fun u τ ↦ intervalIntegral.integral_congr fun s _ ↦
      linearPropagator_effectiveConjGenCLM hH L u s (f s)
  constructor
  · intro hderiv t τ
    have hrhs := (TauCeti.hasDerivAt_add_iff_eq_linearPropagator_apply_add_integral
      (w := ρ) hM hf τ (ρ τ)).mp ⟨rfl, fun s ↦ (hderiv s).congr_deriv (hrewrite s)⟩ t
    rwa [linearPropagator_effectiveConjGenCLM hH L t τ (ρ τ), hint_eq t τ] at hrhs
  · intro hduh t
    have hrhs : ∀ u, ρ u = TauCeti.linearPropagator M u 0 (ρ 0) +
        ∫ s in (0 : ℝ)..u, TauCeti.linearPropagator M u s (f s) := fun u ↦ by
      rw [linearPropagator_effectiveConjGenCLM hH L u 0 (ρ 0), hint_eq u 0]
      exact hduh u 0
    exact (((TauCeti.hasDerivAt_add_iff_eq_linearPropagator_apply_add_integral
      (w := ρ) hM hf 0 (ρ 0)).mpr hrhs).2 t).congr_deriv (hrewrite t).symm

end FlowWithDecidable

end LindbladFlowAndDuhamel

/-! ### 6. Concrete `Fin 2` Qubit Positive, Negative, and Dephasing Duhamel Witnesses -/

section QubitWitnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete `Fin 2` positive witness: $|+\rangle\langle +|$ is a density matrix on `Fin 2`. -/
theorem exists_isDensityMatrix_fin_two :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityMatrix ρ := by
  let v : Fin 2 → ℂ := fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
  refine ⟨ketbraMatrix v, isDensityMatrix_ketbraMatrix ?_⟩
  simp only [v, Complex.norm_real, Real.norm_eq_abs, one_div, Fin.sum_univ_two]; norm_num

/-- Concrete `Fin 2` negative witness: $0 \in M_2(\mathbb{C})$ is not a density matrix. -/
theorem exists_not_isDensityMatrix_fin_two :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ¬ IsDensityMatrix ρ := ⟨0, not_isDensityMatrix_zero⟩

/-- Non-tautology witness: matrix transposition on $M_2(\mathbb{C})$ is not completely positive. -/
theorem not_isCompletelyPositive_transpose_fin_two :
    ¬ IsCompletelyPositive
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ :
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  intro hcp
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  let w : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hq := (hcp 2 (ketbraMatrix v) (posSemidef_ketbraMatrix v)).re_dotProduct_nonneg w
  have hval : (star w ⬝ᵥ
      ((ampliation (Fin 2) (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ :
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (ketbraMatrix v)) *ᵥ w)).re =
      -2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      ampliation_apply, LinearEquiv.coe_toLinearMap, Matrix.transposeLinearEquiv_apply,
      ketbraMatrix_apply, v, w]; norm_num
  rw [RCLike.re_to_complex] at hq; linarith

/-- Single-qubit Pauli-$Z$ Hamiltonian $H = \mathrm{diag}(1, -1)$ on `Fin 2`. -/
def qubitDephaseH : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Single-qubit Pauli-$Z$ dephasing jump operator $L = \mathrm{diag}(1, -1)$ on `Fin 2`. -/
def qubitDephaseL : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.diagonal ![1, -1]

/-- Explicit $2 \times 2$ dephasing trajectory evolving from $|+\rangle\langle +|$ under
`qubitDephaseH` and `qubitDephaseL`. -/
noncomputable def qubitDephaseState (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => (1 / 2 : ℂ)
    | 0, 1 => (1 / 2 : ℂ) * Complex.exp ((-2 - 2 * Complex.I) * (t : ℂ))
    | 1, 0 => (1 / 2 : ℂ) * Complex.exp ((-2 + 2 * Complex.I) * (t : ℂ))
    | 1, 1 => (1 / 2 : ℂ)

private lemma hasDerivAt_qubitDephase_entry {c : ℂ} (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (c * (τ : ℂ)))
      (c * ((1 / 2 : ℂ) * Complex.exp (c * (t : ℂ)))) t := by
  have hof : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hc : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c t := by
    simpa only [mul_one] using hof.const_mul c
  have hexp := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hc
  simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul (1 / 2 : ℂ)

/-- Concrete `Fin 2` open-system Lindblad and Duhamel witness: `qubitDephaseState` is non-constant,
satisfies `IsDensityMatrix (ρ t)` for all $t \ge 0$, solves the Lindblad ODE everywhere, and
satisfies the two-time Duhamel integral equation for all $t, \tau \in \mathbb{R}$. -/
theorem exists_lindblad_duhamel_witness_fin_two :
    ∃ (H : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (L : Unit → Matrix (Fin 2) (Fin 2) ℂ)
      (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      Continuous H ∧ (∀ t, (H t).IsHermitian) ∧ (∀ t, H t ≠ 0) ∧ L () ≠ 0 ∧
      Continuous ρ ∧ ρ 0 ≠ ρ 1 ∧ (∀ t ≥ 0, IsDensityMatrix (ρ t)) ∧
      (∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t) ∧
      (∀ t τ, ρ t = lindbladFlow H L t τ * ρ τ * (lindbladFlow H L t τ)ᴴ +
        ∫ s in τ..t, lindbladFlow H L t s * lindbladJumpOp L (ρ s) * (lindbladFlow H L t s)ᴴ) := by
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ qubitDephaseH
  let L := qubitDephaseL
  let ρ := qubitDephaseState
  have hH_herm : ∀ t, (H t).IsHermitian := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, qubitDephaseH]
  have hH_ne : ∀ t, H t ≠ 0 := fun _ h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [H, qubitDephaseH] at h00
  have hL_ne : L () ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [L, qubitDephaseL] at h00
  have hderiv : ∀ t, HasDerivAt ρ (lindbladOp (H t) L (ρ t)) t := fun t ↦ by
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
      | 0, 0 => (0 : ℂ)
      | 0, 1 => (-2 - 2 * Complex.I) *
          ((1 / 2 : ℂ) * Complex.exp ((-2 - 2 * Complex.I) * (t : ℂ)))
      | 1, 0 => (-2 + 2 * Complex.I) *
          ((1 / 2 : ℂ) * Complex.exp ((-2 + 2 * Complex.I) * (t : ℂ)))
      | 1, 1 => (0 : ℂ)
    let ofCLM : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
    have h00 : HasDerivAt (fun τ ↦ ρ τ 0 0) 0 t := by
      simpa [ρ, qubitDephaseState] using hasDerivAt_const t (1 / 2 : ℂ)
    have h11 : HasDerivAt (fun τ ↦ ρ τ 1 1) 0 t := by
      simpa [ρ, qubitDephaseState] using hasDerivAt_const t (1 / 2 : ℂ)
    have hraw : HasDerivAt (fun τ : ℝ ↦ fun i j : Fin 2 ↦ ρ τ i j) (fun i j ↦ E i j) t := by
      rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
      fin_cases i <;> fin_cases j
      · exact h00
      · exact hasDerivAt_qubitDephase_entry (c := -2 - 2 * Complex.I) t
      · exact hasDerivAt_qubitDephase_entry (c := -2 + 2 * Complex.I) t
      · exact h11
    have hpi : HasDerivAt ρ E t := ofCLM.hasFDerivAt.comp_hasDerivAt t hraw
    refine hpi.congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, H, L, ρ, qubitDephaseH, qubitDephaseL, qubitDephaseState, lindbladOp_apply,
        lindbladian_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hρ_cont : Continuous ρ := continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt
  have h0_dm : IsDensityMatrix (ρ 0) := by
    let v : Fin 2 → ℂ := fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hv_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [hreal]; norm_num
    have heq : ρ 0 = ketbraMatrix v := by
      ext i j
      have hket : ketbraMatrix v i j = (1 / 2 : ℂ) := hv_sq
      rw [hket]; fin_cases i <;> fin_cases j <;> simp [ρ, qubitDephaseState]
    rw [heq]; refine isDensityMatrix_ketbraMatrix ?_
    simp only [v, Complex.norm_real, Real.norm_eq_abs, one_div, Fin.sum_univ_two]; norm_num
  have hne01 : ρ 0 ≠ ρ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp only [ρ, qubitDephaseState, Matrix.of_apply, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, Complex.ofReal_one] at h01
    have hnorm := congrArg norm h01
    have hexp_norm : ‖Complex.exp (-2 - 2 * Complex.I)‖ = Real.exp (-2) := by
      rw [Complex.norm_exp]; simp
    simp only [norm_mul, hexp_norm, norm_div, norm_one, Complex.norm_ofNat] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  exact ⟨H, L, ρ, continuous_const, hH_herm, hH_ne, hL_ne, hρ_cont, hne01,
    fun t ht ↦ isDensityMatrix_of_hasDerivAt_lindbladOp continuous_const hH_herm hderiv h0_dm ht,
    hderiv, (hasDerivAt_lindbladOp_iff_duhamel continuous_const hH_herm hρ_cont).mp hderiv⟩

end QubitWitnesses

end QuantumInformation
