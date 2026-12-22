module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Matrix Immanants, Rational Central Specht Idempotents, and Rectangular Pigeonhole Bounds

This module develops Littlewood--Richardson matrix immanants, rational primitive central Specht
idempotents in the group algebra $K[\mathfrak{S}_n]$ over any commutative $\mathbb{Q}$-algebra $K$,
and rectangular Young-diagram pigeonhole decompositions of the symmetric group algebra.

## Main declarations

* `TauCeti.instDecidablePredMemFiberSubgroup`: decidable membership in `TauCeti.fiberSubgroup b`
  ($\mathfrak{S}_b = \{\tau \mid b \circ \tau = b\} \le \mathrm{Perm}(\iota)$) for finite $\iota$
  and decidable $\kappa$.
* `Matrix.immanant`, `Matrix.immanantLinear`, `Matrix.spechtImmanant`: the $\chi$-immanant, its
  $R$-linear bundling in $\chi$, and the Specht immanant $\mathrm{Imm}^\mu(A)$ ($\mu \vdash n$).
* `Matrix.immanant_const_one_eq_permanent`, `Matrix.immanant_sign_eq_det`,
  `Matrix.spechtImmanant_indiscrete`, `Matrix.spechtImmanant_ones`: unification of the permanent
  and determinant as the $(n)$- and $(1^n)$-Specht immanants.
* `Matrix.immanant_smul_right`, `Matrix.immanant_transpose`, `Matrix.immanant_diagonal`,
  `Matrix.immanant_one`, `Matrix.immanant_submatrix_same`, `Matrix.spechtImmanant_transpose`,
  `Matrix.spechtImmanant_diagonal`, `Matrix.spechtImmanant_one`,
  `Matrix.spechtImmanant_submatrix_same`: scaling, transpose, diagonal, and conjugation symmetries.
* `Matrix.sum_finrank_spechtModule_mul_spechtImmanant`: degree-weighted resolution
  $\sum_{\mu \vdash n} f^\mu\, \mathrm{Imm}^\mu(A) = n! \prod_i A_{i, i}$ of the diagonal product.
* `Matrix.blockOnes`, `Matrix.immanant_submatrix_blockOnes`, `Matrix.immanant_blockOnes`: the
  block-indicator matrix $\mathbf{1}_b$ and its translated immanant formula.
* `TauCeti.spechtChar_inv`, `TauCeti.sum_mul_spechtChar`: inversion invariance and group-sum row
  orthogonality of the integer Specht characters $\chi^\mu$.
* `TauCeti.spechtCentralIdempotent`, `TauCeti.map_spechtCentralIdempotent`,
  `TauCeti.spechtCentralIdempotent_mem_center`, `TauCeti.spechtCentralIdempotent_coeff_one`,
  `TauCeti.spechtCentralIdempotent_ne_zero`,
  `TauCeti.asAlgebraHom_spechtCentralIdempotent_spechtModule`,
  `TauCeti.spechtCentralIdempotent_mul_spechtCentralIdempotent`,
  `TauCeti.isIdempotentElem_spechtCentralIdempotent`, `TauCeti.sum_spechtCentralIdempotent`:
  rational primitive central Specht idempotents $z_\mu \in K[\mathfrak{S}_n]$.
* `TauCeti.succ_le_colLen_or_succ_le_rowLen_of_partition`,
  `TauCeti.colLen_ge_or_rowLen_ge_of_partition_rect_succ`, `TauCeti.spechtColGeIdempotent`,
  `TauCeti.spechtRowGeCompIdempotent`,
  `TauCeti.spechtColGeIdempotent_add_spechtRowGeCompIdempotent`: rectangular pigeonhole bound on
  $N = (r - 1)(c - 1) + 1$ and splitting $e_{\mathrm{col} \ge r} + e_{\mathrm{row} \ge c}' = 1$.
-/

public section

namespace TauCeti
/-- Decidable membership in the block stabilizer `TauCeti.fiberSubgroup b`
($\mathfrak{S}_b = \{\tau \in \mathrm{Perm}(\iota) \mid b \circ \tau = b\}$) when $\iota$ is
finite and $\kappa$ has decidable equality. -/
instance instDecidablePredMemFiberSubgroup {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (b : ι → κ) : DecidablePred (· ∈ fiberSubgroup b) :=
  fun τ ↦ decidable_of_iff (∀ i : ι, b (τ i) = b i) mem_fiberSubgroup.symm
end TauCeti

namespace TauCeti
/-- Every integer Specht character $\chi^\mu$ is invariant under group inversion:
$\chi^\mu(\sigma^{-1}) = \chi^\mu(\sigma)$. -/
@[simp, grind =]
theorem spechtChar_inv {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ σ⁻¹ = spechtChar μ σ :=
  spechtChar_eq_of_partition_eq μ (Nat.Partition.ext (Equiv.Perm.parts_partition_inv σ))

/-- Unnormalized row orthogonality of the integer Specht characters summed over $\mathfrak{S}_n$:
$\sum_{\sigma \in \mathfrak{S}_n} \chi^\mu(\sigma) \chi^\nu(\sigma) = n!\, \delta_{\mu, \nu}$. -/
theorem sum_mul_spechtChar {n : ℕ} (μ ν : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n), spechtChar μ σ * spechtChar ν σ =
      if μ = ν then (n.factorial : ℤ) else 0 :=
  sum_perm_spechtChar_mul_spechtChar μ ν
end TauCeti

namespace Matrix
section ImmanantCommSemiring
variable {ι R : Type*} [Fintype ι] [CommSemiring R]
/-- The $\chi$-immanant $\mathrm{Imm}_\chi(A) = \sum_{\sigma \in \mathrm{Perm}(\iota)} \chi(\sigma)
\prod_{i \in \iota} A_{\sigma(i), i}$ over a commutative semiring $R$. -/
noncomputable def immanant (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) : R :=
  ∑ᶠ σ : Equiv.Perm ι, χ σ * ∏ i : ι, A (σ i) i

/-- Definitional unfolding of `Matrix.immanant` as a finite sum over `Equiv.Perm ι`. -/
theorem immanant_def (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    Matrix.immanant χ A = ∑ᶠ σ : Equiv.Perm ι, χ σ * ∏ i : ι, A (σ i) i := (rfl)

/-- `Finset.univ` sum formula for `Matrix.immanant` when `[DecidableEq ι]` is available. -/
theorem immanant_eq_sum [DecidableEq ι] (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    Matrix.immanant χ A = ∑ σ : Equiv.Perm ι, χ σ * ∏ i : ι, A (σ i) i := by
  rw [immanant_def, finsum_eq_sum_of_fintype]

/-- The $\chi$-immanant of the constant-one weight $\sigma \mapsto 1$ equals $\mathrm{perm}(A)$. -/
@[simp, grind =]
theorem immanant_const_one_eq_permanent [DecidableEq ι] (A : Matrix ι ι R) :
    Matrix.immanant (fun _ ↦ (1 : R)) A = A.permanent := by
  simp [immanant_eq_sum, Matrix.permanent]

/-- The $\chi$-immanant of the zero weight function vanishes. -/
@[simp]
theorem immanant_zero_left (A : Matrix ι ι R) :
    Matrix.immanant (0 : Equiv.Perm ι → R) A = 0 := by classical simp [immanant_eq_sum]

/-- Additivity of `Matrix.immanant` in the weight function $\chi$. -/
theorem immanant_add_left (χ₁ χ₂ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    Matrix.immanant (χ₁ + χ₂) A = Matrix.immanant χ₁ A + Matrix.immanant χ₂ A := by
  classical simp only [immanant_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Matrix.immanant` in the weight function $\chi$. -/
theorem immanant_smul_left (c : R) (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    Matrix.immanant (c • χ) A = c * Matrix.immanant χ A := by
  classical simp only [immanant_eq_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Bundled $R$-linear functional sending $\chi : \mathrm{Perm}(\iota) \to R$ to
$\mathrm{Imm}_\chi(A)$. -/
noncomputable def immanantLinear (A : Matrix ι ι R) : (Equiv.Perm ι → R) →ₗ[R] R where
  toFun χ := Matrix.immanant χ A
  map_add' χ₁ χ₂ := immanant_add_left χ₁ χ₂ A
  map_smul' c χ := by rw [immanant_smul_left, RingHom.id_apply, smul_eq_mul]

/-- Applying `Matrix.immanantLinear A` to $\chi$ evaluates `Matrix.immanant χ A`. -/
@[simp, grind =]
theorem immanantLinear_apply (A : Matrix ι ι R) (χ : Equiv.Perm ι → R) :
    Matrix.immanantLinear A χ = Matrix.immanant χ A := (rfl)

/-- Homogeneous scaling: $\mathrm{Imm}_\chi(c A) = c^{\lvert\iota\rvert} \mathrm{Imm}_\chi(A)$. -/
@[simp, grind =]
theorem immanant_smul_right (χ : Equiv.Perm ι → R) (c : R) (A : Matrix ι ι R) :
    Matrix.immanant χ (c • A) = c ^ Fintype.card ι * Matrix.immanant χ A := by
  classical
  simp only [immanant_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- On an empty index type $\iota$, $\mathrm{Imm}_\chi(A) = \chi(1)$. -/
@[simp]
theorem immanant_isEmpty [IsEmpty ι] (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    Matrix.immanant χ A = χ 1 := by
  classical rw [immanant_eq_sum, Fintype.sum_subsingleton _ 1]; simp

/-- On a nonempty index type $\iota$, the $\chi$-immanant of the zero matrix vanishes. -/
@[simp, grind =]
theorem immanant_zero_right [Nonempty ι] (χ : Equiv.Perm ι → R) :
    Matrix.immanant χ (0 : Matrix ι ι R) = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [immanant_eq_sum]
  exact Finset.sum_eq_zero fun σ _ ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) rfl, mul_zero]

/-- Transpose identity: $\mathrm{Imm}_\chi(A^{\mathsf{T}}) =
\mathrm{Imm}_{\sigma \mapsto \chi(\sigma^{-1})}(A)$. -/
theorem immanant_transpose (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    Matrix.immanant χ Aᵀ = Matrix.immanant (fun σ ↦ χ σ⁻¹) A := by
  classical
  rw [immanant_eq_sum, immanant_eq_sum]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))
    (fun σ ↦ χ σ * ∏ i : ι, Aᵀ (σ i) i)).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  exact (Equiv.prod_comp σ (fun i ↦ Aᵀ (σ⁻¹ i) i)).symm.trans
    (Finset.prod_congr rfl fun i _ ↦ by simp)

/-- Diagonal evaluation: $\mathrm{Imm}_\chi(\mathrm{diag}(d)) = \chi(1) \prod_{i \in \iota} d_i$. -/
@[simp, grind =]
theorem immanant_diagonal [DecidableEq ι] (χ : Equiv.Perm ι → R) (d : ι → R) :
    Matrix.immanant χ (Matrix.diagonal d) = χ 1 * ∏ i : ι, d i := by
  rw [immanant_eq_sum, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hex : ∃ i₀ : ι, σ i₀ ≠ i₀ := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : ∏ i : ι, Matrix.diagonal d (σ i) i = 0 :=
      Finset.prod_eq_zero (f := fun i ↦ Matrix.diagonal d (σ i) i) (Finset.mem_univ i₀)
        (Matrix.diagonal_apply_ne d hi₀)
    rw [hzero, mul_zero]
  · exact fun h1 ↦ False.elim (h1 (Finset.mem_univ 1))

/-- Identity-matrix evaluation: $\mathrm{Imm}_\chi(I) = \chi(1)$. -/
@[simp, grind =]
theorem immanant_one [DecidableEq ι] (χ : Equiv.Perm ι → R) :
    Matrix.immanant χ (1 : Matrix ι ι R) = χ 1 := by
  rw [← Matrix.diagonal_one, immanant_diagonal, Finset.prod_const_one, mul_one]

/-- Simultaneous row-and-column permutation invariance under $\forall \sigma,\;
\chi(\tau \sigma \tau^{-1}) = \chi(\sigma)$. -/
theorem immanant_submatrix_same {χ : Equiv.Perm ι → R} {τ : Equiv.Perm ι}
    (hχ : ∀ σ : Equiv.Perm ι, χ (τ * σ * τ⁻¹) = χ σ) (A : Matrix ι ι R) :
    Matrix.immanant χ (A.submatrix τ τ) = Matrix.immanant χ A := by
  classical
  rw [immanant_eq_sum, immanant_eq_sum]
  have hterm : ∀ σ : Equiv.Perm ι,
      χ σ * ∏ i : ι, (A.submatrix τ τ) (σ i) i =
        χ (τ * σ * τ⁻¹) * ∏ j : ι, A ((τ * σ * τ⁻¹) j) j := fun σ ↦ by
    rw [← hχ σ]
    congr 1
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
      (Equiv.prod_comp τ (fun j ↦ A ((τ * σ * τ⁻¹) j) j))
    simp [Equiv.Perm.mul_apply]
  simp_rw [hterm]
  exact Equiv.sum_comp (MulAut.conj τ).toEquiv (fun σ ↦ χ σ * ∏ j : ι, A (σ j) j)
end ImmanantCommSemiring
section ImmanantCommRing
variable {ι R : Type*} [Fintype ι] [CommRing R]
/-- The $\chi$-immanant of the sign character equals $\det(A)$. -/
@[simp, grind =]
theorem immanant_sign_eq_det [DecidableEq ι] (A : Matrix ι ι R) :
    Matrix.immanant (fun σ ↦ (Equiv.Perm.sign σ : R)) A = A.det := by
  rw [immanant_eq_sum, Matrix.det_apply']

/-- Negation linearity of `Matrix.immanant` in the weight function $\chi$. -/
theorem immanant_neg_left (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    Matrix.immanant (-χ) A = -Matrix.immanant χ A := by
  rw [← immanantLinear_apply, map_neg, immanantLinear_apply]

/-- Subtraction linearity of `Matrix.immanant` in the weight function $\chi$. -/
theorem immanant_sub_left (χ₁ χ₂ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    Matrix.immanant (χ₁ - χ₂) A = Matrix.immanant χ₁ A - Matrix.immanant χ₂ A := by
  rw [← immanantLinear_apply, map_sub, immanantLinear_apply, immanantLinear_apply]
end ImmanantCommRing
section SpechtImmanant
variable {n : ℕ} {R : Type*} [CommRing R]
/-- The Littlewood--Richardson Specht immanant $\mathrm{Imm}^\mu(A) =
\sum_{\sigma \in \mathfrak{S}_n} \chi^\mu(\sigma) \prod_{i \in [n]} A_{\sigma(i), i}$ associated to
a partition $\mu \vdash n$ over a commutative ring $R$. -/
noncomputable def spechtImmanant (μ : n.Partition) (A : Matrix (Fin n) (Fin n) R) : R :=
  Matrix.immanant (fun σ ↦ (TauCeti.spechtChar μ σ : R)) A

/-- Definitional unfolding of `Matrix.spechtImmanant` in terms of `Matrix.immanant`. -/
theorem spechtImmanant_def (μ : n.Partition) (A : Matrix (Fin n) (Fin n) R) :
    Matrix.spechtImmanant μ A =
      Matrix.immanant (fun σ ↦ (TauCeti.spechtChar μ σ : R)) A := (rfl)

/-- Explicit sum expansion of `Matrix.spechtImmanant` over $\mathfrak{S}_n$. -/
theorem spechtImmanant_eq_sum (μ : n.Partition) (A : Matrix (Fin n) (Fin n) R) :
    Matrix.spechtImmanant μ A =
      ∑ σ : Equiv.Perm (Fin n), (TauCeti.spechtChar μ σ : R) * ∏ i : Fin n, A (σ i) i := by
  rw [spechtImmanant_def, immanant_eq_sum]

/-- At the one-row partition $(n)$, the Specht immanant equals the permanent. -/
@[simp, grind =]
theorem spechtImmanant_indiscrete (A : Matrix (Fin n) (Fin n) R) :
    Matrix.spechtImmanant (Nat.Partition.indiscrete n) A = A.permanent := by
  simp [spechtImmanant_def, TauCeti.spechtChar_indiscrete]

/-- At the one-column partition $(1^n)$, the Specht immanant equals the determinant. -/
@[simp, grind =]
theorem spechtImmanant_ones (A : Matrix (Fin n) (Fin n) R) :
    Matrix.spechtImmanant (TauCeti.Nat.Partition.ones n) A = A.det := by
  simp [spechtImmanant_def, TauCeti.spechtChar_ones]

/-- Homogeneous scaling of `Matrix.spechtImmanant`:
$\mathrm{Imm}^\mu(c A) = c^n \mathrm{Imm}^\mu(A)$. -/
@[simp, grind =]
theorem spechtImmanant_smul (μ : n.Partition) (c : R) (A : Matrix (Fin n) (Fin n) R) :
    Matrix.spechtImmanant μ (c • A) = c ^ n * Matrix.spechtImmanant μ A := by
  rw [spechtImmanant_def, immanant_smul_right, Fintype.card_fin, ← spechtImmanant_def]

/-- Transpose invariance: $\mathrm{Imm}^\mu(A^{\mathsf{T}}) = \mathrm{Imm}^\mu(A)$. -/
@[simp, grind =]
theorem spechtImmanant_transpose (μ : n.Partition) (A : Matrix (Fin n) (Fin n) R) :
    Matrix.spechtImmanant μ Aᵀ = Matrix.spechtImmanant μ A := by
  rw [spechtImmanant_def, immanant_transpose]; simp [spechtImmanant_def]

/-- Diagonal evaluation: $\mathrm{Imm}^\mu(\mathrm{diag}(d)) = f^\mu \prod_{i \in [n]} d_i$. -/
@[simp, grind =]
theorem spechtImmanant_diagonal (μ : n.Partition) (d : Fin n → R) :
    Matrix.spechtImmanant μ (Matrix.diagonal d) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : R) * ∏ i : Fin n, d i := by
  rw [spechtImmanant_def, immanant_diagonal, TauCeti.spechtChar_one, Int.cast_natCast]

/-- Identity-matrix evaluation: $\mathrm{Imm}^\mu(I_n) = f^\mu \cdot 1_R$. -/
@[simp, grind =]
theorem spechtImmanant_one (μ : n.Partition) :
    Matrix.spechtImmanant μ (1 : Matrix (Fin n) (Fin n) R) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : R) := by
  rw [spechtImmanant_def, immanant_one, TauCeti.spechtChar_one, Int.cast_natCast]

/-- Simultaneous row-and-column permutation invariance of the Specht immanant. -/
@[simp, grind =]
theorem spechtImmanant_submatrix_same (μ : n.Partition) (τ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) :
    Matrix.spechtImmanant μ (A.submatrix τ τ) = Matrix.spechtImmanant μ A := by
  rw [spechtImmanant_def, spechtImmanant_def]
  exact immanant_submatrix_same (fun σ ↦ by rw [TauCeti.spechtChar_conj]) A

/-- Degree-weighted resolution of the diagonal product across all partitions $\mu \vdash n$:
$\sum_{\mu \vdash n} f^\mu\, \mathrm{Imm}^\mu(A) = n! \prod_{i \in [n]} A_{i, i}$. -/
theorem sum_finrank_spechtModule_mul_spechtImmanant (A : Matrix (Fin n) (Fin n) R) :
    ∑ μ : n.Partition,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : R) * Matrix.spechtImmanant μ A =
      (n.factorial : R) * ∏ i : Fin n, A i i := by
  simp_rw [spechtImmanant_eq_sum, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hcol : ∀ σ : Equiv.Perm (Fin n),
      ∑ μ : n.Partition,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : R) *
          (TauCeti.spechtChar μ σ : R) =
      if σ = 1 then (n.factorial : R) else 0 := fun σ ↦ by
    have h := congrArg (Int.cast : ℤ → R) (TauCeti.sum_finrank_spechtModule_mul_spechtChar σ)
    push_cast at h
    simpa [apply_ite (Int.cast : ℤ → R)] using h
  simp_rw [hcol, ite_mul, zero_mul]
  simp
end SpechtImmanant
section BlockOnes

/-- The block-indicator matrix $\mathbf{1}_b \in M_\iota(R)$ associated to $b : \iota \to \kappa$
(without decidable equality on $\kappa$), equal to $1$ when $b(i) = b(j)$ and $0$ otherwise. -/
noncomputable def blockOnes (R : Type*) [Zero R] [One R] {ι κ : Type*} (b : ι → κ) :
    Matrix ι ι R :=
  Matrix.of fun i j ↦ by classical exact if b i = b j then 1 else 0

/-- Definitional unfolding of `Matrix.blockOnes`. -/
theorem blockOnes_def (R : Type*) [Zero R] [One R] {ι κ : Type*} (b : ι → κ) :
    Matrix.blockOnes R b =
      Matrix.of fun i j ↦ by classical exact if b i = b j then 1 else 0 := (rfl)

/-- Entry evaluation of `Matrix.blockOnes`: `1` if `b i = b j` and `0` otherwise. -/
@[simp, grind =]
theorem blockOnes_apply {R : Type*} [Zero R] [One R] {ι κ : Type*} (b : ι → κ) (i j : ι)
    [Decidable (b i = b j)] :
    Matrix.blockOnes R b i j = if b i = b j then 1 else 0 := by
  by_cases h : b i = b j <;> simp [blockOnes_def, h]

/-- Entry evaluation of `Matrix.blockOnes` on indices in the same fiber of $b$. -/
theorem blockOnes_apply_of_eq {R : Type*} [Zero R] [One R] {ι κ : Type*}
    {b : ι → κ} {i j : ι} (h : b i = b j) : Matrix.blockOnes R b i j = 1 := by
  classical simp [h]

/-- Entry evaluation of `Matrix.blockOnes` on indices in distinct fibers of $b$. -/
theorem blockOnes_apply_of_ne {R : Type*} [Zero R] [One R] {ι κ : Type*}
    {b : ι → κ} {i j : ι} (h : b i ≠ b j) : Matrix.blockOnes R b i j = 0 := by
  classical simp [h]

/-- Every block-indicator matrix `Matrix.blockOnes R b` is symmetric. -/
@[simp, grind =]
theorem transpose_blockOnes (R : Type*) [Zero R] [One R] {ι κ : Type*} (b : ι → κ) :
    (Matrix.blockOnes R b)ᵀ = Matrix.blockOnes R b := by ext i j; classical simp [eq_comm]

/-- Translated block-ones immanant identity: writing $(P_g \mathbf{1}_b)_{i, j} =
(\mathbf{1}_b)_{g^{-1}(i), j}$, $\mathrm{Imm}_\chi(P_g \mathbf{1}_b) =
\sum_{\tau \in \mathfrak{S}_b} \chi(g \tau)$. -/
theorem immanant_submatrix_blockOnes {ι κ R : Type*} [Fintype ι] [CommSemiring R]
    (χ : Equiv.Perm ι → R) (b : ι → κ) (g : Equiv.Perm ι) :
    Matrix.immanant χ ((Matrix.blockOnes R b).submatrix ⇑(g⁻¹) id) =
      ∑ᶠ τ : TauCeti.fiberSubgroup b, χ (g * τ) := by
  classical
  have hprod : ∀ σ : Equiv.Perm ι,
      ∏ i : ι, ((Matrix.blockOnes R b).submatrix ⇑(g⁻¹) id) (σ i) i =
        if g⁻¹ * σ ∈ TauCeti.fiberSubgroup b then (1 : R) else 0 := fun σ ↦ by
    by_cases hmem : g⁻¹ * σ ∈ TauCeti.fiberSubgroup b
    · rw [ite_eq_left hmem]
      exact Finset.prod_eq_one fun i _ ↦
        blockOnes_apply_of_eq (TauCeti.mem_fiberSubgroup.mp hmem i)
    · rw [ite_eq_right hmem]
      rw [TauCeti.mem_fiberSubgroup] at hmem
      push Not at hmem
      obtain ⟨i, hi⟩ := hmem
      exact Finset.prod_eq_zero (Finset.mem_univ i) (blockOnes_apply_of_ne hi)
  rw [immanant_eq_sum, finsum_eq_sum_of_fintype]
  simp_rw [hprod, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (τ : TauCeti.fiberSubgroup b) _ ↦ g * (τ : Equiv.Perm ι))
    (fun τ _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel h))
    (fun σ hσ ↦ ⟨⟨g⁻¹ * σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _,
      mul_inv_cancel_left g σ⟩) (fun _ _ ↦ rfl)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_mul_cancel_left, SetLike.coe_mem]

/-- `Finset.univ` sum form of `Matrix.immanant_submatrix_blockOnes`. -/
theorem immanant_submatrix_blockOnes_eq_sum {ι κ R : Type*} [Fintype ι] [CommSemiring R]
    (χ : Equiv.Perm ι → R) (b : ι → κ) [Fintype (TauCeti.fiberSubgroup b)]
    (g : Equiv.Perm ι) :
    Matrix.immanant χ ((Matrix.blockOnes R b).submatrix ⇑(g⁻¹) id) =
      ∑ τ : TauCeti.fiberSubgroup b, χ (g * τ) := by
  rw [immanant_submatrix_blockOnes, finsum_eq_sum_of_fintype]

/-- Untranslated block-ones immanant identity:
$\mathrm{Imm}_\chi(\mathbf{1}_b) = \sum_{\tau \in \mathfrak{S}_b} \chi(\tau)$. -/
theorem immanant_blockOnes {ι κ R : Type*} [Fintype ι] [CommSemiring R]
    (χ : Equiv.Perm ι → R) (b : ι → κ) :
    Matrix.immanant χ (Matrix.blockOnes R b) =
      ∑ᶠ τ : TauCeti.fiberSubgroup b, χ τ := by
  simpa only [inv_one, Equiv.Perm.coe_one, Matrix.submatrix_id_id, one_mul] using
    immanant_submatrix_blockOnes χ b 1

/-- `Finset.univ` sum form of `Matrix.immanant_blockOnes`. -/
theorem immanant_blockOnes_eq_sum {ι κ R : Type*} [Fintype ι] [CommSemiring R]
    (χ : Equiv.Perm ι → R) (b : ι → κ) [Fintype (TauCeti.fiberSubgroup b)] :
    Matrix.immanant χ (Matrix.blockOnes R b) =
      ∑ τ : TauCeti.fiberSubgroup b, χ τ := by
  rw [immanant_blockOnes, finsum_eq_sum_of_fintype]
end BlockOnes
end Matrix

namespace TauCeti
section CentralIdempotents

/-- The primitive central Specht idempotent
$z_\mu = \frac{f^\mu}{n!} \sum_{\sigma \in \mathfrak{S}_n} \chi^\mu(\sigma)\, \sigma \in
K[\mathfrak{S}_n]$ associated to $\mu \vdash n$ over any commutative $\mathbb{Q}$-algebra $K$. -/
noncomputable def spechtCentralIdempotent (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ}
    (μ : n.Partition) : MonoidAlgebra K (Equiv.Perm (Fin n)) :=
  algebraMap ℚ K
      ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) •
    ∑ σ : Equiv.Perm (Fin n), (spechtChar μ σ : K) • MonoidAlgebra.single σ 1

/-- Definitional unfolding of `TauCeti.spechtCentralIdempotent`. -/
theorem spechtCentralIdempotent_def (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ}
    (μ : n.Partition) :
    spechtCentralIdempotent K μ =
      algebraMap ℚ K
          ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) •
        ∑ σ : Equiv.Perm (Fin n), (spechtChar μ σ : K) • MonoidAlgebra.single σ 1 := (rfl)

/-- Any $\mathbb{Q}$-algebra homomorphism $f : K \to_{\mathbb{Q}} L$ transports
`spechtCentralIdempotent K μ` to `spechtCentralIdempotent L μ`. -/
@[simp, grind =]
theorem map_spechtCentralIdempotent {K L : Type*} [CommRing K] [Algebra ℚ K]
    [CommRing L] [Algebra ℚ L] (f : K →ₐ[ℚ] L) {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) f (spechtCentralIdempotent K μ) =
      spechtCentralIdempotent L μ := by
  rw [spechtCentralIdempotent_def, spechtCentralIdempotent_def,
    IsScalarTower.algebraMap_smul K, IsScalarTower.algebraMap_smul L, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, MonoidAlgebra.mapAlgHom_single,
    map_one]

/-- Coefficient of $\sigma \in \mathfrak{S}_n$ in `spechtCentralIdempotent K μ`. -/
theorem spechtCentralIdempotent_coeff (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ}
    (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtCentralIdempotent K μ).coeff σ =
      algebraMap ℚ K
          ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) *
        (spechtChar μ σ : K) := by
  classical
  rw [spechtCentralIdempotent_def, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_sum]
  congr 1
  rw [sum_apply, Finset.sum_eq_single σ]
  · simp
  · exact fun τ _ hτ ↦ by simp [hτ]
  · exact fun hσ ↦ False.elim (hσ (Finset.mem_univ σ))

/-- The coefficient of $z_\mu \in K[\mathfrak{S}_n]$ at $1 \in \mathfrak{S}_n$ equals
$(f^\mu)^2 / n!$. -/
@[simp, grind =]
theorem spechtCentralIdempotent_coeff_one (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ}
    (μ : n.Partition) :
    (spechtCentralIdempotent K μ).coeff 1 =
      algebraMap ℚ K
        ((Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 : ℚ) / (n.factorial : ℚ)) := by
  rw [spechtCentralIdempotent_coeff, spechtChar_one]
  have hcast : ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℤ) : K) =
      algebraMap ℚ K (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) := by simp
  rw [hcast, ← map_mul]
  exact congrArg (algebraMap ℚ K) (by ring)

/-- Over every nontrivial commutative $\mathbb{Q}$-algebra $K$, $z_\mu \ne 0$. -/
theorem spechtCentralIdempotent_ne_zero (K : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K]
    {n : ℕ} (μ : n.Partition) : spechtCentralIdempotent K μ ≠ 0 := by
  intro h
  have h1 := congrArg (fun x ↦ x.coeff 1) h
  rw [spechtCentralIdempotent_coeff_one, MonoidAlgebra.coeff_zero] at h1
  have hpos : (0 : ℚ) <
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 : ℚ) / (n.factorial : ℚ) := by
    have hf : 0 < Module.finrank ℚ (spechtModule (R := ℚ) μ) := finrank_spechtModule_pos μ
    have hn : 0 < n.factorial := Nat.factorial_pos n
    positivity
  exact (IsUnit.mk0 _ hpos.ne').map (algebraMap ℚ K) |>.ne_zero h1

/-- Every Specht idempotent $z_\mu$ lies in the center $Z(K[\mathfrak{S}_n])$. -/
theorem spechtCentralIdempotent_mem_center (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ}
    (μ : n.Partition) :
    spechtCentralIdempotent K μ ∈
      Subalgebra.center K (MonoidAlgebra K (Equiv.Perm (Fin n))) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | single τ r =>
    have hr : MonoidAlgebra.single τ r = r • MonoidAlgebra.single τ (1 : K) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hr, spechtCentralIdempotent_def, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm]
    congr 2
    rw [Finset.mul_sum, Finset.sum_mul]
    have hconj : ∀ σ : Equiv.Perm (Fin n),
        MonoidAlgebra.single τ (1 : K) * ((spechtChar μ σ : K) • MonoidAlgebra.single σ 1) =
          (spechtChar μ (τ * σ * τ⁻¹) : K) •
            MonoidAlgebra.single ((τ * σ * τ⁻¹) * τ) 1 := fun σ ↦ by
      rw [spechtChar_conj, inv_mul_cancel_right, mul_smul_comm, MonoidAlgebra.single_mul_single,
        one_mul]
    simp_rw [hconj]
    refine (Equiv.sum_comp (MulAut.conj τ).toEquiv
      (fun σ ↦ (spechtChar μ σ : K) • MonoidAlgebra.single (σ * τ) (1 : K))).trans
      (Finset.sum_congr rfl fun σ _ ↦ ?_)
    rw [smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

/-- Projector action of $z_\mu \in \mathbb{Q}[\mathfrak{S}_n]$ on $S^\nu$: $z_\mu$ acts as
$\mathrm{id}$ when $\mu = \nu$ and as $0$ when $\mu \ne \nu$. -/
theorem asAlgebraHom_spechtCentralIdempotent_spechtModule {n : ℕ} (μ ν : n.Partition) :
    Representation.asAlgebraHom (spechtModule (R := ℚ) ν).ρ (spechtCentralIdempotent ℚ μ) =
      if μ = ν then LinearMap.id else 0 := by
  let ρ : Representation ℚ (Equiv.Perm (Fin n)) (spechtModule (R := ℚ) ν) :=
    (spechtModule (R := ℚ) ν).ρ
  let z := spechtCentralIdempotent ℚ μ
  have hz : ∀ g : Equiv.Perm (Fin n),
      MonoidAlgebra.single g (1 : ℚ) * z = z * MonoidAlgebra.single g 1 :=
    fun g ↦ Subalgebra.mem_center_iff.mp (spechtCentralIdempotent_mem_center ℚ μ) _
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := ρ.asAlgebraHom z
      isIntertwining' g := by
        have h := congrArg ρ.asAlgebraHom (hz g).symm
        simpa only [map_mul, Module.End.mul_eq_comp, Representation.asAlgebraHom_single_one]
          using h }
  obtain ⟨α, hα⟩ := (algebraMap_intertwiningMap_spechtModule_bijective ν).surjective f
  have hT : ρ.asAlgebraHom z = α • LinearMap.id := LinearMap.ext fun v ↦ by
    have hv := DFunLike.congr_fun hα v
    change α • v = ρ.asAlgebraHom z v at hv
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using hv.symm
  have htr1 : LinearMap.trace ℚ (spechtModule (R := ℚ) ν) (ρ.asAlgebraHom z) =
      α * (Module.finrank ℚ (spechtModule (R := ℚ) ν) : ℚ) := by
    rw [hT, map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr2 : LinearMap.trace ℚ (spechtModule (R := ℚ) ν) (ρ.asAlgebraHom z) =
      if μ = ν then (Module.finrank ℚ (spechtModule (R := ℚ) ν) : ℚ) else 0 := by
    rw [show z = spechtCentralIdempotent ℚ μ from rfl, spechtCentralIdempotent_def,
      Algebra.algebraMap_self, RingHom.id_apply, map_smul, map_sum, map_smul, map_sum]
    have hchar : ∀ σ : Equiv.Perm (Fin n),
        LinearMap.trace ℚ (spechtModule (R := ℚ) ν)
            (ρ.asAlgebraHom ((spechtChar μ σ : ℚ) • MonoidAlgebra.single σ 1)) =
          (spechtChar μ σ : ℚ) * (spechtChar ν σ : ℚ) := fun σ ↦ by
      rw [map_smul, Representation.asAlgebraHom_single_one, map_smul, smul_eq_mul]
      exact congrArg ((spechtChar μ σ : ℚ) * ·) (spechtChar_cast ν σ).symm
    simp_rw [hchar]
    have hsum : ∑ σ : Equiv.Perm (Fin n), (spechtChar μ σ : ℚ) * (spechtChar ν σ : ℚ) =
        if μ = ν then (n.factorial : ℚ) else 0 := by
      have h := congrArg (Int.cast : ℤ → ℚ) (sum_perm_spechtChar_mul_spechtChar μ ν)
      push_cast at h
      simpa [apply_ite (Int.cast : ℤ → ℚ)] using h
    rw [hsum, smul_eq_mul]
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    split_ifs with hμν
    · subst hμν; field_simp
    · simp
  have hνpos : (Module.finrank ℚ (spechtModule (R := ℚ) ν) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos ν).ne'
  have hα_val : α = if μ = ν then 1 else 0 := by
    apply mul_right_cancel₀ hνpos
    rw [← htr1, htr2]
    split_ifs <;> simp
  change ρ.asAlgebraHom z = _
  rw [hT, hα_val]
  split_ifs <;> simp

/-- Multiplication law for central Specht idempotents in $K[\mathfrak{S}_n]$:
$z_\mu z_\nu = z_\mu$ if $\mu = \nu$ and $0$ otherwise. -/
@[simp, grind =]
theorem spechtCentralIdempotent_mul_spechtCentralIdempotent
    (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ} (μ ν : n.Partition) :
    spechtCentralIdempotent K μ * spechtCentralIdempotent K ν =
      if μ = ν then spechtCentralIdempotent K μ else 0 := by
  have hQ : spechtCentralIdempotent ℚ μ * spechtCentralIdempotent ℚ ν =
      if μ = ν then spechtCentralIdempotent ℚ μ else 0 := by
    let ρ : Representation ℚ (Equiv.Perm (Fin n)) (spechtModule (R := ℚ) ν) :=
      (spechtModule (R := ℚ) ν).ρ
    let z := spechtCentralIdempotent ℚ μ
    have hz_sum : z = ∑ g : Equiv.Perm (Fin n), z.coeff g • MonoidAlgebra.single g 1 := by
      ext σ; classical
      rw [MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_single σ]
      · simp
      · exact fun τ _ hτ ↦ by simp [hτ]
      · exact fun hσ ↦ False.elim (hσ (Finset.mem_univ σ))
    calc spechtCentralIdempotent ℚ μ * spechtCentralIdempotent ℚ ν
        = z * (((Module.finrank ℚ (spechtModule (R := ℚ) ν) : ℚ) / (n.factorial : ℚ)) •
            ∑ h : Equiv.Perm (Fin n), (spechtChar ν h : ℚ) • MonoidAlgebra.single h 1) := by
          rw [spechtCentralIdempotent_def ℚ ν, Algebra.algebraMap_self, RingHom.id_apply]
      _ = ((Module.finrank ℚ (spechtModule (R := ℚ) ν) : ℚ) / (n.factorial : ℚ)) •
            ∑ τ : Equiv.Perm (Fin n),
              (∑ g : Equiv.Perm (Fin n),
                z.coeff g * LinearMap.trace ℚ (spechtModule (R := ℚ) ν) (ρ g ∘ₗ ρ τ⁻¹)) •
                MonoidAlgebra.single τ 1 := by
          rw [mul_smul_comm]
          congr 1
          conv_lhs => rw [hz_sum]
          rw [Finset.sum_mul]
          have hinner : ∀ g : Equiv.Perm (Fin n),
              (z.coeff g • MonoidAlgebra.single g (1 : ℚ)) *
                (∑ h : Equiv.Perm (Fin n), (spechtChar ν h : ℚ) • MonoidAlgebra.single h 1) =
              ∑ τ : Equiv.Perm (Fin n),
                (z.coeff g * LinearMap.trace ℚ (spechtModule (R := ℚ) ν) (ρ g ∘ₗ ρ τ⁻¹)) •
                  MonoidAlgebra.single τ 1 := fun g ↦ by
            rw [Finset.mul_sum]
            refine (Equiv.sum_comp (Equiv.mulLeft g⁻¹)
              (fun h ↦ (z.coeff g • MonoidAlgebra.single g (1 : ℚ)) *
                ((spechtChar ν h : ℚ) • MonoidAlgebra.single h 1))).symm.trans
              (Finset.sum_congr rfl fun τ _ ↦ ?_)
            change (z.coeff g • MonoidAlgebra.single g (1 : ℚ)) *
                ((spechtChar ν (g⁻¹ * τ) : ℚ) • MonoidAlgebra.single (g⁻¹ * τ) 1) = _
            rw [smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
              mul_inv_cancel_left, smul_smul]
            congr 1
            have hinv : spechtChar ν (g⁻¹ * τ) = spechtChar ν (g * τ⁻¹) := by
              rw [← spechtChar_inv, mul_inv_rev, inv_inv]
              simpa [mul_assoc] using (spechtChar_conj ν (τ⁻¹ * g) τ).symm
            rw [hinv, spechtChar_cast, ← Module.End.mul_eq_comp, ← map_mul]
            rfl
          simp_rw [hinner]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_smul.symm
      _ = if μ = ν then spechtCentralIdempotent ℚ μ else 0 := by
          have hlin : ∀ τ : Equiv.Perm (Fin n),
              ∑ g : Equiv.Perm (Fin n),
                z.coeff g * LinearMap.trace ℚ (spechtModule (R := ℚ) ν) (ρ g ∘ₗ ρ τ⁻¹) =
              if μ = ν then (spechtChar μ τ : ℚ) else 0 := fun τ ↦ by
            have hsum : ∑ g : Equiv.Perm (Fin n),
                z.coeff g * LinearMap.trace ℚ (spechtModule (R := ℚ) ν) (ρ g ∘ₗ ρ τ⁻¹) =
              LinearMap.trace ℚ (spechtModule (R := ℚ) ν)
                (Representation.asAlgebraHom (spechtModule (R := ℚ) ν).ρ
                  (spechtCentralIdempotent ℚ μ) ∘ₗ ρ τ⁻¹) := by
              change _ = LinearMap.trace ℚ _ (ρ.asAlgebraHom z ∘ₗ ρ τ⁻¹)
              rw [Representation.asAlgebraHom_eq_sum, ← Module.End.mul_eq_comp, Finset.sum_mul,
                map_sum]
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              rw [smul_mul_assoc, Module.End.mul_eq_comp, map_smul, smul_eq_mul]
            rw [hsum, asAlgebraHom_spechtCentralIdempotent_spechtModule μ ν]
            rcases eq_or_ne μ ν with rfl | hne
            · rw [ite_eq_left rfl, ite_eq_left rfl, LinearMap.id_comp, ← spechtChar_inv μ τ,
                spechtChar_cast]; rfl
            · rw [ite_eq_right hne, ite_eq_right hne, LinearMap.zero_comp, map_zero]
          simp_rw [hlin]
          rcases eq_or_ne μ ν with rfl | hne
          · rw [ite_eq_left rfl, spechtCentralIdempotent_def ℚ μ, Algebra.algebraMap_self,
              RingHom.id_apply]
            refine congrArg _ (Finset.sum_congr rfl fun τ _ ↦ ?_)
            rw [ite_eq_left rfl]
          · rw [ite_eq_right hne, Finset.sum_eq_zero (fun τ _ ↦ ?_), smul_zero]
            rw [ite_eq_right hne, zero_smul]
  have hmap := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ K)) hQ
  rw [map_mul, map_spechtCentralIdempotent, map_spechtCentralIdempotent] at hmap
  rw [hmap]
  split_ifs with hμν
  · rw [map_spechtCentralIdempotent]
  · exact map_zero _

/-- Every central Specht idempotent $z_\mu \in K[\mathfrak{S}_n]$ satisfies $z_\mu^2 = z_\mu$. -/
theorem isIdempotentElem_spechtCentralIdempotent (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ}
    (μ : n.Partition) : IsIdempotentElem (spechtCentralIdempotent K μ) := by
  rw [IsIdempotentElem, spechtCentralIdempotent_mul_spechtCentralIdempotent, ite_eq_left rfl]

/-- Complete resolution of the identity in $K[\mathfrak{S}_n]$:
$\sum_{\mu \vdash n} z_\mu = 1$. -/
@[simp, grind =]
theorem sum_spechtCentralIdempotent (K : Type*) [CommRing K] [Algebra ℚ K] (n : ℕ) :
    ∑ μ : n.Partition, spechtCentralIdempotent K μ = 1 := by
  have hQ : ∑ μ : n.Partition, spechtCentralIdempotent ℚ μ = 1 := by
    ext σ; classical
    rw [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp_rw [spechtCentralIdempotent_coeff, Algebra.algebraMap_self, RingHom.id_apply,
      div_eq_mul_inv, mul_right_comm _ (n.factorial : ℚ)⁻¹, ← Finset.sum_mul]
    have hcol : ∑ μ : n.Partition,
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) * (spechtChar μ σ : ℚ) =
        if σ = 1 then (n.factorial : ℚ) else 0 := by
      have h := congrArg (Int.cast : ℤ → ℚ) (sum_finrank_spechtModule_mul_spechtChar σ)
      push_cast at h
      simpa [apply_ite (Int.cast : ℤ → ℚ)] using h
    rw [hcol]
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    split_ifs with h1
    · exact mul_inv_cancel₀ hfac
    · exact zero_mul _
  have hmap := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ K)) hQ
  simpa only [map_sum, map_spechtCentralIdempotent, map_one] using hmap

/-- Multiplying two partial sums of central Specht idempotents over $s, t \subseteq
\mathrm{Partition}(n)$ yields the partial sum over $s \cap t$. -/
theorem sum_spechtCentralIdempotent_mul_sum_spechtCentralIdempotent
    (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ} (s t : Finset n.Partition) :
    (∑ μ ∈ s, spechtCentralIdempotent K μ) * (∑ ν ∈ t, spechtCentralIdempotent K ν) =
      ∑ μ ∈ s ∩ t, spechtCentralIdempotent K μ := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, spechtCentralIdempotent_mul_spechtCentralIdempotent]
  refine (Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_ite_eq t μ (fun _ ↦ spechtCentralIdempotent K μ)).trans ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
end CentralIdempotents
section RectangularSplitting

/-- Subtraction-free rectangular pigeonhole bound: for any $a, b \in \mathbb{N}$, every partition
$\mu \vdash ab + 1$ satisfies $\mu(\mu)'_0 \ge a + 1$ or $\mu(\mu)_0 \ge b + 1$. -/
theorem succ_le_colLen_or_succ_le_rowLen_of_partition {a b : ℕ} (μ : (a * b + 1).Partition) :
    a + 1 ≤ (YoungDiagram.ofPartition μ).colLen 0 ∨
      b + 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
  set D := YoungDiagram.ofPartition μ
  by_contra h
  rw [not_or, not_le, not_le] at h
  have hcol : D.colLen 0 ≤ a := Nat.lt_succ_iff.mp h.1
  have hrow : D.rowLen 0 ≤ b := Nat.lt_succ_iff.mp h.2
  have hcard : D.card = a * b + 1 := YoungDiagram.card_ofPartition μ
  have hsum : D.card = ∑ i ∈ Finset.range a, D.rowLen i :=
    YoungDiagram.card_eq_sum_range_rowLen D hcol
  have hle : ∑ i ∈ Finset.range a, D.rowLen i ≤ ∑ _ ∈ Finset.range a, b :=
    Finset.sum_le_sum fun i _ ↦ (D.rowLen_anti 0 i i.zero_le).trans hrow
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← hsum, hcard] at hle
  omega

/-- Rectangular Young-diagram pigeonhole bound: for all $r, c \ge 1$ and
$N = (r - 1)(c - 1) + 1$, every partition $\mu \vdash N$ satisfies $\mu(\mu)'_0 \ge r$ or
$\mu(\mu)_0 \ge c$. -/
theorem colLen_ge_or_rowLen_ge_of_partition_rect_succ {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c)
    (μ : ((r - 1) * (c - 1) + 1).Partition) :
    r ≤ (YoungDiagram.ofPartition μ).colLen 0 ∨
      c ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
  have h := succ_le_colLen_or_succ_le_rowLen_of_partition μ
  rwa [Nat.sub_add_cancel hr, Nat.sub_add_cancel hc] at h

/-- The central idempotent $e_{\mathrm{col} \ge r} = \sum_{\mu \vdash N,\, \mu(\mu)'_0 \ge r} z_\mu$
in $K[\mathfrak{S}_N]$ ($N = (r - 1)(c - 1) + 1$). -/
noncomputable def spechtColGeIdempotent (K : Type*) [CommRing K] [Algebra ℚ K] (r c : ℕ) :
    MonoidAlgebra K (Equiv.Perm (Fin ((r - 1) * (c - 1) + 1))) :=
  ∑ μ ∈ Finset.univ.filter (fun μ : ((r - 1) * (c - 1) + 1).Partition ↦
      r ≤ (YoungDiagram.ofPartition μ).colLen 0),
    spechtCentralIdempotent K μ

/-- Definitional unfolding of `TauCeti.spechtColGeIdempotent`. -/
theorem spechtColGeIdempotent_def (K : Type*) [CommRing K] [Algebra ℚ K] (r c : ℕ) :
    spechtColGeIdempotent K r c =
      ∑ μ ∈ Finset.univ.filter (fun μ : ((r - 1) * (c - 1) + 1).Partition ↦
          r ≤ (YoungDiagram.ofPartition μ).colLen 0),
        spechtCentralIdempotent K μ := (rfl)

/-- Any $\mathbb{Q}$-algebra homomorphism $f : K \to_{\mathbb{Q}} L$ transports
`spechtColGeIdempotent K r c` to `spechtColGeIdempotent L r c`. -/
@[simp, grind =]
theorem map_spechtColGeIdempotent {K L : Type*} [CommRing K] [Algebra ℚ K]
    [CommRing L] [Algebra ℚ L] (f : K →ₐ[ℚ] L) (r c : ℕ) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin ((r - 1) * (c - 1) + 1))) f
        (spechtColGeIdempotent K r c) =
      spechtColGeIdempotent L r c := by
  simp [spechtColGeIdempotent_def]

/-- The complementary central idempotent $e_{\mathrm{row} \ge c}' =
\sum_{\mu \vdash N,\, \mu(\mu)'_0 < r,\, \mu(\mu)_0 \ge c} z_\mu$ in $K[\mathfrak{S}_N]$
($N = (r - 1)(c - 1) + 1$). -/
noncomputable def spechtRowGeCompIdempotent (K : Type*) [CommRing K] [Algebra ℚ K] (r c : ℕ) :
    MonoidAlgebra K (Equiv.Perm (Fin ((r - 1) * (c - 1) + 1))) :=
  ∑ μ ∈ Finset.univ.filter (fun μ : ((r - 1) * (c - 1) + 1).Partition ↦
      (YoungDiagram.ofPartition μ).colLen 0 < r ∧ c ≤ (YoungDiagram.ofPartition μ).rowLen 0),
    spechtCentralIdempotent K μ

/-- Definitional unfolding of `TauCeti.spechtRowGeCompIdempotent`. -/
theorem spechtRowGeCompIdempotent_def (K : Type*) [CommRing K] [Algebra ℚ K] (r c : ℕ) :
    spechtRowGeCompIdempotent K r c =
      ∑ μ ∈ Finset.univ.filter (fun μ : ((r - 1) * (c - 1) + 1).Partition ↦
          (YoungDiagram.ofPartition μ).colLen 0 < r ∧
            c ≤ (YoungDiagram.ofPartition μ).rowLen 0),
        spechtCentralIdempotent K μ := (rfl)

/-- Any $\mathbb{Q}$-algebra homomorphism $f : K \to_{\mathbb{Q}} L$ transports
`spechtRowGeCompIdempotent K r c` to `spechtRowGeCompIdempotent L r c`. -/
@[simp, grind =]
theorem map_spechtRowGeCompIdempotent {K L : Type*} [CommRing K] [Algebra ℚ K]
    [CommRing L] [Algebra ℚ L] (f : K →ₐ[ℚ] L) (r c : ℕ) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin ((r - 1) * (c - 1) + 1))) f
        (spechtRowGeCompIdempotent K r c) =
      spechtRowGeCompIdempotent L r c := by
  simp [spechtRowGeCompIdempotent_def]

/-- Centrality of $e_{\mathrm{col} \ge r}$ in $K[\mathfrak{S}_N]$. -/
theorem spechtColGeIdempotent_mem_center (K : Type*) [CommRing K] [Algebra ℚ K] (r c : ℕ) :
    spechtColGeIdempotent K r c ∈
      Subalgebra.center K (MonoidAlgebra K (Equiv.Perm (Fin ((r - 1) * (c - 1) + 1)))) :=
  (Subalgebra.center K _).sum_mem fun μ _ ↦ spechtCentralIdempotent_mem_center K μ

/-- Centrality of $e_{\mathrm{row} \ge c}'$ in $K[\mathfrak{S}_N]$. -/
theorem spechtRowGeCompIdempotent_mem_center (K : Type*) [CommRing K] [Algebra ℚ K] (r c : ℕ) :
    spechtRowGeCompIdempotent K r c ∈
      Subalgebra.center K (MonoidAlgebra K (Equiv.Perm (Fin ((r - 1) * (c - 1) + 1)))) :=
  (Subalgebra.center K _).sum_mem fun μ _ ↦ spechtCentralIdempotent_mem_center K μ

/-- Idempotence of $e_{\mathrm{col} \ge r}$ in $K[\mathfrak{S}_N]$. -/
theorem isIdempotentElem_spechtColGeIdempotent (K : Type*) [CommRing K] [Algebra ℚ K]
    (r c : ℕ) : IsIdempotentElem (spechtColGeIdempotent K r c) := by
  rw [IsIdempotentElem, spechtColGeIdempotent_def,
    sum_spechtCentralIdempotent_mul_sum_spechtCentralIdempotent, Finset.inter_self]

/-- Idempotence of $e_{\mathrm{row} \ge c}'$ in $K[\mathfrak{S}_N]$. -/
theorem isIdempotentElem_spechtRowGeCompIdempotent (K : Type*) [CommRing K] [Algebra ℚ K]
    (r c : ℕ) : IsIdempotentElem (spechtRowGeCompIdempotent K r c) := by
  rw [IsIdempotentElem, spechtRowGeCompIdempotent_def,
    sum_spechtCentralIdempotent_mul_sum_spechtCentralIdempotent, Finset.inter_self]

/-- Orthogonality $e_{\mathrm{col} \ge r}\, e_{\mathrm{row} \ge c}' = 0$ in $K[\mathfrak{S}_N]$. -/
@[simp, grind =]
theorem spechtColGeIdempotent_mul_spechtRowGeCompIdempotent
    (K : Type*) [CommRing K] [Algebra ℚ K] (r c : ℕ) :
    spechtColGeIdempotent K r c * spechtRowGeCompIdempotent K r c = 0 := by
  rw [spechtColGeIdempotent_def, spechtRowGeCompIdempotent_def,
    sum_spechtCentralIdempotent_mul_sum_spechtCentralIdempotent]
  have hempty : (Finset.univ.filter (fun μ : ((r - 1) * (c - 1) + 1).Partition ↦
        r ≤ (YoungDiagram.ofPartition μ).colLen 0)) ∩
      (Finset.univ.filter (fun μ : ((r - 1) * (c - 1) + 1).Partition ↦
        (YoungDiagram.ofPartition μ).colLen 0 < r ∧
          c ≤ (YoungDiagram.ofPartition μ).rowLen 0)) = ∅ := by
    ext μ
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    exact fun hge hlt _ ↦ not_lt_of_ge hge hlt
  rw [hempty, Finset.sum_empty]

/-- Orthogonality $e_{\mathrm{row} \ge c}'\, e_{\mathrm{col} \ge r} = 0$ in $K[\mathfrak{S}_N]$. -/
@[simp, grind =]
theorem spechtRowGeCompIdempotent_mul_spechtColGeIdempotent
    (K : Type*) [CommRing K] [Algebra ℚ K] (r c : ℕ) :
    spechtRowGeCompIdempotent K r c * spechtColGeIdempotent K r c = 0 := by
  rw [Subalgebra.mem_center_iff.mp (spechtColGeIdempotent_mem_center K r c),
    spechtColGeIdempotent_mul_spechtRowGeCompIdempotent]

/-- Rectangular central idempotent splitting: for all $r, c \ge 1$ and $N = (r - 1)(c - 1) + 1$,
$e_{\mathrm{col} \ge r} + e_{\mathrm{row} \ge c}' = 1$ in $K[\mathfrak{S}_N]$. -/
theorem spechtColGeIdempotent_add_spechtRowGeCompIdempotent
    (K : Type*) [CommRing K] [Algebra ℚ K] {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    spechtColGeIdempotent K r c + spechtRowGeCompIdempotent K r c = 1 := by
  rw [spechtColGeIdempotent_def, spechtRowGeCompIdempotent_def]
  have hfilter : Finset.univ.filter (fun μ : ((r - 1) * (c - 1) + 1).Partition ↦
        (YoungDiagram.ofPartition μ).colLen 0 < r ∧
          c ≤ (YoungDiagram.ofPartition μ).rowLen 0) =
      Finset.univ.filter (fun μ : ((r - 1) * (c - 1) + 1).Partition ↦
        ¬ r ≤ (YoungDiagram.ofPartition μ).colLen 0) := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact ⟨fun h ↦ h.1, fun hlt ↦ ⟨hlt,
      (colLen_ge_or_rowLen_ge_of_partition_rect_succ hr hc μ).resolve_left (not_le.mpr hlt)⟩⟩
  rw [hfilter, Finset.sum_filter_add_sum_filter_not, sum_spechtCentralIdempotent]
end RectangularSplitting
end TauCeti

/-! ## Concrete Nontrivial Evaluations and Non-Vacuity Witnesses -/

namespace Matrix

/-- Concrete $2 \times 2$ integer matrix $\begin{pmatrix} 1 & 2 \\ 3 & 5 \end{pmatrix}$ separating
the $(2)$-Specht immanant (permanent $11$) from the $(1, 1)$-Specht immanant (determinant $-1$). -/
def immanantSepWitnessFin2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 5)

/-- The $(2)$-Specht immanant of `immanantSepWitnessFin2` equals $11$, whereas its $(1, 1)$-Specht
immanant equals $-1$. -/
theorem spechtImmanant_immanantSepWitnessFin2 :
    Matrix.spechtImmanant (Nat.Partition.indiscrete 2) immanantSepWitnessFin2 = 11 ∧
      Matrix.spechtImmanant (TauCeti.Nat.Partition.ones 2) immanantSepWitnessFin2 = -1 := by
  rw [spechtImmanant_indiscrete, spechtImmanant_ones, ← immanant_const_one_eq_permanent,
    immanant_eq_sum]
  exact ⟨by decide, by rw [Matrix.det_fin_two]; decide⟩

/-- Non-vacuity and separation witness for `TauCeti.fiberSubgroup` and `Matrix.blockOnes` on
$\mathrm{Fin}\ 3$: for $\{0, 1\} \sqcup \{2\}$, $(0\;1) \in \mathfrak{S}_b$, $(0\;2) \notin
\mathfrak{S}_b$, and $\mathrm{perm}(\mathbf{1}_b) = 2$. -/
theorem exists_nontrivial_fiberSubgroup_and_blockOnes_fin3 :
    let b : Fin 3 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
    Equiv.swap (0 : Fin 3) 1 ≠ 1 ∧
      Equiv.swap (0 : Fin 3) 1 ∈ TauCeti.fiberSubgroup b ∧
      Equiv.swap (0 : Fin 3) 2 ∉ TauCeti.fiberSubgroup b ∧
      (Matrix.blockOnes ℤ b).permanent = 2 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [TauCeti.mem_fiberSubgroup]; decide
  · rw [TauCeti.mem_fiberSubgroup]; decide
  · rw [← immanant_const_one_eq_permanent, immanant_blockOnes_eq_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
end Matrix

namespace TauCeti

/-- Nontrivial rectangular central splitting witness on $\mathbb{Q}[\mathfrak{S}_2]$ ($r = c = 2$,
$N = 2$): both summands $e_{\mathrm{col} \ge 2}$ and $e_{\mathrm{row} \ge 2}'$ are nonzero
orthogonal central idempotents summing to $1$. -/
theorem spechtColGeIdempotent_and_rowGeComp_two_ne_zero :
    spechtColGeIdempotent ℚ 2 2 ≠ 0 ∧
      spechtRowGeCompIdempotent ℚ 2 2 ≠ 0 ∧
      spechtColGeIdempotent ℚ 2 2 + spechtRowGeCompIdempotent ℚ 2 2 = 1 := by
  have hadd : spechtColGeIdempotent ℚ 2 2 + spechtRowGeCompIdempotent ℚ 2 2 = 1 :=
    spechtColGeIdempotent_add_spechtRowGeCompIdempotent ℚ (by decide) (by decide)
  have hpos_term : ∀ μ : Nat.Partition 2, (0 : ℚ) ≤ (spechtCentralIdempotent ℚ μ).coeff 1 := by
    intro μ
    rw [spechtCentralIdempotent_coeff_one, Algebra.algebraMap_self, RingHom.id_apply]
    positivity
  have hcol_pos : (0 : ℚ) < (spechtColGeIdempotent ℚ 2 2).coeff 1 := by
    rw [spechtColGeIdempotent_def, MonoidAlgebra.coeff_sum, sum_apply]
    have hmem : TauCeti.Nat.Partition.ones 2 ∈
        Finset.univ.filter (fun μ : Nat.Partition 2 ↦
          2 ≤ (YoungDiagram.ofPartition μ).colLen 0) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
        Multiset.card_replicate]
    refine Finset.sum_pos' (fun μ _ ↦ hpos_term μ) ⟨TauCeti.Nat.Partition.ones 2, hmem, ?_⟩
    rw [spechtCentralIdempotent_coeff_one, Algebra.algebraMap_self, RingHom.id_apply,
      finrank_spechtModule_ones]; norm_num
  have hrow_pos : (0 : ℚ) < (spechtRowGeCompIdempotent ℚ 2 2).coeff 1 := by
    rw [spechtRowGeCompIdempotent_def, MonoidAlgebra.coeff_sum, sum_apply]
    have hmem : Nat.Partition.indiscrete 2 ∈
        Finset.univ.filter (fun μ : Nat.Partition 2 ↦
          (YoungDiagram.ofPartition μ).colLen 0 < 2 ∧
            2 ≤ (YoungDiagram.ofPartition μ).rowLen 0) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,
        Nat.lt_succ_of_le (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2), ?_⟩
      have hcard := YoungDiagram.card_eq_rowLen_of_colLen_le_one
        (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2)
      rw [YoungDiagram.card_ofPartition] at hcard; omega
    refine Finset.sum_pos' (fun μ _ ↦ hpos_term μ) ⟨Nat.Partition.indiscrete 2, hmem, ?_⟩
    rw [spechtCentralIdempotent_coeff_one, Algebra.algebraMap_self, RingHom.id_apply,
      finrank_spechtModule_indiscrete]; norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, hadd⟩
  · rw [h, MonoidAlgebra.coeff_zero] at hcol_pos; exact lt_irrefl 0 hcol_pos
  · rw [h, MonoidAlgebra.coeff_zero] at hrow_pos; exact lt_irrefl 0 hrow_pos
end TauCeti
