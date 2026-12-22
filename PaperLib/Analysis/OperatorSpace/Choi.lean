module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Choi's Theorem, Kraus Representations, and Matrix Dilations

Finite-dimensional matrix C⋆-algebra theory of completely positive maps: matrix units, block
flattening, the Choi–Jamiołkowski isomorphism, Choi's theorem for maps from $M_n(\mathbb{C})$ into
any non-unital C⋆-algebra, Kraus decompositions, Stinespring matrix dilations, and Tomiyama's
transpose counterexample.

## Main declarations

- `CStarMatrix.stdBasis`, `CStarMatrix.blockNonUnitalStarAlgEquiv`: matrix units $E_{ij}$
  (`norm_stdBasis`) and block flattening $M_m(M_n(A)) \simeq_{\star} M_{m \times n}(A)$.
- `CStarMatrix.universalChoi`, `CStarMatrix.choiMatrix`, `CStarMatrix.choiEquiv`: universal Choi
  element $\Omega_n \ge 0$ ($\|\Omega_n\| = |n|$), Choi matrix $C_\Phi$, and
  $\mathrm{Hom}_{\mathbb{C}}(M_n(\mathbb{C}), A) \simeq M_n(A)$.
- `CStarMatrix.choi_tfae`, `CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg`,
  `CStarMatrix.forall_map_cstarMatrix_card_nonneg_iff_choiMatrix_nonneg`,
  `CompletelyPositiveMap.ofChoiNonneg`, `CompletelyPositiveMap.choiMatrix_nonneg`: Choi's theorem.
- `CStarMatrix.krausMap`, `CStarMatrix.choiMatrix_nonneg_iff_exists_kraus`,
  `CStarMatrix.diagAmplify`, `CStarMatrix.stinespringAmplify`,
  `CStarMatrix.choiMatrix_nonneg_iff_exists_stinespringDilation`,
  `CStarMatrix.kraus_stinespring_tfae`: Kraus sums, diagonal amplification, and Stinespring
  dilations ($V^* V = \Phi(1)$).
- `CStarMatrix.transposeLinearMap`, `CStarMatrix.swapChoi`,
  `CStarMatrix.not_choiMatrix_transposeLinearMap_nonneg`,
  `CStarMatrix.exists_nonneg_not_map_transposeLinearMap_fin_two_of_nontrivial`: transpose isometry,
  swap unitary $W_n$, and failure of $2$-positivity for nontrivial $n$.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace CStarMatrix

/-! ### Standard matrix units -/

section StdBasis
variable {n : Type*} [DecidableEq n]

/-- The standard matrix unit $E_{ij} \in M_n(\mathbb{C})$ in `CStarMatrix n n ℂ`. -/
def stdBasis (i j : n) : CStarMatrix n n ℂ := ofMatrix (Matrix.single i j 1)

/-- Explicit matrix-unit formula for `CStarMatrix.stdBasis`. -/
theorem stdBasis_def (i j : n) : stdBasis i j = ofMatrix (Matrix.single i j 1) := rfl

/-- The `(k, l)`-entry of the standard matrix unit `stdBasis i j` is `1` when `(i, j) = (k, l)`
and `0` otherwise. -/
@[simp, grind =] theorem stdBasis_apply (i j k l : n) :
    stdBasis i j k l = if i = k ∧ j = l then 1 else 0 := by simp [stdBasis_def, Matrix.single_apply]

/-- The adjoint of a standard matrix unit $E_{ij}$ is $E_{ji}$. -/
@[simp, grind =] theorem star_stdBasis (i j : n) : star (stdBasis i j) = stdBasis j i := by
  ext k l; simp [star_apply, stdBasis_apply, and_comm]

section Fintype
variable [Fintype n]

/-- Multiplication table of standard matrix units: $E_{ij} E_{kl} = \delta_{jk} E_{il}$. -/
@[simp, grind =] theorem stdBasis_mul (i j k l : n) :
    stdBasis i j * stdBasis k l = if j = k then stdBasis i l else 0 := by
  ext a b; by_cases h : j = k
  · subst h
    have hm : ofMatrix.symm (stdBasis i j * stdBasis j l) =
        Matrix.single i j (1 : ℂ) * Matrix.single j l 1 := rfl
    have hmul := congrArg (fun M ↦ M a b) (hm.trans (Matrix.single_mul_single_same 1 i j l 1))
    simpa [stdBasis_def, Matrix.single_apply] using hmul
  · have hm : ofMatrix.symm (stdBasis i j * stdBasis k l) =
        Matrix.single i j (1 : ℂ) * Matrix.single k l 1 := rfl
    have hmul := congrArg (fun M ↦ M a b) (hm.trans (Matrix.single_mul_single_of_ne 1 i j k h 1))
    simpa [h] using hmul

/-- Basis expansion of a complex matrix in `CStarMatrix n n ℂ` into standard matrix units. -/
theorem matrix_eq_sum_stdBasis (M : CStarMatrix n n ℂ) : M = ∑ i, ∑ j, M i j • stdBasis i j := by
  ext k l; simp only [sum_apply, smul_apply, stdBasis_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj; simp [hj]
    · intro hl; exact False.elim (hl (Finset.mem_univ l))
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

/-- Resolution of the identity $1 = \sum_i E_{ii}$ in `CStarMatrix n n ℂ`. -/
theorem one_eq_sum_stdBasis : (1 : CStarMatrix n n ℂ) = ∑ i : n, stdBasis i i := by
  ext k l; simp only [one_apply, sum_apply, stdBasis_apply]
  rw [Fintype.sum_eq_single k fun i hi ↦ by simp [hi]]; by_cases hkl : k = l <;> simp [hkl]

/-- Diagonal matrix units $E_{ii} = E_{ii}^* E_{ii}$ are positive in `CStarMatrix n n ℂ`. -/
theorem stdBasis_diag_nonneg (i : n) : 0 ≤ stdBasis i i := by
  have h : stdBasis i i = star (stdBasis i i) * stdBasis i i := by simp
  exact h ▸ star_mul_self_nonneg (stdBasis i i)

/-- Every standard matrix unit $E_{ij}$ has operator C⋆-norm equal to $1$. -/
@[simp] theorem norm_stdBasis (i j : n) : ‖stdBasis i j‖ = 1 := by
  have hdiag : ∀ k : n, ‖stdBasis k k‖ = 1 := fun k ↦ by
    have hle : (1 : ℝ) ≤ ‖stdBasis k k‖ := by
      simpa using (norm_entry_le_norm (M := stdBasis k k) (i := k) (j := k))
    have hpos : 0 < ‖stdBasis k k‖ := lt_of_lt_of_le one_pos hle
    have hsq : ‖stdBasis k k‖ * ‖stdBasis k k‖ = ‖stdBasis k k‖ := by
      rw [← CStarRing.norm_star_mul_self, star_stdBasis, stdBasis_mul]; simp
    exact mul_left_cancel₀ hpos.ne' (hsq.trans (mul_one _).symm)
  have hsq : ‖stdBasis i j‖ * ‖stdBasis i j‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, star_stdBasis, stdBasis_mul]; simp [hdiag j]
  nlinarith [norm_nonneg (stdBasis i j)]
end Fintype
end StdBasis

/-! ### Block flattening non-unital `⋆`-algebra equivalence -/

section BlockFlattening
section Algebraic
variable {m n A : Type*} [Fintype m] [Fintype n]
  [NonUnitalNonAssocSemiring A] [StarRing A] [Module ℂ A]

/-- Canonical block-flattening non-unital `⋆`-algebra equivalence
$M_m(M_n(A)) \simeq_{\star} M_{m \times n}(A)$. -/
def blockNonUnitalStarAlgEquiv :
    CStarMatrix m m (CStarMatrix n n A) ≃⋆ₐ[ℂ] CStarMatrix (m × n) (m × n) A where
  toFun X := ofMatrix fun p q ↦ X p.1 q.1 p.2 q.2
  invFun Y := ofMatrix fun i j ↦ ofMatrix fun k l ↦ Y (i, k) (j, l)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' X Y := by
    ext ⟨i, k⟩ ⟨j, l⟩; change ((X * Y) i j) k l = ∑ p : m × n, X i p.1 k p.2 * Y p.1 j p.2 l
    rw [mul_apply, sum_apply, Fintype.sum_prod_type]; simp only [mul_apply]
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' X := by
    ext ⟨i, k⟩ ⟨j, l⟩; change ((star X) i j) k l = star (X j i l k); rw [star_apply, star_apply]

/-- Entrywise evaluation of the block-flattening equivalence `blockNonUnitalStarAlgEquiv`. -/
@[simp, grind =] theorem blockNonUnitalStarAlgEquiv_apply
    (X : CStarMatrix m m (CStarMatrix n n A)) (p q : m × n) :
    blockNonUnitalStarAlgEquiv X p q = X p.1 q.1 p.2 q.2 := rfl

/-- Entrywise evaluation of the inverse block-flattening equivalence
`blockNonUnitalStarAlgEquiv.symm`. -/
@[simp, grind =] theorem blockNonUnitalStarAlgEquiv_symm_apply (Y : CStarMatrix (m × n) (m × n) A)
    (i j : m) (k l : n) : blockNonUnitalStarAlgEquiv.symm Y i j k l = Y (i, k) (j, l) := rfl
end Algebraic
section CStar
variable {m n A : Type*} [Fintype m] [Fintype n]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Block flattening is isometric on C⋆-matrix norms for every non-unital C⋆-algebra $A$. -/
@[simp] theorem norm_blockNonUnitalStarAlgEquiv (X : CStarMatrix m m (CStarMatrix n n A)) :
    ‖blockNonUnitalStarAlgEquiv X‖ = ‖X‖ := StarAlgEquiv.norm_map blockNonUnitalStarAlgEquiv X

/-- The inverse block-flattening equivalence is isometric on C⋆-matrix norms over $A$. -/
@[simp] theorem norm_blockNonUnitalStarAlgEquiv_symm (Y : CStarMatrix (m × n) (m × n) A) :
    ‖blockNonUnitalStarAlgEquiv.symm Y‖ = ‖Y‖ :=
  StarAlgEquiv.norm_map blockNonUnitalStarAlgEquiv.symm Y

/-- Block flattening preserves and reflects the spectral partial order over $A$. -/
theorem blockNonUnitalStarAlgEquiv_le_iff (X₁ X₂ : CStarMatrix m m (CStarMatrix n n A)) :
    blockNonUnitalStarAlgEquiv X₁ ≤ blockNonUnitalStarAlgEquiv X₂ ↔ X₁ ≤ X₂ :=
  NonUnitalStarAlgHom.map_le_map_iff blockNonUnitalStarAlgEquiv blockNonUnitalStarAlgEquiv.injective

/-- Block flattening preserves and reflects positivity over any non-unital C⋆-algebra $A$. -/
@[simp] theorem blockNonUnitalStarAlgEquiv_nonneg_iff (X : CStarMatrix m m (CStarMatrix n n A)) :
    0 ≤ blockNonUnitalStarAlgEquiv X ↔ 0 ≤ X := by
  simpa using blockNonUnitalStarAlgEquiv_le_iff (0 : CStarMatrix m m (CStarMatrix n n A)) X

/-- The inverse block-flattening equivalence preserves and reflects positivity over $A$. -/
@[simp] theorem blockNonUnitalStarAlgEquiv_symm_nonneg_iff (Y : CStarMatrix (m × n) (m × n) A) :
    0 ≤ blockNonUnitalStarAlgEquiv.symm Y ↔ 0 ≤ Y := by
  rw [← blockNonUnitalStarAlgEquiv_nonneg_iff, StarAlgEquiv.apply_symm_apply]
end CStar
end BlockFlattening

/-! ### Universal Choi element and Choi–Jamiołkowski isomorphism -/

section ChoiIsomorphism

/-- The universal Choi block matrix $\Omega_n = \sum_{i,j} E_{ij} \otimes E_{ij}$ in
`CStarMatrix n n (CStarMatrix n n ℂ)`. -/
def universalChoi (n : Type*) [DecidableEq n] : CStarMatrix n n (CStarMatrix n n ℂ) :=
  ofMatrix fun i j ↦ stdBasis i j

/-- Explicit block definition of `CStarMatrix.universalChoi`. -/
theorem universalChoi_def (n : Type*) [DecidableEq n] :
    universalChoi n = ofMatrix (fun i j ↦ stdBasis i j) := rfl

/-- The `(i, j)`-block of the universal Choi matrix $\Omega_n$ is the matrix unit $E_{ij}$. -/
@[simp, grind =] theorem universalChoi_apply {n : Type*} [DecidableEq n] (i j : n) :
    universalChoi n i j = stdBasis i j := rfl

/-- The universal Choi matrix $\Omega_n$ is self-adjoint. -/
theorem isSelfAdjoint_universalChoi {n : Type*} [DecidableEq n] :
    IsSelfAdjoint (universalChoi n) := by ext i j k l; simp [star_apply, stdBasis_apply, and_comm]

/-- Unnormalized projection relation $\Omega_n^2 = |n|\,\Omega_n$ for the universal Choi element. -/
@[simp] theorem universalChoi_mul_self {n : Type*} [Fintype n] [DecidableEq n] :
    universalChoi n * universalChoi n = (Fintype.card n : ℂ) • universalChoi n := by
  ext i j k l; simp [mul_apply, stdBasis_mul]

/-- The universal Choi matrix $\Omega_n$ is positive in `CStarMatrix n n (CStarMatrix n n ℂ)`. -/
theorem universalChoi_nonneg {n : Type*} [Fintype n] [DecidableEq n] : 0 ≤ universalChoi n := by
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    let R : CStarMatrix n n (CStarMatrix n n ℂ) :=
      ofMatrix fun k j ↦ if k = i₀ then stdBasis i₀ j else 0
    have hR : universalChoi n = star R * R := by
      ext i j a b
      have hentry : (star R * R) i j = ∑ k : n, star (if k = i₀ then stdBasis i₀ i else 0) *
          (if k = i₀ then stdBasis i₀ j else 0) := by
        rw [mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [star_apply]; rfl
      rw [hentry, Finset.sum_eq_single i₀]
      · simp [stdBasis_mul]
      · intro k _ hk; simp [hk]
      · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
    exact hR ▸ star_mul_self_nonneg R
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact (show universalChoi n = 0 by ext i; exact (IsEmpty.false i).elim) ▸ le_rfl

/-- The C⋆-norm of the universal Choi matrix $\Omega_n$ equals $|n|$ (even when $n$ is empty). -/
@[simp] theorem norm_universalChoi {n : Type*} [Fintype n] [DecidableEq n] :
    ‖universalChoi n‖ = Fintype.card n := by
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    have hle : ‖universalChoi n i₀ i₀‖ ≤ ‖universalChoi n‖ := norm_entry_le_norm
    rw [universalChoi_apply, norm_stdBasis] at hle
    have hpos : 0 < ‖universalChoi n‖ := lt_of_lt_of_le one_pos hle
    have hsq : ‖universalChoi n‖ * ‖universalChoi n‖ =
        (Fintype.card n : ℝ) * ‖universalChoi n‖ := by
      rw [← CStarRing.norm_star_mul_self, isSelfAdjoint_universalChoi.star_eq,
        universalChoi_mul_self, norm_smul, Complex.norm_natCast]
    exact mul_right_cancel₀ hpos.ne' hsq
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hzero : universalChoi n = 0 := by ext i; exact (IsEmpty.false i).elim
    simp [hzero, Fintype.card_eq_zero]

/-- The Choi matrix $C_\Phi = (\mathrm{id}_n \otimes \Phi)(\Omega_n) \in M_n(A)$ of a linear map
$\Phi : M_n(\mathbb{C}) \to A$, with $(i, j)$-entry $\Phi(E_{ij})$. -/
def choiMatrix {n A : Type*} [DecidableEq n] [AddCommMonoid A] [Module ℂ A]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) : CStarMatrix n n A := (universalChoi n).map Φ

/-- Explicit formula for `CStarMatrix.choiMatrix` as entrywise application to `universalChoi`. -/
theorem choiMatrix_def {n A : Type*} [DecidableEq n] [AddCommMonoid A] [Module ℂ A]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) : choiMatrix Φ = (universalChoi n).map Φ := rfl

/-- The `(i, j)`-entry of the Choi matrix $C_\Phi$ is $\Phi(E_{ij})$. -/
@[simp, grind =]
theorem choiMatrix_apply {n A : Type*} [DecidableEq n] [AddCommMonoid A] [Module ℂ A]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) (i j : n) : choiMatrix Φ i j = Φ (stdBasis i j) := rfl

/-- The Choi matrix of the identity linear map on $M_n(\mathbb{C})$ is the universal Choi
matrix $\Omega_n$. -/
@[simp] theorem choiMatrix_id {n : Type*} [DecidableEq n] :
    choiMatrix (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) = universalChoi n := rfl

section Equiv
variable {n A : Type*} [Fintype n] [DecidableEq n] [AddCommMonoid A] [Module ℂ A]

/-- Reconstruction identity $\Phi(M) = \sum_{i,j} M_{ij}\, C_\Phi(i,j)$ recovering $\Phi$ from its
Choi matrix. -/
theorem apply_eq_sum_choiMatrix (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) (M : CStarMatrix n n ℂ) :
    Φ M = ∑ i, ∑ j, M i j • choiMatrix Φ i j := by
  conv_lhs => rw [matrix_eq_sum_stdBasis M]
  simp [map_sum, map_smul]

/-- The Choi–Jamiołkowski linear equivalence
$\mathrm{Hom}_{\mathbb{C}}(M_n(\mathbb{C}), A) \simeq_{\mathbb{C}} M_n(A)$. -/
def choiEquiv : (CStarMatrix n n ℂ →ₗ[ℂ] A) ≃ₗ[ℂ] CStarMatrix n n A where
  toFun := choiMatrix
  invFun C :=
    { toFun := fun M ↦ ∑ i, ∑ j, M i j • C i j
      map_add' := fun _ _ ↦ by simp only [add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          (smul_smul c (M i j) (C i j)).symm }
  left_inv Φ := by ext M; exact (apply_eq_sum_choiMatrix Φ M).symm
  right_inv C := by
    ext k l; change ∑ i, ∑ j, stdBasis k l i j • C i j = C k l
    rw [Fintype.sum_eq_single k fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [stdBasis_apply, Ne.symm hi]]
    rw [Fintype.sum_eq_single l fun j hj ↦ by simp [stdBasis_apply, Ne.symm hj]]; simp
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

/-- The forward direction of `choiEquiv` sends a linear map $\Phi$ to its Choi matrix $C_\Phi$. -/
@[simp, grind =] theorem choiEquiv_apply (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    choiEquiv Φ = choiMatrix Φ := rfl

/-- The inverse of `choiEquiv` reconstructs the linear map $M \mapsto \sum_{i,j} M_{ij} C_{ij}$
from a matrix $C \in M_n(A)$. -/
@[simp, grind =] theorem choiEquiv_symm_apply (C : CStarMatrix n n A) (M : CStarMatrix n n ℂ) :
    choiEquiv.symm C M = ∑ i, ∑ j, M i j • C i j := rfl
end Equiv
end ChoiIsomorphism

/-! ### Choi's characterization of complete positivity -/

section ChoiTheorem
variable {n A : Type*} [Fintype n] [DecidableEq n]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Sufficiency step of Choi's theorem: if $0 \le C_\Phi \in M_n(A)$, then every matrix
amplification $\mathrm{id}_k \otimes \Phi$ preserves positivity. -/
theorem map_cstarMatrix_nonneg_of_choiMatrix_nonneg {Φ : CStarMatrix n n ℂ →ₗ[ℂ] A}
    (hC : 0 ≤ choiMatrix Φ) (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ))
    (hM : 0 ≤ M) : 0 ≤ M.map Φ := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ((blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
  have hM_entry (p q : Fin k) (i j : n) :
      M p q i j = ∑ s : Fin k × n, star (R s (p, i)) * R s (q, j) := by
    simpa [blockNonUnitalStarAlgEquiv_apply, mul_apply, star_apply] using
      congrArg (fun Z ↦ Z (p, i) (q, j)) hR
  rw [nonneg_iff_forall_sum_nonneg]; intro x
  let y : Fin k × n → n → A := fun s i ↦ ∑ p : Fin k, R s (p, i) • x p
  have hlhs (p q : Fin k) : star (x p) * (M.map Φ) p q * x q = ∑ s : Fin k × n, ∑ i : n, ∑ j : n,
      (star (R s (p, i)) * R s (q, j)) • (star (x p) * choiMatrix Φ i j * x q) := by
    rw [map_apply, apply_eq_sum_choiMatrix Φ (M p q)]
    simp only [hM_entry, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_comm; rw [Finset.sum_comm]
  have hrhs (s : Fin k × n) : ∑ i : n, ∑ j : n, star (y s i) * choiMatrix Φ i j * y s j =
      ∑ p : Fin k, ∑ q : Fin k, ∑ i : n, ∑ j : n,
        (star (R s (p, i)) * R s (q, j)) • (star (x p) * choiMatrix Φ i j * x q) := by
    have hterm (i j : n) : star (y s i) * choiMatrix Φ i j * y s j = ∑ p : Fin k, ∑ q : Fin k,
        (star (R s (p, i)) * R s (q, j)) • (star (x p) * choiMatrix Φ i j * x q) := by
      simp only [y, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [mul_comm (R s (q, j)) (star (R s (p, i)))]
    simp_rw [hterm]; refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hquad_eq : ∑ p : Fin k, ∑ q : Fin k, star (x p) * (M.map Φ) p q * x q =
      ∑ s : Fin k × n, ∑ i : n, ∑ j : n, star (y s i) * choiMatrix Φ i j * y s j := by
    simp_rw [hlhs]; refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm).trans ?_
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ ↦ (hrhs s).symm)
  rw [hquad_eq]; exact Finset.sum_nonneg fun s _ ↦ (nonneg_iff_forall_sum_nonneg.mp hC) (y s)

/-- **Choi's Theorem** (`List.TFAE` form): complete positivity, $|n|$-positivity, $n$-positivity,
and positivity of $C_\Phi \in M_n(A)$ are equivalent for $\Phi : M_n(\mathbb{C}) \to A$. -/
theorem choi_tfae (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    List.TFAE [
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ,
      ∀ (M : CStarMatrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) (CStarMatrix n n ℂ)),
        0 ≤ M → 0 ≤ M.map Φ,
      ∀ (M : CStarMatrix n n (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ,
      0 ≤ choiMatrix Φ] := by
  tfae_have 1 → 2 := fun hcp M hM ↦ hcp (Fintype.card n) M hM
  tfae_have 2 → 3 := fun hcard M hM ↦ by
    let e := Fintype.equivFin n
    have hmain : 0 ≤ (reindexₐ ℂ (CStarMatrix n n ℂ) e M).mapₗ Φ :=
      hcard _ (map_nonneg (reindexₐ ℂ (CStarMatrix n n ℂ) e) hM)
    rw [← mapₗ_reindexₐ] at hmain
    simpa [reindexₐ_symm] using map_nonneg (reindexₐ ℂ A e).symm hmain
  tfae_have 3 → 4 := fun hn ↦ hn (universalChoi n) universalChoi_nonneg
  tfae_have 4 → 1 := fun hC k M hM ↦ map_cstarMatrix_nonneg_of_choiMatrix_nonneg hC k M hM
  tfae_finish

/-- **Choi's Theorem**: $\Phi : M_n(\mathbb{C}) \to A$ is completely positive iff $0 \le C_\Phi$. -/
theorem forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ) ↔
      0 ≤ choiMatrix Φ := (choi_tfae Φ).out 1 4

/-- $|n|$-positivity of $\Phi : M_n(\mathbb{C}) \to A$ is equivalent to $0 \le C_\Phi$. -/
theorem forall_map_cstarMatrix_card_nonneg_iff_choiMatrix_nonneg (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∀ (M : CStarMatrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) (CStarMatrix n n ℂ)),
      0 ≤ M → 0 ≤ M.map Φ) ↔ 0 ≤ choiMatrix Φ := (choi_tfae Φ).out 2 4

/-- $n$-positivity of $\Phi : M_n(\mathbb{C}) \to A$ is equivalent to $0 \le C_\Phi$. -/
theorem forall_map_cstarMatrix_self_nonneg_iff_choiMatrix_nonneg (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∀ (M : CStarMatrix n n (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ) ↔ 0 ≤ choiMatrix Φ :=
  (choi_tfae Φ).out 3 4

omit [DecidableEq n] in
/-- Complete positivity of $\Phi : M_n(\mathbb{C}) \to A$ is equivalent to $n$-positivity. -/
theorem forall_map_cstarMatrix_nonneg_iff_self (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ) ↔
      ∀ (M : CStarMatrix n n (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ := by
  classical exact (choi_tfae Φ).out 1 3
end ChoiTheorem
end CStarMatrix

namespace CompletelyPositiveMap
section ChoiAPI
variable {n A : Type*} [Fintype n] [DecidableEq n]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Construct a bundled `CompletelyPositiveMap` from positivity of its Choi matrix. -/
def ofChoiNonneg (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) (hΦ : 0 ≤ CStarMatrix.choiMatrix Φ) :
    CStarMatrix n n ℂ →CP A where
  toLinearMap := Φ
  map_cstarMatrix_nonneg' := CStarMatrix.map_cstarMatrix_nonneg_of_choiMatrix_nonneg hΦ

/-- The underlying linear map of `ofChoiNonneg Φ hΦ` is `Φ`. -/
@[simp, grind =] theorem toLinearMap_ofChoiNonneg (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A)
    (hΦ : 0 ≤ CStarMatrix.choiMatrix Φ) : (ofChoiNonneg Φ hΦ).toLinearMap = Φ := rfl

/-- Evaluating `ofChoiNonneg Φ hΦ` on a matrix $M$ agrees with $\Phi(M)$. -/
@[simp, grind =] theorem ofChoiNonneg_apply (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A)
    (hΦ : 0 ≤ CStarMatrix.choiMatrix Φ) (M : CStarMatrix n n ℂ) : ofChoiNonneg Φ hΦ M = Φ M := rfl

/-- The Choi matrix of any bundled completely positive map $\varphi$ is positive in $M_n(A)$. -/
theorem choiMatrix_nonneg (φ : CStarMatrix n n ℂ →CP A) :
    0 ≤ CStarMatrix.choiMatrix φ.toLinearMap :=
  φ.map_cstarMatrix_nonneg (CStarMatrix.universalChoi n) CStarMatrix.universalChoi_nonneg

/-- $\Phi : M_n(\mathbb{C}) \to A$ lifts to `CStarMatrix n n ℂ →CP A` iff $0 \le C_\Phi$. -/
theorem exists_completelyPositiveMap_iff_choiMatrix_nonneg (Φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∃ φ : CStarMatrix n n ℂ →CP A, φ.toLinearMap = Φ) ↔ 0 ≤ CStarMatrix.choiMatrix Φ :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ φ.choiMatrix_nonneg, fun hC ↦ ⟨ofChoiNonneg Φ hC, rfl⟩⟩
end ChoiAPI
end CompletelyPositiveMap

namespace CStarMatrix

/-! ### Kraus sum representation and Stinespring matrix dilation -/

section KrausGeneral
variable {ι n m : Type*} [Fintype ι] [Fintype n]

/-- Linear map $X \mapsto \sum_{s \in \iota} K_s^* X K_s$ of Kraus matrices $K_s$. -/
def krausLinearMap (K : ι → CStarMatrix n m ℂ) : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ where
  toFun X := ∑ s : ι, (K s).conjTranspose * X * K s
  map_add' _ _ := by simp only [CStarMatrix.mul_add, CStarMatrix.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [CStarMatrix.mul_smul, CStarMatrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

/-- Explicit function formula for `CStarMatrix.krausLinearMap`. -/
theorem krausLinearMap_def (K : ι → CStarMatrix n m ℂ) :
    ⇑(krausLinearMap K) = fun X ↦ ∑ s : ι, (K s).conjTranspose * X * K s := rfl

/-- Evaluation of `krausLinearMap K` on $X$ as the Kraus sum $\sum_{s \in \iota} K_s^* X K_s$. -/
@[simp, grind =] theorem krausLinearMap_apply (K : ι → CStarMatrix n m ℂ) (X : CStarMatrix n n ℂ) :
    krausLinearMap K X = ∑ s : ι, (K s).conjTranspose * X * K s := rfl

section FintypeCodomain
variable [Fintype m]

/-- Every finite Kraus sum $X \mapsto \sum_{s \in \iota} K_s^* X K_s$ is completely positive. -/
def krausMap (K : ι → CStarMatrix n m ℂ) : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ where
  toLinearMap := krausLinearMap K
  map_cstarMatrix_nonneg' k M hM := by
    rw [← blockNonUnitalStarAlgEquiv_nonneg_iff, nonneg_iff_posSemidef]
    let P : Matrix (Fin k × n) (Fin k × n) ℂ := ofMatrix.symm (blockNonUnitalStarAlgEquiv M)
    have hP : P.PosSemidef :=
      nonneg_iff_posSemidef.mp ((blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
    let W : ι → Matrix (Fin k × n) (Fin k × m) ℂ :=
      fun s p q ↦ if p.1 = q.1 then K s p.2 q.2 else 0
    have hsum_eq : ofMatrix.symm (blockNonUnitalStarAlgEquiv (M.map (krausLinearMap K))) =
        ∑ s : ι, (W s).conjTranspose * P * W s := by
      ext ⟨p, α⟩ ⟨q, β⟩; rw [Matrix.sum_apply]
      change (∑ s : ι, ((K s).conjTranspose * M p q * K s)) α β =
        ∑ s : ι, ((W s).conjTranspose * P * W s) (p, α) (q, β)
      rw [sum_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      change ∑ i : n, (∑ j : n, star (K s j α) * P (p, j) (q, i)) * K s i β =
        ∑ r : Fin k × n, (∑ t : Fin k × n, star (W s t (p, α)) * P t r) * W s r (q, β)
      symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show W s (q, i) (q, β) = K s i β by simp [W]]; congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [show W s (p, j) (p, α) = K s j α by simp [W]]
        · intro y _ hy; refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [show W s (y, j) (p, α) = 0 by simp [W, hy], star_zero, zero_mul]
      · intro x _ hx; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [show W s (x, i) (q, β) = 0 by simp [W, hx], mul_zero]
    dsimp only [LinearMap.toFun_eq_coe]
    rw [hsum_eq, ← Matrix.nonneg_iff_posSemidef]
    exact Finset.sum_nonneg fun s _ ↦
      Matrix.nonneg_iff_posSemidef.mpr (hP.conjTranspose_mul_mul_same (W s))

/-- The underlying linear map of `krausMap K` is `krausLinearMap K`. -/
@[simp, grind =] theorem toLinearMap_krausMap (K : ι → CStarMatrix n m ℂ) :
    (krausMap K).toLinearMap = krausLinearMap K := rfl

/-- Evaluation of the completely positive map `krausMap K` on $X$ as
$\sum_{s \in \iota} K_s^* X K_s$. -/
@[simp, grind =] theorem krausMap_apply (K : ι → CStarMatrix n m ℂ) (X : CStarMatrix n n ℂ) :
    krausMap K X = ∑ s : ι, (K s).conjTranspose * X * K s := rfl
end FintypeCodomain
end KrausGeneral
section KrausCharacterization
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Kraus Representation Theorem** (Choi-matrix form): $0 \le C_\Phi$ iff there exist Kraus
matrices $K : (n \times m) \to M_{n \times m}(\mathbb{C})$ with
$\Phi(X) = \sum_{s \in n \times m} K_s^* X K_s$. -/
theorem choiMatrix_nonneg_iff_exists_kraus [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    0 ≤ choiMatrix Φ ↔
      ∃ K : (n × m) → CStarMatrix n m ℂ, ∀ X, Φ X = ∑ s : n × m, (K s).conjTranspose * X * K s := by
  constructor
  · intro hC
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      ((blockNonUnitalStarAlgEquiv_nonneg_iff (choiMatrix Φ)).mpr hC)
    let K : (n × m) → CStarMatrix n m ℂ := fun s ↦ ofMatrix fun i α ↦ R s (i, α)
    refine ⟨K, fun X ↦ ?_⟩
    have hbasis (i j : n) :
        Φ (stdBasis i j) = ∑ s : n × m, (K s).conjTranspose * stdBasis i j * K s := by
      ext α β
      have h1 := congrArg (fun Z ↦ Z (i, α) (j, β)) hR
      simp only [blockNonUnitalStarAlgEquiv_apply, choiMatrix_apply, mul_apply, star_apply] at h1
      rw [h1, sum_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_; symm
      change ∑ k : n, (∑ l : n, star (R s (l, α)) * if i = l ∧ j = k then 1 else 0) *
        R s (k, β) = star (R s (i, α)) * R s (j, β)
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro k _ hk
        rw [Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk], zero_mul]
    have hX : Φ X = krausLinearMap K X := by
      conv_lhs => rw [matrix_eq_sum_stdBasis X]
      conv_rhs => rw [matrix_eq_sum_stdBasis X]
      simp only [map_sum, map_smul, hbasis, krausLinearMap_apply]
    simpa [krausLinearMap_apply] using hX
  · rintro ⟨K, hK⟩
    have hΦ : Φ = (krausMap K).toLinearMap := by ext X i j; exact congrArg (fun Z ↦ Z i j) (hK X)
    exact hΦ ▸ (krausMap K).choiMatrix_nonneg

/-- **Kraus Representation Theorem**: $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ is completely
positive iff it admits a Kraus representation indexed by $n \times m$. -/
theorem forall_map_cstarMatrix_nonneg_iff_exists_kraus
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ) ↔
      ∃ K : (n × m) → CStarMatrix n m ℂ, ∀ X, Φ X = ∑ s : n × m, (K s).conjTranspose * X * K s := by
  classical
  exact (forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg Φ).trans
    (choiMatrix_nonneg_iff_exists_kraus Φ)

/-- Bundled `CompletelyPositiveMap` equivalence for Kraus representations. -/
theorem exists_completelyPositiveMap_iff_exists_kraus
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    (∃ φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ, φ.toLinearMap = Φ) ↔
      ∃ K : (n × m) → CStarMatrix n m ℂ, ∀ X, Φ X = ∑ s : n × m, (K s).conjTranspose * X * K s := by
  classical
  exact (CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg Φ).trans
    (choiMatrix_nonneg_iff_exists_kraus Φ)
end KrausCharacterization
section DiagAmplify
variable {A B : Type*} [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [Star A]
  [NonUnitalNonAssocSemiring B] [DistribMulAction ℂ B] [StarAddMonoid B]

/-- Diagonal amplification of a non-unital `⋆`-algebra homomorphism $\pi : A \to B$ to
$M_n(A) \to M_{n \times \iota}(B)$, mapping $M$ to $(M_{p_1, q_1} \delta_{p_2, q_2})$ via $\pi$. -/
def diagAmplify (π : A →⋆ₙₐ[ℂ] B) (n ι : Type*) [Fintype n] [Fintype ι] [DecidableEq ι] :
    CStarMatrix n n A →⋆ₙₐ[ℂ] CStarMatrix (n × ι) (n × ι) B where
  toFun M := ofMatrix (Matrix.of fun p q ↦ if p.2 = q.2 then π (M p.1 q.1) else 0)
  map_smul' c M := by
    ext ⟨i, s⟩ ⟨j, t⟩
    by_cases h : s = t <;> simp [h]
  map_zero' := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp
  map_add' M N := by
    ext ⟨i, s⟩ ⟨j, t⟩
    by_cases h : s = t <;> simp [h]
  map_mul' M N := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [ofMatrix_apply, Matrix.of_apply, mul_apply, Fintype.sum_prod_type]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      symm
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
      · simp
      · intro u _ hu; simp [hu]
    · simp only [hst, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hsu : s = u
      · subst hsu; simp [hst]
      · simp [hsu]
  map_star' M := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [ofMatrix_apply, Matrix.of_apply, star_apply]
    by_cases hst : s = t
    · subst hst; simp [map_star]
    · have hts : t ≠ s := fun h ↦ hst h.symm
      simp [hst, hts]

/-- Entrywise evaluation of the diagonal amplification `diagAmplify π n ι`. -/
@[simp, grind =] theorem diagAmplify_apply (π : A →⋆ₙₐ[ℂ] B) {n ι : Type*}
    [Fintype n] [Fintype ι] [DecidableEq ι] (M : CStarMatrix n n A) (p q : n × ι) :
    diagAmplify π n ι M p q = if p.2 = q.2 then π (M p.1 q.1) else 0 := rfl
end DiagAmplify
section StinespringDilation
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The unital `⋆`-algebra amplification homomorphism $X \mapsto X \otimes 1_{n \times m}$ from
$M_n(\mathbb{C})$ into $M_{n \times (n \times m)}(\mathbb{C})$. -/
def stinespringAmplify :
    CStarMatrix n n ℂ →⋆ₐ[ℂ] CStarMatrix (n × (n × m)) (n × (n × m)) ℂ where
  toFun := diagAmplify (NonUnitalStarAlgHom.id ℂ ℂ) n (n × m)
  map_one' := by
    ext ⟨i, s⟩ ⟨j, t⟩
    change (if s = t then (1 : CStarMatrix n n ℂ) i j else 0) =
      (1 : CStarMatrix (n × (n × m)) (n × (n × m)) ℂ) (i, s) (j, t)
    simp only [one_apply, Prod.mk.injEq]
    by_cases hst : s = t <;> by_cases hij : i = j <;> simp [hst, hij]
  map_mul' := (diagAmplify (NonUnitalStarAlgHom.id ℂ ℂ) n (n × m)).map_mul'
  map_zero' := (diagAmplify (NonUnitalStarAlgHom.id ℂ ℂ) n (n × m)).map_zero'
  map_add' := (diagAmplify (NonUnitalStarAlgHom.id ℂ ℂ) n (n × m)).map_add'
  map_star' := (diagAmplify (NonUnitalStarAlgHom.id ℂ ℂ) n (n × m)).map_star'
  commutes' r := by
    ext ⟨i, s⟩ ⟨j, t⟩
    change (if s = t then (algebraMap ℂ (CStarMatrix n n ℂ) r) i j else 0) =
      (algebraMap ℂ (CStarMatrix (n × (n × m)) (n × (n × m)) ℂ) r) (i, s) (j, t)
    simp only [algebraMap_apply, Prod.mk.injEq]
    by_cases hst : s = t <;> by_cases hij : i = j <;> simp [hst, hij]

/-- Explicit entry formula for `CStarMatrix.stinespringAmplify`. -/
theorem stinespringAmplify_def (X : CStarMatrix n n ℂ) :
    stinespringAmplify (n := n) (m := m) X =
      ofMatrix fun p q ↦ if p.2 = q.2 then X p.1 q.1 else 0 := rfl

/-- Entrywise evaluation of the Stinespring amplification `stinespringAmplify`. -/
@[simp, grind =] theorem stinespringAmplify_apply (X : CStarMatrix n n ℂ) (p q : n × (n × m)) :
    stinespringAmplify X p q = if p.2 = q.2 then X p.1 q.1 else 0 := rfl

/-- Compression $V^* (X \otimes 1) V$ equals the Kraus sum $\sum_s K_s^* X K_s$ with
$K_s(i, \beta) = V((i, s), \beta)$. -/
theorem conjTranspose_mul_stinespringAmplify_mul_eq_sum
    (V : CStarMatrix (n × (n × m)) m ℂ) (X : CStarMatrix n n ℂ) :
    V.conjTranspose * stinespringAmplify X * V =
      ∑ s : n × m, (ofMatrix fun i β ↦ V (i, s) β : CStarMatrix n m ℂ).conjTranspose * X *
        (ofMatrix fun i β ↦ V (i, s) β) := by
  ext α β; rw [sum_apply]
  change ∑ q : n × (n × m),
      (∑ p : n × (n × m), star (V p α) * if p.2 = q.2 then X p.1 q.1 else 0) * V q β =
    ∑ t : n × m, ∑ j : n, (∑ i : n, star (V (i, t) α) * X i j) * V (j, t) β
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
  · simp
  · intro s _ hst; simp [hst]

/-- Bundled completely positive map $X \mapsto V^* (X \otimes 1) V$ induced by $V$. -/
def stinespringDilationMap (V : CStarMatrix (n × (n × m)) m ℂ) :
    CStarMatrix n n ℂ →CP CStarMatrix m m ℂ where
  toFun X := V.conjTranspose * stinespringAmplify X * V
  map_add' _ _ := by simp only [map_add, CStarMatrix.mul_add, CStarMatrix.add_mul]
  map_smul' _ _ := by
    simp only [map_smul, CStarMatrix.mul_smul, CStarMatrix.smul_mul, RingHom.id_apply]
  map_cstarMatrix_nonneg' k M hM := by
    let K : (n × m) → CStarMatrix n m ℂ := fun s ↦ ofMatrix fun i β ↦ V (i, s) β
    have hmap : M.map (fun X ↦ V.conjTranspose * stinespringAmplify X * V) =
        M.map (krausMap K) := by
      ext p q α β; simp only [map_apply]
      exact congrArg (fun Z ↦ Z α β) (conjTranspose_mul_stinespringAmplify_mul_eq_sum V (M p q))
    exact hmap ▸ (krausMap K).map_cstarMatrix_nonneg' k M hM

/-- Evaluation of `stinespringDilationMap V` on $X$ as $V^* (X \otimes 1) V$. -/
@[simp, grind =]
theorem stinespringDilationMap_apply (V : CStarMatrix (n × (n × m)) m ℂ) (X : CStarMatrix n n ℂ) :
    stinespringDilationMap V X = V.conjTranspose * stinespringAmplify X * V := rfl

/-- **Finite-Dimensional Stinespring Matrix Dilation** (Choi-matrix form): $0 \le C_\Phi$ iff
there exists $V \in M_{(n \times (n \times m)) \times m}(\mathbb{C})$ with
$\Phi(X) = V^* (X \otimes 1) V$ for all $X$. -/
theorem choiMatrix_nonneg_iff_exists_stinespringDilation
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    0 ≤ choiMatrix Φ ↔
      ∃ V : CStarMatrix (n × (n × m)) m ℂ,
        ∀ X, Φ X = V.conjTranspose * stinespringAmplify X * V := by
  rw [choiMatrix_nonneg_iff_exists_kraus]
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨ofMatrix fun p β ↦ K p.2 p.1 β, fun X ↦ by
      rw [hK X, conjTranspose_mul_stinespringAmplify_mul_eq_sum]; rfl⟩,
    fun ⟨V, hV⟩ ↦ ⟨fun s ↦ ofMatrix fun i β ↦ V (i, s) β, fun X ↦ by
      rw [hV X, conjTranspose_mul_stinespringAmplify_mul_eq_sum V X]⟩⟩

/-- **Finite-Dimensional Stinespring Matrix Dilation**: $\Phi$ is completely positive iff there
exists $V \in M_{(n \times (n \times m)) \times m}(\mathbb{C})$ with
$\Phi(X) = V^* (X \otimes 1) V$ for all $X$. -/
theorem forall_map_cstarMatrix_nonneg_iff_exists_stinespringDilation
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ) ↔
      ∃ V : CStarMatrix (n × (n × m)) m ℂ,
        ∀ X, Φ X = V.conjTranspose * stinespringAmplify X * V :=
  (forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg Φ).trans
    (choiMatrix_nonneg_iff_exists_stinespringDilation Φ)

/-- Bundled `CompletelyPositiveMap` form of the Stinespring matrix dilation equivalence. -/
theorem exists_completelyPositiveMap_iff_exists_stinespringDilation
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    (∃ φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ, φ.toLinearMap = Φ) ↔
      ∃ V : CStarMatrix (n × (n × m)) m ℂ,
        ∀ X, Φ X = V.conjTranspose * stinespringAmplify X * V :=
  (CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg Φ).trans
    (choiMatrix_nonneg_iff_exists_stinespringDilation Φ)

/-- For any Stinespring matrix dilation $\Phi(X) = V^* (X \otimes 1) V$, $V^* V = \Phi(1)$. -/
theorem conjTranspose_mul_self_of_stinespringDilation
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} {V : CStarMatrix (n × (n × m)) m ℂ}
    (hV : ∀ X, Φ X = V.conjTranspose * stinespringAmplify X * V) :
    V.conjTranspose * V = Φ 1 := by
  rw [hV 1, map_one,
    show V.conjTranspose * (1 : CStarMatrix (n × (n × m)) (n × (n × m)) ℂ) = V.conjTranspose from
      ofMatrix.symm.injective (Matrix.mul_one _)]

/-- A Stinespring dilation matrix $V$ of $\Phi$ satisfies $V^* V = 1$ iff $\Phi(1) = 1$. -/
theorem conjTranspose_mul_self_eq_one_iff_of_stinespringDilation
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} {V : CStarMatrix (n × (n × m)) m ℂ}
    (hV : ∀ X, Φ X = V.conjTranspose * stinespringAmplify X * V) :
    V.conjTranspose * V = 1 ↔ Φ 1 = 1 := by
  rw [conjTranspose_mul_self_of_stinespringDilation hV]

/-- Combined `List.TFAE` equivalence of complete positivity, Choi-matrix positivity, Kraus sum
representation, and Stinespring matrix dilation for $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$. -/
theorem kraus_stinespring_tfae (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    List.TFAE [
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map Φ,
      0 ≤ choiMatrix Φ,
      ∃ K : (n × m) → CStarMatrix n m ℂ, ∀ X, Φ X = ∑ s : n × m, (K s).conjTranspose * X * K s,
      ∃ V : CStarMatrix (n × (n × m)) m ℂ,
        ∀ X, Φ X = V.conjTranspose * stinespringAmplify X * V] := by
  tfae_have 1 ↔ 2 := forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg Φ
  tfae_have 2 ↔ 3 := choiMatrix_nonneg_iff_exists_kraus Φ
  tfae_have 2 ↔ 4 := choiMatrix_nonneg_iff_exists_stinespringDilation Φ
  tfae_finish
end StinespringDilation
end CStarMatrix

namespace CompletelyPositiveMap
section KrausStinespringBundled

/-- Every bundled completely positive map $M_n(\mathbb{C}) \to M_m(\mathbb{C})$ admits a Kraus
representation indexed by $n \times m$. -/
theorem exists_kraus {n m : Type*} [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) :
    ∃ K : (n × m) → CStarMatrix n m ℂ, ∀ X, φ X = ∑ s : n × m, (K s).conjTranspose * X * K s := by
  classical
  exact (CStarMatrix.choiMatrix_nonneg_iff_exists_kraus φ.toLinearMap).mp φ.choiMatrix_nonneg

/-- Every bundled completely positive map $M_n(\mathbb{C}) \to M_m(\mathbb{C})$ admits a
Stinespring matrix dilation $\varphi(X) = V^* (X \otimes 1) V$ with $V^* V = \varphi(1)$. -/
theorem exists_stinespringDilation {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) :
    ∃ V : CStarMatrix (n × (n × m)) m ℂ,
      (∀ X, φ X = V.conjTranspose * CStarMatrix.stinespringAmplify X * V) ∧
        V.conjTranspose * V = φ 1 := by
  obtain ⟨V, hV⟩ := (CStarMatrix.choiMatrix_nonneg_iff_exists_stinespringDilation φ.toLinearMap).mp
    φ.choiMatrix_nonneg
  exact ⟨V, hV, CStarMatrix.conjTranspose_mul_self_of_stinespringDilation hV⟩
end KrausStinespringBundled
end CompletelyPositiveMap

namespace CStarMatrix

/-! ### Tomiyama transpose map, swap unitary, and failure of complete positivity -/

section TransposeMap

/-- Transposing a `CStarMatrix` twice returns the original matrix. -/
@[simp] theorem transpose_transpose {m n A : Type*} (M : CStarMatrix m n A) :
    M.transpose.transpose = M := rfl

/-- The transpose of the identity matrix in `CStarMatrix n n ℂ` is the identity matrix. -/
@[simp] theorem transpose_one {n : Type*} [DecidableEq n] :
    (1 : CStarMatrix n n ℂ).transpose = 1 := by ext i j; simp [one_apply, eq_comm]

/-- The complex-linear transpose map $M \mapsto M^{\mathsf{T}}$ on `CStarMatrix n n ℂ`. -/
def transposeLinearMap (n : Type*) : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun := transpose
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Explicit function formula for `CStarMatrix.transposeLinearMap`. -/
theorem transposeLinearMap_def (n : Type*) : ⇑(transposeLinearMap n) = transpose := rfl

/-- Evaluating `transposeLinearMap n` on a matrix $M$ yields $M^{\mathsf{T}}$. -/
@[simp, grind =] theorem transposeLinearMap_apply {n : Type*} (M : CStarMatrix n n ℂ) :
    transposeLinearMap n M = M.transpose := rfl

/-- The transpose linear map on `CStarMatrix n n ℂ` is unital. -/
theorem transposeLinearMap_one {n : Type*} [DecidableEq n] : transposeLinearMap n 1 = 1 :=
  transpose_one

section FintypeTranspose
variable {n : Type*} [Fintype n]

private lemma nonneg_transpose_of_nonneg {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) :
    0 ≤ M.transpose := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  let Q : CStarMatrix n n ℂ := R.map star
  have hQ : (star R * R).transpose = star Q * Q := by
    ext i j; simp only [transpose_apply, mul_apply, star_apply, map_apply, star_star, Q]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact hQ ▸ star_mul_self_nonneg Q

/-- Matrix transposition preserves and reflects positivity on `CStarMatrix n n ℂ`. -/
@[simp] theorem transpose_nonneg_iff (M : CStarMatrix n n ℂ) : 0 ≤ M.transpose ↔ 0 ≤ M :=
  ⟨fun h ↦ transpose_transpose M ▸ nonneg_transpose_of_nonneg h, nonneg_transpose_of_nonneg⟩

/-- `transposeLinearMap n` preserves and reflects positivity on `CStarMatrix n n ℂ`. -/
theorem transposeLinearMap_nonneg_iff (M : CStarMatrix n n ℂ) :
    0 ≤ transposeLinearMap n M ↔ 0 ≤ M := transpose_nonneg_iff M

private lemma transpose_mul (X Y : CStarMatrix n n ℂ) :
    (X * Y).transpose = Y.transpose * X.transpose := by
  ext i j; simp only [transpose_apply, mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma isUnit_transpose_iff [DecidableEq n] (X : CStarMatrix n n ℂ) :
    IsUnit X.transpose ↔ IsUnit X := by
  have fwd : ∀ Z : CStarMatrix n n ℂ, IsUnit Z → IsUnit Z.transpose := by
    rintro Z ⟨u, rfl⟩
    refine ⟨⟨(u : CStarMatrix n n ℂ).transpose, (↑u⁻¹ : CStarMatrix n n ℂ).transpose, ?_, ?_⟩, rfl⟩
    · rw [← transpose_mul, Units.inv_mul, transpose_one]
    · rw [← transpose_mul, Units.mul_inv, transpose_one]
  exact ⟨fun h ↦ transpose_transpose X ▸ fwd X.transpose h, fwd X⟩

private lemma spectrum_real_transpose [DecidableEq n] (X : CStarMatrix n n ℂ) :
    spectrum ℝ X.transpose = spectrum ℝ X := by
  ext r; simp only [spectrum.mem_iff]
  have halg : algebraMap ℝ (CStarMatrix n n ℂ) r - X.transpose =
      (algebraMap ℝ (CStarMatrix n n ℂ) r - X).transpose := by
    ext i j; simp [algebraMap_apply, eq_comm]
  rw [halg, isUnit_transpose_iff]

/-- Matrix transposition is a linear isometry for the C⋆-operator norm on `CStarMatrix n n ℂ`. -/
@[simp] theorem norm_transpose (M : CStarMatrix n n ℂ) : ‖M.transpose‖ = ‖M‖ := by
  classical
  have hprod : star M.transpose * M.transpose = (M * star M).transpose := by
    ext i j; simp only [mul_apply, star_apply, transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsa₁ : IsSelfAdjoint (star M.transpose * M.transpose) := .star_mul_self M.transpose
  have hsa₂ : IsSelfAdjoint (M * star M) := .mul_star_self M
  have hrad : spectralRadius ℝ (star M.transpose * M.transpose) =
      spectralRadius ℝ (M * star M) := by
    rw [hprod, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_real_transpose]
  have hnorm_sq : ‖star M.transpose * M.transpose‖ = ‖M * star M‖ :=
    hsa₁.toReal_spectralRadius_eq_norm.symm.trans
      ((congrArg ENNReal.toReal hrad).trans hsa₂.toReal_spectralRadius_eq_norm)
  rw [CStarRing.norm_star_mul_self (x := M.transpose),
    CStarRing.norm_self_mul_star (x := M)] at hnorm_sq
  nlinarith [norm_nonneg M.transpose, norm_nonneg M]

/-- `transposeLinearMap n` is isometric for the C⋆-operator norm. -/
theorem norm_transposeLinearMap_apply (M : CStarMatrix n n ℂ) :
    ‖transposeLinearMap n M‖ = ‖M‖ := norm_transpose M

variable (n) in
/-- Matrix transposition bundled as a complex linear isometry on `CStarMatrix n n ℂ`. -/
def transposeLinearIsometry : CStarMatrix n n ℂ →ₗᵢ[ℂ] CStarMatrix n n ℂ where
  toLinearMap := transposeLinearMap n
  norm_map' := norm_transpose

/-- Evaluating `transposeLinearIsometry n` on a matrix $M$ yields $M^{\mathsf{T}}$. -/
@[simp, grind =] theorem transposeLinearIsometry_apply (M : CStarMatrix n n ℂ) :
    transposeLinearIsometry n M = M.transpose := rfl
end FintypeTranspose

/-- The Choi matrix $W_n = C_{\mathrm{T}}$ of the transpose map (unitary flip operator). -/
def swapChoi (n : Type*) [DecidableEq n] : CStarMatrix n n (CStarMatrix n n ℂ) :=
  choiMatrix (transposeLinearMap n)

/-- Explicit definition of `CStarMatrix.swapChoi` as the Choi matrix of `transposeLinearMap`. -/
theorem swapChoi_def (n : Type*) [DecidableEq n] :
    swapChoi n = choiMatrix (transposeLinearMap n) := rfl

/-- The `(i, j)`-block of the swap Choi matrix $W_n$ is the transposed matrix unit $E_{ji}$. -/
@[simp, grind =] theorem swapChoi_apply {n : Type*} [DecidableEq n] (i j : n) :
    swapChoi n i j = stdBasis j i := by ext k l; simp [swapChoi_def, stdBasis_apply, and_comm]

/-- The swap Choi matrix $W_n$ is self-adjoint. -/
theorem isSelfAdjoint_swapChoi {n : Type*} [DecidableEq n] : IsSelfAdjoint (swapChoi n) := by
  ext i j k l; simp [star_apply, swapChoi_apply, stdBasis_apply, and_comm]

/-- The swap Choi matrix $W_n$ is involutive ($W_n^2 = 1$), hence unitary. -/
@[simp] theorem swapChoi_mul_self {n : Type*} [Fintype n] [DecidableEq n] :
    swapChoi n * swapChoi n = 1 := by
  ext i j k l
  rw [show (swapChoi n * swapChoi n) i j = ∑ r : n, swapChoi n i r * swapChoi n r j from rfl]
  by_cases hij : i = j
  · subst hij
    have hsum : (∑ r : n, swapChoi n i r * swapChoi n r i) = ∑ r : n, stdBasis r r :=
      Finset.sum_congr rfl fun r _ ↦ by simp [swapChoi_apply, stdBasis_mul]
    rw [hsum, ← one_eq_sum_stdBasis, one_apply_eq]
  · have hsum : (∑ r : n, swapChoi n i r * swapChoi n r j) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [swapChoi_apply, stdBasis_mul, hij]
    rw [hsum, one_apply_ne hij]

/-- For any nonempty finite index type $n$, the unitary swap matrix $W_n$ has C⋆-norm $1$. -/
@[simp] theorem norm_swapChoi {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖swapChoi n‖ = 1 := by
  have hsq : ‖swapChoi n‖ * ‖swapChoi n‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, isSelfAdjoint_swapChoi.star_eq, swapChoi_mul_self, norm_one]
  nlinarith [norm_nonneg (swapChoi n)]

/-- When the index type $n$ is empty, the swap matrix $W_n$ has C⋆-norm $0$. -/
theorem norm_swapChoi_of_isEmpty {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n] :
    ‖swapChoi n‖ = 0 := by
  rw [show swapChoi n = 0 by ext i; exact (IsEmpty.false i).elim, norm_zero]

/-- Applying $\mathrm{id}_n \otimes \mathrm{T}$ to the swap unitary $W_n$ recovers $\Omega_n$. -/
@[simp] theorem map_transposeLinearMap_swapChoi {n : Type*} [DecidableEq n] :
    (swapChoi n).map (transposeLinearMap n) = universalChoi n := by
  ext i j k l; simp [swapChoi_apply, stdBasis_apply, and_comm]

private lemma transpose_stdBasis {n : Type*} [DecidableEq n] (i j : n) :
    (stdBasis i j).transpose = stdBasis j i := by ext k l; simp [stdBasis_apply, and_comm]

private lemma not_neg_two_smul_stdBasis_nonneg {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    ¬ 0 ≤ -(2 : ℂ) • stdBasis i i := fun hq ↦ by
  have hzero : (2 : ℂ) • stdBasis i i = 0 :=
    le_antisymm (by simpa using neg_nonpos.mpr hq)
      (smul_nonneg (by norm_num : (0 : ℂ) ≤ 2) (stdBasis_diag_nonneg i))
  simpa using congrArg (fun M ↦ M i i) hzero

section Nontrivial
variable {n : Type*} [Fintype n] [Nontrivial n]

/-- Whenever $n$ is nontrivial, the swap matrix $W_n$ is not positive. -/
theorem not_swapChoi_nonneg [DecidableEq n] : ¬ 0 ≤ swapChoi n := by
  intro hpos; obtain ⟨i, j, hij⟩ := exists_pair_ne n
  let x : n → CStarMatrix n n ℂ :=
    fun k ↦ if k = i then stdBasis j i else if k = j then -stdBasis i i else 0
  have hq := (nonneg_iff_forall_sum_nonneg.mp hpos) x
  have hji : j ≠ i := hij.symm
  have hinner (a : n) : (∑ b : n, star (x a) * swapChoi n a b * x b) =
      star (x a) * swapChoi n a i * x i + star (x a) * swapChoi n a j * x j :=
    Fintype.sum_eq_add i j hij fun b hb ↦ by simp [x, hb.1, hb.2]
  have houter : (∑ a : n, ∑ b : n, star (x a) * swapChoi n a b * x b) =
      (∑ b : n, star (x i) * swapChoi n i b * x b) +
        (∑ b : n, star (x j) * swapChoi n j b * x b) :=
    Fintype.sum_eq_add i j hij fun a ha ↦ by rw [hinner a]; simp [x, ha.1, ha.2]
  have hsum : (∑ a : n, ∑ b : n, star (x a) * swapChoi n a b * x b) = -(2 : ℂ) • stdBasis i i := by
    rw [houter, hinner i, hinner j]
    simp only [x, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hji h).elim), swapChoi_apply, star_stdBasis, star_neg,
      mul_neg, neg_mul, stdBasis_mul]
    ext k l; simp [stdBasis_apply]; split_ifs <;> norm_num
  exact not_neg_two_smul_stdBasis_nonneg i (hsum ▸ hq)

/-- **Tomiyama's Counterexample**: when $n$ is nontrivial, $C_{\mathrm{T}}$ is not positive. -/
theorem not_choiMatrix_transposeLinearMap_nonneg [DecidableEq n] :
    ¬ 0 ≤ choiMatrix (transposeLinearMap n) := not_swapChoi_nonneg

/-- Whenever $n$ is nontrivial, the transpose map on $M_n(\mathbb{C})$ fails $2$-positivity. -/
theorem exists_nonneg_not_map_transposeLinearMap_fin_two_of_nontrivial :
    ∃ M : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix n n ℂ),
      0 ≤ M ∧ ¬ 0 ≤ M.map (transposeLinearMap n) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne n
  let R : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix n n ℂ) :=
    ofMatrix (Matrix.of fun p q ↦ if p = 0 then (if q = 0 then stdBasis a a else stdBasis a b)
      else 0)
  refine ⟨star R * R, star_mul_self_nonneg R, fun hpos ↦ ?_⟩
  let x : Fin 2 → CStarMatrix n n ℂ := fun r ↦ if r = 0 then stdBasis b a else -stdBasis a a
  have hq := (nonneg_iff_forall_sum_nonneg.mp hpos) x
  have hsum : (∑ p : Fin 2, ∑ q : Fin 2,
      star (x p) * ((star R * R).map (transposeLinearMap n)) p q * x q) =
      -(2 : ℂ) • stdBasis a a := by
    simp only [Fin.isValue, map_apply, mul_apply, star_apply, ofMatrix_apply, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transposeLinearMap_apply,
      mul_neg, Fin.sum_univ_two, one_ne_zero, star_stdBasis, stdBasis_mul, transpose_stdBasis,
      hab.symm, zero_mul, zero_add, star_neg, neg_mul, hab, neg_zero, add_zero, neg_smul, x, R]
    ext k l; simp [stdBasis_apply]; split_ifs <;> norm_num
  exact not_neg_two_smul_stdBasis_nonneg a (hsum ▸ hq)

/-- Whenever $n$ is nontrivial, the transpose map on $M_n(\mathbb{C})$ fails $n$-positivity. -/
theorem not_forall_map_transposeLinearMap_self_nonneg :
    ¬ ∀ (M : CStarMatrix n n (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map (transposeLinearMap n) := by
  classical
  exact mt (forall_map_cstarMatrix_self_nonneg_iff_choiMatrix_nonneg _).mp
    not_choiMatrix_transposeLinearMap_nonneg

/-- Whenever $n$ is nontrivial, `transposeLinearMap n` is not completely positive. -/
theorem not_forall_map_transposeLinearMap_cstarMatrix_nonneg :
    ¬ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)),
        0 ≤ M → 0 ≤ M.map (transposeLinearMap n) := by
  obtain ⟨M, hM, hnot⟩ := exists_nonneg_not_map_transposeLinearMap_fin_two_of_nontrivial (n := n)
  exact fun h ↦ hnot (h 2 M hM)

/-- Whenever $n$ is nontrivial, `transposeLinearMap n` does not lift to `→CP`. -/
theorem not_exists_completelyPositiveMap_transposeLinearMap :
    ¬ ∃ φ : CStarMatrix n n ℂ →CP CStarMatrix n n ℂ, φ.toLinearMap = transposeLinearMap n := by
  classical
  exact mt (CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg _).mp
    not_choiMatrix_transposeLinearMap_nonneg
end Nontrivial

/-! ### Explicit `Fin 2` non-vacuity and sharpness witnesses -/

/-- Explicit failure of $2$-positivity for the transpose map on $M_2(\mathbb{C})$. -/
theorem exists_nonneg_not_map_transposeLinearMap_fin_two_nonneg :
    ∃ M : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      0 ≤ M ∧ ¬ 0 ≤ M.map (transposeLinearMap (Fin 2)) :=
  ⟨universalChoi (Fin 2), universalChoi_nonneg, not_choiMatrix_transposeLinearMap_nonneg⟩

/-- Non-vacuity witness on `Fin 2`: a unital positive linear isometry that is not CP. -/
theorem exists_unital_positive_isometry_not_completelyPositive :
    ∃ Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      Φ 1 = 1 ∧ (∀ M, 0 ≤ Φ M ↔ 0 ≤ M) ∧ (∀ M, ‖Φ M‖ = ‖M‖) ∧ ¬ 0 ≤ choiMatrix Φ :=
  ⟨transposeLinearMap (Fin 2), transposeLinearMap_one, transposeLinearMap_nonneg_iff,
    norm_transposeLinearMap_apply, not_choiMatrix_transposeLinearMap_nonneg⟩

/-- Non-vacuity positive witness on `Fin 2`: a unital linear map with positive Choi matrix. -/
theorem exists_unital_choiMatrix_nonneg_fin_two :
    ∃ Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      Φ 1 = 1 ∧ 0 ≤ choiMatrix Φ :=
  ⟨LinearMap.id, rfl, by simpa using (universalChoi_nonneg (n := Fin 2))⟩
end TransposeMap
end CStarMatrix
