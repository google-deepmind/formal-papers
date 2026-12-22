module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Schur Unitary Triangularization, Commuting Families, and Henrici–Eberlein Normality Bounds

This module develops Schur's unitary triangularization theory over $\mathbb{R}$ and $\mathbb{C}$,
simultaneous unitary upper triangularization of arbitrary pairwise commuting families of complex
matrices, normal upper-triangular rigidity, Schur's eigenvalue–Frobenius inequality and normal
matrix equivalences, and the sharp Henrici–Eberlein self-commutator bound for departure from
normality.

## Main declarations

- `Matrix.selfCommutator`: $[A^*, A] = A^{\mathrm{H}} A - A A^{\mathrm{H}}$, vanishing iff
  `IsStarNormal A` (`Matrix.selfCommutator_eq_zero_iff_isStarNormal`).
- `Matrix.normalityDepartureSq`: Schur's squared departure from normality
  $\Delta_{\mathrm{F}}^2(A) = \|A\|_{\mathrm{F}}^2 - \sum_{r} |\lambda_r|^2$, with
  `Matrix.normalityDepartureSq_eq_frobenius_norm_sq_sub` and
  `Matrix.normalityDepartureSq_conj_unitary`.
- `Matrix.exists_mem_unitaryGroup_isUpperTriangular_of_splits`,
  `Matrix.exists_mem_unitaryGroup_isUpperTriangular`: Schur unitary upper triangularization over
  `RCLike` fields and `ℂ`, with `Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular`,
  `Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular`,
  `Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular`, and
  `Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular`.
- `Matrix.exists_mem_unitaryGroup_forall_isUpperTriangular_of_commute`,
  `Matrix.exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute`,
  `Matrix.exists_diag_roots_add_and_mul_of_commute`: simultaneous unitary upper triangularization
  of pairwise commuting complex families and eigenvalue sum/product orderings.
- `Matrix.IsUpperTriangular.isDiag_of_isStarNormal`,
  `Matrix.normalityDepartureSq_eq_sum_strictUpper`, `Matrix.normalityDepartureSq_nonneg`,
  `Matrix.sum_norm_sq_roots_charpoly_le_frobenius_norm_sq`, `Matrix.isStarNormal_tfae`:
  normal upper-triangular rigidity, Schur's eigenvalue–Frobenius inequality, and normal `TFAE`.
- `Matrix.twelve_mul_sq_normalityDepartureSq_le`,
  `Matrix.normalityDepartureSq_le_sqrt_mul_frobenius_selfCommutator`,
  `Matrix.normalityDepartureSq_single_zero_one_fin_two`,
  `Matrix.frobenius_norm_sq_selfCommutator_single_zero_one_fin_two`,
  `Matrix.henrici_eberlein_eq_single_zero_one_fin_two`: sharp Henrici–Eberlein bound and $n = 2$
  equality witness.

## Source correspondence

- `Matrix.selfCommutator`,
  `Matrix.selfCommutator_eq_zero_iff_isStarNormal`, `Matrix.normalityDepartureSq`,
  `Matrix.normalityDepartureSq_eq_frobenius_norm_sq_sub`.
-
  `Matrix.exists_mem_unitaryGroup_isUpperTriangular_of_splits`,
  `Matrix.exists_mem_unitaryGroup_isUpperTriangular`,
  `Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular`,
  `Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular`,
  `Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular`,
  `Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular`,
  `Matrix.exists_mem_unitaryGroup_forall_isUpperTriangular_of_commute`,
  `Matrix.exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute`,
  `Matrix.exists_diag_roots_add_and_mul_of_commute`.
- `Matrix.IsUpperTriangular.isDiag_of_isStarNormal`,
  `Matrix.normalityDepartureSq_eq_sum_strictUpper`, `Matrix.normalityDepartureSq_nonneg`,
  `Matrix.sum_norm_sq_roots_charpoly_le_frobenius_norm_sq`, `Matrix.isStarNormal_tfae`,
  `Matrix.isStarNormal_iff_forall_norm_toEuclideanLin_eq`,
  `Matrix.isStarNormal_iff_commute_hermitian_skewHermitian`,
  `Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star`,
  `Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal`.
- `Matrix.twelve_mul_sq_normalityDepartureSq_le`,
  `Matrix.normalityDepartureSq_le_sqrt_mul_frobenius_selfCommutator`,
  `Matrix.normalityDepartureSq_single_zero_one_fin_two`,
  `Matrix.frobenius_norm_sq_selfCommutator_single_zero_one_fin_two`,
  `Matrix.henrici_eberlein_eq_single_zero_one_fin_two`.
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Matrix

/-! ### Self-Commutator and Schur's Squared Departure from Normality -/

section SelfCommutator

variable {R n : Type*} [Fintype n] [Ring R] [StarRing R]

/-- The self-commutator $[A^*, A] = A^{\mathrm{H}} A - A A^{\mathrm{H}}$ of a square matrix over a
star-ring, measuring failure of `A` to commute with its conjugate transpose. -/
def selfCommutator (A : Matrix n n R) : Matrix n n R := Aᴴ * A - A * Aᴴ

/-- Definitional expansion of `Matrix.selfCommutator`. -/
lemma selfCommutator_def (A : Matrix n n R) : A.selfCommutator = Aᴴ * A - A * Aᴴ := by rfl

/-- The self-commutator of the zero matrix is `0`. -/
@[simp, grind =]
theorem selfCommutator_zero : (0 : Matrix n n R).selfCommutator = 0 := by simp [selfCommutator]

/-- The self-commutator of the identity matrix is `0`. -/
@[simp, grind =]
theorem selfCommutator_one [DecidableEq n] : (1 : Matrix n n R).selfCommutator = 0 := by
  simp [selfCommutator]

/-- The self-commutator of the conjugate transpose negates the self-commutator. -/
theorem selfCommutator_conjTranspose (A : Matrix n n R) :
    Aᴴ.selfCommutator = -A.selfCommutator := by simp [selfCommutator, neg_sub]

/-- Every self-commutator $A^{\mathrm{H}} A - A A^{\mathrm{H}}$ is Hermitian. -/
theorem isHermitian_selfCommutator (A : Matrix n n R) : A.selfCommutator.IsHermitian := by
  rw [IsHermitian, selfCommutator, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- A square matrix is normal (`IsStarNormal`) if and only if its self-commutator vanishes. -/
@[simp, grind =]
theorem selfCommutator_eq_zero_iff_isStarNormal (A : Matrix n n R) :
    A.selfCommutator = 0 ↔ IsStarNormal A := by
  rw [selfCommutator, sub_eq_zero, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]

end SelfCommutator

/-- Unitary conjugation acts covariantly on the self-commutator:
$(U^* A U)^* (U^* A U) - (U^* A U)(U^* A U)^* = U^* [A^*, A] U$. -/
theorem selfCommutator_conj_unitary {R n : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] {U : Matrix n n R} (hU : U ∈ unitaryGroup n R) (A : Matrix n n R) :
    (star U * A * U).selfCommutator = star U * A.selfCommutator * U := by
  have hU_right : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hconj (X Y : Matrix n n R) : (star U * X * U) * (star U * Y * U) = star U * (X * Y) * U := by
    simp only [star_eq_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul]
  have hstar : (star U * A * U)ᴴ = star U * Aᴴ * U := by
    simp [star_eq_conjTranspose, Matrix.mul_assoc]
  rw [selfCommutator, selfCommutator, hstar, hconj, hconj, Matrix.mul_sub, Matrix.sub_mul]

section NormalityDepartureSq

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Schur's squared departure from normality of a complex square matrix $A$, defined as
$\sum_{i, j} \|A_{i j}\|^2 - \sum_{\lambda \in \mathrm{roots}(\chi_A)} |\lambda|^2$. -/
def normalityDepartureSq (A : Matrix n n ℂ) : ℝ :=
  (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) - (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum

/-- Definitional expansion of `Matrix.normalityDepartureSq`. -/
lemma normalityDepartureSq_def (A : Matrix n n ℂ) :
    A.normalityDepartureSq =
      (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) - (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := by
  rfl

/-- Under `Matrix.Norms.Frobenius`, Schur's squared departure from normality equals
$\|A\|_{\mathrm{F}}^2 - \sum_{\lambda \in \mathrm{roots}(\chi_A)} |\lambda|^2$. -/
theorem normalityDepartureSq_eq_frobenius_norm_sq_sub (A : Matrix n n ℂ) :
    A.normalityDepartureSq = ‖A‖ ^ 2 - (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := by
  rw [normalityDepartureSq, frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]

/-- The zero matrix has squared departure from normality `0`. -/
@[simp]
theorem normalityDepartureSq_zero : (0 : Matrix n n ℂ).normalityDepartureSq = 0 := by
  rw [normalityDepartureSq, charpoly_zero, roots_X_pow]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]

private lemma charpoly_conj_unitary {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜) (A : Matrix m m 𝕜) :
    (star U * A * U).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.mul_star_self_of_mem hU, Matrix.one_mul]

/-- Schur's squared departure from normality is invariant under unitary conjugation. -/
theorem normalityDepartureSq_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    (star U * A * U).normalityDepartureSq = A.normalityDepartureSq := by
  rw [normalityDepartureSq_eq_frobenius_norm_sq_sub, normalityDepartureSq_eq_frobenius_norm_sq_sub,
    charpoly_conj_unitary hU]
  have hnorm : ‖star U * A * U‖ ^ 2 = ‖A‖ ^ 2 := by
    simpa only [star_eq_conjTranspose] using frobenius_norm_sq_conj_unitary U A hU
  rw [hnorm]

/-- Reindexing rows and columns along an equivalence preserves `normalityDepartureSq`. -/
theorem normalityDepartureSq_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (A : Matrix n n ℂ) :
    (reindex e e A).normalityDepartureSq = A.normalityDepartureSq := by
  rw [normalityDepartureSq, normalityDepartureSq, charpoly_reindex]
  congr 1; simp only [reindex_apply, submatrix_apply]; rw [← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.symm.sum_comp]

end NormalityDepartureSq

/-! ### Schur's Unitary Triangularization and Simultaneous Commuting Triangularization -/

section SchurTriangularization

private lemma exists_ker_of_eval_charpoly {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} {μ : 𝕜} (hμ : A.charpoly.eval μ = 0) :
    ∃ v : Fin d → 𝕜, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [eval_charpoly] at hμ
  have hneg : scalar (Fin d) μ - A = -(A - μ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hμ
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hμ.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

private lemma conj_submatrix_equiv {R m n : Type*} [Fintype m] [Fintype n] [CommRing R]
    [StarRing R] (e : m ≃ n) (U : Matrix n n R) (A : Matrix m m R) :
    star (U.submatrix e e) * A * U.submatrix e e =
      (star U * reindex e e A * U).submatrix e e := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, Matrix.mul_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [star_apply, e.symm_apply_apply]

private lemma block_diag_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {k r d : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin d) {U1 : Matrix (Fin k) (Fin k) 𝕜} {U2 : Matrix (Fin r) (Fin r) 𝕜}
    (hU1 : U1 ∈ unitaryGroup (Fin k) 𝕜) (hU2 : U2 ∈ unitaryGroup (Fin r) 𝕜) :
    (fromBlocks U1 0 0 U2).submatrix e.symm e.symm ∈ unitaryGroup (Fin d) 𝕜 := by
  apply submatrix_equiv_mem_unitary.mpr; rw [mem_unitaryGroup_iff']
  have hstar : star (fromBlocks U1 0 0 U2) = fromBlocks (star U1) 0 0 (star U2) := by
    simp [star_eq_conjTranspose, fromBlocks_conjTranspose]
  rw [hstar, fromBlocks_multiply]
  simp [mem_unitaryGroup_iff'.mp hU1, mem_unitaryGroup_iff'.mp hU2, fromBlocks_one]

private lemma conj_block_diag_isUpperTriangular {𝕜 : Type*} [RCLike 𝕜] {k r d : ℕ}
    (hkr : k + r = d) {B : Matrix (Fin d) (Fin d) 𝕜}
    {U1 : Matrix (Fin k) (Fin k) 𝕜} {U2 : Matrix (Fin r) (Fin r) 𝕜}
    (hblock : ∀ (j : Fin r) (i : Fin k),
      B ((finSumFinEquiv.trans (finCongr hkr)) (Sum.inr j))
        ((finSumFinEquiv.trans (finCongr hkr)) (Sum.inl i)) = 0)
    (htri1 : (star U1 * B.submatrix ((finSumFinEquiv.trans (finCongr hkr)) ∘ Sum.inl)
      ((finSumFinEquiv.trans (finCongr hkr)) ∘ Sum.inl) * U1).IsUpperTriangular)
    (htri2 : (star U2 * B.submatrix ((finSumFinEquiv.trans (finCongr hkr)) ∘ Sum.inr)
      ((finSumFinEquiv.trans (finCongr hkr)) ∘ Sum.inr) * U2).IsUpperTriangular) :
    let e := finSumFinEquiv.trans (finCongr hkr)
    let U := (fromBlocks U1 0 0 U2).submatrix e.symm e.symm
    (star U * B * U).IsUpperTriangular := by
  intro e U a b_idx hba; change b_idx < a at hba
  have hU_star : star U = (fromBlocks (star U1) 0 0 (star U2)).submatrix e.symm e.symm := by
    ext x y
    simp only [U, star_eq_conjTranspose, conjTranspose_submatrix, fromBlocks_conjTranspose,
      conjTranspose_zero]
  rw [Matrix.mul_apply, ← e.sum_comp]; simp only [U, submatrix_apply, Equiv.symm_apply_apply]
  have ha_eq : e (e.symm a) = a := e.apply_symm_apply a
  have hb_eq2 : e (e.symm b_idx) = b_idx := e.apply_symm_apply b_idx
  rcases ha : e.symm a with a1 | a2 <;> rcases hb_eq : e.symm b_idx with b1 | b2
  · rw [ha] at ha_eq; rw [hb_eq] at hb_eq2
    have hba1 : b1 < a1 := by
      rw [← ha_eq, ← hb_eq2] at hba
      simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, Fin.lt_def, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd] at hba ⊢; exact hba
    rw [Fintype.sum_sum_type, show ∑ x : Fin r, (star U * B) a (e (Sum.inr x)) *
        (fromBlocks U1 0 0 U2) (Sum.inr x) (Sum.inl b1) = 0 by simp, add_zero]
    have hsub1 : ∑ x : Fin k, (star U * B) a (e (Sum.inl x)) *
        (fromBlocks U1 0 0 U2) (Sum.inl x) (Sum.inl b1) =
        (star U1 * B.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) * U1) a1 b1 := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [fromBlocks_apply₁₁]; congr 1
      rw [Matrix.mul_apply, hU_star, ← e.sum_comp, Fintype.sum_sum_type]
      simp [ha, Matrix.mul_apply]
    rw [hsub1]; exact htri1 hba1
  · rw [ha] at ha_eq; rw [hb_eq] at hb_eq2; exfalso
    rw [← ha_eq, ← hb_eq2] at hba
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.lt_def, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hba; omega
  · rw [Fintype.sum_sum_type, show ∑ x : Fin r, (star U * B) a (e (Sum.inr x)) *
        (fromBlocks U1 0 0 U2) (Sum.inr x) (Sum.inl b1) = 0 by simp, add_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h0 : (star U * B) a (e (Sum.inl x)) = 0 := by
      rw [Matrix.mul_apply, hU_star, ← e.sum_comp, Fintype.sum_sum_type]
      simp only [submatrix_apply, Equiv.symm_apply_apply, ha, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂]
      rw [show ∑ x_1 : Fin k, (0 : Matrix (Fin r) (Fin k) 𝕜) a2 x_1 *
          B (e (Sum.inl x_1)) (e (Sum.inl x)) = 0 by simp, zero_add]
      exact Finset.sum_eq_zero fun y _ ↦ by rw [show e = _ from rfl, hblock y x, mul_zero]
    rw [h0, zero_mul]
  · rw [ha] at ha_eq; rw [hb_eq] at hb_eq2
    have hba2 : b2 < a2 := by
      rw [← ha_eq, ← hb_eq2] at hba
      simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, Fin.lt_def, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd] at hba ⊢; omega
    rw [Fintype.sum_sum_type, show ∑ x : Fin k, (star U * B) a (e (Sum.inl x)) *
        (fromBlocks U1 0 0 U2) (Sum.inl x) (Sum.inr b2) = 0 by simp, zero_add]
    have hsub2 : ∑ x : Fin r, (star U * B) a (e (Sum.inr x)) *
        (fromBlocks U1 0 0 U2) (Sum.inr x) (Sum.inr b2) =
        (star U2 * B.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) * U2) a2 b2 := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [fromBlocks_apply₂₂]; congr 1
      rw [Matrix.mul_apply, hU_star, ← e.sum_comp, Fintype.sum_sum_type]
      simp [ha, Matrix.mul_apply]
    rw [hsub2]; exact htri2 hba2

private lemma fin_schur_triangularization_aux {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) 𝕜), A.charpoly.Splits →
      ∃ U ∈ unitaryGroup (Fin d) 𝕜, (star U * A * U).IsUpperTriangular := by
  intro d
  induction d with
  | zero => exact fun _ _ ↦ ⟨1, Submonoid.one_mem _, fun i _ _ ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro A hA
    have hdeg : A.charpoly.degree ≠ 0 := by
      rw [degree_eq_natDegree (charpoly_monic A).ne_zero, charpoly_natDegree_eq_dim,
        Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    obtain ⟨μ, hμ⟩ := hA.exists_eval_eq_zero hdeg
    obtain ⟨v0, hv0_ne, hv0_eig⟩ := exists_ker_of_eval_charpoly hμ
    let u0_raw : EuclideanSpace 𝕜 (Fin (d + 1)) := WithLp.toLp 2 v0
    let u0 : EuclideanSpace 𝕜 (Fin (d + 1)) := (‖u0_raw‖⁻¹ : 𝕜) • u0_raw
    have hu0_norm : ‖u0‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀
        (norm_ne_zero_iff.mpr fun h ↦ hv0_ne (congrArg WithLp.ofLp h))]
    have hAu0 : A *ᵥ u0.ofLp = μ • u0.ofLp := by
      change A *ᵥ ((‖u0_raw‖⁻¹ : 𝕜) • v0) = μ • ((‖u0_raw‖⁻¹ : 𝕜) • v0)
      rw [mulVec_smul, hv0_eig, smul_comm]
    have horth : Orthonormal 𝕜 (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ u0) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩; subst hi hj; simp [inner_self_eq_norm_sq_to_K, hu0_norm]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    have hb0 : b 0 = u0 := hb 0 (Set.mem_singleton 0)
    let Q := (EuclideanSpace.basisFun (Fin (d + 1)) 𝕜).toBasis.toMatrix b.toBasis
    have hQ : Q ∈ unitaryGroup (Fin (d + 1)) 𝕜 :=
      (EuclideanSpace.basisFun (Fin (d + 1)) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
    have hQ_apply (j k) : Q j k = (b k).ofLp j := by simp [Q, Module.Basis.toMatrix_apply]
    have hAQ_col0 : ∀ j, (A * Q) j 0 = μ * u0.ofLp j := fun j ↦ by
      rw [Matrix.mul_apply, show (∑ k, A j k * Q k 0) = (A *ᵥ u0.ofLp) j by
        simp [mulVec, dotProduct, hQ_apply, hb0], hAu0]; rfl
    let B := star Q * A * Q
    have hB_col0 : ∀ i : Fin d, B i.succ 0 = 0 := fun i ↦ by
      rw [show B = star Q * (A * Q) from Matrix.mul_assoc _ _ _, Matrix.mul_apply]
      have h0 : ⟪b i.succ, b 0⟫_𝕜 = 0 := b.orthonormal.2 (Fin.succ_ne_zero i)
      rw [hb0, PiLp.inner_apply] at h0
      have hsum : (∑ k, (star Q) i.succ k * (A * Q) k 0) =
          μ * ∑ k, ⟪(b i.succ).ofLp k, u0.ofLp k⟫_𝕜 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hAQ_col0 k, star_apply, hQ_apply, RCLike.inner_apply, RCLike.star_def]; ring
      rw [hsum, h0, mul_zero]
    let e1 : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
    have he1_inl : ∀ i : Fin 1, e1 (Sum.inl i) = 0 := fun i ↦ by
      ext; simp [e1, finSumFinEquiv_apply_left, Fin.eq_zero i]
    have he1_inr : ∀ j : Fin d, e1 (Sum.inr j) = j.succ := fun j ↦ by
      ext; simp [e1, finSumFinEquiv_apply_right]
    let A1 : Matrix (Fin d) (Fin d) 𝕜 := B.submatrix (e1 ∘ Sum.inr) (e1 ∘ Sum.inr)
    have hcharB : B.charpoly = (X - C (B 0 0)) * A1.charpoly := by
      rw [Matrix.charpoly, det_succ_column_zero, Fin.sum_univ_succ]
      have htail : ∑ i : Fin d, (-1 : 𝕜[X]) ^ (i.succ : ℕ) * B.charmatrix i.succ 0 *
          (B.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [charmatrix_apply_ne B i.succ 0 (Fin.succ_ne_zero i), hB_col0 i, map_zero, neg_zero,
            mul_zero, zero_mul]
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, Fin.succAbove_zero]
      have hsub : B.charmatrix.submatrix Fin.succ Fin.succ = A1.charmatrix := by
        ext i j; by_cases hij : i = j <;> simp [A1, Function.comp_apply, he1_inr, hij, Fin.succ_inj]
      rw [hsub, ← Matrix.charpoly]
    have hA1_splits : A1.charpoly.Splits := by
      have hB_splits : B.charpoly.Splits := by rwa [charpoly_conj_unitary hQ]
      exact hB_splits.of_dvd
        (by rw [hcharB]; exact mul_ne_zero (X_sub_C_ne_zero _) (charpoly_monic A1).ne_zero)
        ⟨X - C (B 0 0), by rw [hcharB, mul_comm]⟩
    obtain ⟨U1, hU1, hU1_tri⟩ := ih A1 hA1_splits
    let U_ext := (fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 U1).submatrix e1.symm e1.symm
    refine ⟨Q * U_ext,
      Submonoid.mul_mem _ hQ (block_diag_mem_unitaryGroup e1 (Submonoid.one_mem _) hU1), ?_⟩
    rw [show star (Q * U_ext) * A * (Q * U_ext) = star U_ext * B * U_ext by
      simp only [star_mul, Matrix.mul_assoc, B]]
    exact conj_block_diag_isUpperTriangular (Nat.add_comm 1 d)
      (fun j i ↦ by rw [he1_inr, he1_inl]; exact hB_col0 j)
      (fun i j hji ↦ absurd hji (by omega)) hU1_tri

/-- **Schur's unitary triangularization theorem** over `ℝ` or `ℂ`: every square matrix on a finite
linearly ordered index set whose characteristic polynomial splits over `𝕜` is unitarily similar to
an upper-triangular matrix `star U * A * U`. -/
theorem exists_mem_unitaryGroup_isUpperTriangular_of_splits {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [LinearOrder n] {A : Matrix n n 𝕜} (hA : A.charpoly.Splits) :
    ∃ U ∈ unitaryGroup n 𝕜, (star U * A * U).IsUpperTriangular := by
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  let A_fin := reindex e.symm.toEquiv e.symm.toEquiv A
  obtain ⟨U_fin, hU_fin, htri_fin⟩ :=
    fin_schur_triangularization_aux (Fintype.card n) A_fin (by rwa [charpoly_reindex])
  refine ⟨U_fin.submatrix e.symm.toEquiv e.symm.toEquiv,
    submatrix_equiv_mem_unitary.mpr hU_fin, ?_⟩
  rw [conj_submatrix_equiv e.symm.toEquiv U_fin A]
  exact htri_fin.submatrix_of_strictMono e.symm.strictMono

/-- **Schur's complex unitary triangularization theorem**: every complex square matrix on a finite
linearly ordered index set is unitarily similar to an upper-triangular matrix. -/
theorem exists_mem_unitaryGroup_isUpperTriangular {n : Type*} [Fintype n] [LinearOrder n]
    (A : Matrix n n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ, (star U * A * U).IsUpperTriangular :=
  exists_mem_unitaryGroup_isUpperTriangular_of_splits (IsAlgClosed.splits A.charpoly)

private lemma roots_prod_X_sub_C_univ {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] (f : m → 𝕜) :
    (∏ i : m, (X - C (f i))).roots = Finset.univ.val.map f := by
  have hprod : (∏ i : m, (X - C (f i))) =
      ((Finset.univ.val.map f).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, roots_multiset_prod_X_sub_C]

section SchurSpectralIdentities

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [LinearOrder n]

/-- If `U ∈ unitaryGroup n 𝕜` puts `T = star U * A * U` into upper-triangular form, the
characteristic polynomial of `A` factors as `∏ i, (X - C (T i i))`. -/
theorem charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular {A U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hT : (star U * A * U).IsUpperTriangular) :
    A.charpoly = ∏ i : n, (X - C ((star U * A * U) i i)) := by
  rw [← charpoly_conj_unitary hU A, charpoly_of_isUpperTriangular _ hT]

/-- If `U ∈ unitaryGroup n 𝕜` puts `T = star U * A * U` into upper-triangular form, the multiset
of roots of `A.charpoly` counted with multiplicity equals the diagonal multiset of `T`. -/
theorem roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular {A U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hT : (star U * A * U).IsUpperTriangular) :
    A.charpoly.roots = Finset.univ.val.map fun i : n ↦ (star U * A * U) i i := by
  rw [charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT, roots_prod_X_sub_C_univ]

/-- If `U ∈ unitaryGroup n 𝕜` puts `T = star U * A * U` into upper-triangular form, the determinant
of `A` equals the product of the diagonal entries of `T`. -/
theorem det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular {A U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hT : (star U * A * U).IsUpperTriangular) :
    A.det = ∏ i : n, (star U * A * U) i i := by
  rw [← det_of_isUpperTriangular hT, det_mul, det_mul, mul_right_comm, ← det_mul,
    Unitary.star_mul_self_of_mem hU, det_one, one_mul]

/-- If `U ∈ unitaryGroup n 𝕜` puts `T = star U * A * U` into upper-triangular form, then
`(A ^ k).trace = ∑ i, T i i ^ k` for every natural exponent `k`. -/
theorem trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular {A U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hT : (star U * A * U).IsUpperTriangular) (k : ℕ) :
    (A ^ k).trace = ∑ i : n, ((star U * A * U) i i) ^ k := by
  have hpow : (star U * A * U) ^ k = star U * A ^ k * U := by
    induction k with
    | zero => simp [Unitary.star_mul_self_of_mem hU]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  rw [← show ((star U * A * U) ^ k).trace = (A ^ k).trace by
    rw [hpow, trace_mul_cycle, mem_unitaryGroup_iff.mp hU, Matrix.one_mul], trace]
  exact Finset.sum_congr rfl fun i _ ↦ pow_apply_diag_of_isUpperTriangular hT k i

end SchurSpectralIdentities

/-! ### Simultaneous Unitary Triangularization of Commuting Complex Families -/

private lemma fin_commuting_schur_aux :
    ∀ (d : ℕ) (ℱ : Set (Matrix (Fin d) (Fin d) ℂ)),
      ℱ.Pairwise Commute →
      ∃ U ∈ unitaryGroup (Fin d) ℂ, ∀ A ∈ ℱ, (star U * A * U).IsUpperTriangular := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ℱ hcomm
    by_cases hd : d ≤ 1
    · refine ⟨1, Submonoid.one_mem _, fun A _ i j hji ↦ ?_⟩; change j < i at hji; omega
    · push Not at hd
      by_cases hscalar : ∀ A ∈ ℱ, ∃ c : ℂ, A = c • (1 : Matrix (Fin d) (Fin d) ℂ)
      · refine ⟨1, Submonoid.one_mem _, fun A hA i j hji ↦ ?_⟩
        change j < i at hji; obtain ⟨c, rfl⟩ := hscalar A hA; simp [one_apply_ne (ne_of_gt hji)]
      · push Not at hscalar
        obtain ⟨A0, hA0_mem, hA0_nonscalar⟩ := hscalar
        have hdeg : A0.charpoly.degree ≠ 0 := by
          rw [degree_eq_natDegree (charpoly_monic A0).ne_zero, charpoly_natDegree_eq_dim,
            Fintype.card_fin]
          exact Nat.cast_ne_zero.mpr (by omega)
        obtain ⟨μ, hμ⟩ := (IsAlgClosed.splits A0.charpoly).exists_eval_eq_zero hdeg
        let E := EuclideanSpace ℂ (Fin d)
        let T0 : Module.End ℂ E := toEuclideanLin A0
        let W : Submodule ℂ E := Module.End.eigenspace T0 μ
        obtain ⟨v0, hv0_ne, hv0_eig⟩ := exists_ker_of_eval_charpoly hμ
        have hv0_mem : WithLp.toLp 2 v0 ∈ W :=
          Module.End.mem_eigenspace_iff.mpr (congrArg (WithLp.toLp 2) hv0_eig)
        have hW_ne_top : W ≠ ⊤ := fun htop ↦
          hA0_nonscalar μ <| toEuclideanLin.injective <| LinearMap.ext fun x ↦
            (Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top : x ∈ W)).trans
              (by ext i; simp)
        let k := Module.finrank ℂ W
        have hk_pos : 0 < k := Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨WithLp.toLp 2 v0, hv0_mem⟩, fun h ↦ hv0_ne (congrArg (WithLp.ofLp ∘ Subtype.val) h)⟩
        have hk_lt : k < d := by
          have hlt := Submodule.finrank_lt hW_ne_top
          rwa [finrank_euclideanSpace, Fintype.card_fin] at hlt
        let r := Module.finrank ℂ ↥Wᗮ
        have hkr : k + r = d := by
          have hsum := W.finrank_add_finrank_orthogonal
          rwa [finrank_euclideanSpace, Fintype.card_fin] at hsum
        have hr_lt : r < d := by omega
        have hW_inv : ∀ B ∈ ℱ, ∀ w ∈ W, toEuclideanLin B w ∈ W := fun B hB w hw ↦ by
          rw [Module.End.mem_eigenspace_iff] at hw ⊢
          have hAB : A0 * B = B * A0 :=
            if hBA : A0 = B then hBA ▸ rfl else (hcomm hA0_mem hB hBA).eq
          calc T0 (toEuclideanLin B w)
              = toEuclideanLin (A0 * B) w := by simp [T0, toEuclideanLin, toLpLin_mul_same]
            _ = toEuclideanLin B (T0 w) := by rw [hAB]; simp [T0, toEuclideanLin, toLpLin_mul_same]
            _ = μ • toEuclideanLin B w := by rw [hw, map_smul]
        let e_sum : Fin k ⊕ Fin r ≃ Fin d := finSumFinEquiv.trans (finCongr hkr)
        obtain ⟨Q, hQ, h_block_zero⟩ : ∃ Q ∈ unitaryGroup (Fin d) ℂ,
            ∀ B ∈ ℱ, ∀ (j : Fin r) (i : Fin k),
              (star Q * B * Q) (e_sum (Sum.inr j)) (e_sum (Sum.inl i)) = 0 := by
          let bW := stdOrthonormalBasis ℂ W
          let bWp := stdOrthonormalBasis ℂ ↥Wᗮ
          let v_fam : Fin d → E := fun idx ↦ Sum.elim (fun i ↦ (bW i : E)) (fun j ↦ (bWp j : E))
            (e_sum.symm idx)
          have hv_orth : Orthonormal ℂ v_fam := by
            rw [orthonormal_iff_ite]; intro i j; simp only [v_fam]
            rcases hi : e_sum.symm i with i1 | i2 <;> rcases hj : e_sum.symm j with j1 | j2
            · have hij : (i = j) ↔ (i1 = j1) := by
                rw [← e_sum.symm.injective.eq_iff, hi, hj, Sum.inl.injEq]
              rw [Sum.elim_inl, Sum.elim_inl, ← Submodule.coe_inner,
                orthonormal_iff_ite.mp bW.orthonormal i1 j1]
              by_cases h : i1 = j1 <;> [simp [h, hij.mpr h]; simp [h, mt hij.mp h]]
            · rw [ite_eq_right_iff.mpr fun hc ↦ by rw [hc, hj] at hi; cases hi]
              exact Submodule.inner_right_of_mem_orthogonal (bW i1).property (bWp j2).property
            · rw [ite_eq_right_iff.mpr fun hc ↦ by rw [hc, hj] at hi; cases hi]
              exact Submodule.inner_left_of_mem_orthogonal (bW j1).property (bWp i2).property
            · have hij : (i = j) ↔ (i2 = j2) := by
                rw [← e_sum.symm.injective.eq_iff, hi, hj, Sum.inr.injEq]
              rw [Sum.elim_inr, Sum.elim_inr, ← Submodule.coe_inner,
                orthonormal_iff_ite.mp bWp.orthonormal i2 j2]
              by_cases h : i2 = j2 <;> [simp [h, hij.mpr h]; simp [h, mt hij.mp h]]
          have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
          let b_all := (basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent
            (by rw [finrank_euclideanSpace])).toOrthonormalBasis (by simpa using hv_orth)
          let Q := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b_all.toBasis
          have hQ := (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b_all
          refine ⟨Q, hQ, fun B hB j i ↦ ?_⟩
          have hQ_ap : ∀ a b_idx, Q a b_idx = (v_fam b_idx).ofLp a := fun a b_idx ↦ by
            simp [Q, Module.Basis.toMatrix_apply, b_all]
          have hBQ : ∀ a, (B * Q) a (e_sum (Sum.inl i)) =
              (toEuclideanLin B (bW i : E)).ofLp a := fun a ↦ by
            simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct, hQ_ap, v_fam]
          rw [Matrix.mul_assoc, Matrix.mul_apply,
            ← Submodule.inner_left_of_mem_orthogonal (hW_inv B hB _ (bW i).property)
              (bWp j).property,
            PiLp.inner_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [star_apply, hQ_ap, hBQ, RCLike.inner_apply, RCLike.star_def, mul_comm]
          simp [v_fam]
        let f1 : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin k) (Fin k) ℂ := fun B ↦
          (star Q * B * Q).submatrix (e_sum ∘ Sum.inl) (e_sum ∘ Sum.inl)
        let f2 : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin r) (Fin r) ℂ := fun B ↦
          (star Q * B * Q).submatrix (e_sum ∘ Sum.inr) (e_sum ∘ Sum.inr)
        have hconj_mul_Q : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
            star Q * (X * Y) * Q = (star Q * X * Q) * (star Q * Y * Q) := fun X Y ↦ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q (star Q), mem_unitaryGroup_iff.mp hQ, Matrix.one_mul]
        have h_f1_mul : ∀ B1 ∈ ℱ, ∀ B2 ∈ ℱ, f1 (B1 * B2) = f1 B1 * f1 B2 := fun B1 _ B2 hB2 ↦ by
          ext i1 i2
          change (star Q * (B1 * B2) * Q) (e_sum (Sum.inl i1)) (e_sum (Sum.inl i2)) =
            (f1 B1 * f1 B2) i1 i2
          rw [hconj_mul_Q, Matrix.mul_apply, ← e_sum.sum_comp, Fintype.sum_sum_type,
            Matrix.mul_apply]
          have hzero : ∑ x : Fin r, (star Q * B1 * Q) (e_sum (Sum.inl i1)) (e_sum (Sum.inr x)) *
              (star Q * B2 * Q) (e_sum (Sum.inr x)) (e_sum (Sum.inl i2)) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by rw [h_block_zero B2 hB2 x i2, mul_zero]
          rw [hzero, add_zero]; rfl
        have h_f2_mul : ∀ B1 ∈ ℱ, ∀ B2 ∈ ℱ, f2 (B1 * B2) = f2 B1 * f2 B2 := fun B1 hB1 B2 _ ↦ by
          ext j1 j2
          change (star Q * (B1 * B2) * Q) (e_sum (Sum.inr j1)) (e_sum (Sum.inr j2)) =
            (f2 B1 * f2 B2) j1 j2
          rw [hconj_mul_Q, Matrix.mul_apply, ← e_sum.sum_comp, Fintype.sum_sum_type,
            Matrix.mul_apply]
          have hzero : ∑ x : Fin k, (star Q * B1 * Q) (e_sum (Sum.inr j1)) (e_sum (Sum.inl x)) *
              (star Q * B2 * Q) (e_sum (Sum.inl x)) (e_sum (Sum.inr j2)) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by rw [h_block_zero B1 hB1 j1 x, zero_mul]
          rw [hzero, zero_add]; rfl
        have hcomm1 : (f1 '' ℱ).Pairwise Commute := by
          rintro _ ⟨B1, hB1, rfl⟩ _ ⟨B2, hB2, rfl⟩ hne
          rw [commute_iff_eq, ← h_f1_mul B1 hB1 B2 hB2, ← h_f1_mul B2 hB2 B1 hB1,
            (hcomm hB1 hB2 fun h ↦ hne (congrArg f1 h)).eq]
        have hcomm2 : (f2 '' ℱ).Pairwise Commute := by
          rintro _ ⟨B1, hB1, rfl⟩ _ ⟨B2, hB2, rfl⟩ hne
          rw [commute_iff_eq, ← h_f2_mul B1 hB1 B2 hB2, ← h_f2_mul B2 hB2 B1 hB1,
            (hcomm hB1 hB2 fun h ↦ hne (congrArg f2 h)).eq]
        obtain ⟨U1, hU1, hU1_tri⟩ := ih k hk_lt (f1 '' ℱ) hcomm1
        obtain ⟨U2, hU2, hU2_tri⟩ := ih r hr_lt (f2 '' ℱ) hcomm2
        let U_sum := (fromBlocks U1 0 0 U2).submatrix e_sum.symm e_sum.symm
        refine ⟨Q * U_sum, Submonoid.mul_mem _ hQ (block_diag_mem_unitaryGroup e_sum hU1 hU2),
          fun B hB ↦ ?_⟩
        rw [show star (Q * U_sum) * B * (Q * U_sum) = star U_sum * (star Q * B * Q) * U_sum by
          simp only [star_mul, Matrix.mul_assoc]]
        exact conj_block_diag_isUpperTriangular hkr (h_block_zero B hB)
          (hU1_tri (f1 B) ⟨B, hB, rfl⟩) (hU2_tri (f2 B) ⟨B, hB, rfl⟩)

/-- **Simultaneous Schur unitary triangularization**: any pairwise commuting set `ℱ` of complex
square matrices on a finite linearly ordered index set is simultaneously unitarily similar to
upper-triangular matrices under a single unitary matrix `U`. -/
theorem exists_mem_unitaryGroup_forall_isUpperTriangular_of_commute {n : Type*}
    [Fintype n] [LinearOrder n] {ℱ : Set (Matrix n n ℂ)} (hcomm : ℱ.Pairwise Commute) :
    ∃ U ∈ unitaryGroup n ℂ, ∀ A ∈ ℱ, (star U * A * U).IsUpperTriangular := by
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  let φ := reindexRingEquiv ℂ e.symm.toEquiv
  have hcomm_fin : (φ '' ℱ).Pairwise Commute := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    exact (hcomm hA hB fun h ↦ hne (congrArg φ h)).map φ
  obtain ⟨U_fin, hU_fin, htri_fin⟩ := fin_commuting_schur_aux (Fintype.card n) (φ '' ℱ) hcomm_fin
  refine ⟨U_fin.submatrix e.symm.toEquiv e.symm.toEquiv,
    submatrix_equiv_mem_unitary.mpr hU_fin, fun A hA ↦ ?_⟩
  rw [conj_submatrix_equiv e.symm.toEquiv U_fin A]
  exact (htri_fin (φ A) ⟨A, hA, rfl⟩).submatrix_of_strictMono e.symm.strictMono

/-- Indexed-family version of simultaneous Schur unitary triangularization for pairwise commuting
complex matrices (the index type `ι` need not be finite). -/
theorem exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute {n ι : Type*}
    [Fintype n] [LinearOrder n] (F : ι → Matrix n n ℂ)
    (hcomm : Pairwise fun r s ↦ Commute (F r) (F s)) :
    ∃ U ∈ unitaryGroup n ℂ, ∀ r : ι, (star U * F r * U).IsUpperTriangular := by
  have hset : (Set.range F).Pairwise Commute := by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hne
    exact hcomm fun h ↦ hne (congrArg F h)
  obtain ⟨U, hU, htri⟩ := exists_mem_unitaryGroup_forall_isUpperTriangular_of_commute hset
  exact ⟨U, hU, fun r ↦ htri (F r) ⟨r, rfl⟩⟩

/-- **Simultaneous eigenvalue ordering for commuting complex matrices**: if `A, B : Matrix n n ℂ`
commute, there exist indexings `α, β : n → ℂ` of their characteristic roots (with multiplicity)
such that the characteristic roots of `A + B` are `α i + β i` and those of `A * B` are
`α i * β i`. -/
theorem exists_diag_roots_add_and_mul_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAB : Commute A B) :
    ∃ α β : n → ℂ,
      A.charpoly.roots = Finset.univ.val.map α ∧
      B.charpoly.roots = Finset.univ.val.map β ∧
      (A + B).charpoly.roots = Finset.univ.val.map (fun i ↦ α i + β i) ∧
      (A * B).charpoly.roots = Finset.univ.val.map (fun i ↦ α i * β i) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' := reindex e e A
  let B' := reindex e e B
  have hAB' : Commute A' B' := hAB.map (reindexRingEquiv ℂ e)
  let F : Bool → Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    fun b ↦ if b then B' else A'
  have hpair : Pairwise fun b1 b2 : Bool ↦ Commute (F b1) (F b2) := by
    intro b1 b2 hne; cases b1 <;> cases b2
    · exact absurd rfl hne
    · exact hAB'
    · exact hAB'.symm
    · exact absurd rfl hne
  obtain ⟨U, hU, htri⟩ :=
    exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute F hpair
  have hTA : (star U * A' * U).IsUpperTriangular := htri false
  have hTB : (star U * B' * U).IsUpperTriangular := htri true
  have hconj_add : star U * (A' + B') * U = star U * A' * U + star U * B' * U := by
    rw [Matrix.mul_add, Matrix.add_mul]
  have hconj_mul : star U * (A' * B') * U = (star U * A' * U) * (star U * B' * U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  have hT_add : (star U * (A' + B') * U).IsUpperTriangular := hconj_add ▸ hTA.add hTB
  have hT_mul : (star U * (A' * B') * U).IsUpperTriangular := hconj_mul ▸ hTA.mul hTB
  have hmap_univ : ∀ f : Fin (Fintype.card n) → ℂ,
      (Finset.univ : Finset (Fin (Fintype.card n))).val.map f =
        (Finset.univ : Finset n).val.map (fun i ↦ f (e i)) := fun f ↦ by
    rw [show (Finset.univ : Finset (Fin (Fintype.card n))).val =
      (Finset.univ : Finset n).val.map e by simp, Multiset.map_map]; rfl
  refine ⟨fun i ↦ (star U * A' * U) (e i) (e i), fun i ↦ (star U * B' * U) (e i) (e i),
    ?_, ?_, ?_, ?_⟩
  · rw [← charpoly_reindex e A,
      roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hTA, hmap_univ]
  · rw [← charpoly_reindex e B,
      roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hTB, hmap_univ]
  · rw [← charpoly_reindex e (A + B), show reindex e e (A + B) = A' + B' by ext; simp [A', B'],
      roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT_add, hmap_univ]
    exact Multiset.map_congr rfl fun i _ ↦ by rw [hconj_add]; rfl
  · have hA_mul_B : reindex e e (A * B) = A' * B' := map_mul (reindexRingEquiv ℂ e) A B
    rw [← charpoly_reindex e (A * B), hA_mul_B,
      roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT_mul, hmap_univ]
    exact Multiset.map_congr rfl fun i _ ↦ by
      rw [hconj_mul, mul_apply_diag_of_isUpperTriangular hTA hTB]

end SchurTriangularization

/-! ### Triangular Rigidity, Schur's Eigenvalue–Frobenius Inequality, and Normal Matrix TFAE -/

section NormalTFAE

/-- **Normal upper-triangular rigidity**: over `ℝ` or `ℂ`, every normal upper-triangular matrix on
a finite linearly ordered index set is diagonal (`T i j = 0` for all `i ≠ j`). -/
theorem IsUpperTriangular.isDiag_of_isStarNormal {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [LinearOrder n] {T : Matrix n n 𝕜} (hT : T.IsUpperTriangular)
    [IsStarNormal T] : T.IsDiag := by
  have hrow : ∀ i : n, ∀ j : n, i ≠ j → T i j = 0 := fun i ↦
    @WellFounded.induction n (· < ·) (Finite.wellFounded_of_trans_of_irrefl (· < ·))
      (fun x ↦ ∀ j : n, x ≠ j → T x j = 0) i fun x ih j hxj ↦ by
        rcases lt_or_gt_of_ne hxj with hxj_lt | hjx_lt
        · have hcomm : Tᴴ * T = T * Tᴴ := star_comm_self' T
          have heq := congrArg RCLike.re (congrFun (congrFun hcomm x) x)
          rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum] at heq
          have h_conj_left : ∀ k : n, RCLike.re ((Tᴴ x k) * T k x) = ‖T k x‖ ^ 2 := fun k ↦ by
            rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
              RCLike.ofReal_re]
          have h_conj_right : ∀ k : n, RCLike.re (T x k * (Tᴴ k x)) = ‖T x k‖ ^ 2 := fun k ↦ by
            rw [conjTranspose_apply, mul_comm, RCLike.star_def, RCLike.conj_mul,
              ← RCLike.ofReal_pow, RCLike.ofReal_re]
          simp_rw [h_conj_left, h_conj_right] at heq
          have hleft : ∑ k : n, ‖T k x‖ ^ 2 = ‖T x x‖ ^ 2 := by
            refine Finset.sum_eq_single x (fun k _ hkx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ x) h)
            rcases lt_or_gt_of_ne hkx with hkx_lt | hxk_lt
            · simp [ih k hkx_lt x hkx_lt.ne]
            · simp [hT hxk_lt]
          rw [hleft, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at heq
          have hsum_zero : ∑ k ∈ Finset.univ.erase x, ‖T x k‖ ^ 2 = 0 := by linarith
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_zero j
              (Finset.mem_erase.mpr ⟨hxj.symm, Finset.mem_univ j⟩)))
        · exact hT hjx_lt
  exact fun i j hij ↦ hrow i j hij

/-- If `U ∈ unitaryGroup n ℂ` puts `T = star U * A * U` into upper-triangular form, Schur's squared
departure from normality equals the sum of squared moduli of the strictly upper-triangular entries
of `T`. -/
theorem normalityDepartureSq_eq_sum_strictUpper {n : Type*} [Fintype n] [LinearOrder n]
    {A U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hT : (star U * A * U).IsUpperTriangular) :
    A.normalityDepartureSq =
      ∑ p ∈ Finset.univ.filter (fun p : n × n ↦ p.1 < p.2), ‖(star U * A * U) p.1 p.2‖ ^ 2 := by
  let T : Matrix n n ℂ := star U * A * U
  have hTU : star U * A * U = T := rfl
  rw [← normalityDepartureSq_conj_unitary hU A, hTU, normalityDepartureSq]
  have hT' : T.IsUpperTriangular := hT
  have hroots : (T.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum = ∑ i : n, ‖T i i‖ ^ 2 := by
    rw [charpoly_of_isUpperTriangular T hT', roots_prod_X_sub_C_univ, Multiset.map_map]; rfl
  rw [hroots, (Fintype.sum_prod_type fun p : n × n ↦ ‖T p.1 p.2‖ ^ 2).symm]
  have hsplit : (∑ p : n × n, ‖T p.1 p.2‖ ^ 2) =
      (∑ i : n, ‖T i i‖ ^ 2) +
        ∑ p ∈ Finset.univ.filter (fun p : n × n ↦ p.1 < p.2), ‖T p.1 p.2‖ ^ 2 := by
    rw [Finset.sum_filter, show (∑ i : n, ‖T i i‖ ^ 2) =
        ∑ p : n × n, if p.1 = p.2 then ‖T p.1 p.2‖ ^ 2 else 0 by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · simp [hlt, hlt.ne]
    · simp [heq]
    · simp [hgt.ne', not_lt_of_gt hgt, hT' hgt]
  linarith

/-- **Schur's eigenvalue–Frobenius nonnegativity**: $\Delta_{\mathrm{F}}^2(A) \ge 0$ for every
complex square matrix $A$ on any finite index set. -/
theorem normalityDepartureSq_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : 0 ≤ A.normalityDepartureSq := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  rw [← normalityDepartureSq_reindex e A]
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular (reindex e e A)
  rw [normalityDepartureSq_eq_sum_strictUpper hU hT]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Schur's eigenvalue–Frobenius inequality**: the sum of squared moduli of the characteristic
roots of $A \in M_n(\mathbb{C})$ (counted with algebraic multiplicity) is at most
$\|A\|_{\mathrm{F}}^2$. -/
theorem sum_norm_sq_roots_charpoly_le_frobenius_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum ≤ ‖A‖ ^ 2 := by
  have h := normalityDepartureSq_nonneg A
  rw [normalityDepartureSq_eq_frobenius_norm_sq_sub] at h; linarith

private lemma selfCommutator_reindex {R m n : Type*} [Fintype m] [Fintype n] [Ring R] [StarRing R]
    (e : n ≃ m) (A : Matrix n n R) :
    (reindex e e A).selfCommutator = reindex e e A.selfCommutator := by
  ext i j
  change ((reindex e e A)ᴴ * reindex e e A) i j - (reindex e e A * (reindex e e A)ᴴ) i j =
    (Aᴴ * A) (e.symm i) (e.symm j) - (A * Aᴴ) (e.symm i) (e.symm j)
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1 <;> rw [← e.symm.sum_comp] <;> rfl

section CommuteHermitianSkewHermitian

variable {n : Type*} [Fintype n]

/-- A complex matrix is normal if and only if its Hermitian part $\frac{1}{2}(A + A^{\mathrm{H}})$
and skew-Hermitian part $\frac{1}{2}(A - A^{\mathrm{H}})$ commute. -/
theorem isStarNormal_iff_commute_hermitian_skewHermitian (A : Matrix n n ℂ) :
    IsStarNormal A ↔
      Commute ((1 / 2 : ℂ) • (A + Aᴴ)) ((1 / 2 : ℂ) • (A - Aᴴ)) := by
  have hid : ((1 / 2 : ℂ) • (A + Aᴴ)) * ((1 / 2 : ℂ) • (A - Aᴴ)) -
      ((1 / 2 : ℂ) • (A - Aᴴ)) * ((1 / 2 : ℂ) • (A + Aᴴ)) =
      (1 / 2 : ℂ) • A.selfCommutator := by
    have hexp1 : ((1 / 2 : ℂ) • (A + Aᴴ)) * ((1 / 2 : ℂ) • (A - Aᴴ)) =
        (1 / 4 : ℂ) • (A * A - A * Aᴴ + (Aᴴ * A - Aᴴ * Aᴴ)) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
      norm_num
    have hexp2 : ((1 / 2 : ℂ) • (A - Aᴴ)) * ((1 / 2 : ℂ) • (A + Aᴴ)) =
        (1 / 4 : ℂ) • (A * A + A * Aᴴ - (Aᴴ * A + Aᴴ * Aᴴ)) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      norm_num
    rw [hexp1, hexp2]; ext i j
    change (1 / 4 : ℂ) * (((A * A) i j - (A * Aᴴ) i j) + ((Aᴴ * A) i j - (Aᴴ * Aᴴ) i j)) -
      (1 / 4 : ℂ) * (((A * A) i j + (A * Aᴴ) i j) - ((Aᴴ * A) i j + (Aᴴ * Aᴴ) i j)) =
      (1 / 2 : ℂ) * ((Aᴴ * A) i j - (A * Aᴴ) i j)
    ring
  have hcomm_iff : Commute ((1 / 2 : ℂ) • (A + Aᴴ)) ((1 / 2 : ℂ) • (A - Aᴴ)) ↔
      A.selfCommutator = 0 := by rw [commute_iff_eq, ← sub_eq_zero, hid, smul_eq_zero]; simp
  exact (selfCommutator_eq_zero_iff_isStarNormal A).symm.trans hcomm_iff.symm

end CommuteHermitianSkewHermitian

section Equivalences

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex matrix is normal if and only if `‖A.toEuclideanLin x‖ = ‖Aᴴ.toEuclideanLin x‖` for
every Euclidean vector `x`. -/
theorem isStarNormal_iff_forall_norm_toEuclideanLin_eq (A : Matrix n n ℂ) :
    IsStarNormal A ↔ ∀ x : EuclideanSpace ℂ n, ‖A.toEuclideanLin x‖ = ‖Aᴴ.toEuclideanLin x‖ := by
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := toEuclideanCLM (𝕜 := ℂ) A
  have h1 : IsStarNormal A ↔ IsStarNormal T := by
    rw [isStarNormal_iff, isStarNormal_iff, commute_iff_eq, commute_iff_eq]
    change star A * A = A * star A ↔ star T * T = T * star T
    rw [← map_star (toEuclideanCLM (n := n) (𝕜 := ℂ)), ← map_mul, ← map_mul]
    exact (EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := ℂ))).eq_iff.symm
  rw [h1, ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint]
  exact forall_congr' fun x ↦ by simp only [T, adjoint_toEuclideanCLM, toEuclideanCLM_apply]

/-- A complex matrix is normal if and only if it is unitarily diagonalizable:
`A = U * diagonal d * star U` for some `U ∈ unitaryGroup n ℂ` and `d : n → ℂ`. -/
theorem isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star (A : Matrix n n ℂ) :
    IsStarNormal A ↔
      ∃ U ∈ unitaryGroup n ℂ, ∃ d : n → ℂ, A = U * diagonal d * star U := by
  constructor
  · intro hA
    obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
    refine ⟨U, hU, d, ?_⟩
    calc A = (U * star U) * A * (U * star U) := by
            rw [mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * A * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * diagonal d * star U := by rw [hd]
  · rintro ⟨U, hU, d, rfl⟩
    rw [isStarNormal_iff, commute_iff_eq]
    have hstar : star (U * diagonal d * star U) = U * diagonal (star d) * star U := by
      simp only [star_mul, star_star, Matrix.mul_assoc]
      rw [star_eq_conjTranspose (diagonal d), diagonal_conjTranspose]
    have hmul (d1 d2 : n → ℂ) :
        (U * diagonal d1 * star U) * (U * diagonal d2 * star U) =
          U * diagonal (d1 * d2) * star U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, mem_unitaryGroup_iff'.mp hU, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal d1), diagonal_mul_diagonal]; rfl
    rw [hstar, hmul, hmul, mul_comm (star d) d]

/-- Schur's squared departure from normality vanishes if and only if `A` is normal. -/
@[simp]
theorem normalityDepartureSq_eq_zero_iff_isStarNormal (A : Matrix n n ℂ) :
    A.normalityDepartureSq = 0 ↔ IsStarNormal A := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' := reindex e e A
  have hnorm_iff : IsStarNormal A' ↔ IsStarNormal A := by
    rw [← selfCommutator_eq_zero_iff_isStarNormal, ← selfCommutator_eq_zero_iff_isStarNormal,
      selfCommutator_reindex]
    exact ⟨fun h ↦ by ext i j; simpa [e.symm_apply_apply] using congrFun (congrFun h (e i)) (e j),
      fun h ↦ by rw [h]; rfl⟩
  rw [← normalityDepartureSq_reindex e A, ← hnorm_iff]
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  let T := star U * A' * U
  have hTU : star U * A' * U = T := rfl
  have hT_norm_iff : IsStarNormal T ↔ IsStarNormal A' := by
    rw [← selfCommutator_eq_zero_iff_isStarNormal, ← selfCommutator_eq_zero_iff_isStarNormal,
      ← hTU, selfCommutator_conj_unitary hU]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, Matrix.mul_zero, Matrix.zero_mul]⟩
    calc A'.selfCommutator
        = (U * star U) * A'.selfCommutator * (U * star U) := by
            rw [mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * A'.selfCommutator * U) * star U := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  rw [normalityDepartureSq_eq_sum_strictUpper hU hT, hTU, ← hT_norm_iff]
  constructor
  · intro hsum
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
    have hdiag : T.IsDiag := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          (hzero (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)))
      · exact hT hgt
    rw [← hdiag.diagonal_diag, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  · intro hT_norm
    have hdiag : T.IsDiag := hT.isDiag_of_isStarNormal
    exact Finset.sum_eq_zero fun p hp ↦ by
      rw [hdiag (Finset.mem_filter.mp hp).2.ne, norm_zero, sq, mul_zero]

/-- **Equivalent characterizations of normal complex matrices**: for $A \in M_n(\mathbb{C})$,
normality, isometric equality with the adjoint on $\ell^2(n, \mathbb{C})$, commutativity of the
Hermitian and skew-Hermitian parts, unitary diagonalizability, and vanishing of Schur's squared
departure from normality are all equivalent. -/
theorem isStarNormal_tfae (A : Matrix n n ℂ) :
    List.TFAE
      [IsStarNormal A,
       ∀ x : EuclideanSpace ℂ n, ‖A.toEuclideanLin x‖ = ‖Aᴴ.toEuclideanLin x‖,
       Commute ((1 / 2 : ℂ) • (A + Aᴴ)) ((1 / 2 : ℂ) • (A - Aᴴ)),
       ∃ U ∈ unitaryGroup n ℂ, ∃ d : n → ℂ, A = U * diagonal d * star U,
       A.normalityDepartureSq = 0] := by
  tfae_have 1 ↔ 2 := isStarNormal_iff_forall_norm_toEuclideanLin_eq A
  tfae_have 1 ↔ 3 := isStarNormal_iff_commute_hermitian_skewHermitian A
  tfae_have 1 ↔ 4 := isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A
  tfae_have 5 ↔ 1 := normalityDepartureSq_eq_zero_iff_isStarNormal A
  tfae_finish

end Equivalences

end NormalTFAE

/-! ### Sharp Henrici–Eberlein Self-Commutator Departure Bound -/

section HenriciEberlein

private lemma sum_range_id_real (d : ℕ) :
    ∑ r ∈ Finset.range d, (r : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_real (d : ℕ) :
    ∑ r ∈ Finset.range d, (r : ℝ) ^ 2 = (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) / 6 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_fin_centered_sq (d : ℕ) :
    ∑ r : Fin d, ((r : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 = ((d : ℝ) ^ 3 - (d : ℝ)) / 12 := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ((r : ℝ) - ((d : ℝ) - 1) / 2) ^ 2)]
  have hexp : ∀ r : ℕ, ((r : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 =
      (r : ℝ) ^ 2 - ((d : ℝ) - 1) * (r : ℝ) + (((d : ℝ) - 1) / 2) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_id_real, sum_range_sq_real]
  ring

private lemma sum_strictUpper_le_weighted_diag {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), ‖T p.1 p.2‖ ^ 2 ≤
      ∑ r : Fin d, ((r : ℝ) - ((d : ℝ) - 1) / 2) * (T.selfCommutator r r).re := by
  let c : Fin d → ℝ := fun r ↦ (r : ℝ) - ((d : ℝ) - 1) / 2
  have hdiag : ∀ r : Fin d, (T.selfCommutator r r).re =
      (∑ k : Fin d, ‖T k r‖ ^ 2) - (∑ j : Fin d, ‖T r j‖ ^ 2) := fun r ↦ by
    have hsub : T.selfCommutator r r = (Tᴴ * T) r r - (T * Tᴴ) r r := rfl
    rw [hsub, Matrix.mul_apply, Matrix.mul_apply, Complex.sub_re, Complex.re_sum, Complex.re_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · rw [conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    · rw [conjTranspose_apply, mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
  have hweighted : ∑ r : Fin d, c r * (T.selfCommutator r r).re =
      ∑ p : Fin d × Fin d, (c p.2 - c p.1) * ‖T p.1 p.2‖ ^ 2 := by
    simp_rw [hdiag, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Fintype.sum_prod_type, show ∑ r : Fin d, ∑ k : Fin d, c r * ‖T k r‖ ^ 2 =
        ∑ k : Fin d, ∑ r : Fin d, c r * ‖T k r‖ ^ 2 from Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show (fun r : Fin d ↦ ((r : ℝ) - ((d : ℝ) - 1) / 2) * (T.selfCommutator r r).re) =
      fun r ↦ c r * (T.selfCommutator r r).re from rfl, hweighted, Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp : p.1 < p.2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hcast : ((p.1 : ℕ) : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := by exact_mod_cast hp
    have hdiff : 1 ≤ c p.2 - c p.1 := by dsimp only [c]; linarith
    nlinarith [sq_nonneg ‖T p.1 p.2‖]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    rcases eq_or_lt_of_le (le_of_not_gt hp) with heq | hgt
    · simp [c, heq]
    · simp [hT hgt]

private lemma sum_diag_re_sq_le_frobenius_norm_sq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) :
    ∑ r : Fin d, (S r r).re ^ 2 ≤ ‖S‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hr : Complex.normSq (S r r) ≤ ∑ j : Fin d, Complex.normSq (S r j) :=
    Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (S r j)) (Finset.mem_univ r)
  have hre : (S r r).re ^ 2 ≤ Complex.normSq (S r r) := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg (S r r).im]
  exact hre.trans hr

/-- **Henrici–Eberlein self-commutator departure bound**: for any complex square matrix $A$ on a
finite index set of cardinality $d = |n|$, one has
$12 (\Delta_{\mathrm{F}}^2(A))^2 \le (d^3 - d) \|[A^*, A]\|_{\mathrm{F}}^2$. -/
theorem twelve_mul_sq_normalityDepartureSq_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    12 * A.normalityDepartureSq ^ 2 ≤
      ((Fintype.card n : ℝ) ^ 3 - Fintype.card n) * ‖A.selfCommutator‖ ^ 2 := by
  set d := Fintype.card n
  let e : n ≃ Fin d := Fintype.equivFin n
  let A' : Matrix (Fin d) (Fin d) ℂ := reindex e e A
  have hsc_norm : ‖A'.selfCommutator‖ ^ 2 = ‖A.selfCommutator‖ ^ 2 := by
    rw [selfCommutator_reindex, frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq]
    simp only [reindex_apply, submatrix_apply]
    rw [← e.symm.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.symm.sum_comp]
  rw [← normalityDepartureSq_reindex e A, ← hsc_norm]
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  set T := star U * A' * U
  have hT_sc : ‖T.selfCommutator‖ ^ 2 = ‖A'.selfCommutator‖ ^ 2 := by
    rw [selfCommutator_conj_unitary hU]
    simpa only [star_eq_conjTranspose] using frobenius_norm_sq_conj_unitary U A'.selfCommutator hU
  rw [← hT_sc, normalityDepartureSq_eq_sum_strictUpper hU hT]
  let c : Fin d → ℝ := fun r ↦ (r : ℝ) - ((d : ℝ) - 1) / 2
  have hsq1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), ‖T p.1 p.2‖ ^ 2) ^ 2 ≤
        (∑ r : Fin d, c r * (T.selfCommutator r r).re) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sum_strictUpper_le_weighted_diag hT) 2
  have hcs : (∑ r : Fin d, c r * (T.selfCommutator r r).re) ^ 2 ≤
      (∑ r : Fin d, c r ^ 2) * (∑ r : Fin d, (T.selfCommutator r r).re ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c fun r ↦ (T.selfCommutator r r).re
  have hprod_le : (∑ r : Fin d, c r ^ 2) * (∑ r : Fin d, (T.selfCommutator r r).re ^ 2) ≤
      (((d : ℝ) ^ 3 - (d : ℝ)) / 12) * ‖T.selfCommutator‖ ^ 2 := by
    rw [← sum_fin_centered_sq d]
    exact mul_le_mul_of_nonneg_left (sum_diag_re_sq_le_frobenius_norm_sq T.selfCommutator)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Square-root form of the Henrici–Eberlein bound:
$\Delta_{\mathrm{F}}^2(A) \le \sqrt{(n^3 - n) / 12}\, \|[A^*, A]\|_{\mathrm{F}}$ for every complex
square matrix $A$ on any finite index set $n$ (including $|n| \le 1$, where both sides vanish). -/
theorem normalityDepartureSq_le_sqrt_mul_frobenius_selfCommutator {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    A.normalityDepartureSq ≤
      Real.sqrt (((Fintype.card n : ℝ) ^ 3 - Fintype.card n) / 12) * ‖A.selfCommutator‖ := by
  have h12 := twelve_mul_sq_normalityDepartureSq_le A
  have hcard_nn : 0 ≤ ((Fintype.card n : ℝ) ^ 3 - Fintype.card n) / 12 := by
    have hsum : 0 ≤ ∑ r : Fin (Fintype.card n),
        ((r : ℝ) - ((Fintype.card n : ℝ) - 1) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rwa [sum_fin_centered_sq] at hsum
  rw [← Real.sqrt_sq (normalityDepartureSq_nonneg A),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt hcard_nn]; linarith

/-- On `Fin 2`, the $2 \times 2$ nilpotent Jordan block $N = E_{0, 1}$ has squared departure from
normality $\Delta_{\mathrm{F}}^2(N) = 1$. -/
theorem normalityDepartureSq_single_zero_one_fin_two :
    (Matrix.single (0 : Fin 2) 1 (1 : ℂ)).normalityDepartureSq = 1 := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have h00 : N 0 0 = 0 := by simp [N]
  have h01 : N 0 1 = 1 := by simp [N]
  have h10 : N 1 0 = 0 := by simp [N]
  have h11 : N 1 1 = 0 := by simp [N]
  have htri : N.IsUpperTriangular := by
    intro i j hji; fin_cases i <;> fin_cases j
    · exact absurd hji (lt_irrefl _)
    · exact absurd hji (by decide)
    · exact h10
    · exact absurd hji (lt_irrefl _)
  have hchar : N.charpoly = X ^ 2 := by
    rw [charpoly_of_isUpperTriangular N htri, Fin.prod_univ_two, h00, h11, map_zero, sub_zero, sq]
  have hroots : N.charpoly.roots = {0, 0} := by rw [hchar, roots_X_pow]; rfl
  change N.normalityDepartureSq = 1
  rw [normalityDepartureSq, hroots]
  simp only [Fin.sum_univ_two, h00, h01, h10, h11, norm_zero, norm_one]; norm_num

/-- On `Fin 2`, the $2 \times 2$ nilpotent Jordan block $N = E_{0, 1}$ has self-commutator squared
Frobenius norm $\|[N^*, N]\|_{\mathrm{F}}^2 = 2$. -/
theorem frobenius_norm_sq_selfCommutator_single_zero_one_fin_two :
    ‖(Matrix.single (0 : Fin 2) 1 (1 : ℂ)).selfCommutator‖ ^ 2 = 2 := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have h00 : N 0 0 = 0 := by simp [N]
  have h01 : N 0 1 = 1 := by simp [N]
  have h10 : N 1 0 = 0 := by simp [N]
  have h11 : N 1 1 = 0 := by simp [N]
  have hentry (i j : Fin 2) : N.selfCommutator i j =
      (Nᴴ i 0 * N 0 j + Nᴴ i 1 * N 1 j) - (N i 0 * Nᴴ 0 j + N i 1 * Nᴴ 1 j) := by
    change (Nᴴ * N) i j - (N * Nᴴ) i j = _
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsc00 : N.selfCommutator 0 0 = -1 := by rw [hentry]; simp [h00, h01, h10]
  have hsc01 : N.selfCommutator 0 1 = 0 := by rw [hentry]; simp [h00, h01, h10, h11]
  have hsc10 : N.selfCommutator 1 0 = 0 := by rw [hentry]; simp [h00, h01, h10, h11]
  have hsc11 : N.selfCommutator 1 1 = 1 := by rw [hentry]; simp [h01, h10, h11]
  change ‖N.selfCommutator‖ ^ 2 = 2
  rw [frobenius_norm_sq_eq_sum_normSq]
  simp only [Fin.sum_univ_two, hsc00, hsc01, hsc10, hsc11, Complex.normSq_neg, map_one, map_zero]
  norm_num

/-- **Sharpness of the Henrici–Eberlein constant at $n = 2$**: the $2 \times 2$ nilpotent matrix
$N = E_{0, 1}$ attains exact equality $12 \cdot 1^2 = (2^3 - 2) \cdot 2$ in the Henrici–Eberlein
inequality. -/
theorem henrici_eberlein_eq_single_zero_one_fin_two :
    let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    12 * N.normalityDepartureSq ^ 2 =
      ((Fintype.card (Fin 2) : ℝ) ^ 3 - Fintype.card (Fin 2)) * ‖N.selfCommutator‖ ^ 2 := by
  intro N
  change 12 * (Matrix.single (0 : Fin 2) 1 (1 : ℂ)).normalityDepartureSq ^ 2 =
    ((Fintype.card (Fin 2) : ℝ) ^ 3 - Fintype.card (Fin 2)) *
      ‖(Matrix.single (0 : Fin 2) 1 (1 : ℂ)).selfCommutator‖ ^ 2
  rw [normalityDepartureSq_single_zero_one_fin_two,
    frobenius_norm_sq_selfCommutator_single_zero_one_fin_two, Fintype.card_fin]; norm_num

private lemma selfCommutator_single_diag_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) :
    (Matrix.single i j (1 : ℂ)).selfCommutator i i = -1 := by
  let B : Matrix n n ℂ := Matrix.single i j 1
  have hsub : B.selfCommutator i i = (Bᴴ * B) i i - (B * Bᴴ) i i := rfl
  change B.selfCommutator i i = -1; rw [hsub, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ k : n, Bᴴ i k * B k i = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [show B k i = 0 from single_apply_of_col_ne i k hij.symm 1, mul_zero]
  have h2 : ∑ k : n, B i k * Bᴴ k i = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [B]
    · intro k _ hkj; rw [show B i k = 0 from single_apply_of_col_ne i i hkj.symm 1, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  rw [h1, h2, zero_sub]

/-- On any nontrivial finite index type `n`, there exist both normal matrices (zero departure from
normality) and non-normal matrices (strictly positive departure from normality and nonzero
self-commutator). -/
theorem exists_normal_and_not_normal_witnesses {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] :
    (∃ A : Matrix n n ℂ, IsStarNormal A ∧ A.normalityDepartureSq = 0) ∧
      (∃ B : Matrix n n ℂ, ¬IsStarNormal B ∧ 0 < B.normalityDepartureSq ∧
        B.selfCommutator ≠ 0) := by
  refine ⟨⟨1, inferInstance, (normalityDepartureSq_eq_zero_iff_isStarNormal 1).mpr inferInstance⟩,
    ?_⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  let B : Matrix n n ℂ := Matrix.single i j 1
  have hsc_ne : B.selfCommutator ≠ 0 := fun h0 ↦
    neg_ne_zero.mpr one_ne_zero
      ((selfCommutator_single_diag_neg_one hij).symm.trans (congrFun (congrFun h0 i) i))
  have hnot_norm : ¬IsStarNormal B := mt (selfCommutator_eq_zero_iff_isStarNormal B).mpr hsc_ne
  exact ⟨B, hnot_norm, lt_of_le_of_ne (normalityDepartureSq_nonneg B) fun h0 ↦
    hnot_norm ((normalityDepartureSq_eq_zero_iff_isStarNormal B).mp h0.symm), hsc_ne⟩

end HenriciEberlein

end Matrix
