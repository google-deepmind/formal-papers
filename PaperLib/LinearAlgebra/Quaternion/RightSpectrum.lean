module

public import PaperLib.LinearAlgebra.Quaternion.MatrixNorms

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quaternionic Right Spectrum, Similarity Orbits, and Gershgorin Bounds

Over Hamilton's division ring $\mathbb{H}$ of real quaternions, left and right eigenvalues diverge
sharply: left eigenvalues fail to be similarity invariant, whereas the **right spectrum**
$\sigma_{\mathrm{R}}(A) = \{\lambda \in \mathbb{H} \mid \exists v \neq 0,\; A v = v \lambda\}$
is invariant under general quaternionic matrix similarity $P A P^{-1}$ and closed under quaternion
conjugacy $u^{-1} \lambda u$. Every quaternion similarity orbit is a $2$-sphere determined by
$(\mathrm{Re}(q), |q|^2)$ and admits a unique upper-half-plane complex representative
$\lambda_{\mathrm{std}}(q) \in \mathbb{C}$ with $\mathrm{Im}(\lambda_{\mathrm{std}}(q)) \ge 0$.

Via the column coordinate equivalence
$\Phi_n : \mathbb{H}^n \xrightarrow{\sim} \mathbb{C}^{n \sqcup n}$ and the complex adjoint
embedding $\chi_n : M_n(\mathbb{H}) \hookrightarrow M_{n \sqcup n}(\mathbb{C})$, embedded complex
right eigenvalues of $A$ coincide with the complex eigenvalues of $\chi_n(A)$ (equivalently, roots
of $\chi_n(A).\mathrm{charpoly}$), establishing the **Brenner--Lee existence theorem** that every
nonempty square quaternionic matrix admits an upper-half-plane complex right eigenvalue. Defining
the **quaternionic right spectral radius**
$\rho_{\mathrm{R}}(A) = \sup_{\mu \in \sigma_{\mathrm{R}}(A)} \|\mu\|$ yields
$\rho_{\mathrm{R}}(A) \le \|A\|_2$ together with similarity, reindexing, and conjugate-transpose
invariance. Complementarily, over any normed division ring $D$, **Gershgorin's row and column disk
bounds** localize left eigenvalues via deleted row and column sums, while $2 \times 2$ block norm
matrices yield explicit quadratic upper bounds for
$\|\mathrm{fromBlocks}(A_{11}, A_{12}, A_{21}, A_{22})\|_2$ and
$\rho_{\mathrm{R}}(\mathrm{fromBlocks}(A_{11}, A_{12}, A_{21}, A_{22}))$.

## Main declarations

* `Quaternion.IsQuatSimilar`, `Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq`,
  `Quaternion.stdUpperHalfRep`, `Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep`,
  `Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar`: quaternion conjugacy equivalence relation and
  canonical upper-half-plane complex representative.
* `Matrix.IsLeftEigenpair`, `Matrix.IsRightEigenpair`, `Matrix.leftEigenvalues`,
  `Matrix.rightEigenvalues`, `Matrix.IsRightEigenpair.smul_right`: left and right eigenpairs and
  spectra over arbitrary rings and division rings.
* `Matrix.mem_leftEigenvalues_conj_of_map`, `Matrix.leftEigenvalues_conj_real`,
  `Matrix.leftEigenvalues_inv_conj_real`, `Matrix.rightEigenvalues_conj_of_mul_eq_one`,
  `Matrix.rightEigenvalues_conj`, `Matrix.rightEigenvalues_reindex`,
  `Matrix.rightEigenvalues_conjTranspose`, `Matrix.exists_leftEigenvalues_conj_ne`: similarity,
  reindexing, and conjugate-transpose invariance of right eigenvalues, real-matrix similarity
  invariance of left eigenvalues, and a $2 \times 2$ non-invariance witness for left eigenvalues.
* `Matrix.isRightEigenpair_coeComplex_iff_quatToComplex`,
  `Matrix.mem_rightEigenvalues_coeComplex_iff_hasEigenvalue_quatToComplex`,
  `Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly`,
  `Matrix.exists_coeComplex_mem_rightEigenvalues`, `Matrix.nonempty_rightEigenvalues`:
  Lee's complex-adjoint eigenvalue correspondence and the Brenner--Lee existence theorem.
* `Matrix.quatRightSpectralRadius`, `Matrix.norm_le_quatSpectralNorm_of_mem_rightEigenvalues`,
  `Matrix.quatRightSpectralRadius_le_quatSpectralNorm`,
  `Matrix.quatRightSpectralRadius_conj_of_mul_eq_one`, `Matrix.quatRightSpectralRadius_conj_real`,
  `Matrix.quatRightSpectralRadius_conjTranspose`, `Matrix.quatRightSpectralRadius_reindex`:
  quaternionic right spectral radius and invariance properties.
* `Matrix.deletedRowSum`, `Matrix.deletedColSum`, `Matrix.absRowSum`, `Matrix.absColSum`,
  `Matrix.mem_leftEigenvalues_rowGershgorin`, `Matrix.mem_leftEigenvalues_colGershgorin`:
  row and column Gershgorin disk theorems for left eigenvalues over any `NormedDivisionRing`.
* `Matrix.blockTwoByTwo`, `Matrix.nonnegTwoByTwoSpectralRadius`,
  `Matrix.quatRightSpectralRadius_blockTwoByTwo_of_nonneg`,
  `Matrix.quatSpectralNorm_fromBlocks_le`, `Matrix.quatRightSpectralRadius_fromBlocks_le`,
  `Matrix.quatRightSpectralRadius_fromBlocks_le_blockTwoByTwo`: $2 \times 2$ nonnegative matrix
  spectral radius and block matrix spectral-norm and right-spectral-radius bounds.

## References

* Ovaisa Jan, Idrees Qasim, Nusrat Ahmed Dar, *Bounds for the Zeros of Quaternionic Polynomials
  via Matrix Methods*, arXiv:2604.11222 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix

namespace Quaternion

/-! ### Quaternion similarity and upper-half-plane complex representatives -/

/-- Two real quaternions $p, q \in \mathbb{H}$ are similar if $q = u^{-1} p u$ for some nonzero
quaternion $u \in \mathbb{H}^\times$. -/
def IsQuatSimilar (p q : ℍ[ℝ]) : Prop := ∃ u : ℍ[ℝ], u ≠ 0 ∧ q = u⁻¹ * p * u

/-- Defining formula for `Quaternion.IsQuatSimilar`. -/
theorem isQuatSimilar_def (p q : ℍ[ℝ]) :
    IsQuatSimilar p q = (∃ u : ℍ[ℝ], u ≠ 0 ∧ q = u⁻¹ * p * u) := (rfl)

/-- Equivalence characterization of `Quaternion.IsQuatSimilar`. -/
theorem isQuatSimilar_iff (p q : ℍ[ℝ]) :
    IsQuatSimilar p q ↔ ∃ u : ℍ[ℝ], u ≠ 0 ∧ q = u⁻¹ * p * u := Iff.rfl

/-- Quaternion similarity is reflexive. -/
@[refl]
theorem IsQuatSimilar.refl (q : ℍ[ℝ]) : IsQuatSimilar q q := ⟨1, one_ne_zero, by simp⟩

/-- Quaternion similarity is symmetric. -/
@[symm]
theorem IsQuatSimilar.symm {p q : ℍ[ℝ]} (h : IsQuatSimilar p q) : IsQuatSimilar q p := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
  calc
    p = (u * u⁻¹) * p * (u * u⁻¹) := by simp [hu]
    _ = (u⁻¹)⁻¹ * (u⁻¹ * p * u) * u⁻¹ := by simp only [inv_inv, mul_assoc]

/-- Quaternion similarity is transitive. -/
@[trans]
theorem IsQuatSimilar.trans {p q r : ℍ[ℝ]} (hpq : IsQuatSimilar p q)
    (hqr : IsQuatSimilar q r) : IsQuatSimilar p r := by
  obtain ⟨u, hu, rfl⟩ := hpq
  obtain ⟨v, hv, rfl⟩ := hqr
  exact ⟨u * v, mul_ne_zero hu hv, by simp [mul_inv_rev, mul_assoc]⟩

/-- `Quaternion.IsQuatSimilar` is an equivalence relation on `ℍ[ℝ]`. -/
theorem isQuatSimilar_equivalence : Equivalence IsQuatSimilar :=
  ⟨IsQuatSimilar.refl, IsQuatSimilar.symm, IsQuatSimilar.trans⟩

/-- The canonical upper-half-plane complex representative
$\lambda_{\mathrm{std}}(q) = \mathrm{Re}(q) + \sqrt{b^2 + c^2 + d^2}\,i \in \mathbb{C}$ of a real
quaternion $q = a + b\mathbf{i} + c\mathbf{j} + d\mathbf{k}$. -/
noncomputable def stdUpperHalfRep (q : ℍ[ℝ]) : ℂ :=
  ⟨q.re, Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)⟩

/-- Defining formula for `Quaternion.stdUpperHalfRep`. -/
theorem stdUpperHalfRep_def (q : ℍ[ℝ]) :
    stdUpperHalfRep q = ⟨q.re, Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)⟩ := (rfl)

/-- The real part of `stdUpperHalfRep q` equals `q.re`. -/
@[simp]
theorem re_stdUpperHalfRep (q : ℍ[ℝ]) : (stdUpperHalfRep q).re = q.re := (rfl)

/-- The imaginary part of `stdUpperHalfRep q` equals
$\sqrt{q.\mathrm{im}_I^2 + q.\mathrm{im}_J^2 + q.\mathrm{im}_K^2}$. -/
theorem im_stdUpperHalfRep (q : ℍ[ℝ]) :
    (stdUpperHalfRep q).im = Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := (rfl)

/-- The imaginary part of `stdUpperHalfRep q` is nonnegative. -/
theorem im_stdUpperHalfRep_nonneg (q : ℍ[ℝ]) : 0 ≤ (stdUpperHalfRep q).im :=
  Real.sqrt_nonneg _

/-- The complex norm of `stdUpperHalfRep q` equals the quaternionic norm `‖q‖`. -/
theorem norm_stdUpperHalfRep (q : ℍ[ℝ]) : ‖stdUpperHalfRep q‖ = ‖q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_stdUpperHalfRep, im_stdUpperHalfRep,
    Real.mul_self_sqrt (by positivity)]
  conv_rhs => rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  ring

private theorem re_conj_eq_re {u p : ℍ[ℝ]} (hu : u ≠ 0) : (u⁻¹ * p * u).re = p.re := by
  have hcomm : ∀ x y : ℍ[ℝ], (x * y).re = (y * x).re := fun x y ↦ by
    simp only [QuaternionAlgebra.re_mul]; ring
  rw [mul_assoc, hcomm, mul_assoc p u u⁻¹, mul_inv_cancel₀ hu, mul_one]

/-- Every real quaternion `q` is similar to its embedded upper-half-plane complex representative
`(stdUpperHalfRep q : ℍ[ℝ])`. -/
theorem isQuatSimilar_coeComplex_stdUpperHalfRep (q : ℍ[ℝ]) :
    IsQuatSimilar q (stdUpperHalfRep q : ℍ[ℝ]) := by
  let r : ℝ := Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)
  let s : ℍ[ℝ] := ⟨0, r, 0, 0⟩
  have hr2 : r ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : q.im * q.im = s * s := by ext <;> simp [s] <;> linarith
  have hconj : ∃ u : ℍ[ℝ], u ≠ 0 ∧ u * s = q.im * u := by
    by_cases hneg : q.im = -s
    · refine ⟨⟨0, 0, 1, 0⟩, fun h0 ↦ ?_, by rw [hneg]; ext <;> simp [s]⟩
      have hj := congrArg QuaternionAlgebra.imJ h0; norm_num at hj
    · refine ⟨q.im + s, fun h0 ↦ hneg (eq_neg_of_add_eq_zero_left h0), ?_⟩
      rw [add_mul, ← hsq, ← mul_add, add_comm]
  obtain ⟨u, hu, hus⟩ := hconj
  refine ⟨u, hu, ?_⟩
  have hrep : (stdUpperHalfRep q : ℍ[ℝ]) = (q.re : ℍ[ℝ]) + s := by
    ext <;> simp [stdUpperHalfRep_def, s, r]
  have hus' : s = u⁻¹ * q.im * u := by
    rw [mul_assoc, ← hus, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  calc
    (stdUpperHalfRep q : ℍ[ℝ]) = (q.re : ℍ[ℝ]) + u⁻¹ * q.im * u := by rw [hrep, hus']
    _ = u⁻¹ * (q.re : ℍ[ℝ]) * u + u⁻¹ * q.im * u := by
      rw [← Quaternion.coe_commutes, mul_assoc (q.re : ℍ[ℝ]) u⁻¹ u, inv_mul_cancel₀ hu, mul_one]
    _ = u⁻¹ * q * u := by rw [← add_mul, ← mul_add, Quaternion.re_add_im]

/-- Two real quaternions are similar if and only if they have the same real part and the same
reduced norm squared. -/
theorem isQuatSimilar_iff_re_eq_and_normSq_eq (p q : ℍ[ℝ]) :
    IsQuatSimilar p q ↔ p.re = q.re ∧ Quaternion.normSq p = Quaternion.normSq q := by
  refine ⟨fun ⟨u, hu, hq⟩ ↦ ?_, fun ⟨hre, hns⟩ ↦ ?_⟩
  · subst hq
    have hnu : Quaternion.normSq u ≠ 0 := mt Quaternion.normSq_eq_zero.mp hu
    refine ⟨(re_conj_eq_re hu).symm, ?_⟩
    simp only [map_mul, map_inv₀]; field_simp [hnu]
  · have hstd : stdUpperHalfRep p = stdUpperHalfRep q := by
      apply Complex.ext
      · simp [hre]
      · simp only [im_stdUpperHalfRep]; congr 1
        have hp : Quaternion.normSq p = p.re ^ 2 + (p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) := by
          rw [Quaternion.normSq_def']; ring
        have hq : Quaternion.normSq q = q.re ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
          rw [Quaternion.normSq_def']; ring
        rw [hre] at hp; linarith
    exact (isQuatSimilar_coeComplex_stdUpperHalfRep p).trans
      (by simpa [hstd] using (isQuatSimilar_coeComplex_stdUpperHalfRep q).symm)

/-- Uniqueness of the upper-half-plane complex representative in a quaternion similarity class:
any `z : ℂ` with `0 ≤ z.im` satisfying `IsQuatSimilar (z : ℍ[ℝ]) q` equals `stdUpperHalfRep q`. -/
theorem eq_stdUpperHalfRep_of_isQuatSimilar {q : ℍ[ℝ]} {z : ℂ} (hz : 0 ≤ z.im)
    (h : IsQuatSimilar (z : ℍ[ℝ]) q) : z = stdUpperHalfRep q := by
  obtain ⟨hre, hns⟩ := (isQuatSimilar_iff_re_eq_and_normSq_eq (z : ℍ[ℝ]) q).mp h
  have hre' : z.re = q.re := by simpa using hre
  have hnsz : Quaternion.normSq (z : ℍ[ℝ]) = z.re ^ 2 + z.im ^ 2 := by
    rw [Quaternion.normSq_def']; simp [sq]
  have hnsq : Quaternion.normSq q = q.re ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
    rw [Quaternion.normSq_def']; ring
  have him2 : z.im ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [hnsz, hnsq, hre'] at hns; linarith
  exact Complex.ext hre' (by rw [im_stdUpperHalfRep, ← him2, Real.sqrt_sq hz])

end Quaternion

namespace Matrix

/-! ### Left and right eigenpairs and similarity invariance -/

section Eigenpairs

variable {n R : Type*} [Fintype n] [Ring R]

/-- Left eigenpair predicate over a ring `R`: `x ≠ 0` and `B *ᵥ x = μ • x`. -/
def IsLeftEigenpair (B : Matrix n n R) (x : n → R) (μ : R) : Prop := x ≠ 0 ∧ B *ᵥ x = μ • x

/-- Defining formula for `Matrix.IsLeftEigenpair`. -/
theorem isLeftEigenpair_def (B : Matrix n n R) (x : n → R) (μ : R) :
    IsLeftEigenpair B x μ = (x ≠ 0 ∧ B *ᵥ x = μ • x) := (rfl)

@[simp, grind =]
theorem isLeftEigenpair_iff (B : Matrix n n R) (x : n → R) (μ : R) :
    IsLeftEigenpair B x μ ↔ x ≠ 0 ∧ B *ᵥ x = μ • x := Iff.rfl

/-- Right eigenpair predicate over a ring `R`: `x ≠ 0` and `(B *ᵥ x) i = x i * μ` for all `i`. -/
def IsRightEigenpair (B : Matrix n n R) (x : n → R) (μ : R) : Prop :=
  x ≠ 0 ∧ B *ᵥ x = fun i ↦ x i * μ

/-- Defining formula for `Matrix.IsRightEigenpair`. -/
theorem isRightEigenpair_def (B : Matrix n n R) (x : n → R) (μ : R) :
    IsRightEigenpair B x μ = (x ≠ 0 ∧ B *ᵥ x = fun i ↦ x i * μ) := (rfl)

@[simp, grind =]
theorem isRightEigenpair_iff (B : Matrix n n R) (x : n → R) (μ : R) :
    IsRightEigenpair B x μ ↔ x ≠ 0 ∧ B *ᵥ x = fun i ↦ x i * μ := Iff.rfl

/-- The set of left eigenvalues of a square matrix `B : Matrix n n R`. -/
def leftEigenvalues (B : Matrix n n R) : Set R := { μ | ∃ x : n → R, IsLeftEigenpair B x μ }

/-- Defining formula for `Matrix.leftEigenvalues`. -/
theorem leftEigenvalues_def (B : Matrix n n R) :
    leftEigenvalues B = { μ | ∃ x : n → R, IsLeftEigenpair B x μ } := (rfl)

@[simp, grind =]
theorem mem_leftEigenvalues_iff (B : Matrix n n R) (μ : R) :
    μ ∈ B.leftEigenvalues ↔ ∃ x : n → R, IsLeftEigenpair B x μ := Iff.rfl

/-- The set of right eigenvalues (right spectrum) of a square matrix `B : Matrix n n R`. -/
def rightEigenvalues (B : Matrix n n R) : Set R := { μ | ∃ x : n → R, IsRightEigenpair B x μ }

/-- Defining formula for `Matrix.rightEigenvalues`. -/
theorem rightEigenvalues_def (B : Matrix n n R) :
    rightEigenvalues B = { μ | ∃ x : n → R, IsRightEigenpair B x μ } := (rfl)

@[simp, grind =]
theorem mem_rightEigenvalues_iff (B : Matrix n n R) (μ : R) :
    μ ∈ B.rightEigenvalues ↔ ∃ x : n → R, IsRightEigenpair B x μ := Iff.rfl

end Eigenpairs

/-- Right-scaling a right eigenpair `(x, μ)` by a nonzero scalar `u` in a division ring produces
a right eigenpair `(fun i ↦ x i * u, u⁻¹ * μ * u)`. -/
theorem IsRightEigenpair.smul_right {n D : Type*} [Fintype n] [DivisionRing D]
    {B : Matrix n n D} {x : n → D} {μ u : D}
    (hx : IsRightEigenpair B x μ) (hu : u ≠ 0) :
    IsRightEigenpair B (fun i ↦ x i * u) (u⁻¹ * μ * u) := by
  rw [isRightEigenpair_iff] at hx ⊢
  obtain ⟨hx0, hBx⟩ := hx
  refine ⟨fun h0 ↦ hx0 (funext fun i ↦ mul_right_cancel₀ hu (by simpa using congr_fun h0 i)),
    funext fun i ↦ ?_⟩
  have hi := congr_fun hBx i
  simp only [Matrix.mulVec, dotProduct] at hi ⊢
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hi]
  simp only [mul_assoc]
  rw [← mul_assoc u u⁻¹, mul_inv_cancel₀ hu, one_mul]

private theorem mulVec_map_algebraMap_smul {n S R : Type*} [Fintype n] [CommSemiring S]
    [Ring R] [Algebra S R] (M : Matrix n n S) (μ : R) (x : n → R) :
    M.map (algebraMap S R) *ᵥ (μ • x) = μ • (M.map (algebraMap S R) *ᵥ x) := by
  funext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Algebra.commutes, mul_assoc]

private theorem mulVec_eq_zero_imp {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {P Q : Matrix n n R} (hQP : Q * P = 1) {x : n → R} (h0 : P *ᵥ x = 0) : x = 0 := by
  calc
    x = (1 : Matrix n n R) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (Q * P) *ᵥ x := by rw [hQP]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

/-- Left eigenvalues are invariant under similarity by invertible matrices with entries in a
commutative `S`-algebra base `S`. -/
theorem mem_leftEigenvalues_conj_of_map {n S R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring S] [Ring R] [Algebra S R] (B : Matrix n n R)
    {W WInv : Matrix n n S} (hR : W * WInv = 1) (hL : WInv * W = 1) :
    leftEigenvalues (W.map (algebraMap S R) * B * WInv.map (algebraMap S R)) =
      leftEigenvalues B := by
  have hsub : ∀ (M : Matrix n n R) (U V : Matrix n n S), U * V = 1 → V * U = 1 →
      leftEigenvalues M ⊆
        leftEigenvalues (U.map (algebraMap S R) * M * V.map (algebraMap S R)) := by
    intro M U V _ hVU μ hμ
    simp only [mem_leftEigenvalues_iff, isLeftEigenpair_iff] at hμ ⊢
    obtain ⟨x, hx0, hx⟩ := hμ
    have hVUm : V.map (algebraMap S R) * U.map (algebraMap S R) = 1 := by
      rw [← (algebraMap S R).mapMatrix_apply, ← (algebraMap S R).mapMatrix_apply, ← map_mul, hVU,
        map_one]
    refine ⟨U.map (algebraMap S R) *ᵥ x, fun h0 ↦ hx0 (mulVec_eq_zero_imp hVUm h0), ?_⟩
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hVUm, Matrix.mul_one, ← Matrix.mulVec_mulVec, hx, mulVec_map_algebraMap_smul]
  refine Set.Subset.antisymm ?_ (hsub B W WInv hR hL)
  have hback := hsub (W.map (algebraMap S R) * B * WInv.map (algebraMap S R)) WInv W hL hR
  have hL' : WInv.map (algebraMap S R) * W.map (algebraMap S R) = 1 := by
    rw [← (algebraMap S R).mapMatrix_apply, ← (algebraMap S R).mapMatrix_apply, ← map_mul, hL,
      map_one]
  have heq : WInv.map (algebraMap S R) * (W.map (algebraMap S R) * B * WInv.map (algebraMap S R)) *
      W.map (algebraMap S R) = B := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (WInv.map _) (W.map _), hL', Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hback

/-- Left eigenvalues of a quaternionic matrix are invariant under similarity by an invertible real
matrix `W`. -/
theorem leftEigenvalues_conj_real {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℍ[ℝ]) {W : Matrix n n ℝ} (hW : IsUnit W) :
    leftEigenvalues (W.map ((↑) : ℝ → ℍ[ℝ]) * B * W⁻¹.map ((↑) : ℝ → ℍ[ℝ])) =
      leftEigenvalues B :=
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  mem_leftEigenvalues_conj_of_map B (Matrix.mul_nonsing_inv W hdet) (Matrix.nonsing_inv_mul W hdet)

/-- Left eigenvalues of a quaternionic matrix are invariant under inverse-conjugation
`W⁻¹ * B * W` by an invertible real matrix `W`. -/
theorem leftEigenvalues_inv_conj_real {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℍ[ℝ]) {W : Matrix n n ℝ} (hW : IsUnit W) :
    leftEigenvalues (W⁻¹.map ((↑) : ℝ → ℍ[ℝ]) * B * W.map ((↑) : ℝ → ℍ[ℝ])) =
      leftEigenvalues B :=
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  mem_leftEigenvalues_conj_of_map B (Matrix.nonsing_inv_mul W hdet) (Matrix.mul_nonsing_inv W hdet)

private theorem mulVec_mul_const {m n R : Type*} [Fintype n] [Semiring R]
    (P : Matrix m n R) (x : n → R) (μ : R) :
    P *ᵥ (fun j ↦ x j * μ) = fun i ↦ (P *ᵥ x) i * μ := by
  funext i; simp only [Matrix.mulVec, dotProduct, ← mul_assoc, Finset.sum_mul]

/-- Right eigenvalues over an arbitrary ring are invariant under matrix similarity `P * B * Q`
whenever `P * Q = 1` and `Q * P = 1`. -/
theorem rightEigenvalues_conj_of_mul_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (B : Matrix n n R) {P Q : Matrix n n R} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    rightEigenvalues (P * B * Q) = rightEigenvalues B := by
  have hsub : ∀ (M P' Q' : Matrix n n R), P' * Q' = 1 → Q' * P' = 1 →
      rightEigenvalues M ⊆ rightEigenvalues (P' * M * Q') := by
    intro M P' Q' _ h2 μ hμ
    simp only [mem_rightEigenvalues_iff, isRightEigenpair_iff] at hμ ⊢
    obtain ⟨x, hx0, hx⟩ := hμ
    refine ⟨P' *ᵥ x, fun h0 ↦ hx0 (mulVec_eq_zero_imp h2 h0), ?_⟩
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [h2, Matrix.mul_one, ← Matrix.mulVec_mulVec, hx, mulVec_mul_const]
  refine Set.Subset.antisymm ?_ (hsub B P Q hPQ hQP)
  have hback := hsub (P * B * Q) Q P hQP hPQ
  have heq : Q * (P * B * Q) * P = B := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hback

/-- Right eigenvalues over an arbitrary ring are invariant under matrix similarity by any
invertible matrix `P` (`IsUnit P`). -/
theorem rightEigenvalues_conj {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (B : Matrix n n R) {P : Matrix n n R} (hP : IsUnit P) :
    rightEigenvalues (P * B * (↑hP.unit⁻¹ : Matrix n n R)) = rightEigenvalues B :=
  rightEigenvalues_conj_of_mul_eq_one B (by simp) (by simp)

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` preserves `rightEigenvalues`. -/
theorem rightEigenvalues_reindex {m n R : Type*} [Fintype m] [Fintype n] [Ring R]
    (e : m ≃ n) (B : Matrix m m R) :
    (Matrix.reindex e e B).rightEigenvalues = B.rightEigenvalues := by
  have hmv : ∀ y : n → R, Matrix.reindex e e B *ᵥ y = (B *ᵥ (y ∘ e)) ∘ e.symm := fun y ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e.symm (fun j ↦ B (e.symm i) (e.symm j) * y j)
      (fun k ↦ B (e.symm i) k * y (e k)) fun j ↦ by simp
  ext μ
  simp only [mem_rightEigenvalues_iff, isRightEigenpair_iff]
  refine ⟨fun ⟨y, hy0, hy⟩ ↦ ⟨y ∘ e, fun h0 ↦ hy0 (funext fun i ↦ by
      simpa using congr_fun h0 (e.symm i)), funext fun k ↦ by
      have hk := congr_fun hy (e k); rw [hmv] at hk; simpa using hk⟩,
    fun ⟨x, hx0, hx⟩ ↦ ⟨x ∘ e.symm, fun h0 ↦ hx0 (funext fun k ↦ by
      simpa using congr_fun h0 (e k)), by
      rw [hmv]; funext i
      have hcomp : (x ∘ e.symm) ∘ e = x := funext fun k ↦ by simp
      simpa [hcomp] using congr_fun hx (e.symm i)⟩⟩

/-- Explicit witness that left eigenvalues over `ℍ[ℝ]` fail to be similarity invariant, while right
eigenvalues remain invariant: `A = diag(i, i)` and `P = diag(j, j)` give `i ∈ A.leftEigenvalues`,
`-i ∈ (P * A * P⁻¹).leftEigenvalues`, `i ∉ (P * A * P⁻¹).leftEigenvalues`, and
`(P * A * P⁻¹).rightEigenvalues = A.rightEigenvalues`. -/
theorem exists_leftEigenvalues_conj_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (P : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ),
      let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
      let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
      A = Matrix.diagonal (fun _ : Fin 2 ↦ i) ∧
      (P : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = Matrix.diagonal (fun _ : Fin 2 ↦ j) ∧
      i ∈ A.leftEigenvalues ∧
      (-i) ∈ ((P : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * A *
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℍ[ℝ])).leftEigenvalues ∧
      i ∉ ((P : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * A *
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℍ[ℝ])).leftEigenvalues ∧
      ((P : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * A *
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℍ[ℝ])).rightEigenvalues = A.rightEigenvalues := by
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal fun _ ↦ i
  let Pm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal fun _ ↦ j
  let Qm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal fun _ ↦ -j
  have hj1 : j * (-j) = 1 := by ext <;> simp [j]
  have hj2 : (-j) * j = 1 := by ext <;> simp [j]
  have hPQ : Pm * Qm = 1 := by rw [Matrix.diagonal_mul_diagonal]; simp [hj1]
  have hQP : Qm * Pm = 1 := by rw [Matrix.diagonal_mul_diagonal]; simp [hj2]
  let P : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ := ⟨Pm, Qm, hPQ, hQP⟩
  have hconj : Pm * A * Qm = Matrix.diagonal fun _ ↦ -i := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ ↦ by ext <;> simp [i, j])
  have h1ne0 : (fun _ : Fin 2 ↦ (1 : ℍ[ℝ])) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun h0 0; norm_num at h00
  refine ⟨A, P, rfl, rfl, ⟨fun _ ↦ 1, h1ne0, funext fun _ ↦ by simp [A, i]⟩, ?_, ?_, ?_⟩
  · change ∃ x, IsLeftEigenpair (Pm * A * Qm) x (-i)
    rw [hconj]; exact ⟨fun _ ↦ 1, h1ne0, funext fun _ ↦ by simp⟩
  · change ¬ ∃ x, IsLeftEigenpair (Pm * A * Qm) x i
    rw [hconj]; rintro ⟨x, hx0, hx⟩
    have hne : ∃ r : Fin 2, x r ≠ 0 := by by_contra h; push Not at h; exact hx0 (funext h)
    obtain ⟨r, hr⟩ := hne
    have hrow := congr_fun hx r
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
    have him := congrArg QuaternionAlgebra.imI (mul_right_cancel₀ hr hrow)
    simp [i] at him; norm_num at him
  · exact rightEigenvalues_conj_of_mul_eq_one A hPQ hQP

/-! ### Lee's complex-adjoint correspondence and Brenner–Lee existence -/

/-- **Lee's eigenpair correspondence**: `(x, (μ : ℍ[ℝ]))` is a right eigenpair of `A` if and only
if `Quaternion.vecToComplex n x` is a complex eigenvector of `A.quatToComplex` with eigenvalue
`μ : ℂ`. -/
theorem isRightEigenpair_coeComplex_iff_quatToComplex {n : Type*} [Fintype n]
    (A : Matrix n n ℍ[ℝ]) (x : n → ℍ[ℝ]) (μ : ℂ) :
    IsRightEigenpair A x (μ : ℍ[ℝ]) ↔
      Quaternion.vecToComplex n x ≠ 0 ∧
        A.quatToComplex *ᵥ Quaternion.vecToComplex n x = μ • Quaternion.vecToComplex n x := by
  rw [isRightEigenpair_iff]
  refine and_congr (map_ne_zero_iff (Quaternion.vecToComplex n)
    (Quaternion.vecToComplex n).injective).symm ?_
  have hof : (fun i ↦ x i * (μ : ℍ[ℝ])) = fun i ↦ x i * Quaternion.ofComplex μ := rfl
  constructor
  · intro h
    have h' := congrArg (Quaternion.vecToComplex n) h
    rwa [vecToComplex_mulVec, hof, Quaternion.vecToComplex_mul_ofComplex] at h'
  · intro h
    apply (Quaternion.vecToComplex n).injective
    rwa [vecToComplex_mulVec, hof, Quaternion.vecToComplex_mul_ofComplex]

/-- An embedded complex scalar `(μ : ℍ[ℝ])` is a right eigenvalue of `A` if and only if `μ` is a
complex eigenvalue of `Matrix.toLin' A.quatToComplex`. -/
theorem mem_rightEigenvalues_coeComplex_iff_hasEigenvalue_quatToComplex
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (μ : ℂ) :
    ((μ : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues ↔
      Module.End.HasEigenvalue (Matrix.toLin' A.quatToComplex) μ := by
  rw [mem_rightEigenvalues_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨hw0, hw⟩ := (isRightEigenpair_coeComplex_iff_quatToComplex A x μ).mp hx
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hw0⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact hw
  · obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    refine ⟨(Quaternion.vecToComplex n).symm w, ?_⟩
    rw [isRightEigenpair_coeComplex_iff_quatToComplex]
    simpa [Matrix.mulVecLin_apply] using ⟨hw.2, hw.apply_eq_smul⟩

/-- An embedded complex scalar `(μ : ℍ[ℝ])` is a right eigenvalue of `A` if and only if `μ` is a
root of the characteristic polynomial `A.quatToComplex.charpoly`. -/
theorem mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (μ : ℂ) :
    ((μ : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues ↔ A.quatToComplex.charpoly.IsRoot μ := by
  rw [mem_rightEigenvalues_coeComplex_iff_hasEigenvalue_quatToComplex,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]

/-- Similar quaternions share membership in `A.rightEigenvalues`. -/
theorem mem_rightEigenvalues_iff_of_isQuatSimilar {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ])
    {p q : ℍ[ℝ]} (hpq : Quaternion.IsQuatSimilar p q) :
    p ∈ A.rightEigenvalues ↔ q ∈ A.rightEigenvalues := by
  have hsub : ∀ {a b : ℍ[ℝ]}, Quaternion.IsQuatSimilar a b →
      a ∈ A.rightEigenvalues → b ∈ A.rightEigenvalues := by
    rintro a b ⟨u, hu, rfl⟩ ⟨x, hx⟩
    exact ⟨fun i ↦ x i * u, hx.smul_right hu⟩
  exact ⟨hsub hpq, hsub hpq.symm⟩

/-- Complex conjugation preserves membership of embedded complex scalars in `A.rightEigenvalues`. -/
theorem coeComplex_star_mem_rightEigenvalues_iff {n : Type*} [Fintype n]
    (A : Matrix n n ℍ[ℝ]) (μ : ℂ) :
    ((star μ : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues ↔ ((μ : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues := by
  refine mem_rightEigenvalues_iff_of_isQuatSimilar A ?_
  rw [Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq]
  simp [Quaternion.normSq_def', sq]

/-- **Brenner--Lee existence theorem**: every square quaternionic matrix `A` on a nonempty finite
index type admits a right eigenvalue of the form `(μ : ℍ[ℝ])` with `μ : ℂ` and `0 ≤ μ.im`. -/
theorem exists_coeComplex_mem_rightEigenvalues {n : Type*} [Fintype n] [Nonempty n]
    (A : Matrix n n ℍ[ℝ]) :
    ∃ μ : ℂ, 0 ≤ μ.im ∧ ((μ : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues := by
  classical
  have hdeg : A.quatToComplex.charpoly.degree ≠ 0 := by
    intro h0
    have hnd : A.quatToComplex.charpoly.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum] at hnd
    have hpos : 0 < Fintype.card n := Fintype.card_pos
    omega
  obtain ⟨μ, hroot⟩ := IsAlgClosed.exists_root A.quatToComplex.charpoly hdeg
  have hmem : ((μ : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues :=
    (mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly A μ).mpr hroot
  by_cases him : 0 ≤ μ.im
  · exact ⟨μ, him, hmem⟩
  · exact ⟨star μ, by simp; linarith, (coeComplex_star_mem_rightEigenvalues_iff A μ).mpr hmem⟩

/-- Every square quaternionic matrix on a nonempty finite index type has a nonempty right
spectrum. -/
theorem nonempty_rightEigenvalues {n : Type*} [Fintype n] [Nonempty n]
    (A : Matrix n n ℍ[ℝ]) : A.rightEigenvalues.Nonempty :=
  let ⟨μ, _, hμ⟩ := exists_coeComplex_mem_rightEigenvalues A
  ⟨(μ : ℍ[ℝ]), hμ⟩

/-- Conjugate transposition preserves the right spectrum of a quaternionic matrix:
`Bᴴ.rightEigenvalues = B.rightEigenvalues`. -/
theorem rightEigenvalues_conjTranspose {n : Type*} [Fintype n] (B : Matrix n n ℍ[ℝ]) :
    Bᴴ.rightEigenvalues = B.rightEigenvalues := by
  classical
  ext μ
  let z : ℂ := Quaternion.stdUpperHalfRep μ
  have hsim : Quaternion.IsQuatSimilar μ (z : ℍ[ℝ]) :=
    Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep μ
  rw [mem_rightEigenvalues_iff_of_isQuatSimilar Bᴴ hsim,
    mem_rightEigenvalues_iff_of_isQuatSimilar B hsim,
    mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly]
  have hchar : Bᴴ.quatToComplex.charpoly = B.quatToComplex.charpoly.map (starRingEnd ℂ) := by
    have hconj : Bᴴ.quatToComplex = (B.quatToComplex.map (starRingEnd ℂ))ᵀ := by
      rw [quatToComplex_conjTranspose]
      ext i j
      rfl
    rw [hconj, Matrix.charpoly_transpose, Matrix.charpoly_map]
  have hroot : (B.quatToComplex.charpoly.map (starRingEnd ℂ)).IsRoot z ↔
      B.quatToComplex.charpoly.IsRoot (star z) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.IsRoot.def]
    have hev : B.quatToComplex.charpoly.eval₂ (starRingEnd ℂ) z =
        star (B.quatToComplex.charpoly.eval (star z)) := by
      have h := (B.quatToComplex.charpoly.hom_eval₂ (RingHom.id ℂ) (starRingEnd ℂ) (star z)).symm
      simpa [RingHom.id_comp, Polynomial.eval₂_id] using h
    rw [hev, star_eq_zero]
  rw [hchar, hroot, ← mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly,
    coeComplex_star_mem_rightEigenvalues_iff]

/-! ### Quaternionic right spectral radius -/

section RightSpectralRadius

variable {n : Type*} [Fintype n]

/-- Quaternionic right spectral radius
$\rho_{\mathrm{R}}(A) = \sup \{\|\mu\| \mid \mu \in \sigma_{\mathrm{R}}(A)\}$. -/
noncomputable def quatRightSpectralRadius (A : Matrix n n ℍ[ℝ]) : ℝ :=
  sSup ((fun μ : ℍ[ℝ] ↦ ‖μ‖) '' A.rightEigenvalues)

/-- Defining formula for `Matrix.quatRightSpectralRadius`. -/
theorem quatRightSpectralRadius_def (A : Matrix n n ℍ[ℝ]) :
    quatRightSpectralRadius A = sSup ((fun μ : ℍ[ℝ] ↦ ‖μ‖) '' A.rightEigenvalues) := (rfl)

private theorem norm_toLp_mul_const_right {k : Type*} [Fintype k] (y : k → ℍ[ℝ]) (μ : ℍ[ℝ]) :
    ‖WithLp.toLp 2 (fun i ↦ y i * μ)‖ = ‖μ‖ * ‖WithLp.toLp 2 y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_pow, mul_comm]

/-- Every right eigenvalue of `A` is bounded in norm by the quaternionic spectral norm
`A.quatSpectralNorm`. -/
theorem norm_le_quatSpectralNorm_of_mem_rightEigenvalues (A : Matrix n n ℍ[ℝ])
    {μ : ℍ[ℝ]} (hμ : μ ∈ A.rightEigenvalues) : ‖μ‖ ≤ A.quatSpectralNorm := by
  simp only [mem_rightEigenvalues_iff, isRightEigenpair_iff] at hμ
  obtain ⟨x, hx0, hAx⟩ := hμ
  have hxp : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h ↦
    hx0 (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i)
  have hle := norm_mulVec_le_quatSpectralNorm A x
  rw [hAx, norm_toLp_mul_const_right] at hle
  exact le_of_mul_le_mul_right hle hxp

/-- The set of norms of right eigenvalues of `A` is bounded above by `A.quatSpectralNorm`. -/
theorem bddAbove_norm_image_rightEigenvalues (A : Matrix n n ℍ[ℝ]) :
    BddAbove ((fun μ : ℍ[ℝ] ↦ ‖μ‖) '' A.rightEigenvalues) :=
  ⟨A.quatSpectralNorm, fun _ ⟨_, hμ, hr⟩ ↦
    hr ▸ norm_le_quatSpectralNorm_of_mem_rightEigenvalues A hμ⟩

/-- `Matrix.quatRightSpectralRadius` is nonnegative. -/
theorem quatRightSpectralRadius_nonneg (A : Matrix n n ℍ[ℝ]) :
    0 ≤ A.quatRightSpectralRadius := by
  rw [quatRightSpectralRadius_def]
  rcases ((fun μ : ℍ[ℝ] ↦ ‖μ‖) '' A.rightEigenvalues).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨r, μ, _, rfl⟩ := hne
    exact (norm_nonneg μ).trans (le_csSup (bddAbove_norm_image_rightEigenvalues A) ⟨μ, ‹_›, rfl⟩)

/-- Every right eigenvalue `μ` of `A` satisfies `‖μ‖ ≤ A.quatRightSpectralRadius`. -/
theorem norm_le_quatRightSpectralRadius (A : Matrix n n ℍ[ℝ])
    {μ : ℍ[ℝ]} (hμ : μ ∈ A.rightEigenvalues) : ‖μ‖ ≤ A.quatRightSpectralRadius :=
  le_csSup (bddAbove_norm_image_rightEigenvalues A) ⟨μ, hμ, rfl⟩

/-- Least-upper-bound characterization of `Matrix.quatRightSpectralRadius`: for `0 ≤ C`,
`A.quatRightSpectralRadius ≤ C` if and only if `‖μ‖ ≤ C` for all `μ ∈ A.rightEigenvalues`. -/
theorem quatRightSpectralRadius_le_iff (A : Matrix n n ℍ[ℝ]) {C : ℝ} (hC : 0 ≤ C) :
    A.quatRightSpectralRadius ≤ C ↔ ∀ μ ∈ A.rightEigenvalues, ‖μ‖ ≤ C := by
  rw [quatRightSpectralRadius_def]
  rcases ((fun μ : ℍ[ℝ] ↦ ‖μ‖) '' A.rightEigenvalues).eq_empty_or_nonempty with hemp | hne
  · refine ⟨fun _ μ hμ ↦ ?_, fun _ ↦ by rw [hemp, Real.sSup_empty]; exact hC⟩
    have hm : ‖μ‖ ∈ (fun μ : ℍ[ℝ] ↦ ‖μ‖) '' A.rightEigenvalues := ⟨μ, hμ, rfl⟩
    rw [hemp] at hm; exact hm.elim
  · exact ⟨fun h μ hμ ↦ (le_csSup (bddAbove_norm_image_rightEigenvalues A) ⟨μ, hμ, rfl⟩).trans h,
      fun h ↦ csSup_le hne fun _ ⟨μ, hμ, hr⟩ ↦ hr ▸ h μ hμ⟩

/-- The quaternionic right spectral radius never exceeds the quaternionic spectral norm:
$\rho_{\mathrm{R}}(A) \le \|A\|_2$. -/
theorem quatRightSpectralRadius_le_quatSpectralNorm (A : Matrix n n ℍ[ℝ]) :
    A.quatRightSpectralRadius ≤ A.quatSpectralNorm :=
  (quatRightSpectralRadius_le_iff A (quatSpectralNorm_nonneg A)).mpr
    fun _ ↦ norm_le_quatSpectralNorm_of_mem_rightEigenvalues A

/-- Similarity invariance of `Matrix.quatRightSpectralRadius`:
$\rho_{\mathrm{R}}(P A Q) = \rho_{\mathrm{R}}(A)$ whenever `P * Q = 1` and `Q * P = 1`. -/
theorem quatRightSpectralRadius_conj_of_mul_eq_one [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    {P Q : Matrix n n ℍ[ℝ]} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (P * A * Q).quatRightSpectralRadius = A.quatRightSpectralRadius := by
  rw [quatRightSpectralRadius_def, quatRightSpectralRadius_def,
    rightEigenvalues_conj_of_mul_eq_one A hPQ hQP]

/-- Similarity invariance of `Matrix.quatRightSpectralRadius` under real matrix conjugation
when `W * WInv = 1` and `WInv * W = 1`. -/
theorem quatRightSpectralRadius_conj_real [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    {W WInv : Matrix n n ℝ} (hR : W * WInv = 1) (hL : WInv * W = 1) :
    (W.map ((↑) : ℝ → ℍ[ℝ]) * A * WInv.map ((↑) : ℝ → ℍ[ℝ])).quatRightSpectralRadius =
      A.quatRightSpectralRadius := by
  have hcoe : (((↑) : ℝ → ℍ[ℝ])) = algebraMap ℝ ℍ[ℝ] := rfl
  have h1 : W.map ((↑) : ℝ → ℍ[ℝ]) * WInv.map ((↑) : ℝ → ℍ[ℝ]) = 1 := by
    simp only [hcoe, ← RingHom.mapMatrix_apply, ← map_mul, hR, map_one]
  have h2 : WInv.map ((↑) : ℝ → ℍ[ℝ]) * W.map ((↑) : ℝ → ℍ[ℝ]) = 1 := by
    simp only [hcoe, ← RingHom.mapMatrix_apply, ← map_mul, hL, map_one]
  exact quatRightSpectralRadius_conj_of_mul_eq_one A h1 h2

/-- Conjugate-transpose invariance of `Matrix.quatRightSpectralRadius`:
`Aᴴ.quatRightSpectralRadius = A.quatRightSpectralRadius`. -/
theorem quatRightSpectralRadius_conjTranspose (A : Matrix n n ℍ[ℝ]) :
    Aᴴ.quatRightSpectralRadius = A.quatRightSpectralRadius := by
  rw [quatRightSpectralRadius_def, quatRightSpectralRadius_def, rightEigenvalues_conjTranspose]

/-- Reindexing invariance of `Matrix.quatRightSpectralRadius`. -/
theorem quatRightSpectralRadius_reindex {m : Type*} [Fintype m] (e : m ≃ n)
    (A : Matrix m m ℍ[ℝ]) :
    (Matrix.reindex e e A).quatRightSpectralRadius = A.quatRightSpectralRadius := by
  rw [quatRightSpectralRadius_def, quatRightSpectralRadius_def, rightEigenvalues_reindex]

end RightSpectralRadius

private theorem exists_max_norm_pos {n D : Type*} [Finite n] [NormedDivisionRing D]
    {z : n → D} (hz0 : z ≠ 0) : ∃ i : n, 0 < ‖z i‖ ∧ ∀ j : n, ‖z j‖ ≤ ‖z i‖ := by
  have := Fintype.ofFinite n
  have hne : ∃ k : n, z k ≠ 0 := by by_contra h; push Not at h; exact hz0 (funext h)
  obtain ⟨k0, hk0⟩ := hne
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k ↦ ‖z k‖) ⟨k0, Finset.mem_univ k0⟩
  exact ⟨i, (norm_pos_iff.mpr hk0).trans_le (hi k0 (Finset.mem_univ k0)),
    fun j ↦ hi j (Finset.mem_univ j)⟩

/-! ### Quaternionic Gershgorin circle theorems for left eigenvalues -/

section Gershgorin

variable {n D : Type*} [Fintype n] [DecidableEq n] [NormedDivisionRing D]

/-- Deleted row sum $\sum_{j \neq i} \|B_{i j}\|$ of a matrix `B` over a normed division ring. -/
def deletedRowSum (B : Matrix n n D) (i : n) : ℝ := ∑ j ∈ Finset.univ.erase i, ‖B i j‖

/-- Defining formula for `Matrix.deletedRowSum`. -/
theorem deletedRowSum_def (B : Matrix n n D) (i : n) :
    deletedRowSum B i = ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := (rfl)

/-- `Matrix.deletedRowSum` is nonnegative. -/
theorem deletedRowSum_nonneg (B : Matrix n n D) (i : n) : 0 ≤ B.deletedRowSum i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Deleted column sum $\sum_{i \neq j} \|B_{i j}\|$ of a matrix `B` over a normed division ring. -/
def deletedColSum (B : Matrix n n D) (j : n) : ℝ := ∑ i ∈ Finset.univ.erase j, ‖B i j‖

/-- Defining formula for `Matrix.deletedColSum`. -/
theorem deletedColSum_def (B : Matrix n n D) (j : n) :
    deletedColSum B j = ∑ i ∈ Finset.univ.erase j, ‖B i j‖ := (rfl)

/-- `Matrix.deletedColSum` is nonnegative. -/
theorem deletedColSum_nonneg (B : Matrix n n D) (j : n) : 0 ≤ B.deletedColSum j :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Absolute row sum `B.deletedRowSum i + ‖B i i‖` of row `i`. -/
def absRowSum (B : Matrix n n D) (i : n) : ℝ := B.deletedRowSum i + ‖B i i‖

/-- Defining formula for `Matrix.absRowSum`. -/
theorem absRowSum_def (B : Matrix n n D) (i : n) :
    absRowSum B i = B.deletedRowSum i + ‖B i i‖ := (rfl)

/-- `Matrix.absRowSum` is nonnegative. -/
theorem absRowSum_nonneg (B : Matrix n n D) (i : n) : 0 ≤ B.absRowSum i :=
  add_nonneg (deletedRowSum_nonneg B i) (norm_nonneg _)

/-- `Matrix.absRowSum` equals the full sum $\sum_{j} \|B_{i j}\|$. -/
theorem absRowSum_eq_sum (B : Matrix n n D) (i : n) :
    B.absRowSum i = ∑ j : n, ‖B i j‖ := by
  rw [absRowSum_def, deletedRowSum_def, add_comm]
  exact Finset.add_sum_erase Finset.univ (fun j ↦ ‖B i j‖) (Finset.mem_univ i)

/-- Absolute column sum `B.deletedColSum j + ‖B j j‖` of column `j`. -/
def absColSum (B : Matrix n n D) (j : n) : ℝ := B.deletedColSum j + ‖B j j‖

/-- Defining formula for `Matrix.absColSum`. -/
theorem absColSum_def (B : Matrix n n D) (j : n) :
    absColSum B j = B.deletedColSum j + ‖B j j‖ := (rfl)

/-- `Matrix.absColSum` is nonnegative. -/
theorem absColSum_nonneg (B : Matrix n n D) (j : n) : 0 ≤ B.absColSum j :=
  add_nonneg (deletedColSum_nonneg B j) (norm_nonneg _)

/-- `Matrix.absColSum` equals the full sum $\sum_{i} \|B_{i j}\|$. -/
theorem absColSum_eq_sum (B : Matrix n n D) (j : n) :
    B.absColSum j = ∑ i : n, ‖B i j‖ := by
  rw [absColSum_def, deletedColSum_def, add_comm]
  exact Finset.add_sum_erase Finset.univ (fun i ↦ ‖B i j‖) (Finset.mem_univ j)

/-- **Row Gershgorin disk theorem** for left eigenvalues over any normed division ring `D`:
every `μ ∈ B.leftEigenvalues` lies in at least one row Gershgorin disk
`‖μ - B i i‖ ≤ B.deletedRowSum i`. -/
theorem mem_leftEigenvalues_rowGershgorin {B : Matrix n n D} {μ : D}
    (hμ : μ ∈ B.leftEigenvalues) : ∃ i : n, ‖μ - B i i‖ ≤ B.deletedRowSum i := by
  simp only [mem_leftEigenvalues_iff, isLeftEigenpair_iff] at hμ
  obtain ⟨x, hx0, hBx⟩ := hμ
  obtain ⟨i, hxip, hi⟩ := exists_max_norm_pos hx0
  have hdiff : (μ - B i i) * x i = ∑ j ∈ Finset.univ.erase i, B i j * x j := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ B i j * x j) (Finset.mem_univ i)
    have hi_eq := congr_fun hBx i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi_eq
    rw [hi_eq] at hsplit; rw [sub_mul]; exact (eq_sub_of_add_eq' hsplit).symm
  have hnorm : ‖μ - B i i‖ * ‖x i‖ ≤ B.deletedRowSum i * ‖x i‖ := by
    calc
      ‖μ - B i i‖ * ‖x i‖ = ‖∑ j ∈ Finset.univ.erase i, B i j * x j‖ := by rw [← norm_mul, hdiff]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ * ‖x j‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ * ‖x i‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hi j) (norm_nonneg _)
      _ = B.deletedRowSum i * ‖x i‖ := by rw [deletedRowSum_def, Finset.sum_mul]
  exact ⟨i, le_of_mul_le_mul_right hnorm hxip⟩

/-- **Column Gershgorin disk theorem** for left eigenvalues over any normed division ring `D`:
every `μ ∈ B.leftEigenvalues` lies in at least one column Gershgorin disk
`‖μ - B j j‖ ≤ B.deletedColSum j`. -/
theorem mem_leftEigenvalues_colGershgorin {B : Matrix n n D} {μ : D}
    (hμ : μ ∈ B.leftEigenvalues) : ∃ j : n, ‖μ - B j j‖ ≤ B.deletedColSum j := by
  simp only [mem_leftEigenvalues_iff, isLeftEigenpair_iff] at hμ
  obtain ⟨x, hx0, hBx⟩ := hμ
  let M : Matrix n n D := B - Matrix.diagonal (fun _ ↦ μ)
  have hMx : M *ᵥ x = 0 := by ext i; simp [M, Matrix.sub_mulVec, hBx]
  let T : (n → D) →ₗ[Dᵐᵒᵖ] (n → D) :=
    { toFun := fun v ↦ M *ᵥ v
      map_add' := Matrix.mulVec_add M
      map_smul' := fun c v ↦ by
        ext i; rw [← MulOpposite.op_unop c]
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, RingHom.id_apply, op_smul_eq_mul]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm }
  let e : Dᵐᵒᵖ ≃ₗ[Dᵐᵒᵖ] D :=
    { toFun := MulOpposite.unop, invFun := MulOpposite.op, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfin : FiniteDimensional Dᵐᵒᵖ (n → D) :=
    Module.Finite.equiv (LinearEquiv.piCongrRight fun _ ↦ e)
  have hrange : LinearMap.range T ≠ ⊤ := fun htop ↦
    (mt LinearMap.injective_iff_surjective.mpr fun hinj ↦
      hx0 (hinj (hMx.trans (map_zero T).symm))) (LinearMap.range_eq_top.mp htop)
  let Q := (n → D) ⧸ LinearMap.range T
  have hnt : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hrange
  obtain ⟨q, hq0⟩ := exists_ne (0 : Q)
  let b := Module.Free.chooseBasis Dᵐᵒᵖ Q
  have hidx : ∃ idx, b.repr q idx ≠ 0 := by
    by_contra h; push Not at h; exact hq0 (b.repr.injective (by ext idx; simp [h idx]))
  obtain ⟨idx, _⟩ := hidx
  obtain ⟨v₀, hv₀⟩ := Submodule.mkQ_surjective (LinearMap.range T) (b idx)
  let φ : (n → D) →ₗ[Dᵐᵒᵖ] D := e.toLinearMap.comp ((b.coord idx).comp (LinearMap.range T).mkQ)
  have hφv₀ : φ v₀ ≠ 0 := by
    have h1 : φ v₀ = 1 := by simp [φ, hv₀, e]
    rw [h1]; exact one_ne_zero
  have hφT : ∀ v : n → D, φ (T v) = 0 := fun v ↦ by
    have hq : (LinearMap.range T).mkQ (T v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self T v)
    simp [φ, hq]
  let y : n → D := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ v : n → D, φ v = ∑ i : n, y i * v i := fun v ↦ by
    have hv_sum : v = ∑ i : n, (MulOpposite.op (v i)) • Pi.single i (1 : D) := by
      funext k; simp only [Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik.symm])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp
    conv_lhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, op_smul_eq_mul]
  have hy0 : y ≠ 0 := fun h0 ↦ hφv₀ (by rw [hφ_eq v₀]; simp [h0])
  have hy_eq : ∀ j : n, ∑ i : n, y i * B i j = y j * μ := fun j ↦ by
    have h0 := hφT (Pi.single j 1)
    rw [hφ_eq] at h0
    have hcol : ∑ i : n, y i * T (Pi.single j 1) i = (∑ i : n, y i * B i j) - y j * μ := by
      have hterm : ∀ i : n, y i * T (Pi.single j 1) i =
          y i * B i j - y i * (if i = j then μ else 0) := fun i ↦ by
        by_cases hij : i = j <;>
          simp [T, Matrix.mulVec, dotProduct, Pi.single_apply, M, mul_sub, hij]
      simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp
    exact sub_eq_zero.mp (hcol ▸ h0)
  obtain ⟨j, hyjp, hj⟩ := exists_max_norm_pos hy0
  have hdiff : y j * (μ - B j j) = ∑ i ∈ Finset.univ.erase j, y i * B i j := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ y i * B i j) (Finset.mem_univ j)
    rw [hy_eq j] at hsplit; rw [mul_sub]; exact (eq_sub_of_add_eq' hsplit).symm
  have hnorm : ‖y j‖ * ‖μ - B j j‖ ≤ ‖y j‖ * B.deletedColSum j := by
    calc
      ‖y j‖ * ‖μ - B j j‖ = ‖∑ i ∈ Finset.univ.erase j, y i * B i j‖ := by rw [← norm_mul, hdiff]
      _ ≤ ∑ i ∈ Finset.univ.erase j, ‖y i‖ * ‖B i j‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul _ _)
      _ ≤ ∑ i ∈ Finset.univ.erase j, ‖y j‖ * ‖B i j‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hj i) (norm_nonneg _)
      _ = ‖y j‖ * B.deletedColSum j := by rw [deletedColSum_def, Finset.mul_sum]
  exact ⟨j, le_of_mul_le_mul_left hnorm hyjp⟩

end Gershgorin

/-! ### Block `2 × 2` spectral-norm and right-spectral-radius bounds -/

section BlockTwoByTwo

/-- Real $2 \times 2$ matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ constructed via
`Matrix.of` and `Fin.cases`. -/
def blockTwoByTwo (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases a (fun _ ↦ b) j) (fun _ ↦ Fin.cases c (fun _ ↦ d) j) i

/-- Defining formula for `Matrix.blockTwoByTwo`. -/
theorem blockTwoByTwo_def (a b c d : ℝ) :
    blockTwoByTwo a b c d =
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases a (fun _ ↦ b) j) (fun _ ↦ Fin.cases c (fun _ ↦ d) j) i :=
  (rfl)

@[simp, grind =]
theorem blockTwoByTwo_zero_zero (a b c d : ℝ) : blockTwoByTwo a b c d 0 0 = a := by
  rw [blockTwoByTwo_def]; rfl

@[simp, grind =]
theorem blockTwoByTwo_zero_one (a b c d : ℝ) : blockTwoByTwo a b c d 0 1 = b := by
  rw [blockTwoByTwo_def]; rfl

@[simp, grind =]
theorem blockTwoByTwo_one_zero (a b c d : ℝ) : blockTwoByTwo a b c d 1 0 = c := by
  rw [blockTwoByTwo_def]; rfl

@[simp, grind =]
theorem blockTwoByTwo_one_one (a b c d : ℝ) : blockTwoByTwo a b c d 1 1 = d := by
  rw [blockTwoByTwo_def]; rfl

/-- Largest eigenvalue formula
$\frac{1}{2}\bigl(a + d + \sqrt{(a - d)^2 + 4 b c}\bigr)$
for a $2 \times 2$ nonnegative matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
noncomputable def nonnegTwoByTwoSpectralRadius (a b c d : ℝ) : ℝ :=
  (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2

/-- Defining formula for `Matrix.nonnegTwoByTwoSpectralRadius`. -/
theorem nonnegTwoByTwoSpectralRadius_def (a b c d : ℝ) :
    nonnegTwoByTwoSpectralRadius a b c d = (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2 :=
  (rfl)

/-- For `0 ≤ b` and `0 ≤ c`, `max a d ≤ nonnegTwoByTwoSpectralRadius a b c d`. -/
theorem max_le_nonnegTwoByTwoSpectralRadius {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max a d ≤ nonnegTwoByTwoSpectralRadius a b c d := by
  have h1 : |a - d| ≤ Real.sqrt ((a - d) ^ 2 + 4 * b * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  rw [nonnegTwoByTwoSpectralRadius_def]
  rcases le_total a d with had | hda
  · rw [max_eq_right had]
    have habs : |a - d| = -(a - d) := abs_of_nonpos (sub_nonpos.mpr had)
    linarith
  · rw [max_eq_left hda]
    have habs : |a - d| = a - d := abs_of_nonneg (sub_nonneg.mpr hda)
    linarith

/-- `Matrix.nonnegTwoByTwoSpectralRadius` is nonnegative when `0 ≤ a` and `0 ≤ d`. -/
theorem nonnegTwoByTwoSpectralRadius_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ nonnegTwoByTwoSpectralRadius a b c d := by
  rw [nonnegTwoByTwoSpectralRadius_def]
  exact div_nonneg (add_nonneg (add_nonneg ha hd) (Real.sqrt_nonneg _)) (by norm_num)

/-- Any real scalar `t` satisfying `(t - a) * (t - d) ≤ b * c` is bounded above by
`nonnegTwoByTwoSpectralRadius a b c d`. -/
theorem le_nonnegTwoByTwoSpectralRadius_of_quadratic {a b c d t : ℝ}
    (ht : (t - a) * (t - d) ≤ b * c) :
    t ≤ nonnegTwoByTwoSpectralRadius a b c d := by
  have hsq : (2 * t - (a + d)) ^ 2 ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith
  have hrt : 2 * t - (a + d) ≤ Real.sqrt ((a - d) ^ 2 + 4 * b * c) := Real.le_sqrt_of_sq_le hsq
  rw [nonnegTwoByTwoSpectralRadius_def]
  linarith

private theorem le_nonnegTwoByTwoSpectralRadius_of_system
    {a b c d t u₁ u₂ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hne : u₁ ≠ 0 ∨ u₂ ≠ 0)
    (h₁ : t * u₁ ≤ a * u₁ + b * u₂) (h₂ : t * u₂ ≤ c * u₁ + d * u₂) :
    t ≤ nonnegTwoByTwoSpectralRadius a b c d := by
  by_cases ht : t ≤ max a d
  · exact ht.trans (max_le_nonnegTwoByTwoSpectralRadius hb hc)
  · push Not at ht
    have hta : 0 < t - a := sub_pos.mpr ((le_max_left a d).trans_lt ht)
    have htd : 0 < t - d := sub_pos.mpr ((le_max_right a d).trans_lt ht)
    have h1' : (t - a) * u₁ ≤ b * u₂ := by linarith
    have h2' : (t - d) * u₂ ≤ c * u₁ := by linarith
    have hu₁_pos : 0 < u₁ := by
      refine lt_of_le_of_ne hu₁ fun h0 ↦ ?_
      have hu₂_pos : 0 < u₂ := lt_of_le_of_ne hu₂ ((hne.resolve_left (not_not.mpr h0.symm)).symm)
      rw [← h0, mul_zero] at h2'
      linarith [mul_pos htd hu₂_pos]
    have hu₂_pos : 0 < u₂ := by
      refine lt_of_le_of_ne hu₂ fun h0 ↦ ?_
      rw [← h0, mul_zero] at h1'
      linarith [mul_pos hta hu₁_pos]
    have hprod : (t - a) * (t - d) * (u₁ * u₂) ≤ (b * c) * (u₁ * u₂) := by
      calc
        (t - a) * (t - d) * (u₁ * u₂) = ((t - a) * u₁) * ((t - d) * u₂) := by ring
        _ ≤ (b * u₂) * (c * u₁) :=
          mul_le_mul h1' h2' (mul_nonneg htd.le hu₂) (mul_nonneg hb hu₂)
        _ = (b * c) * (u₁ * u₂) := by ring
    exact le_nonnegTwoByTwoSpectralRadius_of_quadratic
      (le_of_mul_le_mul_right hprod (mul_pos hu₁_pos hu₂_pos))

/-- For nonnegative `a, b, c, d`, the quaternionic right spectral radius of
`(blockTwoByTwo a b c d).map ((↑) : ℝ → ℍ[ℝ])` equals `nonnegTwoByTwoSpectralRadius a b c d`. -/
theorem quatRightSpectralRadius_blockTwoByTwo_of_nonneg {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((blockTwoByTwo a b c d).map ((↑) : ℝ → ℍ[ℝ])).quatRightSpectralRadius =
      nonnegTwoByTwoSpectralRadius a b c d := by
  let M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := (blockTwoByTwo a b c d).map ((↑) : ℝ → ℍ[ℝ])
  let ρ : ℝ := nonnegTwoByTwoSpectralRadius a b c d
  have hρ_nonneg : 0 ≤ ρ := nonnegTwoByTwoSpectralRadius_nonneg ha hd
  refine le_antisymm ?_ ?_
  · rw [quatRightSpectralRadius_le_iff _ hρ_nonneg]
    intro μ hμ
    simp only [mem_rightEigenvalues_iff, isRightEigenpair_iff] at hμ
    obtain ⟨x, hx0, hMx⟩ := hμ
    have hxne : ‖x 0‖ ≠ 0 ∨ ‖x 1‖ ≠ 0 := by
      by_contra h; push Not at h
      exact hx0 (funext fun i ↦ by fin_cases i <;> simp [norm_eq_zero.mp h.1, norm_eq_zero.mp h.2])
    have hrow : ∀ (α β : ℝ) (c₀ : ℍ[ℝ]), 0 ≤ α → 0 ≤ β →
        (α : ℍ[ℝ]) * x 0 + (β : ℍ[ℝ]) * x 1 = c₀ * μ →
        ‖μ‖ * ‖c₀‖ ≤ α * ‖x 0‖ + β * ‖x 1‖ := fun α β c₀ hα hβ hmul ↦ by
      calc
        ‖μ‖ * ‖c₀‖ = ‖(α : ℍ[ℝ]) * x 0 + (β : ℍ[ℝ]) * x 1‖ := by
          rw [← mul_comm ‖c₀‖, ← norm_mul, hmul]
        _ ≤ ‖(α : ℍ[ℝ]) * x 0‖ + ‖(β : ℍ[ℝ]) * x 1‖ := norm_add_le _ _
        _ = α * ‖x 0‖ + β * ‖x 1‖ := by
          simp [norm_mul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
    have h0 : (a : ℍ[ℝ]) * x 0 + (b : ℍ[ℝ]) * x 1 = x 0 * μ := by
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hMx 0
    have h1 : (c : ℍ[ℝ]) * x 0 + (d : ℍ[ℝ]) * x 1 = x 1 * μ := by
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hMx 1
    exact le_nonnegTwoByTwoSpectralRadius_of_system hb hc (norm_nonneg _) (norm_nonneg _)
      hxne (hrow a b (x 0) ha hb h0) (hrow c d (x 1) hc hd h1)
  · have hquad : (ρ - a) * (ρ - d) = b * c := by
      have h0 : (a - d) ^ 2 + 4 * b * c ≥ 0 := by positivity
      have hsq : (2 * ρ - (a + d)) ^ 2 = (a - d) ^ 2 + 4 * b * c := by
        have hdef : 2 * ρ - (a + d) = Real.sqrt ((a - d) ^ 2 + 4 * b * c) := by
          simp [ρ, nonnegTwoByTwoSpectralRadius_def]; ring
        rw [hdef, Real.sq_sqrt h0]
      linarith
    have hcoe : ∀ v₀ v₁ : ℝ, a * v₀ + b * v₁ = ρ * v₀ → c * v₀ + d * v₁ = ρ * v₁ →
        (v₀ ≠ 0 ∨ v₁ ≠ 0) → (ρ : ℍ[ℝ]) ∈ M.rightEigenvalues := by
      intro v₀ v₁ hr0 hr1 hv
      refine ⟨fun i ↦ if i = 0 then (v₀ : ℍ[ℝ]) else (v₁ : ℍ[ℝ]), fun h0 ↦ ?_, funext fun i ↦ ?_⟩
      · rcases hv with h | h
        · exact h (Quaternion.coe_inj.mp (by simpa using congr_fun h0 0))
        · exact h (Quaternion.coe_inj.mp (by simpa using congr_fun h0 1))
      · fin_cases i
        · change (M *ᵥ fun i ↦ if i = 0 then (v₀ : ℍ[ℝ]) else (v₁ : ℍ[ℝ])) 0 =
            (v₀ : ℍ[ℝ]) * (ρ : ℍ[ℝ])
          simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
            blockTwoByTwo_zero_zero, blockTwoByTwo_zero_one, ↓reduceIte, Fin.reduceEq]
          norm_cast; rw [hr0, mul_comm]
        · change (M *ᵥ fun i ↦ if i = 0 then (v₀ : ℍ[ℝ]) else (v₁ : ℍ[ℝ])) 1 =
            (v₁ : ℍ[ℝ]) * (ρ : ℍ[ℝ])
          simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
            blockTwoByTwo_one_zero, blockTwoByTwo_one_one, Fin.reduceEq, ↓reduceIte]
          norm_cast; rw [hr1, mul_comm]
    have hmem : (ρ : ℍ[ℝ]) ∈ M.rightEigenvalues := by
      by_cases hb0 : b ≠ 0
      · exact hcoe b (ρ - a) (by ring) (by linarith) (Or.inl hb0)
      · push Not at hb0
        by_cases hc0 : c ≠ 0
        · exact hcoe (ρ - d) c (by linarith) (by ring) (Or.inr hc0)
        · push Not at hc0
          have hρ_max : ρ = max a d := by
            refine le_antisymm ?_ (max_le_nonnegTwoByTwoSpectralRadius hb hc)
            rw [hb0, hc0, mul_zero] at hquad
            rcases mul_eq_zero.mp hquad with h | h
            · rw [sub_eq_zero.mp h]; exact le_max_left a d
            · rw [sub_eq_zero.mp h]; exact le_max_right a d
          rcases le_total a d with had | hda
          · exact hcoe 0 1 (by simp [hb0]) (by simp [hρ_max.trans (max_eq_right had)])
              (Or.inr one_ne_zero)
          · exact hcoe 1 0 (by simp [hρ_max.trans (max_eq_left hda)]) (by simp [hc0])
              (Or.inl one_ne_zero)
    simpa [Quaternion.norm_coe, Real.norm_of_nonneg hρ_nonneg] using
      norm_le_quatRightSpectralRadius M hmem

private theorem norm_fromBlocks_row_le {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℍ[ℝ]) (B : Matrix m n₂ ℍ[ℝ]) (x₁ : n₁ → ℍ[ℝ]) (x₂ : n₂ → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (A *ᵥ x₁ + B *ᵥ x₂)‖ ≤
      A.quatSpectralNorm * ‖WithLp.toLp 2 x₁‖ + B.quatSpectralNorm * ‖WithLp.toLp 2 x₂‖ :=
  (norm_add_le (WithLp.toLp 2 (A *ᵥ x₁)) (WithLp.toLp 2 (B *ᵥ x₂))).trans
    (add_le_add (norm_mulVec_le_quatSpectralNorm A x₁) (norm_mulVec_le_quatSpectralNorm B x₂))

private theorem norm_fromBlocks_row_entry_le {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℍ[ℝ]) (B : Matrix m n₂ ℍ[ℝ]) (x₁ : n₁ → ℍ[ℝ]) (x₂ : n₂ → ℍ[ℝ])
    (Nq : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) (k : Fin 2)
    (hk : (Nq *ᵥ v) k = ((A.quatSpectralNorm * ‖WithLp.toLp 2 x₁‖ +
      B.quatSpectralNorm * ‖WithLp.toLp 2 x₂‖ : ℝ) : ℍ[ℝ])) :
    ‖WithLp.toLp 2 (A *ᵥ x₁ + B *ᵥ x₂)‖ ≤ ‖(Nq *ᵥ v) k‖ := by
  rw [hk, Quaternion.norm_coe, Real.norm_of_nonneg (add_nonneg
    (mul_nonneg (quatSpectralNorm_nonneg _) (norm_nonneg _))
    (mul_nonneg (quatSpectralNorm_nonneg _) (norm_nonneg _)))]
  exact norm_fromBlocks_row_le A B x₁ x₂

/-- Block $2 \times 2$ spectral-norm bound: the quaternionic spectral norm of
`Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` is bounded above by the quaternionic spectral norm of the
$2 \times 2$ scalar matrix of block spectral norms. -/
theorem quatSpectralNorm_fromBlocks_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A₁₁ : Matrix m₁ n₁ ℍ[ℝ]) (A₁₂ : Matrix m₁ n₂ ℍ[ℝ])
    (A₂₁ : Matrix m₂ n₁ ℍ[ℝ]) (A₂₂ : Matrix m₂ n₂ ℍ[ℝ]) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).quatSpectralNorm ≤
      ((blockTwoByTwo A₁₁.quatSpectralNorm A₁₂.quatSpectralNorm
        A₂₁.quatSpectralNorm A₂₂.quatSpectralNorm).map ((↑) : ℝ → ℍ[ℝ])).quatSpectralNorm := by
  let Nq : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    (blockTwoByTwo A₁₁.quatSpectralNorm A₁₂.quatSpectralNorm
      A₂₁.quatSpectralNorm A₂₂.quatSpectralNorm).map ((↑) : ℝ → ℍ[ℝ])
  rw [quatSpectralNorm_le_iff _ (quatSpectralNorm_nonneg Nq)]
  intro x
  let x₁ : n₁ → ℍ[ℝ] := x ∘ Sum.inl; let x₂ : n₂ → ℍ[ℝ] := x ∘ Sum.inr
  let v : Fin 2 → ℍ[ℝ] := fun i ↦
    if i = 0 then (‖WithLp.toLp 2 x₁‖ : ℍ[ℝ]) else (‖WithLp.toLp 2 x₂‖ : ℍ[ℝ])
  have hv_norm : ‖WithLp.toLp 2 v‖ = ‖WithLp.toLp 2 x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp only [v, Fin.isValue, ↓reduceIte, Fin.reduceEq, Quaternion.norm_coe, Real.norm_eq_abs,
      sq_abs, PiLp.norm_sq_eq_of_L2]; rfl
  have hrow0 := norm_fromBlocks_row_entry_le A₁₁ A₁₂ x₁ x₂ Nq v 0
    (by simp [Nq, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hrow1 := norm_fromBlocks_row_entry_le A₂₁ A₂₂ x₁ x₂ Nq v 1
    (by simp [Nq, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hsq : ‖WithLp.toLp 2 (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ x)‖ ≤
      ‖WithLp.toLp 2 (Nq *ᵥ v)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.fromBlocks_mulVec, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hl : (∑ i : m₁, ‖(A₁₁ *ᵥ x₁ + A₁₂ *ᵥ x₂) i‖ ^ 2) +
        (∑ i : m₂, ‖(A₂₁ *ᵥ x₁ + A₂₂ *ᵥ x₂) i‖ ^ 2) =
        ‖WithLp.toLp 2 (A₁₁ *ᵥ x₁ + A₁₂ *ᵥ x₂)‖ ^ 2 +
          ‖WithLp.toLp 2 (A₂₁ *ᵥ x₁ + A₂₂ *ᵥ x₂)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rw [hl]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hrow0 2)
      (pow_le_pow_left₀ (norm_nonneg _) hrow1 2)
  exact hsq.trans (by simpa [hv_norm] using norm_mulVec_le_quatSpectralNorm Nq v)

/-- Block $2 \times 2$ right spectral radius bound:
$\rho_{\mathrm{R}}(\mathrm{fromBlocks}(A_{11}, A_{12}, A_{21}, A_{22})) \le
\mathrm{nonnegTwoByTwoSpectralRadius}(\|A_{11}\|_2, \|A_{12}\|_2, \|A_{21}\|_2, \|A_{22}\|_2)$. -/
theorem quatRightSpectralRadius_fromBlocks_le {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A₁₁ : Matrix m₁ m₁ ℍ[ℝ]) (A₁₂ : Matrix m₁ m₂ ℍ[ℝ])
    (A₂₁ : Matrix m₂ m₁ ℍ[ℝ]) (A₂₂ : Matrix m₂ m₂ ℍ[ℝ]) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).quatRightSpectralRadius ≤
      nonnegTwoByTwoSpectralRadius A₁₁.quatSpectralNorm A₁₂.quatSpectralNorm
        A₂₁.quatSpectralNorm A₂₂.quatSpectralNorm := by
  let M := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
  rw [quatRightSpectralRadius_le_iff _
    (nonnegTwoByTwoSpectralRadius_nonneg (quatSpectralNorm_nonneg _) (quatSpectralNorm_nonneg _))]
  intro μ hμ
  simp only [mem_rightEigenvalues_iff, isRightEigenpair_iff] at hμ
  obtain ⟨x, hx0, hMx⟩ := hμ
  let x₁ : m₁ → ℍ[ℝ] := x ∘ Sum.inl; let x₂ : m₂ → ℍ[ℝ] := x ∘ Sum.inr
  have hune : ‖WithLp.toLp 2 x₁‖ ≠ 0 ∨ ‖WithLp.toLp 2 x₂‖ ≠ 0 := by
    by_contra h; push Not at h
    have h1 := norm_eq_zero.mp h.1; have h2 := norm_eq_zero.mp h.2
    exact hx0 (funext fun s ↦ by
      rcases s with i | i
      · exact congr_fun (congrArg WithLp.ofLp h1) i
      · exact congr_fun (congrArg WithLp.ofLp h2) i)
  have hmv : M *ᵥ x = Sum.elim (A₁₁ *ᵥ x₁ + A₁₂ *ᵥ x₂) (A₂₁ *ᵥ x₁ + A₂₂ *ᵥ x₂) :=
    Matrix.fromBlocks_mulVec A₁₁ A₁₂ A₂₁ A₂₂ x
  have htop_eq : A₁₁ *ᵥ x₁ + A₁₂ *ᵥ x₂ = fun i ↦ x₁ i * μ := funext fun i ↦ by
    have hi := congr_fun hMx (Sum.inl i); rw [hmv] at hi; simpa [x₁] using hi
  have hbot_eq : A₂₁ *ᵥ x₁ + A₂₂ *ᵥ x₂ = fun i ↦ x₂ i * μ := funext fun i ↦ by
    have hi := congr_fun hMx (Sum.inr i); rw [hmv] at hi; simpa [x₂] using hi
  have h1 : ‖μ‖ * ‖WithLp.toLp 2 x₁‖ ≤
      A₁₁.quatSpectralNorm * ‖WithLp.toLp 2 x₁‖ + A₁₂.quatSpectralNorm * ‖WithLp.toLp 2 x₂‖ := by
    rw [← norm_toLp_mul_const_right x₁ μ, ← htop_eq]; exact norm_fromBlocks_row_le A₁₁ A₁₂ x₁ x₂
  have h2 : ‖μ‖ * ‖WithLp.toLp 2 x₂‖ ≤
      A₂₁.quatSpectralNorm * ‖WithLp.toLp 2 x₁‖ + A₂₂.quatSpectralNorm * ‖WithLp.toLp 2 x₂‖ := by
    rw [← norm_toLp_mul_const_right x₂ μ, ← hbot_eq]; exact norm_fromBlocks_row_le A₂₁ A₂₂ x₁ x₂
  exact le_nonnegTwoByTwoSpectralRadius_of_system (quatSpectralNorm_nonneg _)
    (quatSpectralNorm_nonneg _) (norm_nonneg _) (norm_nonneg _) hune h1 h2

/-- Block $2 \times 2$ comparison form of `Matrix.quatRightSpectralRadius_fromBlocks_le`:
$\rho_{\mathrm{R}}(\mathrm{fromBlocks}(A_{11}, A_{12}, A_{21}, A_{22})) \le
\rho_{\mathrm{R}}\!\left(\begin{pmatrix} \|A_{11}\|_2 & \|A_{12}\|_2 \\
\|A_{21}\|_2 & \|A_{22}\|_2 \end{pmatrix}\right)$. -/
theorem quatRightSpectralRadius_fromBlocks_le_blockTwoByTwo {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂]
    (A₁₁ : Matrix m₁ m₁ ℍ[ℝ]) (A₁₂ : Matrix m₁ m₂ ℍ[ℝ])
    (A₂₁ : Matrix m₂ m₁ ℍ[ℝ]) (A₂₂ : Matrix m₂ m₂ ℍ[ℝ]) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).quatRightSpectralRadius ≤
      ((blockTwoByTwo A₁₁.quatSpectralNorm A₁₂.quatSpectralNorm
        A₂₁.quatSpectralNorm A₂₂.quatSpectralNorm).map
          ((↑) : ℝ → ℍ[ℝ])).quatRightSpectralRadius := by
  rw [quatRightSpectralRadius_blockTwoByTwo_of_nonneg (quatSpectralNorm_nonneg _)
    (quatSpectralNorm_nonneg _) (quatSpectralNorm_nonneg _) (quatSpectralNorm_nonneg _)]
  exact quatRightSpectralRadius_fromBlocks_le A₁₁ A₁₂ A₂₁ A₂₂

end BlockTwoByTwo

end Matrix

end
