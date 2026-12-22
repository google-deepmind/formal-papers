module

public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Skew-Hermitian Quaternionic Spectral Diagonalization and Cartesian Normal Form

Over Hamilton's division ring $\mathbb{H}$ of real quaternions, a square matrix
$S \in M_n(\mathbb{H})$ is skew-Hermitian if $S^* = -S$. Under the symplectic complex adjoint
representation $\chi_n : M_n(\mathbb{H}) \hookrightarrow M_{n \sqcup n}(\mathbb{C})$,
skew-Hermiticity transfers to $\chi_n(S)^* = -\chi_n(S)$, so $M = -i\,\chi_n(S)$ is complex
Hermitian. Pulling back a complex unit eigenvector of $M$ along the column coordinate equivalence
$\Phi_n : \mathbb{H}^n \xrightarrow{\sim} \mathbb{C}^{n \sqcup n}$ yields a unit right
eigenvector $v \in \mathbb{H}^n$ of $S$ with purely imaginary right eigenvalue $\mu\mathbf{i}$
($\mu \in \mathbb{R}$); right-multiplying $v$ by $\mathbf{j}$ when $\mu < 0$ conjugates
$\mu\mathbf{i}$ to $(-\mu)\mathbf{i}$ while preserving $v^* v = 1$.

Combining this nonnegative pure-imaginary eigenpair with the transitivity of the compact symplectic
group $\mathrm{U}_n(\mathbb{H}) = \mathrm{Sp}(n)$ on the unit sphere of $\mathbb{H}^n$ yields
Zhang's skew-Hermitian spectral theorem: every skew-Hermitian matrix $S \in M_n(\mathbb{H})$ is
unitarily similar via $U \in \mathrm{U}_n(\mathbb{H})$ to a nonnegative diagonal $\mathbf{i}$-matrix
$\mathrm{diag}(s_1 \mathbf{i}, \dots, s_n \mathbf{i})$ with $s_k \ge 0$. Applying this to the
skew-Hermitian part $S_0 = \frac{1}{2}(A - A^*)$ of the Cartesian decomposition
$A = H_0 + S_0$ puts every square quaternionic matrix $A \in M_n(\mathbb{H})$ into simultaneous
unitary normal form $U^* A U = H + \mathrm{diag}(s\,\mathbf{i})$ with $H$ Hermitian and $s \ge 0$.

## Main declarations

* `Matrix.diagImI`: canonical diagonal pure-imaginary quaternionic matrix
  $\mathrm{diag}(s_k \mathbf{i})$, with `Matrix.diagImI_def`, `Matrix.diagImI_apply`,
  `Matrix.conjTranspose_diagImI`, `Matrix.diagImI_zero`, `Matrix.diagImI_add`,
  `Matrix.diagImI_smul`, and `Matrix.diagImI_eq_diagonal_mul_imI`.
* `Matrix.IsHermitian.im_star_dotProduct_mulVec_eq_zero`,
  `Matrix.IsHermitian.star_dotProduct_mulVec_eq_coe_re`: quaternionic Hermitian quadratic forms
  $x^* H x$ have vanishing imaginary part and equal their real part.
* `Matrix.re_star_dotProduct_mulVec_eq_zero_of_conjTranspose_eq_neg`,
  `Matrix.im_star_dotProduct_mulVec_eq_self_of_conjTranspose_eq_neg`,
  `Matrix.conjTranspose_mul_mul_eq_neg_of_conjTranspose_eq_neg`: quaternionic skew-Hermitian
  quadratic forms $x^* S x$ are purely imaginary, and skew-Hermiticity is preserved by congruence
  $U^* S U$.
* `Matrix.exists_nonneg_imI_eigenpair_of_conjTranspose_eq_neg`: every skew-Hermitian matrix
  $S \in M_n(\mathbb{H})$ on a nonempty finite index set admits a real scalar $s \ge 0$ and a unit
  vector $v \in \mathbb{H}^n$ with $v^* v = 1$ and $S v = v (s \mathbf{i})$.
* `Matrix.exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI`,
  `Matrix.exists_quatUnitary_mul_diagImI_mul_conjTranspose`: Zhang's skew-Hermitian spectral
  theorem in conjugation form $U^* S U = \mathrm{diag}(s \mathbf{i})$ and factorization form
  $S = U\,\mathrm{diag}(s \mathbf{i})\,U^*$ with $U \in \mathrm{U}_n(\mathbb{H})$ and $s \ge 0$.
* `Matrix.exists_quatUnitary_hermitian_add_diagImI`: Cartesian unitary normal form
  $U^* A U = H + \mathrm{diag}(s \mathbf{i})$ with $H$ Hermitian and $s \ge 0$ for every square
  quaternionic matrix $A \in M_n(\mathbb{H})$.
* `Matrix.exists_skewHermitian_nondiag_quat_fin_two`,
  `Matrix.exists_not_skewHermitian_quat_fin_two`: concrete non-vacuity and sharpness witnesses on
  `Fin 2`.

## References

* Nassim Athmouni, Nejib Brahmia, Tarek Fajraoui, Fehmi Mabrouk, *Operator-Norm Transfer and
  Cohomological Rigidity for Quaternionic Quasi-Lie Structures with Application to Sliding Mode
  $β$-Exponential Stability*, arXiv:2605.28385 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### Canonical diagonal pure-imaginary matrix -/

section DiagImI

/-- The diagonal quaternionic matrix whose `i`-th diagonal entry is the pure-imaginary quaternion
$s_i \mathbf{i} = \langle 0, s_i, 0, 0 \rangle \in \mathbb{H}$. -/
def diagImI {n : Type*} [DecidableEq n] (s : n → ℝ) : Matrix n n ℍ[ℝ] :=
  Matrix.diagonal (fun i ↦ (⟨0, s i, 0, 0⟩ : ℍ[ℝ]))

/-- Defining formula for `Matrix.diagImI`. -/
theorem diagImI_def {n : Type*} [DecidableEq n] (s : n → ℝ) :
    diagImI s = Matrix.diagonal (fun i ↦ (⟨0, s i, 0, 0⟩ : ℍ[ℝ])) :=
  (rfl)

@[simp, grind =]
theorem diagImI_apply {n : Type*} [DecidableEq n] (s : n → ℝ) (i j : n) :
    diagImI s i j = if i = j then (⟨0, s i, 0, 0⟩ : ℍ[ℝ]) else 0 := by
  simp [diagImI, Matrix.diagonal_apply]

@[simp, grind =]
theorem conjTranspose_diagImI {n : Type*} [DecidableEq n] (s : n → ℝ) :
    (diagImI s)ᴴ = -diagImI s := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    ext <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

@[simp, grind =]
theorem diagImI_zero {n : Type*} [DecidableEq n] :
    diagImI (0 : n → ℝ) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    ext <;> simp
  · simp [hij]

@[simp, grind =]
theorem diagImI_add {n : Type*} [DecidableEq n] (s t : n → ℝ) :
    diagImI (s + t) = diagImI s + diagImI t := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    ext <;> simp
  · simp [hij]

@[simp, grind =]
theorem diagImI_smul {n : Type*} [DecidableEq n] (c : ℝ) (s : n → ℝ) :
    diagImI (c • s) = c • diagImI s := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    ext <;> simp
  · simp [hij]

/-- Factorization of `Matrix.diagImI s` as the real diagonal matrix `Matrix.diagonal (s · : ℍ[ℝ])`
multiplied by the scalar matrix of the imaginary unit $\mathbf{i}$. -/
theorem diagImI_eq_diagonal_mul_imI {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℝ) :
    diagImI s =
      Matrix.diagonal (fun i ↦ (s i : ℍ[ℝ])) *
        Matrix.diagonal (fun _ : n ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    ext <;> simp
  · simp [hij]

end DiagImI

/-! ### Quadratic-form reality, pure-imaginarity, and congruence invariance -/

section QuadraticForms

/-- Every quaternionic Hermitian quadratic form $x^* H x$ has zero imaginary part. -/
theorem IsHermitian.im_star_dotProduct_mulVec_eq_zero {n : Type*} [Fintype n]
    {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) (x : n → ℍ[ℝ]) :
    (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  have hself : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) :=
    hH.star_dotProduct_mulVec_comm x x
  have him := congrArg Quaternion.im hself
  rw [Quaternion.im_star] at him
  ext <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero]
  · simp
  · have h1 := congrArg QuaternionAlgebra.imI him
    simp only [QuaternionAlgebra.imI_neg] at h1
    linarith
  · have h2 := congrArg QuaternionAlgebra.imJ him
    simp only [QuaternionAlgebra.imJ_neg] at h2
    linarith
  · have h3 := congrArg QuaternionAlgebra.imK him
    simp only [QuaternionAlgebra.imK_neg] at h3
    linarith

/-- Every quaternionic Hermitian quadratic form $x^* H x$ is real-valued, i.e., equals its own real
part coerced into $\mathbb{H}$. -/
theorem IsHermitian.star_dotProduct_mulVec_eq_coe_re {n : Type*} [Fintype n]
    {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) (x : n → ℍ[ℝ]) :
    star x ⬝ᵥ (H *ᵥ x) = ((star x ⬝ᵥ (H *ᵥ x)).re : ℍ[ℝ]) := by
  have hsum := Quaternion.re_add_im (star x ⬝ᵥ (H *ᵥ x))
  rw [hH.im_star_dotProduct_mulVec_eq_zero x, add_zero] at hsum
  exact hsum.symm

/-- Every quaternionic skew-Hermitian quadratic form $x^* S x$ has zero real part. -/
theorem re_star_dotProduct_mulVec_eq_zero_of_conjTranspose_eq_neg {n : Type*} [Fintype n]
    {S : Matrix n n ℍ[ℝ]} (hS : Sᴴ = -S) (x : n → ℍ[ℝ]) :
    (star x ⬝ᵥ (S *ᵥ x)).re = 0 := by
  have hstar : star (star x ⬝ᵥ (S *ᵥ x)) = -(star x ⬝ᵥ (S *ᵥ x)) := by
    rw [← star_dotProduct (S *ᵥ x) x, Matrix.star_mulVec, hS, Matrix.vecMul_neg,
      neg_dotProduct, ← Matrix.dotProduct_mulVec]
  have hre := congrArg QuaternionAlgebra.re hstar
  simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg] at hre
  linarith

/-- Every quaternionic skew-Hermitian quadratic form $x^* S x$ is purely imaginary, i.e., equals its
own imaginary part. -/
theorem im_star_dotProduct_mulVec_eq_self_of_conjTranspose_eq_neg {n : Type*} [Fintype n]
    {S : Matrix n n ℍ[ℝ]} (hS : Sᴴ = -S) (x : n → ℍ[ℝ]) :
    (star x ⬝ᵥ (S *ᵥ x)).im = star x ⬝ᵥ (S *ᵥ x) := by
  have hsum := Quaternion.re_add_im (star x ⬝ᵥ (S *ᵥ x))
  rw [re_star_dotProduct_mulVec_eq_zero_of_conjTranspose_eq_neg hS x, Quaternion.coe_zero,
    zero_add] at hsum
  exact hsum

/-- Skew-Hermiticity $S^* = -S$ is preserved under congruence $U^* S U$ by any rectangular
quaternionic matrix $U$. -/
theorem conjTranspose_mul_mul_eq_neg_of_conjTranspose_eq_neg {m n : Type*} [Fintype n]
    {S : Matrix n n ℍ[ℝ]} (hS : Sᴴ = -S) (U : Matrix n m ℍ[ℝ]) :
    (Uᴴ * S * U)ᴴ = -(Uᴴ * S * U) := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]

end QuadraticForms

/-! ### Private unitary and block-lifting helpers -/

private theorem conjTranspose_mul_self_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) : U.valᴴ * U.val = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.property.1

private theorem mul_conjTranspose_self_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) : U.val * U.valᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.property.2

private theorem exists_quatUnitary_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (i : n) {v : n → ℍ[ℝ]} (hv : star v ⬝ᵥ v = 1) :
    ∃ U : unitary (Matrix n n ℍ[ℝ]), U.val *ᵥ Pi.single i 1 = v := by
  let x : PiLp 2 (fun _ : n ↦ ℍ[ℝ]) := WithLp.toLp 2 v
  have hxsq : ‖x‖ ^ 2 = 1 := by
    have h := TauCeti.star_dotProduct_self_ofLp x
    rw [WithLp.ofLp_toLp, hv] at h
    exact Quaternion.coe_inj.mp h.symm
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  obtain ⟨U, hU⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq i hx
  refine ⟨U, ?_⟩
  have h := congrArg WithLp.ofLp hU
  simpa [TauCeti.quaternionUnitaryIsometry_apply, x] using h

private def liftFinSucc {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℍ[ℝ]) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (0 : ℍ[ℝ]) (fun j' ↦ A i' j') j) i

private theorem liftFinSucc_zero_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSucc A 0 0 = 1 :=
  rfl

private theorem liftFinSucc_zero_succ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (j : Fin k) :
    liftFinSucc A 0 j.succ = 0 :=
  rfl

private theorem liftFinSucc_succ_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (i : Fin k) :
    liftFinSucc A i.succ 0 = 0 :=
  rfl

private theorem liftFinSucc_succ_succ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (i j : Fin k) :
    liftFinSucc A i.succ j.succ = A i j :=
  rfl

private theorem liftFinSucc_one {k : ℕ} :
    liftFinSucc (1 : Matrix (Fin k) (Fin k) ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftFinSucc_zero_zero]
  · simp [liftFinSucc_zero_succ, (Fin.succ_ne_zero j').symm]
  · simp [liftFinSucc_succ_zero]
  · simp [liftFinSucc_succ_succ, Matrix.one_apply]

private theorem liftFinSucc_conjTranspose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    (liftFinSucc A)ᴴ = liftFinSucc Aᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftFinSucc, Matrix.conjTranspose_apply]

private theorem liftFinSucc_mul {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSucc A * liftFinSucc B = liftFinSucc (A * B) := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_zero_zero, liftFinSucc_zero_succ,
      liftFinSucc_succ_zero, liftFinSucc_succ_succ]

private theorem liftFinSucc_mem_unitary {k : ℕ} {U : Matrix (Fin k) (Fin k) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) :
    liftFinSucc U ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [liftFinSucc_conjTranspose, liftFinSucc_mul, liftFinSucc_mul, hU.1, hU.2, liftFinSucc_one]
  exact ⟨rfl, rfl⟩

private theorem reindex_mem_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {U : Matrix m m ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix m m ℍ[ℝ])) :
    Matrix.reindex e e U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  constructor
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.1, Matrix.submatrix_one_equiv]
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.2, Matrix.submatrix_one_equiv]

/-! ### Zhang's skew-Hermitian spectral theorem -/

section SkewHermitianSpectral

/-- **Nonnegative pure-imaginary unit right eigenpair of a quaternionic skew-Hermitian matrix**:
every skew-Hermitian matrix $S \in M_n(\mathbb{H})$ on a nonempty finite index set admits a
nonnegative real scalar $s \ge 0$ and a unit vector $v \in \mathbb{H}^n$ satisfying $v^* v = 1$
and $S v = v (s \mathbf{i})$. -/
theorem exists_nonneg_imI_eigenpair_of_conjTranspose_eq_neg {n : Type*} [Fintype n] [Nonempty n]
    {S : Matrix n n ℍ[ℝ]} (hS : Sᴴ = -S) :
    ∃ (s : ℝ) (v : n → ℍ[ℝ]),
      0 ≤ s ∧ star v ⬝ᵥ v = 1 ∧ S *ᵥ v = fun k ↦ v k * (⟨0, s, 0, 0⟩ : ℍ[ℝ]) := by
  classical
  have hCS : (quatToComplex S)ᴴ = -quatToComplex S := by
    rw [← quatToComplex_conjTranspose, hS, quatToComplex_neg]
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := (-Complex.I) • quatToComplex S
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [M, Matrix.conjTranspose_smul, hCS]
  let i₀ : n := Classical.arbitrary n
  let μ : ℝ := hM.eigenvalues (Sum.inl i₀)
  let e : EuclideanSpace ℂ (n ⊕ n) := hM.eigenvectorBasis (Sum.inl i₀)
  let w : n ⊕ n → ℂ := ⇑e
  let v : n → ℍ[ℝ] := (Quaternion.vecToComplex n).symm w
  have hw_eigM : M *ᵥ w = (μ : ℂ) • w := by
    simpa [RCLike.real_smul_eq_coe_smul] using hM.mulVec_eigenvectorBasis (Sum.inl i₀)
  have hw_eigS : quatToComplex S *ᵥ w = (Complex.I * (μ : ℂ)) • w := by
    calc
      quatToComplex S *ᵥ w = ((Complex.I * -Complex.I) : ℂ) • (quatToComplex S *ᵥ w) := by simp
      _ = Complex.I • (M *ᵥ w) := by
        rw [mul_smul]
        simp only [M, Matrix.smul_mulVec]
      _ = (Complex.I * (μ : ℂ)) • w := by rw [hw_eigM, smul_smul]
  have he_norm : ‖e‖ = 1 := hM.eigenvectorBasis.orthonormal.1 (Sum.inl i₀)
  have hw_re : (star w ⬝ᵥ w).re = 1 := by
    have hsq : ∑ t : n ⊕ n, ‖w t‖ ^ 2 = 1 := by
      have h := PiLp.norm_sq_eq_of_L2 (β := fun _ : n ⊕ n ↦ ℂ) e
      rw [he_norm, one_pow] at h
      exact h.symm
    rw [dotProduct, Complex.re_sum]
    have hterm : ∀ t : n ⊕ n, (star (w t) * w t).re = ‖w t‖ ^ 2 := fun t ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    simp_rw [Pi.star_apply, hterm]
    exact hsq
  have hv_unit : star v ⬝ᵥ v = 1 := by
    have hre : (star v ⬝ᵥ v).re = 1 := by
      rw [Quaternion.re_star_dotProduct, LinearEquiv.apply_symm_apply]
      exact hw_re
    rw [TauCeti.star_dotProduct_self_quaternion] at hre ⊢
    change (∑ k : n, Quaternion.normSq (v k)) = 1 at hre
    rw [hre, Quaternion.coe_one]
  have hv_eig : S *ᵥ v = fun k ↦ v k * (⟨0, μ, 0, 0⟩ : ℍ[ℝ]) := by
    have hIμ : Quaternion.ofComplex (Complex.I * (μ : ℂ)) = (⟨0, μ, 0, 0⟩ : ℍ[ℝ]) := by
      ext <;> simp
    apply (Quaternion.vecToComplex n).injective
    rw [vecToComplex_mulVec, LinearEquiv.apply_symm_apply, hw_eigS, ← hIμ,
      Quaternion.vecToComplex_mul_ofComplex, LinearEquiv.apply_symm_apply]
  by_cases hμ : 0 ≤ μ
  · exact ⟨μ, v, hμ, hv_unit, hv_eig⟩
  · let jQ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let vj : n → ℍ[ℝ] := fun k ↦ v k * jQ
    refine ⟨-μ, vj, by linarith, ?_, ?_⟩
    · have hjnorm : Quaternion.normSq jQ = 1 := by
        simp [jQ, Quaternion.normSq_def']
      rw [TauCeti.star_dotProduct_self_quaternion] at hv_unit ⊢
      have hsum : ∑ k : n, Quaternion.normSq (vj k) = ∑ k : n, Quaternion.normSq (v k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [vj, hjnorm]
      rw [hsum, hv_unit]
    · funext k
      have hmul_right : (S *ᵥ vj) k = (S *ᵥ v) k * jQ := by
        simp only [Matrix.mulVec, dotProduct, vj, Finset.sum_mul, mul_assoc]
      have hcomm : (⟨0, μ, 0, 0⟩ : ℍ[ℝ]) * jQ = jQ * (⟨0, -μ, 0, 0⟩ : ℍ[ℝ]) := by
        ext <;> simp [jQ]
      rw [hmul_right, congr_fun hv_eig k, mul_assoc, hcomm, ← mul_assoc]

private theorem exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI_fin :
    ∀ {k : ℕ} {S : Matrix (Fin k) (Fin k) ℍ[ℝ]}, Sᴴ = -S →
      ∃ (U : unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) (s : Fin k → ℝ),
        (∀ i, 0 ≤ s i) ∧ U.valᴴ * S * U.val = diagImI s
  | 0, _, _ => by
      refine ⟨1, Fin.elim0, fun i ↦ Fin.elim0 i, Matrix.ext fun i _ ↦ Fin.elim0 i⟩
  | k + 1, S, hS => by
      obtain ⟨s₀, v, hs₀, hv, hSv⟩ := exists_nonneg_imI_eigenpair_of_conjTranspose_eq_neg hS
      obtain ⟨U₁, hU₁⟩ := exists_quatUnitary_mulVec_single (0 : Fin (k + 1)) hv
      let e₀ : Fin (k + 1) → ℍ[ℝ] := Pi.single 0 1
      let S₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := U₁.valᴴ * S * U₁.val
      have hS₁ : S₁ᴴ = -S₁ := conjTranspose_mul_mul_eq_neg_of_conjTranspose_eq_neg hS U₁.val
      have hS₁0 : S₁ *ᵥ e₀ = fun i ↦ e₀ i * (⟨0, s₀, 0, 0⟩ : ℍ[ℝ]) := by
        have hmul_r : ∀ (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ])
            (x : Fin (k + 1) → ℍ[ℝ]) (q : ℍ[ℝ]),
            A *ᵥ (fun i ↦ x i * q) = fun i ↦ (A *ᵥ x) i * q := fun A x q ↦ by
          funext i
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
        calc
          S₁ *ᵥ e₀ = U₁.valᴴ *ᵥ (S *ᵥ (U₁.val *ᵥ e₀)) := by
            simp only [S₁, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = U₁.valᴴ *ᵥ (fun i ↦ v i * (⟨0, s₀, 0, 0⟩ : ℍ[ℝ])) := by rw [hU₁, hSv]
          _ = fun i ↦ (U₁.valᴴ *ᵥ v) i * (⟨0, s₀, 0, 0⟩ : ℍ[ℝ]) := hmul_r _ _ _
          _ = fun i ↦ (U₁.valᴴ *ᵥ (U₁.val *ᵥ e₀)) i * (⟨0, s₀, 0, 0⟩ : ℍ[ℝ]) := by
            rw [← hU₁]
          _ = fun i ↦ e₀ i * (⟨0, s₀, 0, 0⟩ : ℍ[ℝ]) := by
            rw [Matrix.mulVec_mulVec, conjTranspose_mul_self_of_unitary U₁, Matrix.one_mulVec]
      have hS₁_col0 : ∀ i : Fin (k + 1),
          S₁ i 0 = if i = 0 then (⟨0, s₀, 0, 0⟩ : ℍ[ℝ]) else 0 := fun i ↦ by
        have hi := congr_fun hS₁0 i
        rw [show e₀ = Pi.single (0 : Fin (k + 1)) (1 : ℍ[ℝ]) from rfl, Matrix.mulVec_single_one,
          Matrix.col_apply] at hi
        by_cases h0 : i = 0
        · subst h0
          simpa using hi
        · simpa [h0] using hi
      have hS₁_row0 : ∀ j : Fin (k + 1),
          S₁ 0 j = if j = 0 then (⟨0, s₀, 0, 0⟩ : ℍ[ℝ]) else 0 := fun j ↦ by
        have hskew : S₁ 0 j = -star (S₁ j 0) := by
          have := congr_fun₂ hS₁ j 0
          have h1 : star (S₁ 0 j) = -S₁ j 0 := by simpa [Matrix.conjTranspose_apply] using this
          have h2 := congrArg star h1
          simpa using h2
        rw [hskew, hS₁_col0 j]
        split_ifs
        · ext <;> simp
        · simp
      let S' : Matrix (Fin k) (Fin k) ℍ[ℝ] := S₁.submatrix Fin.succ Fin.succ
      have hS' : S'ᴴ = -S' := by
        rw [Matrix.conjTranspose_submatrix, hS₁]
        rfl
      obtain ⟨U', s', hs', hU'⟩ :=
        exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI_fin hS'
      let L : unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) :=
        ⟨liftFinSucc U'.val, liftFinSucc_mem_unitary U'.property⟩
      refine ⟨U₁ * L, Fin.cons s₀ s', ?_, ?_⟩
      · intro i
        exact Fin.cases hs₀ hs' i
      · have hconj : (U₁ * L).valᴴ * S * (U₁ * L).val = L.valᴴ * S₁ * L.val := by
          simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, S₁, Matrix.mul_assoc]
        rw [hconj]
        refine Matrix.ext fun i j ↦ ?_
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [L, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_conjTranspose,
            liftFinSucc_zero_zero, liftFinSucc_zero_succ, liftFinSucc_succ_zero, hS₁_col0]
        · simp [L, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_conjTranspose,
            liftFinSucc_zero_zero, liftFinSucc_zero_succ, hS₁_row0, (Fin.succ_ne_zero j').symm]
        · simp [L, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_conjTranspose,
            liftFinSucc_zero_zero, liftFinSucc_succ_zero, hS₁_col0]
        · have hij := congr_fun₂ hU' i' j'
          simpa [L, S', Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_conjTranspose,
            liftFinSucc_zero_zero, liftFinSucc_zero_succ, liftFinSucc_succ_zero,
            liftFinSucc_succ_succ] using hij

/-- **Zhang's skew-Hermitian spectral theorem (conjugation form)**: for every finite index set `n`
and every skew-Hermitian matrix $S \in M_n(\mathbb{H})$ ($S^* = -S$), there exist a quaternionic
unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ and a nonnegative real tuple $s : n \to \mathbb{R}$
such that $U^* S U = \mathrm{diag}(s\,\mathbf{i})$. -/
theorem exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℍ[ℝ]} (hS : Sᴴ = -S) :
    ∃ (U : unitary (Matrix n n ℍ[ℝ])) (s : n → ℝ),
      (∀ i, 0 ≤ s i) ∧ U.valᴴ * S * U.val = diagImI s := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Sfin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ] := Matrix.reindex e e S
  have hSfin : Sfinᴴ = -Sfin := by
    change (Matrix.reindex e e S)ᴴ = -Matrix.reindex e e S
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, hS]
    rfl
  obtain ⟨Ufin, sfin, hsfin, hdiag⟩ :=
    exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI_fin hSfin
  refine ⟨⟨Matrix.reindex e.symm e.symm Ufin.val, reindex_mem_unitary e.symm Ufin.property⟩, sfin
      ∘ e,
    fun i ↦ hsfin (e i), ?_⟩
  have hmul : (Matrix.reindex e.symm e.symm Ufin.val)ᴴ * S * Matrix.reindex e.symm e.symm Ufin.val =
      Matrix.reindex e.symm e.symm (Ufin.valᴴ * Sfin * Ufin.val) := by
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.reindex_apply]
    have hS' : S = Sfin.submatrix e e := Matrix.ext fun i j ↦ by simp [Sfin]
    conv_lhs => rw [hS']
    change (Ufin.valᴴ.submatrix e e * Sfin.submatrix e e) * Ufin.val.submatrix e e =
      (Ufin.valᴴ * Sfin * Ufin.val).submatrix e e
    rw [Matrix.submatrix_mul_equiv _ _ _ e, Matrix.submatrix_mul_equiv _ _ _ e]
  rw [hmul, hdiag, Matrix.reindex_apply]
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
    simp [hij, hne]

/-- **Zhang's skew-Hermitian spectral theorem (factorization form)**: for every finite index set `n`
and every skew-Hermitian matrix $S \in M_n(\mathbb{H})$ ($S^* = -S$), there exist a quaternionic
unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ and a nonnegative real tuple $s : n \to \mathbb{R}$
such that $S = U\,\mathrm{diag}(s\,\mathbf{i})\,U^*$. -/
theorem exists_quatUnitary_mul_diagImI_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℍ[ℝ]} (hS : Sᴴ = -S) :
    ∃ (U : unitary (Matrix n n ℍ[ℝ])) (s : n → ℝ),
      (∀ i, 0 ≤ s i) ∧ S = U.val * diagImI s * U.valᴴ := by
  obtain ⟨U, s, hs, hU⟩ := exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI hS
  refine ⟨U, s, hs, ?_⟩
  calc
    S = (U.val * U.valᴴ) * S * (U.val * U.valᴴ) := by
      rw [mul_conjTranspose_self_of_unitary U, Matrix.one_mul, Matrix.mul_one]
    _ = U.val * (U.valᴴ * S * U.val) * U.valᴴ := by simp only [Matrix.mul_assoc]
    _ = U.val * diagImI s * U.valᴴ := by rw [hU]

end SkewHermitianSpectral

/-! ### Cartesian decomposition and simultaneous normal form -/

section CartesianNormalForm

/-- **Cartesian unitary normal form for arbitrary square quaternionic matrices**: for every finite
index set `n` and every matrix $A \in M_n(\mathbb{H})$, there exist a quaternionic unitary matrix
$U \in \mathrm{U}_n(\mathbb{H})$, a quaternionic Hermitian matrix $H \in M_n(\mathbb{H})$, and a
nonnegative real tuple $s : n \to \mathbb{R}$ such that
$U^* A U = H + \mathrm{diag}(s\,\mathbf{i})$. -/
theorem exists_quatUnitary_hermitian_add_diagImI {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    ∃ (U : unitary (Matrix n n ℍ[ℝ])) (H : Matrix n n ℍ[ℝ]) (s : n → ℝ),
      H.IsHermitian ∧ (∀ i, 0 ≤ s i) ∧ U.valᴴ * A * U.val = H + diagImI s := by
  let H₀ : Matrix n n ℍ[ℝ] := ((2 : ℝ)⁻¹ : ℝ) • (A + Aᴴ)
  let S₀ : Matrix n n ℍ[ℝ] := ((2 : ℝ)⁻¹ : ℝ) • (A - Aᴴ)
  have hH₀ : H₀.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [H₀, add_comm]
  have hS₀ : S₀ᴴ = -S₀ := by
    refine Matrix.ext fun i j ↦ ?_
    ext <;> simp [S₀, Matrix.conjTranspose_apply] <;> ring
  have hsplit : A = H₀ + S₀ := by
    refine Matrix.ext fun i j ↦ ?_
    ext <;> simp [H₀, S₀, Matrix.conjTranspose_apply] <;> ring
  obtain ⟨U, s, hs, hU⟩ := exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI hS₀
  refine ⟨U, U.valᴴ * H₀ * U.val, s, isHermitian_conjTranspose_mul_mul U.val hH₀, hs, ?_⟩
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, hU]

end CartesianNormalForm

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: there exists a non-diagonal $2 \times 2$ quaternionic
skew-Hermitian matrix admitting a quaternionic unitary diagonalization into `Matrix.diagImI`. -/
theorem exists_skewHermitian_nondiag_quat_fin_two :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
      (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) (s : Fin 2 → ℝ),
      Sᴴ = -S ∧ S 0 1 ≠ 0 ∧ (∀ i, 0 ≤ s i) ∧ S = U.val * diagImI s * U.valᴴ := by
  let iQ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let jQ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let S : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun a b ↦
    if a = b then iQ else jQ
  have hS : Sᴴ = -S := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> ext <;> simp [S, iQ, jQ, Matrix.conjTranspose_apply]
  obtain ⟨U, s, hs, hfac⟩ := exists_quatUnitary_mul_diagImI_mul_conjTranspose hS
  refine ⟨S, U, s, hS, ?_, hs, hfac⟩
  intro h0
  have him := congrArg QuaternionAlgebra.imJ h0
  simp [S, jQ] at him

/-- Sharpness witness on `Fin 2`: there exists a $2 \times 2$ quaternionic matrix that is not
skew-Hermitian and cannot be written as $U\,\mathrm{diag}(s\,\mathbf{i})\,U^*$ for any unitary
$U \in \mathrm{U}_2(\mathbb{H})$ and $s : \mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem exists_not_skewHermitian_quat_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      Aᴴ ≠ -A ∧
      ∀ (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) (s : Fin 2 → ℝ),
        A ≠ U.val * diagImI s * U.valᴴ := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := 1
  have hnotS : Aᴴ ≠ -A := by
    intro hS
    have h00 := congrArg QuaternionAlgebra.re (congr_fun₂ hS 0 0)
    simp [A, Matrix.conjTranspose_apply] at h00
    linarith
  refine ⟨A, hnotS, fun U s hEq ↦ hnotS ?_⟩
  rw [hEq]
  have hskew : (U.val * diagImI s * U.valᴴ)ᴴ = -(U.val * diagImI s * U.valᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_diagImI,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  exact hskew

end Witnesses

end Matrix

end
