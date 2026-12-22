module

public import PaperLib.Analysis.Matrix.SpectralSet
public import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Operator

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Matrix Pencil Determinants, Coupled Sylvester Operators, and Field-of-Values Solvability

This module develops the algebraic and spectral theory of matrix pencil determinant polynomials,
the coupled generalized Sylvester operator $(X, Y) \mapsto (A_1 X + Y A_2, E_1 X + Y E_2)$, and
field-of-values (numerical-range) sufficient conditions for unique solvability over arbitrary
commutative rings, algebraically closed fields, $\mathbb{C}$, and $\mathbb{R}$:

1. **Matrix pencil determinant polynomials & Sylvester–Rosenblum spectral criteria**:
   `Matrix.pencilDetPoly` ($\det(A - X E) \in R[X]$), evaluation, constant-term, identity,
   transposition, functoriality, and multiplicativity APIs, the nonsingular reduction
   $\det(A - X E) = (-1)^{|n|} \det(E)\,\chi_{E^{-1} A}(X)$, coprimality invariance under
   nonsingular left factors, rank-one Sylvester eigenmatrix identities via `Matrix.vecMulVec`, and
   exact disjoint-spectrum characterizations of `IsCoprime A.charpoly B.charpoly` and
   `Function.Bijective (Matrix.sylvesterMap A B)` over algebraically closed fields, $\mathbb{C}$,
   and $\mathbb{R}$.
2. **Coupled generalized Sylvester operator**: `Matrix.coupledSylvesterLinearMap` sending
   $(X, Y) \mapsto (A_1 X + Y A_2, E_1 X + Y E_2)$ over any commutative semiring, exact Gaussian
   block elimination to `Matrix.sylvesterMap (E₁⁻¹ * A₁) (E₂⁻¹ * A₂)` when `IsUnit E₁` and
   `IsUnit E₂` over any commutative ring, bijectivity and coprimality equivalences, a five-way
   `List.TFAE` over fields, complex and real spectral disjointness equivalences, and the explicit
   `R`-linear isomorphism `Matrix.coupledSylvesterEquivOfIsCoprimeCharpoly`.
3. **Field-of-values disjointness & real-to-complex numerical-range projection**: complex
   disjoint-numerical-range solvability for `Matrix.sylvesterMap` and
   `Matrix.coupledSylvesterLinearMap`, convexity of the real numerical range
   (`Matrix.convex_numericalRange_real`), exact real-part projection
   $\mathrm{Re}(W_{\mathbb{C}}(A)) = W_{\mathbb{R}}(A)$ for real matrices
   (`Matrix.image_re_numericalRange_ofReal_eq_numericalRange`), preservation of numerical-range
   disjointness under complexification, and real Sylvester and coupled Sylvester unique
   solvability criteria.
4. **Concrete `[Nontrivial]` witnesses on `Fin 2`**: closed-form positive unique-solvability
   witness, shared-eigenvalue non-injectivity witness, and sharpness witness
   ($A = E_{0,1}$, $B = \frac{1}{4} I_2$) showing that disjointness of complex numerical ranges is
   sufficient but not necessary for unique solvability of `Matrix.sylvesterMap` and
   `Matrix.coupledSylvesterLinearMap`.

## Main declarations

* `Matrix.pencilDetPoly`, `Matrix.pencilDetPoly_def`, `Matrix.eval_pencilDetPoly`,
  `Matrix.coeff_zero_pencilDetPoly`, `Matrix.pencilDetPoly_one`,
  `Matrix.pencilDetPoly_mul_left`, `Matrix.pencilDetPoly_mul_right`,
  `Matrix.pencilDetPoly_eq_mul_charpoly`,
  `Matrix.isCoprime_pencilDetPoly_iff_isCoprime_charpoly`: matrix pencil determinant polynomial and
  nonsingular reduction to characteristic polynomials.
* `Matrix.sylvesterMap_vecMulVec`, `Matrix.sylvesterMap_vecMulVec_of_mulVec_eq_smul`,
  `Matrix.not_injective_sylvesterMap_of_mulVec_eq_smul`,
  `Matrix.isCoprime_charpoly_algClosed_iff_disjoint_spectrum`,
  `Matrix.isCoprime_charpoly_iff_disjoint_spectrum`,
  `Matrix.bijective_sylvesterMap_complex_iff_disjoint_spectrum`,
  `Matrix.isCoprime_charpoly_real_iff_disjoint_spectrum_complex`,
  `Matrix.bijective_sylvesterMap_real_iff_disjoint_spectrum_complex`: rank-one Sylvester
  eigenmatrices and exact spectral disjointness criteria.
* `Matrix.coupledSylvesterLinearMap`, `Matrix.coupledSylvesterLinearMap_def`,
  `Matrix.coupledSylvesterLinearMap_apply`, `Matrix.coupledSylvester_eq_iff_sylvester`,
  `Matrix.bijective_coupledSylvesterLinearMap_iff_bijective_sylvesterMap`,
  `Matrix.bijective_coupledSylvesterLinearMap_iff_isCoprime_charpoly`,
  `Matrix.bijective_coupledSylvesterLinearMap_iff_isCoprime_pencilDetPoly`,
  `Matrix.coupledSylvesterLinearMap_bijective_tfae`,
  `Matrix.coupledSylvesterLinearMap_bijective_complex_iff_disjoint_spectrum`,
  `Matrix.coupledSylvesterLinearMap_bijective_real_iff_disjoint_spectrum_complex`,
  `Matrix.coupledSylvesterEquivOfIsCoprimeCharpoly`,
  `Matrix.existsUnique_coupledSylvester_of_isCoprime_charpoly`,
  `Matrix.existsUnique_coupledSylvester_of_isCoprime_pencilDetPoly`: coupled generalized Sylvester
  operator, elimination equivalence, `List.TFAE`, and bundled linear isomorphism.
* `Matrix.bijective_sylvesterMap_of_disjoint_numericalRange`,
  `Matrix.convex_numericalRange_real`, `Matrix.ofReal_mem_numericalRange_map_ofReal`,
  `Matrix.image_re_numericalRange_ofReal_eq_numericalRange`,
  `Matrix.disjoint_numericalRange_ofReal_of_disjoint`,
  `Matrix.bijective_sylvesterMap_of_disjoint_numericalRange_complex`,
  `Matrix.bijective_sylvesterMap_of_disjoint_numericalRange_real`,
  `Matrix.bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange`,
  `Matrix.bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange_complex`,
  `Matrix.bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange_real`,
  `Matrix.existsUnique_coupledSylvester_of_disjoint_numericalRange_complex`: field-of-values
  spectral disjointness, real numerical-range projection, and unique solvability.
* `Matrix.existsUnique_coupledSylvester_two_neg_one_fin_two`,
  `Matrix.not_injective_coupledSylvesterLinearMap_one_one_fin_two`,
  `Matrix.not_disjoint_numericalRange_single_quarter_fin_two`,
  `Matrix.bijective_coupledSylvesterLinearMap_single_quarter_fin_two`,
  `Matrix.exists_coupledSylvester_fin_two_witnesses`: positive, negative, and sharpness witnesses
  on `Fin 2`.

## References

* Francesco Hrobat, Yuji Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of
  Isospectral Matrices*, arXiv:2602.22084 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Matrix pencil determinant polynomial & Sylvester–Rosenblum spectral criteria -/

section PencilDetPoly

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- The determinant polynomial `(A.map Polynomial.C - Polynomial.X • E.map Polynomial.C).det` of a
square matrix pencil `(A, E)` over a commutative ring `R`. -/
noncomputable def pencilDetPoly (A E : Matrix n n R) : Polynomial R :=
  (A.map Polynomial.C - (Polynomial.X : Polynomial R) • E.map Polynomial.C).det

/-- Definitional expansion of `Matrix.pencilDetPoly`. -/
theorem pencilDetPoly_def (A E : Matrix n n R) :
    pencilDetPoly A E =
      (A.map Polynomial.C - (Polynomial.X : Polynomial R) • E.map Polynomial.C).det := by
  rfl

/-- Evaluating `Matrix.pencilDetPoly A E` at `μ : R` yields `(A - μ • E).det`. -/
@[simp, grind =]
theorem eval_pencilDetPoly (A E : Matrix n n R) (μ : R) :
    (pencilDetPoly A E).eval μ = (A - μ • E).det := by
  rw [pencilDetPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]
  ring

/-- The constant coefficient of `Matrix.pencilDetPoly A E` is `A.det`. -/
@[simp, grind =]
theorem coeff_zero_pencilDetPoly (A E : Matrix n n R) :
    (pencilDetPoly A E).coeff 0 = A.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_pencilDetPoly, zero_smul, sub_zero]

/-- For `E = 1`, `Matrix.pencilDetPoly A 1` equals `(-1) ^ |n| * A.charpoly`. -/
@[simp, grind =]
theorem pencilDetPoly_one (A : Matrix n n R) :
    pencilDetPoly A 1 = (-1 : Polynomial R) ^ Fintype.card n * A.charpoly := by
  have hmat : A.map Polynomial.C -
      (Polynomial.X : Polynomial R) • (1 : Matrix n n R).map Polynomial.C = -A.charmatrix := by
    ext i j
    by_cases hij : i = j <;> simp [charmatrix, Matrix.scalar_apply, hij]
  rw [pencilDetPoly_def, hmat, det_neg, charpoly]

/-- For `E = 0`, `Matrix.pencilDetPoly A 0` is the constant polynomial `Polynomial.C A.det`. -/
@[simp, grind =]
theorem pencilDetPoly_zero_right (A : Matrix n n R) :
    pencilDetPoly A 0 = Polynomial.C A.det := by
  have hzero : (0 : Matrix n n R).map (Polynomial.C : R →+* Polynomial R) = 0 := by
    ext i j; simp
  rw [pencilDetPoly_def, hzero, smul_zero, sub_zero, ← RingHom.mapMatrix_apply, RingHom.map_det]

/-- For `A = 0`, `Matrix.pencilDetPoly 0 E` equals `(-Polynomial.X) ^ |n| * Polynomial.C E.det`. -/
@[simp, grind =]
theorem pencilDetPoly_zero_left (E : Matrix n n R) :
    pencilDetPoly 0 E = (-Polynomial.X : Polynomial R) ^ Fintype.card n * Polynomial.C E.det := by
  have hzero : (0 : Matrix n n R).map (Polynomial.C : R →+* Polynomial R) = 0 := by
    ext i j; simp
  have hneg : -((Polynomial.X : Polynomial R) • E.map Polynomial.C) =
      (-Polynomial.X : Polynomial R) • E.map Polynomial.C := by
    rw [neg_smul]
  rw [pencilDetPoly_def, hzero, zero_sub, hneg, det_smul, ← RingHom.mapMatrix_apply,
    RingHom.map_det]

/-- Transposing both `A` and `E` leaves `Matrix.pencilDetPoly` unchanged. -/
@[simp, grind =]
theorem pencilDetPoly_transpose (A E : Matrix n n R) :
    pencilDetPoly Aᵀ Eᵀ = pencilDetPoly A E := by
  have htr : Aᵀ.map Polynomial.C - (Polynomial.X : Polynomial R) • Eᵀ.map Polynomial.C =
      (A.map Polynomial.C - (Polynomial.X : Polynomial R) • E.map Polynomial.C)ᵀ := by
    ext i j; simp
  rw [pencilDetPoly_def, htr, det_transpose, ← pencilDetPoly_def]

/-- Functoriality of `Matrix.pencilDetPoly` along a ring homomorphism `φ : R →+* S`. -/
theorem map_pencilDetPoly {S : Type*} [CommRing S] (φ : R →+* S) (A E : Matrix n n R) :
    (pencilDetPoly A E).map φ = pencilDetPoly (A.map φ) (E.map φ) := by
  rw [pencilDetPoly_def, pencilDetPoly_def, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

/-- Left multiplicativity of `Matrix.pencilDetPoly`: multiplying both pencil matrices on the left
by `P` multiplies `pencilDetPoly` by `Polynomial.C P.det`. -/
theorem pencilDetPoly_mul_left (P A E : Matrix n n R) :
    pencilDetPoly (P * A) (P * E) = Polynomial.C P.det * pencilDetPoly A E := by
  have hmul : (P * A).map Polynomial.C - (Polynomial.X : Polynomial R) • (P * E).map Polynomial.C =
      P.map Polynomial.C *
        (A.map Polynomial.C - (Polynomial.X : Polynomial R) • E.map Polynomial.C) := by
    simp only [← RingHom.mapMatrix_apply (Polynomial.C : R →+* Polynomial R), map_mul,
      Matrix.mul_smul, Matrix.mul_sub]
  rw [pencilDetPoly_def, hmul, det_mul, ← RingHom.mapMatrix_apply, RingHom.map_det,
    ← pencilDetPoly_def]

/-- Right multiplicativity of `Matrix.pencilDetPoly`: multiplying both pencil matrices on the right
by `Q` multiplies `pencilDetPoly` by `Polynomial.C Q.det`. -/
theorem pencilDetPoly_mul_right (A E Q : Matrix n n R) :
    pencilDetPoly (A * Q) (E * Q) = pencilDetPoly A E * Polynomial.C Q.det := by
  have hmul : (A * Q).map Polynomial.C - (Polynomial.X : Polynomial R) • (E * Q).map Polynomial.C =
      (A.map Polynomial.C - (Polynomial.X : Polynomial R) • E.map Polynomial.C) *
        Q.map Polynomial.C := by
    simp only [← RingHom.mapMatrix_apply (Polynomial.C : R →+* Polynomial R), map_mul,
      Matrix.smul_mul, Matrix.sub_mul]
  rw [pencilDetPoly_def, hmul, det_mul, ← pencilDetPoly_def, ← RingHom.mapMatrix_apply,
    RingHom.map_det]

/-- When `E` is invertible (`IsUnit E`), `pencilDetPoly A E` factors as the unit scalar multiple
`(-1) ^ |n| * Polynomial.C E.det * (E⁻¹ * A).charpoly`. -/
theorem pencilDetPoly_eq_mul_charpoly {A E : Matrix n n R} (hE : IsUnit E) :
    pencilDetPoly A E =
      (-1 : Polynomial R) ^ Fintype.card n * Polynomial.C E.det * (E⁻¹ * A).charpoly := by
  have hdet : IsUnit E.det := (isUnit_iff_isUnit_det E).mp hE
  calc
    pencilDetPoly A E = pencilDetPoly (E * (E⁻¹ * A)) (E * 1) := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv E hdet, Matrix.one_mul, Matrix.mul_one]
    _ = Polynomial.C E.det * pencilDetPoly (E⁻¹ * A) 1 := pencilDetPoly_mul_left E (E⁻¹ * A) 1
    _ = (-1 : Polynomial R) ^ Fintype.card n * Polynomial.C E.det * (E⁻¹ * A).charpoly := by
      rw [pencilDetPoly_one]; ring

/-- When `E₁` and `E₂` are invertible over a commutative ring `R`, coprimality of the pencil
determinant polynomials `pencilDetPoly A₁ E₁` and `pencilDetPoly A₂ E₂` is equivalent to
coprimality of `(E₁⁻¹ * A₁).charpoly` and `(E₂⁻¹ * A₂).charpoly`. -/
theorem isCoprime_pencilDetPoly_iff_isCoprime_charpoly
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂) :
    IsCoprime (pencilDetPoly A₁ E₁) (pencilDetPoly A₂ E₂) ↔
      IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly := by
  have hu₁ : IsUnit ((-1 : Polynomial R) ^ Fintype.card m * Polynomial.C E₁.det) :=
    (isUnit_neg_one.pow _).mul (((isUnit_iff_isUnit_det E₁).mp hE₁).map Polynomial.C)
  have hu₂ : IsUnit ((-1 : Polynomial R) ^ Fintype.card n * Polynomial.C E₂.det) :=
    (isUnit_neg_one.pow _).mul (((isUnit_iff_isUnit_det E₂).mp hE₂).map Polynomial.C)
  rw [pencilDetPoly_eq_mul_charpoly hE₁, pencilDetPoly_eq_mul_charpoly hE₂,
    isCoprime_mul_unit_left_left hu₁, isCoprime_mul_unit_left_right hu₂]

end PencilDetPoly

section RankOneEigenmatrix

variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

/-- Action of `Matrix.sylvesterMap A B` on a rank-one outer product `Matrix.vecMulVec u v`:
`A * vecMulVec u v - vecMulVec u v * B = vecMulVec (A *ᵥ u) v - vecMulVec u (Bᵀ *ᵥ v)`. -/
theorem sylvesterMap_vecMulVec (A : Matrix m m R) (B : Matrix n n R) (u : m → R) (v : n → R) :
    sylvesterMap A B (vecMulVec u v) = vecMulVec (A *ᵥ u) v - vecMulVec u (Bᵀ *ᵥ v) := by
  ext i j
  simp only [sylvesterMap_apply, Matrix.sub_apply, Matrix.mul_apply, vecMulVec_apply, mulVec,
    dotProduct, transpose_apply]
  rw [Finset.sum_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc (A i k) (u k) (v j)).symm
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Rank-one Sylvester eigenmatrix identity: if `A *ᵥ u = α • u` and `Bᵀ *ᵥ v = β • v`, then
`sylvesterMap A B (vecMulVec u v) = (α - β) • vecMulVec u v`. -/
theorem sylvesterMap_vecMulVec_of_mulVec_eq_smul
    {A : Matrix m m R} {B : Matrix n n R} {u : m → R} {v : n → R} {α β : R}
    (hu : A *ᵥ u = α • u) (hv : Bᵀ *ᵥ v = β • v) :
    sylvesterMap A B (vecMulVec u v) = (α - β) • vecMulVec u v := by
  rw [sylvesterMap_vecMulVec, hu, hv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If `u` is a right eigenvector of `A` and `v` is a right eigenvector of `Bᵀ` for the same
eigenvalue `μ`, then `vecMulVec u v` lies in the kernel of `sylvesterMap A B`. -/
theorem sylvesterMap_vecMulVec_eq_zero_of_mulVec_eq_smul
    {A : Matrix m m R} {B : Matrix n n R} {u : m → R} {v : n → R} {μ : R}
    (hu : A *ᵥ u = μ • u) (hv : Bᵀ *ᵥ v = μ • v) :
    sylvesterMap A B (vecMulVec u v) = 0 := by
  rw [sylvesterMap_vecMulVec_of_mulVec_eq_smul hu hv, sub_self, zero_smul]

/-- Over a domain, if `A` and `Bᵀ` share an eigenvalue `μ` with nonzero right eigenvectors `u`
and `v`, then `Matrix.sylvesterMap A B` is not injective. -/
theorem not_injective_sylvesterMap_of_mulVec_eq_smul [NoZeroDivisors R]
    {A : Matrix m m R} {B : Matrix n n R} {u : m → R} {v : n → R} {μ : R}
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) (hu : A *ᵥ u = μ • u) (hv : Bᵀ *ᵥ v = μ • v) :
    ¬ Function.Injective (sylvesterMap A B) := by
  intro hinj
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
  have hzero : vecMulVec u v = 0 := hinj <| by
    rw [sylvesterMap_vecMulVec_eq_zero_of_mulVec_eq_smul hu hv, map_zero]
  have hij : u i * v j = 0 := by simpa [vecMulVec_apply] using congr_fun₂ hzero i j
  exact mul_ne_zero hi hj hij

end RankOneEigenmatrix

section SpectralSylvester

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Over an algebraically closed field `K`, the characteristic polynomials of `A` and `B` are
coprime if and only if `spectrum K A` and `spectrum K B` are disjoint. -/
theorem isCoprime_charpoly_algClosed_iff_disjoint_spectrum {K : Type*} [Field K] [IsAlgClosed K]
    {A : Matrix m m K} {B : Matrix n n K} :
    IsCoprime A.charpoly B.charpoly ↔ Disjoint (spectrum K A) (spectrum K B) := by
  rw [Set.disjoint_left]
  refine ⟨fun ⟨u, v, huv⟩ μ hμA hμB ↦ ?_, fun hdisj ↦ ?_⟩
  · have hrA : A.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμA
    have hrB : B.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμB
    have h01 : (0 : K) = 1 := by
      simpa [hrA, hrB] using congrArg (Polynomial.eval μ) huv
    exact zero_ne_one h01
  · refine EuclideanDomain.isCoprime_of_dvd
      (fun ⟨hA0, _⟩ ↦ A.charpoly_monic.ne_zero hA0) fun z hz_nu hz_ne hzA hzB ↦ ?_
    have hz_deg : z.degree ≠ 0 := mt Polynomial.isUnit_iff_degree_eq_zero.mpr hz_nu
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root z hz_deg
    have hμA : μ ∈ spectrum K A := mem_spectrum_iff_isRoot_charpoly.mpr
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hzA hμ)
    have hμB : μ ∈ spectrum K B := mem_spectrum_iff_isRoot_charpoly.mpr
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hzB hμ)
    exact hdisj hμA hμB

/-- Over an algebraically closed field `K`, `Matrix.sylvesterMap A B` is bijective if and only if
`spectrum K A` and `spectrum K B` are disjoint. -/
theorem bijective_sylvesterMap_algClosed_iff_disjoint_spectrum
    {K : Type*} [Field K] [IsAlgClosed K] {A : Matrix m m K} {B : Matrix n n K} :
    Function.Bijective (sylvesterMap A B) ↔ Disjoint (spectrum K A) (spectrum K B) :=
  (bijective_sylvesterMap_iff_isCoprime_charpoly A B).trans
    isCoprime_charpoly_algClosed_iff_disjoint_spectrum

/-- Over `ℂ`, `A.charpoly` and `B.charpoly` are coprime in `Polynomial ℂ` if and only if
`spectrum ℂ A` and `spectrum ℂ B` are disjoint. -/
theorem isCoprime_charpoly_iff_disjoint_spectrum {A : Matrix m m ℂ} {B : Matrix n n ℂ} :
    IsCoprime A.charpoly B.charpoly ↔ Disjoint (spectrum ℂ A) (spectrum ℂ B) :=
  isCoprime_charpoly_algClosed_iff_disjoint_spectrum

/-- **Complex Sylvester–Rosenblum theorem**: for `A : Matrix m m ℂ` and `B : Matrix n n ℂ`,
`Matrix.sylvesterMap A B` is bijective if and only if `Disjoint (spectrum ℂ A) (spectrum ℂ B)`. -/
theorem bijective_sylvesterMap_complex_iff_disjoint_spectrum
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} :
    Function.Bijective (sylvesterMap A B) ↔ Disjoint (spectrum ℂ A) (spectrum ℂ B) :=
  bijective_sylvesterMap_algClosed_iff_disjoint_spectrum

/-- Over `ℝ`, `A.charpoly` and `B.charpoly` are coprime in `Polynomial ℝ` if and only if the
complexified spectra `spectrum ℂ (A.map Complex.ofReal)` and `spectrum ℂ (B.map Complex.ofReal)`
are disjoint. -/
theorem isCoprime_charpoly_real_iff_disjoint_spectrum_complex
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} :
    IsCoprime A.charpoly B.charpoly ↔
      Disjoint (spectrum ℂ (A.map Complex.ofReal)) (spectrum ℂ (B.map Complex.ofReal)) := by
  rw [← Polynomial.isCoprime_map (f := Complex.ofRealHom),
    ← A.charpoly_map Complex.ofRealHom, ← B.charpoly_map Complex.ofRealHom]
  exact isCoprime_charpoly_iff_disjoint_spectrum

/-- **Real Sylvester–Rosenblum spectral theorem**: for `A : Matrix m m ℝ` and `B : Matrix n n ℝ`,
`Matrix.sylvesterMap A B` is bijective on `Matrix m n ℝ` if and only if the complex spectra of
`A.map Complex.ofReal` and `B.map Complex.ofReal` are disjoint. -/
theorem bijective_sylvesterMap_real_iff_disjoint_spectrum_complex
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} :
    Function.Bijective (sylvesterMap A B) ↔
      Disjoint (spectrum ℂ (A.map Complex.ofReal)) (spectrum ℂ (B.map Complex.ofReal)) :=
  (bijective_sylvesterMap_iff_isCoprime_charpoly A B).trans
    isCoprime_charpoly_real_iff_disjoint_spectrum_complex

end SpectralSylvester

/-! ### 2. Coupled generalized Sylvester operator & Gaussian block elimination -/

section CoupledSylvesterSemiring

variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]

/-- The coupled generalized Sylvester linear operator
`(X, Y) ↦ (A₁ * X + Y * A₂, E₁ * X + Y * E₂)` on `Matrix m n R × Matrix m n R` over a commutative
semiring `R`. -/
def coupledSylvesterLinearMap (A₁ E₁ : Matrix m m R) (A₂ E₂ : Matrix n n R) :
    Matrix m n R × Matrix m n R →ₗ[R] Matrix m n R × Matrix m n R where
  toFun XY := (A₁ * XY.1 + XY.2 * A₂, E₁ * XY.1 + XY.2 * E₂)
  map_add' XY₁ XY₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul] <;>
      exact add_add_add_comm _ _ _ _
  map_smul' c XY := by
    ext <;> simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional expansion of `Matrix.coupledSylvesterLinearMap`. -/
theorem coupledSylvesterLinearMap_def (A₁ E₁ : Matrix m m R) (A₂ E₂ : Matrix n n R) :
    coupledSylvesterLinearMap A₁ E₁ A₂ E₂ =
      { toFun := fun XY ↦ (A₁ * XY.1 + XY.2 * A₂, E₁ * XY.1 + XY.2 * E₂)
        map_add' := fun _ _ ↦ by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul] <;>
            exact add_add_add_comm _ _ _ _
        map_smul' := fun _ _ ↦ by ext <;> simp [Matrix.mul_smul, Matrix.smul_mul] } := by
  rfl

/-- Applying `Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` to `XY` returns
`(A₁ * XY.1 + XY.2 * A₂, E₁ * XY.1 + XY.2 * E₂)`. -/
@[simp, grind =]
theorem coupledSylvesterLinearMap_apply (A₁ E₁ : Matrix m m R) (A₂ E₂ : Matrix n n R)
    (XY : Matrix m n R × Matrix m n R) :
    coupledSylvesterLinearMap A₁ E₁ A₂ E₂ XY =
      (A₁ * XY.1 + XY.2 * A₂, E₁ * XY.1 + XY.2 * E₂) := by
  rfl

/-- When all four coefficient matrices vanish, `Matrix.coupledSylvesterLinearMap` is `0`. -/
@[simp, grind =]
theorem coupledSylvesterLinearMap_zero :
    coupledSylvesterLinearMap
      (0 : Matrix m m R) (0 : Matrix m m R) (0 : Matrix n n R) (0 : Matrix n n R) = 0 := by
  ext XY <;> simp

end CoupledSylvesterSemiring

section CoupledSylvesterCommRing

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- **Gaussian block elimination for coupled generalized Sylvester systems**: when `IsUnit E₁` and
`IsUnit E₂` over a commutative ring `R`, the coupled system
`A₁ * X + Y * A₂ = F₁ ∧ E₁ * X + Y * E₂ = F₂` is equivalent to the standard Sylvester equation
`(E₁⁻¹ * A₁) * X - X * (E₂⁻¹ * A₂) = E₁⁻¹ * (F₁ - F₂ * E₂⁻¹ * A₂)` together with the explicit
back-substitution `Y = (F₂ - E₁ * X) * E₂⁻¹`. -/
theorem coupledSylvester_eq_iff_sylvester {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R}
    (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂) {X Y F₁ F₂ : Matrix m n R} :
    (A₁ * X + Y * A₂ = F₁ ∧ E₁ * X + Y * E₂ = F₂) ↔
      (E₁⁻¹ * A₁) * X - X * (E₂⁻¹ * A₂) = E₁⁻¹ * (F₁ - F₂ * E₂⁻¹ * A₂) ∧
        Y = (F₂ - E₁ * X) * E₂⁻¹ := by
  have hdet₁ : IsUnit E₁.det := (isUnit_iff_isUnit_det E₁).mp hE₁
  have hdet₂ : IsUnit E₂.det := (isUnit_iff_isUnit_det E₂).mp hE₂
  have hY_iff : E₁ * X + Y * E₂ = F₂ ↔ Y = (F₂ - E₁ * X) * E₂⁻¹ := by
    constructor
    · intro h2
      have hYE : Y * E₂ = F₂ - E₁ * X := eq_sub_iff_add_eq'.mpr h2
      calc
        Y = Y * (E₂ * E₂⁻¹) := by rw [mul_nonsing_inv E₂ hdet₂, Matrix.mul_one]
        _ = (Y * E₂) * E₂⁻¹ := (Matrix.mul_assoc Y E₂ E₂⁻¹).symm
        _ = (F₂ - E₁ * X) * E₂⁻¹ := by rw [hYE]
    · intro hY
      have hYE : Y * E₂ = F₂ - E₁ * X := by
        rw [hY, Matrix.mul_assoc, nonsing_inv_mul E₂ hdet₂, Matrix.mul_one]
      exact eq_sub_iff_add_eq'.mp hYE
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hs, hY⟩ ↦ ?_⟩
  · have hY : Y = (F₂ - E₁ * X) * E₂⁻¹ := hY_iff.mp h2
    refine ⟨?_, hY⟩
    have hsub : A₁ * X - E₁ * (X * (E₂⁻¹ * A₂)) = F₁ - F₂ * E₂⁻¹ * A₂ := by
      have h1' : A₁ * X + (F₂ * E₂⁻¹ * A₂ - E₁ * (X * (E₂⁻¹ * A₂))) = F₁ := by
        simpa [hY, Matrix.sub_mul, Matrix.mul_assoc] using h1
      calc
        A₁ * X - E₁ * (X * (E₂⁻¹ * A₂)) =
            A₁ * X + (F₂ * E₂⁻¹ * A₂ - E₁ * (X * (E₂⁻¹ * A₂))) - F₂ * E₂⁻¹ * A₂ := by abel
        _ = F₁ - F₂ * E₂⁻¹ * A₂ := by rw [h1']
    calc
      (E₁⁻¹ * A₁) * X - X * (E₂⁻¹ * A₂)
        = E₁⁻¹ * (A₁ * X) - (E₁⁻¹ * E₁) * (X * (E₂⁻¹ * A₂)) := by
            rw [Matrix.mul_assoc, nonsing_inv_mul E₁ hdet₁, Matrix.one_mul]
      _ = E₁⁻¹ * (A₁ * X - E₁ * (X * (E₂⁻¹ * A₂))) := by
            rw [Matrix.mul_sub, Matrix.mul_assoc]
      _ = E₁⁻¹ * (F₁ - F₂ * E₂⁻¹ * A₂) := by rw [hsub]
  · refine ⟨?_, hY_iff.mpr hY⟩
    have hsub : A₁ * X - E₁ * (X * (E₂⁻¹ * A₂)) = F₁ - F₂ * E₂⁻¹ * A₂ := by
      calc
        A₁ * X - E₁ * (X * (E₂⁻¹ * A₂))
          = (E₁ * E₁⁻¹) * (A₁ * X) - E₁ * (X * (E₂⁻¹ * A₂)) := by
              rw [mul_nonsing_inv E₁ hdet₁, Matrix.one_mul]
        _ = E₁ * ((E₁⁻¹ * A₁) * X - X * (E₂⁻¹ * A₂)) := by
              simp only [Matrix.mul_sub, Matrix.mul_assoc]
        _ = E₁ * (E₁⁻¹ * (F₁ - F₂ * E₂⁻¹ * A₂)) := by rw [hs]
        _ = F₁ - F₂ * E₂⁻¹ * A₂ := by
              rw [← Matrix.mul_assoc, mul_nonsing_inv E₁ hdet₁, Matrix.one_mul]
    calc
      A₁ * X + Y * A₂
        = A₁ * X + (F₂ * E₂⁻¹ * A₂ - E₁ * (X * (E₂⁻¹ * A₂))) := by
            simp only [hY, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (A₁ * X - E₁ * (X * (E₂⁻¹ * A₂))) + F₂ * E₂⁻¹ * A₂ := by abel
      _ = F₁ := by rw [hsub, sub_add_cancel]

/-- Over any commutative ring `R`, when `IsUnit E₁` and `IsUnit E₂`, bijectivity of
`Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is equivalent to bijectivity of
`Matrix.sylvesterMap (E₁⁻¹ * A₁) (E₂⁻¹ * A₂)`. -/
theorem bijective_coupledSylvesterLinearMap_iff_bijective_sylvesterMap
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂) :
    Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂) ↔
      Function.Bijective (sylvesterMap (E₁⁻¹ * A₁) (E₂⁻¹ * A₂)) := by
  have hdet₁ : IsUnit E₁.det := (isUnit_iff_isUnit_det E₁).mp hE₁
  rw [Function.bijective_iff_existsUnique, Function.bijective_iff_existsUnique]
  constructor
  · intro hcoup C
    obtain ⟨⟨X₀, Y₀⟩, hXY₀, huniq⟩ := hcoup (E₁ * C, 0)
    have hElim₀ : sylvesterMap (E₁⁻¹ * A₁) (E₂⁻¹ * A₂) X₀ = C ∧ Y₀ = (0 - E₁ * X₀) * E₂⁻¹ := by
      have hpair : A₁ * X₀ + Y₀ * A₂ = E₁ * C ∧ E₁ * X₀ + Y₀ * E₂ = 0 := Prod.ext_iff.mp hXY₀
      have hiff := (coupledSylvester_eq_iff_sylvester hE₁ hE₂).mp hpair
      rwa [Matrix.zero_mul, Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc E₁⁻¹ E₁ C,
        nonsing_inv_mul E₁ hdet₁, Matrix.one_mul, ← sylvesterMap_apply] at hiff
    refine ⟨X₀, hElim₀.1, fun X hX ↦ ?_⟩
    have hpairX : coupledSylvesterLinearMap A₁ E₁ A₂ E₂ (X, (0 - E₁ * X) * E₂⁻¹) = (E₁ * C, 0) := by
      rw [coupledSylvesterLinearMap_apply, Prod.ext_iff, coupledSylvester_eq_iff_sylvester hE₁ hE₂]
      refine ⟨?_, rfl⟩
      dsimp only at hX ⊢
      rw [Matrix.zero_mul, Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc E₁⁻¹ E₁ C,
        nonsing_inv_mul E₁ hdet₁, Matrix.one_mul, ← sylvesterMap_apply]
      exact hX
    exact congrArg Prod.fst (huniq _ hpairX)
  · rintro hsylv ⟨F₁, F₂⟩
    obtain ⟨X₀, hX₀, huniqX⟩ := hsylv (E₁⁻¹ * (F₁ - F₂ * E₂⁻¹ * A₂))
    refine ⟨(X₀, (F₂ - E₁ * X₀) * E₂⁻¹), ?_, ?_⟩
    · dsimp only
      rw [coupledSylvesterLinearMap_apply, Prod.ext_iff, coupledSylvester_eq_iff_sylvester hE₁ hE₂]
      exact ⟨by simpa only [sylvesterMap_apply] using hX₀, rfl⟩
    · rintro ⟨X, Y⟩ hXY
      rw [coupledSylvesterLinearMap_apply, Prod.ext_iff,
        coupledSylvester_eq_iff_sylvester hE₁ hE₂] at hXY
      have hX_eq : X = X₀ := huniqX X (by simpa only [sylvesterMap_apply] using hXY.1)
      subst hX_eq
      exact Prod.ext rfl hXY.2

/-- Over any commutative ring `R`, when `IsUnit E₁` and `IsUnit E₂`, bijectivity of
`Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is equivalent to coprimality of
`(E₁⁻¹ * A₁).charpoly` and `(E₂⁻¹ * A₂).charpoly`. -/
theorem bijective_coupledSylvesterLinearMap_iff_isCoprime_charpoly
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂) :
    Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂) ↔
      IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly :=
  (bijective_coupledSylvesterLinearMap_iff_bijective_sylvesterMap hE₁ hE₂).trans
    (bijective_sylvesterMap_iff_isCoprime_charpoly (E₁⁻¹ * A₁) (E₂⁻¹ * A₂))

/-- Over any commutative ring `R`, when `IsUnit E₁` and `IsUnit E₂`, bijectivity of
`Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is equivalent to coprimality of
`pencilDetPoly A₁ E₁` and `pencilDetPoly A₂ E₂`. -/
theorem bijective_coupledSylvesterLinearMap_iff_isCoprime_pencilDetPoly
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂) :
    Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂) ↔
      IsCoprime (pencilDetPoly A₁ E₁) (pencilDetPoly A₂ E₂) :=
  (bijective_coupledSylvesterLinearMap_iff_isCoprime_charpoly hE₁ hE₂).trans
    (isCoprime_pencilDetPoly_iff_isCoprime_charpoly hE₁ hE₂).symm

private noncomputable def coupledSylvesterInvLinearMap
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R}
    (hcop : IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly) :
    Matrix m n R × Matrix m n R →ₗ[R] Matrix m n R × Matrix m n R :=
  let S := sylvesterEquivOfIsCoprimeCharpoly (E₁⁻¹ * A₁) (E₂⁻¹ * A₂) hcop
  let rhsMap : Matrix m n R × Matrix m n R →ₗ[R] Matrix m n R :=
    mulLeftLinearMap n R E₁⁻¹ ∘ₗ
      (LinearMap.fst R (Matrix m n R) (Matrix m n R) -
        mulRightLinearMap m R (E₂⁻¹ * A₂) ∘ₗ LinearMap.snd R (Matrix m n R) (Matrix m n R))
  let xMap : Matrix m n R × Matrix m n R →ₗ[R] Matrix m n R := S.symm.toLinearMap ∘ₗ rhsMap
  let yMap : Matrix m n R × Matrix m n R →ₗ[R] Matrix m n R :=
    mulRightLinearMap m R E₂⁻¹ ∘ₗ
      (LinearMap.snd R (Matrix m n R) (Matrix m n R) - mulLeftLinearMap n R E₁ ∘ₗ xMap)
  xMap.prod yMap

/-- **Explicit coupled generalized Sylvester linear equivalence** over any commutative ring `R`:
when `IsUnit E₁`, `IsUnit E₂`, and `IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly`,
`Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is an `R`-linear automorphism of
`Matrix m n R × Matrix m n R` whose inverse eliminates `Y` via
`Matrix.sylvesterEquivOfIsCoprimeCharpoly`. -/
noncomputable def coupledSylvesterEquivOfIsCoprimeCharpoly
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hcop : IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly) :
    (Matrix m n R × Matrix m n R) ≃ₗ[R] (Matrix m n R × Matrix m n R) :=
  LinearEquiv.ofLinearMap (coupledSylvesterLinearMap A₁ E₁ A₂ E₂)
    (coupledSylvesterInvLinearMap hcop)
    (by
      apply LinearMap.ext; rintro ⟨F₁, F₂⟩
      let S := sylvesterEquivOfIsCoprimeCharpoly (E₁⁻¹ * A₁) (E₂⁻¹ * A₂) hcop
      let X := S.symm (E₁⁻¹ * (F₁ - F₂ * E₂⁻¹ * A₂))
      have hinv : coupledSylvesterInvLinearMap hcop (F₁, F₂) = (X, (F₂ - E₁ * X) * E₂⁻¹) := by
        simp [coupledSylvesterInvLinearMap, X, S, Matrix.mul_assoc]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hinv, coupledSylvesterLinearMap_apply,
        Prod.ext_iff]
      rw [coupledSylvester_eq_iff_sylvester hE₁ hE₂]
      refine ⟨?_, rfl⟩
      simpa only [← sylvesterEquivOfIsCoprimeCharpoly_apply _ _ hcop] using
        S.apply_symm_apply (E₁⁻¹ * (F₁ - F₂ * E₂⁻¹ * A₂)))
    (by
      apply LinearMap.ext; rintro ⟨X, Y⟩
      let S := sylvesterEquivOfIsCoprimeCharpoly (E₁⁻¹ * A₁) (E₂⁻¹ * A₂) hcop
      have hfwd := (coupledSylvester_eq_iff_sylvester hE₁ hE₂
        (F₁ := A₁ * X + Y * A₂) (F₂ := E₁ * X + Y * E₂)).mp ⟨rfl, rfl⟩
      have hSX : S.symm (E₁⁻¹ * (A₁ * X + Y * A₂ - (E₁ * X + Y * E₂) * E₂⁻¹ * A₂)) = X := by
        rw [← hfwd.1, ← sylvesterEquivOfIsCoprimeCharpoly_apply (E₁⁻¹ * A₁) (E₂⁻¹ * A₂) hcop X]
        exact S.symm_apply_apply X
      have hdet₂ : IsUnit E₂.det := (isUnit_iff_isUnit_det E₂).mp hE₂
      have hinv : coupledSylvesterInvLinearMap hcop (A₁ * X + Y * A₂, E₁ * X + Y * E₂) =
          (X, Y) := by
        refine Prod.ext ?_ ?_
        · simp [coupledSylvesterInvLinearMap, S, hSX]
        · have h2 : (coupledSylvesterInvLinearMap hcop (A₁ * X + Y * A₂, E₁ * X + Y * E₂)).2 =
              Y * E₂ * E₂⁻¹ := by
            simp [coupledSylvesterInvLinearMap, S, hSX]
          rw [h2, Matrix.mul_assoc Y E₂ E₂⁻¹, mul_nonsing_inv E₂ hdet₂, Matrix.mul_one]
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, coupledSylvesterLinearMap_apply]
        using hinv)

/-- Underlying linear map of `Matrix.coupledSylvesterEquivOfIsCoprimeCharpoly`. -/
theorem coupledSylvesterEquivOfIsCoprimeCharpoly_def
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hcop : IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly) :
    (coupledSylvesterEquivOfIsCoprimeCharpoly hE₁ hE₂ hcop).toLinearMap =
      coupledSylvesterLinearMap A₁ E₁ A₂ E₂ := by
  rfl

/-- Forward evaluation of `Matrix.coupledSylvesterEquivOfIsCoprimeCharpoly`. -/
@[simp, grind =]
theorem coupledSylvesterEquivOfIsCoprimeCharpoly_apply
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hcop : IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly)
    (XY : Matrix m n R × Matrix m n R) :
    coupledSylvesterEquivOfIsCoprimeCharpoly hE₁ hE₂ hcop XY =
      (A₁ * XY.1 + XY.2 * A₂, E₁ * XY.1 + XY.2 * E₂) := by
  rfl

/-- First component of `(Matrix.coupledSylvesterEquivOfIsCoprimeCharpoly hE₁ hE₂ hcop).symm`. -/
@[simp, grind =]
theorem coupledSylvesterEquivOfIsCoprimeCharpoly_symm_fst
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hcop : IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly)
    (FG : Matrix m n R × Matrix m n R) :
    ((coupledSylvesterEquivOfIsCoprimeCharpoly hE₁ hE₂ hcop).symm FG).1 =
      (sylvesterEquivOfIsCoprimeCharpoly (E₁⁻¹ * A₁) (E₂⁻¹ * A₂) hcop).symm
        (E₁⁻¹ * (FG.1 - FG.2 * E₂⁻¹ * A₂)) := by
  simp [coupledSylvesterEquivOfIsCoprimeCharpoly, coupledSylvesterInvLinearMap, Matrix.mul_assoc]

/-- Second component of `(Matrix.coupledSylvesterEquivOfIsCoprimeCharpoly hE₁ hE₂ hcop).symm`. -/
@[simp, grind =]
theorem coupledSylvesterEquivOfIsCoprimeCharpoly_symm_snd
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hcop : IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly)
    (FG : Matrix m n R × Matrix m n R) :
    ((coupledSylvesterEquivOfIsCoprimeCharpoly hE₁ hE₂ hcop).symm FG).2 =
      (FG.2 - E₁ * ((coupledSylvesterEquivOfIsCoprimeCharpoly hE₁ hE₂ hcop).symm FG).1) * E₂⁻¹ := by
  simp [coupledSylvesterEquivOfIsCoprimeCharpoly, coupledSylvesterInvLinearMap]

/-- Unique solvability of the coupled generalized Sylvester system over any commutative ring `R`
under `IsUnit E₁`, `IsUnit E₂`, and `IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly`. -/
theorem existsUnique_coupledSylvester_of_isCoprime_charpoly
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hcop : IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly) (F₁ F₂ : Matrix m n R) :
    ∃! XY : Matrix m n R × Matrix m n R,
      A₁ * XY.1 + XY.2 * A₂ = F₁ ∧ E₁ * XY.1 + XY.2 * E₂ = F₂ := by
  have h := (coupledSylvesterEquivOfIsCoprimeCharpoly hE₁ hE₂ hcop).bijective.existsUnique (F₁, F₂)
  simpa only [coupledSylvesterEquivOfIsCoprimeCharpoly_apply, Prod.ext_iff] using h

/-- Unique solvability of the coupled generalized Sylvester system over any commutative ring `R`
under `IsUnit E₁`, `IsUnit E₂`, and `IsCoprime (pencilDetPoly A₁ E₁) (pencilDetPoly A₂ E₂)`. -/
theorem existsUnique_coupledSylvester_of_isCoprime_pencilDetPoly
    {A₁ E₁ : Matrix m m R} {A₂ E₂ : Matrix n n R} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hcop : IsCoprime (pencilDetPoly A₁ E₁) (pencilDetPoly A₂ E₂)) (F₁ F₂ : Matrix m n R) :
    ∃! XY : Matrix m n R × Matrix m n R,
      A₁ * XY.1 + XY.2 * A₂ = F₁ ∧ E₁ * XY.1 + XY.2 * E₂ = F₂ :=
  existsUnique_coupledSylvester_of_isCoprime_charpoly hE₁ hE₂
    ((isCoprime_pencilDetPoly_iff_isCoprime_charpoly hE₁ hE₂).mp hcop) F₁ F₂

end CoupledSylvesterCommRing

section CoupledSylvesterField

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K]

/-- **Five-way equivalence for coupled generalized Sylvester operators** over any field `K`: when
`IsUnit E₁` and `IsUnit E₂`, bijectivity, universal unique solvability, injectivity, coprimality
of `(E₁⁻¹ * A₁).charpoly` and `(E₂⁻¹ * A₂).charpoly`, and coprimality of `pencilDetPoly A₁ E₁`
and `pencilDetPoly A₂ E₂` are all equivalent. -/
theorem coupledSylvesterLinearMap_bijective_tfae
    {A₁ E₁ : Matrix m m K} {A₂ E₂ : Matrix n n K} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂) :
    List.TFAE
      [Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂),
       ∀ F₁ F₂ : Matrix m n K, ∃! XY : Matrix m n K × Matrix m n K,
         A₁ * XY.1 + XY.2 * A₂ = F₁ ∧ E₁ * XY.1 + XY.2 * E₂ = F₂,
       Function.Injective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂),
       IsCoprime (E₁⁻¹ * A₁).charpoly (E₂⁻¹ * A₂).charpoly,
       IsCoprime (pencilDetPoly A₁ E₁) (pencilDetPoly A₂ E₂)] := by
  tfae_have 1 ↔ 2 := by
    rw [Function.bijective_iff_existsUnique, Prod.forall]
    simp only [coupledSylvesterLinearMap_apply, Prod.ext_iff]
  tfae_have 1 ↔ 3 :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  tfae_have 1 ↔ 4 := bijective_coupledSylvesterLinearMap_iff_isCoprime_charpoly hE₁ hE₂
  tfae_have 4 ↔ 5 := (isCoprime_pencilDetPoly_iff_isCoprime_charpoly hE₁ hE₂).symm
  tfae_finish

end CoupledSylvesterField

section CoupledSylvesterSpectral

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Over `ℂ`, when `IsUnit E₁` and `IsUnit E₂`, `Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is
bijective if and only if `spectrum ℂ (E₁⁻¹ * A₁)` and `spectrum ℂ (E₂⁻¹ * A₂)` are disjoint. -/
theorem coupledSylvesterLinearMap_bijective_complex_iff_disjoint_spectrum
    {A₁ E₁ : Matrix m m ℂ} {A₂ E₂ : Matrix n n ℂ} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂) :
    Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂) ↔
      Disjoint (spectrum ℂ (E₁⁻¹ * A₁)) (spectrum ℂ (E₂⁻¹ * A₂)) :=
  (bijective_coupledSylvesterLinearMap_iff_bijective_sylvesterMap hE₁ hE₂).trans
    bijective_sylvesterMap_complex_iff_disjoint_spectrum

/-- Over `ℝ`, when `IsUnit E₁` and `IsUnit E₂`, `Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is
bijective if and only if the complex spectra of `(E₁⁻¹ * A₁).map Complex.ofReal` and
`(E₂⁻¹ * A₂).map Complex.ofReal` are disjoint. -/
theorem coupledSylvesterLinearMap_bijective_real_iff_disjoint_spectrum_complex
    {A₁ E₁ : Matrix m m ℝ} {A₂ E₂ : Matrix n n ℝ} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂) :
    Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂) ↔
      Disjoint (spectrum ℂ ((E₁⁻¹ * A₁).map Complex.ofReal))
        (spectrum ℂ ((E₂⁻¹ * A₂).map Complex.ofReal)) :=
  (bijective_coupledSylvesterLinearMap_iff_bijective_sylvesterMap hE₁ hE₂).trans
    bijective_sylvesterMap_real_iff_disjoint_spectrum_complex

end CoupledSylvesterSpectral

/-! ### 3. Field-of-values spectral disjointness & coupled Sylvester solvability -/

section FieldOfValuesSolvability

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Over `ℂ`, disjointness of the numerical ranges `A.numericalRange` and `B.numericalRange`
implies bijectivity of `Matrix.sylvesterMap A B`. -/
theorem bijective_sylvesterMap_of_disjoint_numericalRange
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hdisj : Disjoint A.numericalRange B.numericalRange) :
    Function.Bijective (sylvesterMap A B) :=
  bijective_sylvesterMap_complex_iff_disjoint_spectrum.mpr
    (hdisj.mono A.spectrum_subset_numericalRange B.spectrum_subset_numericalRange)

/-- Over `ℂ`, if `IsUnit E₁`, `IsUnit E₂`, and the numerical ranges of `E₁⁻¹ * A₁` and `E₂⁻¹ * A₂`
are disjoint, then `Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is bijective. -/
theorem bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange
    {A₁ E₁ : Matrix m m ℂ} {A₂ E₂ : Matrix n n ℂ} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hdisj : Disjoint (E₁⁻¹ * A₁).numericalRange (E₂⁻¹ * A₂).numericalRange) :
    Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂) :=
  (bijective_coupledSylvesterLinearMap_iff_bijective_sylvesterMap hE₁ hE₂).mpr
    (bijective_sylvesterMap_of_disjoint_numericalRange hdisj)

/-- Over `ℂ`, if `IsUnit E₁`, `IsUnit E₂`, and the numerical ranges of `E₁⁻¹ * A₁` and `E₂⁻¹ * A₂`
are disjoint, then for all `F₁, F₂` the coupled generalized Sylvester system has a unique solution.
-/
theorem existsUnique_coupledSylvester_of_disjoint_numericalRange
    {A₁ E₁ : Matrix m m ℂ} {A₂ E₂ : Matrix n n ℂ} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hdisj : Disjoint (E₁⁻¹ * A₁).numericalRange (E₂⁻¹ * A₂).numericalRange)
    (F₁ F₂ : Matrix m n ℂ) :
    ∃! XY : Matrix m n ℂ × Matrix m n ℂ,
      A₁ * XY.1 + XY.2 * A₂ = F₁ ∧ E₁ * XY.1 + XY.2 * E₂ = F₂ := by
  have h := (bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange
    hE₁ hE₂ hdisj).existsUnique (F₁, F₂)
  simpa only [coupledSylvesterLinearMap_apply, Prod.ext_iff] using h

private lemma real_numericalRange_eq_symmPart (A : Matrix n n ℝ) :
    A.numericalRange = ((1 / 2 : ℝ) • (A + Aᵀ)).numericalRange := by
  have himg := A.image_re_numericalRange_eq_hermitianPart
  have hre : (RCLike.re : ℝ → ℝ) = id := rfl
  simpa [hre, conjTranspose_eq_transpose_of_trivial] using himg

/-- **Real Toeplitz–Hausdorff convexity**: for every real square matrix `A : Matrix n n ℝ`, the
real numerical range `A.numericalRange ⊆ ℝ` is convex. -/
theorem convex_numericalRange_real (A : Matrix n n ℝ) : Convex ℝ A.numericalRange := by
  let S : Matrix n n ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hS : S.IsHermitian := by
    ext i j; simp [S]; ring
  rw [real_numericalRange_eq_symmPart A]
  by_cases hn : Nonempty n
  · obtain ⟨i_min, _, hmin⟩ :=
      Finset.univ.exists_min_image hS.eigenvalues Finset.univ_nonempty
    obtain ⟨i_max, _, hmax⟩ :=
      Finset.univ.exists_max_image hS.eigenvalues Finset.univ_nonempty
    have heig : ∀ i : n, hS.eigenvalues i ∈
        Set.Icc (hS.eigenvalues i_min) (hS.eigenvalues i_max) :=
      fun i ↦ ⟨hmin i (Finset.mem_univ i), hmax i (Finset.mem_univ i)⟩
    have hIcc : S.numericalRange =
        Set.Icc (hS.eigenvalues i_min) (hS.eigenvalues i_max) := by
      refine Set.Subset.antisymm (fun w hw ↦ hS.re_mem_Icc_of_eigenvalues_mem_Icc heig hw) ?_
      intro r ⟨hr_lo, hr_hi⟩
      let e := hS.eigenvectorBasis
      have hSe : ∀ i : n, S.toEuclideanLin (e i) = hS.eigenvalues i • e i := fun i ↦
        WithLp.ofLp_injective 2 (hS.mulVec_eigenvectorBasis i)
      by_cases h_eq : hS.eigenvalues i_min = hS.eigenvalues i_max
      · have hr_eq : r = hS.eigenvalues i_min := le_antisymm (hr_hi.trans_eq h_eq.symm) hr_lo
        refine mem_numericalRange_iff.mpr ⟨e i_min, e.norm_eq_one i_min, ?_⟩
        rw [hSe i_min, inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one i_min, one_pow,
          mul_one, hr_eq]
      · have h_lt : hS.eigenvalues i_min < hS.eigenvalues i_max :=
          lt_of_le_of_ne (hmin i_max (Finset.mem_univ i_max)) h_eq
        have hi_ne : i_min ≠ i_max := fun hij ↦ h_eq (congrArg hS.eigenvalues hij)
        let t : ℝ := (r - hS.eigenvalues i_min) / (hS.eigenvalues i_max - hS.eigenvalues i_min)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr_lo) (sub_pos.mpr h_lt).le
        have ht1 : 0 ≤ 1 - t := by
          have hle : t ≤ 1 := (div_le_one (sub_pos.mpr h_lt)).mpr (sub_le_sub_right hr_hi _)
          linarith
        let u : EuclideanSpace ℝ n := Real.sqrt (1 - t) • e i_min + Real.sqrt t • e i_max
        have horth : ⟪e i_min, e i_max⟫_ℝ = 0 := e.orthonormal.2 hi_ne
        have horth' : ⟪e i_max, e i_min⟫_ℝ = 0 := by rw [real_inner_comm, horth]
        have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
            mul_zero, add_zero, norm_smul, norm_smul, e.norm_eq_one i_min, e.norm_eq_one i_max,
            mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
            Real.sq_sqrt ht1, Real.sq_sqrt ht0]
          ring
        have hu_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
        have hu_min : ⟪u, e i_min⟫_ℝ = Real.sqrt (1 - t) := by
          rw [show u = Real.sqrt (1 - t) • e i_min + Real.sqrt t • e i_max from rfl,
            inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, e.norm_eq_one i_min, horth']
          ring
        have hu_max : ⟪u, e i_max⟫_ℝ = Real.sqrt t := by
          rw [show u = Real.sqrt (1 - t) • e i_min + Real.sqrt t • e i_max from rfl,
            inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, e.norm_eq_one i_max, horth]
          ring
        refine mem_numericalRange_iff.mpr ⟨u, hu_norm, ?_⟩
        rw [(toEuclideanLin S).map_add, (toEuclideanLin S).map_smul, (toEuclideanLin S).map_smul,
          hSe i_min, hSe i_max, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_smul_right, hu_min, hu_max]
        have hsq1 : Real.sqrt (1 - t) * (hS.eigenvalues i_min * Real.sqrt (1 - t)) =
            (1 - t) * hS.eigenvalues i_min := by
          calc
            Real.sqrt (1 - t) * (hS.eigenvalues i_min * Real.sqrt (1 - t)) =
                Real.sqrt (1 - t) ^ 2 * hS.eigenvalues i_min := by ring
            _ = (1 - t) * hS.eigenvalues i_min := by rw [Real.sq_sqrt ht1]
        have hsq2 : Real.sqrt t * (hS.eigenvalues i_max * Real.sqrt t) =
            t * hS.eigenvalues i_max := by
          calc
            Real.sqrt t * (hS.eigenvalues i_max * Real.sqrt t) =
                Real.sqrt t ^ 2 * hS.eigenvalues i_max := by ring
            _ = t * hS.eigenvalues i_max := by rw [Real.sq_sqrt ht0]
        rw [hsq1, hsq2]
        dsimp only [t]
        field_simp [(sub_pos.mpr h_lt).ne']
        ring
    rw [hIcc]
    exact convex_Icc _ _
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp [convex_empty]

/-- Every value `r ∈ A.numericalRange` of a real matrix `A : Matrix n n ℝ` embeds as
`(r : ℂ) ∈ (A.map Complex.ofReal).numericalRange`. -/
theorem ofReal_mem_numericalRange_map_ofReal {A : Matrix n n ℝ} {r : ℝ}
    (hr : r ∈ A.numericalRange) : (r : ℂ) ∈ (A.map Complex.ofReal).numericalRange := by
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff_exists_dotProduct.mp hr
  let z : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ (x i : ℂ)
  have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hx_sq := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow] at hx_sq
    simpa [z, Complex.norm_real] using hx_sq.symm
  have hz_norm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  refine mem_numericalRange_iff_exists_dotProduct.mpr ⟨z, hz_norm, ?_⟩
  simp only [z, dotProduct, mulVec, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rfl

/-- **Exact real-part projection of the complexified numerical range**: for any real square matrix
`A : Matrix n n ℝ`, projecting `(A.map Complex.ofReal).numericalRange` onto `ℝ` via `Complex.re`
recovers `A.numericalRange` identically. -/
theorem image_re_numericalRange_ofReal_eq_numericalRange (A : Matrix n n ℝ) :
    Complex.re '' (A.map Complex.ofReal).numericalRange = A.numericalRange := by
  refine Set.Subset.antisymm ?_ fun r hr ↦
    ⟨(r : ℂ), ofReal_mem_numericalRange_map_ofReal hr, Complex.ofReal_re r⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨z, hz, rfl⟩ := mem_numericalRange_iff_exists_dotProduct.mp hw
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (z i).re
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (z i).im
  have huv_norm : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    have hz_sq := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow] at hz_sq
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hz_sq.symm
    change ‖(z i).re‖ ^ 2 + ‖(z i).im‖ ^ 2 = ‖z i‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  have hre_split : (star z.ofLp ⬝ᵥ (A.map Complex.ofReal) *ᵥ z.ofLp).re =
      (star u.ofLp ⬝ᵥ A *ᵥ u.ofLp) + (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp) := by
    simp only [u, v, dotProduct, mulVec, Pi.star_apply, star_trivial,
      Complex.star_def, Matrix.map_apply, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [hre_split]
  have hquad_scale : ∀ y : EuclideanSpace ℝ n, y ≠ 0 →
      ∃ q ∈ A.numericalRange, star y.ofLp ⬝ᵥ A *ᵥ y.ofLp = ‖y‖ ^ 2 * q := fun y hy ↦ by
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let y₀ : EuclideanSpace ℝ n := ‖y‖⁻¹ • y
    have hy₀_norm : ‖y₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne']
    have hy_eq : y.ofLp = ‖y‖ • y₀.ofLp :=
      congrArg WithLp.ofLp (smul_inv_smul₀ hyn.ne' y).symm
    refine ⟨star y₀.ofLp ⬝ᵥ A *ᵥ y₀.ofLp,
      mem_numericalRange_iff_exists_dotProduct.mpr ⟨y₀, hy₀_norm, rfl⟩, ?_⟩
    rw [hy_eq, star_trivial, star_trivial, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    ring
  by_cases hu0 : u = 0
  · have hv1 : ‖v‖ = 1 := by
      rw [hu0, norm_zero, zero_pow two_ne_zero, zero_add] at huv_norm
      nlinarith [norm_nonneg v]
    have hu_zero : star u.ofLp ⬝ᵥ A *ᵥ u.ofLp = 0 := by simp [hu0]
    rw [hu_zero, zero_add]
    exact mem_numericalRange_iff_exists_dotProduct.mpr ⟨v, hv1, rfl⟩
  · by_cases hv0 : v = 0
    · have hu1 : ‖u‖ = 1 := by
        rw [hv0, norm_zero, zero_pow two_ne_zero, add_zero] at huv_norm
        nlinarith [norm_nonneg u]
      have hv_zero : star v.ofLp ⬝ᵥ A *ᵥ v.ofLp = 0 := by simp [hv0]
      rw [hv_zero, add_zero]
      exact mem_numericalRange_iff_exists_dotProduct.mpr ⟨u, hu1, rfl⟩
    · obtain ⟨qu, hqu, hqu_eq⟩ := hquad_scale u hu0
      obtain ⟨qv, hqv, hqv_eq⟩ := hquad_scale v hv0
      rw [hqu_eq, hqv_eq]
      exact convex_numericalRange_real A hqu hqv (sq_nonneg ‖u‖) (sq_nonneg ‖v‖) huv_norm

/-- If the real numerical ranges of `A : Matrix m m ℝ` and `B : Matrix n n ℝ` are disjoint, then
the complex numerical ranges of `A.map Complex.ofReal` and `B.map Complex.ofReal` are also
disjoint. -/
theorem disjoint_numericalRange_ofReal_of_disjoint {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hdisj : Disjoint A.numericalRange B.numericalRange) :
    Disjoint (A.map Complex.ofReal).numericalRange (B.map Complex.ofReal).numericalRange := by
  rw [Set.disjoint_left] at hdisj ⊢
  intro z hzA hzB
  have hreA : z.re ∈ A.numericalRange := by
    rw [← image_re_numericalRange_ofReal_eq_numericalRange A]
    exact ⟨z, hzA, rfl⟩
  have hreB : z.re ∈ B.numericalRange := by
    rw [← image_re_numericalRange_ofReal_eq_numericalRange B]
    exact ⟨z, hzB, rfl⟩
  exact hdisj hreA hreB

/-- Over `ℝ`, if the complexified numerical ranges `(A.map Complex.ofReal).numericalRange` and
`(B.map Complex.ofReal).numericalRange` are disjoint, then `Matrix.sylvesterMap A B` is bijective
on `Matrix m n ℝ`. -/
theorem bijective_sylvesterMap_of_disjoint_numericalRange_complex
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hdisj : Disjoint (A.map Complex.ofReal).numericalRange
      (B.map Complex.ofReal).numericalRange) :
    Function.Bijective (sylvesterMap A B) :=
  bijective_sylvesterMap_real_iff_disjoint_spectrum_complex.mpr
    (hdisj.mono (A.map Complex.ofReal).spectrum_subset_numericalRange
      (B.map Complex.ofReal).spectrum_subset_numericalRange)

/-- Over `ℝ`, if the real numerical ranges `A.numericalRange` and `B.numericalRange` are disjoint,
then `Matrix.sylvesterMap A B` is bijective on `Matrix m n ℝ`. -/
theorem bijective_sylvesterMap_of_disjoint_numericalRange_real
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hdisj : Disjoint A.numericalRange B.numericalRange) :
    Function.Bijective (sylvesterMap A B) :=
  bijective_sylvesterMap_of_disjoint_numericalRange_complex
    (disjoint_numericalRange_ofReal_of_disjoint hdisj)

/-- Over `ℝ`, if `IsUnit E₁`, `IsUnit E₂`, and the complexified numerical ranges of `E₁⁻¹ * A₁`
and `E₂⁻¹ * A₂` are disjoint, then `Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is bijective. -/
theorem bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange_complex
    {A₁ E₁ : Matrix m m ℝ} {A₂ E₂ : Matrix n n ℝ} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hdisj : Disjoint ((E₁⁻¹ * A₁).map Complex.ofReal).numericalRange
      ((E₂⁻¹ * A₂).map Complex.ofReal).numericalRange) :
    Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂) :=
  (bijective_coupledSylvesterLinearMap_iff_bijective_sylvesterMap hE₁ hE₂).mpr
    (bijective_sylvesterMap_of_disjoint_numericalRange_complex hdisj)

/-- Over `ℝ`, if `IsUnit E₁`, `IsUnit E₂`, and the complexified numerical ranges of `E₁⁻¹ * A₁`
and `E₂⁻¹ * A₂` are disjoint, then for all `F₁, F₂ : Matrix m n ℝ` there exists a unique pair
`(X, Y)` solving `A₁ * X + Y * A₂ = F₁ ∧ E₁ * X + Y * E₂ = F₂`. -/
theorem existsUnique_coupledSylvester_of_disjoint_numericalRange_complex
    {A₁ E₁ : Matrix m m ℝ} {A₂ E₂ : Matrix n n ℝ} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hdisj : Disjoint ((E₁⁻¹ * A₁).map Complex.ofReal).numericalRange
      ((E₂⁻¹ * A₂).map Complex.ofReal).numericalRange) (F₁ F₂ : Matrix m n ℝ) :
    ∃! XY : Matrix m n ℝ × Matrix m n ℝ,
      A₁ * XY.1 + XY.2 * A₂ = F₁ ∧ E₁ * XY.1 + XY.2 * E₂ = F₂ := by
  have h := (bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange_complex
    hE₁ hE₂ hdisj).existsUnique (F₁, F₂)
  simpa only [coupledSylvesterLinearMap_apply, Prod.ext_iff] using h

/-- Over `ℝ`, if `IsUnit E₁`, `IsUnit E₂`, and the real numerical ranges of `E₁⁻¹ * A₁` and
`E₂⁻¹ * A₂` are disjoint, then `Matrix.coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is bijective. -/
theorem bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange_real
    {A₁ E₁ : Matrix m m ℝ} {A₂ E₂ : Matrix n n ℝ} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hdisj : Disjoint (E₁⁻¹ * A₁).numericalRange (E₂⁻¹ * A₂).numericalRange) :
    Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂) :=
  bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange_complex hE₁ hE₂
    (disjoint_numericalRange_ofReal_of_disjoint hdisj)

/-- Over `ℝ`, if `IsUnit E₁`, `IsUnit E₂`, and the real numerical ranges of `E₁⁻¹ * A₁` and
`E₂⁻¹ * A₂` are disjoint, then for all `F₁, F₂ : Matrix m n ℝ` there exists a unique pair `(X, Y)`
solving `A₁ * X + Y * A₂ = F₁ ∧ E₁ * X + Y * E₂ = F₂`. -/
theorem existsUnique_coupledSylvester_of_disjoint_numericalRange_real
    {A₁ E₁ : Matrix m m ℝ} {A₂ E₂ : Matrix n n ℝ} (hE₁ : IsUnit E₁) (hE₂ : IsUnit E₂)
    (hdisj : Disjoint (E₁⁻¹ * A₁).numericalRange (E₂⁻¹ * A₂).numericalRange)
    (F₁ F₂ : Matrix m n ℝ) :
    ∃! XY : Matrix m n ℝ × Matrix m n ℝ,
      A₁ * XY.1 + XY.2 * A₂ = F₁ ∧ E₁ * XY.1 + XY.2 * E₂ = F₂ := by
  have h := (bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange_real
    hE₁ hE₂ hdisj).existsUnique (F₁, F₂)
  simpa only [coupledSylvesterLinearMap_apply, Prod.ext_iff] using h

end FieldOfValuesSolvability

/-! ### 4. Concrete `[Nontrivial]` positive, negative, and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma disjoint_numericalRange_two_neg_one_fin_two :
    Disjoint
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).numericalRange
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (-1 : Matrix (Fin 2) (Fin 2) ℝ)).numericalRange := by
  rw [inv_one, Matrix.one_mul, Matrix.one_mul, Set.disjoint_left]
  intro r hr₂ hr₁
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hr₂
  obtain ⟨y, hy, hy_eq⟩ := mem_numericalRange_iff.mp hr₁
  have hx2 : ⟪x, ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin x⟫_ℝ = 2 := by
    rw [map_smul, toEuclideanLin, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
  have hy1 : ⟪y, (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y⟫_ℝ = -1 := by
    rw [map_neg, toEuclideanLin, toLpLin_one, LinearMap.neg_apply, LinearMap.id_apply,
      inner_neg_right, real_inner_self_eq_norm_sq, hy, one_pow]
  linarith

/-- Positive witness on `Fin 2`: for `A₁ = (2 : ℝ) • 1`, `E₁ = 1`, `A₂ = -1`, `E₂ = 1`, the
real numerical ranges `{2}` and `{-1}` are disjoint and the coupled Sylvester system
`A₁ * X + Y * A₂ = F₁ ∧ E₁ * X + Y * E₂ = F₂` has the unique closed-form solution
`X = (1 / 3 : ℝ) • (F₁ + F₂)`, `Y = (1 / 3 : ℝ) • ((2 : ℝ) • F₂ - F₁)`. -/
theorem existsUnique_coupledSylvester_two_neg_one_fin_two
    (F₁ F₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃! XY : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * XY.1 +
        XY.2 * (-1 : Matrix (Fin 2) (Fin 2) ℝ) = F₁ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * XY.1 +
        XY.2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) = F₂) ∧
    (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((1 / 3 : ℝ) • (F₁ + F₂)) +
      ((1 / 3 : ℝ) • ((2 : ℝ) • F₂ - F₁)) * (-1 : Matrix (Fin 2) (Fin 2) ℝ) = F₁ ∧
     (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / 3 : ℝ) • (F₁ + F₂)) +
      ((1 / 3 : ℝ) • ((2 : ℝ) • F₂ - F₁)) * (1 : Matrix (Fin 2) (Fin 2) ℝ) = F₂) := by
  refine ⟨existsUnique_coupledSylvester_of_disjoint_numericalRange_real
    isUnit_one isUnit_one disjoint_numericalRange_two_neg_one_fin_two F₁ F₂, ?_, ?_⟩
  · ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring

/-- Negative injectivity witness on `Fin 2`: when `A₁ = E₁ = A₂ = E₂ = 1`, the pencils share the
eigenvalue `1` and `coupledSylvesterLinearMap 1 1 1 1` is not injective (since `(1, -1) ≠ (0, 0)`
lies in its kernel). -/
theorem not_injective_coupledSylvesterLinearMap_one_one_fin_two :
    ¬ Function.Injective
      (coupledSylvesterLinearMap
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro hinj
  have hker : coupledSylvesterLinearMap
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, -1) =
      coupledSylvesterLinearMap
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) (0, 0) := by
    simp
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := congrArg Prod.fst (hinj hker)
  have hval : (1 : ℝ) = 0 := by simpa using congr_fun₂ h10 (0 : Fin 2) (0 : Fin 2)
  exact one_ne_zero hval

/-- On `Fin 2`, for `A = Matrix.single 0 1 (1 : ℝ)` and `B = (1 / 4 : ℝ) • 1`, the complexified
numerical ranges `(A.map Complex.ofReal).numericalRange` and
`(B.map Complex.ofReal).numericalRange` intersect at `(1 / 4 : ℂ)`. -/
theorem not_disjoint_numericalRange_single_quarter_fin_two :
    ¬ Disjoint ((Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)).map Complex.ofReal).numericalRange
      (((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal).numericalRange := by
  rw [Set.not_disjoint_iff]
  refine ⟨((1 / 4 : ℝ) : ℂ), ?_, ?_⟩
  · have hmap : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)).map Complex.ofReal =
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmap, numericalRange_single_zero_one_fin_two, Metric.mem_closedBall, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · have hdiag := diag_mem_numericalRange
      (((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal) 0
    simpa using hdiag

/-- On `Fin 2`, the real numerical ranges of `Matrix.single 0 1 (1 : ℝ)` and `(1 / 4 : ℝ) • 1`
also intersect at `1 / 4 : ℝ`. -/
theorem not_disjoint_numericalRange_real_single_quarter_fin_two :
    ¬ Disjoint (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)).numericalRange
      ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).numericalRange :=
  mt disjoint_numericalRange_ofReal_of_disjoint not_disjoint_numericalRange_single_quarter_fin_two

/-- Sharpness witness for `Matrix.sylvesterMap` on `Fin 2`: although the complexified numerical
ranges of `A = Matrix.single 0 1 (1 : ℝ)` and `B = (1 / 4 : ℝ) • 1` overlap, their characteristic
polynomials `X ^ 2` and `(X - 1 / 4) ^ 2` are coprime, so `sylvesterMap A B` is bijective. -/
theorem bijective_sylvesterMap_single_quarter_fin_two :
    Function.Bijective
      (sylvesterMap (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ))
        ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [bijective_sylvesterMap_iff_isCoprime_charpoly]
  have hcharA : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)).charpoly = Polynomial.X ^ 2 := by
    rw [charpoly, charmatrix, det_fin_two]
    simp [Matrix.scalar_apply]
    ring
  have hcharB : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly =
      (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2 := by
    rw [charpoly, charmatrix, det_fin_two]
    simp [Matrix.scalar_apply]
    ring
  rw [hcharA, hcharB]
  let c4 : Polynomial ℝ := Polynomial.C (4 : ℝ)
  have hlin : c4 * (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) = c4 * Polynomial.X - 1 := by
    rw [mul_sub, ← map_mul]
    norm_num
  refine ⟨c4 ^ 2 * (2 - c4 ^ 2 * Polynomial.X ^ 2), (1 + c4 * Polynomial.X) ^ 2 * c4 ^ 2, ?_⟩
  have hsq : c4 ^ 2 * (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2 =
      (c4 * Polynomial.X - 1) ^ 2 := by
    rw [← mul_pow, hlin]
  calc
    c4 ^ 2 * (2 - c4 ^ 2 * Polynomial.X ^ 2) * Polynomial.X ^ 2 +
        (1 + c4 * Polynomial.X) ^ 2 * c4 ^ 2 * (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2
      = c4 ^ 2 * (2 - c4 ^ 2 * Polynomial.X ^ 2) * Polynomial.X ^ 2 +
          (1 + c4 * Polynomial.X) ^ 2 *
            (c4 ^ 2 * (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2) := by ring
    _ = c4 ^ 2 * (2 - c4 ^ 2 * Polynomial.X ^ 2) * Polynomial.X ^ 2 +
          (1 + c4 * Polynomial.X) ^ 2 * (c4 * Polynomial.X - 1) ^ 2 := by rw [hsq]
    _ = 1 := by ring

/-- Sharpness witness for `Matrix.coupledSylvesterLinearMap` on `Fin 2`: for
`A₁ = Matrix.single 0 1 (1 : ℝ)`, `E₁ = 1`, `A₂ = (1 / 4 : ℝ) • 1`, `E₂ = 1`, the complexified
numerical ranges of `E₁⁻¹ * A₁` and `E₂⁻¹ * A₂` are not disjoint, yet
`coupledSylvesterLinearMap A₁ E₁ A₂ E₂` is bijective. -/
theorem bijective_coupledSylvesterLinearMap_single_quarter_fin_two :
    Function.Bijective
      (coupledSylvesterLinearMap
        (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [bijective_coupledSylvesterLinearMap_iff_bijective_sylvesterMap isUnit_one isUnit_one,
    inv_one, Matrix.one_mul, Matrix.one_mul]
  exact bijective_sylvesterMap_single_quarter_fin_two

/-- Combined `[Nontrivial]` positive, negative, and field-of-values sharpness witnesses for
`Matrix.coupledSylvesterLinearMap` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_coupledSylvester_fin_two_witnesses :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∃ A₁ E₁ A₂ E₂ : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit E₁ ∧ IsUnit E₂ ∧
          Disjoint ((E₁⁻¹ * A₁).map Complex.ofReal).numericalRange
            ((E₂⁻¹ * A₂).map Complex.ofReal).numericalRange ∧
          Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂)) ∧
      (∃ A₁ E₁ A₂ E₂ : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit E₁ ∧ IsUnit E₂ ∧
          ¬ Function.Injective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂)) ∧
      (∃ A₁ E₁ A₂ E₂ : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit E₁ ∧ IsUnit E₂ ∧
          ¬ Disjoint ((E₁⁻¹ * A₁).map Complex.ofReal).numericalRange
            ((E₂⁻¹ * A₂).map Complex.ofReal).numericalRange ∧
          Function.Bijective (coupledSylvesterLinearMap A₁ E₁ A₂ E₂)) := by
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦
      zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2))⟩⟩
  have hdisj_pos := disjoint_numericalRange_ofReal_of_disjoint
    disjoint_numericalRange_two_neg_one_fin_two
  refine ⟨hnt,
    ⟨(2 : ℝ) • 1, 1, -1, 1, isUnit_one, isUnit_one, hdisj_pos,
      bijective_coupledSylvesterLinearMap_of_disjoint_numericalRange_complex
        isUnit_one isUnit_one hdisj_pos⟩,
    ⟨1, 1, 1, 1, isUnit_one, isUnit_one,
      not_injective_coupledSylvesterLinearMap_one_one_fin_two⟩,
    ⟨Matrix.single 0 1 1, 1, (1 / 4 : ℝ) • 1, 1, isUnit_one, isUnit_one, ?_,
      bijective_coupledSylvesterLinearMap_single_quarter_fin_two⟩⟩
  rw [inv_one, Matrix.one_mul, Matrix.one_mul]
  exact not_disjoint_numericalRange_single_quarter_fin_two

end Witnesses

end Matrix
