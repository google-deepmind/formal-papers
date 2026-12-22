module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Analysis.InnerProductSpace.Compression

/-!
# Numerical Range Compressions, Real–Imaginary Decomposition, and Affine Covariance

This module builds general Hilbert-space and star-algebra infrastructure around numerical ranges
of bounded linear operators:
1. Unimodular phase invariance and the complex scalar characterization
   $W(A) = \{\lambda\} \iff A = \lambda I$.
2. Real and imaginary part (`ℜ`, `ℑ`) quadratic-form identities, projection of the numerical
   range onto its real and imaginary parts, and complex linear independence of `ℜ a`, `ℑ a`, `1`
   for every non-normal element `a` of a complex star algebra.
3. Numerical-range and algebraic compatibility for Hilbert-space compressions
   `ContinuousLinearMap.compression` along isometries and closed subspaces, together with a
   finite-dimensional orthonormal matrix model and explicit `2 × 2` matrix compression bridge for
   two-dimensional spans.
4. Preservation of extreme points under injective affine maps and affine equivalences,
   finite-dimensional restriction homeomorphisms, real `2 × 2` affine maps on `ℂ`, and real-affine
   covariance of numerical ranges of combinations `a • ℜ A + b • ℑ A + c • 1`.
5. Concrete non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)` and `Matrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

- `ContinuousLinearMap.inner_smul_apply_self_eq_of_norm_eq_one`,
  `ContinuousLinearMap.numericalRange_smul_one`,
  `ContinuousLinearMap.forall_norm_eq_one_inner_apply_self_eq_iff`,
  `ContinuousLinearMap.numericalRange_eq_singleton_iff`: phase invariance and complex scalar
  characterization of singleton numerical ranges.
- `ContinuousLinearMap.inner_realPart_apply_self`,
  `ContinuousLinearMap.inner_imaginaryPart_apply_self`,
  `ContinuousLinearMap.inner_apply_self_eq_realPart_add_I_imaginaryPart`,
  `ContinuousLinearMap.numericalRange_realPart_eq_image_re`,
  `ContinuousLinearMap.numericalRange_imaginaryPart_eq_image_im`,
  `linearIndependent_realPart_imaginaryPart_one_of_not_isStarNormal`: real and imaginary parts of
  operators, numerical-range projections, and non-normal linear independence.
- `ContinuousLinearMap.inner_compression_isometry_apply_self`,
  `ContinuousLinearMap.numericalRange_compression_isometry_subset`,
  `ContinuousLinearMap.numericalRadius_compression_isometry_le`,
  `ContinuousLinearMap.inner_compression_submodule_apply_self`,
  `ContinuousLinearMap.numericalRange_compression_submodule_subset`,
  `ContinuousLinearMap.compression_one_of_isometry`,
  `ContinuousLinearMap.compression_realPart`,
  `ContinuousLinearMap.compression_imaginaryPart`,
  `Submodule.euclideanEquivOfFinrank`, `Submodule.euclideanIsometryOfFinrank`,
  `ContinuousLinearMap.compressionMatrixOfFinrank`,
  `ContinuousLinearMap.exists_matrix_finTwo_compression_of_linearIndependent`: Hilbert-space
  compressions and finite-dimensional matrix models.
- `AffineMap.image_extremePoints_of_injective`,
  `AffineMap.image_extremePoints_of_injOn_of_convex`,
  `AffineEquiv.image_extremePoints`,
  `AffineEquiv.homeomorphImageOfFiniteDimensional`,
  `Complex.affineMapOfRealMatrix`, `Complex.affineEquivOfRealMatrix`,
  `Complex.injective_affineMapOfRealMatrix_iff`,
  `Complex.bijective_affineMapOfRealMatrix_iff`,
  `ContinuousLinearMap.numericalRange_realPart_imaginaryPart_linearComb`,
  `ContinuousLinearMap.extremePoints_numericalRange_realPart_imaginaryPart_linearComb`,
  `ContinuousLinearMap.numericalRangeRealPartImaginaryPartHomeomorph`: affine
  maps, extreme points, homeomorphisms, and affine covariance of numerical ranges.
- `ContinuousLinearMap.jordanShiftMatrixFinTwo`,
  `ContinuousLinearMap.not_isStarNormal_jordanShiftMatrixFinTwo`,
  `ContinuousLinearMap.linearIndependent_realPart_imaginaryPart_one_jordanShiftMatrixFinTwo`,
  `ContinuousLinearMap.numericalRange_compression_span_single_zero_jordanShift_ssubset`:
  two-dimensional concrete witnesses.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ComplexStarModule

/-! ### Phase Invariance and Complex Scalar Characterization -/

namespace ContinuousLinearMap

section PhaseInvariance

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Multiplying a vector by a unimodular scalar preserves the quadratic form `⟪x, A x⟫_𝕜`. -/
lemma inner_smul_apply_self_eq_of_norm_eq_one (A : E →L[𝕜] E) {c : 𝕜} (hc : ‖c‖ = 1) (x : E) :
    ⟪c • x, A (c • x)⟫_𝕜 = ⟪x, A x⟫_𝕜 := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj c) c,
    RCLike.mul_conj, hc, RCLike.ofReal_one, one_pow, one_mul]

end PhaseInvariance

section ScalarCharacterization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On a nontrivial inner product space, the numerical range of `lam • 1` is `{lam}`. -/
@[simp] lemma numericalRange_smul_one [Nontrivial E] (lam : 𝕜) :
    (lam • (1 : E →L[𝕜] E)).numericalRange = {lam} := by
  rw [numericalRange_smul, numericalRange_one, Set.image_singleton, mul_one]

end ScalarCharacterization

section ComplexScalarCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Over `ℂ`, an operator `A` takes the constant value `lam` on the unit sphere if and only if
`A = lam • 1`. -/
theorem forall_norm_eq_one_inner_apply_self_eq_iff (A : E →L[ℂ] E) (lam : ℂ) :
    (∀ x : E, ‖x‖ = 1 → ⟪x, A x⟫_ℂ = lam) ↔ A = lam • (1 : E →L[ℂ] E) := by
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · have hrad : (A - lam • (1 : E →L[ℂ] E)).numericalRadius = 0 := by
      refine le_antisymm ((numericalRadius_le_iff le_rfl).mpr fun x hx ↦ ?_)
        (numericalRadius_nonneg _)
      have hinner : ⟪x, (A - lam • (1 : E →L[ℂ] E)) x⟫_ℂ = 0 := by
        simp only [sub_apply, smul_apply, one_def, id_apply, inner_sub_right, inner_smul_right]
        rw [h x hx, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one, sub_self]
      rw [hinner, norm_zero]
    exact sub_eq_zero.mp ((numericalRadius_eq_zero_iff _).mp hrad)
  · rw [h, smul_apply, one_def, id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one, one_pow, mul_one]

/-- On a nontrivial complex inner product space, `A.numericalRange = {lam}` if and only if
`A = lam • 1`. -/
theorem numericalRange_eq_singleton_iff [Nontrivial E] (A : E →L[ℂ] E) (lam : ℂ) :
    A.numericalRange = {lam} ↔ A = lam • (1 : E →L[ℂ] E) := by
  rw [Set.eq_singleton_iff_nonempty_unique_mem, and_iff_right A.numericalRange_nonempty]
  simp only [mem_numericalRange_iff, forall_exists_index, and_imp]
  refine ⟨fun h ↦ (forall_norm_eq_one_inner_apply_self_eq_iff A lam).mp fun x hx ↦ h _ x hx rfl,
    fun h z x hx hz ↦ hz ▸ (forall_norm_eq_one_inner_apply_self_eq_iff A lam).mpr h x hx⟩

end ComplexScalarCharacterization

/-! ### Real and Imaginary Parts of Operators -/

section RealImaginaryParts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The quadratic form of the real part `ℜ A` equals the real part of `⟪x, A x⟫_ℂ`. -/
@[simp] lemma inner_realPart_apply_self (A : E →L[ℂ] E) (x : E) :
    ⟪x, (ℜ A : E →L[ℂ] E) x⟫_ℂ = ((⟪x, A x⟫_ℂ).re : ℂ) := by
  rw [realPart_apply_coe, ← Complex.coe_smul, smul_apply, add_apply, inner_smul_right,
    inner_add_right, star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm (A x) x,
    Complex.add_conj]
  push_cast
  ring

/-- The quadratic form of the imaginary part `ℑ A` equals the imaginary part of `⟪x, A x⟫_ℂ`. -/
@[simp] lemma inner_imaginaryPart_apply_self (A : E →L[ℂ] E) (x : E) :
    ⟪x, (ℑ A : E →L[ℂ] E) x⟫_ℂ = ((⟪x, A x⟫_ℂ).im : ℂ) := by
  rw [imaginaryPart_apply_coe, ← Complex.coe_smul, smul_apply, smul_apply, sub_apply,
    inner_smul_right, inner_smul_right, inner_sub_right, star_eq_adjoint, adjoint_inner_right,
    ← inner_conj_symm (A x) x, Complex.sub_conj]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Cartesian decomposition of `⟪x, A x⟫_ℂ` in terms of `ℜ A` and `ℑ A`. -/
lemma inner_apply_self_eq_realPart_add_I_imaginaryPart (A : E →L[ℂ] E) (x : E) :
    ⟪x, A x⟫_ℂ = ⟪x, (ℜ A : E →L[ℂ] E) x⟫_ℂ + Complex.I * ⟪x, (ℑ A : E →L[ℂ] E) x⟫_ℂ := by
  rw [inner_realPart_apply_self, inner_imaginaryPart_apply_self, mul_comm Complex.I,
    Complex.re_add_im]

/-- The numerical range of `ℜ A` is the image of `A.numericalRange` under `z ↦ (z.re : ℂ)`. -/
theorem numericalRange_realPart_eq_image_re (A : E →L[ℂ] E) :
    (ℜ A : E →L[ℂ] E).numericalRange = (fun z : ℂ ↦ (z.re : ℂ)) '' A.numericalRange := by
  ext w
  simp only [mem_numericalRange_iff, inner_realPart_apply_self, Set.mem_image]
  exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨⟪x, A x⟫_ℂ, ⟨x, hx, rfl⟩, hw⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨x, hx, hw⟩⟩

/-- The numerical range of `ℑ A` is the image of `A.numericalRange` under `z ↦ (z.im : ℂ)`. -/
theorem numericalRange_imaginaryPart_eq_image_im (A : E →L[ℂ] E) :
    (ℑ A : E →L[ℂ] E).numericalRange = (fun z : ℂ ↦ (z.im : ℂ)) '' A.numericalRange := by
  ext w
  simp only [mem_numericalRange_iff, inner_imaginaryPart_apply_self, Set.mem_image]
  exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨⟪x, A x⟫_ℂ, ⟨x, hx, rfl⟩, hw⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨x, hx, hw⟩⟩

end RealImaginaryParts

end ContinuousLinearMap

/-! ### Non-Normal Linear Independence in Complex Star Algebras -/

section NonNormalLinearIndependent

variable {R : Type*} [Ring R] [StarRing R] [Module ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R]

/-- In any unital complex star algebra, if `a` is not normal (`¬ IsStarNormal a`), then
`ℜ a`, `ℑ a`, and `1` are `ℂ`-linearly independent. -/
theorem linearIndependent_realPart_imaginaryPart_one_of_not_isStarNormal {a : R}
    (ha : ¬ IsStarNormal a) :
    LinearIndependent ℂ ![(ℜ a : R), (ℑ a : R), (1 : R)] := by
  have hnc : ¬ Commute (ℜ a : R) (ℑ a : R) := by
    rwa [← isStarNormal_iff_commute_realPart_imaginaryPart]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (ℜ a : R) + g 1 • (ℑ a : R) + g 2 • (1 : R) = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hre : (ℜ a : R) = (-((g 0)⁻¹ * g 1)) • (ℑ a : R) + (-((g 0)⁻¹ * g 2)) • (1 : R) := by
      have h1 : g 0 • (ℜ a : R) = -(g 1 • (ℑ a : R) + g 2 • (1 : R)) :=
        eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at hsum)
      have h2 := congrArg ((g 0)⁻¹ • ·) h1
      rw [inv_smul_smul₀ h0, smul_neg, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul,
        ← neg_smul] at h2
      exact h2
    refine hnc ?_
    rw [hre]
    exact (((Commute.refl (ℑ a : R)).smul_left _).add_left
      ((Commute.one_left (ℑ a : R)).smul_left _))
  have hg1 : g 1 = 0 := by
    by_contra h1
    have him : (ℑ a : R) = (-((g 1)⁻¹ * g 2)) • (1 : R) := by
      have hsum1 : g 1 • (ℑ a : R) + g 2 • (1 : R) = 0 := by simpa [hg0] using hsum
      have h2 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum1)
      rw [inv_smul_smul₀ h1, smul_neg, smul_smul, ← neg_smul] at h2
      exact h2
    refine hnc ?_
    rw [him]
    exact (Commute.one_right (ℜ a : R)).smul_right _
  have hg2 : g 2 = 0 := by
    by_contra h2
    have hsum2 : g 2 • (1 : R) = 0 := by simpa [hg0, hg1] using hsum
    have hone : (1 : R) = 0 := by
      simpa [inv_smul_smul₀ h2] using congrArg ((g 2)⁻¹ • ·) hsum2
    refine hnc ?_
    change (ℜ a : R) * (ℑ a : R) = (ℑ a : R) * (ℜ a : R)
    calc
      (ℜ a : R) * (ℑ a : R) = (ℜ a : R) * (1 * (ℑ a : R)) := by rw [one_mul]
      _ = 0 := by rw [hone, zero_mul, mul_zero]
      _ = (ℑ a : R) * (1 * (ℜ a : R)) := by rw [hone, zero_mul, mul_zero]
      _ = (ℑ a : R) * (ℜ a : R) := by rw [one_mul]
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

end NonNormalLinearIndependent

/-! ### Hilbert-Space Compressions and Numerical Range -/

namespace ContinuousLinearMap

section CompressionRCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The diagonal quadratic form of a compression along an isometry `V` pulls back along `V`. -/
lemma inner_compression_isometry_apply_self (A : E →L[𝕜] E) (V : F →ₗᵢ[𝕜] E) (y : F) :
    ⟪y, A.compression V.toContinuousLinearMap y⟫_𝕜 = ⟪V y, A (V y)⟫_𝕜 :=
  A.inner_compression_apply V.toContinuousLinearMap y y

/-- Compressing an operator along a linear isometry shrinks its numerical range. -/
theorem numericalRange_compression_isometry_subset (A : E →L[𝕜] E) (V : F →ₗᵢ[𝕜] E) :
    (A.compression V.toContinuousLinearMap).numericalRange ⊆ A.numericalRange := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_numericalRange_iff.mp hz
  exact mem_numericalRange_iff.mpr
    ⟨V y, by rw [V.norm_map, hy], (A.inner_compression_isometry_apply_self V y).symm⟩

/-- Compressing an operator along a linear isometry does not increase its numerical radius. -/
theorem numericalRadius_compression_isometry_le (A : E →L[𝕜] E) (V : F →ₗᵢ[𝕜] E) :
    (A.compression V.toContinuousLinearMap).numericalRadius ≤ A.numericalRadius := by
  refine (numericalRadius_le_iff A.numericalRadius_nonneg).mpr fun y hy ↦ ?_
  rw [inner_compression_isometry_apply_self]
  simpa [V.norm_map, hy] using A.norm_inner_apply_self_le_numericalRadius (V y)

/-- Compressing the identity operator along a linear isometry yields the identity operator. -/
@[simp] theorem compression_one_of_isometry (V : F →ₗᵢ[𝕜] E) :
    (1 : E →L[𝕜] E).compression V.toContinuousLinearMap = 1 := by
  ext y
  refine ext_inner_left 𝕜 fun x ↦ ?_
  rw [inner_compression_apply, one_apply_eq_self, one_apply_eq_self]
  exact V.inner_map_map x y

/-- The diagonal quadratic form of a compression to a complete subspace `M` agrees with `A` on
`M`. -/
lemma inner_compression_submodule_apply_self (A : E →L[𝕜] E) (M : Submodule 𝕜 E)
    [CompleteSpace M] (y : M) :
    ⟪y, (A.compression M.subtypeL) y⟫_𝕜 = ⟪(y : E), A y⟫_𝕜 :=
  A.inner_compression_apply M.subtypeL y y

/-- Compressing an operator to a complete subspace shrinks its numerical range. -/
theorem numericalRange_compression_submodule_subset (A : E →L[𝕜] E) (M : Submodule 𝕜 E)
    [CompleteSpace M] :
    (A.compression M.subtypeL).numericalRange ⊆ A.numericalRange :=
  A.numericalRange_compression_isometry_subset M.subtypeₗᵢ

/-- Compressing the identity operator to a complete subspace yields the identity on that
subspace. -/
@[simp] theorem compression_one_submodule (M : Submodule 𝕜 E) [CompleteSpace M] :
    (1 : E →L[𝕜] E).compression M.subtypeL = 1 :=
  compression_one_of_isometry M.subtypeₗᵢ

end CompressionRCLike

section CompressionComplex

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Compression commutes with taking the real part `ℜ`. -/
@[simp] theorem compression_realPart (A : E →L[ℂ] E) (X : F →L[ℂ] E) :
    (ℜ A : E →L[ℂ] E).compression X = (ℜ (A.compression X) : F →L[ℂ] F) := by
  rw [realPart_apply_coe, realPart_apply_coe, ← Complex.coe_smul, ← Complex.coe_smul,
    compression_smul, compression_add, star_eq_adjoint, star_eq_adjoint, adjoint_compression]

/-- Compression commutes with taking the imaginary part `ℑ`. -/
@[simp] theorem compression_imaginaryPart (A : E →L[ℂ] E) (X : F →L[ℂ] E) :
    (ℑ A : E →L[ℂ] E).compression X = (ℑ (A.compression X) : F →L[ℂ] F) := by
  rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, ← Complex.coe_smul, ← Complex.coe_smul,
    compression_smul, compression_smul, compression_sub, star_eq_adjoint, star_eq_adjoint,
    adjoint_compression]

end CompressionComplex

end ContinuousLinearMap

/-! ### Finite-Dimensional Orthonormal Matrix Model and Two-Dimensional Bridge -/

section MatrixCompression

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A linear isometric equivalence from `EuclideanSpace 𝕜 (Fin n)` onto a finite-dimensional
subspace `M` of rank `n`, built from `stdOrthonormalBasis`. -/
noncomputable def Submodule.euclideanEquivOfFinrank (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    {n : ℕ} (hn : Module.finrank 𝕜 M = n) : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] M :=
  ((stdOrthonormalBasis 𝕜 M).reindex (finCongr hn)).repr.symm

lemma Submodule.euclideanEquivOfFinrank_def (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    {n : ℕ} (hn : Module.finrank 𝕜 M = n) :
    M.euclideanEquivOfFinrank hn = ((stdOrthonormalBasis 𝕜 M).reindex (finCongr hn)).repr.symm :=
  rfl

/-- A linear isometry `EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] E` with range equal to a
finite-dimensional subspace `M` of rank `n`. -/
noncomputable def Submodule.euclideanIsometryOfFinrank (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    {n : ℕ} (hn : Module.finrank 𝕜 M = n) : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] E :=
  M.subtypeₗᵢ.comp (M.euclideanEquivOfFinrank hn).toLinearIsometry

lemma Submodule.euclideanIsometryOfFinrank_def (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    {n : ℕ} (hn : Module.finrank 𝕜 M = n) :
    M.euclideanIsometryOfFinrank hn =
      M.subtypeₗᵢ.comp (M.euclideanEquivOfFinrank hn).toLinearIsometry := rfl

@[simp, grind =] lemma Submodule.euclideanIsometryOfFinrank_apply (M : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 M] {n : ℕ} (hn : Module.finrank 𝕜 M = n) (u : EuclideanSpace 𝕜 (Fin n)) :
    M.euclideanIsometryOfFinrank hn u = (M.euclideanEquivOfFinrank hn u : E) := rfl

/-- The range of `M.euclideanIsometryOfFinrank hn` is exactly `M`. -/
@[simp] theorem Submodule.range_euclideanIsometryOfFinrank (M : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 M] {n : ℕ} (hn : Module.finrank 𝕜 M = n) :
    LinearMap.range (M.euclideanIsometryOfFinrank hn).toLinearMap = M := by
  ext v
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap,
    Submodule.euclideanIsometryOfFinrank_apply]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (M.euclideanEquivOfFinrank hn u).property, fun hv ↦ ?_⟩
  refine ⟨(M.euclideanEquivOfFinrank hn).symm ⟨v, hv⟩, ?_⟩
  simp

/-- The span of two linearly independent vectors has rank `2`. -/
theorem Submodule.finrank_span_pair_of_linearIndependent {x y : E}
    (hxy : LinearIndependent 𝕜 ![x, y]) :
    Module.finrank 𝕜 (Submodule.span 𝕜 ({x, y} : Set E)) = 2 := by
  have hrange : Set.range ![x, y] = ({x, y} : Set E) := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [← hrange, finrank_span_eq_card hxy, Fintype.card_fin]

variable [CompleteSpace E]

/-- The `n × n` compression matrix representing `A` compressed to an `n`-dimensional subspace `M`
in the orthonormal basis `M.euclideanEquivOfFinrank hn`. -/
noncomputable def ContinuousLinearMap.compressionMatrixOfFinrank (A : E →L[𝕜] E)
    (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] {n : ℕ} (hn : Module.finrank 𝕜 M = n) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).symm
    (A.compression (M.euclideanIsometryOfFinrank hn).toContinuousLinearMap)

lemma ContinuousLinearMap.compressionMatrixOfFinrank_def (A : E →L[𝕜] E)
    (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] {n : ℕ} (hn : Module.finrank 𝕜 M = n) :
    A.compressionMatrixOfFinrank M hn =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).symm
        (A.compression (M.euclideanIsometryOfFinrank hn).toContinuousLinearMap) := rfl

/-- Converting `A.compressionMatrixOfFinrank M hn` back to a Euclidean operator recovers the
isometric compression of `A` along `M.euclideanIsometryOfFinrank hn`. -/
@[simp, grind =] theorem ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank
    (A : E →L[𝕜] E) (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] {n : ℕ}
    (hn : Module.finrank 𝕜 M = n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (A.compressionMatrixOfFinrank M hn) =
      A.compression (M.euclideanIsometryOfFinrank hn).toContinuousLinearMap :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).apply_symm_apply _

/-- The numerical range of `A.compressionMatrixOfFinrank M hn` equals the numerical range of the
subspace compression `A.compression M.subtypeL`. -/
theorem ContinuousLinearMap.numericalRange_toEuclideanCLM_compressionMatrixOfFinrank
    (A : E →L[𝕜] E) (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] {n : ℕ}
    (hn : Module.finrank 𝕜 M = n) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
        (A.compressionMatrixOfFinrank M hn)).numericalRange =
      (A.compression M.subtypeL).numericalRange := by
  have : CompleteSpace M := (Submodule.isComplete_of_finiteDimensional M).completeSpace_coe
  rw [toEuclideanCLM_compressionMatrixOfFinrank]
  set U : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] M := M.euclideanEquivOfFinrank hn
  have hcomp : A.compression (M.euclideanIsometryOfFinrank hn).toContinuousLinearMap =
      (U.symm : M →L[𝕜] EuclideanSpace 𝕜 (Fin n)) ∘L (A.compression M.subtypeL) ∘L
        (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] M) := by
    have hV : (M.euclideanIsometryOfFinrank hn).toContinuousLinearMap =
        M.subtypeL ∘L (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] M) := by
      ext u; rfl
    rw [hV, compression_comp, compression_def, LinearIsometryEquiv.adjoint_eq_symm]
  rw [hcomp, numericalRange_linearIsometryEquiv_conj]

/-- The numerical range of `A.compressionMatrixOfFinrank M hn` is contained in `A.numericalRange`.
-/
theorem ContinuousLinearMap.numericalRange_toEuclideanCLM_compressionMatrixOfFinrank_subset
    (A : E →L[𝕜] E) (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] {n : ℕ}
    (hn : Module.finrank 𝕜 M = n) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
        (A.compressionMatrixOfFinrank M hn)).numericalRange ⊆ A.numericalRange := by
  rw [toEuclideanCLM_compressionMatrixOfFinrank]
  exact A.numericalRange_compression_isometry_subset (M.euclideanIsometryOfFinrank hn)

/-- Every unit vector `v ∈ M` produces a quadratic-form value `⟪v, A v⟫_𝕜` belonging to the
numerical range of the finite-dimensional matrix compression of `A` to `M`. -/
theorem ContinuousLinearMap.inner_apply_self_mem_numericalRange_compressionMatrixOfFinrank
    (A : E →L[𝕜] E) (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] {n : ℕ}
    (hn : Module.finrank 𝕜 M = n) {v : E} (hv : v ∈ M) (hv1 : ‖v‖ = 1) :
    ⟪v, A v⟫_𝕜 ∈
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
        (A.compressionMatrixOfFinrank M hn)).numericalRange := by
  have : CompleteSpace M := (Submodule.isComplete_of_finiteDimensional M).completeSpace_coe
  rw [numericalRange_toEuclideanCLM_compressionMatrixOfFinrank]
  exact mem_numericalRange_iff.mpr
    ⟨⟨v, hv⟩, by simpa using hv1, A.inner_compression_submodule_apply_self M ⟨v, hv⟩⟩

/-- Two-dimensional compression bridge: for any two linearly independent vectors `x, y : E`, there
exist a linear isometry `V : EuclideanSpace 𝕜 (Fin 2) →ₗᵢ[𝕜] E` onto `span 𝕜 {x, y}` and a
`2 × 2` matrix `B` modeling `A` compressed along `V`, whose numerical range sits inside
`A.numericalRange` and contains `⟪v, A v⟫_𝕜` for every unit vector `v ∈ span 𝕜 {x, y}`. -/
theorem ContinuousLinearMap.exists_matrix_finTwo_compression_of_linearIndependent
    (A : E →L[𝕜] E) {x y : E} (hxy : LinearIndependent 𝕜 ![x, y]) :
    ∃ (V : EuclideanSpace 𝕜 (Fin 2) →ₗᵢ[𝕜] E) (B : Matrix (Fin 2) (Fin 2) 𝕜),
      LinearMap.range V.toLinearMap = Submodule.span 𝕜 ({x, y} : Set E) ∧
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜) B = A.compression V.toContinuousLinearMap ∧
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜) B).numericalRange ⊆ A.numericalRange ∧
      ∀ v ∈ Submodule.span 𝕜 ({x, y} : Set E), ‖v‖ = 1 →
        ⟪v, A v⟫_𝕜 ∈ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜) B).numericalRange := by
  let M : Submodule 𝕜 E := Submodule.span 𝕜 ({x, y} : Set E)
  have hfin : FiniteDimensional 𝕜 M :=
    FiniteDimensional.span_of_finite 𝕜 (Set.toFinite ({x, y} : Set E))
  have hr : Module.finrank 𝕜 M = 2 := Submodule.finrank_span_pair_of_linearIndependent hxy
  exact ⟨M.euclideanIsometryOfFinrank hr, A.compressionMatrixOfFinrank M hr,
    M.range_euclideanIsometryOfFinrank hr,
    A.toEuclideanCLM_compressionMatrixOfFinrank M hr,
    A.numericalRange_toEuclideanCLM_compressionMatrixOfFinrank_subset M hr,
    fun v hv hv1 ↦ A.inner_apply_self_mem_numericalRange_compressionMatrixOfFinrank M hr hv hv1⟩

end MatrixCompression

/-! ### Affine Maps, Extreme Points, and Restriction Homeomorphisms -/

section AffineExtremePoints

variable {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- An injective affine map commutes with taking extreme points of any set `s`. -/
theorem AffineMap.image_extremePoints_of_injective (f : E →ᵃ[𝕜] F) (hf : Function.Injective f)
    (s : Set E) : f '' s.extremePoints 𝕜 = (f '' s).extremePoints 𝕜 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Set.mem_image_of_mem f hx.1, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hseg
    rw [← image_openSegment 𝕜 f x₁ x₂] at hseg
    obtain ⟨z, hz, hfz⟩ := hseg
    have hzx : z = x := hf hfz
    exact congrArg f (hx.2 hx₁ hx₂ (hzx ▸ hz))
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    refine ⟨x, ⟨hx, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩, rfl⟩
    have hfseg : f x ∈ openSegment 𝕜 (f x₁) (f x₂) := by
      rw [← image_openSegment 𝕜 f x₁ x₂]
      exact Set.mem_image_of_mem f hseg
    exact hf (hy.2 (Set.mem_image_of_mem f hx₁) (Set.mem_image_of_mem f hx₂) hfseg)

/-- An injective affine map sends extreme points of `s` to extreme points of `f '' s`. -/
lemma AffineMap.mem_image_extremePoints_of_injective (f : E →ᵃ[𝕜] F) (hf : Function.Injective f)
    {s : Set E} {x : E} (hx : x ∈ s.extremePoints 𝕜) :
    f x ∈ (f '' s).extremePoints 𝕜 := by
  rw [← f.image_extremePoints_of_injective hf s]
  exact Set.mem_image_of_mem f hx

/-- On a convex set `s`, an affine map that is injective on `s` commutes with `extremePoints`. -/
theorem AffineMap.image_extremePoints_of_injOn_of_convex (f : E →ᵃ[𝕜] F) {s : Set E}
    (hs : Convex 𝕜 s) (hf : Set.InjOn f s) :
    f '' s.extremePoints 𝕜 = (f '' s).extremePoints 𝕜 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Set.mem_image_of_mem f hx.1, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hseg
    rw [← image_openSegment 𝕜 f x₁ x₂] at hseg
    obtain ⟨z, hz, hfz⟩ := hseg
    have hzs : z ∈ s := hs.openSegment_subset hx₁ hx₂ hz
    have hzx : z = x := hf hzs hx.1 hfz
    exact congrArg f (hx.2 hx₁ hx₂ (hzx ▸ hz))
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    refine ⟨x, ⟨hx, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩, rfl⟩
    have hfseg : f x ∈ openSegment 𝕜 (f x₁) (f x₂) := by
      rw [← image_openSegment 𝕜 f x₁ x₂]
      exact Set.mem_image_of_mem f hseg
    exact hf hx₁ hx (hy.2 (Set.mem_image_of_mem f hx₁) (Set.mem_image_of_mem f hx₂) hfseg)

/-- Every affine equivalence commutes with taking extreme points. -/
@[simp] theorem AffineEquiv.image_extremePoints (e : E ≃ᵃ[𝕜] F) (s : Set E) :
    e '' s.extremePoints 𝕜 = (e '' s).extremePoints 𝕜 :=
  e.toAffineMap.image_extremePoints_of_injective e.injective s

end AffineExtremePoints

section AffineHomeomorph

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An affine equivalence from a finite-dimensional normed space restricts to a homeomorphism
between any subset `s` and its image `e '' s`. -/
noncomputable def AffineEquiv.homeomorphImageOfFiniteDimensional (e : E ≃ᵃ[𝕜] F) (s : Set E) :
    s ≃ₜ e '' s :=
  (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph.image s

lemma AffineEquiv.homeomorphImageOfFiniteDimensional_def (e : E ≃ᵃ[𝕜] F) (s : Set E) :
    e.homeomorphImageOfFiniteDimensional s =
      (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph.image s := rfl

@[simp, grind =] lemma AffineEquiv.homeomorphImageOfFiniteDimensional_apply (e : E ≃ᵃ[𝕜] F)
    (s : Set E) (x : s) :
    (e.homeomorphImageOfFiniteDimensional s x : F) = e x := rfl

@[simp, grind =] lemma AffineEquiv.homeomorphImageOfFiniteDimensional_symm_apply (e : E ≃ᵃ[𝕜] F)
    (s : Set E) (y : e '' s) :
    ((e.homeomorphImageOfFiniteDimensional s).symm y : E) = e.symm y := rfl

end AffineHomeomorph

/-! ### Explicit Real Affine Maps on `ℂ` and Numerical Range Covariance -/

namespace Complex

/-- The explicit `ℝ`-affine map `ℂ →ᵃ[ℝ] ℂ` sending
`x₁ + i x₂ ↦ (a₁ x₁ + b₁ x₂ + c₁) + i (a₂ x₁ + b₂ x₂ + c₂)`. -/
def affineMapOfRealMatrix (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : ℂ →ᵃ[ℝ] ℂ where
  toFun z := ⟨a₁ * z.re + b₁ * z.im + c₁, a₂ * z.re + b₂ * z.im + c₂⟩
  linear :=
    { toFun := fun z ↦ ⟨a₁ * z.re + b₁ * z.im, a₂ * z.re + b₂ * z.im⟩
      map_add' := fun z w ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r z ↦ by apply Complex.ext <;> simp <;> ring }
  map_vadd' := fun z w ↦ by apply Complex.ext <;> simp <;> ring

lemma affineMapOfRealMatrix_def (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (z : ℂ) :
    affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ z =
      ⟨a₁ * z.re + b₁ * z.im + c₁, a₂ * z.re + b₂ * z.im + c₂⟩ := rfl

@[simp, grind =] lemma affineMapOfRealMatrix_re (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (z : ℂ) :
    (affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ z).re = a₁ * z.re + b₁ * z.im + c₁ := rfl

@[simp, grind =] lemma affineMapOfRealMatrix_im (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (z : ℂ) :
    (affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ z).im = a₂ * z.re + b₂ * z.im + c₂ := rfl

/-- Complex-coefficient form of `affineMapOfRealMatrix`. -/
lemma affineMapOfRealMatrix_apply_eq (a b c z : ℂ) :
    affineMapOfRealMatrix a.re a.im b.re b.im c.re c.im z =
      a * (z.re : ℂ) + b * (z.im : ℂ) + c := by
  apply Complex.ext <;> simp

/-- Explicit `ℝ`-affine equivalence on `ℂ` associated to a real `2 × 2` matrix with nonzero
determinant `a₁ * b₂ - a₂ * b₁ ≠ 0`. -/
noncomputable def affineEquivOfRealMatrix (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) : ℂ ≃ᵃ[ℝ] ℂ where
  toFun z := ⟨a₁ * z.re + b₁ * z.im + c₁, a₂ * z.re + b₂ * z.im + c₂⟩
  invFun w :=
    ⟨(b₂ * (w.re - c₁) - b₁ * (w.im - c₂)) / (a₁ * b₂ - a₂ * b₁),
      (-a₂ * (w.re - c₁) + a₁ * (w.im - c₂)) / (a₁ * b₂ - a₂ * b₁)⟩
  left_inv z := by
    apply Complex.ext <;> dsimp only <;> rw [div_eq_iff hdet] <;> ring
  right_inv w := by
    apply Complex.ext <;> dsimp only <;>
      rw [mul_div_assoc', mul_div_assoc', ← add_div, ← eq_sub_iff_add_eq, div_eq_iff hdet] <;> ring
  linear :=
    { toFun := fun z ↦ ⟨a₁ * z.re + b₁ * z.im, a₂ * z.re + b₂ * z.im⟩
      invFun := fun w ↦
        ⟨(b₂ * w.re - b₁ * w.im) / (a₁ * b₂ - a₂ * b₁),
          (-a₂ * w.re + a₁ * w.im) / (a₁ * b₂ - a₂ * b₁)⟩
      left_inv := fun z ↦ by
        apply Complex.ext <;> dsimp only <;> rw [div_eq_iff hdet] <;> ring
      right_inv := fun w ↦ by
        apply Complex.ext <;> dsimp only <;>
          rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet] <;> ring
      map_add' := fun z w ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r z ↦ by apply Complex.ext <;> simp <;> ring }
  map_vadd' := fun z w ↦ by apply Complex.ext <;> simp <;> ring

@[simp, grind =] lemma affineEquivOfRealMatrix_apply (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (z : ℂ) :
    affineEquivOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ hdet z =
      affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ z := rfl

@[simp, grind =] lemma affineEquivOfRealMatrix_symm_apply (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (w : ℂ) :
    (affineEquivOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ hdet).symm w =
      ⟨(b₂ * (w.re - c₁) - b₁ * (w.im - c₂)) / (a₁ * b₂ - a₂ * b₁),
        (-a₂ * (w.re - c₁) + a₁ * (w.im - c₂)) / (a₁ * b₂ - a₂ * b₁)⟩ := rfl

@[simp] lemma toAffineMap_affineEquivOfRealMatrix (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    (affineEquivOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ hdet).toAffineMap =
      affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ := rfl

/-- `affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂` is injective if and only if its real determinant
`a₁ * b₂ - a₂ * b₁` is nonzero. -/
theorem injective_affineMapOfRealMatrix_iff (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    Function.Injective (affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂) ↔ a₁ * b₂ - a₂ * b₁ ≠ 0 := by
  refine ⟨fun hinj hdet ↦ ?_, fun hdet ↦ (affineEquivOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ hdet).injective⟩
  by_cases h1 : a₁ ≠ 0 ∨ b₁ ≠ 0
  · have hne : (⟨-b₁, a₁⟩ : ℂ) ≠ 0 := by
      intro h0
      have hre : -b₁ = 0 := congrArg Complex.re h0
      have him : a₁ = 0 := congrArg Complex.im h0
      rcases h1 with ha | hb
      · exact ha him
      · exact hb (neg_eq_zero.mp hre)
    refine hne (hinj ?_)
    apply Complex.ext
    · simp; ring
    · simp; linarith
  · push Not at h1
    rcases h1 with ⟨ha1, hb1⟩
    by_cases h2 : a₂ ≠ 0 ∨ b₂ ≠ 0
    · have hne : (⟨-b₂, a₂⟩ : ℂ) ≠ 0 := by
        intro h0
        have hre : -b₂ = 0 := congrArg Complex.re h0
        have him : a₂ = 0 := congrArg Complex.im h0
        rcases h2 with ha | hb
        · exact ha him
        · exact hb (neg_eq_zero.mp hre)
      refine hne (hinj ?_)
      apply Complex.ext
      · simp [ha1, hb1]
      · simp; ring
    · push Not at h2
      rcases h2 with ⟨ha2, hb2⟩
      exact one_ne_zero (hinj (by apply Complex.ext <;> simp [ha1, hb1, ha2, hb2]))

/-- `affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂` is bijective if and only if its real determinant
`a₁ * b₂ - a₂ * b₁` is nonzero. -/
theorem bijective_affineMapOfRealMatrix_iff (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    Function.Bijective (affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂) ↔ a₁ * b₂ - a₂ * b₁ ≠ 0 :=
  ⟨fun h ↦ (injective_affineMapOfRealMatrix_iff a₁ a₂ b₁ b₂ c₁ c₂).mp h.1,
    fun h ↦ (affineEquivOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ h).bijective⟩

end Complex

namespace ContinuousLinearMap

section RealAffineNumericalRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Real-affine covariance of the numerical range: the numerical range of
`a • ℜ A + b • ℑ A + c • 1` is the image of `A.numericalRange` under the real affine map
determined by `a, b, c : ℂ`. -/
theorem numericalRange_realPart_imaginaryPart_linearComb (A : E →L[ℂ] E) (a b c : ℂ) :
    (a • (ℜ A : E →L[ℂ] E) + b • (ℑ A : E →L[ℂ] E) + c • (1 : E →L[ℂ] E)).numericalRange =
      Complex.affineMapOfRealMatrix a.re a.im b.re b.im c.re c.im '' A.numericalRange := by
  ext w
  simp only [mem_numericalRange_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟪x, A x⟫_ℂ, ⟨x, hx, rfl⟩, ?_⟩
    rw [Complex.affineMapOfRealMatrix_apply_eq]
    simp only [add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
      inner_realPart_apply_self, inner_imaginaryPart_apply_self]
    rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [Complex.affineMapOfRealMatrix_apply_eq]
    simp only [add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
      inner_realPart_apply_self, inner_imaginaryPart_apply_self]
    rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one]

/-- Explicit six-real-parameter form of real-affine numerical-range covariance. -/
theorem numericalRange_realPart_imaginaryPart_realCoeffs (A : E →L[ℂ] E)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    (((a₁ : ℂ) + Complex.I * a₂) • (ℜ A : E →L[ℂ] E) +
      ((b₁ : ℂ) + Complex.I * b₂) • (ℑ A : E →L[ℂ] E) +
      ((c₁ : ℂ) + Complex.I * c₂) • (1 : E →L[ℂ] E)).numericalRange =
      Complex.affineMapOfRealMatrix a₁ a₂ b₁ b₂ c₁ c₂ '' A.numericalRange := by
  simpa using A.numericalRange_realPart_imaginaryPart_linearComb
    ((a₁ : ℂ) + Complex.I * a₂) ((b₁ : ℂ) + Complex.I * b₂) ((c₁ : ℂ) + Complex.I * c₂)

/-- When `a.re * b.im - a.im * b.re ≠ 0`, the extreme points of the numerical range of
`a • ℜ A + b • ℑ A + c • 1` are the exact affine image of the extreme points of
`A.numericalRange`. -/
theorem extremePoints_numericalRange_realPart_imaginaryPart_linearComb (A : E →L[ℂ] E)
    (a b c : ℂ) (hdet : a.re * b.im - a.im * b.re ≠ 0) :
    (a • (ℜ A : E →L[ℂ] E) + b • (ℑ A : E →L[ℂ] E) +
        c • (1 : E →L[ℂ] E)).numericalRange.extremePoints ℝ =
      Complex.affineMapOfRealMatrix a.re a.im b.re b.im c.re c.im ''
        A.numericalRange.extremePoints ℝ := by
  rw [numericalRange_realPart_imaginaryPart_linearComb]
  exact ((Complex.affineMapOfRealMatrix a.re a.im b.re b.im c.re
      c.im).image_extremePoints_of_injective
    ((Complex.injective_affineMapOfRealMatrix_iff _ _ _ _ _ _).mpr hdet) _).symm

/-- When `a.re * b.im - a.im * b.re ≠ 0`, the numerical range of `A` is homeomorphic to the
numerical range of `a • ℜ A + b • ℑ A + c • 1`. -/
noncomputable def numericalRangeRealPartImaginaryPartHomeomorph (A : E →L[ℂ] E)
    (a b c : ℂ) (hdet : a.re * b.im - a.im * b.re ≠ 0) :
    A.numericalRange ≃ₜ
      (a • (ℜ A : E →L[ℂ] E) + b • (ℑ A : E →L[ℂ] E) + c • (1 : E →L[ℂ] E)).numericalRange :=
  ((Complex.affineEquivOfRealMatrix a.re a.im b.re b.im c.re c.im
    hdet).homeomorphImageOfFiniteDimensional A.numericalRange).trans
    (Homeomorph.setCongr (A.numericalRange_realPart_imaginaryPart_linearComb a b c).symm)

lemma numericalRangeRealPartImaginaryPartHomeomorph_def (A : E →L[ℂ] E)
    (a b c : ℂ) (hdet : a.re * b.im - a.im * b.re ≠ 0) :
    A.numericalRangeRealPartImaginaryPartHomeomorph a b c hdet =
      ((Complex.affineEquivOfRealMatrix a.re a.im b.re b.im c.re c.im
        hdet).homeomorphImageOfFiniteDimensional A.numericalRange).trans
        (Homeomorph.setCongr (A.numericalRange_realPart_imaginaryPart_linearComb a b c).symm) := rfl

@[simp, grind =] lemma numericalRangeRealPartImaginaryPartHomeomorph_apply (A : E →L[ℂ] E)
    (a b c : ℂ) (hdet : a.re * b.im - a.im * b.re ≠ 0) (z : A.numericalRange) :
    (A.numericalRangeRealPartImaginaryPartHomeomorph a b c hdet z : ℂ) =
      Complex.affineMapOfRealMatrix a.re a.im b.re b.im c.re c.im z := rfl

@[simp, grind =] lemma numericalRangeRealPartImaginaryPartHomeomorph_symm_apply (A : E →L[ℂ] E)
    (a b c : ℂ) (hdet : a.re * b.im - a.im * b.re ≠ 0)
    (w : (a • (ℜ A : E →L[ℂ] E) + b • (ℑ A : E →L[ℂ] E) +
      c • (1 : E →L[ℂ] E)).numericalRange) :
    ((A.numericalRangeRealPartImaginaryPartHomeomorph a b c hdet).symm w : ℂ) =
      (Complex.affineEquivOfRealMatrix a.re a.im b.re b.im c.re c.im hdet).symm w := rfl

end RealAffineNumericalRange

/-! ### Concrete Two-Dimensional Non-Vacuity Witnesses -/

section Witnesses

/-- The `2 × 2` complex Jordan shift matrix `[[0, 1], [0, 0]]`. -/
def jordanShiftMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

lemma jordanShiftMatrixFinTwo_def :
    jordanShiftMatrixFinTwo =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0) := rfl

@[simp, grind =] lemma jordanShiftMatrixFinTwo_apply (i j : Fin 2) :
    jordanShiftMatrixFinTwo i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- The `2 × 2` complex Jordan shift matrix is not normal. -/
theorem not_isStarNormal_jordanShiftMatrixFinTwo : ¬ IsStarNormal jordanShiftMatrixFinTwo := by
  intro h
  have hcomm := congrFun (congrFun h.star_comm_self.eq 0) 0
  simp [Matrix.mul_apply, Matrix.star_apply, jordanShiftMatrixFinTwo_apply] at hcomm

/-- Non-vacuity witness for `linearIndependent_realPart_imaginaryPart_one_of_not_isStarNormal` on
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem linearIndependent_realPart_imaginaryPart_one_jordanShiftMatrixFinTwo :
    LinearIndependent ℂ
      ![(ℜ jordanShiftMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℂ),
        (ℑ jordanShiftMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℂ), 1] :=
  linearIndependent_realPart_imaginaryPart_one_of_not_isStarNormal
    not_isStarNormal_jordanShiftMatrixFinTwo

/-- Non-vacuity witness for `linearIndependent_realPart_imaginaryPart_one_of_not_isStarNormal` on
`EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
theorem linearIndependent_realPart_imaginaryPart_one_toEuclideanCLM_jordanShift :
    LinearIndependent ℂ
      ![(ℜ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        (ℑ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)), 1] := by
  refine linearIndependent_realPart_imaginaryPart_one_of_not_isStarNormal fun h ↦ ?_
  refine not_isStarNormal_jordanShiftMatrixFinTwo ⟨?_⟩
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
  rw [map_mul, map_mul, map_star]
  exact h.star_comm_self.eq

private lemma toEuclideanCLM_jordanShiftMatrixFinTwo_single_zero :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, jordanShiftMatrixFinTwo_apply]

private lemma toEuclideanCLM_jordanShiftMatrixFinTwo_single_one :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  ext i
  fin_cases i <;>
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, jordanShiftMatrixFinTwo_apply]

/-- Compressing the `2 × 2` complex Jordan shift operator to the coordinate line `span ℂ {e₀}`
yields numerical range `{0}`. -/
theorem numericalRange_compression_span_single_zero_jordanShift :
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo).compression
      (Submodule.span ℂ ({EuclideanSpace.single (0 : Fin 2) (1 : ℂ)} :
        Set (EuclideanSpace ℂ (Fin 2)))).subtypeL).numericalRange = {0} := by
  let M : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    Submodule.span ℂ ({EuclideanSpace.single (0 : Fin 2) (1 : ℂ)} :
      Set (EuclideanSpace ℂ (Fin 2)))
  change ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo).compression
    M.subtypeL).numericalRange = {0}
  have hzero :
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo).compression
        M.subtypeL = 0 := by
    refine ContinuousLinearMap.ext fun ⟨v, hv⟩ ↦ ?_
    refine ext_inner_left ℂ fun ⟨w, hw⟩ ↦ ?_
    rw [inner_compression_apply, zero_apply, inner_zero_right]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [map_smul, toEuclideanCLM_jordanShiftMatrixFinTwo_single_zero]
  have : Nontrivial M :=
    ⟨⟨⟨EuclideanSpace.single 0 1, Submodule.subset_span (Set.mem_singleton _)⟩, 0, by
      intro h
      have := congrArg (fun u : M ↦ (u : EuclideanSpace ℂ (Fin 2)).ofLp 0) h
      simp at this⟩⟩
  rw [hzero, numericalRange_zero]

/-- Strict compression inclusion witness: compressing the `2 × 2` Jordan shift to `span ℂ {e₀}`
strictly shrinks its numerical range (since `1 / 2` lies in the full numerical range). -/
theorem numericalRange_compression_span_single_zero_jordanShift_ssubset :
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo).compression
      (Submodule.span ℂ ({EuclideanSpace.single (0 : Fin 2) (1 : ℂ)} :
        Set (EuclideanSpace ℂ (Fin 2)))).subtypeL).numericalRange ⊂
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo).numericalRange := by
  let M : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    Submodule.span ℂ ({EuclideanSpace.single (0 : Fin 2) (1 : ℂ)} :
      Set (EuclideanSpace ℂ (Fin 2)))
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        jordanShiftMatrixFinTwo).numericalRange_compression_submodule_subset M, ?_⟩
  rw [numericalRange_compression_span_single_zero_jordanShift]
  intro heq
  have hmem : ((1 / 2 : ℝ) : ℂ) ∈
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo).numericalRange := by
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let u : EuclideanSpace ℂ (Fin 2) := ((Real.sqrt 2)⁻¹ : ℂ) • (e₀ + e₁)
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
    have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth.1 0, RCLike.ofReal_one, one_pow]
    have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have hsum_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [e₀, e₁, Fin.sum_univ_two]
        norm_num
      rw [hsum_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
    refine mem_numericalRange_iff.mpr ⟨u, hu, ?_⟩
    have hTu : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo u =
        ((Real.sqrt 2)⁻¹ : ℂ) • e₀ := by
      simp only [u, e₀, e₁, map_smul, map_add, toEuclideanCLM_jordanShiftMatrixFinTwo_single_zero,
        toEuclideanCLM_jordanShiftMatrixFinTwo_single_one, zero_add]
    rw [hTu, inner_smul_left, inner_smul_right, inner_add_left, h00, h10, add_zero, mul_one,
      map_inv₀, Complex.conj_ofReal]
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    norm_num
  rw [← heq, Set.mem_singleton_iff] at hmem
  norm_num at hmem

end Witnesses

end ContinuousLinearMap
