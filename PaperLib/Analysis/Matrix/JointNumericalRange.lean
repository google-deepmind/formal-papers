module

public import PaperLib.Analysis.Matrix.NumericalRangeTwo

/-!
# Joint Numerical Ranges, Bloch–Hopf Ellipsoids, and Au-Yeung–Tsing Convexity

For square matrices over `ℝ` or `ℂ` (`[RCLike 𝕜]`), this module develops the nonzero isotropic cone
$S_0(M) = \{x \neq 0 : \langle x, M x \rangle = 0\}$, the joint numerical range $W(A)$, the pair
numerical range $W(A, B) \subseteq \mathbb{K}^2$, and the real Hermitian joint numerical range
$W_{\mathbb{R}}(A) \subseteq \mathbb{R}^\iota$: compactness, unitary and isometric compression
invariance, real-linear pushforward, Cartesian pair equivalence $\mathbb{R}^4 \simeq_{\mathbb{R}}
\mathbb{C}^2$, `Fin 2` Bloch–Hopf sphere parameterization and ellipsoid line intersection, and
Au-Yeung–Tsing path-connectedness of $S_0(M)$ and convexity of $W_{\mathbb{R}}(H_0, H_1, H_2)$ for
`3 ≤ Fintype.card n` (with sharp `Fin 2` counterexamples).

## Main declarations

- `Matrix.isotropicCone`, `Matrix.jointNumericalRange`, `Matrix.pairNumericalRange`,
  `Matrix.hermitianJointNumericalRange`: core definitions and membership APIs.
- `Matrix.isCompact_jointNumericalRange`, `Matrix.isCompact_pairNumericalRange`,
  `Matrix.isCompact_hermitianJointNumericalRange`,
  `Matrix.jointNumericalRange_conjTranspose_mul_mul_unitary`,
  `Matrix.pairNumericalRange_conjTranspose_mul_mul_unitary`,
  `Matrix.hermitianJointNumericalRange_conjTranspose_mul_mul_unitary`,
  `Matrix.image_linearMap_hermitianJointNumericalRange`, `Matrix.pairComplexRealLinearEquiv`,
  `Matrix.image_pairComplexRealLinearEquiv_hermitianJointNumericalRange`.
- `Matrix.hermitianBlochLinear`, `Matrix.hermitianJointNumericalRange_fin_two_eq_image_sphere`,
  `Matrix.exists_mem_affine_image_sphere_inter_line_of_mem_convexHull`,
  `Matrix.exists_mem_hermitianJointNumericalRange_fin_two_inter_line`.
- `Matrix.joinedIn_isotropicCone`, `Matrix.isPathConnected_isotropicCone_of_nonempty`,
  `Matrix.exists_mem_isotropicCone_not_joinedIn_fin_two`,
  `Matrix.convex_hermitianJointNumericalRange_fin_three`,
  `Matrix.hermitianJointNumericalRange_pauli_fin_two`,
  `Matrix.not_convex_hermitianJointNumericalRange_pauli_fin_two`.

## References

* Vadym Koval, Patryk Pagacz, *Matrix pencils with the numerical range equal to the whole
  complex plane*, arXiv:2205.05051 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace unitInterval

namespace Matrix

/-! ### 1. Isotropic Cones and Joint Numerical Ranges -/

section PrivateAlgebraHelpers

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by nlinarith [norm_nonneg x]

private lemma inner_toEuclideanLin_eq_dotProduct {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 m)
    (y : EuclideanSpace 𝕜 n) :
    ⟪x, A.toEuclideanLin y⟫_𝕜 = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_conjTranspose_self {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ⟪x, Aᴴ.toEuclideanLin x⟫_𝕜 = star ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, RCLike.star_def,
    inner_conj_symm]

private lemma inner_conj_toEuclideanLin {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (V : Matrix n m 𝕜) (A : Matrix n n 𝕜)
    (x y : EuclideanSpace 𝕜 m) :
    ⟪x, (Vᴴ * A * V).toEuclideanLin y⟫_𝕜 =
      ⟪V.toEuclideanLin x, A.toEuclideanLin (V.toEuclideanLin y)⟫_𝕜 := by
  rw [Matrix.mul_assoc, toEuclideanLin, toLpLin_mul, toLpLin_mul, LinearMap.comp_apply,
    LinearMap.comp_apply, ← toEuclideanLin, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

private lemma norm_toEuclideanLin_of_conjTranspose_mul_self_eq_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1)
    (y : EuclideanSpace 𝕜 m) : ‖V.toEuclideanLin y‖ = ‖y‖ := by
  classical
  have hnorm : ⟪V.toEuclideanLin y, V.toEuclideanLin y⟫_𝕜 = ⟪y, y⟫_𝕜 := by
    simpa [hV] using (inner_conj_toEuclideanLin V (1 : Matrix n n 𝕜) y y).symm
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hnorm
  have hsq : ‖V.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast hnorm
  nlinarith [norm_nonneg (V.toEuclideanLin y), norm_nonneg y]

private lemma conj_unitary_cancel {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = A := by
  have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  calc (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by
        simp [conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = A := by rw [h2, Matrix.one_mul, Matrix.mul_one]

private lemma continuous_inner_toEuclideanLin {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    Continuous fun x : EuclideanSpace 𝕜 n ↦ ⟪x, A.toEuclideanLin x⟫_𝕜 :=
  continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional

private lemma inner_eq_ofReal_re_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : EuclideanSpace ℂ n) :
    ⟪x, H.toEuclideanLin x⟫_ℂ = ((⟪x, H.toEuclideanLin x⟫_ℂ).re : ℂ) := by
  have hadj := inner_conjTranspose_self H x
  rw [hH.eq, Complex.star_def] at hadj
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hadj.symm)

private lemma norm_inv_smul_eq_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) : ‖(‖x‖ : 𝕜)⁻¹ • x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

@[simp]
private lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp

end PrivateAlgebraHelpers

section IsotropicConeAndDefs

variable {𝕜 ι n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The nonzero isotropic cone `{x ≠ 0 | ⟪x, M x⟫_𝕜 = 0}` of a square matrix `M`. -/
def isotropicCone (M : Matrix n n 𝕜) : Set (EuclideanSpace 𝕜 n) :=
  {x | x ≠ 0 ∧ ⟪x, M.toEuclideanLin x⟫_𝕜 = 0}

/-- Definitional expansion of `Matrix.isotropicCone`. -/
theorem isotropicCone_def (M : Matrix n n 𝕜) :
    M.isotropicCone = {x | x ≠ 0 ∧ ⟪x, M.toEuclideanLin x⟫_𝕜 = 0} := by rfl

@[simp, grind =]
theorem mem_isotropicCone_iff {M : Matrix n n 𝕜} {x : EuclideanSpace 𝕜 n} :
    x ∈ M.isotropicCone ↔ x ≠ 0 ∧ ⟪x, M.toEuclideanLin x⟫_𝕜 = 0 := by rfl

/-- `M.isotropicCone` is invariant under nonzero scalar multiplication. -/
theorem smul_mem_isotropicCone {M : Matrix n n 𝕜} {x : EuclideanSpace 𝕜 n}
    (hx : x ∈ M.isotropicCone) {c : 𝕜} (hc : c ≠ 0) : c • x ∈ M.isotropicCone :=
  ⟨smul_ne_zero hc hx.1, by rw [map_smul, inner_smul_left, inner_smul_right, hx.2, mul_zero,
    mul_zero]⟩

/-- Conjugate transposition preserves the isotropic cone: `Mᴴ.isotropicCone = M.isotropicCone`. -/
@[simp]
theorem isotropicCone_conjTranspose (M : Matrix n n 𝕜) :
    Mᴴ.isotropicCone = M.isotropicCone := by
  ext x; simp only [mem_isotropicCone_iff, inner_conjTranspose_self, star_eq_zero]

/-- The joint numerical range `{w : ι → 𝕜 | ∃ x, ‖x‖ = 1 ∧ ∀ i, ⟪x, A i x⟫_𝕜 = w i}`. -/
def jointNumericalRange (A : ι → Matrix n n 𝕜) : Set (ι → 𝕜) :=
  {w | ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ ∀ i, ⟪x, (A i).toEuclideanLin x⟫_𝕜 = w i}

/-- Definitional expansion of `Matrix.jointNumericalRange`. -/
theorem jointNumericalRange_def (A : ι → Matrix n n 𝕜) :
    jointNumericalRange A =
      {w | ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ ∀ i, ⟪x, (A i).toEuclideanLin x⟫_𝕜 = w i} := by rfl

@[simp, grind =]
theorem mem_jointNumericalRange_iff {A : ι → Matrix n n 𝕜} {w : ι → 𝕜} :
    w ∈ jointNumericalRange A ↔
      ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ ∀ i, ⟪x, (A i).toEuclideanLin x⟫_𝕜 = w i := by rfl

/-- The pair numerical range `{(⟪x, A x⟫_𝕜, ⟪x, B x⟫_𝕜) | ‖x‖ = 1}` of two square matrices. -/
def pairNumericalRange (A B : Matrix n n 𝕜) : Set (𝕜 × 𝕜) :=
  {p | ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧
    ⟪x, A.toEuclideanLin x⟫_𝕜 = p.1 ∧ ⟪x, B.toEuclideanLin x⟫_𝕜 = p.2}

/-- Definitional expansion of `Matrix.pairNumericalRange`. -/
theorem pairNumericalRange_def (A B : Matrix n n 𝕜) :
    pairNumericalRange A B = {p | ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧
      ⟪x, A.toEuclideanLin x⟫_𝕜 = p.1 ∧ ⟪x, B.toEuclideanLin x⟫_𝕜 = p.2} := by rfl

@[simp, grind =]
theorem mem_pairNumericalRange_iff {A B : Matrix n n 𝕜} {p : 𝕜 × 𝕜} :
    p ∈ pairNumericalRange A B ↔ ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧
      ⟪x, A.toEuclideanLin x⟫_𝕜 = p.1 ∧ ⟪x, B.toEuclideanLin x⟫_𝕜 = p.2 := by rfl

end IsotropicConeAndDefs

section HermitianJointDef

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The real Hermitian joint numerical range
`{w : ι → ℝ | ∃ x, ‖x‖ = 1 ∧ ∀ i, (⟪x, A i x⟫_ℂ).re = w i}`. -/
def hermitianJointNumericalRange (A : ι → Matrix n n ℂ) : Set (ι → ℝ) :=
  {w | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ∀ i, (⟪x, (A i).toEuclideanLin x⟫_ℂ).re = w i}

/-- Definitional expansion of `Matrix.hermitianJointNumericalRange`. -/
theorem hermitianJointNumericalRange_def (A : ι → Matrix n n ℂ) :
    hermitianJointNumericalRange A =
      {w | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ∀ i, (⟪x, (A i).toEuclideanLin x⟫_ℂ).re = w i} := by
  rfl

@[simp, grind =]
theorem mem_hermitianJointNumericalRange_iff {A : ι → Matrix n n ℂ} {w : ι → ℝ} :
    w ∈ hermitianJointNumericalRange A ↔
      ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ∀ i, (⟪x, (A i).toEuclideanLin x⟫_ℂ).re = w i := by rfl

end HermitianJointDef

section BasicJointProperties

variable {𝕜 ι m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

@[simp]
theorem jointNumericalRange_eq_empty_of_isEmpty [IsEmpty n] (A : ι → Matrix n n 𝕜) :
    jointNumericalRange A = ∅ := by
  ext w; refine ⟨fun ⟨x, hx, _⟩ ↦ by simp [Subsingleton.elim x 0] at hx, False.elim⟩

@[simp]
theorem pairNumericalRange_eq_empty_of_isEmpty [IsEmpty n] (A B : Matrix n n 𝕜) :
    pairNumericalRange A B = ∅ := by
  ext p; refine ⟨fun ⟨x, hx, _⟩ ↦ by simp [Subsingleton.elim x 0] at hx, False.elim⟩

/-- `jointNumericalRange A` is nonempty if and only if `n` is nonempty. -/
@[simp]
theorem jointNumericalRange_nonempty_iff {A : ι → Matrix n n 𝕜} :
    (jointNumericalRange A).Nonempty ↔ Nonempty n := by
  refine ⟨fun ⟨_, x, hx, _⟩ ↦ ?_, fun ⟨j⟩ ↦
    ⟨_, EuclideanSpace.single j (1 : 𝕜), by simp, fun _ ↦ rfl⟩⟩
  by_contra hn; have : IsEmpty n := not_nonempty_iff.mp hn; simp [Subsingleton.elim x 0] at hx

/-- `pairNumericalRange A B` is nonempty if and only if `n` is nonempty. -/
@[simp]
theorem pairNumericalRange_nonempty_iff {A B : Matrix n n 𝕜} :
    (pairNumericalRange A B).Nonempty ↔ Nonempty n := by
  refine ⟨fun ⟨_, x, hx, _⟩ ↦ ?_, fun ⟨j⟩ ↦
    ⟨(_, _), EuclideanSpace.single j (1 : 𝕜), by simp, rfl, rfl⟩⟩
  by_contra hn; have : IsEmpty n := not_nonempty_iff.mp hn; simp [Subsingleton.elim x 0] at hx

/-- `jointNumericalRange A` is compact in the product topology on `ι → 𝕜`. -/
theorem isCompact_jointNumericalRange (A : ι → Matrix n n 𝕜) :
    IsCompact (jointNumericalRange A) := by
  have heq : jointNumericalRange A =
      (fun (x : EuclideanSpace 𝕜 n) i ↦ ⟪x, (A i).toEuclideanLin x⟫_𝕜) '' Metric.sphere 0 1 := by
    ext w; simp [mem_jointNumericalRange_iff, funext_iff]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).image
    (continuous_pi fun i ↦ continuous_inner_toEuclideanLin (A i))

/-- `pairNumericalRange A B` is compact in `𝕜 × 𝕜`. -/
theorem isCompact_pairNumericalRange (A B : Matrix n n 𝕜) :
    IsCompact (pairNumericalRange A B) := by
  have heq : pairNumericalRange A B =
      (fun x : EuclideanSpace 𝕜 n ↦ (⟪x, A.toEuclideanLin x⟫_𝕜, ⟪x, B.toEuclideanLin x⟫_𝕜)) ''
        Metric.sphere 0 1 := by ext ⟨p₁, p₂⟩; simp [mem_pairNumericalRange_iff]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).image
    ((continuous_inner_toEuclideanLin A).prodMk (continuous_inner_toEuclideanLin B))

/-- Isometric compression (`Vᴴ * V = 1`) shrinks `jointNumericalRange`. -/
theorem jointNumericalRange_conjTranspose_mul_mul_subset {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1)
    (A : ι → Matrix n n 𝕜) :
    jointNumericalRange (fun i ↦ Vᴴ * A i * V) ⊆ jointNumericalRange A := by
  rintro w ⟨y, hy, hw⟩
  exact ⟨V.toEuclideanLin y, by rw [norm_toEuclideanLin_of_conjTranspose_mul_self_eq_one hV, hy],
    fun i ↦ (inner_conj_toEuclideanLin V (A i) y y).symm.trans (hw i)⟩

/-- Isometric compression (`Vᴴ * V = 1`) shrinks `pairNumericalRange`. -/
theorem pairNumericalRange_conjTranspose_mul_mul_subset {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1)
    (A B : Matrix n n 𝕜) :
    pairNumericalRange (Vᴴ * A * V) (Vᴴ * B * V) ⊆ pairNumericalRange A B := by
  rintro ⟨p₁, p₂⟩ ⟨y, hy, h1, h2⟩
  exact ⟨V.toEuclideanLin y, by rw [norm_toEuclideanLin_of_conjTranspose_mul_self_eq_one hV, hy],
    (inner_conj_toEuclideanLin V A y y).symm.trans h1,
    (inner_conj_toEuclideanLin V B y y).symm.trans h2⟩

/-- Simultaneous unitary similarity preserves `jointNumericalRange`. -/
theorem jointNumericalRange_conjTranspose_mul_mul_unitary {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (A : ι → Matrix n n 𝕜) :
    jointNumericalRange (fun i ↦ Uᴴ * A i * U) = jointNumericalRange A := by
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h2 : (Uᴴ)ᴴ * Uᴴ = 1 := by
    simpa [conjTranspose_conjTranspose, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  refine Subset.antisymm (jointNumericalRange_conjTranspose_mul_mul_subset h1 A) fun w hw ↦ ?_
  have hrev := jointNumericalRange_conjTranspose_mul_mul_subset h2 (fun i ↦ Uᴴ * A i * U)
  have hcancel : (fun i ↦ (Uᴴ)ᴴ * (Uᴴ * A i * U) * Uᴴ) = A :=
    funext fun i ↦ conj_unitary_cancel hU (A i)
  rw [hcancel] at hrev; exact hrev hw

/-- Simultaneous unitary similarity preserves `pairNumericalRange`. -/
theorem pairNumericalRange_conjTranspose_mul_mul_unitary {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (A B : Matrix n n 𝕜) :
    pairNumericalRange (Uᴴ * A * U) (Uᴴ * B * U) = pairNumericalRange A B := by
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h2 : (Uᴴ)ᴴ * Uᴴ = 1 := by
    simpa [conjTranspose_conjTranspose, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  refine Subset.antisymm (pairNumericalRange_conjTranspose_mul_mul_subset h1 A B) ?_
  have hrev := pairNumericalRange_conjTranspose_mul_mul_subset h2 (Uᴴ * A * U) (Uᴴ * B * U)
  rwa [conj_unitary_cancel hU A, conj_unitary_cancel hU B] at hrev

end BasicJointProperties

section CartesianMatrixAlgebra

variable {ι n : Type*}

/-- Any real linear combination `∑ i, (c i : ℂ) • A i` of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum_ofReal_smul [Fintype ι] (c : ι → ℝ) {A : ι → Matrix n n ℂ}
    (hA : ∀ i, (A i).IsHermitian) : (∑ i, (c i : ℂ) • A i).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hA i).eq]

/-- Canonical `ℝ`-linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ` assembling real and imaginary
parts into two complex coordinates. -/
def pairComplexRealLinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ where
  toFun r := (⟨r 0, r 1⟩, ⟨r 2, r 3⟩)
  invFun p := ![p.1.re, p.1.im, p.2.re, p.2.im]
  map_add' _ _ := Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext (by simp) (by simp))
  map_smul' _ _ := Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext (by simp) (by simp))
  left_inv r := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Definitional expansion of `Matrix.pairComplexRealLinearEquiv`. -/
theorem pairComplexRealLinearEquiv_def (r : Fin 4 → ℝ) :
    pairComplexRealLinearEquiv r = (⟨r 0, r 1⟩, ⟨r 2, r 3⟩) := by rfl

@[simp, grind =]
theorem pairComplexRealLinearEquiv_apply (r : Fin 4 → ℝ) :
    pairComplexRealLinearEquiv r = (⟨r 0, r 1⟩, ⟨r 2, r 3⟩) := by rfl

@[simp, grind =]
theorem pairComplexRealLinearEquiv_symm_apply (p : ℂ × ℂ) :
    pairComplexRealLinearEquiv.symm p = ![p.1.re, p.1.im, p.2.re, p.2.im] := by rfl

/-- The Hermitian part `(1 / 2 : ℂ) • (M + Mᴴ)` of any complex square matrix `M` is Hermitian. -/
theorem isHermitian_half_smul_add_conjTranspose (M : Matrix n n ℂ) :
    ((1 / 2 : ℂ) • (M + Mᴴ)).IsHermitian := by
  ext i j; apply Complex.ext <;> simp <;> ring

/-- The imaginary-part matrix `(-Complex.I / 2) • (M - Mᴴ)` of any complex matrix is Hermitian. -/
theorem isHermitian_neg_I_div_two_smul_sub_conjTranspose (M : Matrix n n ℂ) :
    ((-Complex.I / 2) • (M - Mᴴ)).IsHermitian := by
  ext i j; apply Complex.ext <;> simp <;> ring

/-- If `R` is Hermitian and `Jᴴ = -J`, then `(1 / 2 : ℂ) • ((R + J) + (R + J)ᴴ) = R`. -/
theorem half_smul_add_conjTranspose_of_isHermitian_of_skew {R J : Matrix n n ℂ}
    (hR : R.IsHermitian) (hJ : Jᴴ = -J) : (1 / 2 : ℂ) • ((R + J) + (R + J)ᴴ) = R := by
  rw [conjTranspose_add, hR.eq, hJ]; ext i j; apply Complex.ext <;> simp <;> ring

/-- If `R` is Hermitian and `Jᴴ = -J`, then `(-Complex.I / 2) • ((R + J) - (R + J)ᴴ) = -I • J`. -/
theorem neg_I_div_two_smul_sub_conjTranspose_of_isHermitian_of_skew {R J : Matrix n n ℂ}
    (hR : R.IsHermitian) (hJ : Jᴴ = -J) :
    (-Complex.I / 2) • ((R + J) - (R + J)ᴴ) = -Complex.I • J := by
  rw [conjTranspose_add, hR.eq, hJ]; ext i j; apply Complex.ext <;> simp <;> ring

end CartesianMatrixAlgebra

section BasicHermitianJointProperties

variable {ι κ m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

@[simp]
theorem hermitianJointNumericalRange_eq_empty_of_isEmpty [IsEmpty n] (A : ι → Matrix n n ℂ) :
    hermitianJointNumericalRange A = ∅ := by
  ext w; refine ⟨fun ⟨x, hx, _⟩ ↦ by simp [Subsingleton.elim x 0] at hx, False.elim⟩

/-- `hermitianJointNumericalRange A` is nonempty if and only if `n` is nonempty. -/
@[simp]
theorem hermitianJointNumericalRange_nonempty_iff {A : ι → Matrix n n ℂ} :
    (hermitianJointNumericalRange A).Nonempty ↔ Nonempty n := by
  refine ⟨fun ⟨_, x, hx, _⟩ ↦ ?_, fun ⟨j⟩ ↦
    ⟨_, EuclideanSpace.single j (1 : ℂ), by simp, fun _ ↦ rfl⟩⟩
  by_contra hn; have : IsEmpty n := not_nonempty_iff.mp hn; simp [Subsingleton.elim x 0] at hx

/-- `hermitianJointNumericalRange A` is compact in the product topology on `ι → ℝ`. -/
theorem isCompact_hermitianJointNumericalRange (A : ι → Matrix n n ℂ) :
    IsCompact (hermitianJointNumericalRange A) := by
  have heq : hermitianJointNumericalRange A =
      (fun (x : EuclideanSpace ℂ n) i ↦ (⟪x, (A i).toEuclideanLin x⟫_ℂ).re) ''
        Metric.sphere 0 1 := by ext w; simp [mem_hermitianJointNumericalRange_iff, funext_iff]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).image
    (continuous_pi fun i ↦ Complex.continuous_re.comp (continuous_inner_toEuclideanLin (A i)))

/-- Isometric compression (`Vᴴ * V = 1`) shrinks `hermitianJointNumericalRange`. -/
theorem hermitianJointNumericalRange_conjTranspose_mul_mul_subset {V : Matrix n m ℂ}
    (hV : Vᴴ * V = 1) (A : ι → Matrix n n ℂ) :
    hermitianJointNumericalRange (fun i ↦ Vᴴ * A i * V) ⊆ hermitianJointNumericalRange A := by
  rintro w ⟨y, hy, hw⟩
  exact ⟨V.toEuclideanLin y, by rw [norm_toEuclideanLin_of_conjTranspose_mul_self_eq_one hV, hy],
    fun i ↦ (congrArg Complex.re (inner_conj_toEuclideanLin V (A i) y y)).symm.trans (hw i)⟩

/-- Simultaneous unitary similarity preserves `hermitianJointNumericalRange`. -/
theorem hermitianJointNumericalRange_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (A : ι → Matrix n n ℂ) :
    hermitianJointNumericalRange (fun i ↦ Uᴴ * A i * U) = hermitianJointNumericalRange A := by
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h2 : (Uᴴ)ᴴ * Uᴴ = 1 := by
    simpa [conjTranspose_conjTranspose, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  refine Subset.antisymm (hermitianJointNumericalRange_conjTranspose_mul_mul_subset h1 A)
    fun w hw ↦ ?_
  have hrev := hermitianJointNumericalRange_conjTranspose_mul_mul_subset h2 (fun i ↦ Uᴴ * A i * U)
  have hcancel : (fun i ↦ (Uᴴ)ᴴ * (Uᴴ * A i * U) * Uᴴ) = A :=
    funext fun i ↦ conj_unitary_cancel hU (A i)
  rw [hcancel] at hrev; exact hrev hw

/-- Real-linear pushforward of `hermitianJointNumericalRange` along `L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)`. -/
theorem image_linearMap_hermitianJointNumericalRange [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : ι → Matrix n n ℂ) :
    L '' hermitianJointNumericalRange A =
      hermitianJointNumericalRange (fun k ↦ ∑ i, (L (Pi.single i 1) k : ℂ) • A i) := by
  have hL (w : ι → ℝ) (k : κ) : L w k = ∑ i, L (Pi.single i 1) k * w i := by
    have hw : w = ∑ i, w i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hre (x : EuclideanSpace ℂ n) (k : κ) :
      (⟪x, (∑ i, (L (Pi.single i 1) k : ℂ) • A i).toEuclideanLin x⟫_ℂ).re =
        ∑ i, L (Pi.single i 1) k * (⟪x, (A i).toEuclideanLin x⟫_ℂ).re := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
      inner_smul_right, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  ext u; simp only [mem_image, mem_hermitianJointNumericalRange_iff]
  refine ⟨fun ⟨w, ⟨x, hx, hw⟩, hu⟩ ↦ ⟨x, hx, fun k ↦ (hre x k).trans (by simp_rw [hw, ← hL, hu])⟩,
    fun ⟨x, hx, hu⟩ ↦ ⟨fun i ↦ (⟪x, (A i).toEuclideanLin x⟫_ℂ).re, ⟨x, hx, fun _ ↦ rfl⟩,
      funext fun k ↦ (hL _ k).trans ((hre x k).symm.trans (hu k))⟩⟩

private lemma re_inner_cartesian_parts (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (⟪x, ((1 / 2 : ℂ) • (M + Mᴴ)).toEuclideanLin x⟫_ℂ).re = (⟪x, M.toEuclideanLin x⟫_ℂ).re ∧
      (⟪x, ((-Complex.I / 2) • (M - Mᴴ)).toEuclideanLin x⟫_ℂ).re =
        (⟪x, M.toEuclideanLin x⟫_ℂ).im := by
  let z : ℂ := ⟪x, M.toEuclideanLin x⟫_ℂ
  have hadj : ⟪x, Mᴴ.toEuclideanLin x⟫_ℂ = star z := inner_conjTranspose_self M x
  constructor
  · rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
      inner_add_right, hadj]
    change ((1 / 2 : ℂ) * (z + star z)).re = z.re
    simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
      Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, Complex.add_re, Complex.star_def,
      Complex.conj_re, zero_mul, sub_zero]
    ring
  · rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right,
      inner_sub_right, hadj]
    change ((-Complex.I / 2) * (z - star z)).re = z.im
    simp only [div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
      Complex.inv_im, Complex.im_ofNat, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring

/-- Under `pairComplexRealLinearEquiv`, `hermitianJointNumericalRange` of the four Cartesian parts
of `A` and `B` maps onto `pairNumericalRange A B`. -/
theorem image_pairComplexRealLinearEquiv_hermitianJointNumericalRange (A B : Matrix n n ℂ) :
    pairComplexRealLinearEquiv ''
        hermitianJointNumericalRange
          ![(1 / 2 : ℂ) • (A + Aᴴ), (-Complex.I / 2) • (A - Aᴴ),
            (1 / 2 : ℂ) • (B + Bᴴ), (-Complex.I / 2) • (B - Bᴴ)] =
      pairNumericalRange A B := by
  ext ⟨p₁, p₂⟩
  simp only [mem_image, mem_hermitianJointNumericalRange_iff, mem_pairNumericalRange_iff]
  refine ⟨fun ⟨r, ⟨x, hx, hr⟩, heq⟩ ↦ ?_, fun ⟨x, hx, hA, hB⟩ ↦ ?_⟩
  · rw [pairComplexRealLinearEquiv_apply, Prod.mk.injEq] at heq
    exact ⟨x, hx,
      Complex.ext ((re_inner_cartesian_parts A x).1.symm.trans ((hr 0).trans
        (congrArg Complex.re heq.1)))
        ((re_inner_cartesian_parts A x).2.symm.trans ((hr 1).trans (congrArg Complex.im heq.1))),
      Complex.ext ((re_inner_cartesian_parts B x).1.symm.trans ((hr 2).trans
        (congrArg Complex.re heq.2)))
        ((re_inner_cartesian_parts B x).2.symm.trans ((hr 3).trans (congrArg Complex.im heq.2)))⟩
  · refine ⟨![p₁.re, p₁.im, p₂.re, p₂.im], ⟨x, hx, fun i ↦ ?_⟩, by simp⟩
    fin_cases i
    · exact (re_inner_cartesian_parts A x).1.trans (congrArg Complex.re hA)
    · exact (re_inner_cartesian_parts A x).2.trans (congrArg Complex.im hA)
    · exact (re_inner_cartesian_parts B x).1.trans (congrArg Complex.re hB)
    · exact (re_inner_cartesian_parts B x).2.trans (congrArg Complex.im hB)

end BasicHermitianJointProperties

/-! ### 2. `Fin 2` Bloch–Hopf Sphere Representation and Ellipsoid Line Intersection -/

section BlochAndEllipsoid

/-- Real-part Bloch linear map `ℝ³ →ₗ[ℝ] (ι → ℝ)` sending `r` to `fun i ↦ (blochLinear (A i) r).re`
for a family `A : ι → Matrix (Fin 2) (Fin 2) ℂ`. -/
def hermitianBlochLinear {ι : Type*} (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ι → ℝ) where
  toFun r i := (blochLinear (A i) r).re
  map_add' r s := by ext i; rw [map_add, Complex.add_re]; rfl
  map_smul' c r := by
    ext i
    rw [map_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rfl

/-- Definitional expansion of `Matrix.hermitianBlochLinear`. -/
theorem hermitianBlochLinear_def {ι : Type*} (A : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) (i : ι) :
    hermitianBlochLinear A r i = (blochLinear (A i) r).re := by rfl

@[simp, grind =]
theorem hermitianBlochLinear_apply {ι : Type*} (A : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) (i : ι) :
    hermitianBlochLinear A r i = (blochLinear (A i) r).re := by rfl

private lemma exists_unit_blochMap_eq {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ blochMap u = r := by
  have hgen : ∀ p : Projectivization ℂ (EuclideanSpace ℂ (Fin 2)),
      (blochProjEquiv p : EuclideanSpace ℝ (Fin 3)) = r →
        ∃ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ blochMap u = r := by
    intro p
    induction p using Projectivization.ind with | h v hv =>
    intro hp
    let u : EuclideanSpace ℂ (Fin 2) := (‖v‖ : ℂ)⁻¹ • v
    have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hv
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    have hmk : Projectivization.mk ℂ v hv = Projectivization.mk ℂ u hu0 :=
      (Projectivization.mk_eq_mk_iff' ℂ v u hv hu0).mpr ⟨Units.mk0 (‖v‖ : ℂ) hne,
        smul_inv_smul₀ hne v⟩
    rw [hmk] at hp
    exact ⟨u, hu, (blochProjEquiv_mk hu hu0).symm.trans hp⟩
  exact hgen (blochProjEquiv.symm ⟨r, hr⟩)
    (congrArg Subtype.val (blochProjEquiv.apply_symm_apply ⟨r, hr⟩))

/-- **Bloch–Hopf affine-sphere representation**: for `A : ι → Matrix (Fin 2) (Fin 2) ℂ`,
`hermitianJointNumericalRange A` is the image of `S² ⊂ ℝ³` under
`r ↦ (fun i ↦ ((A i).trace / 2).re) + hermitianBlochLinear A r`. -/
theorem hermitianJointNumericalRange_fin_two_eq_image_sphere {ι : Type*}
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    hermitianJointNumericalRange A =
      (fun r : EuclideanSpace ℝ (Fin 3) ↦
        (fun i ↦ ((A i).trace / 2).re) + hermitianBlochLinear A r) '' Metric.sphere 0 1 := by
  ext w; simp only [mem_hermitianJointNumericalRange_iff, mem_image, Metric.mem_sphere,
    dist_zero_right]
  constructor
  · rintro ⟨u, hu, hw⟩
    refine ⟨blochMap u, norm_blochMap_of_norm_eq_one hu, funext fun i ↦ ?_⟩
    change ((A i).trace / 2).re + (blochLinear (A i) (blochMap u)).re = w i
    have h := congrArg Complex.re (inner_fin_two_eq_trace_div_two_add_blochLinear (A i) hu)
    rw [Complex.add_re, hw i] at h
    exact h.symm
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨u, hu, rfl⟩ := exists_unit_blochMap_eq (by simpa using hr)
    refine ⟨u, hu, fun i ↦ ?_⟩
    change (⟪u, (A i).toEuclideanLin u⟫_ℂ).re =
      ((A i).trace / 2).re + (blochLinear (A i) (blochMap u)).re
    have h := congrArg Complex.re (inner_fin_two_eq_trace_div_two_add_blochLinear (A i) hu)
    rwa [Complex.add_re] at h

private lemma exists_norm_add_smul_eq_one {r₀ u : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : ‖r₀‖ ≤ 1) (hu : u ≠ 0) : ∃ s : ℝ, ‖r₀ + s • u‖ = 1 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let b : ℝ := 2 / ‖u‖
  have hb_nonneg : 0 ≤ b := by positivity
  let f : ℝ → ℝ := fun s ↦ ‖r₀ + s • u‖
  have hbu : ‖b • u‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg hb_nonneg]; exact div_mul_cancel₀ 2 hu_pos.ne'
  have htri : ‖b • u‖ ≤ ‖r₀ + b • u‖ + ‖r₀‖ := by
    simpa [add_comm] using norm_le_add_norm_add (b • u) r₀
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc hb_nonneg (f := f) (by fun_prop)
    ⟨by simpa [f] using hr₀, by dsimp [f]; linarith⟩
  exact ⟨s, hs⟩

/-- **Ellipsoid line-intersection lemma**: for `E = (fun r ↦ c + L r) '' S²` in `Fin 3 → ℝ`,
every line `{p + t • v | t : ℝ}` (`v ≠ 0`) through `p ∈ convexHull ℝ E` intersects `E`. -/
theorem exists_mem_affine_image_sphere_inter_line_of_mem_convexHull (c : Fin 3 → ℝ)
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ)) {p v : Fin 3 → ℝ}
    (hp : p ∈ convexHull ℝ ((fun r ↦ c + L r) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hv : v ≠ 0) :
    ∃ t : ℝ,
      p + t • v ∈ (fun r ↦ c + L r) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let B : Set (Fin 3 → ℝ) :=
    (fun r ↦ c + L r) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hB_conv : Convex ℝ B := by
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ a b ha hb hab
    refine ⟨a • r₁ + b • r₂, (convex_closedBall 0 1) hr₁ hr₂ ha hb hab, ?_⟩
    ext k; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c k * hab.symm
  obtain ⟨r₀, hr₀_ball, rfl⟩ :=
    convexHull_min (image_mono Metric.sphere_subset_closedBall) hB_conv hp
  have hr₀ : ‖r₀‖ ≤ 1 := by simpa using hr₀_ball
  by_cases hker : LinearMap.ker L = ⊥
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (Fin 3 → ℝ) := by
      simp [finrank_euclideanSpace]
    obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (LinearMap.ker_eq_bot.mp hker) v
    have hu_ne : u ≠ 0 := fun h0 ↦ hv (by rw [h0, map_zero])
    obtain ⟨t, ht⟩ := exists_norm_add_smul_eq_one hr₀ hu_ne
    refine ⟨t, r₀ + t • u, by simpa using ht, ?_⟩
    dsimp only; rw [map_add, map_smul, add_assoc]
  · obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨s, hs⟩ := exists_norm_add_smul_eq_one hr₀ hu_ne
    refine ⟨0, r₀ + s • u, by simpa using hs, ?_⟩
    dsimp only
    rw [map_add, map_smul, LinearMap.mem_ker.mp hu_ker, smul_zero, add_zero, zero_smul, add_zero]

/-- Every line in `ℝ³` through `convexHull ℝ (hermitianJointNumericalRange A)` meets
`hermitianJointNumericalRange A` for any `A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_mem_hermitianJointNumericalRange_fin_two_inter_line
    (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) {p v : Fin 3 → ℝ}
    (hp : p ∈ convexHull ℝ (hermitianJointNumericalRange A)) (hv : v ≠ 0) :
    ∃ t : ℝ, p + t • v ∈ hermitianJointNumericalRange A := by
  rw [hermitianJointNumericalRange_fin_two_eq_image_sphere A] at hp ⊢
  exact exists_mem_affine_image_sphere_inter_line_of_mem_convexHull _ _ hp hv

end BlochAndEllipsoid

/-! ### 3. Au-Yeung–Tsing Path-Connectedness and Three-Hermitian Convexity -/

section IsotropicConePathConnected

private lemma joinedIn_complex_ne_zero_one {c : ℂ} (hc : c ≠ 0) :
    JoinedIn {z : ℂ | z ≠ 0} 1 c := by
  have hseg {z : ℂ} (hz : z.im ≠ 0 ∨ 0 < z.re) : JoinedIn {w : ℂ | w ≠ 0} 1 z := by
    refine JoinedIn.ofLine (f := fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) + (t : ℂ) * z) (by fun_prop)
      (by simp) (by simp) ?_
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ h0
    rcases hz with him | hre
    · have him0 : t * z.im = 0 := by simpa using congrArg Complex.im h0
      rcases mul_eq_zero.mp him0 with rfl | hzim
      · simp at h0
      · exact him hzim
    · have hre0 : (1 - t) + t * z.re = 0 := by simpa using congrArg Complex.re h0
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · linarith [mul_pos ht_pos hre]
  by_cases hc_good : c.im ≠ 0 ∨ 0 < c.re
  · exact hseg hc_good
  · push Not at hc_good
    rcases hc_good with ⟨hc_im, hc_re_le⟩
    have hc_re_lt : c.re < 0 := lt_of_le_of_ne hc_re_le fun h0 ↦ hc (Complex.ext h0 hc_im)
    refine (hseg (Or.inl (by simp : Complex.I.im ≠ 0))).trans (JoinedIn.ofLine
      (f := fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * c)
      (by fun_prop) (by simp) (by simp) ?_)
    rintro _ ⟨t, _, rfl⟩ h0
    have him0 : (1 - t) + t * c.im = 0 := by simpa using congrArg Complex.im h0
    have ht_eq : t = 1 := by rw [hc_im, mul_zero, add_zero] at him0; linarith
    have hre0 : t * c.re = 0 := by simpa using congrArg Complex.re h0
    rw [ht_eq, one_mul] at hre0; linarith

private lemma joinedIn_isotropicCone_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {v : EuclideanSpace ℂ n} (hv : v ∈ M.isotropicCone) {c : ℂ} (hc : c ≠ 0) :
    JoinedIn M.isotropicCone v (c • v) := by
  have hmap := (joinedIn_complex_ne_zero_one hc).map (f := fun z : ℂ ↦ z • v)
    (Continuous.continuousOn (by fun_prop))
  rw [one_smul] at hmap
  exact hmap.mono (by rintro _ ⟨z, hz, rfl⟩; exact smul_mem_isotropicCone hv hz)

private lemma joinedIn_isotropicCone_of_norm_inner_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {x y : EuclideanSpace ℂ n} (hx : x ∈ M.isotropicCone)
    (hy : y ∈ M.isotropicCone) (hlin : ∀ c : ℂ, y ≠ c • x)
    (hnorm : ‖⟪x, M.toEuclideanLin y⟫_ℂ‖ = ‖⟪y, M.toEuclideanLin x⟫_ℂ‖) :
    JoinedIn M.isotropicCone x y := by
  let α : ℂ := ⟪x, M.toEuclideanLin y⟫_ℂ
  let β : ℂ := ⟪y, M.toEuclideanLin x⟫_ℂ
  have hnorm_sq : star α * α = star β * β := by
    have hsq (w : ℂ) : star w * w = (‖w‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hsq, hsq, hnorm]
  let ζ : ℂ := if α = 0 then 1 else if star α = β then Complex.I * star α else star α - β
  have hζ_ne : ζ ≠ 0 := by
    dsimp only [ζ]; split_ifs with hα hβ
    · exact one_ne_zero
    · exact mul_ne_zero Complex.I_ne_zero (star_ne_zero.mpr hα)
    · exact sub_ne_zero.mpr hβ
  have hζ_cancel : ζ * α + star ζ * β = 0 := by
    dsimp only [ζ]; split_ifs with hα hβ
    · have hβ0 : β = 0 := norm_eq_zero.mp (by simpa [α, β, hα] using hnorm.symm)
      simp [hα, hβ0]
    · rw [← hβ]; simp; ring
    · simp only [star_sub, star_star]; linear_combination hnorm_sq
  have hseg : JoinedIn M.isotropicCone x (ζ • y) := by
    refine JoinedIn.ofLine (f := fun t : ℝ ↦ (1 - t) • x + t • (ζ • y)) (by fun_prop)
      (by simp) (by simp) ?_
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    have hlin_t : (1 - t) • x + t • (ζ • y) = ((1 - t : ℝ) : ℂ) • x + ((t : ℂ) * ζ) • y := by
      ext i; simp [Complex.real_smul, mul_assoc]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · by_cases ht0 : t = 0
      · exact hx.1 (by simpa [ht0] using h0)
      · have htζ : (t : ℂ) * ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hζ_ne
        refine hlin (-(((1 - t : ℝ) : ℂ) / ((t : ℂ) * ζ))) ?_
        rw [hlin_t] at h0
        have hvec : ((t : ℂ) * ζ) • y = -(((1 - t : ℝ) : ℂ) • x) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
        calc y = ((t : ℂ) * ζ)⁻¹ • (((t : ℂ) * ζ) • y) := (inv_smul_smul₀ htζ y).symm
          _ = (-(((1 - t : ℝ) : ℂ) / ((t : ℂ) * ζ))) • x := by
            rw [hvec, smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
    · rw [hlin_t, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hx.2, hy.2, ← RCLike.star_def]
      simp only [mul_zero, add_zero, zero_add, star_mul, star_ofReal_complex]
      linear_combination ((1 - t : ℝ) : ℂ) * (t : ℂ) * hζ_cancel
  exact hseg.trans (joinedIn_isotropicCone_smul hy hζ_ne).symm

section FinThreeReduced

private def ayP (N : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : ℂ := N 0 1 * z₁ + N 0 2 * z₂

private def ayQ (N : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : ℂ :=
  N 1 0 * star z₁ + N 2 0 * star z₂

private def ayR (N : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : ℂ :=
  star z₁ * N 1 1 * z₁ + star z₁ * N 1 2 * z₂ + star z₂ * N 2 1 * z₁ + star z₂ * N 2 2 * z₂

private def ayDelta (N : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : ℝ :=
  ‖ayQ N z₁ z₂‖ ^ 2 - ‖ayP N z₁ z₂‖ ^ 2

private def ayCurve (N : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  !₂[ayP N z₁ z₂ * star (ayR N z₁ z₂) - star (ayQ N z₁ z₂) * ayR N z₁ z₂,
    (ayDelta N z₁ z₂ : ℂ) * z₁, (ayDelta N z₁ z₂ : ℂ) * z₂]

private lemma continuous_vec3 {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℂ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous fun x ↦ (!₂[f₀ x, f₁ x, f₂ x] : EuclideanSpace ℂ (Fin 3)) := by
  have heq : (fun x ↦ (!₂[f₀ x, f₁ x, f₂ x] : EuclideanSpace ℂ (Fin 3))) =
      fun x ↦ f₀ x • !₂[1, 0, 0] + f₁ x • !₂[0, 1, 0] + f₂ x • !₂[0, 0, 1] := by
    ext x i; fin_cases i <;> simp
  rw [heq]; fun_prop

private lemma inner_fin_three_of_zero_zero {N : Matrix (Fin 3) (Fin 3) ℂ} (hN00 : N 0 0 = 0)
    (v : EuclideanSpace ℂ (Fin 3)) :
    ⟪v, N.toEuclideanLin v⟫_ℂ =
      star (v 0) * ayP N (v 1) (v 2) + ayQ N (v 1) (v 2) * v 0 + ayR N (v 1) (v 2) := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, hN00, ayP, ayQ, ayR]
  ring

private lemma inner_delta0_of_zero_zero {N : Matrix (Fin 3) (Fin 3) ℂ} (hN00 : N 0 0 = 0)
    (u : EuclideanSpace ℂ (Fin 3)) :
    ⟪(!₂[1, 0, 0] : EuclideanSpace ℂ (Fin 3)), N.toEuclideanLin u⟫_ℂ = ayP N (u 1) (u 2) ∧
      ⟪u, N.toEuclideanLin (!₂[1, 0, 0] : EuclideanSpace ℂ (Fin 3))⟫_ℂ = ayQ N (u 1) (u 2) := by
  constructor <;>
    · rw [inner_toEuclideanLin_eq_dotProduct]
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, cons_val_zero,
        cons_val_one, cons_val_two, head_cons, tail_cons, hN00, ayP, ayQ, star_one, star_zero]
      ring

private lemma inner_ayCurve_eq_zero {N : Matrix (Fin 3) (Fin 3) ℂ} (hN00 : N 0 0 = 0)
    (z₁ z₂ : ℂ) : ⟪ayCurve N z₁ z₂, N.toEuclideanLin (ayCurve N z₁ z₂)⟫_ℂ = 0 := by
  have hnorm_sq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = star w * w := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hdel : (ayDelta N z₁ z₂ : ℂ) =
      star (ayQ N z₁ z₂) * ayQ N z₁ z₂ - star (ayP N z₁ z₂) * ayP N z₁ z₂ := by
    simp only [ayDelta, Complex.ofReal_sub, Complex.ofReal_pow, hnorm_sq]
  rw [inner_fin_three_of_zero_zero hN00]
  change star (ayP N z₁ z₂ * star (ayR N z₁ z₂) - star (ayQ N z₁ z₂) * ayR N z₁ z₂) *
      ayP N ((ayDelta N z₁ z₂ : ℂ) * z₁) ((ayDelta N z₁ z₂ : ℂ) * z₂) +
    ayQ N ((ayDelta N z₁ z₂ : ℂ) * z₁) ((ayDelta N z₁ z₂ : ℂ) * z₂) *
      (ayP N z₁ z₂ * star (ayR N z₁ z₂) - star (ayQ N z₁ z₂) * ayR N z₁ z₂) +
    ayR N ((ayDelta N z₁ z₂ : ℂ) * z₁) ((ayDelta N z₁ z₂ : ℂ) * z₂) = 0
  simp only [ayP, ayQ, ayR, star_sub, star_mul, star_star, hdel]
  ring

private lemma ayCurve_one_zero {N : Matrix (Fin 3) (Fin 3) ℂ} {c₀ : ℂ} (hN00 : N 0 0 = 0)
    (hy : (!₂[c₀, 1, 0] : EuclideanSpace ℂ (Fin 3)) ∈ N.isotropicCone) :
    ayCurve N 1 0 = ((‖N 1 0‖ ^ 2 - ‖N 0 1‖ ^ 2 : ℝ) : ℂ) • !₂[c₀, 1, 0] := by
  have hy_eq : star c₀ * N 0 1 + N 1 0 * c₀ + N 1 1 = 0 := by
    have h := hy.2; rw [inner_fin_three_of_zero_zero hN00] at h
    simpa [ayP, ayQ, ayR] using h
  have hN11 : N 1 1 = -(star c₀ * N 0 1 + N 1 0 * c₀) := eq_neg_of_add_eq_zero_right hy_eq
  have hnorm_sq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = star w * w := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  ext i; fin_cases i
  · change ayP N 1 0 * star (ayR N 1 0) - star (ayQ N 1 0) * ayR N 1 0 =
      ((‖N 1 0‖ ^ 2 - ‖N 0 1‖ ^ 2 : ℝ) : ℂ) * c₀
    simp only [ayP, ayQ, ayR, mul_one, mul_zero, add_zero, star_one, star_zero, zero_mul, one_mul,
      hN11, star_neg, star_add, star_mul, star_star, Complex.ofReal_sub, Complex.ofReal_pow,
      hnorm_sq]
    ring
  · change (ayDelta N 1 0 : ℂ) * 1 = ((‖N 1 0‖ ^ 2 - ‖N 0 1‖ ^ 2 : ℝ) : ℂ) * 1
    simp [ayDelta, ayP, ayQ]
  · simp [ayCurve]

/-- Unified polynomial path-lifting lemma on `Fin 3`: if `G s` has coordinates
`!₂[f₀ s, (1 - s) g₁ s, (1 - s) g₂ s]` and is isotropic with `f₀` cubic in `s`, `(g₁, g₂)` nowhere
zero on `[0, 1]`, `g₂ 1 ≠ 0`, and `‖ayP N (g₁ 1) (g₂ 1)‖ = ‖ayQ N (g₁ 1) (g₂ 1)‖`, then
`!₂[1, 0, 0]` joins to `G 0` inside `N.isotropicCone`. -/
private lemma joinedIn_isotropicCone_of_cubic_curve {N : Matrix (Fin 3) (Fin 3) ℂ}
    (hN00 : N 0 0 = 0) {c₀' c₁' c₂' c₃' : ℂ} {f₀ g₁ g₂ : ℝ → ℂ}
    (hf₀_poly : ∀ s : ℝ, f₀ s = c₀' + c₁' * (s : ℂ) + c₂' * (s : ℂ) ^ 2 + c₃' * (s : ℂ) ^ 3)
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hG_iso : ∀ s : ℝ,
      ⟪(!₂[f₀ s, ((1 - s : ℝ) : ℂ) * g₁ s, ((1 - s : ℝ) : ℂ) * g₂ s] :
        EuclideanSpace ℂ (Fin 3)),
        N.toEuclideanLin !₂[f₀ s, ((1 - s : ℝ) : ℂ) * g₁ s, ((1 - s : ℝ) : ℂ) * g₂ s]⟫_ℂ = 0)
    (hg_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, g₁ s ≠ 0 ∨ g₂ s ≠ 0)
    (hg₂_one : g₂ 1 ≠ 0)
    (hbal : ‖ayP N (g₁ 1) (g₂ 1)‖ = ‖ayQ N (g₁ 1) (g₂ 1)‖) :
    JoinedIn N.isotropicCone !₂[1, 0, 0] (!₂[f₀ 0, g₁ 0, g₂ 0] : EuclideanSpace ℂ (Fin 3)) := by
  let δ₀ : EuclideanSpace ℂ (Fin 3) := !₂[1, 0, 0]
  have hδ₀ : δ₀ ∈ N.isotropicCone :=
    ⟨fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h),
      by rw [(inner_delta0_of_zero_zero hN00 δ₀).1]; simp [δ₀, ayP]⟩
  let G : ℝ → EuclideanSpace ℂ (Fin 3) :=
    fun s ↦ !₂[f₀ s, ((1 - s : ℝ) : ℂ) * g₁ s, ((1 - s : ℝ) : ℂ) * g₂ s]
  have hf₀_cont : Continuous f₀ := by
    have heq : f₀ = fun s : ℝ ↦ c₀' + c₁' * (s : ℂ) + c₂' * (s : ℂ) ^ 2 + c₃' * (s : ℂ) ^ 3 :=
      funext hf₀_poly
    rw [heq]; fun_prop
  have hG_cont : Continuous G := continuous_vec3 hf₀_cont (by fun_prop) (by fun_prop)
  have hG0 : G 0 = !₂[f₀ 0, g₁ 0, g₂ 0] := by
    ext i; fin_cases i <;> simp [G]
  by_cases hf1 : f₀ 1 ≠ 0
  · have hG1 : G 1 = f₀ 1 • δ₀ := by ext i; fin_cases i <;> simp [G, δ₀]
    have hpath : JoinedIn N.isotropicCone (G 0) (f₀ 1 • δ₀) := by
      refine JoinedIn.ofLine (f := G) hG_cont.continuousOn rfl hG1 ?_
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨fun h0 ↦ ?_, hG_iso s⟩
      rcases lt_or_eq_of_le hs.2 with hlt1 | rfl
      · have h1s : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        rcases hg_ne s hs with hg1 | hg2
        · have hv1 : ((1 - s : ℝ) : ℂ) * g₁ s = 0 := congrArg (fun v ↦ v.ofLp 1) h0
          exact mul_ne_zero h1s hg1 hv1
        · have hv2 : ((1 - s : ℝ) : ℂ) * g₂ s = 0 := by
            simpa [G] using congrArg (fun v ↦ v.ofLp 2) h0
          exact mul_ne_zero h1s hg2 hv2
      · exact hf1 (congrArg (fun v ↦ v.ofLp 0) h0)
    rw [hG0] at hpath
    exact (joinedIn_isotropicCone_smul hδ₀ hf1).trans hpath.symm
  · push Not at hf1
    let q₀ : ℝ → ℂ := fun s ↦
      c₀' * (1 + (s : ℂ) + (s : ℂ) ^ 2) + c₁' * (s : ℂ) * (1 + (s : ℂ)) + c₂' * (s : ℂ) ^ 2
    have hfac (s : ℝ) : f₀ s = ((1 - s : ℝ) : ℂ) * q₀ s := by
      have h1 : c₀' + c₁' + c₂' + c₃' = 0 := by simpa [hf₀_poly 1] using hf1
      rw [hf₀_poly]; simp only [q₀, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination (s : ℂ) ^ 3 * h1
    let H : ℝ → EuclideanSpace ℂ (Fin 3) := fun s ↦ !₂[q₀ s, g₁ s, g₂ s]
    have hH_cont : Continuous H := continuous_vec3 (by fun_prop) hg₁_cont hg₂_cont
    have hGH (s : ℝ) : G s = ((1 - s : ℝ) : ℂ) • H s := by
      ext i; fin_cases i
      · exact hfac s
      · rfl
      · simp [G, H]
    have hH_iso_Ico : ∀ s ∈ Set.Ico (0 : ℝ) 1, ⟪H s, N.toEuclideanLin (H s)⟫_ℂ = 0 := by
      intro s hs
      have h1s : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hs.2])
      have h0 : ⟪G s, N.toEuclideanLin (G s)⟫_ℂ = 0 := hG_iso s
      rw [hGH, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h1s h1s)
    have hH_iso : ∀ s ∈ Set.Icc (0 : ℝ) 1, ⟪H s, N.toEuclideanLin (H s)⟫_ℂ = 0 := by
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ {s : ℝ | ⟪H s, N.toEuclideanLin (H s)⟫_ℂ = 0} := by
        rw [← closure_Ico (zero_ne_one' ℝ)]
        exact closure_minimal hH_iso_Ico (isClosed_eq
          ((continuous_inner_toEuclideanLin N).comp hH_cont) continuous_const)
      exact fun s hs ↦ hsub hs
    have hH_mem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : H s ∈ N.isotropicCone := by
      refine ⟨fun h0 ↦ ?_, hH_iso s hs⟩
      rcases hg_ne s hs with hg1 | hg2
      · exact hg1 (congrArg (fun v ↦ v.ofLp 1) h0)
      · exact hg2 (by simpa [H] using congrArg (fun v ↦ v.ofLp 2) h0)
    have hH0 : H 0 = G 0 := by simpa using (hGH 0).symm
    have hpath : JoinedIn N.isotropicCone (G 0) (H 1) := by
      refine JoinedIn.ofLine (f := H) hH_cont.continuousOn hH0 rfl ?_
      rintro _ ⟨s, hs, rfl⟩; exact hH_mem s hs
    have hH1_lin : ∀ c : ℂ, H 1 ≠ c • δ₀ := by
      intro c hc
      have hv2 : g₂ 1 = 0 := by
        simpa [H, δ₀] using congrArg (fun v ↦ v.ofLp 2) hc
      exact hg₂_one hv2
    have hH1_bal : ‖⟪δ₀, N.toEuclideanLin (H 1)⟫_ℂ‖ = ‖⟪H 1, N.toEuclideanLin δ₀⟫_ℂ‖ := by
      rw [(inner_delta0_of_zero_zero hN00 (H 1)).1, (inner_delta0_of_zero_zero hN00 (H 1)).2]
      have hH1_1 : (H 1) 1 = g₁ 1 := rfl
      have hH1_2 : (H 1) 2 = g₂ 1 := by simp [H]
      rwa [hH1_1, hH1_2]
    have hδ₀_H1 := joinedIn_isotropicCone_of_norm_inner_eq hδ₀
      (hH_mem 1 ⟨zero_le_one, le_rfl⟩) hH1_lin hH1_bal
    rw [hG0] at hpath
    exact hδ₀_H1.trans hpath.symm

private lemma joinedIn_isotropicCone_fin_three_lt_ps_zero {N : Matrix (Fin 3) (Fin 3) ℂ}
    {c₀ : ℂ} (hN00 : N 0 0 = 0)
    (hy : (!₂[c₀, 1, 0] : EuclideanSpace ℂ (Fin 3)) ∈ N.isotropicCone)
    (hlt : ‖N 0 1‖ < ‖N 1 0‖) (hps : ayP N (-star (N 2 0)) (star (N 1 0)) = 0) :
    JoinedIn N.isotropicCone !₂[1, 0, 0] !₂[c₀, 1, 0] := by
  have hN10_pos : 0 < ‖N 1 0‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  let d₁₀ : ℝ := ‖N 1 0‖ ^ 2 - ‖N 0 1‖ ^ 2
  have hd₁₀_pos : 0 < d₁₀ := by nlinarith [norm_nonneg (N 0 1), hlt]
  have hd₁₀_ne : (d₁₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₁₀_pos.ne'
  let z₁s : ℂ := -star (N 2 0)
  let z₂s : ℂ := star (N 1 0)
  have hz₂s_ne : z₂s ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp hN10_pos.ne')
  let w₁ : ℂ := z₁s - 1
  let z₁ : ℝ → ℂ := fun t ↦ 1 + (t : ℂ) * w₁
  let z₂ : ℝ → ℂ := fun t ↦ (t : ℂ) * z₂s
  have hp_t (t : ℝ) : ayP N (z₁ t) (z₂ t) = ((1 - t : ℝ) : ℂ) * N 0 1 := by
    have hp0 : N 0 1 * z₁s + N 0 2 * z₂s = 0 := hps
    dsimp only [ayP, z₁, z₂, w₁]; simp only [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination (t : ℂ) * hp0
  have hq_t (t : ℝ) : ayQ N (z₁ t) (z₂ t) = ((1 - t : ℝ) : ℂ) * N 1 0 := by
    dsimp only [ayQ, z₁, z₂, w₁, z₁s, z₂s]
    simp only [star_add, star_sub, star_one, star_mul, star_neg, star_star, star_ofReal_complex,
      Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hd_eq : (d₁₀ : ℂ) = star (N 1 0) * N 1 0 - star (N 0 1) * N 0 1 := by
    have hsq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = star w * w := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp only [d₁₀, Complex.ofReal_sub, Complex.ofReal_pow, hsq]
  let r₀ : ℂ := N 1 1
  let r₁ : ℂ := (N 1 1 * w₁ + N 1 2 * z₂s) + (star w₁ * N 1 1 + star z₂s * N 2 1)
  let r₂ : ℂ := ayR N w₁ z₂s
  have hr_poly (t : ℝ) : ayR N (z₁ t) (z₂ t) = r₀ + (t : ℂ) * r₁ + (t : ℂ) ^ 2 * r₂ := by
    dsimp only [ayR, z₁, z₂, r₀, r₁, r₂]
    simp only [star_add, star_one, star_mul, star_ofReal_complex]; ring
  let f₀ : ℝ → ℂ := fun t ↦ N 0 1 * star (ayR N (z₁ t) (z₂ t)) - star (N 1 0) * ayR N (z₁ t) (z₂ t)
  let g₁ : ℝ → ℂ := fun t ↦ (d₁₀ : ℂ) * z₁ t
  let g₂ : ℝ → ℂ := fun t ↦ (d₁₀ : ℂ) * z₂ t
  have hf₀_poly (t : ℝ) : f₀ t =
      (N 0 1 * star r₀ - star (N 1 0) * r₀) +
        (N 0 1 * star r₁ - star (N 1 0) * r₁) * (t : ℂ) +
        (N 0 1 * star r₂ - star (N 1 0) * r₂) * (t : ℂ) ^ 2 + 0 * (t : ℂ) ^ 3 := by
    dsimp only [f₀]; rw [hr_poly]
    simp only [star_add, star_mul, star_pow, star_ofReal_complex]; ring
  have hG_iso (t : ℝ) :
      ⟪(!₂[f₀ t, ((1 - t : ℝ) : ℂ) * g₁ t, ((1 - t : ℝ) : ℂ) * g₂ t] : EuclideanSpace ℂ (Fin 3)),
        N.toEuclideanLin !₂[f₀ t, ((1 - t : ℝ) : ℂ) * g₁ t, ((1 - t : ℝ) : ℂ) * g₂ t]⟫_ℂ = 0 := by
    rw [inner_fin_three_of_zero_zero hN00]
    change star (f₀ t) * ayP N (((1 - t : ℝ) : ℂ) * g₁ t) (((1 - t : ℝ) : ℂ) * g₂ t) +
      ayQ N (((1 - t : ℝ) : ℂ) * g₁ t) (((1 - t : ℝ) : ℂ) * g₂ t) * f₀ t +
      ayR N (((1 - t : ℝ) : ℂ) * g₁ t) (((1 - t : ℝ) : ℂ) * g₂ t) = 0
    have hpW : ayP N (((1 - t : ℝ) : ℂ) * g₁ t) (((1 - t : ℝ) : ℂ) * g₂ t) =
        ((1 - t : ℝ) : ℂ) * (d₁₀ : ℂ) * ayP N (z₁ t) (z₂ t) := by dsimp [ayP, g₁, g₂]; ring
    have hqW : ayQ N (((1 - t : ℝ) : ℂ) * g₁ t) (((1 - t : ℝ) : ℂ) * g₂ t) =
        ((1 - t : ℝ) : ℂ) * (d₁₀ : ℂ) * ayQ N (z₁ t) (z₂ t) := by
      dsimp only [ayQ, g₁, g₂]; simp only [star_mul, star_ofReal_complex]; ring
    have hrW : ayR N (((1 - t : ℝ) : ℂ) * g₁ t) (((1 - t : ℝ) : ℂ) * g₂ t) =
        (((1 - t : ℝ) : ℂ) * (d₁₀ : ℂ)) ^ 2 * ayR N (z₁ t) (z₂ t) := by
      dsimp only [ayR, g₁, g₂]; simp only [star_mul, star_ofReal_complex]; ring
    rw [hpW, hqW, hrW, hp_t, hq_t]
    dsimp only [f₀]; simp only [star_sub, star_mul, star_star, hd_eq]; ring
  have hg_ne (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) : g₁ t ≠ 0 ∨ g₂ t ≠ 0 := by
    by_cases ht : t = 0
    · left; simp [g₁, z₁, ht, hd₁₀_pos.ne']
    · right; exact mul_ne_zero hd₁₀_ne (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) hz₂s_ne)
  have hg₂_one : g₂ 1 ≠ 0 := by simpa [g₂, z₂] using mul_ne_zero hd₁₀_ne hz₂s_ne
  have hbal : ‖ayP N (g₁ 1) (g₂ 1)‖ = ‖ayQ N (g₁ 1) (g₂ 1)‖ := by
    have hp1 : ayP N (g₁ 1) (g₂ 1) = (d₁₀ : ℂ) * ayP N (z₁ 1) (z₂ 1) := by dsimp [ayP, g₁, g₂]; ring
    have hq1 : ayQ N (g₁ 1) (g₂ 1) = (d₁₀ : ℂ) * ayQ N (z₁ 1) (z₂ 1) := by
      dsimp only [ayQ, g₁, g₂]; simp only [star_mul, star_ofReal_complex]; ring
    rw [hp1, hq1, hp_t 1, hq_t 1]; simp
  have hjoin := joinedIn_isotropicCone_of_cubic_curve hN00 hf₀_poly (by fun_prop) (by fun_prop)
    hG_iso hg_ne hg₂_one hbal
  have h0_eq : (!₂[f₀ 0, g₁ 0, g₂ 0] : EuclideanSpace ℂ (Fin 3)) = (d₁₀ : ℂ) • !₂[c₀, 1, 0] := by
    rw [← ayCurve_one_zero hN00 hy]
    ext i; fin_cases i <;> simp [f₀, g₁, g₂, ayCurve, z₁, z₂, ayP, ayQ, ayDelta, d₁₀]
  rw [h0_eq] at hjoin
  exact hjoin.trans (joinedIn_isotropicCone_smul hy hd₁₀_ne).symm

private lemma joinedIn_isotropicCone_fin_three_lt_ps_ne {N : Matrix (Fin 3) (Fin 3) ℂ}
    {c₀ : ℂ} (hN00 : N 0 0 = 0)
    (hy : (!₂[c₀, 1, 0] : EuclideanSpace ℂ (Fin 3)) ∈ N.isotropicCone)
    (hlt : ‖N 0 1‖ < ‖N 1 0‖) (hps : ayP N (-star (N 2 0)) (star (N 1 0)) ≠ 0) :
    JoinedIn N.isotropicCone !₂[1, 0, 0] !₂[c₀, 1, 0] := by
  have hN10_pos : 0 < ‖N 1 0‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  let d₁₀ : ℝ := ‖N 1 0‖ ^ 2 - ‖N 0 1‖ ^ 2
  have hd₁₀_pos : 0 < d₁₀ := by nlinarith [norm_nonneg (N 0 1), hlt]
  have hd₁₀_ne : (d₁₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₁₀_pos.ne'
  let z₁s : ℂ := -star (N 2 0)
  let z₂s : ℂ := star (N 1 0)
  have hz₂s_ne : z₂s ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp hN10_pos.ne')
  let v₀ : ℂ := ((‖N 1 0‖ : ℂ) - N 0 1) / ayP N z₁s z₂s
  have hv₀_ne : v₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr fun heq ↦ hlt.ne' (by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using congrArg norm heq)) hps
  let w₁ : ℂ := v₀ * z₁s
  let w₂ : ℂ := v₀ * z₂s
  have hw₂_ne : w₂ ≠ 0 := mul_ne_zero hv₀_ne hz₂s_ne
  let z₁ : ℝ → ℂ := fun s ↦ 1 + (s : ℂ) * w₁
  let z₂ : ℝ → ℂ := fun s ↦ (s : ℂ) * w₂
  have hp_s (s : ℝ) : ayP N (z₁ s) (z₂ s) =
      ((1 - s : ℝ) : ℂ) * N 0 1 + (s : ℂ) * (‖N 1 0‖ : ℂ) := by
    have hp_w : N 0 1 * w₁ + N 0 2 * w₂ = (‖N 1 0‖ : ℂ) - N 0 1 :=
      (show N 0 1 * (v₀ * z₁s) + N 0 2 * (v₀ * z₂s) = v₀ * ayP N z₁s z₂s by
        dsimp [ayP]; ring).trans (div_mul_cancel₀ _ hps)
    dsimp only [ayP, z₁, z₂]; simp only [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination (s : ℂ) * hp_w
  have hq_s (s : ℝ) : ayQ N (z₁ s) (z₂ s) = N 1 0 := by
    dsimp only [ayQ, z₁, z₂, w₁, w₂, z₁s, z₂s]
    simp only [star_add, star_one, star_mul, star_neg, star_star, star_ofReal_complex]; ring
  let td : ℝ → ℝ := fun s ↦
    (1 + s) * ‖N 1 0‖ ^ 2 - (1 - s) * ‖N 0 1‖ ^ 2 - 2 * s * ‖N 1 0‖ * (N 0 1).re
  have htd_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < td s := by
    have hre : (N 0 1).re ≤ ‖N 0 1‖ := Complex.re_le_norm (N 0 1)
    have hid : td s = (1 - s) * d₁₀ + 2 * s * ‖N 1 0‖ * (‖N 1 0‖ - (N 0 1).re) := by
      dsimp only [td, d₁₀]; ring
    rw [hid]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · linarith [hd₁₀_pos]
    · have ht1 : 0 ≤ (1 - s) * d₁₀ := mul_nonneg (by linarith [hs.2]) hd₁₀_pos.le
      have ht2 : 0 < 2 * s * ‖N 1 0‖ * (‖N 1 0‖ - (N 0 1).re) :=
        mul_pos (mul_pos (by positivity) hN10_pos) (by linarith [hlt, hre])
      linarith
  have hdel_eq (s : ℝ) : ayDelta N (z₁ s) (z₂ s) = (1 - s) * td s := by
    dsimp only [ayDelta]
    rw [hq_s, hp_s, ← Complex.normSq_eq_norm_sq (((1 - s : ℝ) : ℂ) * N 0 1 + _)]
    have ha_sq : (N 0 1).re ^ 2 + (N 0 1).im ^ 2 = ‖N 0 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    dsimp only [td]; linear_combination -((1 - s) ^ 2) * ha_sq
  let r₀ : ℂ := N 1 1
  let r₁ : ℂ := (N 1 1 * w₁ + N 1 2 * w₂) + (star w₁ * N 1 1 + star w₂ * N 2 1)
  let r₂ : ℂ := ayR N w₁ w₂
  have hr_poly (s : ℝ) : ayR N (z₁ s) (z₂ s) = r₀ + (s : ℂ) * r₁ + (s : ℂ) ^ 2 * r₂ := by
    dsimp only [ayR, z₁, z₂, r₀, r₁, r₂]
    simp only [star_add, star_one, star_mul, star_ofReal_complex]; ring
  let p₁ : ℂ := (‖N 1 0‖ : ℂ) - N 0 1
  let f₀ : ℝ → ℂ := fun s ↦ ayP N (z₁ s) (z₂ s) * star (ayR N (z₁ s) (z₂ s)) -
    star (ayQ N (z₁ s) (z₂ s)) * ayR N (z₁ s) (z₂ s)
  let g₁ : ℝ → ℂ := fun s ↦ (td s : ℂ) * z₁ s
  let g₂ : ℝ → ℂ := fun s ↦ (td s : ℂ) * z₂ s
  have hf₀_poly (s : ℝ) : f₀ s =
      (N 0 1 * star r₀ - star (N 1 0) * r₀) +
        (N 0 1 * star r₁ + p₁ * star r₀ - star (N 1 0) * r₁) * (s : ℂ) +
        (N 0 1 * star r₂ + p₁ * star r₁ - star (N 1 0) * r₂) * (s : ℂ) ^ 2 +
        (p₁ * star r₂) * (s : ℂ) ^ 3 := by
    dsimp only [f₀, p₁]; rw [hp_s, hq_s, hr_poly]
    simp only [star_add, star_mul, star_pow, star_ofReal_complex, Complex.ofReal_sub,
      Complex.ofReal_one]; ring
  have hG_eq (s : ℝ) :
      (!₂[f₀ s, ((1 - s : ℝ) : ℂ) * g₁ s, ((1 - s : ℝ) : ℂ) * g₂ s] : EuclideanSpace ℂ (Fin 3)) =
        ayCurve N (z₁ s) (z₂ s) := by
    ext i; fin_cases i <;> simp [f₀, g₁, g₂, ayCurve, hdel_eq, mul_assoc]
  have hG_iso (s : ℝ) :
      ⟪(!₂[f₀ s, ((1 - s : ℝ) : ℂ) * g₁ s, ((1 - s : ℝ) : ℂ) * g₂ s] : EuclideanSpace ℂ (Fin 3)),
        N.toEuclideanLin !₂[f₀ s, ((1 - s : ℝ) : ℂ) * g₁ s, ((1 - s : ℝ) : ℂ) * g₂ s]⟫_ℂ = 0 := by
    rw [hG_eq]; exact inner_ayCurve_eq_zero hN00 (z₁ s) (z₂ s)
  have hg_ne (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : g₁ s ≠ 0 ∨ g₂ s ≠ 0 := by
    have htd_ne : (td s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htd_pos hs).ne'
    by_cases hs0 : s = 0
    · subst hs0; left; simp [g₁, z₁, (htd_pos hs).ne']
    · right; exact mul_ne_zero htd_ne (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0) hw₂_ne)
  have hg₂_one : g₂ 1 ≠ 0 := by
    simpa [g₂, z₂] using
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (htd_pos ⟨zero_le_one, le_rfl⟩).ne') hw₂_ne
  have hbal : ‖ayP N (g₁ 1) (g₂ 1)‖ = ‖ayQ N (g₁ 1) (g₂ 1)‖ := by
    have hp1 : ayP N (g₁ 1) (g₂ 1) = (td 1 : ℂ) * (‖N 1 0‖ : ℂ) :=
      (show ayP N (g₁ 1) (g₂ 1) = (td 1 : ℂ) * ayP N (z₁ 1) (z₂ 1) by
        dsimp [ayP, g₁, g₂]; ring).trans (by rw [hp_s 1]; simp)
    have hq1 : ayQ N (g₁ 1) (g₂ 1) = (td 1 : ℂ) * N 1 0 :=
      (show ayQ N (g₁ 1) (g₂ 1) = (td 1 : ℂ) * ayQ N (z₁ 1) (z₂ 1) by
        dsimp only [ayQ, g₁, g₂]; simp only [star_mul, star_ofReal_complex]; ring).trans
        (by rw [hq_s 1])
    rw [hp1, hq1, norm_mul, norm_mul, Complex.norm_real ‖N 1 0‖,
      Real.norm_of_nonneg (norm_nonneg _)]
  have hjoin := joinedIn_isotropicCone_of_cubic_curve hN00 hf₀_poly (by fun_prop) (by fun_prop)
    hG_iso hg_ne hg₂_one hbal
  have h0_eq : (!₂[f₀ 0, g₁ 0, g₂ 0] : EuclideanSpace ℂ (Fin 3)) = (d₁₀ : ℂ) • !₂[c₀, 1, 0] := by
    have hg0 := hG_eq 0
    simp only [sub_zero, Complex.ofReal_one, one_mul] at hg0
    rw [hg0, show z₁ 0 = 1 by simp [z₁], show z₂ 0 = 0 by simp [z₂], ayCurve_one_zero hN00 hy]
  rw [h0_eq] at hjoin
  exact hjoin.trans (joinedIn_isotropicCone_smul hy hd₁₀_ne).symm

private lemma joinedIn_isotropicCone_fin_three_reduced {N : Matrix (Fin 3) (Fin 3) ℂ} {c₀ : ℂ}
    (hN00 : N 0 0 = 0) (hy : (!₂[c₀, 1, 0] : EuclideanSpace ℂ (Fin 3)) ∈ N.isotropicCone)
    (hneq : ‖N 0 1‖ ≠ ‖N 1 0‖) : JoinedIn N.isotropicCone !₂[1, 0, 0] !₂[c₀, 1, 0] := by
  have hlt_main {M : Matrix (Fin 3) (Fin 3) ℂ} (hM00 : M 0 0 = 0)
      (hyM : (!₂[c₀, 1, 0] : EuclideanSpace ℂ (Fin 3)) ∈ M.isotropicCone)
      (hlt : ‖M 0 1‖ < ‖M 1 0‖) : JoinedIn M.isotropicCone !₂[1, 0, 0] !₂[c₀, 1, 0] := by
    by_cases hps : ayP M (-star (M 2 0)) (star (M 1 0)) = 0
    · exact joinedIn_isotropicCone_fin_three_lt_ps_zero hM00 hyM hlt hps
    · exact joinedIn_isotropicCone_fin_three_lt_ps_ne hM00 hyM hlt hps
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact hlt_main hN00 hy hlt
  · rw [← isotropicCone_conjTranspose N] at hy ⊢
    exact hlt_main (by simp [hN00]) hy (by simpa using hgt)

end FinThreeReduced

/-- **Path-connectedness of complex isotropic cones (`3 ≤ card n`)**: for any complex square matrix
`M : Matrix n n ℂ` on a finite index type of cardinality at least `3`, any two vectors in
`M.isotropicCone` are joined by a continuous path inside `M.isotropicCone`. -/
theorem joinedIn_isotropicCone {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 3 ≤ Fintype.card n) {M : Matrix n n ℂ} {x y : EuclideanSpace ℂ n}
    (hx : x ∈ M.isotropicCone) (hy : y ∈ M.isotropicCone) :
    JoinedIn M.isotropicCone x y := by
  by_cases hcol : ∃ c : ℂ, y = c • x
  · obtain ⟨c, rfl⟩ := hcol
    exact joinedIn_isotropicCone_smul hx (fun hc0 ↦ hy.1 (by simp [hc0]))
  · push Not at hcol
    by_cases hnorm : ‖⟪x, M.toEuclideanLin y⟫_ℂ‖ = ‖⟪y, M.toEuclideanLin x⟫_ℂ‖
    · exact joinedIn_isotropicCone_of_norm_inner_eq hx hy hcol hnorm
    · have hx_cne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx.1)
      let e₀ : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
      have he₀_norm : ‖e₀‖ = 1 := norm_inv_smul_eq_one hx.1
      have he₀_in : ⟪e₀, e₀⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he₀_norm, RCLike.ofReal_one, one_pow]
      let α₀ : ℂ := ⟪e₀, y⟫_ℂ
      let y' : EuclideanSpace ℂ n := y - α₀ • e₀
      have hy'_ne : y' ≠ 0 := fun h0 ↦ hcol (α₀ * (‖x‖ : ℂ)⁻¹)
        (by simpa [e₀, smul_smul] using sub_eq_zero.mp h0)
      have hy'_cne : (‖y'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy'_ne)
      let e₁ : EuclideanSpace ℂ n := (‖y'‖ : ℂ)⁻¹ • y'
      have he₁_norm : ‖e₁‖ = 1 := norm_inv_smul_eq_one hy'_ne
      have he₁_in : ⟪e₁, e₁⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he₁_norm, RCLike.ofReal_one, one_pow]
      have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
        dsimp only [e₁, y', α₀]
        rw [inner_smul_right, inner_sub_right, inner_smul_right, he₀_in, mul_one, sub_self,
          mul_zero]
      let Fset : Finset (EuclideanSpace ℂ n) := {e₀, e₁}
      let S : Submodule ℂ (EuclideanSpace ℂ n) := Submodule.span ℂ (Fset : Set _)
      have hS_le : Module.finrank ℂ S ≤ 2 :=
        (finrank_span_finset_le_card Fset).trans Finset.card_le_two
      have hperp_pos : 0 < Module.finrank ℂ ↥Sᗮ := by
        have hsum := S.finrank_add_finrank_orthogonal
        rw [finrank_euclideanSpace] at hsum; omega
      obtain ⟨w₀, hw₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hperp_pos
      have hw_ne : (w₀ : EuclideanSpace ℂ n) ≠ 0 := fun h0 ↦ hw₀_ne (Subtype.ext h0)
      let e₂ : EuclideanSpace ℂ n := (‖(w₀ : EuclideanSpace ℂ n)‖ : ℂ)⁻¹ • (w₀ : EuclideanSpace ℂ n)
      have he₂_norm : ‖e₂‖ = 1 := norm_inv_smul_eq_one hw_ne
      have he₂_in : ⟪e₂, e₂⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he₂_norm, RCLike.ofReal_one, one_pow]
      have he₀₂ : ⟪e₀, e₂⟫_ℂ = 0 := by
        rw [inner_smul_right, (Submodule.mem_orthogonal S w₀.val).mp w₀.property e₀
          (Submodule.subset_span (by simp [Fset])), mul_zero]
      have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
        rw [inner_smul_right, (Submodule.mem_orthogonal S w₀.val).mp w₀.property e₁
          (Submodule.subset_span (by simp [Fset])), mul_zero]
      have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, he₀₁, map_zero]
      have he₂₀ : ⟪e₂, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, he₀₂, map_zero]
      have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, he₁₂, map_zero]
      let V : Matrix n (Fin 3) ℂ := Matrix.of fun i j ↦ ![e₀ i, e₁ i, e₂ i] j
      have hsum_inner (p q : EuclideanSpace ℂ n) :
          ∑ i, (starRingEnd ℂ) (p.ofLp i) * q.ofLp i = ⟪p, q⟫_ℂ := by
        simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
      have hVV : Vᴴ * V = 1 := by
        ext r s; fin_cases r <;> fin_cases s
        · simpa [V, Matrix.mul_apply] using (hsum_inner e₀ e₀).trans he₀_in
        · simpa [V, Matrix.mul_apply] using (hsum_inner e₀ e₁).trans he₀₁
        · simpa [V, Matrix.mul_apply, vecHead, vecTail] using (hsum_inner e₀ e₂).trans he₀₂
        · simpa [V, Matrix.mul_apply] using (hsum_inner e₁ e₀).trans he₁₀
        · simpa [V, Matrix.mul_apply] using (hsum_inner e₁ e₁).trans he₁_in
        · simpa [V, Matrix.mul_apply, vecHead, vecTail] using (hsum_inner e₁ e₂).trans he₁₂
        · simpa [V, Matrix.mul_apply, vecHead, vecTail] using (hsum_inner e₂ e₀).trans he₂₀
        · simpa [V, Matrix.mul_apply, vecHead, vecTail] using (hsum_inner e₂ e₁).trans he₂₁
        · simpa [V, Matrix.mul_apply, vecHead, vecTail] using (hsum_inner e₂ e₂).trans he₂_in
      have hV_apply (u : EuclideanSpace ℂ (Fin 3)) :
          V.toEuclideanLin u = u 0 • e₀ + u 1 • e₁ + u 2 • e₂ := by
        ext i; simp only [V, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
          cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, mul_comm]
      let N : Matrix (Fin 3) (Fin 3) ℂ := Vᴴ * M * V
      have hV_cone {u : EuclideanSpace ℂ (Fin 3)} (hu : u ∈ N.isotropicCone) :
          V.toEuclideanLin u ∈ M.isotropicCone :=
        ⟨fun h0 ↦ hu.1 (norm_eq_zero.mp (by
          rw [← norm_toEuclideanLin_of_conjTranspose_mul_self_eq_one hVV, h0, norm_zero])),
          by rw [← inner_conj_toEuclideanLin V M u u]; exact hu.2⟩
      let δ₀ : EuclideanSpace ℂ (Fin 3) := !₂[1, 0, 0]
      have hVδ₀ : V.toEuclideanLin δ₀ = e₀ := by
        rw [hV_apply]; simp [δ₀]
      have hx_eq : x = (‖x‖ : ℂ) • e₀ := (smul_inv_smul₀ hx_cne x).symm
      have he₀_cone : e₀ ∈ M.isotropicCone := smul_mem_isotropicCone hx (inv_ne_zero hx_cne)
      have hN00 : N 0 0 = 0 := by
        have h0 : ⟪δ₀, N.toEuclideanLin δ₀⟫_ℂ = 0 := by
          rw [inner_conj_toEuclideanLin V M δ₀ δ₀, hVδ₀]; exact he₀_cone.2
        rw [inner_toEuclideanLin_eq_dotProduct] at h0
        simpa [δ₀, dotProduct, mulVec, Fin.sum_univ_three, vecHead, vecTail] using h0
      let c₀ : ℂ := α₀ / (‖y'‖ : ℂ)
      let y₀ : EuclideanSpace ℂ (Fin 3) := !₂[c₀, 1, 0]
      have hy_eq : y = (‖y'‖ : ℂ) • V.toEuclideanLin y₀ := by
        rw [hV_apply]
        have hy₀_2 : y₀ 2 = 0 := by simp [y₀]
        have hy₀_0 : y₀ 0 = c₀ := rfl
        have hy₀_1 : y₀ 1 = 1 := rfl
        rw [hy₀_0, hy₀_1, hy₀_2, one_smul, zero_smul, add_zero, smul_add, smul_smul,
          mul_div_cancel₀ _ hy'_cne, smul_inv_smul₀ hy'_cne y', add_comm]
        exact (sub_add_cancel y (α₀ • e₀)).symm
      have hy₀_cone : y₀ ∈ N.isotropicCone := by
        refine ⟨fun h0 ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h0), ?_⟩
        have hy_zero := hy.2
        rw [hy_eq, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← inner_conj_toEuclideanLin V M y₀ y₀] at hy_zero
        exact (mul_eq_zero.mp hy_zero).resolve_left (mul_ne_zero hy'_cne hy'_cne)
      have hneq : ‖N 0 1‖ ≠ ‖N 1 0‖ := fun heq ↦ hnorm (by
        have hxy : ⟪x, M.toEuclideanLin y⟫_ℂ = (‖x‖ : ℂ) * (‖y'‖ : ℂ) * N 0 1 := by
          calc ⟪x, M.toEuclideanLin y⟫_ℂ
              = ⟪(‖x‖ : ℂ) • V.toEuclideanLin δ₀,
                  M.toEuclideanLin ((‖y'‖ : ℂ) • V.toEuclideanLin y₀)⟫_ℂ := by
                rw [hVδ₀, ← hx_eq, ← hy_eq]
            _ = (‖x‖ : ℂ) * (‖y'‖ : ℂ) * ⟪δ₀, N.toEuclideanLin y₀⟫_ℂ := by
                rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
                  ← inner_conj_toEuclideanLin V M δ₀ y₀]; ring
            _ = (‖x‖ : ℂ) * (‖y'‖ : ℂ) * N 0 1 := by
                rw [(inner_delta0_of_zero_zero hN00 y₀).1]
                have hy₀_2 : y₀ 2 = 0 := by simp [y₀]
                have hy₀_1 : y₀ 1 = 1 := rfl
                simp [ayP, hy₀_1, hy₀_2]
        have hyx : ⟪y, M.toEuclideanLin x⟫_ℂ = (‖y'‖ : ℂ) * (‖x‖ : ℂ) * N 1 0 := by
          calc ⟪y, M.toEuclideanLin x⟫_ℂ
              = ⟪(‖y'‖ : ℂ) • V.toEuclideanLin y₀,
                  M.toEuclideanLin ((‖x‖ : ℂ) • V.toEuclideanLin δ₀)⟫_ℂ := by
                rw [hVδ₀, ← hx_eq, ← hy_eq]
            _ = (‖y'‖ : ℂ) * (‖x‖ : ℂ) * ⟪y₀, N.toEuclideanLin δ₀⟫_ℂ := by
                rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
                  ← inner_conj_toEuclideanLin V M y₀ δ₀]; ring
            _ = (‖y'‖ : ℂ) * (‖x‖ : ℂ) * N 1 0 := by
                rw [(inner_delta0_of_zero_zero hN00 y₀).2]
                have hy₀_2 : y₀ 2 = 0 := by simp [y₀]
                have hy₀_1 : y₀ 1 = 1 := rfl
                simp [ayQ, hy₀_1, hy₀_2]
        rw [hxy, hyx, norm_mul, norm_mul, norm_mul, norm_mul, heq]; ring)
      have hjoinN := joinedIn_isotropicCone_fin_three_reduced hN00 hy₀_cone hneq
      have hpush : JoinedIn M.isotropicCone e₀ (V.toEuclideanLin y₀) := by
        rw [← hVδ₀]
        exact (hjoinN.map V.toEuclideanLin.continuous_of_finiteDimensional.continuousOn).mono
          (by rintro _ ⟨u, hu, rfl⟩; exact hV_cone hu)
      exact (joinedIn_isotropicCone_smul hx (inv_ne_zero hx_cne)).trans
        (hpush.trans (by rw [hy_eq]; exact joinedIn_isotropicCone_smul (hV_cone hy₀_cone) hy'_cne))

/-- **Path-connectedness of nonempty complex isotropic cones (`3 ≤ card n`)**: if
`3 ≤ Fintype.card n` and `M.isotropicCone` is nonempty, then `M.isotropicCone` is
path-connected. -/
theorem isPathConnected_isotropicCone_of_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 3 ≤ Fintype.card n) {M : Matrix n n ℂ} (hne : M.isotropicCone.Nonempty) :
    IsPathConnected M.isotropicCone :=
  let ⟨x, hx⟩ := hne; ⟨x, hx, fun {_} hy ↦ joinedIn_isotropicCone hcard hx hy⟩

/-- On `Fin 2`, `x ∈ (Matrix.single 0 1 (2 : ℂ)).isotropicCone ↔ x ≠ 0 ∧ (x 0 = 0 ∨ x 1 = 0)`. -/
theorem mem_isotropicCone_single_zero_one_two_fin_two_iff (x : EuclideanSpace ℂ (Fin 2)) :
    x ∈ (Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)).isotropicCone ↔
      x ≠ 0 ∧ (x 0 = 0 ∨ x 1 = 0) := by
  rw [mem_isotropicCone_iff, inner_toEuclideanLin_eq_dotProduct]
  simp [dotProduct, mulVec, Fin.sum_univ_two]

/-- **Sharpness at `card n = 2`**: for `M = Matrix.single 0 1 (2 : ℂ)` on `Fin 2`, `!₂[1, 0]` and
`!₂[0, 1]` lie in `M.isotropicCone` but are not joined in `M.isotropicCone`. -/
theorem exists_mem_isotropicCone_not_joinedIn_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 2
    ∃ x ∈ M.isotropicCone, ∃ y ∈ M.isotropicCone, ¬ JoinedIn M.isotropicCone x y := by
  intro M
  let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := !₂[0, 1]
  refine ⟨e₀, (mem_isotropicCone_single_zero_one_two_fin_two_iff e₀).mpr
    ⟨fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h), Or.inr rfl⟩,
    e₁, (mem_isotropicCone_single_zero_one_two_fin_two_iff e₁).mpr
    ⟨fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h), Or.inl rfl⟩,
    fun ⟨γ, hγ⟩ ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ ‖(γ (projIcc 0 1 zero_le_one t)) 0‖ -
    ‖(γ (projIcc 0 1 zero_le_one t)) 1‖
  obtain ⟨t, _, hgt⟩ := intermediate_value_Icc' zero_le_one (f := g) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) by simp [g, e₀, e₁])
  let s : I := projIcc 0 1 zero_le_one t
  have hnorm_eq : ‖(γ s) 0‖ = ‖(γ s) 1‖ := sub_eq_zero.mp hgt
  obtain ⟨h_ne, h0 | h1⟩ := (mem_isotropicCone_single_zero_one_two_fin_two_iff (γ s)).mp (hγ s)
  · have h1' : (γ s) 1 = 0 := norm_eq_zero.mp (by rw [← hnorm_eq, h0, norm_zero])
    exact h_ne (by ext i; fin_cases i <;> [exact h0; exact h1'])
  · have h0' : (γ s) 0 = 0 := norm_eq_zero.mp (by rw [hnorm_eq, h1, norm_zero])
    exact h_ne (by ext i; fin_cases i <;> [exact h0'; exact h1])

/-- The nonempty isotropic cone of `Matrix.single 0 1 (2 : ℂ)` on `Fin 2` is not path-connected. -/
theorem not_isPathConnected_isotropicCone_single_fin_two :
    ¬ IsPathConnected (Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)).isotropicCone := fun hpc ↦ by
  obtain ⟨x, hx, y, hy, hnot⟩ := exists_mem_isotropicCone_not_joinedIn_fin_two
  exact hnot (hpc.joinedIn x hx y hy)

end IsotropicConePathConnected

section AuYeungTsingConvexity

/-- **Au-Yeung–Tsing Convexity Theorem**: for `3 ≤ Fintype.card n` and three Hermitian matrices
`A : Fin 3 → Matrix n n ℂ`, `hermitianJointNumericalRange A ⊆ Fin 3 → ℝ` is convex. -/
theorem convex_hermitianJointNumericalRange_fin_three {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 3 ≤ Fintype.card n) {A : Fin 3 → Matrix n n ℂ} (hA : ∀ k, (A k).IsHermitian) :
    Convex ℝ (hermitianJointNumericalRange A) := by
  intro p hp q hq a b ha hb hab
  by_cases hpq : p = q
  · subst hpq; rwa [← add_smul, hab, one_smul]
  · let pE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 p
    let qE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 q
    let rE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (a • p + b • q)
    let d : EuclideanSpace ℝ (Fin 3) := qE - pE
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr fun h0 ↦
      hpq (congrArg WithLp.ofLp (sub_eq_zero.mp h0).symm)
    let e₂ : EuclideanSpace ℝ (Fin 3) := ‖d‖⁻¹ • d
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    have hd_eq : d = ‖d‖ • e₂ := (smul_inv_smul₀ hd_pos.ne' d).symm
    have horth : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ ↦ e₂) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hij : (⟨i, hi⟩ : ({2} : Set (Fin 3))) = ⟨j, hj⟩ :=
        Subtype.ext ((Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm)
      rw [hij]; simp [inner_self_eq_norm_sq_to_K, he₂_norm]
    obtain ⟨f, hf₂⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    have hf2 : f 2 = e₂ := hf₂ 2 (Set.mem_singleton 2)
    have hrE_eq : rE = pE + b • d := by
      ext k; change a * p k + b * q k = p k + b * (q k - p k); linear_combination p k * hab
    have hfd (j : Fin 3) (hj : j ≠ 2) : ⟪f j, d⟫_ℝ = 0 := by
      rw [hd_eq, ← hf2, inner_smul_right, f.orthonormal.2 hj, mul_zero]
    let μ₀ : ℝ := ⟪f 0, pE⟫_ℝ
    let μ₁ : ℝ := ⟪f 1, pE⟫_ℝ
    have hf2_d : ⟪f 2, d⟫_ℝ = ‖d‖ := by
      conv_lhs => rw [hd_eq]
      rw [← hf2, real_inner_smul_right, hf2, real_inner_self_eq_norm_sq, he₂_norm]
      ring
    let K : Fin 3 → Matrix n n ℂ := fun j ↦ ∑ k : Fin 3, ((f j k : ℝ) : ℂ) • A k
    let wMap : EuclideanSpace ℂ n → (Fin 3 → ℝ) := fun u k ↦ (⟪u, (A k).toEuclideanLin u⟫_ℂ).re
    have hK_inner (j : Fin 3) (u : EuclideanSpace ℂ n) :
        ⟪u, (K j).toEuclideanLin u⟫_ℂ = ((⟪f j, WithLp.toLp 2 (wMap u)⟫_ℝ : ℝ) : ℂ) := by
      have hK_sum : ⟪u, (K j).toEuclideanLin u⟫_ℂ =
          ∑ k : Fin 3, ((f j k : ℝ) : ℂ) * ⟪u, (A k).toEuclideanLin u⟫_ℂ := by
        simp only [K, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
          inner_smul_right]
      have hf_sum : ⟪f j, WithLp.toLp 2 (wMap u)⟫_ℝ = ∑ k : Fin 3, (f j k : ℝ) * wMap u k := by
        simp [PiLp.inner_apply, mul_comm]
      rw [hK_sum, hf_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [inner_eq_ofReal_re_of_isHermitian (hA k) u, Complex.ofReal_mul]
    let M : Matrix n n ℂ :=
      (K 0 - (μ₀ : ℂ) • (1 : Matrix n n ℂ)) + Complex.I • (K 1 - (μ₁ : ℂ) • (1 : Matrix n n ℂ))
    have hM_unit {u : EuclideanSpace ℂ n} (hu : ‖u‖ = 1) :
        ⟪u, M.toEuclideanLin u⟫_ℂ =
          ⟨⟪f 0, WithLp.toLp 2 (wMap u)⟫_ℝ - μ₀, ⟪f 1, WithLp.toLp 2 (wMap u)⟫_ℝ - μ₁⟩ := by
      have hu1 : M.toEuclideanLin u = (K 0).toEuclideanLin u - (μ₀ : ℂ) • u +
          Complex.I • ((K 1).toEuclideanLin u - (μ₁ : ℂ) • u) := by
        simp only [M, toEuclideanLin, map_add, map_sub, map_smul, toLpLin_one,
          LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have huu : ⟪u, u⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
      rw [hu1, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_sub_right, inner_smul_right, huu, mul_one, hK_inner, hK_inner]
      apply Complex.ext <;> simp
    obtain ⟨xp, hxp_norm, hxp_w⟩ := hp
    obtain ⟨xq, hxq_norm, hxq_w⟩ := hq
    have hwp : wMap xp = p := funext hxp_w
    have hwq : wMap xq = q := funext hxq_w
    have hq_eq : qE = pE + d := (add_sub_cancel pE qE).symm
    have hxp_iso : xp ∈ M.isotropicCone := ⟨fun h0 ↦ by simp [h0] at hxp_norm, by
      rw [hM_unit hxp_norm, hwp]; exact Complex.ext (sub_self μ₀) (sub_self μ₁)⟩
    have hxq_iso : xq ∈ M.isotropicCone := ⟨fun h0 ↦ by simp [h0] at hxq_norm, by
      rw [hM_unit hxq_norm, hwq]; change (⟨⟪f 0, qE⟫_ℝ - μ₀, ⟪f 1, qE⟫_ℝ - μ₁⟩ : ℂ) = 0
      rw [hq_eq, inner_add_right, inner_add_right, hfd 0 (by decide), hfd 1 (by decide)]
      exact Complex.ext (by simp [μ₀]) (by simp [μ₁])⟩
    obtain ⟨γ, hγ⟩ := joinedIn_isotropicCone hcard hxp_iso hxq_iso
    let uCurve : ℝ → EuclideanSpace ℂ n := fun t ↦
      (‖γ (projIcc 0 1 zero_le_one t)‖ : ℂ)⁻¹ • γ (projIcc 0 1 zero_le_one t)
    have huCurve_cont : ContinuousOn uCurve (Set.Icc 0 1) := by
      refine Continuous.continuousOn ?_
      have hγ_ne : ∀ t : ℝ, (‖γ (projIcc 0 1 zero_le_one t)‖ : ℂ) ≠ 0 := fun t ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ _).1)
      exact Continuous.smul (Continuous.inv₀ (by fun_prop) hγ_ne) (by fun_prop)
    have huCurve_unit (t : ℝ) : ‖uCurve t‖ = 1 := norm_inv_smul_eq_one (hγ _).1
    have huCurve_iso (t : ℝ) : uCurve t ∈ M.isotropicCone :=
      smul_mem_isotropicCone (hγ _)
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ _).1)))
    have huCurve0 : uCurve 0 = xp := by
      have hp0 : projIcc 0 1 zero_le_one 0 = (0 : I) := Subtype.ext (by simp)
      dsimp only [uCurve]; rw [hp0, γ.source, hxp_norm]; simp
    have huCurve1 : uCurve 1 = xq := by
      have hp1 : projIcc 0 1 zero_le_one 1 = (1 : I) := Subtype.ext (by simp)
      dsimp only [uCurve]; rw [hp1, γ.target, hxq_norm]; simp
    let φ : ℝ → ℝ := fun t ↦ (⟪uCurve t, (K 2).toEuclideanLin (uCurve t)⟫_ℂ).re
    have hφ_eq (t : ℝ) : φ t = ⟪f 2, WithLp.toLp 2 (wMap (uCurve t))⟫_ℝ := by
      dsimp only [φ]; rw [hK_inner, Complex.ofReal_re]
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      (Complex.continuous_re.comp (continuous_inner_toEuclideanLin (K 2))).continuousOn.comp
        huCurve_cont (mapsTo_univ _ _)
    have hr2_mem : ⟪f 2, rE⟫_ℝ ∈ Set.Icc (φ 0) (φ 1) := by
      have hφ0 : φ 0 = ⟪f 2, pE⟫_ℝ := by rw [hφ_eq, huCurve0, hwp]
      have hφ1 : φ 1 = ⟪f 2, pE⟫_ℝ + ‖d‖ := by
        rw [hφ_eq, huCurve1, hwq]; change ⟪f 2, qE⟫_ℝ = _; rw [hq_eq, inner_add_right, hf2_d]
      rw [hrE_eq, inner_add_right, inner_smul_right, hf2_d, hφ0, hφ1]
      exact ⟨by nlinarith, by nlinarith [show b ≤ 1 by linarith]⟩
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc zero_le_one hφ_cont hr2_mem
    refine ⟨uCurve t₀, huCurve_unit t₀, fun k ↦ ?_⟩
    have hM0 := (huCurve_iso t₀).2; rw [hM_unit (huCurve_unit t₀)] at hM0
    have h0_eq : ⟪f 0, WithLp.toLp 2 (wMap (uCurve t₀))⟫_ℝ = ⟪f 0, rE⟫_ℝ := by
      rw [hrE_eq, inner_add_right, inner_smul_right, hfd 0 (by decide), mul_zero, add_zero]
      exact sub_eq_zero.mp (congrArg Complex.re hM0)
    have h1_eq : ⟪f 1, WithLp.toLp 2 (wMap (uCurve t₀))⟫_ℝ = ⟪f 1, rE⟫_ℝ := by
      rw [hrE_eq, inner_add_right, inner_smul_right, hfd 1 (by decide), mul_zero, add_zero]
      exact sub_eq_zero.mp (congrArg Complex.im hM0)
    have hLP : WithLp.toLp 2 (wMap (uCurve t₀)) = rE := f.repr.injective (by
      ext j; rw [f.repr_apply_apply, f.repr_apply_apply]
      fin_cases j <;> [exact h0_eq; exact h1_eq; exact (hφ_eq t₀).symm.trans ht₀])
    exact congrFun (congrArg WithLp.ofLp hLP) k

/-- **Pauli `Fin 2` joint numerical range**: `hermitianJointNumericalRange` of `(σ_z, σ_x, σ_y)`
equals the Euclidean unit sphere `{w : Fin 3 → ℝ | w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1}`. -/
theorem hermitianJointNumericalRange_pauli_fin_two :
    hermitianJointNumericalRange
        ![Matrix.of ![![(1 : ℂ), 0], ![0, -1]],
          Matrix.of ![![(0 : ℂ), 1], ![1, 0]],
          Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]]] =
      {w : Fin 3 → ℝ | w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1} := by
  rw [hermitianJointNumericalRange_fin_two_eq_image_sphere]
  have hid (r : EuclideanSpace ℝ (Fin 3)) :
      (fun i : Fin 3 ↦ (((![Matrix.of ![![(1 : ℂ), 0], ![0, -1]],
          Matrix.of ![![(0 : ℂ), 1], ![1, 0]],
          Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]]] i).trace / 2).re)) +
        hermitianBlochLinear ![Matrix.of ![![(1 : ℂ), 0], ![0, -1]],
          Matrix.of ![![(0 : ℂ), 1], ![1, 0]],
          Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]]] r = r.ofLp := by
    ext i; fin_cases i <;> simp [Matrix.trace, Fin.sum_univ_two]
  ext w; simp only [mem_image, Metric.mem_sphere, dist_zero_right, hid, Set.mem_ofPred_eq]
  refine ⟨fun ⟨r, hr, hwr⟩ ↦ ?_, fun hw ↦ ⟨WithLp.toLp 2 w, ?_, rfl⟩⟩
  · subst hwr
    have hsq := EuclideanSpace.norm_sq_eq r
    rw [hr, one_pow, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  · refine norm_eq_one_of_sq ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simpa [Real.norm_eq_abs, sq_abs] using hw

/-- **Sharpness of `3 ≤ Fintype.card n` in Au-Yeung–Tsing**: the three `2 × 2` Pauli matrices are
Hermitian, yet their real Hermitian joint numerical range in `Fin 3 → ℝ` is not convex. -/
theorem not_convex_hermitianJointNumericalRange_pauli_fin_two :
    let P : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.of ![![(1 : ℂ), 0], ![0, -1]],
        Matrix.of ![![(0 : ℂ), 1], ![1, 0]],
        Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]]]
    (∀ k, (P k).IsHermitian) ∧ ¬ Convex ℝ (hermitianJointNumericalRange P) := by
  intro P; refine ⟨fun k ↦ ?_, fun hconv ↦ ?_⟩
  · fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [P])
  · have hp : (![1, 0, 0] : Fin 3 → ℝ) ∈ hermitianJointNumericalRange P := by
      rw [hermitianJointNumericalRange_pauli_fin_two]; norm_num
    have hq : (![-1, 0, 0] : Fin 3 → ℝ) ∈ hermitianJointNumericalRange P := by
      rw [hermitianJointNumericalRange_pauli_fin_two]; norm_num
    have hmid := hconv hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [hermitianJointNumericalRange_pauli_fin_two] at hmid; simp at hmid

end AuYeungTsingConvexity

end Matrix
