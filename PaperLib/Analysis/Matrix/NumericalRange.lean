module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal

/-!
# Numerical Range, Toeplitz-Hausdorff Convexity, and Accretive-Cayley Theory

For a square real or complex matrix $A \in M_{n \times n}(\mathbb{K})$ (`[RCLike 𝕜]`), this module
develops the quadratic-form geometry of the Euclidean unit sphere: the numerical range
$W(A) = \{\langle x, A x \rangle: \|x\|_2 = 1\}$, numerical radius $w(A) = \sup_{z \in W(A)} |z|$,
accretive and strictly accretive matrices, and the accretive Cayley transform
$\mathcal{C}(A) = (I - A)(I + A)^{-1}$.

## Main declarations

- `Matrix.numericalRange`, `Matrix.numericalRadius`, `Matrix.IsAccretive`,
  `Matrix.IsStrictlyAccretive`, `Matrix.accretiveCayley`: core definitions and unit-sphere APIs.
- `Matrix.isCompact_numericalRange`, `Matrix.numericalRadius_le_l2_opNorm`,
  `Matrix.numericalRange_smul_add_smul_one`, `Matrix.numericalRange_conjTranspose_mul_mul_subset`,
  `Matrix.re_inner_hermitianPart`: compactness, covariance, compression, and Cartesian projection.
- `Matrix.IsHermitian.numericalRadius_eq_l2_opNorm`,
  `Matrix.numericalRadius_eq_l2_opNorm_of_isStarNormal`,
  `Matrix.half_mul_l2_opNorm_le_numericalRadius`,
  `Matrix.numericalRange_single_zero_one_fin_two`: Halmos's sharp equivalence and polarization.
- `Matrix.convex_numericalRange`: Toeplitz-Hausdorff convexity via the Bloch-Hopf map $S^3 \to S^2$.
- `Matrix.isAccretive_tfae`, `Matrix.norm_one_add_sq_sub_norm_one_sub_sq`,
  `Matrix.isAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_le_one`,
  `Matrix.isStrictlyAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_lt_one`,
  `Matrix.accretiveCayley_accretiveCayley`, `Matrix.isStrictlyAccretive_one_fin_two`,
  `Matrix.exists_isStrictlyAccretive_fin_two`,
  `Matrix.exists_isAccretive_and_not_isStrictlyAccretive_fin_two`,
  `Matrix.exists_not_isAccretive_fin_two`: accretive Cayley contraction equivalence, involution,
  and `Fin 2` non-vacuity and non-tautology witnesses.

## Source correspondence

- `Matrix.numericalRange`, `Matrix.numericalRadius`,
  `Matrix.IsAccretive`, `Matrix.IsStrictlyAccretive`, `Matrix.accretiveCayley`.
- `Matrix.isCompact_numericalRange`,
  `Matrix.numericalRange_nonempty_iff`, `Matrix.numericalRadius_nonneg`,
  `Matrix.numericalRadius_le_l2_opNorm`, `Matrix.exists_mem_numericalRange_norm_eq_numericalRadius`,
  `Matrix.numericalRadius_le_iff`, `Matrix.numericalRange_add_subset`,
  `Matrix.numericalRadius_add_le`, `Matrix.numericalRange_smul_add_smul_one`,
  `Matrix.numericalRange_smul`, `Matrix.numericalRadius_smul`,
  `Matrix.numericalRange_conjTranspose`, `Matrix.numericalRadius_conjTranspose`,
  `Matrix.numericalRange_conjTranspose_mul_mul_unitary`,
  `Matrix.numericalRadius_conjTranspose_mul_mul_unitary`,
  `Matrix.numericalRange_conjTranspose_mul_mul_subset`,
  `Matrix.numericalRadius_conjTranspose_mul_mul_le`, `Matrix.numericalRange_submatrix_subset`,
  `Matrix.diag_mem_numericalRange`, `Matrix.norm_diag_le_numericalRadius`,
  `Matrix.mem_numericalRange_of_mulVec_eq_smul`, `Matrix.norm_le_numericalRadius_of_mulVec_eq_smul`,
  `Matrix.re_inner_hermitianPart`, `Matrix.image_re_numericalRange_eq_hermitianPart`.
- `Matrix.IsHermitian.numericalRadius_eq_l2_opNorm`,
  `Matrix.numericalRadius_eq_l2_opNorm_of_isStarNormal`, `Matrix.numericalRadius_eq_zero_iff`,
  `Matrix.forall_inner_toEuclideanLin_eq_zero_iff`,
  `Matrix.forall_mem_numericalRange_im_eq_zero_iff_isHermitian`,
  `Matrix.skewSymmetric_fin_two_ne_zero`, `Matrix.numericalRange_skewSymmetric_fin_two`,
  `Matrix.numericalRadius_skewSymmetric_fin_two`, `Matrix.l2_opNorm_skewSymmetric_fin_two`,
  `Matrix.exists_ne_zero_real_matrix_numericalRange_eq_singleton_zero`,
  `Matrix.half_mul_l2_opNorm_le_numericalRadius`, `Matrix.numericalRange_single_zero_one_fin_two`,
  `Matrix.numericalRadius_single_zero_one_fin_two`, `Matrix.l2_opNorm_single_zero_one_fin_two`.
- `Matrix.convex_numericalRange`.
- `Matrix.isAccretive_iff_forall_mem_numericalRange`,
  `Matrix.isAccretive_iff_posSemidef_add_conjTranspose`, `Matrix.isAccretive_tfae`,
  `Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose`,
  `Matrix.isStrictlyAccretive_iff_sInf_pos`, `Matrix.IsStrictlyAccretive.isUnit`,
  `Matrix.IsStrictlyAccretive.inv`, `Matrix.norm_one_add_sq_sub_norm_one_sub_sq`,
  `Matrix.IsAccretive.norm_le_one_add_toEuclideanLin`, `Matrix.IsAccretive.isUnit_one_add`,
  `Matrix.IsAccretive.l2_opNorm_inv_one_add_le_one`, `Matrix.accretiveCayley_eq_inv_mul`,
  `Matrix.one_sub_mul_inv_one_add`,
  `Matrix.isAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_le_one`,
  `Matrix.isStrictlyAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_lt_one`,
  `Matrix.one_add_accretiveCayley`, `Matrix.isUnit_one_add_accretiveCayley`,
  `Matrix.accretiveCayley_accretiveCayley`.

## References

* Gang Wu, Lu Zhang, Ting-ting Xu, *A framework of the harmonic Arnoldi method for evaluating
  $φ$-functions with applications to exponential integrators*, arXiv:1409.0349 (2014) (source
  licensed under CC BY 3.0).
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise

namespace Matrix

/-! ### Definitions and Basic Bridges -/

section Defs

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by nlinarith [norm_nonneg x]

private lemma inner_toEuclideanLin_eq_dotProduct {m : Type*} [Fintype m] (A : Matrix m n 𝕜)
    (x : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n) :
    ⟪x, A.toEuclideanLin y⟫_𝕜 = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_conjTranspose_self (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ⟪x, Aᴴ.toEuclideanLin x⟫_𝕜 = star ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, RCLike.star_def,
    inner_conj_symm]

private lemma norm_inv_smul_and_re_inner (A : Matrix n n 𝕜) {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) :
    ‖(‖x‖ : 𝕜)⁻¹ • x‖ = 1 ∧ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
      ‖x‖ ^ 2 * RCLike.re ⟪(‖x‖ : 𝕜)⁻¹ • x, A.toEuclideanLin ((‖x‖ : 𝕜)⁻¹ • x)⟫_𝕜 := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace 𝕜 n := (‖x‖ : 𝕜)⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm, inv_mul_cancel₀ hnorm.ne']
  have hx_eq : x = (‖x‖ : 𝕜) • u :=
    (smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr hnorm.ne') x).symm
  refine ⟨hu, ?_⟩
  conv_lhs => rw [hx_eq]
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
    ← RCLike.ofReal_mul, ← sq, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]

private lemma norm_toEuclideanLin_le (A : Matrix n n 𝕜) (y : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := by
  simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
    (toEuclideanCLM (n := n) (𝕜 := 𝕜) A).le_opNorm y

private lemma l2_opNorm_le_of_forall {A : Matrix n n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin y‖ ≤ c * ‖y‖) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hc h

/-- The numerical range (or field of values) `{⟪x, A x⟫_𝕜 | ‖x‖ = 1}` of a square matrix `A`. -/
def numericalRange (A : Matrix n n 𝕜) : Set 𝕜 :=
  {z | ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ ⟪x, A.toEuclideanLin x⟫_𝕜 = z}

/-- Definitional expansion of `Matrix.numericalRange`. -/
theorem numericalRange_def (A : Matrix n n 𝕜) :
    A.numericalRange =
      {z | ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ ⟪x, A.toEuclideanLin x⟫_𝕜 = z} := by rfl

/-- Membership characterization for `Matrix.numericalRange`. -/
@[simp, grind =]
theorem mem_numericalRange_iff {A : Matrix n n 𝕜} {z : 𝕜} :
    z ∈ A.numericalRange ↔
      ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ ⟪x, A.toEuclideanLin x⟫_𝕜 = z := by rfl

/-- Membership in `A.numericalRange` via `star x.ofLp ⬝ᵥ A *ᵥ x.ofLp` on the unit sphere. -/
theorem mem_numericalRange_iff_exists_dotProduct {A : Matrix n n 𝕜} {z : 𝕜} :
    z ∈ A.numericalRange ↔ ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ star x.ofLp ⬝ᵥ A *ᵥ x.ofLp = z := by
  simp only [mem_numericalRange_iff, inner_toEuclideanLin_eq_dotProduct]

/-- On an empty index type `n`, the numerical range of any matrix is empty. -/
@[simp]
theorem numericalRange_eq_empty_of_isEmpty [IsEmpty n] (A : Matrix n n 𝕜) :
    A.numericalRange = ∅ := by
  ext z; simp only [mem_numericalRange_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx; simp [Subsingleton.elim x 0] at hx

/-- The numerical radius `sSup (norm '' A.numericalRange)` of a square matrix `A`. -/
def numericalRadius (A : Matrix n n 𝕜) : ℝ := sSup (norm '' A.numericalRange)

/-- Definitional expansion of `Matrix.numericalRadius`. -/
theorem numericalRadius_def (A : Matrix n n 𝕜) :
    A.numericalRadius = sSup (norm '' A.numericalRange) := by rfl

/-- On an empty index type `n`, the numerical radius of any matrix is `0`. -/
@[simp]
theorem numericalRadius_of_isEmpty [IsEmpty n] (A : Matrix n n 𝕜) : A.numericalRadius = 0 := by
  simp [numericalRadius]

/-- A square matrix `A` is accretive if `0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜` for all `x`. -/
def IsAccretive (A : Matrix n n 𝕜) : Prop :=
  ∀ x : EuclideanSpace 𝕜 n, 0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜

/-- Definitional expansion of `Matrix.IsAccretive`. -/
theorem isAccretive_def (A : Matrix n n 𝕜) :
    A.IsAccretive = ∀ x : EuclideanSpace 𝕜 n, 0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by rfl

/-- Characterization of `Matrix.IsAccretive` via real parts of quadratic forms on
`EuclideanSpace 𝕜 n`. -/
@[simp, grind =]
theorem isAccretive_iff {A : Matrix n n 𝕜} :
    A.IsAccretive ↔ ∀ x : EuclideanSpace 𝕜 n, 0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by rfl

/-- Characterization of `Matrix.IsAccretive` in terms of `star v ⬝ᵥ A *ᵥ v` on `n → 𝕜`. -/
theorem isAccretive_iff_dotProduct {A : Matrix n n 𝕜} :
    A.IsAccretive ↔ ∀ v : n → 𝕜, 0 ≤ RCLike.re (star v ⬝ᵥ A *ᵥ v) := by
  simp only [isAccretive_iff, inner_toEuclideanLin_eq_dotProduct]
  exact ⟨fun h v ↦ h (WithLp.toLp 2 v), fun h x ↦ h x.ofLp⟩

/-- A square matrix `A` is strictly accretive if `0 < RCLike.re ⟪x, A x⟫_𝕜` for all `x ≠ 0`. -/
def IsStrictlyAccretive (A : Matrix n n 𝕜) : Prop :=
  ∀ x : EuclideanSpace 𝕜 n, x ≠ 0 → 0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜

/-- Definitional expansion of `Matrix.IsStrictlyAccretive`. -/
theorem isStrictlyAccretive_def (A : Matrix n n 𝕜) :
    A.IsStrictlyAccretive =
      ∀ x : EuclideanSpace 𝕜 n, x ≠ 0 → 0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by rfl

/-- Characterization of `Matrix.IsStrictlyAccretive` via strict positivity of real parts of
quadratic forms on nonzero vectors in `EuclideanSpace 𝕜 n`. -/
@[simp, grind =]
theorem isStrictlyAccretive_iff {A : Matrix n n 𝕜} :
    A.IsStrictlyAccretive ↔
      ∀ x : EuclideanSpace 𝕜 n, x ≠ 0 → 0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by rfl

/-- Every strictly accretive matrix is accretive. -/
theorem IsStrictlyAccretive.isAccretive {A : Matrix n n 𝕜} (hA : A.IsStrictlyAccretive) :
    A.IsAccretive := fun x ↦ if hx : x = 0 then by simp [hx] else (hA x hx).le

/-- Characterization of `Matrix.IsStrictlyAccretive` via `star v ⬝ᵥ A *ᵥ v` on nonzero `v`. -/
theorem isStrictlyAccretive_iff_dotProduct {A : Matrix n n 𝕜} :
    A.IsStrictlyAccretive ↔ ∀ v : n → 𝕜, v ≠ 0 → 0 < RCLike.re (star v ⬝ᵥ A *ᵥ v) := by
  simp only [isStrictlyAccretive_iff, inner_toEuclideanLin_eq_dotProduct]
  exact ⟨fun h v hv ↦ h (WithLp.toLp 2 v) fun h0 ↦ hv (congrArg WithLp.ofLp h0),
    fun h x hx ↦ h x.ofLp fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)⟩

end Defs

section AccretiveCayleyDef

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The accretive Cayley transform `(1 - A) * (1 + A)⁻¹` of a square matrix `A`. -/
def accretiveCayley (A : Matrix n n R) : Matrix n n R := (1 - A) * (1 + A)⁻¹

/-- Definitional expansion of `Matrix.accretiveCayley`. -/
theorem accretiveCayley_def (A : Matrix n n R) : A.accretiveCayley = (1 - A) * (1 + A)⁻¹ := by rfl

/-- The accretive Cayley transform of the zero matrix is the identity matrix. -/
@[simp]
theorem accretiveCayley_zero : (0 : Matrix n n R).accretiveCayley = 1 := by simp [accretiveCayley]

/-- The factors `1 - A` and `(1 + A)⁻¹` of the accretive Cayley transform commute. -/
theorem one_sub_mul_inv_one_add (A : Matrix n n R) :
    (1 - A) * (1 + A)⁻¹ = (1 + A)⁻¹ * (1 - A) := by
  have hcomm : Commute (1 + A) (1 - A) :=
    ((Commute.one_left _).add_left (Commute.one_right _)).sub_right
      ((Commute.one_left _).add_left (Commute.refl A))
  by_cases hU : IsUnit (1 + A).det
  · calc (1 - A) * (1 + A)⁻¹ = (1 + A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hU, Matrix.one_mul]
      _ = (1 + A)⁻¹ * (1 - A) := by
          rw [hcomm.eq, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.mul_one]
  · rw [nonsing_inv_apply_not_isUnit _ hU, Matrix.mul_zero, Matrix.zero_mul]

/-- The two factors of `Matrix.accretiveCayley` may be taken in either order. -/
theorem accretiveCayley_eq_inv_mul (A : Matrix n n R) : A.accretiveCayley = (1 + A)⁻¹ * (1 - A) :=
  one_sub_mul_inv_one_add A

end AccretiveCayleyDef

/-! ### Basic Properties: Compactness, Covariance, Compression, and Spectral Inclusion -/

section BasicProperties

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `A.numericalRange` is the image of the Euclidean unit sphere under `x ↦ ⟪x, A x⟫_𝕜`. -/
theorem numericalRange_eq_image_sphere (A : Matrix n n 𝕜) :
    A.numericalRange =
      (fun x : EuclideanSpace 𝕜 n ↦ ⟪x, A.toEuclideanLin x⟫_𝕜) '' Metric.sphere 0 1 := by
  ext z; simp [mem_numericalRange_iff]

/-- The numerical range of a finite-dimensional square matrix over `ℝ` or `ℂ` is compact. -/
theorem isCompact_numericalRange (A : Matrix n n 𝕜) : IsCompact A.numericalRange := by
  rw [A.numericalRange_eq_image_sphere]
  refine (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).image ?_
  simpa only [toEuclideanCLM_apply, id_eq] using
    continuous_id.inner (toEuclideanCLM (n := n) (𝕜 := 𝕜) A).continuous

/-- `A.numericalRange` is nonempty if and only if the index type `n` is nonempty. -/
@[simp]
theorem numericalRange_nonempty_iff {A : Matrix n n 𝕜} :
    A.numericalRange.Nonempty ↔ Nonempty n := by
  refine ⟨fun ⟨_, x, hx, _⟩ ↦ ?_, fun ⟨i⟩ ↦ ⟨_, EuclideanSpace.single i 1, by simp, rfl⟩⟩
  by_contra hn; have : IsEmpty n := not_nonempty_iff.mp hn; simp [Subsingleton.elim x 0] at hx

/-- Every element of `A.numericalRange` has norm bounded by the Euclidean spectral norm `‖A‖`. -/
theorem norm_le_l2_opNorm_of_mem_numericalRange {A : Matrix n n 𝕜} {z : 𝕜}
    (hz : z ∈ A.numericalRange) : ‖z‖ ≤ ‖A‖ := by
  rcases hz with ⟨x, hx, rfl⟩
  exact (norm_inner_le_norm _ _).trans
    (by simpa [hx] using norm_toEuclideanLin_le A x)

/-- Every element of `A.numericalRange` has norm at most `A.numericalRadius`. -/
theorem norm_le_numericalRadius_of_mem {A : Matrix n n 𝕜} {z : 𝕜} (hz : z ∈ A.numericalRange) :
    ‖z‖ ≤ A.numericalRadius :=
  le_csSup (A.isCompact_numericalRange.image continuous_norm).isBounded.bddAbove
    (mem_image_of_mem norm hz)

/-- The numerical radius of a square matrix is nonnegative. -/
theorem numericalRadius_nonneg (A : Matrix n n 𝕜) : 0 ≤ A.numericalRadius := by
  by_cases hn : Nonempty n
  · obtain ⟨z, hz⟩ := numericalRange_nonempty_iff (A := A).mpr hn
    exact (norm_nonneg z).trans (norm_le_numericalRadius_of_mem hz)
  · have : IsEmpty n := not_nonempty_iff.mp hn; simp

/-- For `0 ≤ r`, `A.numericalRadius ≤ r` iff `‖z‖ ≤ r` for all `z ∈ A.numericalRange`. -/
theorem numericalRadius_le_iff {A : Matrix n n 𝕜} {r : ℝ} (hr : 0 ≤ r) :
    A.numericalRadius ≤ r ↔ ∀ z ∈ A.numericalRange, ‖z‖ ≤ r := by
  refine ⟨fun h z hz ↦ (norm_le_numericalRadius_of_mem hz).trans h, fun h ↦ ?_⟩
  by_cases hn : Nonempty n
  · exact csSup_le ((numericalRange_nonempty_iff (A := A).mpr hn).image norm)
      (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)
  · have : IsEmpty n := not_nonempty_iff.mp hn; simpa using hr

/-- The numerical radius of the zero matrix is `0`. -/
@[simp]
theorem numericalRadius_zero : (0 : Matrix n n 𝕜).numericalRadius = 0 :=
  le_antisymm ((numericalRadius_le_iff le_rfl).mpr fun _ ⟨_, _, hz⟩ ↦ by simp [← hz])
    (numericalRadius_nonneg 0)

/-- The numerical radius is bounded above by the Euclidean spectral operator norm `‖A‖`. -/
theorem numericalRadius_le_l2_opNorm (A : Matrix n n 𝕜) : A.numericalRadius ≤ ‖A‖ :=
  (numericalRadius_le_iff (norm_nonneg A)).mpr fun _ ↦ norm_le_l2_opNorm_of_mem_numericalRange

/-- On a nonempty index type, some element of `A.numericalRange` attains `A.numericalRadius`. -/
theorem exists_mem_numericalRange_norm_eq_numericalRadius [Nonempty n] (A : Matrix n n 𝕜) :
    ∃ z ∈ A.numericalRange, ‖z‖ = A.numericalRadius := by
  simpa [numericalRadius] using (A.isCompact_numericalRange.image continuous_norm).sSup_mem
    ((numericalRange_nonempty_iff (A := A).mpr inferInstance).image norm)

/-- Minkowski subadditivity of the numerical range: `W(A + B) ⊆ W(A) + W(B)`. -/
theorem numericalRange_add_subset (A B : Matrix n n 𝕜) :
    (A + B).numericalRange ⊆ A.numericalRange + B.numericalRange := by
  rintro _ ⟨x, hx, rfl⟩; rw [map_add, LinearMap.add_apply, inner_add_right]
  exact Set.add_mem_add ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

/-- Triangle inequality for the numerical radius: `w(A + B) ≤ w(A) + w(B)`. -/
theorem numericalRadius_add_le (A B : Matrix n n 𝕜) :
    (A + B).numericalRadius ≤ A.numericalRadius + B.numericalRadius := by
  refine (numericalRadius_le_iff (add_nonneg A.numericalRadius_nonneg
    B.numericalRadius_nonneg)).mpr fun z hz ↦ ?_
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Set.mem_add.mp (numericalRange_add_subset A B hz)
  exact (norm_add_le z₁ z₂).trans
    (add_le_add (norm_le_numericalRadius_of_mem hz₁) (norm_le_numericalRadius_of_mem hz₂))

/-- Affine covariance of the numerical range: `W(α • A + β • 1) = (fun z ↦ α * z + β) '' W(A)`. -/
theorem numericalRange_smul_add_smul_one (α β : 𝕜) (A : Matrix n n 𝕜) :
    (α • A + β • (1 : Matrix n n 𝕜)).numericalRange = (fun z ↦ α * z + β) '' A.numericalRange := by
  have hunit (x : EuclideanSpace 𝕜 n) (hx : ‖x‖ = 1) :
      ⟪x, (α • A + β • (1 : Matrix n n 𝕜)).toEuclideanLin x⟫_𝕜 =
        α * ⟪x, A.toEuclideanLin x⟫_𝕜 + β := by
    have hxx : ⟪x, x⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
    rw [map_add, map_smul, map_smul, toEuclideanLin, toLpLin_one, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
      inner_smul_right, inner_smul_right, hxx, mul_one]
  ext w
  exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (hunit x hx).symm.trans hw⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨x, hx, (hunit x hx).trans hw⟩⟩

/-- Scalar covariance of the numerical range: `W(α • A) = (α * ·) '' W(A)`. -/
theorem numericalRange_smul (α : 𝕜) (A : Matrix n n 𝕜) :
    (α • A).numericalRange = (α * ·) '' A.numericalRange := by
  simpa using numericalRange_smul_add_smul_one α 0 A

/-- Absolute homogeneity of the numerical radius: `w(α • A) = ‖α‖ * w(A)`. -/
theorem numericalRadius_smul (α : 𝕜) (A : Matrix n n 𝕜) :
    (α • A).numericalRadius = ‖α‖ * A.numericalRadius := by
  have hle (c : 𝕜) (M : Matrix n n 𝕜) : (c • M).numericalRadius ≤ ‖c‖ * M.numericalRadius :=
    (numericalRadius_le_iff (mul_nonneg (norm_nonneg c) M.numericalRadius_nonneg)).mpr
      fun _ ⟨x, hx, hw⟩ ↦ by
        rw [← hw, map_smul, LinearMap.smul_apply, inner_smul_right, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_numericalRadius_of_mem ⟨x, hx, rfl⟩)
          (norm_nonneg c)
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · refine le_antisymm (hle α A) ((le_inv_mul_iff₀ (norm_pos_iff.mpr hα)).mp ?_)
    simpa [inv_smul_smul₀ hα] using hle α⁻¹ (α • A)

/-- Taking the conjugate transpose conjugates the numerical range: `W(Aᴴ) = star '' W(A)`. -/
theorem numericalRange_conjTranspose (A : Matrix n n 𝕜) :
    Aᴴ.numericalRange = star '' A.numericalRange := by
  ext w
  exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (inner_conjTranspose_self A x).symm.trans hw⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨x, hx, (inner_conjTranspose_self A x).trans hw⟩⟩

/-- The numerical radius is invariant under conjugate transposition. -/
@[simp]
theorem numericalRadius_conjTranspose (A : Matrix n n 𝕜) :
    Aᴴ.numericalRadius = A.numericalRadius := by
  rw [numericalRadius_def, numericalRange_conjTranspose, Set.image_image]
  simp [numericalRadius_def]

/-- Isometric compression shrinks the numerical range: `Vᴴ * V = 1 → W(Vᴴ * A * V) ⊆ W(A)`. -/
theorem numericalRange_conjTranspose_mul_mul_subset {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1)
    (A : Matrix n n 𝕜) : (Vᴴ * A * V).numericalRange ⊆ A.numericalRange := by
  rintro z ⟨y, hy, rfl⟩
  refine ⟨V.toEuclideanLin y, ?_, V.inner_toEuclideanLin_toEuclideanLin A y⟩
  have hnorm : ⟪V.toEuclideanLin y, V.toEuclideanLin y⟫_𝕜 = ⟪y, y⟫_𝕜 := by
    simpa [hV] using V.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) y
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one,
    one_pow] at hnorm
  exact norm_eq_one_of_sq (by exact_mod_cast hnorm)

/-- Isometric compression does not increase the numerical radius (`Vᴴ * V = 1`). -/
theorem numericalRadius_conjTranspose_mul_mul_le {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1)
    (A : Matrix n n 𝕜) : (Vᴴ * A * V).numericalRadius ≤ A.numericalRadius :=
  (numericalRadius_le_iff A.numericalRadius_nonneg).mpr fun _ hz ↦
    norm_le_numericalRadius_of_mem (numericalRange_conjTranspose_mul_mul_subset hV A hz)

/-- Unitary similarity preserves the numerical range: `W(Uᴴ * A * U) = W(A)`. -/
theorem numericalRange_conjTranspose_mul_mul_unitary {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    (Uᴴ * A * U).numericalRange = A.numericalRange := by
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  refine Subset.antisymm (numericalRange_conjTranspose_mul_mul_subset h1 A) ?_
  have hrev := numericalRange_conjTranspose_mul_mul_subset (V := Uᴴ) (by simpa using h2)
    (Uᴴ * A * U)
  have hid : (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = A := by
    calc (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by
          simp [conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = A := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  rwa [hid] at hrev

/-- Unitary similarity preserves the numerical radius: `w(Uᴴ * A * U) = w(A)`. -/
theorem numericalRadius_conjTranspose_mul_mul_unitary {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    (Uᴴ * A * U).numericalRadius = A.numericalRadius := by
  rw [numericalRadius_def, numericalRange_conjTranspose_mul_mul_unitary hU A, ← numericalRadius_def]

/-- Principal submatrix inclusion: `W(A.submatrix f f) ⊆ W(A)` for any embedding `f : m ↪ n`. -/
theorem numericalRange_submatrix_subset (A : Matrix n n 𝕜) (f : m ↪ n) :
    (A.submatrix f f).numericalRange ⊆ A.numericalRange := by
  rintro z ⟨y, hy, rfl⟩
  refine ⟨LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f y,
    by rw [(LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f).norm_map, hy], ?_⟩
  simpa only [RCLike.star_def, inner_conj_symm] using
    congrArg star (A.inner_toEuclideanLin_piLpExtendByZero f y)

/-- Every diagonal entry `A i i` belongs to `A.numericalRange`. -/
theorem diag_mem_numericalRange (A : Matrix n n 𝕜) (i : n) : A i i ∈ A.numericalRange := by
  refine ⟨EuclideanSpace.single i 1, by simp, ?_⟩
  rw [inner_toEuclideanLin_eq_dotProduct]
  simp [EuclideanSpace.single, PiLp.ofLp_single, mulVec_single]

/-- Every diagonal entry `A i i` has norm at most `A.numericalRadius`. -/
theorem norm_diag_le_numericalRadius (A : Matrix n n 𝕜) (i : n) : ‖A i i‖ ≤ A.numericalRadius :=
  norm_le_numericalRadius_of_mem (A.diag_mem_numericalRange i)

/-- Spectral inclusion: every eigenvalue `μ` of `A` (`A *ᵥ v = μ • v`, `v ≠ 0`) lies in `W(A)`. -/
theorem mem_numericalRange_of_mulVec_eq_smul {A : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜}
    (hAv : A *ᵥ v = μ • v) (hv : v ≠ 0) : μ ∈ A.numericalRange := by
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  have hu : ‖(‖x‖ : 𝕜)⁻¹ • x‖ = 1 :=
    (norm_inv_smul_and_re_inner A fun h ↦ hv (congrArg WithLp.ofLp h)).1
  have hAx : A.toEuclideanLin x = μ • x := WithLp.ofLp_injective 2 (by simpa [x] using hAv)
  let u : EuclideanSpace 𝕜 n := (‖x‖ : 𝕜)⁻¹ • x
  have huu : ⟪u, u⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  exact ⟨u, hu, by simp only [u, map_smul, hAx, smul_comm (‖x‖ : 𝕜)⁻¹ μ x, inner_smul_right,
    huu, mul_one]⟩

/-- Every eigenvalue `μ` of `A` satisfies `‖μ‖ ≤ A.numericalRadius`. -/
theorem norm_le_numericalRadius_of_mulVec_eq_smul {A : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜}
    (hAv : A *ᵥ v = μ • v) (hv : v ≠ 0) : ‖μ‖ ≤ A.numericalRadius :=
  norm_le_numericalRadius_of_mem (mem_numericalRange_of_mulVec_eq_smul hAv hv)

/-- Cartesian real-part identity: `RCLike.re ⟪x, A x⟫_𝕜` agrees with `(1 / 2 : 𝕜) • (A + Aᴴ)`. -/
theorem re_inner_hermitianPart (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
      RCLike.re ⟪x, ((1 / 2 : 𝕜) • (A + Aᴴ)).toEuclideanLin x⟫_𝕜 := by
  have htwo : (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by push_cast; rfl
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, inner_conjTranspose_self, RCLike.star_def, htwo,
    ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, map_add RCLike.re, RCLike.conj_re]
  ring

/-- The real projection of `A.numericalRange` equals that of `(1 / 2 : 𝕜) • (A + Aᴴ)`. -/
theorem image_re_numericalRange_eq_hermitianPart (A : Matrix n n 𝕜) :
    RCLike.re '' A.numericalRange = RCLike.re '' ((1 / 2 : 𝕜) • (A + Aᴴ)).numericalRange := by
  ext r
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (A.re_inner_hermitianPart x).symm.trans hr⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (A.re_inner_hermitianPart x).trans hr⟩⟩

end BasicProperties

/-! ### Complex Polarization Rigidity and Halmos's Sharp Numerical Radius Equivalence -/

section HalmosHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a diagonal matrix, the numerical radius equals the Euclidean spectral norm. -/
theorem numericalRadius_diagonal (d : n → 𝕜) : (diagonal d).numericalRadius = ‖diagonal d‖ := by
  refine le_antisymm (numericalRadius_le_l2_opNorm _) ?_
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (diagonal d).numericalRadius_nonneg).mpr fun i ↦ by
    simpa using (diagonal d).norm_diag_le_numericalRadius i

/-- For a Hermitian matrix over `ℝ` or `ℂ`, `A.numericalRadius = ‖A‖`. -/
theorem IsHermitian.numericalRadius_eq_l2_opNorm {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.numericalRadius = ‖A‖ := by
  refine le_antisymm A.numericalRadius_le_l2_opNorm ?_
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg A.numericalRadius_nonneg).mpr fun i ↦ ?_
  have hv_norm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_ne : (hA.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    simp [WithLp.ofLp_injective 2 h0] at hv_norm
  have heig : A *ᵥ (hA.eigenvectorBasis i).ofLp =
      (hA.eigenvalues i : 𝕜) • (hA.eigenvectorBasis i).ofLp := by
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]; exact hA.mulVec_eigenvectorBasis i
  simpa using norm_le_numericalRadius_of_mulVec_eq_smul heig hv_ne

end HalmosHermitian

section HalmosComplex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over `ℂ`, every normal matrix `A` (`[IsStarNormal A]`) satisfies `A.numericalRadius = ‖A‖`. -/
theorem numericalRadius_eq_l2_opNorm_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A] :
    A.numericalRadius = ‖A‖ := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  rw [star_eq_conjTranspose] at hd
  have hnorm : ‖Uᴴ * A * U‖ = ‖A‖ := by
    let u : unitary (Matrix n n ℂ) := ⟨U, hU⟩
    change ‖(star u : Matrix n n ℂ) * A * (u : Matrix n n ℂ)‖ = ‖A‖
    rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
  rw [← numericalRadius_conjTranspose_mul_mul_unitary hU A, ← hnorm, hd, numericalRadius_diagonal]

private lemma inner_hermitian_imag_parts_complex (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, ((1 / 2 : ℂ) • (A + Aᴴ)).toEuclideanLin x⟫_ℂ = ((⟪x, A.toEuclideanLin x⟫_ℂ).re : ℂ) ∧
      ⟪x, ((-Complex.I / 2) • (A - Aᴴ)).toEuclideanLin x⟫_ℂ =
        ((⟪x, A.toEuclideanLin x⟫_ℂ).im : ℂ) := by
  have hadj := inner_conjTranspose_self A x
  set z : ℂ := ⟪x, A.toEuclideanLin x⟫_ℂ
  constructor
  · rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
      inner_add_right, hadj]; apply Complex.ext <;> simp <;> ring
  · rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right,
      inner_sub_right, hadj]; apply Complex.ext <;> simp <;> ring

/-- Halmos's sharp lower bound: for every complex square matrix `A`, `(1 / 2) * ‖A‖ ≤ w(A)`. -/
theorem half_mul_l2_opNorm_le_numericalRadius (A : Matrix n n ℂ) :
    (1 / 2 : ℝ) * ‖A‖ ≤ A.numericalRadius := by
  let H : Matrix n n ℂ := (1 / 2 : ℂ) • (A + Aᴴ)
  let K : Matrix n n ℂ := (-Complex.I / 2) • (A - Aᴴ)
  have hH : H.IsHermitian := by ext i j; apply Complex.ext <;> simp [H] <;> ring
  have hK : K.IsHermitian := by ext i j; apply Complex.ext <;> simp [K] <;> ring
  have hdecomp : A = H + Complex.I • K := by ext i j; apply Complex.ext <;> simp [H, K] <;> ring
  have hHw : H.numericalRadius ≤ A.numericalRadius :=
    (numericalRadius_le_iff A.numericalRadius_nonneg).mpr fun _ ⟨x, hx, hw⟩ ↦ by
      rw [← hw, (inner_hermitian_imag_parts_complex A x).1, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_le_numericalRadius_of_mem ⟨x, hx, rfl⟩)
  have hKw : K.numericalRadius ≤ A.numericalRadius :=
    (numericalRadius_le_iff A.numericalRadius_nonneg).mpr fun _ ⟨x, hx, hw⟩ ↦ by
      rw [← hw, (inner_hermitian_imag_parts_complex A x).2, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans (norm_le_numericalRadius_of_mem ⟨x, hx, rfl⟩)
  have hIK : ‖Complex.I • K‖ = ‖K‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hle : ‖A‖ ≤ ‖H‖ + ‖K‖ :=
    (congrArg norm hdecomp).trans_le ((norm_add_le H _).trans_eq (by rw [hIK]))
  rw [← hH.numericalRadius_eq_l2_opNorm, ← hK.numericalRadius_eq_l2_opNorm] at hle
  linarith

/-- Complex polarization rigidity for the numerical radius: `A.numericalRadius = 0 ↔ A = 0`. -/
@[simp]
theorem numericalRadius_eq_zero_iff {A : Matrix n n ℂ} : A.numericalRadius = 0 ↔ A = 0 :=
  ⟨fun h ↦ norm_le_zero_iff.mp (by linarith [half_mul_l2_opNorm_le_numericalRadius A]),
    fun h ↦ by simp [h]⟩

/-- Complex polarization vanishing criterion: `(∀ x, ⟪x, A x⟫_ℂ = 0) ↔ A = 0`. -/
theorem forall_inner_toEuclideanLin_eq_zero_iff {A : Matrix n n ℂ} :
    (∀ x : EuclideanSpace ℂ n, ⟪x, A.toEuclideanLin x⟫_ℂ = 0) ↔ A = 0 := by
  refine ⟨fun h ↦ numericalRadius_eq_zero_iff.mp ?_, fun h x ↦ by simp [h]⟩
  refine le_antisymm ((numericalRadius_le_iff le_rfl).mpr ?_) A.numericalRadius_nonneg
  rintro _ ⟨x, _, rfl⟩; simp [h x]

/-- Over `ℂ`, every point of `A.numericalRange` has zero imaginary part iff `A` is Hermitian. -/
theorem forall_mem_numericalRange_im_eq_zero_iff_isHermitian {A : Matrix n n ℂ} :
    (∀ z ∈ A.numericalRange, z.im = 0) ↔ A.IsHermitian := by
  refine ⟨fun him ↦ ?_, fun hA _ ⟨x, _, hz⟩ ↦ ?_⟩
  · let K : Matrix n n ℂ := (-Complex.I / 2) • (A - Aᴴ)
    have hK0 : K.numericalRadius = 0 := by
      refine le_antisymm ((numericalRadius_le_iff le_rfl).mpr ?_) K.numericalRadius_nonneg
      rintro _ ⟨x, hx, rfl⟩
      rw [(inner_hermitian_imag_parts_complex A x).2, him _ ⟨x, hx, rfl⟩]; simp
    have hc : (-Complex.I / 2 : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp (numericalRadius_eq_zero_iff.mp hK0)).resolve_left
      hc)).symm
  · subst hz; have hadj := inner_conjTranspose_self A x
    rw [hA.eq, Complex.star_def] at hadj; exact Complex.conj_eq_iff_im.mp hadj.symm

/-- The real `2 × 2` skew-symmetric matrix `Matrix.of ![![0, -1], ![1, 0]]` is nonzero. -/
theorem skewSymmetric_fin_two_ne_zero : Matrix.of ![![0, -1], ![1, (0 : ℝ)]] ≠ 0 := fun h ↦ by
  have h10 := congrFun (congrFun h 1) 0; norm_num at h10

/-- Over `ℝ`, the nonzero skew-symmetric `Matrix.of ![![0, -1], ![1, 0]]` has `W(J) = {0}`. -/
theorem numericalRange_skewSymmetric_fin_two :
    (Matrix.of ![![0, -1], ![1, (0 : ℝ)]]).numericalRange = {0} := by
  ext z; simp only [mem_numericalRange_iff_exists_dotProduct, mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ⟨EuclideanSpace.single 0 1, by simp, ?_⟩⟩
  · rintro ⟨x, _, rfl⟩
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, of_apply,
      cons_val_zero, cons_val_one]; ring
  · subst hz; simp [dotProduct, mulVec, Fin.sum_univ_two, EuclideanSpace.single]

/-- Over `ℝ`, `Matrix.of ![![0, -1], ![1, 0]]` has numerical radius `0`. -/
theorem numericalRadius_skewSymmetric_fin_two :
    (Matrix.of ![![0, -1], ![1, (0 : ℝ)]]).numericalRadius = 0 := by
  rw [numericalRadius_def, numericalRange_skewSymmetric_fin_two]; simp

/-- Over `ℝ`, `Matrix.of ![![0, -1], ![1, 0]]` is orthogonal and has Euclidean spectral norm `1`. -/
theorem l2_opNorm_skewSymmetric_fin_two : ‖Matrix.of ![![0, -1], ![1, (0 : ℝ)]]‖ = 1 := by
  have hJ : Matrix.of ![![0, -1], ![1, (0 : ℝ)]] ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  exact CStarRing.norm_of_mem_unitary hJ

/-- Over `ℝ`, there exists a nonzero `2 × 2` matrix with `W(J) = {0}`, `w(J) = 0`, and `‖J‖ = 1`. -/
theorem exists_ne_zero_real_matrix_numericalRange_eq_singleton_zero :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      J ≠ 0 ∧ J.numericalRange = {0} ∧ J.numericalRadius = 0 ∧ ‖J‖ = 1 :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], skewSymmetric_fin_two_ne_zero,
    numericalRange_skewSymmetric_fin_two, numericalRadius_skewSymmetric_fin_two,
    l2_opNorm_skewSymmetric_fin_two⟩

/-- Sharpness of Halmos's constant `1 / 2`: `Matrix.single 0 1 1` on `Fin 2` has numerical range
equal to `Metric.closedBall 0 (1 / 2)`. -/
theorem numericalRange_single_zero_one_fin_two :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).numericalRange =
      Metric.closedBall 0 (1 / 2) := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hquad (x : EuclideanSpace ℂ (Fin 2)) :
      star x.ofLp ⬝ᵥ N *ᵥ x.ofLp = star (x 0) * x 1 := by
    simp [N, dotProduct, mulVec, Fin.sum_univ_two]
  ext z; rw [mem_numericalRange_iff_exists_dotProduct, Metric.mem_closedBall, dist_zero_right]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_sq := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_two] at hx_sq; rw [hquad, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
  · have hr_sq : 0 ≤ 1 / 4 - ‖z‖ ^ 2 := by nlinarith [hz, norm_nonneg z]
    set s : ℝ := Real.sqrt (1 / 4 - ‖z‖ ^ 2)
    set p : ℝ := 1 / 2 + s
    have hp_pos : 0 < p := by positivity
    have hsp_ne : (Real.sqrt p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp_pos).ne'
    refine ⟨!₂[(Real.sqrt p : ℂ), z / (Real.sqrt p : ℂ)], norm_eq_one_of_sq ?_, ?_⟩
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(Real.sqrt p : ℂ)‖ ^ 2 + ‖z / (Real.sqrt p : ℂ)‖ ^ 2 = 1
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
        Real.sq_sqrt hp_pos.le]
      have hp_eq : p ^ 2 + ‖z‖ ^ 2 = p := by dsimp only [p]; nlinarith [Real.sq_sqrt hr_sq]
      field_simp [hp_pos.ne']; linarith
    · rw [hquad]; change star (Real.sqrt p : ℂ) * (z / (Real.sqrt p : ℂ)) = z
      rw [Complex.star_def, Complex.conj_ofReal]; exact mul_div_cancel₀ z hsp_ne

/-- The `2 × 2` complex nilpotent shift `Matrix.single 0 1 1` has numerical radius `1 / 2`. -/
theorem numericalRadius_single_zero_one_fin_two :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).numericalRadius = 1 / 2 := by
  refine le_antisymm ((numericalRadius_le_iff (by norm_num)).mpr fun z hz ↦ ?_) ?_
  · rwa [numericalRange_single_zero_one_fin_two, Metric.mem_closedBall, dist_zero_right] at hz
  · have hmem : ((1 / 2 : ℝ) : ℂ) ∈
        (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).numericalRange := by
      rw [numericalRange_single_zero_one_fin_two, Metric.mem_closedBall, dist_zero_right]; norm_num
    simpa using norm_le_numericalRadius_of_mem hmem

/-- The `2 × 2` complex nilpotent shift `Matrix.single 0 1 1` has Euclidean spectral norm `1`. -/
theorem l2_opNorm_single_zero_one_fin_two :
    ‖Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)‖ = 1 := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  refine le_antisymm (l2_opNorm_le_of_forall zero_le_one fun x ↦ ?_)
    (by simp)
  have hNx : N.toEuclideanLin x = !₂[x 1, 0] := by
    ext i; fin_cases i <;> simp [N, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  rw [hNx, one_mul]
  have hsq : ‖(!₂[x 1, 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖x 1‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2; simp [sq_nonneg ‖x 0‖]
  nlinarith [norm_nonneg (!₂[x 1, 0] : EuclideanSpace ℂ (Fin 2)), norm_nonneg x]

end HalmosComplex

/-! ### Toeplitz-Hausdorff Convexity Theorem -/

section ToeplitzHausdorff

private lemma complex_re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private def blochMap (u : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[‖u 0‖ ^ 2 - ‖u 1‖ ^ 2, 2 * (star (u 0) * u 1).re, 2 * (star (u 0) * u 1).im]

private lemma norm_sq_blochMap (u : EuclideanSpace ℂ (Fin 2)) : ‖blochMap u‖ ^ 2 = ‖u‖ ^ 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hu : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hw : (star (u 0) * u 1).re ^ 2 + (star (u 0) * u 1).im ^ 2 = ‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 := by
    rw [complex_re_sq_add_im_sq, norm_mul, norm_star, mul_pow]
  change ‖‖u 0‖ ^ 2 - ‖u 1‖ ^ 2‖ ^ 2 + ‖2 * (star (u 0) * u 1).re‖ ^ 2 +
      ‖2 * (star (u 0) * u 1).im‖ ^ 2 = ‖u‖ ^ 4
  simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hu, hw]

private lemma blochMap_surjective_sphere {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ = 1) :
    ∃ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ blochMap u = r := by
  have hr_sq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq r
    rw [hr, one_pow, Fin.sum_univ_three] at h; simp only [Real.norm_eq_abs, sq_abs] at h; linarith
  by_cases h0 : r 0 = -1
  · have hr1 : r 1 = 0 := by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
    have hr2 : r 2 = 0 := by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
    refine ⟨!₂[0, 1], norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp),
      ?_⟩
    ext i; fin_cases i
    · change ‖(0 : ℂ)‖ ^ 2 - ‖(1 : ℂ)‖ ^ 2 = r 0; simp [h0]
    · change 2 * (star (0 : ℂ) * 1).re = r 1; simp [hr1]
    · change 2 * (star (0 : ℂ) * 1).im = r 2; simp [hr2]
  · have hpos : 0 < 1 + r 0 := lt_of_le_of_ne
      (by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2), sq_nonneg (r 0 + 1)])
      (fun h ↦ h0 (by linarith))
    set d : ℝ := Real.sqrt (2 * (1 + r 0))
    have hd_ne : d ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd_sq : d ^ 2 = 2 * (1 + r 0) := Real.sq_sqrt (by positivity)
    let u0 : ℂ := ((d / 2 : ℝ) : ℂ)
    let u1 : ℂ := ⟨r 1 / d, r 2 / d⟩
    have hu0_sq : ‖u0‖ ^ 2 = (1 + r 0) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hd_sq]; ring
    have hu1_sq : ‖u1‖ ^ 2 = (1 - r 0) / 2 := by
      rw [← complex_re_sq_add_im_sq u1, div_pow, div_pow, ← add_div, hd_sq]
      have h12 : r 1 ^ 2 + r 2 ^ 2 = (1 - r 0) * (1 + r 0) := by linarith [hr_sq]
      rw [h12]; field_simp [hpos.ne']
    refine ⟨!₂[u0, u1], norm_eq_one_of_sq ?_, ?_⟩
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖u0‖ ^ 2 + ‖u1‖ ^ 2 = 1; linarith [hu0_sq, hu1_sq]
    · have hprod : star u0 * u1 = ⟨r 1 / 2, r 2 / 2⟩ := by
        apply Complex.ext <;> simp [u0, u1] <;> field_simp [hd_ne]
      ext i; fin_cases i
      · change ‖u0‖ ^ 2 - ‖u1‖ ^ 2 = r 0; linarith [hu0_sq, hu1_sq]
      · change 2 * (star u0 * u1).re = r 1; rw [hprod]; ring
      · change 2 * (star u0 * u1).im = r 2; rw [hprod]; ring

private def blochLinear (B : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ where
  toFun r := (r 0 : ℂ) * ((B 0 0 - B 1 1) / 2) + (r 1 : ℂ) * ((B 0 1 + B 1 0) / 2) +
    (r 2 : ℂ) * (Complex.I * (B 0 1 - B 1 0) / 2)
  map_add' r s := by simp only [PiLp.add_apply, Complex.ofReal_add]; ring
  map_smul' c r := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]; ring

private lemma inner_fin_two_eq_blochLinear (B : Matrix (Fin 2) (Fin 2) ℂ)
    {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪u, B.toEuclideanLin u⟫_ℂ = (B 0 0 + B 1 1) / 2 + blochLinear B (blochMap u) := by
  have hu_sq : (‖u 0‖ : ℂ) ^ 2 + (‖u 1‖ : ℂ) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h; exact_mod_cast h.symm
  rw [inner_toEuclideanLin_eq_dotProduct, ← one_mul ((B 0 0 + B 1 1) / 2), ← hu_sq]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, blochLinear, LinearMap.coe_mk,
    AddHom.coe_mk, blochMap, cons_val_zero, cons_val_one, cons_val_two,
    ← Complex.ofReal_pow, ← complex_re_sq_add_im_sq]
  apply Complex.ext <;> simp [sq] <;> ring

private lemma numericalRange_fin_two_eq_affine_sphere (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B.numericalRange =
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ (B 0 0 + B 1 1) / 2 + blochLinear B r) ''
        Metric.sphere 0 1 := by
  ext z; simp only [mem_numericalRange_iff, Set.mem_image, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_⟩
  · have hsq := norm_sq_blochMap u; rw [hu, one_pow] at hsq
    exact ⟨blochMap u, norm_eq_one_of_sq hsq, (inner_fin_two_eq_blochLinear B hu).symm.trans h⟩
  · obtain ⟨u, hu, rfl⟩ := blochMap_surjective_sphere hr
    exact ⟨u, hu, (inner_fin_two_eq_blochLinear B hu).trans h⟩

private lemma convex_numericalRange_fin_two (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Convex ℝ B.numericalRange := by
  let L := blochLinear B
  let c0 : ℂ := (B 0 0 + B 1 1) / 2
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp [finrank_euclideanSpace]
    have hC : Module.finrank ℝ ℂ = 2 := by
      simpa using Module.finrank_eq_card_basis Complex.basisOneI
    have hcod := (Submodule.finrank_le (LinearMap.range L)).trans_eq hC; omega
  obtain ⟨w0, hw0_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hw0_norm : 0 < ‖(w0 : EuclideanSpace ℝ (Fin 3))‖ :=
    norm_pos_iff.mpr fun h ↦ hw0_ne (Subtype.ext h)
  let w : EuclideanSpace ℝ (Fin 3) := ‖(w0 : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (w0 : _)
  have hw_unit : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0_norm),
      inv_mul_cancel₀ hw0_norm.ne']
  have hLw : L w = 0 := by simp [w, LinearMap.mem_ker.mp w0.property]
  rw [numericalRange_fin_two_eq_affine_sphere B]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  simp only [Metric.mem_sphere, dist_zero_right] at hp hq
  let v : EuclideanSpace ℝ (Fin 3) := a • p + b • q
  have hv_norm : ‖v‖ ≤ 1 := (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hp, hq,
      mul_one, mul_one, hab])
  have hdisc : 0 ≤ ⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) := by
    have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    nlinarith [sq_nonneg ⟪v, w⟫_ℝ]
  let s : ℝ := -⟪v, w⟫_ℝ + Real.sqrt (⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2))
  have hs_eq : (s + ⟪v, w⟫_ℝ) ^ 2 = ⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) := by
    have hsub : s + ⟪v, w⟫_ℝ = Real.sqrt (⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2)) := by ring
    rw [hsub, Real.sq_sqrt hdisc]
  refine ⟨v + s • w, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]; apply norm_eq_one_of_sq
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hw_unit, mul_one, Real.norm_eq_abs, sq_abs]
    linarith [hs_eq]
  · change c0 + L (v + s • w) = a • (c0 + L p) + b • (c0 + L q)
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [map_add, map_smul, hLw, smul_zero, add_zero, map_add, map_smul, map_smul]
    simp only [Complex.real_smul]; linear_combination -c0 * hab_c

/-- Toeplitz-Hausdorff convexity theorem: for every finite index type `n` and every complex square
matrix `A : Matrix n n ℂ`, the numerical range `A.numericalRange ⊆ ℂ` is convex over `ℝ`. -/
theorem convex_numericalRange {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Convex ℝ A.numericalRange := by
  rintro z₁ ⟨x₁, hx₁, rfl⟩ z₂ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
  by_cases hz : ⟪x₁, A.toEuclideanLin x₁⟫_ℂ = ⟪x₂, A.toEuclideanLin x₂⟫_ℂ
  · rw [← hz, ← add_smul, hab, one_smul]; exact ⟨x₁, hx₁, rfl⟩
  · let c : ℂ := ⟪x₁, x₂⟫_ℂ
    let u : EuclideanSpace ℂ n := x₂ - c • x₁
    have hx1_inner : ⟪x₁, x₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hx₁, RCLike.ofReal_one, one_pow]
    have hu_orth : ⟪x₁, u⟫_ℂ = 0 := by
      dsimp only [u, c]; rw [inner_sub_right, inner_smul_right, hx1_inner, mul_one, sub_self]
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have hx2_eq : x₂ = c • x₁ := sub_eq_zero.mp hu0
      have hc_norm : ‖c‖ = 1 := by
        have h := congrArg norm hx2_eq; rwa [hx₂, norm_smul, hx₁, mul_one, eq_comm] at h
      have hc_conj : star c * c = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
        norm_num
      exact hz (by rw [hx2_eq, map_smul, inner_smul_left, inner_smul_right, ← RCLike.star_def,
        ← mul_assoc, hc_conj, one_mul])
    let e₁ : EuclideanSpace ℂ n := (‖u‖ : ℂ)⁻¹ • u
    have he1_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
        inv_mul_cancel₀ (norm_pos_iff.mpr hu_ne).ne']
    have he1_inner : ⟪e₁, e₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he1_norm, RCLike.ofReal_one, one_pow]
    have hx1_e1 : ⟪x₁, e₁⟫_ℂ = 0 := by dsimp only [e₁]; rw [inner_smul_right, hu_orth, mul_zero]
    have he1_x1 : ⟪e₁, x₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hx1_e1, map_zero]
    let V : Matrix n (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then x₁ i else e₁ i
    have hsum_inner (p q : EuclideanSpace ℂ n) :
        ∑ i, (starRingEnd ℂ) (p.ofLp i) * q.ofLp i = ⟪p, q⟫_ℂ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    have hVV : Vᴴ * V = 1 := by
      ext r s; fin_cases r <;> fin_cases s
      · simpa [V, Matrix.mul_apply] using (hsum_inner x₁ x₁).trans hx1_inner
      · simpa [V, Matrix.mul_apply] using (hsum_inner x₁ e₁).trans hx1_e1
      · simpa [V, Matrix.mul_apply] using (hsum_inner e₁ x₁).trans he1_x1
      · simpa [V, Matrix.mul_apply] using (hsum_inner e₁ e₁).trans he1_inner
    have hV_apply (w₀ w₁ : ℂ) : V.toEuclideanLin !₂[w₀, w₁] = w₀ • x₁ + w₁ • e₁ := by
      ext i; simp only [V, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        ↓reduceIte, one_ne_zero, WithLp.ofLp_toLp, cons_val_zero, cons_val_one, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, mul_comm]
    let y₁ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    have hy1_map : V.toEuclideanLin y₁ = x₁ := by simp [y₁, hV_apply]
    have hy1_norm : ‖y₁‖ = 1 :=
      norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y₁])
    let y₂ : EuclideanSpace ℂ (Fin 2) := !₂[c, (‖u‖ : ℂ)]
    have hy2_map : V.toEuclideanLin y₂ = x₂ := by
      rw [hV_apply, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hu_ne).ne') u,
        add_comm]
      exact sub_add_cancel x₂ (c • x₁)
    have hy2_norm : ‖y₂‖ = 1 := by
      have hinner := V.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) y₂
      rw [hy2_map, Matrix.mul_one, hVV, toEuclideanLin, toLpLin_one, toLpLin_one,
        LinearMap.id_apply, LinearMap.id_apply, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hx₂, RCLike.ofReal_one, one_pow, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_one] at hinner
      exact norm_eq_one_of_sq (RCLike.ofReal_injective hinner.symm)
    have hz1B : ⟪x₁, A.toEuclideanLin x₁⟫_ℂ ∈ (Vᴴ * A * V).numericalRange :=
      ⟨y₁, hy1_norm, by simpa [hy1_map] using (V.inner_toEuclideanLin_toEuclideanLin A y₁).symm⟩
    have hz2B : ⟪x₂, A.toEuclideanLin x₂⟫_ℂ ∈ (Vᴴ * A * V).numericalRange :=
      ⟨y₂, hy2_norm, by simpa [hy2_map] using (V.inner_toEuclideanLin_toEuclideanLin A y₂).symm⟩
    exact numericalRange_conjTranspose_mul_mul_subset hVV A
      (convex_numericalRange_fin_two (Vᴴ * A * V) hz1B hz2B ha hb hab)

end ToeplitzHausdorff

/-! ### Accretive Matrices and the Generalized Cayley Contraction Equivalence -/

section AccretiveCayley

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma star_dotProduct_add_conjTranspose_mulVec (A : Matrix n n 𝕜) (v : n → 𝕜) :
    star v ⬝ᵥ (A + Aᴴ) *ᵥ v =
      ((2 * RCLike.re ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫_𝕜 : ℝ) : 𝕜) := by
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  rw [← inner_toEuclideanLin_eq_dotProduct (A + Aᴴ) x x, map_add, LinearMap.add_apply,
    inner_add_right, inner_conjTranspose_self, RCLike.star_def, RCLike.add_conj]
  push_cast; ring

/-- `A` is accretive iff `0 ≤ RCLike.re z` for every `z ∈ A.numericalRange`. -/
theorem isAccretive_iff_forall_mem_numericalRange {A : Matrix n n 𝕜} :
    A.IsAccretive ↔ ∀ z ∈ A.numericalRange, 0 ≤ RCLike.re z := by
  refine ⟨fun hA _ ⟨x, _, hz⟩ ↦ hz ▸ hA x, fun h x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨hu, hscale⟩ := norm_inv_smul_and_re_inner A hx
    rw [hscale]; exact mul_nonneg (sq_nonneg _) (h _ ⟨_, hu, rfl⟩)

/-- `A` is accretive if and only if `A + Aᴴ` is positive semidefinite. -/
theorem isAccretive_iff_posSemidef_add_conjTranspose {A : Matrix n n 𝕜} :
    A.IsAccretive ↔ (A + Aᴴ).PosSemidef := by
  have hH : (A + Aᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun hA ↦ ⟨hH, fun v ↦ ?_⟩, fun ⟨_, hpos⟩ x ↦ ?_⟩
  · rw [star_dotProduct_add_conjTranspose_mulVec, RCLike.nonneg_iff, RCLike.ofReal_re,
      RCLike.ofReal_im]; exact ⟨mul_nonneg zero_le_two (hA _), rfl⟩
  · have hv := (RCLike.nonneg_iff.mp (hpos x.ofLp)).1
    rw [star_dotProduct_add_conjTranspose_mulVec, RCLike.ofReal_re] at hv; linarith

/-- Equivalence of the quadratic-form, numerical-range, `A + Aᴴ`, and Hermitian-part
characterizations of accretive matrices. -/
theorem isAccretive_tfae (A : Matrix n n 𝕜) :
    List.TFAE [A.IsAccretive, ∀ z ∈ A.numericalRange, 0 ≤ RCLike.re z,
      (A + Aᴴ).PosSemidef, ((1 / 2 : 𝕜) • (A + Aᴴ)).PosSemidef] := by
  tfae_have 1 ↔ 2 := isAccretive_iff_forall_mem_numericalRange
  tfae_have 1 ↔ 3 := isAccretive_iff_posSemidef_add_conjTranspose
  tfae_have 3 ↔ 4 := by
    have hhalf : (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by push_cast; rfl
    rw [hhalf, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact ⟨fun h ↦ h.smul (by positivity : (0 : ℝ) ≤ 1 / 2), fun h ↦ by
      simpa [smul_smul] using h.smul (zero_le_two : (0 : ℝ) ≤ 2)⟩
  tfae_finish

/-- `A` is strictly accretive if and only if `A + Aᴴ` is positive definite. -/
theorem isStrictlyAccretive_iff_posDef_add_conjTranspose {A : Matrix n n 𝕜} :
    A.IsStrictlyAccretive ↔ (A + Aᴴ).PosDef := by
  have hH : (A + Aᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨fun hA ↦ ⟨hH, fun v hv ↦ ?_⟩, fun ⟨_, hpos⟩ x hx ↦ ?_⟩
  · rw [star_dotProduct_add_conjTranspose_mulVec, RCLike.pos_iff, RCLike.ofReal_re,
      RCLike.ofReal_im]
    exact ⟨mul_pos zero_lt_two (hA _ fun h0 ↦ hv (congrArg WithLp.ofLp h0)), rfl⟩
  · have hv := (RCLike.pos_iff.mp (hpos fun h0 ↦ hx (WithLp.ofLp_injective 2 h0))).1
    rw [star_dotProduct_add_conjTranspose_mulVec, RCLike.ofReal_re] at hv; linarith

/-- On a nonempty index type, `A` is strictly accretive iff `0 < sInf (RCLike.re '' W(A))`. -/
theorem isStrictlyAccretive_iff_sInf_pos [Nonempty n] {A : Matrix n n 𝕜} :
    A.IsStrictlyAccretive ↔ 0 < sInf (RCLike.re '' A.numericalRange) := by
  have hK : IsCompact (RCLike.re '' A.numericalRange) :=
    A.isCompact_numericalRange.image RCLike.continuous_re
  have hne : (RCLike.re '' A.numericalRange).Nonempty :=
    (numericalRange_nonempty_iff (A := A).mpr inferInstance).image RCLike.re
  refine ⟨fun hA ↦ ?_, fun hinf x hx ↦ ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := hK.sInf_mem hne
    rw [← hmin]; exact hA x fun h0 ↦ by simp [h0] at hx
  · obtain ⟨hu, hscale⟩ := norm_inv_smul_and_re_inner A hx
    rw [hscale]; exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
      (hinf.trans_le (csInf_le hK.bddBelow (mem_image_of_mem RCLike.re ⟨_, hu, rfl⟩)))

private lemma isUnit_of_toEuclideanLin_ker_eq_bot {M : Matrix n n 𝕜}
    (hinj : ∀ x : EuclideanSpace 𝕜 n, M.toEuclideanLin x = 0 → x = 0) : IsUnit M := by
  have hinj' : Function.Injective M.toEuclideanLin :=
    LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun x hx ↦ hinj x hx)
  have hbij : Function.Bijective M.toEuclideanLin :=
    ⟨hinj', LinearMap.injective_iff_surjective.mp hinj'⟩
  have hdet : LinearMap.det M.toEuclideanLin ≠ 0 :=
    (LinearEquiv.ofBijective M.toEuclideanLin hbij).isUnit_det'.ne_zero
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; rwa [LinearMap.det_toLpLin] at hdet

private lemma toEuclideanLin_mul_inv_cancel {M : Matrix n n 𝕜} (hM : IsUnit M)
    (y : EuclideanSpace 𝕜 n) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin y) = y ∧
      M⁻¹.toEuclideanLin (M.toEuclideanLin y) = y := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  exact ⟨by simpa [toLpLin_mul_same] using
      congrArg (fun N : Matrix n n 𝕜 ↦ N.toEuclideanLin y) (mul_nonsing_inv M hdet),
    by simpa [toLpLin_mul_same] using
      congrArg (fun N : Matrix n n 𝕜 ↦ N.toEuclideanLin y) (nonsing_inv_mul M hdet)⟩

/-- Every strictly accretive matrix is invertible (`IsUnit A`). -/
theorem IsStrictlyAccretive.isUnit {A : Matrix n n 𝕜} (hA : A.IsStrictlyAccretive) : IsUnit A :=
  isUnit_of_toEuclideanLin_ker_eq_bot fun x hx ↦ by
    by_contra hx0; have hpos := hA x hx0; simp [hx] at hpos

/-- The inverse of a strictly accretive matrix is strictly accretive. -/
theorem IsStrictlyAccretive.inv {A : Matrix n n 𝕜} (hA : A.IsStrictlyAccretive) :
    A⁻¹.IsStrictlyAccretive := by
  intro y hy
  let x : EuclideanSpace 𝕜 n := A⁻¹.toEuclideanLin y
  have hAx : A.toEuclideanLin x = y := (toEuclideanLin_mul_inv_cancel hA.isUnit y).1
  have hinner : ⟪y, A⁻¹.toEuclideanLin y⟫_𝕜 = (starRingEnd 𝕜) ⟪x, A.toEuclideanLin x⟫_𝕜 := by
    change ⟪y, x⟫_𝕜 = _; rw [← hAx, inner_conj_symm]
  rw [hinner, RCLike.conj_re]; exact hA x fun h0 ↦ hy (by rw [← hAx, h0, map_zero])

/-- Polarization identity: `‖(1 + A) x‖ ^ 2 - ‖(1 - A) x‖ ^ 2 = 4 * RCLike.re ⟪x, A x⟫_𝕜`. -/
theorem norm_one_add_sq_sub_norm_one_sub_sq (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖(1 + A).toEuclideanLin x‖ ^ 2 - ‖(1 - A).toEuclideanLin x‖ ^ 2 =
      4 * RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  have hadd : (1 + A).toEuclideanLin x = x + A.toEuclideanLin x := by simp [map_add, toEuclideanLin]
  have hsub : (1 - A).toEuclideanLin x = x - A.toEuclideanLin x := by simp [map_sub, toEuclideanLin]
  rw [hadd, hsub, norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜)]; ring

/-- If `A` is accretive, then `‖x‖ ≤ ‖(1 + A).toEuclideanLin x‖` for all `x`. -/
theorem IsAccretive.norm_le_one_add_toEuclideanLin {A : Matrix n n 𝕜} (hA : A.IsAccretive)
    (x : EuclideanSpace 𝕜 n) : ‖x‖ ≤ ‖(1 + A).toEuclideanLin x‖ := by
  have hadd : (1 + A).toEuclideanLin x = x + A.toEuclideanLin x := by simp [map_add, toEuclideanLin]
  have hsq : ‖x‖ ^ 2 ≤ ‖(1 + A).toEuclideanLin x‖ ^ 2 := by
    rw [hadd, norm_add_sq (𝕜 := 𝕜)]; nlinarith [hA x, sq_nonneg ‖A.toEuclideanLin x‖]
  nlinarith [norm_nonneg x, norm_nonneg ((1 + A).toEuclideanLin x)]

/-- If `A` is accretive, then `1 + A` is nonsingular (`IsUnit (1 + A)`). -/
theorem IsAccretive.isUnit_one_add {A : Matrix n n 𝕜} (hA : A.IsAccretive) : IsUnit (1 + A) :=
  isUnit_of_toEuclideanLin_ker_eq_bot fun x hx ↦ by
    have hle := hA.norm_le_one_add_toEuclideanLin x
    rw [hx, norm_zero] at hle; exact norm_le_zero_iff.mp hle

/-- If `A` is accretive, the resolvent `(1 + A)⁻¹` is a contraction: `‖(1 + A)⁻¹‖ ≤ 1`. -/
theorem IsAccretive.l2_opNorm_inv_one_add_le_one {A : Matrix n n 𝕜} (hA : A.IsAccretive) :
    ‖(1 + A)⁻¹‖ ≤ 1 :=
  l2_opNorm_le_of_forall zero_le_one fun y ↦ by
    rw [one_mul]; have hle := hA.norm_le_one_add_toEuclideanLin ((1 + A)⁻¹.toEuclideanLin y)
    rwa [(toEuclideanLin_mul_inv_cancel hA.isUnit_one_add y).1] at hle

private lemma norm_sq_sub_norm_accretiveCayley_sq {A : Matrix n n 𝕜} (hU : IsUnit (1 + A))
    (y : EuclideanSpace 𝕜 n) :
    ‖y‖ ^ 2 - ‖A.accretiveCayley.toEuclideanLin y‖ ^ 2 =
      4 * RCLike.re ⟪(1 + A)⁻¹.toEuclideanLin y,
        A.toEuclideanLin ((1 + A)⁻¹.toEuclideanLin y)⟫_𝕜 := by
  let x : EuclideanSpace 𝕜 n := (1 + A)⁻¹.toEuclideanLin y
  have h1 : (1 + A).toEuclideanLin x = y := (toEuclideanLin_mul_inv_cancel hU y).1
  have h2 : (1 - A).toEuclideanLin x = A.accretiveCayley.toEuclideanLin y := by
    simp [x, accretiveCayley_def, toEuclideanLin, toLpLin_mul_same]
  have hpol := norm_one_add_sq_sub_norm_one_sub_sq A x; rwa [h1, h2] at hpol

/-- Generalized Cayley contraction equivalence: `A` is accretive iff `IsUnit (1 + A)` and
`‖A.accretiveCayley‖ ≤ 1`. -/
theorem isAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_le_one {A : Matrix n n 𝕜} :
    A.IsAccretive ↔ IsUnit (1 + A) ∧ ‖A.accretiveCayley‖ ≤ 1 := by
  refine ⟨fun hA ↦ ⟨hA.isUnit_one_add, l2_opNorm_le_of_forall zero_le_one fun y ↦ ?_⟩,
    fun ⟨hU, hC⟩ x ↦ ?_⟩
  · rw [one_mul]; have hid := norm_sq_sub_norm_accretiveCayley_sq hA.isUnit_one_add y
    have hsq : ‖A.accretiveCayley.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      linarith [hA ((1 + A)⁻¹.toEuclideanLin y)]
    nlinarith [norm_nonneg (A.accretiveCayley.toEuclideanLin y), norm_nonneg y]
  · let y : EuclideanSpace 𝕜 n := (1 + A).toEuclideanLin x
    have hid := norm_sq_sub_norm_accretiveCayley_sq hU y
    rw [(toEuclideanLin_mul_inv_cancel hU x).2] at hid
    have hCy := (norm_toEuclideanLin_le A.accretiveCayley y).trans
      (mul_le_of_le_one_left (norm_nonneg y) hC)
    linarith [pow_le_pow_left₀ (norm_nonneg _) hCy 2]

/-- Strict Cayley contraction equivalence on nonempty index types: `A` is strictly accretive iff
`IsUnit (1 + A)` and `‖A.accretiveCayley‖ < 1`. -/
theorem isStrictlyAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_lt_one [Nonempty n]
    {A : Matrix n n 𝕜} :
    A.IsStrictlyAccretive ↔ IsUnit (1 + A) ∧ ‖A.accretiveCayley‖ < 1 := by
  refine ⟨fun hA ↦ ?_, fun ⟨hU, hC⟩ x hx ↦ ?_⟩
  · have hU : IsUnit (1 + A) := hA.isAccretive.isUnit_one_add
    refine ⟨hU, ?_⟩
    obtain ⟨v, hv_unit, -, hv_norm⟩ :=
      A.accretiveCayley.exists_unit_eigenvector_conjTranspose_mul_self
    have hx_ne : (1 + A)⁻¹.toEuclideanLin v ≠ 0 := fun h0 ↦ by
      have hmul := (toEuclideanLin_mul_inv_cancel hU v).1
      rw [h0, map_zero] at hmul; simp [← hmul] at hv_unit
    have hid := norm_sq_sub_norm_accretiveCayley_sq hU v
    rw [hv_unit, hv_norm, one_pow] at hid
    have hsq : ‖A.accretiveCayley‖ ^ 2 < 1 := by linarith [hA _ hx_ne]
    nlinarith [norm_nonneg A.accretiveCayley]
  · let y : EuclideanSpace 𝕜 n := (1 + A).toEuclideanLin x
    have hx_rec : (1 + A)⁻¹.toEuclideanLin y = x := (toEuclideanLin_mul_inv_cancel hU x).2
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hy0 ↦ hx (by rw [← hx_rec, hy0, map_zero])
    have hCy : ‖A.accretiveCayley.toEuclideanLin y‖ < ‖y‖ :=
      (norm_toEuclideanLin_le A.accretiveCayley y).trans_lt
        ((mul_lt_mul_of_pos_right hC hy_pos).trans_eq (one_mul _))
    have hid := norm_sq_sub_norm_accretiveCayley_sq hU y
    rw [hx_rec] at hid; linarith [pow_lt_pow_left₀ hCy (norm_nonneg _) two_ne_zero]

/-- Whenever `1 + A` is nonsingular, `1 + A.accretiveCayley = (2 : 𝕜) • (1 + A)⁻¹`. -/
theorem one_add_accretiveCayley {A : Matrix n n 𝕜} (hA : IsUnit (1 + A)) :
    1 + A.accretiveCayley = (2 : 𝕜) • (1 + A)⁻¹ := by
  have hdet : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  have htwo : (1 + A) + (1 - A) = (2 : 𝕜) • (1 : Matrix n n 𝕜) := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  nth_rw 1 [← mul_nonsing_inv (1 + A) hdet]
  rw [accretiveCayley_def, ← Matrix.add_mul, htwo, Matrix.smul_mul, Matrix.one_mul]

/-- Whenever `1 + A` is nonsingular, `1 + A.accretiveCayley` is also nonsingular. -/
theorem isUnit_one_add_accretiveCayley {A : Matrix n n 𝕜} (hA : IsUnit (1 + A)) :
    IsUnit (1 + A.accretiveCayley) := by
  rw [one_add_accretiveCayley hA]
  refine IsUnit.of_mul_eq_one ((2 : 𝕜)⁻¹ • (1 + A)) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0),
    one_smul, nonsing_inv_mul (1 + A) ((isUnit_iff_isUnit_det _).mp hA)]

/-- Involution of `Matrix.accretiveCayley`: if `IsUnit (1 + A)`, then
`A.accretiveCayley.accretiveCayley = A`. -/
theorem accretiveCayley_accretiveCayley {A : Matrix n n 𝕜} (hA : IsUnit (1 + A)) :
    A.accretiveCayley.accretiveCayley = A := by
  have hdet : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hsub : 1 - A.accretiveCayley = ((2 : 𝕜) • A) * (1 + A)⁻¹ := by
    have hdiff : (1 + A) - (1 - A) = (2 : 𝕜) • A := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    nth_rw 1 [← mul_nonsing_inv (1 + A) hdet]
    rw [accretiveCayley_def, ← Matrix.sub_mul, hdiff]
  have hinv : (1 + A.accretiveCayley)⁻¹ = (2 : 𝕜)⁻¹ • (1 + A) := by
    rw [one_add_accretiveCayley hA]; refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ htwo, one_smul,
      nonsing_inv_mul (1 + A) hdet]
  rw [accretiveCayley_def, hsub, hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
    nonsing_inv_mul (1 + A) hdet, Matrix.mul_one, inv_mul_cancel₀ htwo, one_smul]

/-! ### Non-Vacuity and Non-Tautology Witnesses on `Fin 2` -/

/-- Non-vacuity witness on `Fin 2`: the `2 × 2` identity matrix is strictly accretive. -/
theorem isStrictlyAccretive_one_fin_two : (1 : Matrix (Fin 2) (Fin 2) 𝕜).IsStrictlyAccretive := by
  intro x hx; rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
  simpa using sq_pos_of_pos (norm_pos_iff.mpr hx)

/-- Positive non-vacuity witness on `Fin 2`: there exists a strictly accretive `2 × 2` matrix. -/
theorem exists_isStrictlyAccretive_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) 𝕜, A.IsStrictlyAccretive :=
  ⟨1, isStrictlyAccretive_one_fin_two⟩

/-- Non-tautology separation witness on `Fin 2`: `0` is accretive but not strictly accretive. -/
theorem exists_isAccretive_and_not_isStrictlyAccretive_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) 𝕜, A.IsAccretive ∧ ¬ A.IsStrictlyAccretive := by
  refine ⟨0, fun _ ↦ by simp, fun h0 ↦ ?_⟩
  have he : (EuclideanSpace.single 0 1 : EuclideanSpace 𝕜 (Fin 2)) ≠ 0 := fun h ↦ by
    have hnorm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace 𝕜 (Fin 2))‖ = 1 := by simp
    simp [h] at hnorm
  have hpos := h0 (EuclideanSpace.single 0 1) he; simp at hpos

/-- Non-tautology witness on `Fin 2`: `-1 : Matrix (Fin 2) (Fin 2) 𝕜` is not accretive. -/
theorem exists_not_isAccretive_fin_two : ∃ A : Matrix (Fin 2) (Fin 2) 𝕜, ¬ A.IsAccretive := by
  refine ⟨-1, fun h ↦ ?_⟩
  have he := h (EuclideanSpace.single 0 1)
  have hinner : ⟪(EuclideanSpace.single 0 1 : EuclideanSpace 𝕜 (Fin 2)),
      (-1 : Matrix (Fin 2) (Fin 2) 𝕜).toEuclideanLin (EuclideanSpace.single 0 1)⟫_𝕜 = -1 := by
    simp [map_neg, toEuclideanLin, toLpLin_one, inner_self_eq_norm_sq_to_K]
  rw [hinner, map_neg, RCLike.one_re] at he; linarith

end AccretiveCayley

end Matrix
