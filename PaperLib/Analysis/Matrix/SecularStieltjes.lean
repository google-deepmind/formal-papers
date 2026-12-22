module

public import PaperLib.Analysis.Matrix.RankOneResolvent
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Spectral Stieltjes Representation, Secular Derivatives, and Regular-Locus Complement Bounds

For a real symmetric matrix `B : Matrix n n ℝ` on a finite index type `[Fintype n] [DecidableEq n]`
and a coordinate `x : n`, this module establishes the spectral partial-fraction formulas, strict
derivative positivity, active-spectrum monotonicity, and sharp complement bounds for the diagonal
Stieltjes resolvent `Matrix.diagResolventEntry B x`, the rank-one secular coupling map
`Matrix.secularCoupling B x`, and the regular secular locus `Matrix.secularRegSet B x`:

1. **Spectral nonsingularity, Parseval identity, and partial fractions**:
   `Matrix.IsSymm.isUnit_sub_smul_iff` characterizes `IsUnit (B - z • 1)` as avoidance of all
   eigenvalues `(isHermitian_iff_isSymm.mpr hB).eigenvalues j`;
   `Matrix.IsSymm.sum_sq_eigenvectorBasis_coord` proves the coordinate Parseval identity
   `∑ j, (e_j x) ^ 2 = 1`; and `Matrix.IsSymm.diagResolventEntry_eq_sum` together with
   `Matrix.IsSymm.norm_sq_resolventColVec_eq_sum` expand `diagResolventEntry B x z` and
   `‖resolventColVec B x z‖ ^ 2` as spectral rational sums outside the spectrum of `B`.
2. **Strict derivatives of `diagResolventEntry` and `secularCoupling`**:
   `Matrix.IsSymm.hasStrictDerivAt_diagResolventEntry` and
   `Matrix.IsSymm.hasDerivAt_diagResolventEntry` show that `diagResolventEntry B x` has positive
   derivative `‖resolventColVec B x z‖ ^ 2` wherever `IsUnit (B - z • 1)`, while
   `Matrix.IsSymm.hasStrictDerivAt_secularCoupling` and `Matrix.IsSymm.hasDerivAt_secularCoupling`
   show that `secularCoupling B x` has positive derivative
   `(((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹` on `secularRegSet B x`.
3. **Active eigenvalues, Stieltjes monotonicity, sharp `2|n| - 1` complement bound, and nullity**:
   `Matrix.IsSymm.activeEigenvalueFinset` isolates the nonempty finite set of eigenvalues of `B`
   whose eigenbasis vectors have nonzero `x`-coordinate (`1 ≤ m ≤ Fintype.card n`). Filtering the
   partial-fraction sum to active modes yields strict positivity below all active eigenvalues,
   strict negativity above all active eigenvalues, strict monotonicity of `diagResolventEntry B x`
   across intervals free of active eigenvalues, strict monotonicity of `secularCoupling B x` on
   every order-connected subset of `secularRegSet B x`, finiteness of `(secularRegSet B x)ᶜ` with
   sharp cardinality bounds `((secularRegSet B x)ᶜ).ncard ≤ |Spec(B)| + (m - 1) ≤ 2 * |n| - 1`, and
   `MeasureTheory.volume (secularRegSet B x)ᶜ = 0`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Matrix.IsSymm.isUnit_sub_smul_iff`, `Matrix.IsSymm.sum_sq_eigenvectorBasis_coord`,
  `Matrix.IsSymm.diagResolventEntry_eq_sum`, `Matrix.IsSymm.norm_sq_resolventColVec_eq_sum`,
  `Matrix.norm_sq_resolventColVec_pos_of_isUnit`.
- `Matrix.IsSymm.hasStrictDerivAt_diagResolventEntry`,
  `Matrix.IsSymm.hasDerivAt_diagResolventEntry`,
  `Matrix.resolventUnitVec_coord_sq_pos_of_mem_secularRegSet`,
  `Matrix.IsSymm.hasStrictDerivAt_secularCoupling`, `Matrix.IsSymm.hasDerivAt_secularCoupling`.
- `Matrix.IsSymm.activeEigenvalueFinset`, `Matrix.IsSymm.mem_activeEigenvalueFinset_iff`,
  `Matrix.IsSymm.activeEigenvalueFinset_nonempty`, `Matrix.IsSymm.card_activeEigenvalueFinset_le`,
  `Matrix.IsSymm.diagResolventEntry_eq_sum_filter`,
  `Matrix.IsSymm.diagResolventEntry_pos_of_lt_activeEigenvalueFinset`,
  `Matrix.IsSymm.diagResolventEntry_neg_of_gt_activeEigenvalueFinset`,
  `Matrix.IsSymm.diagResolventEntry_lt_of_lt`, `Matrix.IsSymm.strictMonoOn_secularCoupling`.
- `Matrix.IsSymm.finite_compl_secularRegSet`, `Matrix.IsSymm.ncard_compl_secularRegSet_le_add`,
  `Matrix.IsSymm.ncard_compl_secularRegSet_le`, `Matrix.IsSymm.volume_compl_secularRegSet`.

## References

* Raphael Ducatez, *Random centers of localization for random operators*, arXiv:2406.07035
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Spectral Partial Fractions Outside the Spectrum -/

section PartialFractions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For symmetric `B`, `B - z • 1` is invertible iff `z` avoids every eigenvalue of `B`. -/
theorem IsSymm.isUnit_sub_smul_iff {B : Matrix n n ℝ} (hB : B.IsSymm) {z : ℝ} :
    IsUnit (B - z • 1) ↔ ∀ j : n, (isHermitian_iff_isSymm.mpr hB).eigenvalues j ≠ z := by
  let hH := isHermitian_iff_isSymm.mpr hB
  rw [IsUnit.sub_iff, ← Algebra.algebraMap_eq_smul_one, ← spectrum.notMem_iff,
    hH.spectrum_real_eq_range_eigenvalues, Set.mem_range, not_exists]

/-- **Coordinate Parseval identity for `eigenvectorBasis`**: for symmetric `B` and site `x : n`,
the squared `x`-coordinates of `(isHermitian_iff_isSymm.mpr hB).eigenvectorBasis` sum to `1`. -/
theorem IsSymm.sum_sq_eigenvectorBasis_coord {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    ∑ j : n, ((isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x) ^ 2 = 1 := by
  let hH := isHermitian_iff_isSymm.mpr hB
  let δx : EuclideanSpace ℝ n := EuclideanSpace.single x (1 : ℝ)
  have hinner : ∀ j : n, (hH.eigenvectorBasis j x) ^ 2 = ‖⟪hH.eigenvectorBasis j, δx⟫_ℝ‖ ^ 2 :=
    fun j ↦ by
      have hval : ⟪hH.eigenvectorBasis j, δx⟫_ℝ = hH.eigenvectorBasis j x := by
        simp [δx, EuclideanSpace.inner_single_right]
      rw [hval, Real.norm_eq_abs, sq_abs]
  simp_rw [hinner]
  rw [hH.eigenvectorBasis.sum_sq_norm_inner_right δx]
  simp [δx]

private lemma notMem_spectrum_of_isUnit_sub_smul {B : Matrix n n ℝ} {z : ℝ}
    (hu : IsUnit (B - z • 1)) : z ∉ spectrum ℝ B := by
  rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not, IsUnit.sub_iff]

/-- **Spectral partial-fraction representation of `diagResolventEntry`**: for symmetric `B` and
`IsUnit (B - z • 1)`, `diagResolventEntry B x z = ∑ j, (e_j x) ^ 2 / (β_j - z)`. -/
theorem IsSymm.diagResolventEntry_eq_sum {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {z : ℝ}
    (hu : IsUnit (B - z • 1)) :
    diagResolventEntry B x z =
      ∑ j : n, ((isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x) ^ 2 /
        ((isHermitian_iff_isSymm.mpr hB).eigenvalues j - z) := by
  let hH := isHermitian_iff_isSymm.mpr hB
  rw [diagResolventEntry_def,
    hH.inv_sub_smul_one_apply (notMem_spectrum_of_isUnit_sub_smul hu) x x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_real_eq_id, id_eq, star_trivial]
  ring

/-- **Spectral partial-fraction representation of `‖resolventColVec B x z‖ ^ 2`**: for symmetric `B`
and `IsUnit (B - z • 1)`, `‖resolventColVec B x z‖ ^ 2 = ∑ j, (e_j x) ^ 2 / (β_j - z) ^ 2`. -/
theorem IsSymm.norm_sq_resolventColVec_eq_sum {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {z : ℝ}
    (hu : IsUnit (B - z • 1)) :
    ‖resolventColVec B x z‖ ^ 2 =
      ∑ j : n, ((isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x) ^ 2 /
        ((isHermitian_iff_isSymm.mpr hB).eigenvalues j - z) ^ 2 := by
  let hH := isHermitian_iff_isSymm.mpr hB
  have hnorm_mul : ‖resolventColVec B x z‖ ^ 2 = ((B - z • 1)⁻¹ * (B - z • 1)⁻¹) x x := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact congrArg₂ (· * ·) (hB.resolventColVec_apply x z y)
      (Matrix.resolventColVec_apply B x z y)
  rw [hnorm_mul]
  have hdiag := hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
    (notMem_spectrum_of_isUnit_sub_smul hu)
  have hsq_eq : (B - z • 1)⁻¹ * (B - z • 1)⁻¹ =
      Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
        (diagonal fun j : n ↦ ((hH.eigenvalues j - z)⁻¹) ^ 2) := by
    rw [hdiag, ← map_mul, diagonal_mul_diagonal]
    simp only [RCLike.ofReal_real_eq_id, id_eq, sq]
  rw [hsq_eq, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [mul_diagonal, star_eq_conjTranspose, conjTranspose_apply,
    IsHermitian.eigenvectorUnitary_apply, star_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv, inv_pow]; ring

/-- Whenever `B - z • 1` is invertible, `0 < ‖resolventColVec B x z‖ ^ 2`. -/
theorem norm_sq_resolventColVec_pos_of_isUnit {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hu : IsUnit (B - z • 1)) : 0 < ‖resolventColVec B x z‖ ^ 2 :=
  sq_pos_of_pos (norm_resolventColVec_pos_of_isUnit hu)

end PartialFractions

/-! ### 2. Strict Positivity of Stieltjes and Secular Derivatives -/

section Derivatives

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Off the spectrum of symmetric `B`, `z ↦ diagResolventEntry B x z` has strict derivative
`‖resolventColVec B x z‖ ^ 2`. -/
theorem IsSymm.hasStrictDerivAt_diagResolventEntry {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {z : ℝ} (hu : IsUnit (B - z • 1)) :
    HasStrictDerivAt (diagResolventEntry B x) (‖resolventColVec B x z‖ ^ 2) z := by
  let hH := isHermitian_iff_isSymm.mpr hB
  let F : ℝ → ℝ := fun w ↦
    ∑ j : n, (hH.eigenvectorBasis j x) ^ 2 / (hH.eigenvalues j - w)
  have hev : diagResolventEntry B x =ᶠ[nhds z] F :=
    Filter.eventuallyEq_of_mem ((isOpen_isUnit_sub_smul_one B).mem_nhds hu) fun _ hw ↦
      hB.diagResolventEntry_eq_sum x hw
  have hF : HasStrictDerivAt F
      (∑ j : n, (hH.eigenvectorBasis j x) ^ 2 / (hH.eigenvalues j - z) ^ 2) z := by
    refine HasStrictDerivAt.fun_sum fun j _ ↦ ?_
    have hne : hH.eigenvalues j - z ≠ 0 := sub_ne_zero.mpr (hB.isUnit_sub_smul_iff.mp hu j)
    have hsub : HasStrictDerivAt (fun w : ℝ ↦ hH.eigenvalues j - w) (-1) z :=
      (hasStrictDerivAt_id z).const_sub (hH.eigenvalues j)
    have hinv := (hasStrictDerivAt_inv hne).scomp z hsub
    simpa only [Function.comp_def, div_eq_mul_inv, smul_eq_mul, neg_mul, one_mul, neg_neg] using
      hinv.const_mul ((hH.eigenvectorBasis j x) ^ 2)
  rw [hB.norm_sq_resolventColVec_eq_sum x hu]
  exact hF.congr_of_eventuallyEq hev.symm

/-- Off the spectrum of symmetric `B`, `z ↦ diagResolventEntry B x z` has derivative
`‖resolventColVec B x z‖ ^ 2`. -/
theorem IsSymm.hasDerivAt_diagResolventEntry {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {z : ℝ}
    (hu : IsUnit (B - z • 1)) :
    HasDerivAt (diagResolventEntry B x) (‖resolventColVec B x z‖ ^ 2) z :=
  (hB.hasStrictDerivAt_diagResolventEntry x hu).hasDerivAt

/-- For every `z ∈ secularRegSet B x`, `0 < ((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2`.
-/
theorem resolventUnitVec_coord_sq_pos_of_mem_secularRegSet {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hz : z ∈ secularRegSet B x) :
    0 < ((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2 :=
  sq_pos_of_ne_zero (resolventUnitVec_coord_ne_zero_of_mem_secularRegSet hz)

/-- At every `z ∈ secularRegSet B x` of symmetric `B`, `z ↦ secularCoupling B x z` has positive
strict derivative `(((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹`. -/
theorem IsSymm.hasStrictDerivAt_secularCoupling {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {z : ℝ}
    (hz : z ∈ secularRegSet B x) :
    HasStrictDerivAt (secularCoupling B x)
      ((((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹) z := by
  obtain ⟨hu, hg⟩ := mem_secularRegSet_iff.mp hz
  have hsc : secularCoupling B x = -(Inv.inv ∘ diagResolventEntry B x) :=
    funext fun w ↦ secularCoupling_def B x w
  have hd := ((hasStrictDerivAt_inv hg).scomp z (hB.hasStrictDerivAt_diagResolventEntry x hu)).neg
  have hval : -((‖resolventColVec B x z‖ ^ 2) • -((diagResolventEntry B x z) ^ 2)⁻¹) =
      (((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹ := by
    rw [resolventUnitVec_coord_eq_of_isUnit hu, smul_eq_mul]
    have hn : ‖resolventColVec B x z‖ ≠ 0 := (norm_resolventColVec_pos_of_isUnit hu).ne'
    field_simp [hn, hg]
  rw [hsc]
  rwa [hval] at hd

/-- At every `z ∈ secularRegSet B x` of symmetric `B`, `z ↦ secularCoupling B x z` has positive
derivative `(((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹`. -/
theorem IsSymm.hasDerivAt_secularCoupling {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {z : ℝ}
    (hz : z ∈ secularRegSet B x) :
    HasDerivAt (secularCoupling B x)
      ((((resolventUnitVec B x z : EuclideanSpace ℝ n) x) ^ 2)⁻¹) z :=
  (hB.hasStrictDerivAt_secularCoupling x hz).hasDerivAt

end Derivatives

/-! ### 3. Active Eigenvalues, Stieltjes Monotonicity, and Sharp Complement Nullity -/

section ActiveSpectrumAndNullity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Finite set of **active eigenvalues** of symmetric `B` at coordinate `x : n`, i.e., eigenvalues
`(isHermitian_iff_isSymm.mpr hB).eigenvalues j` with
`(isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x ≠ 0`. -/
noncomputable def IsSymm.activeEigenvalueFinset {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    Finset ℝ :=
  (Finset.univ.filter
    (fun j : n ↦ (isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x ≠ 0)).image
    (isHermitian_iff_isSymm.mpr hB).eigenvalues

theorem IsSymm.activeEigenvalueFinset_def {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    hB.activeEigenvalueFinset x =
      (Finset.univ.filter
        (fun j : n ↦ (isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x ≠ 0)).image
        (isHermitian_iff_isSymm.mpr hB).eigenvalues := by rfl

/-- Membership characterization for `Matrix.IsSymm.activeEigenvalueFinset`. -/
@[simp, grind =]
theorem IsSymm.mem_activeEigenvalueFinset_iff {B : Matrix n n ℝ} (hB : B.IsSymm) {x : n} {μ : ℝ} :
    μ ∈ hB.activeEigenvalueFinset x ↔
      ∃ j : n, (isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x ≠ 0 ∧
        (isHermitian_iff_isSymm.mpr hB).eigenvalues j = μ := by
  simp only [activeEigenvalueFinset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]

private lemma exists_eigenvectorBasis_coord_ne_zero {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    ∃ j : n, (isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x ≠ 0 := by
  by_contra! hall
  have hsum := hB.sum_sq_eigenvectorBasis_coord x
  simp only [hall, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsum
  norm_num at hsum

/-- For every symmetric matrix `B` and site `x : n`, `hB.activeEigenvalueFinset x` is nonempty. -/
theorem IsSymm.activeEigenvalueFinset_nonempty {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    (hB.activeEigenvalueFinset x).Nonempty := by
  obtain ⟨j, hj⟩ := exists_eigenvectorBasis_coord_ne_zero hB x
  exact ⟨(isHermitian_iff_isSymm.mpr hB).eigenvalues j,
    hB.mem_activeEigenvalueFinset_iff.mpr ⟨j, hj, rfl⟩⟩

/-- Every symmetric matrix `B` has at most `Fintype.card n` active eigenvalues at `x : n`. -/
theorem IsSymm.card_activeEigenvalueFinset_le {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    (hB.activeEigenvalueFinset x).card ≤ Fintype.card n := by
  rw [activeEigenvalueFinset_def]
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

/-- Off the spectrum of `B`, `diagResolventEntry B x z` restricts to active eigenbasis indices. -/
theorem IsSymm.diagResolventEntry_eq_sum_filter {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) {z : ℝ}
    (hu : IsUnit (B - z • 1)) :
    diagResolventEntry B x z =
      ∑ j ∈ Finset.univ.filter
          (fun j : n ↦ (isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x ≠ 0),
        ((isHermitian_iff_isSymm.mpr hB).eigenvectorBasis j x) ^ 2 /
          ((isHermitian_iff_isSymm.mpr hB).eigenvalues j - z) := by
  rw [hB.diagResolventEntry_eq_sum x hu]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
  simp [hj]

/-- Below all active eigenvalues of `B` at `x` (and off the spectrum),
`0 < diagResolventEntry B x z`. -/
theorem IsSymm.diagResolventEntry_pos_of_lt_activeEigenvalueFinset {B : Matrix n n ℝ}
    (hB : B.IsSymm) (x : n) {z : ℝ} (hu : IsUnit (B - z • 1))
    (hlt : ∀ μ ∈ hB.activeEigenvalueFinset x, z < μ) :
    0 < diagResolventEntry B x z := by
  rw [hB.diagResolventEntry_eq_sum_filter x hu]
  obtain ⟨j₀, hj₀⟩ := exists_eigenvectorBasis_coord_ne_zero hB x
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hbj := (Finset.mem_filter.mp hj).2
  exact div_pos (sq_pos_of_ne_zero hbj)
    (sub_pos.mpr (hlt _ (hB.mem_activeEigenvalueFinset_iff.mpr ⟨j, hbj, rfl⟩)))

/-- Above all active eigenvalues of `B` at `x` (and off the spectrum),
`diagResolventEntry B x z < 0`. -/
theorem IsSymm.diagResolventEntry_neg_of_gt_activeEigenvalueFinset {B : Matrix n n ℝ}
    (hB : B.IsSymm) (x : n) {z : ℝ} (hu : IsUnit (B - z • 1))
    (hgt : ∀ μ ∈ hB.activeEigenvalueFinset x, μ < z) :
    diagResolventEntry B x z < 0 := by
  rw [hB.diagResolventEntry_eq_sum_filter x hu]
  obtain ⟨j₀, hj₀⟩ := exists_eigenvectorBasis_coord_ne_zero hB x
  refine Finset.sum_neg (fun j hj ↦ ?_) ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hbj := (Finset.mem_filter.mp hj).2
  exact div_neg_of_pos_of_neg (sq_pos_of_ne_zero hbj)
    (sub_neg.mpr (hgt _ (hB.mem_activeEigenvalueFinset_iff.mpr ⟨j, hbj, rfl⟩)))

/-- **Elementary Stieltjes strict monotonicity**: for `z₁ < z₂` off the spectrum of `B` with no
active eigenvalue in `[z₁, z₂]`, `diagResolventEntry B x z₁ < diagResolventEntry B x z₂`. -/
theorem IsSymm.diagResolventEntry_lt_of_lt {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {z₁ z₂ : ℝ} (hu₁ : IsUnit (B - z₁ • 1)) (hu₂ : IsUnit (B - z₂ • 1)) (hz : z₁ < z₂)
    (hdisj : ∀ μ ∈ hB.activeEigenvalueFinset x, μ < z₁ ∨ z₂ < μ) :
    diagResolventEntry B x z₁ < diagResolventEntry B x z₂ := by
  let hH := isHermitian_iff_isSymm.mpr hB
  rw [hB.diagResolventEntry_eq_sum_filter x hu₁, hB.diagResolventEntry_eq_sum_filter x hu₂]
  obtain ⟨j₀, hj₀⟩ := exists_eigenvectorBasis_coord_ne_zero hB x
  refine Finset.sum_lt_sum_of_nonempty ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    fun j hj ↦ ?_
  have hbj := (Finset.mem_filter.mp hj).2
  have hinv : (hH.eigenvalues j - z₁)⁻¹ < (hH.eigenvalues j - z₂)⁻¹ := by
    rcases hdisj _ (hB.mem_activeEigenvalueFinset_iff.mpr ⟨j, hbj, rfl⟩) with hlt | hgt
    · have ha : 0 < z₁ - hH.eigenvalues j := sub_pos.mpr hlt
      have hb : z₁ - hH.eigenvalues j < z₂ - hH.eigenvalues j := by linarith
      have hi := (inv_lt_inv₀ (ha.trans hb) ha).mpr hb
      have h1 : (hH.eigenvalues j - z₁)⁻¹ = -(z₁ - hH.eigenvalues j)⁻¹ := by
        rw [← neg_sub z₁, inv_neg]
      have h2 : (hH.eigenvalues j - z₂)⁻¹ = -(z₂ - hH.eigenvalues j)⁻¹ := by
        rw [← neg_sub z₂, inv_neg]
      linarith
    · exact (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)
  simp only [div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv (sq_pos_of_ne_zero hbj)

/-- On every order-connected subset `s ⊆ secularRegSet B x` (in particular on any open interval
contained in `secularRegSet B x`), `secularCoupling B x` is strictly increasing. -/
theorem IsSymm.strictMonoOn_secularCoupling {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n)
    {s : Set ℝ} [Set.OrdConnected s] (hs : s ⊆ secularRegSet B x) :
    StrictMonoOn (secularCoupling B x) s := by
  intro z₁ hz₁ z₂ hz₂ hz
  obtain ⟨hu₁, hg₁⟩ := mem_secularRegSet_iff.mp (hs hz₁)
  obtain ⟨hu₂, hg₂⟩ := mem_secularRegSet_iff.mp (hs hz₂)
  have hIcc : Set.Icc z₁ z₂ ⊆ secularRegSet B x := (‹Set.OrdConnected s›.out hz₁ hz₂).trans hs
  have hdisj : ∀ μ ∈ hB.activeEigenvalueFinset x, μ < z₁ ∨ z₂ < μ := fun μ hμ ↦ by
    by_contra! hm
    obtain ⟨j, _, rfl⟩ := hB.mem_activeEigenvalueFinset_iff.mp hμ
    exact hB.isUnit_sub_smul_iff.mp (mem_secularRegSet_iff.mp (hIcc ⟨hm.1, hm.2⟩)).1 j rfl
  have hlt_g := hB.diagResolventEntry_lt_of_lt x hu₁ hu₂ hz hdisj
  have hcont : ContinuousOn (diagResolventEntry B x) (Set.Icc z₁ z₂) := fun w hw ↦
    (hB.hasDerivAt_diagResolventEntry x
      (mem_secularRegSet_iff.mp (hIcc hw)).1).continuousAt.continuousWithinAt
  rw [secularCoupling_def, secularCoupling_def]
  rcases lt_or_gt_of_ne hg₁ with hg₁_neg | hg₁_pos
  · have hg₂_neg : diagResolventEntry B x z₂ < 0 := by
      rcases lt_or_gt_of_ne hg₂ with h | h
      · exact h
      · obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc hz.le hcont ⟨hg₁_neg.le, h.le⟩
        exact ((mem_secularRegSet_iff.mp (hIcc hw)).2 hgw).elim
    have ha : 0 < -diagResolventEntry B x z₂ := neg_pos.mpr hg₂_neg
    have hb : -diagResolventEntry B x z₂ < -diagResolventEntry B x z₁ := neg_lt_neg hlt_g
    have hi := (inv_lt_inv₀ (ha.trans hb) ha).mpr hb
    have h1 : (-diagResolventEntry B x z₁)⁻¹ = -(diagResolventEntry B x z₁)⁻¹ := inv_neg
    have h2 : (-diagResolventEntry B x z₂)⁻¹ = -(diagResolventEntry B x z₂)⁻¹ := inv_neg
    linarith
  · have hi := (inv_lt_inv₀ (hg₁_pos.trans hlt_g) hg₁_pos).mpr hlt_g
    linarith

private lemma compl_secularRegSet_subset_union {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    (secularRegSet B x)ᶜ ⊆
      Set.range (isHermitian_iff_isSymm.mpr hB).eigenvalues ∪
        {z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z = 0} := fun z hz ↦ by
  by_cases hu : IsUnit (B - z • 1)
  · exact Or.inr ⟨hu, by simpa [mem_secularRegSet_iff, hu] using hz⟩
  · rw [hB.isUnit_sub_smul_iff, not_forall] at hu
    obtain ⟨j, hj⟩ := hu; exact Or.inl ⟨j, not_not.mp hj⟩

private lemma criticalZeros_finite_and_ncard_le {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    {z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z = 0}.Finite ∧
      {z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z = 0}.ncard ≤
        (hB.activeEigenvalueFinset x).card - 1 := by
  let S := hB.activeEigenvalueFinset x
  let m := S.card
  have hm : 0 < m := Finset.card_pos.mpr (hB.activeEigenvalueFinset_nonempty x)
  let s : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  let Z : Set ℝ := {z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z = 0}
  let T : Fin (m - 1) → Set ℝ := fun k ↦ Z ∩ Set.Ioo (s ⟨k.val, by omega⟩) (s ⟨k.val + 1, by omega⟩)
  have hZ_sub : Z ⊆ ⋃ k : Fin (m - 1), T k := by
    intro z ⟨hu, hz0⟩
    have hz_ne : ∀ i : Fin m, s i ≠ z := fun i hi ↦ by
      obtain ⟨j, _, hj⟩ := hB.mem_activeEigenvalueFinset_iff.mp (hi ▸ S.orderEmbOfFin_mem rfl i)
      exact hB.isUnit_sub_smul_iff.mp hu j hj
    have hs0_lt : s ⟨0, hm⟩ < z := (lt_or_gt_of_ne (hz_ne ⟨0, hm⟩)).resolve_right fun hgt ↦ by
      refine (hB.diagResolventEntry_pos_of_lt_activeEigenvalueFinset x hu fun μ hμ ↦ ?_).ne' hz0
      obtain ⟨i, rfl⟩ : μ ∈ Set.range s := by rwa [Finset.range_orderEmbOfFin]
      exact hgt.trans_le (s.monotone (Fin.le_def.mpr (Nat.zero_le i.val)))
    have hz_lt_last : z < s ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      (lt_or_gt_of_ne (hz_ne ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)).resolve_left fun hlt ↦ by
        refine (hB.diagResolventEntry_neg_of_gt_activeEigenvalueFinset x hu fun μ hμ ↦ ?_).ne hz0
        obtain ⟨i, rfl⟩ : μ ∈ Set.range s := by rwa [Finset.range_orderEmbOfFin]
        exact (s.monotone (Fin.le_def.mpr (by dsimp; omega))).trans_lt hlt
    let A : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ s i < z)
    have hA_ne : A.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_lt⟩⟩
    let i₀ : Fin m := A.max' hA_ne
    have hi₀_lt : s i₀ < z := (Finset.mem_filter.mp (A.max'_mem hA_ne)).2
    have hi₀_ne_last : i₀.val < m - 1 := by
      by_contra! hge
      have heq : i₀ = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by ext; dsimp; omega
      exact lt_asymm (heq ▸ hi₀_lt) hz_lt_last
    let i₁ : Fin m := ⟨i₀.val + 1, by omega⟩
    have hz_le_i₁ : z ≤ s i₁ := by
      by_contra! hlt
      have hle := A.le_max' i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [Fin.le_def] at hle; dsimp [i₁] at hle; omega
    exact Set.mem_iUnion.mpr ⟨⟨i₀.val, hi₀_ne_last⟩, ⟨hu, hz0⟩, hi₀_lt,
      lt_of_le_of_ne hz_le_i₁ (hz_ne i₁).symm⟩
  have hT_ss : ∀ k : Fin (m - 1), (T k).Subsingleton := fun k z₁ hz₁ z₂ hz₂ ↦ by
    have hgap : ∀ w₁ w₂ : ℝ, w₁ ∈ T k → w₂ ∈ T k → w₁ < w₂ → False := fun w₁ w₂ hw₁ hw₂ hw ↦ by
      have hdisj : ∀ μ ∈ S, μ < w₁ ∨ w₂ < μ := fun μ hμ ↦ by
        obtain ⟨j, rfl⟩ : μ ∈ Set.range s := by rwa [Finset.range_orderEmbOfFin]
        by_cases hj : j.val ≤ k.val
        · exact Or.inl ((s.monotone (Fin.le_def.mpr hj)).trans_lt hw₁.2.1)
        · exact Or.inr (hw₂.2.2.trans_le (s.monotone (Fin.le_def.mpr (by dsimp; omega))))
      have hlt := hB.diagResolventEntry_lt_of_lt x hw₁.1.1 hw₂.1.1 hw hdisj
      rw [hw₁.1.2, hw₂.1.2] at hlt; exact lt_irrefl 0 hlt
    rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
    · exact (hgap z₁ z₂ hz₁ hz₂ hlt).elim
    · rfl
    · exact (hgap z₂ z₁ hz₂ hz₁ hgt).elim
  have hZ_fin : Z.Finite := (Set.finite_iUnion fun k ↦ (hT_ss k).finite).subset hZ_sub
  refine ⟨hZ_fin, ?_⟩
  let f : Z → Fin (m - 1) := fun z ↦ (Set.mem_iUnion.mp (hZ_sub z.property)).choose
  have hf : Function.Injective f := fun z₁ z₂ heq ↦ by
    have h₁ : z₁.val ∈ T (f z₁) := (Set.mem_iUnion.mp (hZ_sub z₁.property)).choose_spec
    have h₂ : z₂.val ∈ T (f z₁) := heq ▸ (Set.mem_iUnion.mp (hZ_sub z₂.property)).choose_spec
    exact Subtype.ext (hT_ss (f z₁) h₁ h₂)
  have hcard : Nat.card Z ≤ Nat.card (Fin (m - 1)) := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_coe_set_eq, Nat.card_fin] using hcard

/-- **Finiteness of the singular/critical complement**: for every symmetric matrix `B` and site
`x : n`, `(secularRegSet B x)ᶜ` is finite. -/
theorem IsSymm.finite_compl_secularRegSet {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    (secularRegSet B x)ᶜ.Finite :=
  ((Set.finite_range (isHermitian_iff_isSymm.mpr hB).eigenvalues).union
    (criticalZeros_finite_and_ncard_le hB x).1).subset (compl_secularRegSet_subset_union hB x)

/-- **Refined complement cardinality bound**: for symmetric `B` and `x : n`, `(secularRegSet B x)ᶜ`
has at most `|Spec(B)| + (m - 1)` points, where `m = (hB.activeEigenvalueFinset x).card`. -/
theorem IsSymm.ncard_compl_secularRegSet_le_add {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    (secularRegSet B x)ᶜ.ncard ≤
      (Set.range (isHermitian_iff_isSymm.mpr hB).eigenvalues).ncard +
        ((hB.activeEigenvalueFinset x).card - 1) := by
  have hfinE := Set.finite_range (isHermitian_iff_isSymm.mpr hB).eigenvalues
  obtain ⟨hfinZ, hcardZ⟩ := criticalZeros_finite_and_ncard_le hB x
  calc (secularRegSet B x)ᶜ.ncard
      ≤ (Set.range (isHermitian_iff_isSymm.mpr hB).eigenvalues ∪
          {z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z = 0}).ncard :=
        Set.ncard_le_ncard (compl_secularRegSet_subset_union hB x) (hfinE.union hfinZ)
    _ ≤ (Set.range (isHermitian_iff_isSymm.mpr hB).eigenvalues).ncard +
          {z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z = 0}.ncard :=
        Set.ncard_union_le _ _
    _ ≤ (Set.range (isHermitian_iff_isSymm.mpr hB).eigenvalues).ncard +
          ((hB.activeEigenvalueFinset x).card - 1) := Nat.add_le_add_left hcardZ _

/-- **Sharp `2|n| - 1` complement cardinality bound**: for symmetric `B` and `x : n`,
`((secularRegSet B x)ᶜ).ncard ≤ 2 * Fintype.card n - 1`. -/
theorem IsSymm.ncard_compl_secularRegSet_le {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    (secularRegSet B x)ᶜ.ncard ≤ 2 * Fintype.card n - 1 := by
  have hE : (Set.range (isHermitian_iff_isSymm.mpr hB).eigenvalues).ncard ≤ Fintype.card n := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  have hm_pos : 0 < (hB.activeEigenvalueFinset x).card :=
    Finset.card_pos.mpr (hB.activeEigenvalueFinset_nonempty x)
  have hm_le := hB.card_activeEigenvalueFinset_le x
  have hadd := hB.ncard_compl_secularRegSet_le_add x
  omega

/-- **Lebesgue nullity of the singular/critical complement**: for every symmetric matrix `B` and
site `x : n`, `MeasureTheory.volume (secularRegSet B x)ᶜ = 0`. -/
theorem IsSymm.volume_compl_secularRegSet {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) :
    MeasureTheory.volume (secularRegSet B x)ᶜ = 0 :=
  (hB.finite_compl_secularRegSet x).measure_zero MeasureTheory.volume

end ActiveSpectrumAndNullity

end Matrix
