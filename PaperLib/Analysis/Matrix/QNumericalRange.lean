module

public import PaperLib.Analysis.Matrix.CNumericalRange
public import PaperLib.Analysis.Matrix.NumericalRangeTwo

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The $q$-Numerical Range, Scaled $q$-Numerical Range, and Tsing's Convexity Theorem

For $A \in M_{n \times n}(\mathbb{C})$ and $q \in \mathbb{C}$, this module develops the
$q$-numerical range
$W_q(A) = \{\langle y, A x \rangle : \|x\| = \|y\| = 1,\ \langle y, x \rangle = q\}$,
the scaled $q$-numerical range $\Omega_q(A) = q^{-1} W_q(A)$, and the $q$-numerical radius
$w_q(A) = \sup_{z \in W_q(A)} |z|$, together with basic geometry, compactness, affine covariance,
isometric compression, unitary invariance, scalar evaluation, phase-rotation reduction, the rank-one
$C$-numerical-range identification, and Tsing's convexity theorem.

## Main declarations

- `Matrix.qNumericalRange`, `Matrix.scaledQNumericalRange`, `Matrix.qNumericalRadius`,
  `Matrix.qNumericalRange_def`, `Matrix.mem_qNumericalRange_iff`,
  `Matrix.scaledQNumericalRange_def`, `Matrix.mem_scaledQNumericalRange_iff`,
  `Matrix.mem_scaledQNumericalRange_iff_mul_mem`, `Matrix.qNumericalRadius_def`,
  `Matrix.qNumericalRadius_nonneg`.
- `Matrix.qNumericalRange_eq_empty_of_isEmpty`, `Matrix.scaledQNumericalRange_eq_empty_of_isEmpty`,
  `Matrix.qNumericalRadius_of_isEmpty`, `Matrix.qNumericalRange_one_eq_numericalRange`,
  `Matrix.scaledQNumericalRange_one_eq_numericalRange`,
  `Matrix.qNumericalRange_eq_empty_of_one_lt_norm`,
  `Matrix.scaledQNumericalRange_eq_empty_of_one_lt_norm`,
  `Matrix.qNumericalRange_eq_empty_of_card_eq_one`, `Matrix.qNumericalRange_nonempty`,
  `Matrix.scaledQNumericalRange_nonempty`, `Matrix.isCompact_qNumericalRange`,
  `Matrix.isCompact_scaledQNumericalRange`, `Matrix.qNumericalRange_smul_add_smul_one`,
  `Matrix.scaledQNumericalRange_smul_add_smul_one`,
  `Matrix.qNumericalRange_conjTranspose_mul_mul_subset`,
  `Matrix.qNumericalRange_conjTranspose_mul_mul_unitary`,
  `Matrix.scaledQNumericalRange_conjTranspose_mul_mul_unitary`, `Matrix.qNumericalRange_smul_one`,
  `Matrix.scaledQNumericalRange_smul_one`, `Matrix.qNumericalRange_eq_image_norm`,
  `Matrix.scaledQNumericalRange_eq_norm`.
- `Matrix.qRankOneMatrix`, `Matrix.qRankOneMatrix_def`, `Matrix.rank_qRankOneMatrix_eq_one`,
  `Matrix.qNumericalRange_eq_cNumericalRange_of_ne`,
  `Matrix.exists_rank_one_qNumericalRange_eq_cNumericalRange`.
- `Matrix.convex_qNumericalRange`, `Matrix.convex_scaledQNumericalRange`.

## References

* Mohamed Amine Aouichaoui, Ryan O'Loughlin, *Sharp spectral constants for scaled $q$-numerical
  ranges*, arXiv:2608.09866 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace Matrix

/-! ### Private Inner-Product and Orthonormal-Combination Helpers -/

section PrivateHelpers

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by nlinarith [norm_nonneg x]

private lemma norm_eq_one_of_inner_self_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x : E} (h : ⟪x, x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have hre : (⟪x, x⟫_ℂ).re = 1 := by rw [h]; simp
  rw [inner_self_eq_norm_sq_to_K] at hre
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact norm_eq_one_of_sq hre

private lemma inner_self_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x : E} (hx : ‖x‖ = 1) : ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx]; norm_num

private lemma norm_inv_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E} (hv : v ≠ 0) : ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := by
  have hpos := norm_pos_iff.mpr hv
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma inner_inv_smul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : E} (hw : w ≠ 0) : ⟪(‖w‖ : ℂ)⁻¹ • w, w⟫_ℂ = (‖w‖ : ℂ) := by
  have hw_pos := norm_pos_iff.mpr hw
  rw [inner_smul_left, Complex.conj_inv, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  simp [sq, hw_pos.ne']

private lemma norm_smul_add_smul_eq_one {n : Type*} [Fintype n]
    {x u : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x, u⟫_ℂ = 0)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : ‖α • x + β • u‖ = 1 := by
  have hxx := inner_self_of_norm_eq_one hx; have huu := inner_self_of_norm_eq_one hu
  have hux : ⟪u, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxu, map_zero]
  refine norm_eq_one_of_inner_self_eq_one ?_
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hxx, huu, hxu, hux, mul_one, mul_zero, add_zero, zero_add]
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_add, hnorm, Complex.ofReal_one]

private lemma norm_sub_ofReal_smul {n : Type*} [Fintype n] {x y : EuclideanSpace ℂ n}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {t : ℝ} (ht : ‖t‖ ≤ 1) (hyx : ⟪y, x⟫_ℂ = (t : ℂ)) :
    ‖y - (t : ℂ) • x‖ = Real.sqrt (1 - t ^ 2) := by
  have hnn : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (by nlinarith [abs_le.mp (Real.norm_eq_abs t ▸ ht)])
  have hsq : ‖y - (t : ℂ) • x‖ ^ 2 = Real.sqrt (1 - t ^ 2) ^ 2 := by
    rw [@norm_sub_sq ℂ _ _ _ _ y ((t : ℂ) • x), hy, norm_smul, Complex.norm_real, hx, mul_one,
      inner_smul_right, hyx, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
      Real.sq_sqrt hnn, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (y - (t : ℂ) • x), Real.sqrt_nonneg (1 - t ^ 2)]

private lemma inner_conj_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (V : Matrix n m ℂ) (A : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ m) :
    ⟪x, (Vᴴ * A * V).toEuclideanLin y⟫_ℂ =
      ⟪V.toEuclideanLin x, A.toEuclideanLin (V.toEuclideanLin y)⟫_ℂ := by
  rw [Matrix.mul_assoc, toEuclideanLin, toLpLin_mul, toLpLin_mul, LinearMap.comp_apply,
    LinearMap.comp_apply, ← toEuclideanLin, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

private lemma inner_toEuclideanLin_isometry {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) (x y : EuclideanSpace ℂ m) :
    ⟪V.toEuclideanLin x, V.toEuclideanLin y⟫_ℂ = ⟪x, y⟫_ℂ := by
  classical
  simpa [hV, toEuclideanLin, toLpLin_one] using
    (inner_conj_toEuclideanLin V (1 : Matrix n n ℂ) x y).symm

private lemma norm_toEuclideanLin_isometry {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) (x : EuclideanSpace ℂ m) :
    ‖V.toEuclideanLin x‖ = ‖x‖ := by
  have hre := congrArg Complex.re (inner_toEuclideanLin_isometry hV x x)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  nlinarith [norm_nonneg (V.toEuclideanLin x), norm_nonneg x]

private lemma exists_unit_orth {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n)
    (x : EuclideanSpace ℂ n) : ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ⟪x, u⟫_ℂ = 0 := by
  let S := Submodule.span ℂ ({x} : Set (EuclideanSpace ℂ n))
  have hS_le : Module.finrank ℂ S ≤ 1 := (finrank_span_le_card ({x} : Set _)).trans (by simp)
  have hsum := S.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace] at hsum
  obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ Sᗮ)
  refine ⟨(‖(v : EuclideanSpace ℂ n)‖ : ℂ)⁻¹ • (v : EuclideanSpace ℂ n),
    norm_inv_smul_unit fun h ↦ hv_ne (Subtype.ext h), ?_⟩
  rw [inner_smul_right,
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
        (Set.mem_singleton x)) v.property,
    mul_zero]

private lemma inner_toEuclideanLin_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma single_inner_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (a b : n) :
    ⟪EuclideanSpace.single a 1, M.toEuclideanLin (EuclideanSpace.single b 1)⟫_ℂ = M a b := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simp [EuclideanSpace.single, PiLp.ofLp_single, mulVec_single]

end PrivateHelpers

/-! ### Core Definitions and APIs -/

section Defs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The $q$-numerical range `{⟪y, A x⟫_ℂ | ‖x‖ = 1, ‖y‖ = 1, ⟪y, x⟫_ℂ = q}` of `A`. -/
def qNumericalRange (q : ℂ) (A : Matrix n n ℂ) : Set ℂ :=
  {z | ∃ x y : EuclideanSpace ℂ n,
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, x⟫_ℂ = q ∧ ⟪y, A.toEuclideanLin x⟫_ℂ = z}

/-- Definitional expansion of `Matrix.qNumericalRange`. -/
theorem qNumericalRange_def (q : ℂ) (A : Matrix n n ℂ) :
    A.qNumericalRange q = {z | ∃ x y : EuclideanSpace ℂ n,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, x⟫_ℂ = q ∧ ⟪y, A.toEuclideanLin x⟫_ℂ = z} := by rfl

/-- Membership characterization for `Matrix.qNumericalRange`. -/
@[simp, grind =]
theorem mem_qNumericalRange_iff {A : Matrix n n ℂ} {q z : ℂ} :
    z ∈ A.qNumericalRange q ↔ ∃ x y : EuclideanSpace ℂ n,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, x⟫_ℂ = q ∧ ⟪y, A.toEuclideanLin x⟫_ℂ = z := by rfl

/-- The scaled $q$-numerical range `(fun w ↦ q⁻¹ * w) '' A.qNumericalRange q`. -/
def scaledQNumericalRange (q : ℂ) (A : Matrix n n ℂ) : Set ℂ :=
  (fun w ↦ q⁻¹ * w) '' A.qNumericalRange q

/-- Definitional expansion of `Matrix.scaledQNumericalRange`. -/
theorem scaledQNumericalRange_def (q : ℂ) (A : Matrix n n ℂ) :
    A.scaledQNumericalRange q = (fun w ↦ q⁻¹ * w) '' A.qNumericalRange q := by rfl

/-- Membership characterization for `Matrix.scaledQNumericalRange`. -/
@[simp, grind =]
theorem mem_scaledQNumericalRange_iff {A : Matrix n n ℂ} {q z : ℂ} :
    z ∈ A.scaledQNumericalRange q ↔ ∃ w ∈ A.qNumericalRange q, q⁻¹ * w = z := by rfl

/-- For nonzero `q`, `z ∈ A.scaledQNumericalRange q ↔ q * z ∈ A.qNumericalRange q`. -/
theorem mem_scaledQNumericalRange_iff_mul_mem {A : Matrix n n ℂ} {q z : ℂ} (hq : q ≠ 0) :
    z ∈ A.scaledQNumericalRange q ↔ q * z ∈ A.qNumericalRange q := by
  rw [mem_scaledQNumericalRange_iff]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun h ↦ ⟨q * z, h, by rw [inv_mul_cancel_left₀ hq]⟩⟩
  rw [← h, mul_inv_cancel_left₀ hq]; exact hw

/-- The $q$-numerical radius `sSup (norm '' A.qNumericalRange q)` of `A`. -/
def qNumericalRadius (q : ℂ) (A : Matrix n n ℂ) : ℝ := sSup (norm '' A.qNumericalRange q)

/-- Definitional expansion of `Matrix.qNumericalRadius`. -/
theorem qNumericalRadius_def (q : ℂ) (A : Matrix n n ℂ) :
    A.qNumericalRadius q = sSup (norm '' A.qNumericalRange q) := by rfl

/-- The $q$-numerical radius is unconditionally nonnegative. -/
theorem qNumericalRadius_nonneg (q : ℂ) (A : Matrix n n ℂ) : 0 ≤ A.qNumericalRadius q :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

end Defs

/-! ### Basic Geometry, Compactness, Scalar Matrices, and Phase Rotation -/

section BasicGeometry

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- On an empty index type `n`, `A.qNumericalRange q` is empty. -/
@[simp]
theorem qNumericalRange_eq_empty_of_isEmpty [IsEmpty n] (q : ℂ) (A : Matrix n n ℂ) :
    A.qNumericalRange q = ∅ := by
  ext z; simp only [mem_qNumericalRange_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  rintro x _ hx; rw [Subsingleton.elim x 0, norm_zero] at hx; norm_num at hx

/-- On an empty index type `n`, `A.scaledQNumericalRange q` is empty. -/
@[simp]
theorem scaledQNumericalRange_eq_empty_of_isEmpty [IsEmpty n] (q : ℂ) (A : Matrix n n ℂ) :
    A.scaledQNumericalRange q = ∅ := by
  rw [scaledQNumericalRange_def, qNumericalRange_eq_empty_of_isEmpty, image_empty]

/-- On an empty index type `n`, `A.qNumericalRadius q = 0`. -/
@[simp]
theorem qNumericalRadius_of_isEmpty [IsEmpty n] (q : ℂ) (A : Matrix n n ℂ) :
    A.qNumericalRadius q = 0 := by
  rw [qNumericalRadius_def, qNumericalRange_eq_empty_of_isEmpty, image_empty, Real.sSup_empty]

/-- At `q = 1`, `A.qNumericalRange 1 = A.numericalRange`. -/
theorem qNumericalRange_one_eq_numericalRange (A : Matrix n n ℂ) :
    A.qNumericalRange 1 = A.numericalRange := by
  ext z; rw [mem_qNumericalRange_iff, mem_numericalRange_iff]
  refine ⟨fun ⟨x, y, hx, hy, hyx, hz⟩ ↦ ?_,
    fun ⟨x, hx, hz⟩ ↦ ⟨x, x, hx, hx, inner_self_of_norm_eq_one hx, hz⟩⟩
  have hxy : ⟪x, y⟫_ℂ = 1 := by rw [← inner_conj_symm, hyx, map_one]
  have hsq : ‖x - y‖ ^ 2 = 0 := by rw [@norm_sub_sq ℂ _ _ _ _ x y, hx, hy, hxy]; norm_num
  exact ⟨x, hx, by simpa [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))] using hz⟩

/-- At `q = 1`, `A.scaledQNumericalRange 1 = A.numericalRange`. -/
theorem scaledQNumericalRange_one_eq_numericalRange (A : Matrix n n ℂ) :
    A.scaledQNumericalRange 1 = A.numericalRange := by
  rw [scaledQNumericalRange_def, inv_one, qNumericalRange_one_eq_numericalRange]; simp

/-- Outside the closed unit disk (`1 < ‖q‖`), `A.qNumericalRange q = ∅`. -/
theorem qNumericalRange_eq_empty_of_one_lt_norm {q : ℂ} (hq : 1 < ‖q‖) (A : Matrix n n ℂ) :
    A.qNumericalRange q = ∅ := by
  rw [eq_empty_iff_forall_notMem]; rintro z ⟨x, y, hx, hy, hyx, _⟩
  have hcs : ‖q‖ ≤ 1 := by
    calc ‖q‖ = ‖⟪y, x⟫_ℂ‖ := by rw [hyx]
      _ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm y x
      _ = 1 := by rw [hx, hy, mul_one]
  linarith

/-- Outside the closed unit disk (`1 < ‖q‖`), `A.scaledQNumericalRange q = ∅`. -/
theorem scaledQNumericalRange_eq_empty_of_one_lt_norm {q : ℂ} (hq : 1 < ‖q‖) (A : Matrix n n ℂ) :
    A.scaledQNumericalRange q = ∅ := by
  rw [scaledQNumericalRange_def, qNumericalRange_eq_empty_of_one_lt_norm hq, image_empty]

/-- Sharpness witness for dimension `1`: `Fintype.card n = 1 → ‖q‖ < 1 → A.qNumericalRange q = ∅`.
-/
theorem qNumericalRange_eq_empty_of_card_eq_one (hn : Fintype.card n = 1) {q : ℂ} (hq : ‖q‖ < 1)
    (A : Matrix n n ℂ) : A.qNumericalRange q = ∅ := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
  have huniq : ∀ i : n, i = i₀ := (Fintype.card_le_one_iff.mp hn.le · i₀)
  rw [eq_empty_iff_forall_notMem]; rintro z ⟨x, y, hx, hy, hyx, _⟩
  have hnorm_at (v : EuclideanSpace ℂ n) (hv : ‖v‖ = 1) : ‖v i₀‖ = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hsq
    exact norm_eq_one_of_sq hsq.symm
  have hinner : ⟪y, x⟫_ℂ = star (y.ofLp i₀) * x.ofLp i₀ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
      (fun h ↦ absurd (Finset.mem_univ i₀) h), RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hq_norm : ‖q‖ = 1 := by
    rw [← hyx, hinner, norm_mul, norm_star, hnorm_at x hx, hnorm_at y hy, mul_one]
  linarith

/-- Whenever `2 ≤ Fintype.card n` and `‖q‖ ≤ 1`, `(A.qNumericalRange q).Nonempty`. -/
theorem qNumericalRange_nonempty (hn : 2 ≤ Fintype.card n) {q : ℂ} (hq : ‖q‖ ≤ 1)
    (A : Matrix n n ℂ) : (A.qNumericalRange q).Nonempty := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hn
  let e₀ := EuclideanSpace.single (𝕜 := ℂ) i₀ (1 : ℂ)
  let e₁ := EuclideanSpace.single (𝕜 := ℂ) i₁ (1 : ℂ)
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  have he1 : ‖e₁‖ = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, PiLp.inner_apply, hne]
  have hnn : 0 ≤ 1 - ‖q‖ ^ 2 := sub_nonneg.mpr (by nlinarith [norm_nonneg q])
  let x := q • e₀ + (Real.sqrt (1 - ‖q‖ ^ 2) : ℂ) • e₁
  have hx : ‖x‖ = 1 := norm_smul_add_smul_eq_one he0 he1 he01 <| by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]; ring
  have hyx : ⟪e₀, x⟫_ℂ = q := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_of_norm_eq_one he0, he01,
      mul_one, mul_zero, add_zero]
  exact ⟨⟪e₀, A.toEuclideanLin x⟫_ℂ, x, e₀, hx, he0, hyx, rfl⟩

/-- Whenever `2 ≤ Fintype.card n` and `‖q‖ ≤ 1`, `(A.scaledQNumericalRange q).Nonempty`. -/
theorem scaledQNumericalRange_nonempty (hn : 2 ≤ Fintype.card n) {q : ℂ} (hq : ‖q‖ ≤ 1)
    (A : Matrix n n ℂ) : (A.scaledQNumericalRange q).Nonempty := by
  rw [scaledQNumericalRange_def]; exact (A.qNumericalRange_nonempty hn hq).image _

/-- `A.qNumericalRange q` is compact. -/
theorem isCompact_qNumericalRange (q : ℂ) (A : Matrix n n ℂ) : IsCompact (A.qNumericalRange q) := by
  let E := EuclideanSpace ℂ n
  let S : Set (E × E) :=
    (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) ∩ {p : E × E | ⟪p.2, p.1⟫_ℂ = q}
  have hS_compact : IsCompact S :=
    ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).inter_right
      (isClosed_eq (continuous_snd.inner continuous_fst) continuous_const)
  have hcont : Continuous (fun p : E × E ↦ ⟪p.2, A.toEuclideanLin p.1⟫_ℂ) :=
    continuous_snd.inner ((A.toEuclideanLin.continuous_of_finiteDimensional).comp continuous_fst)
  have himg : A.qNumericalRange q = (fun p : E × E ↦ ⟪p.2, A.toEuclideanLin p.1⟫_ℂ) '' S := by
    ext z; simp only [mem_qNumericalRange_iff, mem_image, S, mem_inter_iff, mem_prod,
      Metric.mem_sphere, dist_zero_right, mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨x, y, hx, hy, hyx, hz⟩ ↦ ⟨x, y, ⟨⟨hx, hy⟩, hyx⟩, hz⟩,
      fun ⟨x, y, ⟨⟨hx, hy⟩, hyx⟩, hz⟩ ↦ ⟨x, y, hx, hy, hyx, hz⟩⟩
  rw [himg]; exact hS_compact.image hcont

/-- `A.scaledQNumericalRange q` is compact. -/
theorem isCompact_scaledQNumericalRange (q : ℂ) (A : Matrix n n ℂ) :
    IsCompact (A.scaledQNumericalRange q) := by
  rw [scaledQNumericalRange_def]
  exact (A.isCompact_qNumericalRange q).image (continuous_const.mul continuous_id)

/-- Affine covariance of `Matrix.qNumericalRange`. -/
theorem qNumericalRange_smul_add_smul_one (α β q : ℂ) (A : Matrix n n ℂ) :
    (α • A + β • (1 : Matrix n n ℂ)).qNumericalRange q =
      (fun z ↦ α * z + q * β) '' A.qNumericalRange q := by
  have hval (x y : EuclideanSpace ℂ n) (hyx : ⟪y, x⟫_ℂ = q) :
      ⟪y, (α • A + β • (1 : Matrix n n ℂ)).toEuclideanLin x⟫_ℂ =
        α * ⟪y, A.toEuclideanLin x⟫_ℂ + q * β := by
    rw [map_add, map_smul, map_smul, toEuclideanLin, toLpLin_one, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
      inner_smul_right, inner_smul_right, hyx, mul_comm β q]
  ext w; simp only [mem_qNumericalRange_iff, mem_image]
  exact ⟨fun ⟨x, y, hx, hy, hyx, hw⟩ ↦ ⟨_, ⟨x, y, hx, hy, hyx, rfl⟩, (hval x y hyx).symm.trans hw⟩,
    fun ⟨_, ⟨x, y, hx, hy, hyx, rfl⟩, hw⟩ ↦ ⟨x, y, hx, hy, hyx, (hval x y hyx).trans hw⟩⟩

/-- Affine covariance of `Matrix.scaledQNumericalRange` for nonzero `q`. -/
theorem scaledQNumericalRange_smul_add_smul_one (α β : ℂ) {q : ℂ} (hq : q ≠ 0) (A : Matrix n n ℂ) :
    (α • A + β • (1 : Matrix n n ℂ)).scaledQNumericalRange q =
      (fun z ↦ α * z + β) '' A.scaledQNumericalRange q := by
  rw [scaledQNumericalRange_def, qNumericalRange_smul_add_smul_one, scaledQNumericalRange_def,
    Set.image_image, Set.image_image]
  refine Set.image_congr fun w _ ↦ ?_
  calc q⁻¹ * (α * w + q * β) = α * (q⁻¹ * w) + (q⁻¹ * q) * β := by ring
    _ = α * (q⁻¹ * w) + β := by rw [inv_mul_cancel₀ hq, one_mul]

/-- Isometric compression shrinks `Matrix.qNumericalRange`. -/
theorem qNumericalRange_conjTranspose_mul_mul_subset [Fintype m] [DecidableEq m]
    {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) (q : ℂ) (A : Matrix n n ℂ) :
    (Vᴴ * A * V).qNumericalRange q ⊆ A.qNumericalRange q := by
  rintro z ⟨x, y, hx, hy, hyx, rfl⟩
  exact ⟨V.toEuclideanLin x, V.toEuclideanLin y,
    (norm_toEuclideanLin_isometry hV x).trans hx, (norm_toEuclideanLin_isometry hV y).trans hy,
    (inner_toEuclideanLin_isometry hV y x).trans hyx, (inner_conj_toEuclideanLin V A y x).symm⟩

/-- Unitary similarity preserves `Matrix.qNumericalRange`. -/
theorem qNumericalRange_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (q : ℂ) (A : Matrix n n ℂ) :
    (Uᴴ * A * U).qNumericalRange q = A.qNumericalRange q := by
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  refine Subset.antisymm (qNumericalRange_conjTranspose_mul_mul_subset h1 q A) ?_
  have hrev := qNumericalRange_conjTranspose_mul_mul_subset (V := Uᴴ) (by simpa using h2) q
    (Uᴴ * A * U)
  have hid : (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = A := by
    calc (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by
          simp [conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = A := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  rwa [hid] at hrev

/-- Unitary similarity preserves `Matrix.scaledQNumericalRange`. -/
theorem scaledQNumericalRange_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (q : ℂ) (A : Matrix n n ℂ) :
    (Uᴴ * A * U).scaledQNumericalRange q = A.scaledQNumericalRange q := by
  rw [scaledQNumericalRange_def, qNumericalRange_conjTranspose_mul_mul_unitary hU,
    ← scaledQNumericalRange_def]

/-- For `2 ≤ Fintype.card n` and `‖q‖ ≤ 1`, `(c • 1).qNumericalRange q = {q * c}`. -/
theorem qNumericalRange_smul_one (hn : 2 ≤ Fintype.card n) {q : ℂ} (hq : ‖q‖ ≤ 1) (c : ℂ) :
    (c • (1 : Matrix n n ℂ)).qNumericalRange q = {q * c} := by
  ext z; simp only [mem_qNumericalRange_iff, mem_singleton_iff]; constructor
  · rintro ⟨x, y, _, _, hyx, rfl⟩
    rw [map_smul, toEuclideanLin, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      inner_smul_right, hyx, mul_comm]
  · rintro rfl
    obtain ⟨w, hw⟩ := (c • (1 : Matrix n n ℂ)).qNumericalRange_nonempty hn hq
    obtain ⟨x, y, hx, hy, hyx, hw_eq⟩ := mem_qNumericalRange_iff.mp hw
    have hw_qc : w = q * c := by
      rw [← hw_eq, map_smul, toEuclideanLin, toLpLin_one, LinearMap.smul_apply,
        LinearMap.id_apply, inner_smul_right, hyx, mul_comm]
    exact ⟨x, y, hx, hy, hyx, hw_eq.trans hw_qc⟩

/-- For `2 ≤ Fintype.card n`, `q ≠ 0`, and `‖q‖ ≤ 1`, `(c • 1).scaledQNumericalRange q = {c}`. -/
theorem scaledQNumericalRange_smul_one (hn : 2 ≤ Fintype.card n) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ ≤ 1) (c : ℂ) : (c • (1 : Matrix n n ℂ)).scaledQNumericalRange q = {c} := by
  rw [scaledQNumericalRange_def, qNumericalRange_smul_one hn hq]; ext z
  simp [inv_mul_cancel_left₀ hq0]

/-- Phase-rotation reduction for `Matrix.qNumericalRange` when `q ≠ 0`. -/
theorem qNumericalRange_eq_image_norm {q : ℂ} (hq : q ≠ 0) (A : Matrix n n ℂ) :
    A.qNumericalRange q = (fun w ↦ (q / (‖q‖ : ℂ)) * w) '' A.qNumericalRange (‖q‖ : ℂ) := by
  have hr_pos := norm_pos_iff.mpr hq; let u := q / (‖q‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, Complex.norm_real, div_self hr_pos.ne']
  have hu_conj : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  have hu_mul : u * (‖q‖ : ℂ) = q := div_mul_cancel₀ q (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  ext z; simp only [mem_qNumericalRange_iff, mem_image]; constructor
  · rintro ⟨x, y, hx, hy, hyx, hz⟩
    refine ⟨⟪u • y, A.toEuclideanLin x⟫_ℂ,
      ⟨x, u • y, hx, by rw [norm_smul, hu_norm, hy, mul_one], ?_, rfl⟩, ?_⟩
    · rw [inner_smul_left, ← Complex.star_def, hyx]
      calc star u * q = star u * (u * (‖q‖ : ℂ)) := by rw [hu_mul]
        _ = (star u * u) * (‖q‖ : ℂ) := by ring
        _ = (‖q‖ : ℂ) := by rw [hu_conj, one_mul]
    · rw [inner_smul_left, ← Complex.star_def, hz, ← mul_assoc, mul_comm u (star u), hu_conj,
        one_mul]
  · rintro ⟨_, ⟨x, y, hx, hy, hyx, rfl⟩, rfl⟩
    refine ⟨x, (star u) • y, hx, by rw [norm_smul, norm_star, hu_norm, hy, mul_one], ?_, ?_⟩
    · rw [inner_smul_left, ← Complex.star_def, star_star, hyx, hu_mul]
    · rw [inner_smul_left, ← Complex.star_def, star_star]

/-- Phase-rotation invariance for `Matrix.scaledQNumericalRange` when `q ≠ 0`. -/
theorem scaledQNumericalRange_eq_norm {q : ℂ} (hq : q ≠ 0) (A : Matrix n n ℂ) :
    A.scaledQNumericalRange q = A.scaledQNumericalRange (‖q‖ : ℂ) := by
  rw [scaledQNumericalRange_def, qNumericalRange_eq_image_norm hq, scaledQNumericalRange_def,
    Set.image_image]
  refine Set.image_congr fun w _ ↦ ?_
  calc q⁻¹ * (q / (‖q‖ : ℂ) * w) = (q⁻¹ * q) * ((‖q‖ : ℂ)⁻¹ * w) := by ring
    _ = (‖q‖ : ℂ)⁻¹ * w := by rw [inv_mul_cancel₀ hq, one_mul]

end BasicGeometry

/-! ### Rank-One $C$-Numerical-Range Bridge -/

section CNumericalRangeBridge

section RankOneDef

variable {n : Type*} [DecidableEq n]

/-- The rank-one matrix `Matrix.single i₀ i₀ q + Matrix.single i₁ i₀ (Real.sqrt (1 - ‖q‖ ^ 2))`. -/
def qRankOneMatrix (i₀ i₁ : n) (q : ℂ) : Matrix n n ℂ :=
  Matrix.single i₀ i₀ q + Matrix.single i₁ i₀ (Real.sqrt (1 - ‖q‖ ^ 2) : ℂ)

/-- Definitional expansion of `Matrix.qRankOneMatrix`. -/
theorem qRankOneMatrix_def (i₀ i₁ : n) (q : ℂ) :
    qRankOneMatrix i₀ i₁ q =
      Matrix.single i₀ i₀ q + Matrix.single i₁ i₀ (Real.sqrt (1 - ‖q‖ ^ 2) : ℂ) := by rfl

/-- When `i₀ ≠ i₁` and `‖q‖ ≤ 1`, `qRankOneMatrix i₀ i₁ q` has matrix rank `1`. -/
theorem rank_qRankOneMatrix_eq_one {i₀ i₁ : n} (hne : i₀ ≠ i₁) {q : ℂ} (_hq : ‖q‖ ≤ 1) :
    (qRankOneMatrix i₀ i₁ q).rank = 1 := by
  let C := qRankOneMatrix i₀ i₁ q
  have hcol0_ne : C.col i₀ ≠ 0 := by
    intro h0
    have h0_val : C i₀ i₀ = 0 := congrFun h0 i₀
    have h1_val : C i₁ i₀ = 0 := congrFun h0 i₁
    have hq0 : q = 0 := by
      simpa [C, qRankOneMatrix_def, Matrix.single_apply, hne, hne.symm] using h0_val
    have hs0 : Real.sqrt (1 - ‖q‖ ^ 2) = 0 := Complex.ofReal_injective
      (by simpa [C, qRankOneMatrix_def, Matrix.single_apply, hne, hne.symm] using h1_val)
    rw [hq0, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one] at hs0; norm_num at hs0
  have hspan : Submodule.span ℂ (Set.range C.col) = Submodule.span ℂ {C.col i₀} := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i₀, rfl⟩))
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i₀
    · subst hj; exact Submodule.subset_span rfl
    · have hzero : C.col j = 0 := by
        ext i; simp [C, qRankOneMatrix_def, Matrix.col_apply, Ne.symm hj]
      rw [hzero]; exact Submodule.zero_mem _
  rw [← Matrix.finrank_span_range_col, hspan, finrank_span_singleton hcol0_ne]

end RankOneDef

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_unitary_col_eq {s : Set n} {v : n → EuclideanSpace ℂ n}
    (horth : Orthonormal ℂ (s.domRestrict v)) :
    ∃ U ∈ unitaryGroup n ℂ, ∀ k ∈ s,
      U.toEuclideanLin (EuclideanSpace.single k 1) = v k := by
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let U := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis
  refine ⟨U, (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b, fun k hk ↦ ?_⟩
  have hUb : U.toEuclideanLin (EuclideanSpace.single k 1) = b k := by
    ext i; rw [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, mulVec_single_one]
    simp [U, Module.Basis.toMatrix_apply]
  exact hUb.trans (hb k hk)

/-- **Rank-one $C$-numerical-range identification**: for `i₀ ≠ i₁` and `‖q‖ ≤ 1`,
`A.qNumericalRange q = (qRankOneMatrix i₀ i₁ q).cNumericalRange A`. -/
theorem qNumericalRange_eq_cNumericalRange_of_ne {i₀ i₁ : n} (hne : i₀ ≠ i₁) {q : ℂ}
    (hq : ‖q‖ ≤ 1) (A : Matrix n n ℂ) :
    A.qNumericalRange q = (qRankOneMatrix i₀ i₁ q).cNumericalRange A := by
  have hnn : 0 ≤ 1 - ‖q‖ ^ 2 := sub_nonneg.mpr (by nlinarith [norm_nonneg q])
  let s := Real.sqrt (1 - ‖q‖ ^ 2)
  have htrace (U : Matrix n n ℂ) :
      (qRankOneMatrix i₀ i₁ q * (Uᴴ * A * U)).trace =
        ⟪U.toEuclideanLin (EuclideanSpace.single i₀ 1),
          A.toEuclideanLin (q • U.toEuclideanLin (EuclideanSpace.single i₀ 1) +
            (s : ℂ) • U.toEuclideanLin (EuclideanSpace.single i₁ 1))⟫_ℂ := by
    have h00 : (Uᴴ * A * U) i₀ i₀ = ⟪U.toEuclideanLin (EuclideanSpace.single i₀ 1),
        A.toEuclideanLin (U.toEuclideanLin (EuclideanSpace.single i₀ 1))⟫_ℂ := by
      rw [← inner_conj_toEuclideanLin, single_inner_toEuclideanLin]
    have h01 : (Uᴴ * A * U) i₀ i₁ = ⟪U.toEuclideanLin (EuclideanSpace.single i₀ 1),
        A.toEuclideanLin (U.toEuclideanLin (EuclideanSpace.single i₁ 1))⟫_ℂ := by
      rw [← inner_conj_toEuclideanLin, single_inner_toEuclideanLin]
    rw [qRankOneMatrix_def, Matrix.add_mul, trace_add, trace_single_mul, trace_single_mul,
      smul_eq_mul, smul_eq_mul, h00, h01, map_add, map_smul, map_smul, inner_add_right,
      inner_smul_right, inner_smul_right]
  ext z; rw [mem_qNumericalRange_iff, mem_cNumericalRange_iff_exists_unitary]; constructor
  · rintro ⟨x, y, hx, hy, hyx, rfl⟩; have hyy := inner_self_of_norm_eq_one hy
    by_cases hs0 : s = 0
    · have hq1 : ‖q‖ = 1 := by
        have hsq := Real.sq_sqrt hnn
        rw [show Real.sqrt (1 - ‖q‖ ^ 2) = s from rfl, hs0, zero_pow two_ne_zero] at hsq
        nlinarith [norm_nonneg q]
      have hx_eq : x = q • y := by
        have hdiff : ‖x - q • y‖ ^ 2 = 0 := by
          rw [@norm_sub_sq ℂ _ _ _ _ x (q • y), norm_smul, hy, mul_one, hx, hq1,
            inner_smul_right, ← inner_conj_symm, hyx, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            hq1]; norm_num
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
      have horth : Orthonormal ℂ (({i₀} : Set n).domRestrict fun _ ↦ y) := by
        rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩; subst ha hb
        simpa only [↓reduceIte, Set.domRestrict_apply] using hyy
      obtain ⟨U, hU, hUb⟩ := exists_unitary_col_eq horth
      have hu0 := hUb i₀ (Set.mem_singleton i₀)
      exact ⟨U, hU, by rw [htrace U, hu0, show (s : ℂ) = 0 by simp [hs0], zero_smul, add_zero,
        ← hx_eq]⟩
    · have hs_pos := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      let v₁ := (s : ℂ)⁻¹ • (x - q • y)
      have hv₁_norm : ‖v₁‖ = 1 := by
        have hdiff_sq : ‖x - q • y‖ ^ 2 = s ^ 2 := by
          rw [@norm_sub_sq ℂ _ _ _ _ x (q • y), norm_smul, hy, mul_one, hx, inner_smul_right,
            ← inner_conj_symm, hyx, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            RCLike.re_to_complex, Complex.ofReal_re, Real.sq_sqrt hnn]; ring
        have hdiff : ‖x - q • y‖ = s := by nlinarith [norm_nonneg (x - q • y), hs_pos.le]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hdiff,
          inv_mul_cancel₀ hs_pos.ne']
      have hy_v₁ : ⟪y, v₁⟫_ℂ = 0 := by
        rw [inner_smul_right, inner_sub_right, inner_smul_right, hyx, hyy, mul_one, sub_self,
          mul_zero]
      have hv₁_y : ⟪v₁, y⟫_ℂ = 0 := by rw [← inner_conj_symm, hy_v₁, map_zero]
      have hv₁₁ := inner_self_of_norm_eq_one hv₁_norm
      let v : n → EuclideanSpace ℂ n := fun k ↦ if k = i₀ then y else v₁
      have horth : Orthonormal ℂ (({i₀, i₁} : Set n).domRestrict v) := by
        rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Set.domRestrict_apply]; dsimp only [v]
        by_cases ha0 : a = i₀ <;> by_cases hb0 : b = i₀
        · have heq : a = b := ha0.trans hb0.symm
          simp only [Subtype.mk.injEq, eq_true heq, eq_true ha0, eq_true hb0, ite_true]
          exact hyy
        · have hne_ab : a ≠ b := fun h ↦ hb0 (h.symm.trans ha0)
          simp only [Subtype.mk.injEq, eq_false hne_ab, eq_true ha0, eq_false hb0,
            ite_true, ite_false]
          exact hy_v₁
        · have hne_ab : a ≠ b := fun h ↦ ha0 (h.trans hb0)
          simp only [Subtype.mk.injEq, eq_false hne_ab, eq_false ha0, eq_true hb0,
            ite_true, ite_false]
          exact hv₁_y
        · have ha1 := (Set.mem_insert_iff.mp ha).resolve_left ha0
          have hb1 := (Set.mem_insert_iff.mp hb).resolve_left hb0
          have heq : a = b := ha1.trans hb1.symm
          simp only [Subtype.mk.injEq, eq_true heq, eq_false ha0, eq_false hb0, ite_false, ite_true]
          exact hv₁₁
      obtain ⟨U, hU, hUb⟩ := exists_unitary_col_eq horth
      have hb0 : U.toEuclideanLin (EuclideanSpace.single i₀ 1) = y := by
        simpa [v] using hUb i₀ (by simp)
      have hb1 : U.toEuclideanLin (EuclideanSpace.single i₁ 1) = v₁ := by
        simpa [v, hne.symm] using hUb i₁ (by simp)
      exact ⟨U, hU, by rw [htrace U, hb0, hb1,
        smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), add_sub_cancel]⟩
  · rintro ⟨U, hU, rfl⟩
    have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    let u₀ := U.toEuclideanLin (EuclideanSpace.single i₀ 1)
    let u₁ := U.toEuclideanLin (EuclideanSpace.single i₁ 1)
    have hu0 : ‖u₀‖ = 1 := by rw [norm_toEuclideanLin_isometry hUU]; simp
    have hu1 : ‖u₁‖ = 1 := by rw [norm_toEuclideanLin_isometry hUU]; simp
    have hu01 : ⟪u₀, u₁⟫_ℂ = 0 := by
      rw [inner_toEuclideanLin_isometry hUU]; simp [PiLp.inner_apply, EuclideanSpace.single, hne]
    let x := q • u₀ + (s : ℂ) • u₁
    have hx : ‖x‖ = 1 := norm_smul_add_smul_eq_one hu0 hu1 hu01 <| by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]; ring
    have hyx : ⟪u₀, x⟫_ℂ = q := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_of_norm_eq_one hu0,
        hu01, mul_one, mul_zero, add_zero]
    exact ⟨x, u₀, hx, hu0, hyx, (htrace U).symm⟩

/-- Existential rank-one $C$-numerical-range bridge for `2 ≤ Fintype.card n` and `0 ≤ r ≤ 1`. -/
theorem exists_rank_one_qNumericalRange_eq_cNumericalRange (hn : 2 ≤ Fintype.card n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (A : Matrix n n ℂ) :
    ∃ C : Matrix n n ℂ, C.rank = 1 ∧ A.qNumericalRange (r : ℂ) = C.cNumericalRange A := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hn
  have hnorm : ‖(r : ℂ)‖ ≤ 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  exact ⟨qRankOneMatrix i₀ i₁ (r : ℂ), rank_qRankOneMatrix_eq_one hne hnorm,
    qNumericalRange_eq_cNumericalRange_of_ne hne hnorm A⟩

end CNumericalRangeBridge

/-! ### Tsing's Convexity Theorem -/

section TsingConvexity

private lemma norm_combo_sq_le {u v : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hadd := @norm_add_sq ℂ ℂ _ _ _ (a • u) (b • v); have hsub := @norm_sub_sq ℂ ℂ _ _ _ u v
  have hre : RCLike.re ⟪a • u, b • v⟫_ℂ = a * b * RCLike.re ⟪u, v⟫_ℂ := by
    simp only [Complex.real_smul, RCLike.inner_apply, RCLike.re_to_complex, map_mul,
      Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hre] at hadd
  have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [hadd, hsub]
    have h1 : a = a * (a + b) := by rw [hab, mul_one]
    have h2 : b = b * (a + b) := by rw [hab, mul_one]
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]

private lemma exists_unit_bloch_kernel (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ blochLinear B w = 0 := by
  let L := blochLinear B
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp [finrank_euclideanSpace]
    have hC : Module.finrank ℝ ℂ = 2 := by
      simp [Module.finrank_eq_card_basis Complex.basisOneI]
    have hcod := (Submodule.finrank_le (LinearMap.range L)).trans_eq hC; omega
  obtain ⟨w₀, hw₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hw₀_norm := norm_pos_iff.mpr fun h ↦ hw₀_ne (Subtype.ext h)
  let w : EuclideanSpace ℝ (Fin 3) := ‖(w₀ : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (w₀ : _)
  exact ⟨w, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀_norm),
    inv_mul_cancel₀ hw₀_norm.ne'], by simp [w]⟩

private lemma exists_sphere_mem_of_closedBall_sub_line (b₀ w : EuclideanSpace ℝ (Fin 3))
    (hb₀ : ‖b₀‖ ≤ 1) (hw : ‖w‖ = 1) (c : ℝ) :
    ∃ τ : ℝ, ‖b₀ + τ • w‖ = 1 ∧ 0 ≤ τ * c := by
  have hdisc : 0 ≤ ⟪b₀, w⟫_ℝ ^ 2 + (1 - ‖b₀‖ ^ 2) := by
    have hb_sq : ‖b₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b₀]
    nlinarith [sq_nonneg ⟪b₀, w⟫_ℝ]
  let d := Real.sqrt (⟪b₀, w⟫_ℝ ^ 2 + (1 - ‖b₀‖ ^ 2))
  let τ₁ := -⟪b₀, w⟫_ℝ + d; let τ₂ := -⟪b₀, w⟫_ℝ - d
  have hd_sq : d ^ 2 = ⟪b₀, w⟫_ℝ ^ 2 + (1 - ‖b₀‖ ^ 2) := Real.sq_sqrt hdisc
  have hprod : τ₁ * τ₂ ≤ 0 := by
    rw [show τ₁ * τ₂ = ‖b₀‖ ^ 2 - 1 by dsimp only [τ₁, τ₂]; linear_combination -hd_sq]
    nlinarith [norm_nonneg b₀]
  have hle : τ₂ ≤ τ₁ := by
    dsimp only [τ₁, τ₂]; linarith [Real.sqrt_nonneg (⟪b₀, w⟫_ℝ ^ 2 + (1 - ‖b₀‖ ^ 2))]
  have hnorm (τ : ℝ) (hτ : (τ + ⟪b₀, w⟫_ℝ) ^ 2 = ⟪b₀, w⟫_ℝ ^ 2 + (1 - ‖b₀‖ ^ 2)) :
      ‖b₀ + τ • w‖ = 1 := norm_eq_one_of_sq <| by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
    linarith
  by_cases hc : 0 ≤ c
  · exact ⟨τ₁, hnorm τ₁ (by rw [show τ₁ + ⟪b₀, w⟫_ℝ = d by dsimp only [τ₁]; ring, hd_sq]),
      mul_nonneg (by nlinarith) hc⟩
  · push Not at hc
    exact ⟨τ₂, hnorm τ₂ (by rw [show τ₂ + ⟪b₀, w⟫_ℝ = -d by dsimp only [τ₂]; ring, neg_sq, hd_sq]),
      mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hc.le⟩

private lemma blochMap_surjective_sphere_equiv (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ = 1) :
    ∃ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ blochMap u = p := by
  let q := blochProjEquiv.symm ⟨p, by rw [Metric.mem_sphere, dist_zero_right]; exact hp⟩
  have hq : (blochProjEquiv q : EuclideanSpace ℝ (Fin 3)) = p :=
    congrArg Subtype.val (blochProjEquiv.apply_symm_apply _)
  revert hq; induction q using Projectivization.ind with | h v hv =>
  intro hq; let u := (‖v‖ : ℂ)⁻¹ • v
  have hu := norm_inv_smul_unit hv
  have hu0 : u ≠ 0 := fun h ↦ by
    have h0 : ‖u‖ = 0 := by rw [h, norm_zero]
    linarith [hu, h0]
  have hmk : Projectivization.mk ℂ u hu0 = Projectivization.mk ℂ v hv :=
    (Projectivization.mk_eq_mk_iff' ℂ u v hu0 hv).mpr ⟨(‖v‖ : ℂ)⁻¹, rfl⟩
  exact ⟨u, hu, by rw [← blochProjEquiv_mk hu hu0, hmk]; exact hq⟩

private lemma norm_proj_orth_sq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    ‖A.toEuclideanLin x - ⟪x, A.toEuclideanLin x⟫_ℂ • x‖ ^ 2 =
      ‖A.toEuclideanLin x‖ ^ 2 - ‖⟪x, A.toEuclideanLin x⟫_ℂ‖ ^ 2 := by
  have hinner : ⟪A.toEuclideanLin x, ⟪x, A.toEuclideanLin x⟫_ℂ • x⟫_ℂ =
      (‖⟪x, A.toEuclideanLin x⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_conj, Complex.ofReal_pow]
  rw [@norm_sub_sq ℂ _ _ _ _ (A.toEuclideanLin x) (⟪x, A.toEuclideanLin x⟫_ℂ • x),
    norm_smul, hx, mul_one, hinner]
  simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

private lemma exists_unit_disk_convex_combo {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {r : ℝ} {z₁ z₂ : ℂ}
    {x₁ x₂ : EuclideanSpace ℂ n} (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1)
    (hz₁ : ‖z₁ - (r : ℂ) * ⟪x₁, A.toEuclideanLin x₁⟫_ℂ‖ ≤
      Real.sqrt (1 - r ^ 2) * ‖A.toEuclideanLin x₁ - ⟪x₁, A.toEuclideanLin x₁⟫_ℂ • x₁‖)
    (hz₂ : ‖z₂ - (r : ℂ) * ⟪x₂, A.toEuclideanLin x₂⟫_ℂ‖ ≤
      Real.sqrt (1 - r ^ 2) * ‖A.toEuclideanLin x₂ - ⟪x₂, A.toEuclideanLin x₂⟫_ℂ • x₂‖)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ x₀ : EuclideanSpace ℂ n, ‖x₀‖ = 1 ∧
      ‖(a • z₁ + b • z₂) - (r : ℂ) * ⟪x₀, A.toEuclideanLin x₀⟫_ℂ‖ ≤
        Real.sqrt (1 - r ^ 2) * ‖A.toEuclideanLin x₀ - ⟪x₀, A.toEuclideanLin x₀⟫_ℂ • x₀‖ := by
  let s := Real.sqrt (1 - r ^ 2); have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  let c := ⟪x₁, x₂⟫_ℂ; let u := x₂ - c • x₁; have hx₁_inner := inner_self_of_norm_eq_one hx₁
  by_cases hu0 : u = 0
  · have hx₂_eq : x₂ = c • x₁ := sub_eq_zero.mp hu0
    have hc_norm : ‖c‖ = 1 := by
      have h := congrArg norm hx₂_eq; rwa [hx₂, norm_smul, hx₁, mul_one, eq_comm] at h
    have hc_conj : star c * c = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
      norm_num
    have hinner_eq : ⟪x₂, A.toEuclideanLin x₂⟫_ℂ = ⟪x₁, A.toEuclideanLin x₁⟫_ℂ := by
      rw [hx₂_eq, map_smul, inner_smul_left, inner_smul_right, ← Complex.star_def, ← mul_assoc,
        hc_conj, one_mul]
    have hproj_eq : ‖A.toEuclideanLin x₂ - ⟪x₂, A.toEuclideanLin x₂⟫_ℂ • x₂‖ =
        ‖A.toEuclideanLin x₁ - ⟪x₁, A.toEuclideanLin x₁⟫_ℂ • x₁‖ := by
      rw [hinner_eq]
      conv_lhs => rw [hx₂_eq, map_smul, smul_comm ⟪x₁, A.toEuclideanLin x₁⟫_ℂ c, ← smul_sub]
      rw [norm_smul, hc_norm, one_mul]
    rw [hproj_eq, hinner_eq] at hz₂
    have hball := convex_closedBall ((r : ℂ) * ⟪x₁, A.toEuclideanLin x₁⟫_ℂ)
      (s * ‖A.toEuclideanLin x₁ - ⟪x₁, A.toEuclideanLin x₁⟫_ℂ • x₁‖)
    have hm1 : z₁ ∈ Metric.closedBall ((r : ℂ) * ⟪x₁, A.toEuclideanLin x₁⟫_ℂ)
        (s * ‖A.toEuclideanLin x₁ - ⟪x₁, A.toEuclideanLin x₁⟫_ℂ • x₁‖) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hz₁
    have hm2 : z₂ ∈ Metric.closedBall ((r : ℂ) * ⟪x₁, A.toEuclideanLin x₁⟫_ℂ)
        (s * ‖A.toEuclideanLin x₁ - ⟪x₁, A.toEuclideanLin x₁⟫_ℂ • x₁‖) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hz₂
    have hm := hball hm1 hm2 ha hb hab
    rw [Metric.mem_closedBall, dist_eq_norm] at hm; exact ⟨x₁, hx₁, hm⟩
  · have hu_orth : ⟪x₁, u⟫_ℂ = 0 := by
      dsimp only [u, c]; rw [inner_sub_right, inner_smul_right, hx₁_inner, mul_one, sub_self]
    have hu_pos := norm_pos_iff.mpr hu0; let e₁ := (‖u‖ : ℂ)⁻¹ • u
    have he₁_inner := inner_self_of_norm_eq_one (norm_inv_smul_unit hu0)
    have hx₁_e₁ : ⟪x₁, e₁⟫_ℂ = 0 := by dsimp only [e₁]; rw [inner_smul_right, hu_orth, mul_zero]
    have he₁_x₁ : ⟪e₁, x₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hx₁_e₁, map_zero]
    let V : Matrix n (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then x₁ i else e₁ i
    have hsum_inner (p q : EuclideanSpace ℂ n) :
        ∑ i, (starRingEnd ℂ) (p.ofLp i) * q.ofLp i = ⟪p, q⟫_ℂ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    have hVV : Vᴴ * V = 1 := by
      ext i j; fin_cases i <;> fin_cases j
      · simpa [V, Matrix.mul_apply] using (hsum_inner x₁ x₁).trans hx₁_inner
      · simpa [V, Matrix.mul_apply] using (hsum_inner x₁ e₁).trans hx₁_e₁
      · simpa [V, Matrix.mul_apply] using (hsum_inner e₁ x₁).trans he₁_x₁
      · simpa [V, Matrix.mul_apply] using (hsum_inner e₁ e₁).trans he₁_inner
    have hV_apply (w₀ w₁ : ℂ) : V.toEuclideanLin !₂[w₀, w₁] = w₀ • x₁ + w₁ • e₁ := by
      ext i; simp only [V, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        ↓reduceIte, one_ne_zero, WithLp.ofLp_toLp, cons_val_zero, cons_val_one, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, mul_comm]
    let v₁ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    let v₂ : EuclideanSpace ℂ (Fin 2) := !₂[c, (‖u‖ : ℂ)]
    have hv₁_map : V.toEuclideanLin v₁ = x₁ := by simp [v₁, hV_apply]
    have hv₁_norm : ‖v₁‖ = 1 :=
      norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v₁])
    have hv₂_map : V.toEuclideanLin v₂ = x₂ := by
      rw [hV_apply, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hu_pos.ne') u, add_comm]
      exact sub_add_cancel x₂ (c • x₁)
    have hv₂_norm : ‖v₂‖ = 1 := by rw [← norm_toEuclideanLin_isometry hVV v₂, hv₂_map, hx₂]
    let B := Vᴴ * A * V; let G := Vᴴ * (Aᴴ * A) * V
    let cb := fun p ↦ B.trace / 2 + blochLinear B p
    let qb := fun p ↦ (G.trace / 2 + blochLinear G p).re
    let F : ℂ → EuclideanSpace ℝ (Fin 3) → ℝ := fun w p ↦
      ‖w - (r : ℂ) * cb p‖ ^ 2 + s ^ 2 * ‖cb p‖ ^ 2 - s ^ 2 * qb p
    have hF_eval (w : ℂ) (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1) :
        F w (blochMap v) =
          ‖w - (r : ℂ) * ⟪V.toEuclideanLin v, A.toEuclideanLin (V.toEuclideanLin v)⟫_ℂ‖ ^ 2 -
            s ^ 2 * ‖A.toEuclideanLin (V.toEuclideanLin v) -
              ⟪V.toEuclideanLin v, A.toEuclideanLin (V.toEuclideanLin v)⟫_ℂ •
                V.toEuclideanLin v‖ ^ 2 := by
      have hc_eq : cb (blochMap v) =
          ⟪V.toEuclideanLin v, A.toEuclideanLin (V.toEuclideanLin v)⟫_ℂ := by
        dsimp only [cb]
        rw [← inner_fin_two_eq_trace_div_two_add_blochLinear B hv, inner_conj_toEuclideanLin]
      have hq_eq : qb (blochMap v) = ‖A.toEuclideanLin (V.toEuclideanLin v)‖ ^ 2 := by
        have hG_inner : G.trace / 2 + blochLinear G (blochMap v) =
            ⟪V.toEuclideanLin v, (Aᴴ * A).toEuclideanLin (V.toEuclideanLin v)⟫_ℂ := by
          rw [← inner_fin_two_eq_trace_div_two_add_blochLinear G hv, inner_conj_toEuclideanLin]
        have hAx_sq : (⟪V.toEuclideanLin v, (Aᴴ * A).toEuclideanLin (V.toEuclideanLin v)⟫_ℂ).re =
            ‖A.toEuclideanLin (V.toEuclideanLin v)‖ ^ 2 := by
          rw [toEuclideanLin, toLpLin_mul_same, ← toEuclideanLin, LinearMap.comp_apply,
            toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
            inner_self_eq_norm_sq_to_K, sq]
          simp only [Complex.coe_algebraMap, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
          rw [← sq]
        exact (congrArg Complex.re hG_inner).trans hAx_sq
      dsimp only [F]
      rw [hc_eq, hq_eq, norm_proj_orth_sq A ((norm_toEuclideanLin_isometry hVV v).trans hv)]; ring
    have hF1 : F z₁ (blochMap v₁) ≤ 0 := by
      rw [hF_eval z₁ v₁ hv₁_norm, hv₁_map]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hz₁ 2; rw [mul_pow] at hsq; linarith
    have hF2 : F z₂ (blochMap v₂) ≤ 0 := by
      rw [hF_eval z₂ v₂ hv₂_norm, hv₂_map]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hz₂ 2; rw [mul_pow] at hsq; linarith
    let b₁ := blochMap v₁; let b₂ := blochMap v₂; let b₀ := a • b₁ + b • b₂
    have hb₀_norm : ‖b₀‖ ≤ 1 := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        norm_blochMap_of_norm_eq_one hv₁_norm, norm_blochMap_of_norm_eq_one hv₂_norm,
        mul_one, mul_one, hab]
    have hcb_aff : cb b₀ = a • cb b₁ + b • cb b₂ := by
      have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      dsimp only [cb, b₀]; rw [map_add, map_smul, map_smul]; simp only [Complex.real_smul]
      linear_combination -(B.trace / 2) * hab_c
    have hqb_aff : qb b₀ = a * qb b₁ + b * qb b₂ := by
      dsimp only [qb, b₀]; rw [map_add, map_smul, map_smul]
      simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination -(G.trace / 2).re * hab
    have hFb₀ : F (a • z₁ + b • z₂) b₀ ≤ 0 := by
      have ht1 : ‖(a • z₁ + b • z₂) - (r : ℂ) * cb b₀‖ ^ 2 ≤
          a * ‖z₁ - (r : ℂ) * cb b₁‖ ^ 2 + b * ‖z₂ - (r : ℂ) * cb b₂‖ ^ 2 := by
        rw [show (a • z₁ + b • z₂) - (r : ℂ) * cb b₀ =
            a • (z₁ - (r : ℂ) * cb b₁) + b • (z₂ - (r : ℂ) * cb b₂) by
          rw [hcb_aff]; simp only [Complex.real_smul]; ring]
        exact norm_combo_sq_le ha hb hab
      have ht2 : ‖cb b₀‖ ^ 2 ≤ a * ‖cb b₁‖ ^ 2 + b * ‖cb b₂‖ ^ 2 := by
        rw [hcb_aff]; exact norm_combo_sq_le ha hb hab
      have hs2 := sq_nonneg s
      have hcomb : F (a • z₁ + b • z₂) b₀ ≤ a * F z₁ b₁ + b * F z₂ b₂ := by
        dsimp only [F]; rw [hqb_aff]; nlinarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hF1, mul_nonpos_of_nonneg_of_nonpos hb hF2]
    obtain ⟨w_ker, hw_unit, hLw⟩ := exists_unit_bloch_kernel B
    obtain ⟨τ, hτ_sphere, hτ_sign⟩ :=
      exists_sphere_mem_of_closedBall_sub_line b₀ w_ker hb₀_norm hw_unit (blochLinear G w_ker).re
    obtain ⟨v₀, hv₀_norm, hv₀_map⟩ := blochMap_surjective_sphere_equiv (b₀ + τ • w_ker) hτ_sphere
    have hF_sphere : F (a • z₁ + b • z₂) (blochMap v₀) ≤ 0 := by
      dsimp only [F]
      rw [hv₀_map, show cb (b₀ + τ • w_ker) = cb b₀ by
        dsimp only [cb]; rw [map_add, map_smul, hLw, smul_zero, add_zero],
        show qb (b₀ + τ • w_ker) = qb b₀ + τ * (blochLinear G w_ker).re by
          dsimp only [qb]; rw [map_add, map_smul, Complex.real_smul]; simp [add_assoc]]
      dsimp only [F] at hFb₀; linarith [mul_nonneg (sq_nonneg s) hτ_sign]
    rw [hF_eval (a • z₁ + b • z₂) v₀ hv₀_norm] at hF_sphere
    let x₀ := V.toEuclideanLin v₀
    have hsq_le : ‖(a • z₁ + b • z₂) - (r : ℂ) * ⟪x₀, A.toEuclideanLin x₀⟫_ℂ‖ ^ 2 ≤
        (s * ‖A.toEuclideanLin x₀ - ⟪x₀, A.toEuclideanLin x₀⟫_ℂ • x₀‖) ^ 2 := by
      rw [mul_pow]; linarith
    exact ⟨x₀, by rw [norm_toEuclideanLin_isometry hVV, hv₀_norm],
      le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hs_nn (norm_nonneg _)) hsq_le⟩

private lemma exists_unit_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 1 ≤ Fintype.card n) (A : Matrix n n ℂ) :
    ∃ (x₁ : EuclideanSpace ℂ n) (μ : ℂ), ‖x₁‖ = 1 ∧ A.toEuclideanLin x₁ = μ • x₁ := by
  have hdeg : A.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (charpoly_monic A).ne_zero, charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨μ, hμ⟩ := (IsAlgClosed.splits A.charpoly).exists_eval_eq_zero hdeg
  rw [eval_charpoly] at hμ
  have hneg : scalar n μ - A = -(A - μ • (1 : Matrix n n ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, mul_eq_zero] at hμ
  have hdet : (A - μ • (1 : Matrix n n ℂ)).det = 0 :=
    hμ.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = μ • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv0; exact hv0
  let x_raw : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx_ne : x_raw ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  let x₁ := (‖x_raw‖ : ℂ)⁻¹ • x_raw
  have hAx₁ : A.toEuclideanLin x₁ = μ • x₁ := by
    rw [map_smul, show A.toEuclideanLin x_raw = μ • x_raw from by
      ext i; simpa [x_raw, toLpLin_apply] using congrFun hAv i, smul_comm]
  exact ⟨x₁, μ, norm_inv_smul_unit hx_ne, hAx₁⟩

private lemma qNumericalRange_mem_of_boundary_circle {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (A : Matrix n n ℂ)
    {z : ℂ} {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1)
    (heq : ‖z - (r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ‖ =
      Real.sqrt (1 - r ^ 2) * ‖A.toEuclideanLin x - ⟪x, A.toEuclideanLin x⟫_ℂ • x‖) :
    z ∈ A.qNumericalRange (r : ℂ) := by
  let s := Real.sqrt (1 - r ^ 2); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hxx := inner_self_of_norm_eq_one hx
  let μ₀ := ⟪x, A.toEuclideanLin x⟫_ℂ; let w := A.toEuclideanLin x - μ₀ • x
  have hAx_decomp : A.toEuclideanLin x = μ₀ • x + w := by dsimp only [w]; abel
  have hxw : ⟪x, w⟫_ℂ = 0 := by
    dsimp only [w, μ₀]; rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self]
  have hwx : ⟪w, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxw, map_zero]
  have hnorm_rs : ‖(r : ℂ)‖ ^ 2 + ‖(s : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0,
      Real.norm_of_nonneg hs_pos.le, Real.sq_sqrt (by nlinarith)]; ring
  by_cases hw0 : w = 0
  · rw [show A.toEuclideanLin x - ⟪x, A.toEuclideanLin x⟫_ℂ • x = w from rfl, hw0, norm_zero,
      mul_zero, norm_eq_zero, sub_eq_zero] at heq
    obtain ⟨u, hu, hxu⟩ := exists_unit_orth hn x
    have hux : ⟪u, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxu, map_zero]
    let y := (r : ℂ) • x + (s : ℂ) • u
    have hyx : ⟪y, x⟫_ℂ = (r : ℂ) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, hxx, hux,
        mul_one, mul_zero, add_zero]
    exact mem_qNumericalRange_iff.mpr ⟨x, y, hx, norm_smul_add_smul_eq_one hx hu hxu hnorm_rs,
      hyx, by rw [hAx_decomp, hw0, add_zero, inner_smul_right, hyx, mul_comm, heq]⟩
  · have hw_pos := norm_pos_iff.mpr hw0; let u := (‖w‖ : ℂ)⁻¹ • w
    have hux : ⟪u, x⟫_ℂ = 0 := by dsimp only [u]; rw [inner_smul_left, hwx, mul_zero]
    have hxu : ⟪x, u⟫_ℂ = 0 := by rw [← inner_conj_symm, hux, map_zero]
    let denom := s * ‖w‖; have hdenom_pos : 0 < denom := mul_pos hs_pos hw_pos
    let ζ := (z - (r : ℂ) * μ₀) / (denom : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdenom_pos.le, heq,
        div_self hdenom_pos.ne']
    let y := (r : ℂ) • x + ((s : ℂ) * star ζ) • u
    have hyx : ⟪y, x⟫_ℂ = (r : ℂ) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, hxx, hux,
        mul_one, mul_zero, add_zero]
    have hyAx : ⟪y, A.toEuclideanLin x⟫_ℂ = z := by
      rw [hAx_decomp, inner_add_right, inner_smul_right, hyx, mul_comm μ₀ (r : ℂ),
        show ⟪y, w⟫_ℂ = ((s : ℂ) * ζ) * (‖w‖ : ℂ) by
          rw [inner_add_left, inner_smul_left, inner_smul_left, hxw, mul_zero, zero_add, map_mul,
            Complex.conj_ofReal, ← Complex.star_def, star_star, inner_inv_smul_self hw0, mul_comm]]
      have hζ_mul : ζ * (denom : ℂ) = z - (r : ℂ) * μ₀ :=
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hdenom_pos.ne')
      calc (r : ℂ) * μ₀ + (s : ℂ) * ζ * (‖w‖ : ℂ) = (r : ℂ) * μ₀ + ζ * (denom : ℂ) := by
            dsimp only [denom]; push_cast; ring
        _ = z := by rw [hζ_mul]; ring
    exact mem_qNumericalRange_iff.mpr ⟨x, y, hx, norm_smul_add_smul_eq_one hx
      (norm_inv_smul_unit hw0) hxu (by simpa [norm_mul, norm_star, hζ_norm] using hnorm_rs),
      hyx, hyAx⟩

private lemma exists_qNumericalRange_of_disk_le {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (A : Matrix n n ℂ)
    {z : ℂ} {x₀ : EuclideanSpace ℂ n} (hx₀ : ‖x₀‖ = 1)
    (hdisk : ‖z - (r : ℂ) * ⟪x₀, A.toEuclideanLin x₀⟫_ℂ‖ ≤
      Real.sqrt (1 - r ^ 2) * ‖A.toEuclideanLin x₀ - ⟪x₀, A.toEuclideanLin x₀⟫_ℂ • x₀‖) :
    z ∈ A.qNumericalRange (r : ℂ) := by
  let s := Real.sqrt (1 - r ^ 2)
  obtain ⟨x₁_raw, μ, hx₁_raw, hAx₁_raw⟩ :=
    exists_unit_eigenvector (by omega : 1 ≤ Fintype.card n) A
  let x₁ := if 0 ≤ (⟪x₀, x₁_raw⟫_ℂ).re then x₁_raw else -x₁_raw
  have hx₁ : ‖x₁‖ = 1 := by by_cases hre : 0 ≤ (⟪x₀, x₁_raw⟫_ℂ).re <;> simp [x₁, hre, hx₁_raw]
  have hAx₁ : A.toEuclideanLin x₁ = μ • x₁ := by
    by_cases hre : 0 ≤ (⟪x₀, x₁_raw⟫_ℂ).re <;> simp [x₁, hre, hAx₁_raw, map_neg, smul_neg]
  have hre_nonneg : 0 ≤ (⟪x₀, x₁⟫_ℂ).re := by
    by_cases hre : 0 ≤ (⟪x₀, x₁_raw⟫_ℂ).re
    · simp [x₁, hre]
    · simp only [x₁, hre, ↓reduceIte, inner_neg_right, Complex.neg_re]; linarith
  let pathRaw : ℝ → EuclideanSpace ℂ n := fun t ↦ ((1 - t : ℝ) : ℂ) • x₀ + (t : ℂ) • x₁
  have hpathRaw_cont : Continuous pathRaw :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
  have hpathRaw_norm_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖pathRaw t‖ := fun t ht ↦ by
    have hre_inner : RCLike.re ⟪((1 - t : ℝ) : ℂ) • x₀, (t : ℂ) • x₁⟫_ℂ =
        (1 - t) * t * (⟪x₀, x₁⟫_ℂ).re := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have hsq : 1 / 2 ≤ ‖pathRaw t‖ ^ 2 := by
      rw [@norm_add_sq ℂ _ _ _ _ (((1 - t : ℝ) : ℂ) • x₀) ((t : ℂ) • x₁), norm_smul, norm_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1, hx₀, hx₁, mul_one, mul_one, hre_inner]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) hre_nonneg,
        sq_nonneg (2 * t - 1)]
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hsq; linarith
  let γ : ℝ → EuclideanSpace ℂ n := fun t ↦ (‖pathRaw t‖ : ℂ)⁻¹ • pathRaw t
  have hγ_contOn : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    dsimp only [γ]
    exact ((Complex.continuous_ofReal.comp hpathRaw_cont.norm).continuousOn.inv₀
      fun t ht ↦ Complex.ofReal_ne_zero.mpr (hpathRaw_norm_pos t ht).ne').smul
      hpathRaw_cont.continuousOn
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1 := fun t ht ↦ by
    have hp := hpathRaw_norm_pos t ht
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  let g : EuclideanSpace ℂ n → ℝ := fun x ↦
    ‖z - (r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ‖ -
      s * ‖A.toEuclideanLin x - ⟪x, A.toEuclideanLin x⟫_ℂ • x‖
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x : EuclideanSpace ℂ n ↦ ⟪x, A.toEuclideanLin x⟫_ℂ) :=
      continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional
    exact (continuous_const.sub (continuous_const.mul h1)).norm.sub
      (continuous_const.mul (A.toEuclideanLin.continuous_of_finiteDimensional.sub
        (h1.smul continuous_id)).norm)
  have hg0 : g (γ 0) ≤ 0 := by
    rw [show γ 0 = x₀ by simp [γ, pathRaw, hx₀]]; dsimp only [g]; linarith
  have hg1 : 0 ≤ g (γ 1) := by
    rw [show γ 1 = x₁ by simp [γ, pathRaw, hx₁]]
    have hvan : A.toEuclideanLin x₁ - ⟪x₁, A.toEuclideanLin x₁⟫_ℂ • x₁ = 0 := by
      rw [hAx₁, inner_smul_right, inner_self_of_norm_eq_one hx₁, mul_one, sub_self]
    dsimp only [g]; rw [hvan, norm_zero, mul_zero, sub_zero]; exact norm_nonneg _
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc zero_le_one (hg_cont.comp_continuousOn hγ_contOn) ⟨hg0, hg1⟩
  exact qNumericalRange_mem_of_boundary_circle hn hr0 hr1 A (hγ_norm t₀ ht₀_mem)
    (sub_eq_zero.mp ht₀_eq)

private lemma convex_qNumericalRange_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (A : Matrix n n ℂ) :
    Convex ℝ (A.qNumericalRange (r : ℂ)) := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
  obtain ⟨x₁, y₁, hx₁, hy₁, hyx₁, rfl⟩ := mem_qNumericalRange_iff.mp hz₁
  obtain ⟨x₂, y₂, hx₂, hy₂, hyx₂, rfl⟩ := mem_qNumericalRange_iff.mp hz₂
  let s := Real.sqrt (1 - r ^ 2)
  have hdisk_of (x y : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
      (hyx : ⟪y, x⟫_ℂ = (r : ℂ)) :
      ‖⟪y, A.toEuclideanLin x⟫_ℂ - (r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ‖ ≤
        s * ‖A.toEuclideanLin x - ⟪x, A.toEuclideanLin x⟫_ℂ • x‖ := by
    have hy_orth : ⟪y - (r : ℂ) • x, x⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, hyx,
        inner_self_of_norm_eq_one hx, mul_one, sub_self]
    have hy_diff := norm_sub_ofReal_smul hx hy (by simpa [Real.norm_of_nonneg hr0] using hr1.le) hyx
    have hval : ⟪y, A.toEuclideanLin x⟫_ℂ - (r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ =
        ⟪y - (r : ℂ) • x, A.toEuclideanLin x - ⟪x, A.toEuclideanLin x⟫_ℂ • x⟫_ℂ := by
      calc ⟪y, A.toEuclideanLin x⟫_ℂ - (r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ
          = ⟪y, A.toEuclideanLin x⟫_ℂ - (r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ -
              ⟪x, A.toEuclideanLin x⟫_ℂ * ⟪y - (r : ℂ) • x, x⟫_ℂ := by
            rw [hy_orth, mul_zero, sub_zero]
        _ = ⟪y - (r : ℂ) • x, A.toEuclideanLin x - ⟪x, A.toEuclideanLin x⟫_ℂ • x⟫_ℂ := by
            simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
              Complex.conj_ofReal]
    rw [hval, show s = Real.sqrt (1 - r ^ 2) from rfl, ← hy_diff]; exact norm_inner_le_norm _ _
  obtain ⟨x₀, hx₀, hdisk₀⟩ := exists_unit_disk_convex_combo A hx₁ hx₂
    (hdisk_of x₁ y₁ hx₁ hy₁ hyx₁) (hdisk_of x₂ y₂ hx₂ hy₂ hyx₂) ha hb hab
  exact exists_qNumericalRange_of_disk_le hn hr0 hr1 A hx₀ hdisk₀

/-- **Tsing's convexity theorem**: `A.qNumericalRange q` is convex over `ℝ` for all `q, A`. -/
theorem convex_qNumericalRange {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℂ) (A : Matrix n n ℂ) : Convex ℝ (A.qNumericalRange q) := by
  by_cases hgt : 1 < ‖q‖
  · rw [qNumericalRange_eq_empty_of_one_lt_norm hgt]; exact convex_empty
  · push Not at hgt; by_cases h1 : ‖q‖ = 1
    · have hq0 : q ≠ 0 := fun h ↦ by simp [h] at h1
      rw [qNumericalRange_eq_image_norm hq0, show (‖q‖ : ℂ) = 1 by simp [h1],
        qNumericalRange_one_eq_numericalRange]
      exact (convex_numericalRange A).linear_image
        { toFun := fun w ↦ (q / 1) * w, map_add' := fun u v ↦ by ring,
          map_smul' := fun c u ↦ by simp [Complex.real_smul]; ring }
    · have hlt : ‖q‖ < 1 := lt_of_le_of_ne hgt h1
      by_cases hn2 : 2 ≤ Fintype.card n
      · by_cases hq0 : q = 0
        · rw [hq0, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
          exact convex_qNumericalRange_ofReal hn2 le_rfl zero_lt_one A
        · rw [qNumericalRange_eq_image_norm hq0]
          exact (convex_qNumericalRange_ofReal hn2 (norm_nonneg q) hlt A).linear_image
            { toFun := fun w ↦ (q / (‖q‖ : ℂ)) * w, map_add' := fun u v ↦ by ring,
              map_smul' := fun c u ↦ by simp [Complex.real_smul]; ring }
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Fintype.card n ≤ 1) with h0 | h1c
        · have : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
          rw [qNumericalRange_eq_empty_of_isEmpty]; exact convex_empty
        · rw [qNumericalRange_eq_empty_of_card_eq_one h1c hlt]; exact convex_empty

/-- **Tsing's convexity theorem (scaled form)**: `A.scaledQNumericalRange q` is convex. -/
theorem convex_scaledQNumericalRange {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℂ) (A : Matrix n n ℂ) : Convex ℝ (A.scaledQNumericalRange q) := by
  rw [scaledQNumericalRange_def]
  exact (convex_qNumericalRange q A).linear_image
    { toFun := fun w ↦ q⁻¹ * w, map_add' := fun u v ↦ by ring,
      map_smul' := fun c u ↦ by simp [Complex.real_smul]; ring }

end TsingConvexity

end Matrix
