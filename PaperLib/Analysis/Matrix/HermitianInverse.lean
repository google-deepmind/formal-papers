module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Positive-Definite Inverse Spectral Bounds, Weyl Stability, and Quadratic-Form Perturbation

For finite Hermitian matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`) on a nonempty index type `n`, this
module develops extreme eigenvalues (`IsHermitian.minEigenvalue`, `IsHermitian.maxEigenvalue`),
positive-definite inverse spectral formulas, Weyl and entrywise perturbation bounds, quantitative
resolvent stability, quadratic-form perturbation algebra, and exact `2 × 2` trace–determinant
eigenvalue formulas with sharp `Fin 2` witnesses.

## Main declarations

- `IsHermitian.minEigenvalue`, `IsHermitian.maxEigenvalue`: extremal `sInf`/`sSup`, negation,
  zero/identity values, `posSemidef_iff_minEigenvalue_nonneg`, `posDef_iff_minEigenvalue_pos`,
  `l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue`, `PosSemidef.l2_opNorm_eq_maxEigenvalue`,
  and two-sided Hermitian/real quadratic-form bounds.
- `PosDef.eigenvalues₀_inv`, `PosDef.eigenvaluesInc_inv`, `PosDef.maxEigenvalue_inv`,
  `PosDef.minEigenvalue_inv`, `PosDef.l2_opNorm_inv_eq_inv_minEigenvalue`,
  `PosDef.norm_toEuclideanLin_inv_le`, `PosDef.l2_opNorm_mul_l2_opNorm_inv`,
  `PosDef.inv_quadratic_bounds`, `PosDef.inv_dotProduct_bounds` (reusing `PosDef.isUnit`,
  `PosDef.inv`).
- `l2_opNorm_le_card_mul_of_entry_le`, `l2_opNorm_le_card_mul_sup'_entry`,
  `IsHermitian.le_minEigenvalue_add`, `IsHermitian.maxEigenvalue_add_le`,
  `IsHermitian.max_abs_minEigenvalue_sub_eq_l2_opNorm`,
  `IsHermitian.abs_minEigenvalue_sub_le_l2_opNorm`,
  `IsHermitian.abs_maxEigenvalue_sub_le_l2_opNorm`, and entrywise `sup'` / uniform `ε` corollaries.
- `inv_sub_inv_eq`, `inv_sub_inv_eq_right`, `l2_opNorm_inv_sub_inv_le`,
  `abs_inv_sub_inv_le_of_abs_sub_le`, `mul_le_abs_sub_of_abs_inv_sub_ge`,
  `PosDef.posDef_of_l2_opNorm_sub_le`, `PosDef.abs_inv_minEigenvalue_sub_le`,
  `PosDef.l2_opNorm_inv_sub_inv_le`, `PosDef.inv_perturbation_le_div`,
  `PosDef.mul_minEigenvalue_le_of_inv_sub_ge`.
- `inner_sub_inner_telescoping`, `norm_inner_sub_inner_le_{left,right,symm}`,
  `PosDef.norm_inner_inv_sub_inner_inv_le_{left,right}`,
  `PosDef.abs_dotProduct_inv_sub_le_{left,right}`.
- `IsHermitian.{add,mul}_eigenvalues_fin_two`, `IsHermitian.{min,max}Eigenvalue_fin_two`,
  `IsHermitian.posDef_fin_two_iff_trace_pos_and_det_pos`,
  `det_div_trace_le_minEigenvalue_of_isSymm`, `minEigenvalue_le_two_mul_det_div_trace_of_isSymm`,
  and four `Fin 2` witnesses.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### Extreme Eigenvalues of Hermitian Matrices -/

section ExtremeEigenvalues

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]

/-- The smallest real eigenvalue of a Hermitian matrix on a nonempty finite index type. -/
noncomputable def IsHermitian.minEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩

/-- The largest real eigenvalue of a Hermitian matrix on a nonempty finite index type. -/
noncomputable def IsHermitian.maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩

theorem IsHermitian.minEigenvalue_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minEigenvalue = hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by rfl

theorem IsHermitian.maxEigenvalue_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.maxEigenvalue = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

theorem IsHermitian.minEigenvalue_eq_eigenvalues₀_last {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minEigenvalue =
      hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [minEigenvalue_def, eigenvaluesInc_def]; exact congrArg hA.eigenvalues₀ (Fin.ext (by simp))

theorem IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.maxEigenvalue =
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [maxEigenvalue_def, eigenvaluesInc_def]
  exact congrArg hA.eigenvalues₀ (Fin.ext (by
    simp only [Fin.val_rev]; have := Fintype.card_pos (α := n); omega))

theorem IsHermitian.minEigenvalue_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl

theorem IsHermitian.minEigenvalue_le_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.minEigenvalue ≤ hA.eigenvalues₀ i := by
  rw [minEigenvalue_eq_eigenvalues₀_last]
  exact hA.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := i.isLt; omega)

theorem IsHermitian.eigenvalues₀_le_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ hA.maxEigenvalue := by
  rw [maxEigenvalue_def]; exact hA.eigenvalues₀_antitone (Fin.zero_le i)

theorem IsHermitian.minEigenvalue_le_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.minEigenvalue ≤ hA.eigenvaluesInc i :=
  hA.minEigenvalue_le_eigenvalues₀ i.rev

theorem IsHermitian.eigenvaluesInc_le_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvaluesInc i ≤ hA.maxEigenvalue :=
  hA.eigenvalues₀_le_maxEigenvalue i.rev

theorem IsHermitian.minEigenvalue_le_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    hA.minEigenvalue ≤ hA.eigenvalues i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← Equiv.apply_symm_apply e i, hA.eigenvalues_apply_equivOfCardEq]
  exact hA.minEigenvalue_le_eigenvalues₀ (e.symm i)

theorem IsHermitian.eigenvalues_le_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ hA.maxEigenvalue := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← Equiv.apply_symm_apply e i, hA.eigenvalues_apply_equivOfCardEq]
  exact hA.eigenvalues₀_le_maxEigenvalue (e.symm i)

theorem IsHermitian.isLeast_range_eigenvalues_minEigenvalue {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : IsLeast (Set.range hA.eigenvalues) hA.minEigenvalue :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  ⟨⟨e ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
      by rw [hA.eigenvalues_apply_equivOfCardEq, minEigenvalue_eq_eigenvalues₀_last]⟩,
    fun _ ⟨i, hi⟩ ↦ hi ▸ hA.minEigenvalue_le_eigenvalues i⟩

theorem IsHermitian.isGreatest_range_eigenvalues_maxEigenvalue {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : IsGreatest (Set.range hA.eigenvalues) hA.maxEigenvalue :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  ⟨⟨e ⟨0, Fintype.card_pos⟩, by rw [hA.eigenvalues_apply_equivOfCardEq, maxEigenvalue_def]⟩,
    fun _ ⟨i, hi⟩ ↦ hi ▸ hA.eigenvalues_le_maxEigenvalue i⟩

theorem IsHermitian.minEigenvalue_eq_sInf_range {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minEigenvalue = sInf (Set.range hA.eigenvalues) :=
  hA.isLeast_range_eigenvalues_minEigenvalue.csInf_eq.symm

theorem IsHermitian.maxEigenvalue_eq_sSup_range {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.maxEigenvalue = sSup (Set.range hA.eigenvalues) :=
  hA.isGreatest_range_eigenvalues_maxEigenvalue.csSup_eq.symm

theorem IsHermitian.minEigenvalue_le_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minEigenvalue ≤ hA.maxEigenvalue := hA.minEigenvalue_le_eigenvalues₀ ⟨0, Fintype.card_pos⟩

@[simp, grind =] theorem IsHermitian.minEigenvalue_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.neg.minEigenvalue = -hA.maxEigenvalue := by
  rw [minEigenvalue_def, hA.eigenvaluesInc_neg, maxEigenvalue_eq_eigenvaluesInc_last]
  exact congrArg (fun j ↦ -hA.eigenvaluesInc j) (Fin.ext (by simp))

@[simp, grind =] theorem IsHermitian.maxEigenvalue_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.neg.maxEigenvalue = -hA.minEigenvalue := by
  have h := hA.neg.minEigenvalue_neg
  rw [hA.neg.neg.minEigenvalue_congr (neg_neg A) hA] at h; linarith

omit [Nonempty n] in
private lemma eigenvalues_one_eq_one (i : n) :
    (isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).eigenvalues i = 1 := by
  have hI : (1 : Matrix n n 𝕜).IsHermitian := isHermitian_one
  have hv := hI.mulVec_eigenvectorBasis i; rw [one_mulVec] at hv
  have hne : (hI.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have := hI.eigenvectorBasis.norm_eq_one i
    rw [show hI.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at this
    exact zero_ne_one this
  exact (smul_left_injective ℝ hne (by simpa only [one_smul] using hv)).symm

@[simp, grind =] theorem IsHermitian.minEigenvalue_zero :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).minEigenvalue = 0 :=
  let hZ : (0 : Matrix n n 𝕜).IsHermitian := isHermitian_zero
  let ⟨i, hi⟩ := hZ.isLeast_range_eigenvalues_minEigenvalue.1
  hi.symm.trans (by rw [hZ.eigenvalues_eq_zero_iff.mpr rfl]; rfl)

@[simp, grind =] theorem IsHermitian.maxEigenvalue_zero :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).maxEigenvalue = 0 :=
  let hZ : (0 : Matrix n n 𝕜).IsHermitian := isHermitian_zero
  let ⟨i, hi⟩ := hZ.isGreatest_range_eigenvalues_maxEigenvalue.1
  hi.symm.trans (by rw [hZ.eigenvalues_eq_zero_iff.mpr rfl]; rfl)

@[simp, grind =] theorem IsHermitian.minEigenvalue_one :
    (isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).minEigenvalue = 1 :=
  let ⟨i, hi⟩ := (isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian)
    |>.isLeast_range_eigenvalues_minEigenvalue.1
  hi.symm.trans (eigenvalues_one_eq_one i)

@[simp, grind =] theorem IsHermitian.maxEigenvalue_one :
    (isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).maxEigenvalue = 1 :=
  let ⟨i, hi⟩ := (isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian)
    |>.isGreatest_range_eigenvalues_maxEigenvalue.1
  hi.symm.trans (eigenvalues_one_eq_one i)

/-- A Hermitian matrix on a nonempty index type is positive semidefinite iff `0 ≤ minEigenvalue`. -/
theorem IsHermitian.posSemidef_iff_minEigenvalue_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔ 0 ≤ hA.minEigenvalue := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  exact ⟨fun h ↦ let ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1; hi ▸ h i,
    fun h i ↦ h.trans (hA.minEigenvalue_le_eigenvalues i)⟩

/-- A Hermitian matrix on a nonempty index type is positive definite iff `0 < minEigenvalue`. -/
theorem IsHermitian.posDef_iff_minEigenvalue_pos {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔ 0 < hA.minEigenvalue := by
  rw [hA.posDef_iff_eigenvalues_pos]
  exact ⟨fun h ↦ let ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1; hi ▸ h i,
    fun h i ↦ h.trans_le (hA.minEigenvalue_le_eigenvalues i)⟩

theorem PosDef.minEigenvalue_pos {A : Matrix n n 𝕜} (hA : A.PosDef) :
    0 < hA.isHermitian.minEigenvalue := hA.isHermitian.posDef_iff_minEigenvalue_pos.mp hA

/-- Euclidean operator norm of a Hermitian matrix: `‖A‖ = max |λ_min(A)| |λ_max(A)|`. -/
theorem IsHermitian.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : ‖A‖ = max |hA.minEigenvalue| |hA.maxEigenvalue| := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have := hA.minEigenvalue_le_eigenvalues i; have := hA.eigenvalues_le_maxEigenvalue i
    exact ⟨by linarith [neg_abs_le hA.minEigenvalue,
        le_max_left |hA.minEigenvalue| |hA.maxEigenvalue|],
      by linarith [le_abs_self hA.maxEigenvalue,
        le_max_right |hA.minEigenvalue| |hA.maxEigenvalue|]⟩
  · obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    simpa only [hi, Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i
  · obtain ⟨i, hi⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    simpa only [hi, Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i

/-- On a nonempty index type, the Euclidean operator norm of a PSD matrix equals `maxEigenvalue`. -/
theorem PosSemidef.l2_opNorm_eq_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ‖A‖ = hA.isHermitian.maxEigenvalue := hA.l2_opNorm_eq_eigenvalues₀_zero

/-- **Lower Hermitian quadratic-form bound**: `hA.minEigenvalue * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫`. -/
theorem IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    hA.minEigenvalue * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsym : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 := by
    rw [← RCLike.conj_re, inner_conj_symm]
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  rw [hsym, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x,
    ← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hA.minEigenvalue_le_eigenvalues₀ i) (sq_nonneg _)

/-- **Upper Hermitian quadratic-form bound**: `RCLike.re ⟪x, A x⟫ ≤ hA.maxEigenvalue * ‖x‖ ^ 2`. -/
theorem IsHermitian.re_inner_le_maxEigenvalue_mul_norm_sq {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ hA.maxEigenvalue * ‖x‖ ^ 2 := by
  have h := hA.neg.minEigenvalue_mul_norm_sq_le_re_inner x
  rw [hA.minEigenvalue_neg, map_neg, LinearMap.neg_apply, inner_neg_right, map_neg] at h; linarith

private lemma real_inner_toEuclideanLin_eq_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x : m → ℝ) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ A *ᵥ x :=
  inner_toEuclideanCLM A (WithLp.toLp 2 x) (WithLp.toLp 2 x)

private lemma real_norm_sq_toLp {m : Type*} [Fintype m] (x : m → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

/-- Real `dotProduct` lower quadratic-form bound for a real symmetric matrix. -/
theorem IsHermitian.minEigenvalue_mul_dotProduct_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (x : n → ℝ) : hA.minEigenvalue * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  simpa only [RCLike.re_to_real, real_inner_toEuclideanLin_eq_dotProduct, real_norm_sq_toLp] using
    hA.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 x)

/-- Real `dotProduct` upper quadratic-form bound for a real symmetric matrix. -/
theorem IsHermitian.dotProduct_le_maxEigenvalue_mul {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (x : n → ℝ) : x ⬝ᵥ A *ᵥ x ≤ hA.maxEigenvalue * (x ⬝ᵥ x) := by
  have h := hA.neg.minEigenvalue_mul_dotProduct_le x
  rw [hA.minEigenvalue_neg, neg_mulVec, dotProduct_neg] at h; linarith

end ExtremeEigenvalues

/-! ### Positive-Definite Inverse Spectrum, Spectral Norm, and Quadratic-Form Bounds -/

section PosDefInverse

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Inverse decreasing eigenvalues**: `λ_i↓(A⁻¹) = (λ_i↑(A))⁻¹` for `A.PosDef`. -/
theorem PosDef.eigenvalues₀_inv {A : Matrix n n 𝕜} (hA : A.PosDef) (i : Fin (Fintype.card n)) :
    hA.inv.isHermitian.eigenvalues₀ i = (hA.isHermitian.eigenvaluesInc i)⁻¹ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hdetA := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hpos : ∀ r, 0 < hA.isHermitian.eigenvaluesInc r := fun r ↦ by
    rw [IsHermitian.eigenvaluesInc_def, ← hA.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hA.eigenvalues_pos _
  have hw : ∀ r, A⁻¹.toEuclideanLin (w r) = ((hA.isHermitian.eigenvaluesInc r)⁻¹ : 𝕜) • w r := by
    intro r
    have heig : A.toEuclideanLin (w r) = (hA.isHermitian.eigenvaluesInc r : 𝕜) • w r := by
      simpa only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace r.rev
    have hid : A⁻¹.toEuclideanLin (A.toEuclideanLin (w r)) = w r := by
      apply WithLp.ofLp_injective 2; change A⁻¹ *ᵥ (A *ᵥ (w r).ofLp) = (w r).ofLp
      rw [mulVec_mulVec, nonsing_inv_mul A hdetA, one_mulVec]
    have hmul : (hA.isHermitian.eigenvaluesInc r : 𝕜) • A⁻¹.toEuclideanLin (w r) = w r := by
      simpa only [heig, map_smul] using hid
    have hne : (hA.isHermitian.eigenvaluesInc r : 𝕜) ≠ 0 := by exact_mod_cast (hpos r).ne'
    calc A⁻¹.toEuclideanLin (w r) = (hA.isHermitian.eigenvaluesInc r : 𝕜)⁻¹ •
            ((hA.isHermitian.eigenvaluesInc r : 𝕜) • A⁻¹.toEuclideanLin (w r)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = ((hA.isHermitian.eigenvaluesInc r)⁻¹ : 𝕜) • w r := by rw [hmul]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian) finrank_euclideanSpace w.toBasis
    (fun _ _ hrs ↦ inv_anti₀ (hpos _) (hA.isHermitian.eigenvaluesInc_mono hrs))
    (fun r ↦ by simpa using hw r)
  simpa only [IsHermitian.eigenvalues₀] using congrFun heq i

/-- **Inverse ascending eigenvalues**: `λ_i↑(A⁻¹) = (λ_i↓(A))⁻¹` for `A.PosDef`. -/
theorem PosDef.eigenvaluesInc_inv {A : Matrix n n 𝕜} (hA : A.PosDef) (i : Fin (Fintype.card n)) :
    hA.inv.isHermitian.eigenvaluesInc i = (hA.isHermitian.eigenvalues₀ i)⁻¹ := by
  rw [IsHermitian.eigenvaluesInc_def, hA.eigenvalues₀_inv,
    IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]

variable [Nonempty n]

theorem PosDef.maxEigenvalue_inv {A : Matrix n n 𝕜} (hA : A.PosDef) :
    hA.inv.isHermitian.maxEigenvalue = hA.isHermitian.minEigenvalue⁻¹ := by
  rw [IsHermitian.maxEigenvalue_def, hA.eigenvalues₀_inv, IsHermitian.minEigenvalue_def]

theorem PosDef.minEigenvalue_inv {A : Matrix n n 𝕜} (hA : A.PosDef) :
    hA.inv.isHermitian.minEigenvalue = hA.isHermitian.maxEigenvalue⁻¹ := by
  rw [IsHermitian.minEigenvalue_def, hA.eigenvaluesInc_inv, IsHermitian.maxEigenvalue_def]

/-- **Positive-definite inverse spectral norm**: `‖A⁻¹‖ = λ_min(A)⁻¹`. -/
theorem PosDef.l2_opNorm_inv_eq_inv_minEigenvalue {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ‖A⁻¹‖ = hA.isHermitian.minEigenvalue⁻¹ := by
  rw [hA.inv.posSemidef.l2_opNorm_eq_maxEigenvalue, hA.maxEigenvalue_inv]

/-- Operator-action bound `‖A⁻¹.toEuclideanLin x‖ ≤ λ_min(A)⁻¹ * ‖x‖`. -/
theorem PosDef.norm_toEuclideanLin_inv_le {A : Matrix n n 𝕜} (hA : A.PosDef)
    (x : EuclideanSpace 𝕜 n) : ‖A⁻¹.toEuclideanLin x‖ ≤ hA.isHermitian.minEigenvalue⁻¹ * ‖x‖ := by
  rw [← hA.l2_opNorm_inv_eq_inv_minEigenvalue, ← l2_opNorm_toEuclideanCLM]
  exact (toEuclideanCLM (𝕜 := 𝕜) A⁻¹).le_opNorm x

/-- Condition ratio `‖A‖ * ‖A⁻¹‖ = λ_max(A) / λ_min(A)` for positive-definite `A`. -/
theorem PosDef.l2_opNorm_mul_l2_opNorm_inv {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ‖A‖ * ‖A⁻¹‖ = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue, hA.l2_opNorm_inv_eq_inv_minEigenvalue,
    div_eq_mul_inv]

/-- **Two-sided quadratic-form sandwich for `A⁻¹`** over `[RCLike 𝕜]`. -/
theorem PosDef.inv_quadratic_bounds {A : Matrix n n 𝕜} (hA : A.PosDef) (x : EuclideanSpace 𝕜 n) :
    ‖A‖⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A⁻¹.toEuclideanLin x⟫_𝕜 ∧
      RCLike.re ⟪x, A⁻¹.toEuclideanLin x⟫_𝕜 ≤ hA.isHermitian.minEigenvalue⁻¹ * ‖x‖ ^ 2 :=
  ⟨by simpa only [hA.minEigenvalue_inv, hA.posSemidef.l2_opNorm_eq_maxEigenvalue] using
      hA.inv.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x,
    by simpa only [hA.maxEigenvalue_inv] using
      hA.inv.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x⟩

/-- **Real `dotProduct` quadratic-form sandwich for `A⁻¹`**. -/
theorem PosDef.inv_dotProduct_bounds {A : Matrix n n ℝ} (hA : A.PosDef) (x : n → ℝ) :
    ‖A‖⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ A⁻¹ *ᵥ x ∧
      x ⬝ᵥ A⁻¹ *ᵥ x ≤ hA.isHermitian.minEigenvalue⁻¹ * (x ⬝ᵥ x) :=
  ⟨by simpa only [hA.minEigenvalue_inv, hA.posSemidef.l2_opNorm_eq_maxEigenvalue] using
      hA.inv.isHermitian.minEigenvalue_mul_dotProduct_le x,
    by simpa only [hA.maxEigenvalue_inv] using
      hA.inv.isHermitian.dotProduct_le_maxEigenvalue_mul x⟩

end PosDefInverse

/-! ### Entrywise Operator-Norm Domination and Weyl Min/Max Eigenvalue Perturbation -/

section WeylPerturbation

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Entrywise-to-spectral operator-norm bound**: `‖A‖ ≤ card n * ε` when `∀ i j, ‖A i j‖ ≤ ε`. -/
theorem l2_opNorm_le_card_mul_of_entry_le {A : Matrix n n 𝕜} {ε : ℝ} (_hε : 0 ≤ ε)
    (hentry : ∀ i j, ‖A i j‖ ≤ ε) : ‖A‖ ≤ (Fintype.card n : ℝ) * ε :=
  l2_opNorm_le_card_mul_of_norm_apply_le hentry

/-- **Weyl's perturbation bound** for ascending eigenvalues `eigenvaluesInc`. -/
theorem IsHermitian.abs_eigenvaluesInc_sub_le_l2_opNorm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card n)) :
    |hA.eigenvaluesInc i - hB.eigenvaluesInc i| ≤ ‖A - B‖ :=
  hA.abs_eigenvalues₀_sub_le_norm hB i.rev

variable [Nonempty n]

/-- On a nonempty index type, `‖A‖ ≤ card n * max_{i,j} ‖A i j‖`. -/
theorem l2_opNorm_le_card_mul_sup'_entry (A : Matrix n n 𝕜) :
    ‖A‖ ≤ (Fintype.card n : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty (fun p : n × n ↦ ‖A p.1 p.2‖) :=
  l2_opNorm_le_card_mul_of_norm_apply_le
    fun i j ↦ Finset.le_sup' (fun p : n × n ↦ ‖A p.1 p.2‖) (Finset.mem_univ (i, j))

/-- **Superadditivity of `minEigenvalue`**: `λ_min(A) + λ_min(B) ≤ λ_min(A + B)`. -/
theorem IsHermitian.le_minEigenvalue_add {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.minEigenvalue + hB.minEigenvalue ≤ (hA.add hB).minEigenvalue := by
  rw [minEigenvalue_eq_eigenvalues₀_last, minEigenvalue_eq_eigenvalues₀_last,
    minEigenvalue_eq_eigenvalues₀_last]
  exact hA.le_eigenvalues₀_add hB (by dsimp; have := Fintype.card_pos (α := n); omega)

/-- **Subadditivity of `maxEigenvalue`**: `λ_max(A + B) ≤ λ_max(A) + λ_max(B)`. -/
theorem IsHermitian.maxEigenvalue_add_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.add hB).maxEigenvalue ≤ hA.maxEigenvalue + hB.maxEigenvalue := by
  rw [maxEigenvalue_def, maxEigenvalue_def, maxEigenvalue_def]
  exact hA.eigenvalues₀_add_le hB (by simp)

/-- Exact identity `max |λ_min(A - B)| |λ_min(B - A)| = ‖A - B‖`. -/
theorem IsHermitian.max_abs_minEigenvalue_sub_eq_l2_opNorm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    max |(hA.sub hB).minEigenvalue| |(hB.sub hA).minEigenvalue| = ‖A - B‖ := by
  rw [(hB.sub hA).minEigenvalue_congr (neg_sub A B).symm (hA.sub hB).neg,
    (hA.sub hB).minEigenvalue_neg, abs_neg,
    (hA.sub hB).l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]

/-- **Symmetric minimum-eigenvalue perturbation**:
`|λ_min(A) - λ_min(B)| ≤ max |λ_min(A - B)| |λ_min(B - A)|`. -/
theorem IsHermitian.abs_minEigenvalue_sub_le_max_abs_minEigenvalue {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.minEigenvalue - hB.minEigenvalue| ≤
      max |(hA.sub hB).minEigenvalue| |(hB.sub hA).minEigenvalue| := by
  have h1 : hB.minEigenvalue + (hA.sub hB).minEigenvalue ≤ hA.minEigenvalue := by
    simpa only [(hB.add (hA.sub hB)).minEigenvalue_congr (add_sub_cancel B A) hA] using
      hB.le_minEigenvalue_add (hA.sub hB)
  have h2 : hA.minEigenvalue + (hB.sub hA).minEigenvalue ≤ hB.minEigenvalue := by
    simpa only [(hA.add (hB.sub hA)).minEigenvalue_congr (add_sub_cancel A B) hB] using
      hA.le_minEigenvalue_add (hB.sub hA)
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (hA.sub hB).minEigenvalue,
      le_max_left |(hA.sub hB).minEigenvalue| |(hB.sub hA).minEigenvalue|],
    by linarith [neg_abs_le (hB.sub hA).minEigenvalue,
      le_max_right |(hA.sub hB).minEigenvalue| |(hB.sub hA).minEigenvalue|]⟩

/-- **Weyl minimum-eigenvalue perturbation bound**: `|λ_min(A) - λ_min(B)| ≤ ‖A - B‖`. -/
theorem IsHermitian.abs_minEigenvalue_sub_le_l2_opNorm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.minEigenvalue - hB.minEigenvalue| ≤ ‖A - B‖ := by
  rw [← hA.max_abs_minEigenvalue_sub_eq_l2_opNorm hB]
  exact hA.abs_minEigenvalue_sub_le_max_abs_minEigenvalue hB

/-- **Weyl maximum-eigenvalue perturbation bound**: `|λ_max(A) - λ_max(B)| ≤ ‖A - B‖`. -/
theorem IsHermitian.abs_maxEigenvalue_sub_le_l2_opNorm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.maxEigenvalue - hB.maxEigenvalue| ≤ ‖A - B‖ :=
  hA.abs_eigenvalues₀_sub_le_norm hB ⟨0, Fintype.card_pos⟩

/-- Entrywise maximum perturbation bound for `minEigenvalue`. -/
theorem IsHermitian.abs_minEigenvalue_sub_le_card_mul_sup'_entry {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.minEigenvalue - hB.minEigenvalue| ≤ (Fintype.card n : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty (fun p : n × n ↦ ‖A p.1 p.2 - B p.1 p.2‖) :=
  (hA.abs_minEigenvalue_sub_le_l2_opNorm hB).trans
    (by simpa only [Matrix.sub_apply] using l2_opNorm_le_card_mul_sup'_entry (A - B))

/-- Entrywise maximum perturbation bound for `maxEigenvalue`. -/
theorem IsHermitian.abs_maxEigenvalue_sub_le_card_mul_sup'_entry {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.maxEigenvalue - hB.maxEigenvalue| ≤ (Fintype.card n : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty (fun p : n × n ↦ ‖A p.1 p.2 - B p.1 p.2‖) :=
  (hA.abs_maxEigenvalue_sub_le_l2_opNorm hB).trans
    (by simpa only [Matrix.sub_apply] using l2_opNorm_le_card_mul_sup'_entry (A - B))

/-- Uniform entrywise perturbation bound for `minEigenvalue`. -/
theorem IsHermitian.abs_minEigenvalue_sub_le_of_entry_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ}
    (hentry : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    |hA.minEigenvalue - hB.minEigenvalue| ≤ (Fintype.card n : ℝ) * ε :=
  (hA.abs_minEigenvalue_sub_le_l2_opNorm hB).trans
    (l2_opNorm_le_card_mul_of_norm_apply_le hentry)

/-- Uniform entrywise perturbation bound for `maxEigenvalue`. -/
theorem IsHermitian.abs_maxEigenvalue_sub_le_of_entry_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ}
    (hentry : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    |hA.maxEigenvalue - hB.maxEigenvalue| ≤ (Fintype.card n : ℝ) * ε :=
  (hA.abs_maxEigenvalue_sub_le_l2_opNorm hB).trans
    (l2_opNorm_le_card_mul_of_norm_apply_le hentry)

end WeylPerturbation

/-! ### Resolvent Identity, Reciprocal Stability, and Inverse Operator-Norm Perturbation -/

section ResolventAndInversePerturbation

/-- **Resolvent identity**: for invertible `A, B`, `B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹`. -/
theorem inv_sub_inv_eq {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B) :
    B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹ :=
  Matrix.inv_sub_inv (iff_of_true hB hA)

/-- **Right-hand resolvent identity**: for invertible `A, B`, `B⁻¹ - A⁻¹ = A⁻¹ * (A - B) * B⁻¹`. -/
theorem inv_sub_inv_eq_right {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B) :
    B⁻¹ - A⁻¹ = A⁻¹ * (A - B) * B⁻¹ := by
  calc B⁻¹ - A⁻¹ = (A⁻¹ * A) * B⁻¹ - A⁻¹ * (B * B⁻¹) := by
        rw [nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
          mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB),
          Matrix.one_mul, Matrix.mul_one]
    _ = A⁻¹ * (A - B) * B⁻¹ := by simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]

/-- **Scalar reciprocal perturbation bound**: if `0 < y`, `b < 1`, and `|x - y| ≤ b * y`, then
`(1 - b) * y ≤ x`, `0 < x`, and `|x⁻¹ - y⁻¹| ≤ |x - y| / ((1 - b) * y ^ 2)`. -/
theorem abs_inv_sub_inv_le_of_abs_sub_le {x y b : ℝ} (hy : 0 < y) (hb : b < 1)
    (hxy : |x - y| ≤ b * y) :
    (1 - b) * y ≤ x ∧ 0 < x ∧ |x⁻¹ - y⁻¹| ≤ |x - y| / ((1 - b) * y ^ 2) := by
  have h1b := sub_pos.mpr hb
  have hlow : (1 - b) * y ≤ x := by linarith [(abs_le.mp hxy).1]
  have hx : 0 < x := (mul_pos h1b hy).trans_le hlow
  refine ⟨hlow, hx, ?_⟩
  rw [show x⁻¹ - y⁻¹ = (y - x) / (x * y) by field_simp, abs_div, abs_sub_comm,
    abs_of_pos (mul_pos hx hy)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos h1b (sq_pos_of_pos hy)) (by nlinarith)

/-- **Contrapositive scalar reciprocal tail lemma**: for `0 < y` and `b < 1`,
`(b / (1 - b)) * y⁻¹ ≤ |x⁻¹ - y⁻¹|` implies `b * y ≤ |x - y|`. -/
theorem mul_le_abs_sub_of_abs_inv_sub_ge {x y b : ℝ} (hy : 0 < y) (hb : b < 1)
    (hinv : (b / (1 - b)) * y⁻¹ ≤ |x⁻¹ - y⁻¹|) : b * y ≤ |x - y| := by
  by_contra! hlt
  have h1b := sub_pos.mpr hb
  have hb0 : 0 < b := (mul_pos_iff_of_pos_right hy).mp ((abs_nonneg _).trans_lt hlt)
  have hx : 0 < x := (mul_pos h1b hy).trans (by linarith [(abs_lt.mp hlt).1])
  refine hinv.not_gt ?_
  rw [show x⁻¹ - y⁻¹ = (y - x) / (x * y) by field_simp, abs_div, abs_sub_comm,
    abs_of_pos (mul_pos hx hy)]
  calc |x - y| / (x * y) < (b * y) / (x * y) := div_lt_div_of_pos_right hlt (mul_pos hx hy)
    _ ≤ (b * y) / ((1 - b) * y ^ 2) := div_le_div_of_nonneg_left (mul_nonneg hb0.le hy.le)
        (mul_pos h1b (sq_pos_of_pos hy)) (by nlinarith [(abs_lt.mp hlt).1])
    _ = (b / (1 - b)) * y⁻¹ := by field_simp

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Resolvent operator-norm bound**: `‖B⁻¹ - A⁻¹‖ ≤ ‖B⁻¹‖ * ‖A - B‖ * ‖A⁻¹‖`. -/
theorem l2_opNorm_inv_sub_inv_le {A B : Matrix n n 𝕜} (hA : IsUnit A) (hB : IsUnit B) :
    ‖B⁻¹ - A⁻¹‖ ≤ ‖B⁻¹‖ * ‖A - B‖ * ‖A⁻¹‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true hB hA)]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

variable [Nonempty n]

/-- Lower bound `(1 - b) * λ_min(A) ≤ λ_min(B)` under `‖A - B‖ ≤ b * λ_min(A)`. -/
theorem PosDef.one_sub_mul_minEigenvalue_le {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.IsHermitian) {b : ℝ} (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) :
    (1 - b) * hA.isHermitian.minEigenvalue ≤ hB.minEigenvalue := by
  linarith [(abs_le.mp ((hA.isHermitian.abs_minEigenvalue_sub_le_l2_opNorm hB).trans hAB)).2]

/-- **Positive-definiteness stability**: if `A.PosDef`, `B.IsHermitian`, `b < 1`, and
`‖A - B‖ ≤ b * λ_min(A)`, then `B.PosDef` (hence `IsUnit B`). -/
theorem PosDef.posDef_of_l2_opNorm_sub_le {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.IsHermitian) {b : ℝ} (hb : b < 1) (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) :
    B.PosDef :=
  hB.posDef_iff_minEigenvalue_pos.mpr
    ((mul_pos (sub_pos.mpr hb) hA.minEigenvalue_pos).trans_le
      (hA.one_sub_mul_minEigenvalue_le hB hAB))

/-- **Inverse spectral-norm stability**: `‖B⁻¹‖ ≤ ((1 - b) * λ_min(A))⁻¹`. -/
theorem PosDef.l2_opNorm_inv_le_of_l2_opNorm_sub_le {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.IsHermitian) {b : ℝ} (hb : b < 1) (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) :
    ‖B⁻¹‖ ≤ ((1 - b) * hA.isHermitian.minEigenvalue)⁻¹ := by
  rw [(hA.posDef_of_l2_opNorm_sub_le hB hb hAB).l2_opNorm_inv_eq_inv_minEigenvalue]
  exact inv_anti₀ (mul_pos (sub_pos.mpr hb) hA.minEigenvalue_pos)
    (hA.one_sub_mul_minEigenvalue_le hB hAB)

/-- **Reciprocal min-eigenvalue perturbation**:
`|λ_min(B)⁻¹ - λ_min(A)⁻¹| ≤ ‖A - B‖ / ((1 - b) * λ_min(A) ^ 2)`. -/
theorem PosDef.abs_inv_minEigenvalue_sub_le {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.IsHermitian) {b : ℝ} (hb : b < 1) (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) :
    |hB.minEigenvalue⁻¹ - hA.isHermitian.minEigenvalue⁻¹| ≤
      ‖A - B‖ / ((1 - b) * hA.isHermitian.minEigenvalue ^ 2) := by
  have hgap : |hB.minEigenvalue - hA.isHermitian.minEigenvalue| ≤ ‖A - B‖ :=
    (abs_sub_comm _ _).trans_le (hA.isHermitian.abs_minEigenvalue_sub_le_l2_opNorm hB)
  exact (abs_inv_sub_inv_le_of_abs_sub_le hA.minEigenvalue_pos hb (hgap.trans hAB)).2.2.trans
    (div_le_div_of_nonneg_right hgap (mul_nonneg (sub_pos.mpr hb).le (sq_nonneg _)))

/-- **Inverse operator-norm perturbation**:
`‖B⁻¹ - A⁻¹‖ ≤ ‖A - B‖ / ((1 - b) * λ_min(A) ^ 2)`. -/
theorem PosDef.l2_opNorm_inv_sub_inv_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.IsHermitian)
    {b : ℝ} (hb : b < 1) (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) :
    ‖B⁻¹ - A⁻¹‖ ≤ ‖A - B‖ / ((1 - b) * hA.isHermitian.minEigenvalue ^ 2) := by
  have h1b := (sub_pos.mpr hb).ne'; have hlam := hA.minEigenvalue_pos.ne'
  refine (Matrix.l2_opNorm_inv_sub_inv_le hA.isUnit
    (hA.posDef_of_l2_opNorm_sub_le hB hb hAB).isUnit).trans ?_
  rw [hA.l2_opNorm_inv_eq_inv_minEigenvalue]
  calc ‖B⁻¹‖ * ‖A - B‖ * hA.isHermitian.minEigenvalue⁻¹
      ≤ ((1 - b) * hA.isHermitian.minEigenvalue)⁻¹ * ‖A - B‖ *
          hA.isHermitian.minEigenvalue⁻¹ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hA.l2_opNorm_inv_le_of_l2_opNorm_sub_le hB hb hAB)
          (norm_nonneg _)) (inv_nonneg.mpr hA.minEigenvalue_pos.le)
    _ = ‖A - B‖ / ((1 - b) * hA.isHermitian.minEigenvalue ^ 2) := by field_simp

/-- Relative reciprocal and inverse operator-norm perturbation bounds:
both `|λ_min(B)⁻¹ - λ_min(A)⁻¹|` and `‖B⁻¹ - A⁻¹‖` are at most `(b / (1 - b)) * λ_min(A)⁻¹`. -/
theorem PosDef.inv_perturbation_le_div {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.IsHermitian)
    {b : ℝ} (hb : b < 1) (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) :
    |hB.minEigenvalue⁻¹ - hA.isHermitian.minEigenvalue⁻¹| ≤
        (b / (1 - b)) * hA.isHermitian.minEigenvalue⁻¹ ∧
      ‖B⁻¹ - A⁻¹‖ ≤ (b / (1 - b)) * hA.isHermitian.minEigenvalue⁻¹ := by
  have h1b := sub_pos.mpr hb; have hlam := hA.minEigenvalue_pos
  have hstep : ‖A - B‖ / ((1 - b) * hA.isHermitian.minEigenvalue ^ 2) ≤
      (b / (1 - b)) * hA.isHermitian.minEigenvalue⁻¹ :=
    (div_le_div_of_nonneg_right hAB (mul_nonneg h1b.le (sq_nonneg _))).trans_eq (by field_simp)
  exact ⟨(hA.abs_inv_minEigenvalue_sub_le hB hb hAB).trans hstep,
    (hA.l2_opNorm_inv_sub_inv_le hB hb hAB).trans hstep⟩

/-- **Contrapositive reciprocal tail implication for Hermitian matrices**. -/
theorem PosDef.mul_minEigenvalue_le_of_inv_sub_ge {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.IsHermitian) {b : ℝ} (hb : b < 1)
    (hinv : (b / (1 - b)) * hA.isHermitian.minEigenvalue⁻¹ ≤
      |hB.minEigenvalue⁻¹ - hA.isHermitian.minEigenvalue⁻¹|) :
    b * hA.isHermitian.minEigenvalue ≤ |hB.minEigenvalue - hA.isHermitian.minEigenvalue| :=
  mul_le_abs_sub_of_abs_inv_sub_ge hA.minEigenvalue_pos hb hinv

end ResolventAndInversePerturbation

/-! ### Quadratic-Form Perturbation Algebra -/

section QuadraticFormPerturbation

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma norm_inner_toEuclideanLin_le (M : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    ‖⟪x, M.toEuclideanLin y⟫_𝕜‖ ≤ ‖M‖ * ‖x‖ * ‖y‖ :=
  calc ‖⟪x, M.toEuclideanLin y⟫_𝕜‖ ≤ ‖x‖ * ‖M.toEuclideanLin y‖ := norm_inner_le_norm x _
    _ ≤ ‖x‖ * (‖M‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := 𝕜) M).le_opNorm y) (norm_nonneg _)
    _ = ‖M‖ * ‖x‖ * ‖y‖ := by ring

private lemma norm_add3_le {a b c : 𝕜} : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- **Exact quadratic-form telescoping identities** (left `M`, right `N`, and symmetric pivots). -/
theorem inner_sub_inner_telescoping (M N : Matrix n n 𝕜) (u v : EuclideanSpace 𝕜 n) :
    (⟪u, M.toEuclideanLin u⟫_𝕜 - ⟪v, N.toEuclideanLin v⟫_𝕜 =
        ⟪u - v, M.toEuclideanLin u⟫_𝕜 + ⟪v, M.toEuclideanLin (u - v)⟫_𝕜 +
          ⟪v, (M - N).toEuclideanLin v⟫_𝕜) ∧
      (⟪u, M.toEuclideanLin u⟫_𝕜 - ⟪v, N.toEuclideanLin v⟫_𝕜 =
        ⟪u - v, N.toEuclideanLin u⟫_𝕜 + ⟪v, N.toEuclideanLin (u - v)⟫_𝕜 +
          ⟪u, (M - N).toEuclideanLin u⟫_𝕜) ∧
      (⟪u, M.toEuclideanLin u⟫_𝕜 - ⟪v, N.toEuclideanLin v⟫_𝕜 =
        ⟪u - v, M.toEuclideanLin u⟫_𝕜 + ⟪v, (M - N).toEuclideanLin u⟫_𝕜 +
          ⟪v, N.toEuclideanLin (u - v)⟫_𝕜) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [inner_sub_left, map_sub, LinearMap.sub_apply, inner_sub_right]; ring
  · simp only [inner_sub_left, map_sub, LinearMap.sub_apply, inner_sub_right]; ring
  · simp only [inner_sub_left, map_sub, LinearMap.sub_apply, inner_sub_right]; ring

/-- **Quadratic-form perturbation bound (left pivot `M`, `‖v‖ ^ 2`)**. -/
theorem norm_inner_sub_inner_le_left (M N : Matrix n n 𝕜) (u v : EuclideanSpace 𝕜 n) :
    ‖⟪u, M.toEuclideanLin u⟫_𝕜 - ⟪v, N.toEuclideanLin v⟫_𝕜‖ ≤
      ‖M‖ * (‖u‖ + ‖v‖) * ‖u - v‖ + ‖M - N‖ * ‖v‖ ^ 2 := by
  rw [(inner_sub_inner_telescoping M N u v).1]
  refine (norm_add3_le (𝕜 := 𝕜)).trans ?_
  linarith [norm_inner_toEuclideanLin_le M (u - v) u, norm_inner_toEuclideanLin_le M v (u - v),
    norm_inner_toEuclideanLin_le (M - N) v v]

/-- **Quadratic-form perturbation bound (right pivot `N`, `‖u‖ ^ 2`)**. -/
theorem norm_inner_sub_inner_le_right (M N : Matrix n n 𝕜) (u v : EuclideanSpace 𝕜 n) :
    ‖⟪u, M.toEuclideanLin u⟫_𝕜 - ⟪v, N.toEuclideanLin v⟫_𝕜‖ ≤
      ‖N‖ * (‖u‖ + ‖v‖) * ‖u - v‖ + ‖M - N‖ * ‖u‖ ^ 2 := by
  rw [(inner_sub_inner_telescoping M N u v).2.1]
  refine (norm_add3_le (𝕜 := 𝕜)).trans ?_
  linarith [norm_inner_toEuclideanLin_le N (u - v) u, norm_inner_toEuclideanLin_le N v (u - v),
    norm_inner_toEuclideanLin_le (M - N) u u]

/-- **Symmetric quadratic-form perturbation bound**. -/
theorem norm_inner_sub_inner_le_symm (M N : Matrix n n 𝕜) (u v : EuclideanSpace 𝕜 n) :
    ‖⟪u, M.toEuclideanLin u⟫_𝕜 - ⟪v, N.toEuclideanLin v⟫_𝕜‖ ≤
      (‖M‖ * ‖u‖ + ‖N‖ * ‖v‖) * ‖u - v‖ + ‖M - N‖ * ‖u‖ * ‖v‖ := by
  rw [(inner_sub_inner_telescoping M N u v).2.2]
  refine (norm_add3_le (𝕜 := 𝕜)).trans ?_
  linarith [norm_inner_toEuclideanLin_le M (u - v) u, norm_inner_toEuclideanLin_le (M - N) v u,
    norm_inner_toEuclideanLin_le N v (u - v)]

variable [Nonempty n]

/-- **Perturbed inverse quadratic-form bound (left pivot `‖v‖ ^ 2`)**. -/
theorem PosDef.norm_inner_inv_sub_inner_inv_le_left {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.IsHermitian) {b : ℝ} (hb : b < 1)
    (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) (u v : EuclideanSpace 𝕜 n) :
    ‖⟪u, B⁻¹.toEuclideanLin u⟫_𝕜 - ⟪v, A⁻¹.toEuclideanLin v⟫_𝕜‖ ≤
      ((1 - b) * hA.isHermitian.minEigenvalue)⁻¹ * (‖u‖ + ‖v‖) * ‖u - v‖ +
        (‖A - B‖ / ((1 - b) * hA.isHermitian.minEigenvalue ^ 2)) * ‖v‖ ^ 2 :=
  (norm_inner_sub_inner_le_left B⁻¹ A⁻¹ u v).trans (add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA.l2_opNorm_inv_le_of_l2_opNorm_sub_le hB hb hAB)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hA.l2_opNorm_inv_sub_inv_le hB hb hAB) (sq_nonneg _)))

/-- **Perturbed inverse quadratic-form bound (right pivot `‖u‖ ^ 2`)**. -/
theorem PosDef.norm_inner_inv_sub_inner_inv_le_right {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.IsHermitian) {b : ℝ} (hb : b < 1)
    (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) (u v : EuclideanSpace 𝕜 n) :
    ‖⟪u, B⁻¹.toEuclideanLin u⟫_𝕜 - ⟪v, A⁻¹.toEuclideanLin v⟫_𝕜‖ ≤
      hA.isHermitian.minEigenvalue⁻¹ * (‖u‖ + ‖v‖) * ‖u - v‖ +
        (‖A - B‖ / ((1 - b) * hA.isHermitian.minEigenvalue ^ 2)) * ‖u‖ ^ 2 := by
  refine (norm_inner_sub_inner_le_right B⁻¹ A⁻¹ u v).trans ?_
  rw [hA.l2_opNorm_inv_eq_inv_minEigenvalue]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (hA.l2_opNorm_inv_sub_inv_le hB hb hAB) (sq_nonneg _))

/-- **Real `dotProduct` perturbed inverse quadratic-form bound (left pivot `vᵀ v`)**. -/
theorem PosDef.abs_dotProduct_inv_sub_le_left {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.IsHermitian) {b : ℝ} (hb : b < 1)
    (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) (u v : n → ℝ) :
    |u ⬝ᵥ B⁻¹ *ᵥ u - v ⬝ᵥ A⁻¹ *ᵥ v| ≤
      ((1 - b) * hA.isHermitian.minEigenvalue)⁻¹ *
          (‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 (u - v)‖ +
        (‖A - B‖ / ((1 - b) * hA.isHermitian.minEigenvalue ^ 2)) * (v ⬝ᵥ v) := by
  simpa only [Real.norm_eq_abs, real_inner_toEuclideanLin_eq_dotProduct, real_norm_sq_toLp,
    ← WithLp.toLp_sub] using
    hA.norm_inner_inv_sub_inner_inv_le_left hB hb hAB (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- **Real `dotProduct` perturbed inverse quadratic-form bound (right pivot `uᵀ u`)**. -/
theorem PosDef.abs_dotProduct_inv_sub_le_right {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.IsHermitian) {b : ℝ} (hb : b < 1)
    (hAB : ‖A - B‖ ≤ b * hA.isHermitian.minEigenvalue) (u v : n → ℝ) :
    |u ⬝ᵥ B⁻¹ *ᵥ u - v ⬝ᵥ A⁻¹ *ᵥ v| ≤
      hA.isHermitian.minEigenvalue⁻¹ *
          (‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 (u - v)‖ +
        (‖A - B‖ / ((1 - b) * hA.isHermitian.minEigenvalue ^ 2)) * (u ⬝ᵥ u) := by
  simpa only [Real.norm_eq_abs, real_inner_toEuclideanLin_eq_dotProduct, real_norm_sq_toLp,
    ← WithLp.toLp_sub] using
    hA.norm_inner_inv_sub_inner_inv_le_right hB hb hAB (WithLp.toLp 2 u) (WithLp.toLp 2 v)

end QuadraticFormPerturbation

/-! ### Explicit `2 × 2` Trace–Determinant Eigenvalue Formulas and Sandwiches -/

section FinTwoTraceDet

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma finTwo_card_symm_zero :
    (finCongr (Fintype.card_fin 2)).symm 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl

private lemma finTwo_card_symm_one :
    (finCongr (Fintype.card_fin 2)).symm 1 =
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  Fin.ext (by change (1 : ℕ) = Fintype.card (Fin 2) - 1; rw [Fintype.card_fin])

/-- For a `2 × 2` Hermitian matrix `M`, `λ_max(M) + λ_min(M) = RCLike.re M.trace`. -/
theorem IsHermitian.add_eigenvalues_fin_two {M : Matrix (Fin 2) (Fin 2) 𝕜} (hM : M.IsHermitian) :
    hM.maxEigenvalue + hM.minEigenvalue = RCLike.re M.trace := by
  have htr : M.trace = (hM.maxEigenvalue : 𝕜) + (hM.minEigenvalue : 𝕜) := by
    rw [hM.trace_eq_sum_eigenvalues,
      ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))]
    simp only [hM.eigenvalues_apply_equivOfCardEq]
    rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two,
      maxEigenvalue_def, minEigenvalue_eq_eigenvalues₀_last,
      finTwo_card_symm_zero, finTwo_card_symm_one]
  rw [htr, ← RCLike.ofReal_add, RCLike.ofReal_re]

/-- For a `2 × 2` Hermitian matrix `M`, `λ_max(M) * λ_min(M) = RCLike.re M.det`. -/
theorem IsHermitian.mul_eigenvalues_fin_two {M : Matrix (Fin 2) (Fin 2) 𝕜} (hM : M.IsHermitian) :
    hM.maxEigenvalue * hM.minEigenvalue = RCLike.re M.det := by
  have hdet : M.det = (hM.maxEigenvalue : 𝕜) * (hM.minEigenvalue : 𝕜) := by
    rw [hM.det_eq_prod_eigenvalues,
      ← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))]
    simp only [hM.eigenvalues_apply_equivOfCardEq]
    rw [← Equiv.prod_comp (finCongr (Fintype.card_fin 2)).symm, Fin.prod_univ_two,
      maxEigenvalue_def, minEigenvalue_eq_eigenvalues₀_last,
      finTwo_card_symm_zero, finTwo_card_symm_one]
  rw [hdet, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Discriminant nonnegativity for any `2 × 2` Hermitian matrix. -/
theorem IsHermitian.four_mul_re_det_le_sq_re_trace {M : Matrix (Fin 2) (Fin 2) 𝕜}
    (hM : M.IsHermitian) : 4 * RCLike.re M.det ≤ (RCLike.re M.trace) ^ 2 := by
  rw [← hM.add_eigenvalues_fin_two, ← hM.mul_eigenvalues_fin_two]
  nlinarith [sq_nonneg (hM.maxEigenvalue - hM.minEigenvalue)]

/-- **Exact `2 × 2` Hermitian minimum eigenvalue formula**. -/
theorem IsHermitian.minEigenvalue_fin_two {M : Matrix (Fin 2) (Fin 2) 𝕜} (hM : M.IsHermitian) :
    hM.minEigenvalue =
      (RCLike.re M.trace - Real.sqrt ((RCLike.re M.trace) ^ 2 - 4 * RCLike.re M.det)) / 2 := by
  have hsum := hM.add_eigenvalues_fin_two; have hprod := hM.mul_eigenvalues_fin_two
  have hdisc : (RCLike.re M.trace) ^ 2 - 4 * RCLike.re M.det =
      (hM.maxEigenvalue - hM.minEigenvalue) ^ 2 := by rw [← hsum, ← hprod]; ring
  rw [hdisc, Real.sqrt_sq (sub_nonneg.mpr hM.minEigenvalue_le_maxEigenvalue), ← hsum]; ring

/-- **Exact `2 × 2` Hermitian maximum eigenvalue formula**. -/
theorem IsHermitian.maxEigenvalue_fin_two {M : Matrix (Fin 2) (Fin 2) 𝕜} (hM : M.IsHermitian) :
    hM.maxEigenvalue =
      (RCLike.re M.trace + Real.sqrt ((RCLike.re M.trace) ^ 2 - 4 * RCLike.re M.det)) / 2 := by
  linarith [hM.add_eigenvalues_fin_two, hM.minEigenvalue_fin_two]

/-- A `2 × 2` Hermitian matrix is positive definite iff `0 < M.trace` and `0 < M.det`. -/
theorem IsHermitian.posDef_fin_two_iff_trace_pos_and_det_pos {M : Matrix (Fin 2) (Fin 2) 𝕜}
    (hM : M.IsHermitian) : M.PosDef ↔ 0 < M.trace ∧ 0 < M.det := by
  have htr : M.trace = (RCLike.re M.trace : 𝕜) := by
    rw [hM.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  have hdt : M.det = (RCLike.re M.det : 𝕜) := by
    rw [hM.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  rw [htr, hdt, RCLike.ofReal_pos, RCLike.ofReal_pos, hM.posDef_iff_minEigenvalue_pos,
    ← hM.add_eigenvalues_fin_two, ← hM.mul_eigenvalues_fin_two]
  have hle := hM.minEigenvalue_le_maxEigenvalue
  exact ⟨fun h ↦ ⟨by linarith, mul_pos (h.trans_le hle) h⟩, fun ⟨_, _⟩ ↦ by nlinarith⟩

private lemma real_symm_fin_two_sum_prod {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    let hH := isHermitian_iff_isSymm.mpr hM
    hH.maxEigenvalue + hH.minEigenvalue = M.trace ∧
      hH.maxEigenvalue * hH.minEigenvalue = M.det :=
  ⟨by simpa only [RCLike.re_to_real] using (isHermitian_iff_isSymm.mpr hM).add_eigenvalues_fin_two,
   by simpa only [RCLike.re_to_real] using (isHermitian_iff_isSymm.mpr hM).mul_eigenvalues_fin_two⟩

/-- Exact real symmetric `2 × 2` minimum eigenvalue formula. -/
theorem minEigenvalue_fin_two_of_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    (isHermitian_iff_isSymm.mpr hM).minEigenvalue =
      (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 := by
  simpa only [RCLike.re_to_real] using (isHermitian_iff_isSymm.mpr hM).minEigenvalue_fin_two

/-- Exact real symmetric `2 × 2` maximum eigenvalue formula. -/
theorem maxEigenvalue_fin_two_of_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    (isHermitian_iff_isSymm.mpr hM).maxEigenvalue =
      (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 := by
  simpa only [RCLike.re_to_real] using (isHermitian_iff_isSymm.mpr hM).maxEigenvalue_fin_two

/-- **Sharp `2 × 2` trace–determinant lower bound**: for any real symmetric `2 × 2` matrix `M`
with `0 < M.trace` (even if indefinite), `M.det / M.trace ≤ λ_min(M)`. -/
theorem det_div_trace_le_minEigenvalue_of_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (htr : 0 < M.trace) : M.det / M.trace ≤ (isHermitian_iff_isSymm.mpr hM).minEigenvalue := by
  set hH := isHermitian_iff_isSymm.mpr hM
  obtain ⟨hsum, hprod⟩ := real_symm_fin_two_sum_prod hM
  have hid : hH.minEigenvalue * M.trace - M.det = hH.minEigenvalue ^ 2 := by
    rw [← hsum, ← hprod]; ring
  rw [div_le_iff₀ htr]; linarith [sq_nonneg hH.minEigenvalue]

/-- **Sharp `2 × 2` trace–determinant upper bound**: for any real symmetric `2 × 2` matrix `M`
with `0 < M.trace` and `0 ≤ M.det`, `λ_min(M) ≤ 2 * M.det / M.trace`. -/
theorem minEigenvalue_le_two_mul_det_div_trace_of_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (htr : 0 < M.trace) (hdet : 0 ≤ M.det) :
    (isHermitian_iff_isSymm.mpr hM).minEigenvalue ≤ 2 * M.det / M.trace := by
  set hH := isHermitian_iff_isSymm.mpr hM
  obtain ⟨hsum, hprod⟩ := real_symm_fin_two_sum_prod hM
  have hle := hH.minEigenvalue_le_maxEigenvalue
  have hid : 2 * M.det - hH.minEigenvalue * M.trace =
      hH.minEigenvalue * (hH.maxEigenvalue - hH.minEigenvalue) := by rw [← hsum, ← hprod]; ring
  have h0 : 0 ≤ hH.minEigenvalue := by nlinarith
  rw [le_div_iff₀ htr]; linarith [mul_nonneg h0 (sub_nonneg.mpr hle)]

/-- For any real symmetric `2 × 2` matrix `M`, `M.trace / 2 ≤ λ_max(M)`. -/
theorem half_trace_le_maxEigenvalue_of_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    M.trace / 2 ≤ (isHermitian_iff_isSymm.mpr hM).maxEigenvalue := by
  rw [maxEigenvalue_fin_two_of_isSymm hM]; linarith [Real.sqrt_nonneg (M.trace ^ 2 - 4 * M.det)]

/-- For any real symmetric `2 × 2` matrix `M` with `0 ≤ M.trace` and `0 ≤ M.det`,
`λ_max(M) ≤ M.trace`. -/
theorem maxEigenvalue_le_trace_of_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (htr : 0 ≤ M.trace) (hdet : 0 ≤ M.det) :
    (isHermitian_iff_isSymm.mpr hM).maxEigenvalue ≤ M.trace := by
  obtain ⟨hsum, hprod⟩ := real_symm_fin_two_sum_prod hM
  have hle := (isHermitian_iff_isSymm.mpr hM).minEigenvalue_le_maxEigenvalue; nlinarith

end FinTwoTraceDet

/-! ### Non-Vacuity and Sharpness `2 × 2` Witnesses -/

section Witnesses

private lemma finTwo_bisymm_props (a c : ℝ) (hc : 0 ≤ c) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![c, a]]
    ∃ hM : M.IsSymm, M.trace = 2 * a ∧ M.det = a ^ 2 - c ^ 2 ∧
      (isHermitian_iff_isSymm.mpr hM).minEigenvalue = a - c ∧
      (isHermitian_iff_isSymm.mpr hM).maxEigenvalue = a + c := by
  dsimp only; set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![c, a]]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have ht : M.trace = 2 * a := by simp [M, trace_fin_two]; ring
  have hd : M.det = a ^ 2 - c ^ 2 := by simp [M, det_fin_two]; ring
  have hsq : M.trace ^ 2 - 4 * M.det = (2 * c) ^ 2 := by rw [ht, hd]; ring
  exact ⟨hM, ht, hd,
    by rw [minEigenvalue_fin_two_of_isSymm hM, hsq, Real.sqrt_sq (by linarith), ht]; ring,
    by rw [maxEigenvalue_fin_two_of_isSymm hM, hsq, Real.sqrt_sq (by linarith), ht]; ring⟩

/-- **Sharp `2 × 2` perturbation attainment witness**: `A = ![![2, 1], ![1, 2]]` and
`B = ![![3 / 2, 1], ![1, 3 / 2]]` simultaneously attain equality at `b = 1 / 2` in the
`minEigenvalue`, reciprocal `minEigenvalue`, and inverse operator-norm perturbation bounds. -/
theorem hermitianInverse_sharp_perturbation_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 2, 1], ![1, 3 / 2]]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      hA.isHermitian.minEigenvalue = 1 ∧ hA.isHermitian.maxEigenvalue = 3 ∧
      ‖A‖ = 3 ∧ ‖A⁻¹‖ = 1 ∧
      hB.isHermitian.minEigenvalue = 1 / 2 ∧ hB.isHermitian.maxEigenvalue = 5 / 2 ∧
      ‖A - B‖ = 1 / 2 ∧
      |hB.isHermitian.minEigenvalue⁻¹ - hA.isHermitian.minEigenvalue⁻¹| =
        ‖A - B‖ / ((1 - 1 / 2) * hA.isHermitian.minEigenvalue ^ 2) ∧
      ‖B⁻¹ - A⁻¹‖ = ‖A - B‖ / ((1 - 1 / 2) * hA.isHermitian.minEigenvalue ^ 2) ∧
      A.det / A.trace < hA.isHermitian.minEigenvalue ∧
      hA.isHermitian.minEigenvalue < 2 * A.det / A.trace := by
  dsimp only
  obtain ⟨hAs, hAtr, hAdet, hAmin, hAmax⟩ := finTwo_bisymm_props 2 1 (by norm_num)
  obtain ⟨hBs, hBtr, hBdet, hBmin, hBmax⟩ := finTwo_bisymm_props (3 / 2) 1 (by norm_num)
  norm_num at hAmin hAmax hBmin hBmax
  have hA : (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]).PosDef := (isHermitian_iff_isSymm.mpr hAs)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [hAtr, hAdet]; norm_num)
  have hB : (Matrix.of ![![(3 / 2 : ℝ), 1], ![1, 3 / 2]]).PosDef := (isHermitian_iff_isSymm.mpr hBs)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [hBtr, hBdet]; norm_num)
  have hsub : Matrix.of ![![(2 : ℝ), 1], ![1, 2]] - Matrix.of ![![3 / 2, 1], ![1, 3 / 2]] =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hABnorm : ‖Matrix.of ![![(2 : ℝ), 1], ![1, 2]] -
      Matrix.of ![![3 / 2, 1], ![1, 3 / 2]]‖ = 1 / 2 := by
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num),
      show ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 by rw [← diagonal_one, l2_opNorm_diagonal]; simp,
      mul_one]
  have hle := hA.l2_opNorm_inv_sub_inv_le hB.isHermitian (b := 1 / 2) (by norm_num)
    (by rw [hABnorm, hAmin]; norm_num)
  have hge := hB.inv.isHermitian.abs_maxEigenvalue_sub_le_l2_opNorm hA.inv.isHermitian
  rw [hB.maxEigenvalue_inv, hA.maxEigenvalue_inv, hBmin, hAmin] at hge
  rw [hABnorm, hAmin] at hle; norm_num at hle hge
  refine ⟨hA, hB, hAmin, hAmax, by rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue, hAmax],
    by rw [hA.l2_opNorm_inv_eq_inv_minEigenvalue, hAmin, inv_one],
    hBmin, hBmax, hABnorm, by rw [hBmin, hAmin, hABnorm]; norm_num,
    by rw [hABnorm, hAmin]; norm_num; exact le_antisymm hle hge,
    by rw [hAtr, hAdet, hAmin]; norm_num, by rw [hAtr, hAdet, hAmin]; norm_num⟩

/-- **Singular positive-semidefinite witness**: `S = ![![1, 1], ![1, 1]]` attains equality
`λ_min(S) = 0 = S.det / S.trace`. -/
theorem hermitianInverse_singular_psd_witness_fin_two :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    ∃ hS : S.IsSymm, S.PosSemidef ∧ ¬ S.PosDef ∧ S.trace = 2 ∧ S.det = 0 ∧
      (isHermitian_iff_isSymm.mpr hS).minEigenvalue = 0 ∧
      (isHermitian_iff_isSymm.mpr hS).maxEigenvalue = 2 ∧
      (isHermitian_iff_isSymm.mpr hS).minEigenvalue = S.det / S.trace := by
  obtain ⟨hS, htr, hdet, hmin, hmax⟩ := finTwo_bisymm_props 1 1 zero_le_one
  norm_num at hmin hmax
  exact ⟨hS, (isHermitian_iff_isSymm.mpr hS).posSemidef_iff_minEigenvalue_nonneg.mpr (by rw [hmin]),
    fun hpd ↦ by linarith [hpd.minEigenvalue_pos, hmin], by rw [htr]; norm_num,
    by rw [hdet]; norm_num, hmin, hmax, by rw [hmin, hdet, htr]; norm_num⟩

/-- **Indefinite positive-trace witness**: `J = ![![1, 2], ![2, 1]]` has `J.trace = 2` and
`J.det = -3`, fails `PosSemidef`, yet satisfies `J.det / J.trace = -3 / 2 < -1 = λ_min(J)`. -/
theorem hermitianInverse_indefinite_pos_trace_witness_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
    ∃ hJ : J.IsSymm, ¬ J.PosSemidef ∧ ¬ J.PosDef ∧ J.trace = 2 ∧ J.det = -3 ∧
      (isHermitian_iff_isSymm.mpr hJ).minEigenvalue = -1 ∧
      (isHermitian_iff_isSymm.mpr hJ).maxEigenvalue = 3 ∧
      J.det / J.trace < (isHermitian_iff_isSymm.mpr hJ).minEigenvalue := by
  obtain ⟨hJ, htr, hdet, hmin, hmax⟩ := finTwo_bisymm_props 1 2 (by norm_num)
  norm_num at hmin hmax
  exact ⟨hJ, fun hpsd ↦ by
      linarith [(isHermitian_iff_isSymm.mpr hJ).posSemidef_iff_minEigenvalue_nonneg.mp hpsd, hmin],
    fun hpd ↦ by linarith [hpd.minEigenvalue_pos, hmin], by rw [htr]; norm_num,
    by rw [hdet]; norm_num, hmin, hmax, by rw [htr, hdet, hmin]; norm_num⟩

/-- **Threshold sharpness witness at `b = 1`**: for `A = 1` and `B = ![![0, 0], ![0, 1]]`,
`‖A - B‖ = 1 = 1 * λ_min(A)`, yet `B` is singular and not positive definite. -/
theorem hermitianInverse_threshold_failure_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    ∃ hA : A.PosDef, B.IsHermitian ∧
      ‖A - B‖ = 1 * hA.isHermitian.minEigenvalue ∧ ¬ B.PosDef ∧ ¬ IsUnit B := by
  dsimp only; set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  have hBsymm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - B = diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hnorm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - B‖ = 1 := by
    rw [hsub, l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![(1 : ℝ), 0]) 0)
  have hnotUnit : ¬ IsUnit B := fun hu ↦
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp hu)) (by norm_num [B, det_fin_two])
  refine ⟨PosDef.one, isHermitian_iff_isSymm.mpr hBsymm, ?_,
    fun hpd ↦ hnotUnit hpd.isUnit, hnotUnit⟩
  rw [hnorm, one_mul, PosDef.one.isHermitian.minEigenvalue_congr rfl isHermitian_one,
    IsHermitian.minEigenvalue_one]

end Witnesses

end Matrix
