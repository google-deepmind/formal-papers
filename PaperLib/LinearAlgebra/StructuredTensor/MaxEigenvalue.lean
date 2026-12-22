module

public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex E-Eigenvalues, All-Order Z-Eigenpairs, and Maximal Z-Eigenvalues

Extends `PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue` with complex $E$-eigenpairs and
$E$-eigenvalues, the maximal real $Z$-eigenvalue `CubicTensor.maxZEigenvalue`, Qi's variational
existence and spectral-extremum theorems for symmetric real cubic tensors of arbitrary positive
order `m ≥ 1` (covering both even and odd orders), and algebraic bounds on extremal
$Z$-eigenvalues.

## Main declarations

* `CubicTensor.toComplex`, `CubicTensor.IsEEigenpair`, `CubicTensor.IsEEigenvalue`,
  `CubicTensor.isEEigenpair_ofReal_iff`, `CubicTensor.IsZEigenpair.isEEigenpair`,
  `CubicTensor.IsZEigenvalue.isEEigenvalue_ofReal`: complex embedding, complex $E$-eigenpairs, and
  their exact restriction to real $Z$-eigenpairs.
* `CubicTensor.maxZEigenvalue`, `CubicTensor.le_maxZEigenvalue_of_isZEigenvalue`: supremum of the
  real $Z$-spectrum.
* `CubicTensor.isZEigenpair_of_isMinOn_l2UnitSphere_pos`,
  `CubicTensor.isZEigenpair_of_isMaxOn_l2UnitSphere_pos`,
  `CubicTensor.exists_min_isZEigenpair_pos`, `CubicTensor.exists_max_isZEigenpair_pos`,
  `CubicTensor.zEigenvalueSet_nonempty_pos`, `CubicTensor.minZEigenvalue_eq_sInf_l2UnitSphere_pos`,
  `CubicTensor.maxZEigenvalue_eq_sSup_l2UnitSphere_pos`,
  `CubicTensor.isLeast_homogForm_l2UnitSphere_minZEigenvalue`,
  `CubicTensor.isGreatest_homogForm_l2UnitSphere_maxZEigenvalue`,
  `CubicTensor.minZEigenvalue_mem_zEigenvalueSet_pos`,
  `CubicTensor.maxZEigenvalue_mem_zEigenvalueSet_pos`,
  `CubicTensor.minZEigenvalue_le_homogForm_of_mem_l2UnitSphere_pos`,
  `CubicTensor.homogForm_le_maxZEigenvalue_of_mem_l2UnitSphere_pos`,
  `CubicTensor.minZEigenvalue_le_maxZEigenvalue_pos`: all-order (`1 ≤ m`, `0 < n`) existence and
  variational characterization of extremal $Z$-eigenvalues for symmetric tensors.
* `CubicTensor.IsSymmetric.maxZEigenvalue_neg`, `CubicTensor.IsSymmetric.minZEigenvalue_neg`,
  `CubicTensor.IsSymmetric.maxZEigenvalue_add_le`, `CubicTensor.IsSymmetric.le_minZEigenvalue_add`,
  `CubicTensor.IsSymmetric.maxZEigenvalue_smul_nonneg`: algebraic laws for extremal
  $Z$-eigenvalues.
* `CubicTensor.isZEigenpair_diagonal_three_two_e1`,
  `CubicTensor.maxZEigenvalue_diagonal_three_two`,
  `CubicTensor.minZEigenvalue_diagonal_three_two`,
  `CubicTensor.isEEigenpair_complex_symm_witness`: odd-order (`m = 3`) and complex $E$-eigenpair
  witnesses on `Fin 2`.

## References

* Xifu Liu, Dongdong Liu, Yaping Shi, *Perturbation bounds for the largest C-eigenvalue of
  piezoelectric-type tensors*, arXiv:2307.10775 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix

namespace CubicTensor

/-! ### Private analytic helpers -/

private lemma exists_coord_ne_zero_real {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma dot_self_pos_real {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simp only [dotProduct, ← sq]
  obtain ⟨i, hi⟩ := exists_coord_ne_zero_real hx
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma zNormalize_mem_l2_of_ne_zero {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) :
    ((Real.sqrt (y ⬝ᵥ y))⁻¹ • y) ∈ l2UnitSphere n := by
  have hdot : 0 < y ⬝ᵥ y := dot_self_pos_real hy
  rw [mem_l2UnitSphere_iff, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hmul : (Real.sqrt (y ⬝ᵥ y))⁻¹ * ((Real.sqrt (y ⬝ᵥ y))⁻¹ * (y ⬝ᵥ y)) =
      (Real.sqrt (y ⬝ᵥ y) ^ 2)⁻¹ * (y ⬝ᵥ y) := by ring
  rw [hmul, Real.sq_sqrt hdot.le, inv_mul_cancel₀ hdot.ne']

private lemma sqrt_dot_pow_eq_rpow {n : ℕ} (m : ℕ) {y : Fin n → ℝ} (hy : y ≠ 0) :
    Real.sqrt (y ⬝ᵥ y) ^ m = (y ⬝ᵥ y) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (dot_self_pos_real hy).le]
  ring_nf

private lemma hasFDerivAt_dot_self_real {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y ⬝ᵥ y)
      ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  have hfun : (fun y : Fin n → ℝ ↦ y ⬝ᵥ y) = fun y ↦ ∑ i : Fin n, y i ^ 2 := by
    ext y; simp [dotProduct, sq]
  rw [hfun]
  refine (HasFDerivAt.fun_sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt).pow 2).congr_fderiv
    ?_
  ext v
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isZEigenpair_of_hasFDerivAt_diff_rpow {m n : ℕ} (hm : 1 ≤ m)
    {A : CubicTensor m n ℝ} {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (hderiv0 : A.homogFormFDeriv x - (A.homogForm x) • (((m : ℝ) / 2 *
      (x ⬝ᵥ x) ^ ((m : ℝ) / 2 - 1)) • ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) = 0) :
    A.IsZEigenpair (A.homogForm x) x := by
  have hm0 : 0 < m := by omega
  refine ⟨mem_l2UnitSphere_iff.mp hx, ?_⟩
  funext i
  have hv := DFunLike.congr_fun hderiv0 (Pi.single i (1 : ℝ))
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.zero_apply, homogFormFDeriv_apply,
    _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mem_l2UnitSphere_iff.mp hx,
    Real.one_rpow, mul_one, dotProduct_single] at hv
  have hsum : ∑ j : Fin n, x j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j = x i := by
    change x ⬝ᵥ Pi.single i 1 = x i; simp
  rw [hsum] at hv
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm0.ne') (by linarith)

private lemma hasFDerivAt_diff_rpow {m n : ℕ} (hm : 1 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) (lam : ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ A.homogForm y - lam * (y ⬝ᵥ y) ^ ((m : ℝ) / 2))
      (A.homogFormFDeriv x - lam • (((m : ℝ) / 2 * (x ⬝ᵥ x) ^ ((m : ℝ) / 2 - 1)) •
        ((2 : ℝ) • ∑ i : Fin n, (x i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))) x :=
  (hA.hasFDerivAt_homogForm hm x).sub
    (((hasFDerivAt_dot_self_real x).rpow_const
      (Or.inl (by simp [mem_l2UnitSphere_iff.mp hx]))).const_mul lam)

private lemma csSup_eq_pair_of_subset {s t : Set ℝ} {a : ℝ} (hsub : s ⊆ t) (ha : a ∈ s)
    (hbdd : BddAbove t) (hmax : ∀ y ∈ t, y ≤ a) : sSup s = a ∧ sSup t = a :=
  ⟨le_antisymm (csSup_le ⟨a, ha⟩ fun _ hy ↦ hmax _ (hsub hy)) (le_csSup (hbdd.mono hsub) ha),
   le_antisymm (csSup_le ⟨a, hsub ha⟩ hmax) (le_csSup hbdd (hsub ha))⟩

private lemma csInf_eq_pair_of_subset_pos {s t : Set ℝ} {a : ℝ} (hsub : s ⊆ t) (ha : a ∈ s)
    (hbdd : BddBelow t) (hmin : ∀ y ∈ t, a ≤ y) : sInf s = a ∧ sInf t = a :=
  ⟨le_antisymm (csInf_le (hbdd.mono hsub) ha) (le_csInf ⟨a, ha⟩ fun _ hy ↦ hmin _ (hsub hy)),
   le_antisymm (csInf_le hbdd (hsub ha)) (le_csInf ⟨a, hsub ha⟩ hmin)⟩

/-! ### Section 1: Complex E-eigenpairs and E-eigenvalues -/

section EEigenvalue
variable {m n : ℕ}

/-- Complex embedding of a real cubic tensor `A : CubicTensor m n ℝ` into `CubicTensor m n ℂ`. -/
def toComplex (A : CubicTensor m n ℝ) : CubicTensor m n ℂ := fun idx ↦ (A idx : ℂ)

/-- Definitional formula for `toComplex`. -/
theorem toComplex_def (A : CubicTensor m n ℝ) :
    A.toComplex = fun idx ↦ (A idx : ℂ) := rfl

/-- Entrywise formula for `toComplex`. -/
@[simp, grind =] theorem toComplex_apply (A : CubicTensor m n ℝ) (idx : Fin m → Fin n) :
    A.toComplex idx = (A idx : ℂ) := rfl

/-- `(lam, x) ∈ ℂ × (Fin n → ℂ)` is an **E-eigenpair** of `A` if `x ⬝ᵥ x = 1` and
`A.toComplex.vecContract x = lam • x`. -/
def IsEEigenpair (A : CubicTensor m n ℝ) (lam : ℂ) (x : Fin n → ℂ) : Prop :=
  x ⬝ᵥ x = 1 ∧ A.toComplex.vecContract x = lam • x

/-- Definitional formula for `IsEEigenpair`. -/
theorem isEEigenpair_def (A : CubicTensor m n ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    A.IsEEigenpair lam x = (x ⬝ᵥ x = 1 ∧ A.toComplex.vecContract x = lam • x) := rfl

/-- Characterization of `IsEEigenpair`. -/
@[simp, grind =] theorem isEEigenpair_iff (A : CubicTensor m n ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    A.IsEEigenpair lam x ↔ x ⬝ᵥ x = 1 ∧ A.toComplex.vecContract x = lam • x := Iff.rfl

/-- The complex dot-product normalization `x ⬝ᵥ x = 1` of an E-eigenpair. -/
theorem IsEEigenpair.dotProduct_eq_one {A : CubicTensor m n ℝ} {lam : ℂ} {x : Fin n → ℂ}
    (h : A.IsEEigenpair lam x) : x ⬝ᵥ x = 1 := h.1

/-- The vector contraction equation `A.toComplex.vecContract x = lam • x` of an E-eigenpair. -/
theorem IsEEigenpair.vecContract_eq {A : CubicTensor m n ℝ} {lam : ℂ} {x : Fin n → ℂ}
    (h : A.IsEEigenpair lam x) : A.toComplex.vecContract x = lam • x := h.2

/-- Every E-eigenvector is nonzero (since `x ⬝ᵥ x = 1`). -/
theorem IsEEigenpair.ne_zero {A : CubicTensor m n ℝ} {lam : ℂ} {x : Fin n → ℂ}
    (h : A.IsEEigenpair lam x) : x ≠ 0 := by
  intro h0; have h1 := h.1; rw [h0, zero_dotProduct] at h1; exact zero_ne_one h1

/-- Evaluating `A.toComplex.homogForm` at an E-eigenvector yields `lam` when `0 < m`. -/
theorem IsEEigenpair.homogForm_eq (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℂ}
    {x : Fin n → ℂ} (h : A.IsEEigenpair lam x) : A.toComplex.homogForm x = lam := by
  rw [← dotProduct_vecContract hm, h.2, dotProduct_smul, h.1, smul_eq_mul, mul_one]

/-- A real pair `(lam, x)` forms a Z-eigenpair of `A` iff its complexification forms an E-eigenpair.
-/
theorem isEEigenpair_ofReal_iff (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    A.IsEEigenpair (lam : ℂ) (fun i ↦ (x i : ℂ)) ↔ A.IsZEigenpair lam x := by
  have hdot : (fun i ↦ (x i : ℂ)) ⬝ᵥ (fun i ↦ (x i : ℂ)) = ((x ⬝ᵥ x : ℝ) : ℂ) := by
    simp [dotProduct]
  have hvec : A.toComplex.vecContract (fun i ↦ (x i : ℂ)) =
      fun i ↦ ((A.vecContract x i : ℝ) : ℂ) := by
    funext i
    by_cases hm : 0 < m
    · simp only [vecContract_apply_of_pos hm, toComplex_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      split_ifs <;> simp [Complex.ofReal_prod]
    · simp [vecContract_apply, hm]
  rw [isEEigenpair_iff, isZEigenpair_iff, hdot, hvec]
  constructor
  · rintro ⟨hd, hv⟩
    refine ⟨Complex.ofReal_injective (by simpa using hd), funext fun i ↦ ?_⟩
    exact Complex.ofReal_injective (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv i)
  · rintro ⟨hd, hv⟩
    refine ⟨by rw [hd]; norm_num, funext fun i ↦ ?_⟩
    have hi := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact_mod_cast hi

/-- Every Z-eigenpair of `A` is an E-eigenpair of `A` via `ℝ → ℂ`. -/
theorem IsZEigenpair.isEEigenpair {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsZEigenpair lam x) : A.IsEEigenpair (lam : ℂ) (fun i ↦ (x i : ℂ)) :=
  (isEEigenpair_ofReal_iff A lam x).mpr h

/-- `lam : ℂ` is an **E-eigenvalue** of `A` if there exists `x : Fin n → ℂ` forming an E-eigenpair.
-/
def IsEEigenvalue (A : CubicTensor m n ℝ) (lam : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, A.IsEEigenpair lam x

/-- Definitional formula for `IsEEigenvalue`. -/
theorem isEEigenvalue_def (A : CubicTensor m n ℝ) (lam : ℂ) :
    A.IsEEigenvalue lam = ∃ x : Fin n → ℂ, A.IsEEigenpair lam x := rfl

/-- Characterization of `IsEEigenvalue`. -/
@[simp, grind =] theorem isEEigenvalue_iff (A : CubicTensor m n ℝ) (lam : ℂ) :
    A.IsEEigenvalue lam ↔ ∃ x : Fin n → ℂ, A.IsEEigenpair lam x := Iff.rfl

/-- Every Z-eigenvalue of `A` embeds as an E-eigenvalue of `A`. -/
theorem IsZEigenvalue.isEEigenvalue_ofReal {A : CubicTensor m n ℝ} {lam : ℝ}
    (h : A.IsZEigenvalue lam) : A.IsEEigenvalue (lam : ℂ) :=
  let ⟨x, hx⟩ := h; ⟨fun i ↦ (x i : ℂ), hx.isEEigenpair⟩

end EEigenvalue

/-! ### Section 2: Maximal Z-eigenvalue and all-order Z-spectral theorems -/

section MaxZEigenvalue
variable {m n : ℕ}

/-- The supremum (maximum for symmetric tensors of order `m ≥ 1` and dimension `n ≥ 1`) of the
real Z-eigenvalue spectrum of `A`. -/
noncomputable def maxZEigenvalue (A : CubicTensor m n ℝ) : ℝ := sSup A.zEigenvalueSet

/-- Definitional formula for `maxZEigenvalue`. -/
theorem maxZEigenvalue_def (A : CubicTensor m n ℝ) :
    A.maxZEigenvalue = sSup A.zEigenvalueSet := rfl

/-- `maxZEigenvalue` is an upper bound for all Z-eigenvalues of `A` when `0 < m`. -/
theorem le_maxZEigenvalue_of_isZEigenvalue (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    (h : A.IsZEigenvalue lam) : lam ≤ A.maxZEigenvalue :=
  le_csSup (zEigenvalueSet_bddAbove hm A) h

/-- Any global minimizer of `A.homogForm` on `l2UnitSphere n` is a Z-eigenvector for symmetric `A`
of arbitrary positive order `m ≥ 1`. -/
theorem isZEigenpair_of_isMinOn_l2UnitSphere_pos (hm : 1 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (hmin : IsMinOn A.homogForm (l2UnitSphere n) x) : A.IsZEigenpair (A.homogForm x) x := by
  have hm0 : 0 < m := by omega
  set lam : ℝ := A.homogForm x
  have hle (y : Fin n → ℝ) : lam * (y ⬝ᵥ y) ^ ((m : ℝ) / 2) ≤ A.homogForm y := by
    by_cases hy : y = 0
    · subst hy; rw [homogForm_zero hm0 A]
      simp [Real.zero_rpow (show ((m : ℝ) / 2) ≠ 0 by positivity)]
    · have hrm : 0 < Real.sqrt (y ⬝ᵥ y) ^ m := pow_pos (Real.sqrt_pos.mpr (dot_self_pos_real hy)) m
      have hu : lam ≤ A.homogForm ((Real.sqrt (y ⬝ᵥ y))⁻¹ • y) :=
        hmin (zNormalize_mem_l2_of_ne_zero hy)
      rw [homogForm_smul, inv_pow, le_inv_mul_iff₀ hrm] at hu
      rwa [← sqrt_dot_pow_eq_rpow m hy, mul_comm]
  let φ : (Fin n → ℝ) → ℝ := fun y ↦ A.homogForm y - lam * (y ⬝ᵥ y) ^ ((m : ℝ) / 2)
  have hφ_min : IsLocalMin φ x := Filter.Eventually.of_forall fun y ↦ by
    rw [show φ x = 0 by simp [φ, lam, mem_l2UnitSphere_iff.mp hx]]; exact sub_nonneg.mpr (hle y)
  exact isZEigenpair_of_hasFDerivAt_diff_rpow hm hx
    (hφ_min.hasFDerivAt_eq_zero (hasFDerivAt_diff_rpow hm hA hx lam))

/-- Any global maximizer of `A.homogForm` on `l2UnitSphere n` is a Z-eigenvector for symmetric `A`
of arbitrary positive order `m ≥ 1`. -/
theorem isZEigenpair_of_isMaxOn_l2UnitSphere_pos (hm : 1 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (hmax : IsMaxOn A.homogForm (l2UnitSphere n) x) : A.IsZEigenpair (A.homogForm x) x := by
  have hm0 : 0 < m := by omega
  set lam : ℝ := A.homogForm x
  have hle (y : Fin n → ℝ) : A.homogForm y ≤ lam * (y ⬝ᵥ y) ^ ((m : ℝ) / 2) := by
    by_cases hy : y = 0
    · subst hy; rw [homogForm_zero hm0 A]
      simp [Real.zero_rpow (show ((m : ℝ) / 2) ≠ 0 by positivity)]
    · have hrm : 0 < Real.sqrt (y ⬝ᵥ y) ^ m := pow_pos (Real.sqrt_pos.mpr (dot_self_pos_real hy)) m
      have hu : A.homogForm ((Real.sqrt (y ⬝ᵥ y))⁻¹ • y) ≤ lam :=
        hmax (zNormalize_mem_l2_of_ne_zero hy)
      rw [homogForm_smul, inv_pow, inv_mul_le_iff₀ hrm] at hu
      rwa [← sqrt_dot_pow_eq_rpow m hy, mul_comm]
  let φ : (Fin n → ℝ) → ℝ := fun y ↦ A.homogForm y - lam * (y ⬝ᵥ y) ^ ((m : ℝ) / 2)
  have hφ_max : IsLocalMax φ x := Filter.Eventually.of_forall fun y ↦ by
    rw [show φ x = 0 by simp [φ, lam, mem_l2UnitSphere_iff.mp hx]]; exact sub_nonpos.mpr (hle y)
  exact isZEigenpair_of_hasFDerivAt_diff_rpow hm hx
    (hφ_max.hasFDerivAt_eq_zero (hasFDerivAt_diff_rpow hm hA hx lam))

/-- Existence of a minimum Z-eigenpair for any symmetric tensor of order `m ≥ 1` and dimension
`n ≥ 1`. -/
theorem exists_min_isZEigenpair_pos (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) :
    ∃ x ∈ l2UnitSphere n, A.IsZEigenpair (A.homogForm x) x ∧
      ∀ y ∈ l2UnitSphere n, A.homogForm x ≤ A.homogForm y := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_l2UnitSphere n).exists_isMinOn (nonempty_l2UnitSphere hn)
    (continuous_homogForm A).continuousOn
  exact ⟨x, hx, isZEigenpair_of_isMinOn_l2UnitSphere_pos hm hA hx hmin, fun y hy ↦ hmin hy⟩

/-- Existence of a maximum Z-eigenpair for any symmetric tensor of order `m ≥ 1` and dimension
`n ≥ 1`. -/
theorem exists_max_isZEigenpair_pos (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) :
    ∃ x ∈ l2UnitSphere n, A.IsZEigenpair (A.homogForm x) x ∧
      ∀ y ∈ l2UnitSphere n, A.homogForm y ≤ A.homogForm x := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_l2UnitSphere n).exists_isMaxOn (nonempty_l2UnitSphere hn)
    (continuous_homogForm A).continuousOn
  exact ⟨x, hx, isZEigenpair_of_isMaxOn_l2UnitSphere_pos hm hA hx hmax, fun y hy ↦ hmax hy⟩

private lemma minZEigenvalue_spec_pos (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) :
    ∃ x ∈ l2UnitSphere n, A.IsZEigenpair (A.homogForm x) x ∧
      A.minZEigenvalue = A.homogForm x ∧ sInf (A.homogForm '' l2UnitSphere n) = A.homogForm x := by
  obtain ⟨x, hx, hpair, hmin⟩ := exists_min_isZEigenpair_pos hm hn hA
  have h := csInf_eq_pair_of_subset_pos (zEigenvalueSet_subset_image_l2UnitSphere (by omega) A)
    ⟨x, hpair⟩ ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddBelow
    (by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy)
  exact ⟨x, hx, hpair, h.1, h.2⟩

private lemma maxZEigenvalue_spec_pos (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) :
    ∃ x ∈ l2UnitSphere n, A.IsZEigenpair (A.homogForm x) x ∧
      A.maxZEigenvalue = A.homogForm x ∧ sSup (A.homogForm '' l2UnitSphere n) = A.homogForm x := by
  obtain ⟨x, hx, hpair, hmax⟩ := exists_max_isZEigenpair_pos hm hn hA
  have h := csSup_eq_pair_of_subset (zEigenvalueSet_subset_image_l2UnitSphere (by omega) A)
    ⟨x, hpair⟩ ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddAbove
    (by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy)
  exact ⟨x, hx, hpair, h.1, h.2⟩

/-- Every symmetric real cubic tensor of order `m ≥ 1` and dimension `n ≥ 1` has at least one
Z-eigenvalue. -/
theorem zEigenvalueSet_nonempty_pos (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) : A.zEigenvalueSet.Nonempty := by
  obtain ⟨x, _, hpair, _⟩ := exists_max_isZEigenpair_pos hm hn hA
  exact ⟨A.homogForm x, x, hpair⟩

/-- `minZEigenvalue` coincides with the infimum of `A.homogForm` on `l2UnitSphere n` for any
symmetric tensor of order `m ≥ 1` and dimension `n ≥ 1`. -/
theorem minZEigenvalue_eq_sInf_l2UnitSphere_pos (hm : 1 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.minZEigenvalue = sInf (A.homogForm '' l2UnitSphere n) := by
  obtain ⟨_, _, _, h1, h2⟩ := minZEigenvalue_spec_pos hm hn hA; exact h1.trans h2.symm

/-- `maxZEigenvalue` coincides with the supremum of `A.homogForm` on `l2UnitSphere n` for any
symmetric tensor of order `m ≥ 1` and dimension `n ≥ 1`. -/
theorem maxZEigenvalue_eq_sSup_l2UnitSphere_pos (hm : 1 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.maxZEigenvalue = sSup (A.homogForm '' l2UnitSphere n) := by
  obtain ⟨_, _, _, h1, h2⟩ := maxZEigenvalue_spec_pos hm hn hA; exact h1.trans h2.symm

/-- `A.minZEigenvalue` is attained as the least value of `A.homogForm` on `l2UnitSphere n`. -/
theorem isLeast_homogForm_l2UnitSphere_minZEigenvalue (hm : 1 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    IsLeast (A.homogForm '' l2UnitSphere n) A.minZEigenvalue := by
  obtain ⟨x, hx, _, h1, _⟩ := minZEigenvalue_spec_pos hm hn hA
  refine ⟨⟨x, hx, h1.symm⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [minZEigenvalue_eq_sInf_l2UnitSphere_pos hm hn hA]
  exact csInf_le ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddBelow ⟨y, hy, rfl⟩

/-- `A.maxZEigenvalue` is attained as the greatest value of `A.homogForm` on `l2UnitSphere n`. -/
theorem isGreatest_homogForm_l2UnitSphere_maxZEigenvalue (hm : 1 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    IsGreatest (A.homogForm '' l2UnitSphere n) A.maxZEigenvalue := by
  obtain ⟨x, hx, _, h1, _⟩ := maxZEigenvalue_spec_pos hm hn hA
  refine ⟨⟨x, hx, h1.symm⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [maxZEigenvalue_eq_sSup_l2UnitSphere_pos hm hn hA]
  exact le_csSup ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddAbove ⟨y, hy, rfl⟩

/-- `A.minZEigenvalue` is a Z-eigenvalue of `A` for any symmetric tensor (`1 ≤ m`, `0 < n`). -/
theorem minZEigenvalue_mem_zEigenvalueSet_pos (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) : A.minZEigenvalue ∈ A.zEigenvalueSet := by
  obtain ⟨x, _, hpair, h1, _⟩ := minZEigenvalue_spec_pos hm hn hA; rw [h1]; exact ⟨x, hpair⟩

/-- `A.maxZEigenvalue` is a Z-eigenvalue of `A` for any symmetric tensor (`1 ≤ m`, `0 < n`). -/
theorem maxZEigenvalue_mem_zEigenvalueSet_pos (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) : A.maxZEigenvalue ∈ A.zEigenvalueSet := by
  obtain ⟨x, _, hpair, h1, _⟩ := maxZEigenvalue_spec_pos hm hn hA; rw [h1]; exact ⟨x, hpair⟩

/-- `A.minZEigenvalue ≤ A.homogForm x` for every `x ∈ l2UnitSphere n`. -/
theorem minZEigenvalue_le_homogForm_of_mem_l2UnitSphere_pos (hm : 1 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) :
    A.minZEigenvalue ≤ A.homogForm x :=
  (isLeast_homogForm_l2UnitSphere_minZEigenvalue hm hn hA).2 ⟨x, hx, rfl⟩

/-- `A.homogForm x ≤ A.maxZEigenvalue` for every `x ∈ l2UnitSphere n`. -/
theorem homogForm_le_maxZEigenvalue_of_mem_l2UnitSphere_pos (hm : 1 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) :
    A.homogForm x ≤ A.maxZEigenvalue :=
  (isGreatest_homogForm_l2UnitSphere_maxZEigenvalue hm hn hA).2 ⟨x, hx, rfl⟩

/-- For any symmetric tensor (`1 ≤ m`, `0 < n`), `A.minZEigenvalue ≤ A.maxZEigenvalue`. -/
theorem minZEigenvalue_le_maxZEigenvalue_pos (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) : A.minZEigenvalue ≤ A.maxZEigenvalue :=
  le_maxZEigenvalue_of_isZEigenvalue (by omega) (minZEigenvalue_mem_zEigenvalueSet_pos hm hn hA)

end MaxZEigenvalue

/-! ### Section 3: Algebraic laws for extremal Z-eigenvalues -/

section Algebra
variable {m n : ℕ}

/-- Negating a symmetric tensor swaps `maxZEigenvalue` and `-minZEigenvalue`. -/
theorem IsSymmetric.maxZEigenvalue_neg (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) : (-A).maxZEigenvalue = -A.minZEigenvalue := by
  rw [maxZEigenvalue_eq_sSup_l2UnitSphere_pos hm hn (isSymmetric_neg hA),
    minZEigenvalue_eq_sInf_l2UnitSphere_pos hm hn hA]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_l2UnitSphere hn).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [homogForm_neg, neg_le_neg_iff]
    exact csInf_le ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddBelow ⟨x, hx, rfl⟩
  · obtain ⟨x, hx, hval⟩ := (isLeast_homogForm_l2UnitSphere_minZEigenvalue hm hn hA).1
    rw [minZEigenvalue_eq_sInf_l2UnitSphere_pos hm hn hA] at hval
    rw [← hval, ← homogForm_neg A x]
    exact le_csSup ((isCompact_l2UnitSphere n).image (continuous_homogForm (-A))).bddAbove
      ⟨x, hx, rfl⟩

/-- Negating a symmetric tensor swaps `minZEigenvalue` and `-maxZEigenvalue`. -/
theorem IsSymmetric.minZEigenvalue_neg (hm : 1 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) : (-A).minZEigenvalue = -A.maxZEigenvalue := by
  have h := (isSymmetric_neg hA).maxZEigenvalue_neg hm hn
  rw [neg_neg] at h
  linarith

/-- Subadditivity of `maxZEigenvalue` on symmetric tensors:
`(A + B).maxZEigenvalue ≤ A.maxZEigenvalue + B.maxZEigenvalue`. -/
theorem IsSymmetric.maxZEigenvalue_add_le (hm : 1 ≤ m) (hn : 0 < n) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (A + B).maxZEigenvalue ≤ A.maxZEigenvalue + B.maxZEigenvalue := by
  rw [maxZEigenvalue_eq_sSup_l2UnitSphere_pos hm hn (isSymmetric_add hA hB)]
  refine csSup_le ((nonempty_l2UnitSphere hn).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [homogForm_add]
  exact add_le_add (homogForm_le_maxZEigenvalue_of_mem_l2UnitSphere_pos hm hn hA hx)
    (homogForm_le_maxZEigenvalue_of_mem_l2UnitSphere_pos hm hn hB hx)

/-- Superadditivity of `minZEigenvalue` on symmetric tensors:
`A.minZEigenvalue + B.minZEigenvalue ≤ (A + B).minZEigenvalue`. -/
theorem IsSymmetric.le_minZEigenvalue_add (hm : 1 ≤ m) (hn : 0 < n) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    A.minZEigenvalue + B.minZEigenvalue ≤ (A + B).minZEigenvalue := by
  rw [minZEigenvalue_eq_sInf_l2UnitSphere_pos hm hn (isSymmetric_add hA hB)]
  refine le_csInf ((nonempty_l2UnitSphere hn).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [homogForm_add]
  exact add_le_add (minZEigenvalue_le_homogForm_of_mem_l2UnitSphere_pos hm hn hA hx)
    (minZEigenvalue_le_homogForm_of_mem_l2UnitSphere_pos hm hn hB hx)

/-- Nonnegative scaling of `maxZEigenvalue` on symmetric tensors:
`(c • A).maxZEigenvalue = c * A.maxZEigenvalue` for `0 ≤ c`. -/
theorem IsSymmetric.maxZEigenvalue_smul_nonneg (hm : 1 ≤ m) (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (c • A).maxZEigenvalue = c * A.maxZEigenvalue := by
  obtain ⟨x, hx, hxval⟩ := (isGreatest_homogForm_l2UnitSphere_maxZEigenvalue hm hn hA).1
  rw [maxZEigenvalue_eq_sSup_l2UnitSphere_pos hm hn (isSymmetric_smul c hA)]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_l2UnitSphere hn).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [homogForm_smul_left]
    exact mul_le_mul_of_nonneg_left
      (homogForm_le_maxZEigenvalue_of_mem_l2UnitSphere_pos hm hn hA hy) hc
  · rw [← hxval, ← homogForm_smul_left]
    exact le_csSup ((isCompact_l2UnitSphere n).image (continuous_homogForm (c • A))).bddAbove
      ⟨x, hx, rfl⟩

end Algebra

/-! ### Section 4: Odd-order and complex E-eigenpair witnesses on `Fin 2` -/

section Witnesses

/-- `(2, ![0, 1])` is a Z-eigenpair of the odd-order symmetric tensor `diagonal (m := 3) ![1, 2]`.
-/
theorem isZEigenpair_diagonal_three_two_e1 :
    (diagonal (m := 3) ![(1 : ℝ), 2]).IsZEigenpair 2 ![0, 1] := by
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], ?_⟩
  funext i; rw [vecContract_diagonal (show 0 < 3 by decide)]; fin_cases i <;> norm_num

/-- `(-2, ![0, -1])` is a Z-eigenpair of `diagonal (m := 3) ![1, 2]`. -/
theorem isZEigenpair_diagonal_three_two_neg_e1 :
    (diagonal (m := 3) ![(1 : ℝ), 2]).IsZEigenpair (-2) ![0, -1] := by
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], ?_⟩
  funext i; rw [vecContract_diagonal (show 0 < 3 by decide)]; fin_cases i <;> norm_num

/-- Exact maximal Z-eigenvalue of the odd-order tensor `diagonal (m := 3) ![1, 2]`:
`maxZEigenvalue = 2`. -/
theorem maxZEigenvalue_diagonal_three_two :
    (diagonal (m := 3) ![(1 : ℝ), 2]).maxZEigenvalue = 2 := by
  refine le_antisymm ?_ (le_maxZEigenvalue_of_isZEigenvalue (by decide)
    ⟨_, isZEigenpair_diagonal_three_two_e1⟩)
  rw [maxZEigenvalue_eq_sSup_l2UnitSphere_pos (by decide) (by decide)
    (isDiagonal_diagonal _).isSymmetric]
  refine csSup_le ((nonempty_l2UnitSphere (by decide)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [homogForm_diagonal (by decide)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdot : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using mem_l2UnitSphere_iff.mp hx
  have hx0 : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
  have hx1 : x 1 ≤ 1 := by nlinarith [sq_nonneg (x 0)]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Exact minimal Z-eigenvalue of the odd-order tensor `diagonal (m := 3) ![1, 2]`:
`minZEigenvalue = -2`. -/
theorem minZEigenvalue_diagonal_three_two :
    (diagonal (m := 3) ![(1 : ℝ), 2]).minZEigenvalue = -2 := by
  refine le_antisymm (minZEigenvalue_le_of_isZEigenvalue (by decide)
    ⟨_, isZEigenpair_diagonal_three_two_neg_e1⟩) ?_
  rw [minZEigenvalue_eq_sInf_l2UnitSphere_pos (by decide) (by decide)
    (isDiagonal_diagonal _).isSymmetric]
  refine le_csInf ((nonempty_l2UnitSphere (by decide)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [homogForm_diagonal (by decide)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdot : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using mem_l2UnitSphere_iff.mp hx
  have hx0 : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
  have hx1 : -1 ≤ x 1 := by nlinarith [sq_nonneg (x 0)]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Concrete complex E-eigenpair witness on the non-diagonal symmetric order-2 tensor
`ofMatrix (Matrix.of ![![1, 2], ![2, 1]])` with complex eigenvector `![1 / √2, 1 / √2]` and
eigenvalue `3`. -/
theorem isEEigenpair_complex_symm_witness :
    (ofMatrix (Matrix.of ![![(1 : ℝ), 2], ![2, 1]])).IsEEigenpair 3
      (fun i ↦ ((![1 / Real.sqrt 2, 1 / Real.sqrt 2] i : ℝ) : ℂ)) := by
  refine IsZEigenpair.isEEigenpair ⟨?_, ?_⟩
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; linarith [hsq]
  · funext i
    rw [vecContract_two_eq_mulVec, toMatrix_ofMatrix]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

end Witnesses

end CubicTensor
