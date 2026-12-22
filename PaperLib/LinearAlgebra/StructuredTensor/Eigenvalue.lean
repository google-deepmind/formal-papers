module

public import PaperLib.LinearAlgebra.StructuredTensor.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Z-Eigenvalues and H-Eigenvalues of Real Cubic Tensors

Reusable Layer 3 spectral theory for symmetric real cubic tensors `A : CubicTensor m n ℝ` of
even order `m ≥ 2`, following Qi (2005) and Lim (2005). Existence of extremal Z- and
H-eigenpairs is proved via global minimization on the compact unit spheres `l2UnitSphere` and
`lpUnitSphere` followed by unconstrained Fréchet differentiation of the homogeneous difference
functionals `x ↦ A.homogForm x - lam * (x ⬝ᵥ x) ^ (m / 2)` and
`x ↦ A.homogForm x - lam * ∑ i, x i ^ m`.

## Main declarations

* `CubicTensor.powVec`: entrywise power `fun i ↦ x i ^ k` of a vector.
* `CubicTensor.l2UnitSphere`, `CubicTensor.lpUnitSphere`: real `ℓ₂` and `ℓₘ` unit spheres in
  `Fin n → ℝ`, with compactness, nonemptiness, and sharp norm comparison
  `CubicTensor.sum_sq_eq_dotProduct`, `CubicTensor.sum_pow_le_dotProduct_pow`.
* `CubicTensor.IsZEigenpair`, `CubicTensor.IsZEigenvalue`, `CubicTensor.zEigenvalueSet`,
  `CubicTensor.minZEigenvalue`: Z-eigenpairs, Z-spectrum, minimum Z-eigenvalue, and Qi's
  Z-spectral theorem (`exists_min_isZEigenpair`, `minZEigenvalue_eq_sInf_l2UnitSphere`,
  `minZEigenvalue_mem_zEigenvalueSet`, `minZEigenvalue_mul_dotProduct_pow_le`,
  `forall_ne_zero_homogForm_pos_iff_minZEigenvalue_pos`,
  `forall_homogForm_nonneg_iff_minZEigenvalue_nonneg`).
* `CubicTensor.IsHEigenpair`, `CubicTensor.IsHEigenvalue`, `CubicTensor.hEigenvalueSet`,
  `CubicTensor.minHEigenvalue`: H-eigenpairs, H-spectrum, minimum H-eigenvalue, and Qi's
  H-spectral theorem (`exists_min_isHEigenpair`, `minHEigenvalue_eq_sInf_lpUnitSphere`,
  `minHEigenvalue_mem_hEigenvalueSet`, `minHEigenvalue_mul_sum_pow_le`,
  `forall_ne_zero_homogForm_pos_iff_minHEigenvalue_pos`,
  `forall_homogForm_nonneg_iff_minHEigenvalue_nonneg`).
* `CubicTensor.minZEigenvalue_two_eq_minHEigenvalue`,
  `CubicTensor.minZEigenvalue_le_minHEigenvalue_of_nonneg`,
  `CubicTensor.minHEigenvalue_le_minZEigenvalue_of_nonpos`,
  `CubicTensor.minZEigenvalue_pos_iff_minHEigenvalue_pos`,
  `CubicTensor.hEigenvalueSet_identity`, `CubicTensor.minHEigenvalue_identity`: order-2
  coincidence, sharp Z/H comparisons, and the H-spectrum of `identity`.
* `Fin 2` positive, negative, and Z/H separation witnesses on `diagonal ![1, 2]` and
  `identity 4 2` (`minZEigenvalue_identity_four_two`, `minHEigenvalue_identity_four_two`,
  `minZEigenvalue_lt_minHEigenvalue_identity_four_two`,
  `exists_isZEigenvalue_not_isHEigenvalue_four_two`).

## References

* Maolin Che, Liqun Qi, Yimin Wei, *Positive Definite Tensors to Nonlinear Complementarity
  Problems*, arXiv:1501.02546 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Matrix

namespace CubicTensor

/-! ### Private analytic and algebraic helpers -/

private lemma dot_self_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 := by simp [dotProduct, sq]

private lemma dot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dot_self_eq_sum_sq]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma dot_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rw [dot_self_eq_sum_sq]; obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma sum_pow_nonneg_of_even {m n : ℕ} (hm : Even m) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, x i ^ m :=
  Finset.sum_nonneg fun i _ ↦ hm.pow_nonneg (x i)

private lemma sum_pow_pos_of_even {m n : ℕ} (hm : Even m) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : Fin n, x i ^ m := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
  exact Finset.sum_pos' (fun j _ ↦ hm.pow_nonneg (x j)) ⟨i, Finset.mem_univ i, hm.pow_pos hi⟩

private lemma add_pow_le_pow_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  calc a ^ (k + 1) + b ^ (k + 1) = a * a ^ k + b * b ^ k := by ring
    _ ≤ a * (a + b) ^ k + b * (a + b) ^ k := by
        gcongr; exacts [le_add_of_nonneg_right hb, le_add_of_nonneg_left ha]
    _ = (a + b) ^ (k + 1) := by ring

private lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_pow (by omega : p ≠ 0)]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h1 : f a ^ p + ∑ i ∈ s, f i ^ p ≤ f a ^ p + (∑ i ∈ s, f i) ^ p := by linarith [ih hfs]
    exact h1.trans (add_pow_le_pow_add (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg hfs) hp)

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_sum_pow {n : ℕ} (m : ℕ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ m)
      ((m : ℝ) • ∑ i : Fin n, (x i ^ (m - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  refine (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_coord i x).pow m).congr_fderiv ?_
  ext v; simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasFDerivAt_dot_self {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y ⬝ᵥ y)
      ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  have h := hasFDerivAt_sum_pow 2 x
  rw [show (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2) = fun y ↦ y ⬝ᵥ y from
    funext fun y ↦ (dot_self_eq_sum_sq y).symm] at h
  simpa using h

private lemma eq_smul_of_dot_fderiv_zero {m n : ℕ} (hm : 0 < m) (lam : ℝ)
    {w₁ w₂ : Fin n → ℝ}
    (h : ∀ v : Fin n → ℝ, (m : ℝ) * (w₁ ⬝ᵥ v) - lam * ((m : ℝ) * (w₂ ⬝ᵥ v)) = 0) :
    w₁ = lam • w₂ := by
  funext i; have hi := h (Pi.single i (1 : ℝ))
  simp only [dotProduct_single, mul_one] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') (by linarith)

private lemma csInf_eq_pair_of_subset {s t : Set ℝ} {a : ℝ} (hsub : s ⊆ t) (ha : a ∈ s)
    (hbdd : BddBelow t) (hmin : ∀ y ∈ t, a ≤ y) : sInf s = a ∧ sInf t = a :=
  ⟨le_antisymm (csInf_le (hbdd.mono hsub) ha) (le_csInf ⟨a, ha⟩ fun _ hy ↦ hmin _ (hsub hy)),
   le_antisymm (csInf_le hbdd (hsub ha)) (le_csInf ⟨a, hsub ha⟩ hmin)⟩

/-! ### Section 1: Entrywise power, unit spheres, and `ℓ₂`/`ℓₘ` norm comparison -/

section PowVec
variable {m n : ℕ}

/-- Entrywise `k`-th power `x^{[k]}` of a vector `x : Fin n → R`. -/
def powVec {R : Type*} [Monoid R] (k : ℕ) (x : Fin n → R) : Fin n → R := fun i ↦ x i ^ k

theorem powVec_def {R : Type*} [Monoid R] (k : ℕ) (x : Fin n → R) :
    powVec k x = fun i ↦ x i ^ k := rfl

@[simp, grind =] theorem powVec_apply {R : Type*} [Monoid R] (k : ℕ) (x : Fin n → R) (i : Fin n) :
    powVec k x i = x i ^ k := rfl

@[simp] theorem powVec_zero_exp {R : Type*} [Monoid R] (x : Fin n → R) :
    powVec 0 x = fun _ ↦ 1 := by funext i; simp

@[simp] theorem powVec_one_exp {R : Type*} [Monoid R] (x : Fin n → R) :
    powVec 1 x = x := by funext i; simp

/-- `powVec k 0 = 0` for `0 < k`. -/
theorem powVec_zero_vec {R : Type*} [MonoidWithZero R] {k : ℕ} (hk : 0 < k) :
    powVec k (0 : Fin n → R) = 0 := by funext i; simp [zero_pow hk.ne']

/-- Scaling law for `powVec` over a commutative monoid. -/
theorem powVec_smul {R : Type*} [CommMonoid R] (k : ℕ) (t : R) (x : Fin n → R) :
    powVec k (t • x) = t ^ k • powVec k x := by funext i; simp [mul_pow]

/-- Contracting `x` with `powVec (m - 1) x` gives `∑ i, x i ^ m` for `0 < m`. -/
theorem dotProduct_powVec {R : Type*} [CommSemiring R] (hm : 0 < m) (x : Fin n → R) :
    x ⬝ᵥ powVec (m - 1) x = ∑ i : Fin n, x i ^ m := by
  simp only [dotProduct, powVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_succ', Nat.sub_add_cancel hm]

/-- Vector contraction of `identity m n` equals `powVec (m - 1) x` when `0 < m`. -/
theorem vecContract_identity {R : Type*} [CommSemiring R] (hm : 0 < m) (x : Fin n → R) :
    (identity m n : CubicTensor m n R).vecContract x = powVec (m - 1) x := by
  funext i; rw [identity_def, vecContract_diagonal hm, one_mul, powVec_apply]

end PowVec

section UnitSpheres
variable {m n : ℕ}

/-- The Euclidean (`ℓ₂`) unit sphere `{x : Fin n → ℝ | x ⬝ᵥ x = 1}`. -/
def l2UnitSphere (n : ℕ) : Set (Fin n → ℝ) := {x | x ⬝ᵥ x = 1}

theorem l2UnitSphere_def (n : ℕ) : l2UnitSphere n = {x : Fin n → ℝ | x ⬝ᵥ x = 1} := rfl

@[simp, grind =] theorem mem_l2UnitSphere_iff {x : Fin n → ℝ} :
    x ∈ l2UnitSphere n ↔ x ⬝ᵥ x = 1 := Iff.rfl

/-- Every vector on `l2UnitSphere n` is nonzero. -/
theorem ne_zero_of_mem_l2UnitSphere {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) : x ≠ 0 := by
  intro h0; rw [mem_l2UnitSphere_iff, h0] at hx; norm_num at hx

/-- `l2UnitSphere n` is symmetric under negation. -/
theorem neg_mem_l2UnitSphere {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) : -x ∈ l2UnitSphere n := by
  rw [mem_l2UnitSphere_iff] at hx ⊢; simpa using hx

/-- Every standard basis vector lies on `l2UnitSphere n`. -/
theorem single_mem_l2UnitSphere (i : Fin n) : Pi.single i (1 : ℝ) ∈ l2UnitSphere n := by
  rw [mem_l2UnitSphere_iff, dot_self_eq_sum_sq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `l2UnitSphere n` is nonempty whenever `0 < n`. -/
theorem nonempty_l2UnitSphere (hn : 0 < n) : (l2UnitSphere n).Nonempty :=
  ⟨Pi.single ⟨0, hn⟩ 1, single_mem_l2UnitSphere ⟨0, hn⟩⟩

/-- `l2UnitSphere n` is closed in `Fin n → ℝ`. -/
theorem isClosed_l2UnitSphere (n : ℕ) : IsClosed (l2UnitSphere n) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ x ⬝ᵥ x) := by
    rw [show (fun x : Fin n → ℝ ↦ x ⬝ᵥ x) = fun x ↦ ∑ i : Fin n, x i ^ 2 from
      funext dot_self_eq_sum_sq]
    fun_prop
  exact isClosed_singleton.preimage hcont

/-- `l2UnitSphere n` is compact in `Fin n → ℝ`. -/
theorem isCompact_l2UnitSphere (n : ℕ) : IsCompact (l2UnitSphere n) := by
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
    (isClosed_l2UnitSphere n) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs]
  have hle : x i ^ 2 ≤ 1 := by
    have hs := Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    rw [← dot_self_eq_sum_sq, mem_l2UnitSphere_iff.mp hx] at hs; exact hs
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The `ℓₘ` unit sphere `{x : Fin n → ℝ | ∑ i, x i ^ m = 1}`. -/
def lpUnitSphere (m n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i : Fin n, x i ^ m = 1}

theorem lpUnitSphere_def (m n : ℕ) :
    lpUnitSphere m n = {x : Fin n → ℝ | ∑ i : Fin n, x i ^ m = 1} := rfl

@[simp, grind =] theorem mem_lpUnitSphere_iff {x : Fin n → ℝ} :
    x ∈ lpUnitSphere m n ↔ ∑ i : Fin n, x i ^ m = 1 := Iff.rfl

/-- For `m = 2`, `lpUnitSphere 2 n` coincides with `l2UnitSphere n`. -/
theorem lpUnitSphere_two_eq_l2UnitSphere (n : ℕ) : lpUnitSphere 2 n = l2UnitSphere n := by
  ext x; rw [mem_lpUnitSphere_iff, mem_l2UnitSphere_iff, dot_self_eq_sum_sq]

/-- Every vector on `lpUnitSphere m n` is nonzero when `0 < m`. -/
theorem ne_zero_of_mem_lpUnitSphere (hm : 0 < m) {x : Fin n → ℝ}
    (hx : x ∈ lpUnitSphere m n) : x ≠ 0 := by
  intro h0; rw [mem_lpUnitSphere_iff, h0] at hx; simp [zero_pow hm.ne'] at hx

/-- `lpUnitSphere m n` is symmetric under negation for even `m`. -/
theorem neg_mem_lpUnitSphere (hm : Even m) {x : Fin n → ℝ} (hx : x ∈ lpUnitSphere m n) :
    -x ∈ lpUnitSphere m n := by rw [mem_lpUnitSphere_iff] at hx ⊢; simpa [hm.neg_pow] using hx

/-- Every standard basis vector lies on `lpUnitSphere m n` when `0 < m`. -/
theorem single_mem_lpUnitSphere (hm : 0 < m) (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ lpUnitSphere m n := by
  rw [mem_lpUnitSphere_iff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji, zero_pow hm.ne']
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `lpUnitSphere m n` is nonempty whenever `0 < m` and `0 < n`. -/
theorem nonempty_lpUnitSphere (hm : 0 < m) (hn : 0 < n) : (lpUnitSphere m n).Nonempty :=
  ⟨Pi.single ⟨0, hn⟩ 1, single_mem_lpUnitSphere hm ⟨0, hn⟩⟩

/-- `lpUnitSphere m n` is closed in `Fin n → ℝ`. -/
theorem isClosed_lpUnitSphere (m n : ℕ) : IsClosed (lpUnitSphere m n) :=
  isClosed_singleton.preimage (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i ^ m)

/-- `lpUnitSphere m n` is compact in `Fin n → ℝ` for even `m > 0`. -/
theorem isCompact_lpUnitSphere (hm_even : Even m) (hm : 0 < m) (n : ℕ) :
    IsCompact (lpUnitSphere m n) := by
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
    (isClosed_lpUnitSphere m n) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs]
  have hpow : |x i| ^ m ≤ 1 := by
    rw [hm_even.pow_abs, ← mem_lpUnitSphere_iff.mp hx]
    exact Finset.single_le_sum (fun j _ ↦ hm_even.pow_nonneg (x j)) (Finset.mem_univ i)
  by_contra hgt; push Not at hgt; exact absurd (one_lt_pow₀ hgt hm.ne') (not_lt.mpr hpow)

/-- For `m = 2`, the sum of coordinate squares equals the Euclidean self dot product. -/
theorem sum_sq_eq_dotProduct (x : Fin n → ℝ) : ∑ i : Fin n, x i ^ 2 = x ⬝ᵥ x :=
  (dot_self_eq_sum_sq x).symm

/-- Sharp `ℓ₂`/`ℓₘ` norm comparison: for even `m ≥ 2`, `∑ i, x i ^ m ≤ (x ⬝ᵥ x) ^ (m / 2)`. -/
theorem sum_pow_le_dotProduct_pow (hm_even : Even m) (hm : 2 ≤ m) (x : Fin n → ℝ) :
    ∑ i : Fin n, x i ^ m ≤ (x ⬝ᵥ x) ^ (m / 2) := by
  have hm2 : 2 * (m / 2) = m := Nat.mul_div_cancel' hm_even.two_dvd
  have hterm : ∑ i : Fin n, x i ^ m = ∑ i : Fin n, (x i ^ 2) ^ (m / 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, hm2]
  rw [hterm, dot_self_eq_sum_sq]
  exact sum_pow_le_pow_sum Finset.univ (fun i _ ↦ sq_nonneg (x i)) (by omega)

/-- On `lpUnitSphere m n` with even `m ≥ 2`, `1 ≤ (x ⬝ᵥ x) ^ (m / 2)`. -/
theorem one_le_dotProduct_pow_of_mem_lpUnitSphere (hm_even : Even m) (hm : 2 ≤ m)
    {x : Fin n → ℝ} (hx : x ∈ lpUnitSphere m n) : 1 ≤ (x ⬝ᵥ x) ^ (m / 2) :=
  (mem_lpUnitSphere_iff.mp hx).symm.trans_le (sum_pow_le_dotProduct_pow hm_even hm x)

/-- On `l2UnitSphere n` with even `m ≥ 2`, `∑ i, x i ^ m ≤ 1`. -/
theorem sum_pow_le_one_of_mem_l2UnitSphere (hm_even : Even m) (hm : 2 ≤ m)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) : ∑ i : Fin n, x i ^ m ≤ 1 :=
  (sum_pow_le_dotProduct_pow hm_even hm x).trans_eq (by rw [mem_l2UnitSphere_iff.mp hx, one_pow])

end UnitSpheres

private noncomputable def zNormalize {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

private lemma zNormalize_mem_l2UnitSphere {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    zNormalize x ∈ l2UnitSphere n := by
  have hpos : 0 < x ⬝ᵥ x := dot_self_pos_of_ne_zero hx
  rw [mem_l2UnitSphere_iff, zNormalize, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hmul : (Real.sqrt (x ⬝ᵥ x))⁻¹ * ((Real.sqrt (x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ x)) =
      (Real.sqrt (x ⬝ᵥ x) ^ 2)⁻¹ * (x ⬝ᵥ x) := by ring
  rw [hmul, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma homogForm_zNormalize {m n : ℕ} (hm_even : Even m) (A : CubicTensor m n ℝ)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    A.homogForm (zNormalize x) = A.homogForm x / (x ⬝ᵥ x) ^ (m / 2) := by
  have hpos : 0 < x ⬝ᵥ x := dot_self_pos_of_ne_zero hx
  have hpow : Real.sqrt (x ⬝ᵥ x) ^ m = (x ⬝ᵥ x) ^ (m / 2) := calc
    Real.sqrt (x ⬝ᵥ x) ^ m = Real.sqrt (x ⬝ᵥ x) ^ (2 * (m / 2)) := by
      rw [Nat.mul_div_cancel' hm_even.two_dvd]
    _ = (Real.sqrt (x ⬝ᵥ x) ^ 2) ^ (m / 2) := pow_mul _ _ _
    _ = (x ⬝ᵥ x) ^ (m / 2) := by rw [Real.sq_sqrt hpos.le]
  rw [zNormalize, homogForm_smul, inv_pow, hpow, div_eq_inv_mul]

private noncomputable def lpNormalize (m : ℕ) {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  ((∑ i : Fin n, x i ^ m) ^ ((m : ℝ)⁻¹))⁻¹ • x

private lemma lpNormalize_pow_eq {m n : ℕ} (hm_even : Even m) (hm : 0 < m)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    ((∑ i : Fin n, x i ^ m) ^ ((m : ℝ)⁻¹)) ^ m = ∑ i : Fin n, x i ^ m := by
  have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even hm_even hx
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]

private lemma lpNormalize_mem_lpUnitSphere {m n : ℕ} (hm_even : Even m) (hm : 0 < m)
    {x : Fin n → ℝ} (hx : x ≠ 0) : lpNormalize m x ∈ lpUnitSphere m n := by
  have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even hm_even hx
  rw [mem_lpUnitSphere_iff, lpNormalize]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
  rw [lpNormalize_pow_eq hm_even hm hx, inv_mul_cancel₀ hs.ne']

private lemma homogForm_lpNormalize {m n : ℕ} (hm_even : Even m) (hm : 0 < m)
    (A : CubicTensor m n ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    A.homogForm (lpNormalize m x) = A.homogForm x / ∑ i : Fin n, x i ^ m := by
  rw [lpNormalize, homogForm_smul, inv_pow, lpNormalize_pow_eq hm_even hm hx, div_eq_inv_mul]

/-! ### Section 2: Z-eigenpairs, Z-eigenvalues, and Qi's Z-spectral theorem -/

section ZEigenvalue
variable {m n : ℕ}

/-- `(lam, x)` is a Z-eigenpair of `A` if `x ⬝ᵥ x = 1` and `A.vecContract x = lam • x`. -/
def IsZEigenpair (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ⬝ᵥ x = 1 ∧ A.vecContract x = lam • x

theorem isZEigenpair_def (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    A.IsZEigenpair lam x = (x ⬝ᵥ x = 1 ∧ A.vecContract x = lam • x) := rfl

@[simp, grind =] theorem isZEigenpair_iff (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    A.IsZEigenpair lam x ↔ x ⬝ᵥ x = 1 ∧ A.vecContract x = lam • x := Iff.rfl

/-- The eigenvector in a Z-eigenpair has unit `ℓ₂` norm squared. -/
theorem IsZEigenpair.dotProduct_eq_one {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsZEigenpair lam x) : x ⬝ᵥ x = 1 := h.1

/-- The vector contraction equation `A.vecContract x = lam • x` of a Z-eigenpair. -/
theorem IsZEigenpair.vecContract_eq {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsZEigenpair lam x) : A.vecContract x = lam • x := h.2

/-- A Z-eigenvector lies on `l2UnitSphere n`. -/
theorem IsZEigenpair.mem_l2UnitSphere {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsZEigenpair lam x) : x ∈ l2UnitSphere n := h.1

/-- A Z-eigenvector is nonzero. -/
theorem IsZEigenpair.ne_zero {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsZEigenpair lam x) : x ≠ 0 := ne_zero_of_mem_l2UnitSphere h.mem_l2UnitSphere

/-- Evaluating `A.homogForm` at a Z-eigenvector yields the corresponding Z-eigenvalue. -/
theorem IsZEigenpair.homogForm_eq (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : A.IsZEigenpair lam x) : A.homogForm x = lam := by
  rw [← dotProduct_vecContract hm, h.2, dotProduct_smul, h.1, smul_eq_mul, mul_one]

/-- For even `m > 0`, negating a Z-eigenvector preserves the Z-eigenpair. -/
theorem IsZEigenpair.neg (hm_even : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : A.IsZEigenpair lam x) : A.IsZEigenpair lam (-x) := by
  refine ⟨neg_mem_l2UnitSphere h.mem_l2UnitSphere, ?_⟩
  have hodd : Odd (m - 1) := by obtain ⟨k, rfl⟩ := hm_even; exact ⟨k - 1, by omega⟩
  rw [show -x = (-1 : ℝ) • x by simp, vecContract_smul, hodd.neg_one_pow, h.2]; simp [smul_comm]

/-- `lam` is a Z-eigenvalue of `A` if there exists a Z-eigenvector `x` with eigenvalue `lam`. -/
def IsZEigenvalue (A : CubicTensor m n ℝ) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, A.IsZEigenpair lam x

theorem isZEigenvalue_def (A : CubicTensor m n ℝ) (lam : ℝ) :
    A.IsZEigenvalue lam = ∃ x : Fin n → ℝ, A.IsZEigenpair lam x := rfl

@[simp, grind =] theorem isZEigenvalue_iff (A : CubicTensor m n ℝ) (lam : ℝ) :
    A.IsZEigenvalue lam ↔ ∃ x : Fin n → ℝ, A.IsZEigenpair lam x := Iff.rfl

/-- The set of all real Z-eigenvalues of `A`. -/
def zEigenvalueSet (A : CubicTensor m n ℝ) : Set ℝ := {lam | A.IsZEigenvalue lam}

theorem zEigenvalueSet_def (A : CubicTensor m n ℝ) :
    A.zEigenvalueSet = {lam | A.IsZEigenvalue lam} := rfl

@[simp, grind =] theorem mem_zEigenvalueSet_iff (A : CubicTensor m n ℝ) (lam : ℝ) :
    lam ∈ A.zEigenvalueSet ↔ A.IsZEigenvalue lam := Iff.rfl

/-- The infimum (minimum for even symmetric tensors) of the Z-eigenvalue spectrum of `A`. -/
noncomputable def minZEigenvalue (A : CubicTensor m n ℝ) : ℝ := sInf A.zEigenvalueSet

theorem minZEigenvalue_def (A : CubicTensor m n ℝ) :
    A.minZEigenvalue = sInf A.zEigenvalueSet := rfl

/-- Every Z-eigenvalue of `A` is a value of `A.homogForm` on `l2UnitSphere n`. -/
theorem zEigenvalueSet_subset_image_l2UnitSphere (hm : 0 < m) (A : CubicTensor m n ℝ) :
    A.zEigenvalueSet ⊆ A.homogForm '' l2UnitSphere n := by
  rintro lam ⟨x, hx⟩; exact ⟨x, hx.mem_l2UnitSphere, hx.homogForm_eq hm⟩

/-- The Z-eigenvalue set of any cubic tensor of order `m > 0` is bounded below. -/
theorem zEigenvalueSet_bddBelow (hm : 0 < m) (A : CubicTensor m n ℝ) :
    BddBelow A.zEigenvalueSet :=
  ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddBelow.mono
    (zEigenvalueSet_subset_image_l2UnitSphere hm A)

/-- The Z-eigenvalue set of any cubic tensor of order `m > 0` is bounded above. -/
theorem zEigenvalueSet_bddAbove (hm : 0 < m) (A : CubicTensor m n ℝ) :
    BddAbove A.zEigenvalueSet :=
  ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddAbove.mono
    (zEigenvalueSet_subset_image_l2UnitSphere hm A)

/-- `minZEigenvalue` is a lower bound for all Z-eigenvalues of `A`. -/
theorem minZEigenvalue_le_of_isZEigenvalue (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    (h : A.IsZEigenvalue lam) : A.minZEigenvalue ≤ lam :=
  csInf_le (zEigenvalueSet_bddBelow hm A) h

/-- Any minimizer of `A.homogForm` on `l2UnitSphere n` is a Z-eigenvector for symmetric `A`
of even order `m ≥ 2`. -/
theorem isZEigenpair_of_isMinOn_l2UnitSphere (hm_even : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) {x : Fin n → ℝ}
    (hx : x ∈ l2UnitSphere n) (hmin : IsMinOn A.homogForm (l2UnitSphere n) x) :
    A.IsZEigenpair (A.homogForm x) x := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 * (m / 2) = m := Nat.mul_div_cancel' hm_even.two_dvd
  set lam : ℝ := A.homogForm x
  have hle (y : Fin n → ℝ) : lam * (y ⬝ᵥ y) ^ (m / 2) ≤ A.homogForm y := by
    by_cases hy : y = 0
    · subst hy; rw [homogForm_zero hm0 A]; simp [zero_pow (by omega : m / 2 ≠ 0)]
    · have hpos : 0 < (y ⬝ᵥ y) ^ (m / 2) := pow_pos (dot_self_pos_of_ne_zero hy) _
      have hu : lam ≤ A.homogForm (zNormalize y) := hmin (zNormalize_mem_l2UnitSphere hy)
      rwa [homogForm_zNormalize hm_even A hy, le_div_iff₀ hpos] at hu
  let φ : (Fin n → ℝ) → ℝ := fun y ↦ A.homogForm y - lam * (y ⬝ᵥ y) ^ (m / 2)
  have hφ_min : IsLocalMin φ x := Filter.Eventually.of_forall fun y ↦ by
    rw [show φ x = 0 by simp [φ, lam, mem_l2UnitSphere_iff.mp hx]]; exact sub_nonneg.mpr (hle y)
  have hzero := hφ_min.hasFDerivAt_eq_zero <| (hA.hasFDerivAt_homogForm (by omega) x).sub
    (((hasFDerivAt_dot_self x).pow (m / 2)).const_mul lam)
  refine ⟨mem_l2UnitSphere_iff.mp hx, eq_smul_of_dot_fderiv_zero hm0 lam fun v ↦ ?_⟩
  have hv := DFunLike.congr_fun hzero v
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.zero_apply, homogFormFDeriv_apply,
    _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mem_l2UnitSphere_iff.mp hx,
    one_pow] at hv
  have hcast : ((m / 2 : ℕ) : ℝ) * 2 = (m : ℝ) := by
    have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hv' : (m : ℝ) * (A.vecContract x ⬝ᵥ v) -
      lam * (((m / 2 : ℕ) : ℝ) * (2 * (x ⬝ᵥ v))) = 0 := by simpa [dotProduct] using hv
  have hring : lam * (((m / 2 : ℕ) : ℝ) * (2 * (x ⬝ᵥ v))) = lam * ((m : ℝ) * (x ⬝ᵥ v)) := by
    rw [← mul_assoc ((m / 2 : ℕ) : ℝ) 2, hcast]
  linarith

/-- Qi's existence theorem for the minimum Z-eigenpair of a symmetric tensor of even order `m ≥ 2`
and dimension `n ≥ 1`. -/
theorem exists_min_isZEigenpair (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    ∃ x ∈ l2UnitSphere n, A.IsZEigenpair (A.homogForm x) x ∧
      ∀ y ∈ l2UnitSphere n, A.homogForm x ≤ A.homogForm y := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_l2UnitSphere n).exists_isMinOn (nonempty_l2UnitSphere hn)
    (continuous_homogForm A).continuousOn
  exact ⟨x, hx, isZEigenpair_of_isMinOn_l2UnitSphere hm_even hm hA hx hmin, fun y hy ↦ hmin hy⟩

private lemma minZEigenvalue_spec (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    ∃ x ∈ l2UnitSphere n, A.IsZEigenpair (A.homogForm x) x ∧
      A.minZEigenvalue = A.homogForm x ∧
      sInf (A.homogForm '' l2UnitSphere n) = A.homogForm x := by
  obtain ⟨x, hx, hpair, hmin⟩ := exists_min_isZEigenpair hm_even hm hn hA
  have h := csInf_eq_pair_of_subset (zEigenvalueSet_subset_image_l2UnitSphere (by omega) A)
    ⟨x, hpair⟩ ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddBelow
    (by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy)
  exact ⟨x, hx, hpair, h.1, h.2⟩

/-- Every symmetric real cubic tensor of even order `m ≥ 2` and dimension `n ≥ 1` has at least one
Z-eigenvalue. -/
theorem zEigenvalueSet_nonempty (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) : A.zEigenvalueSet.Nonempty := by
  obtain ⟨x, _, hpair, _⟩ := exists_min_isZEigenpair hm_even hm hn hA
  exact ⟨A.homogForm x, x, hpair⟩

/-- `minZEigenvalue` coincides with the infimum of `A.homogForm` on `l2UnitSphere n`. -/
theorem minZEigenvalue_eq_sInf_l2UnitSphere (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.minZEigenvalue = sInf (A.homogForm '' l2UnitSphere n) := by
  obtain ⟨_, _, _, h1, h2⟩ := minZEigenvalue_spec hm_even hm hn hA; exact h1.trans h2.symm

/-- The infimum `minZEigenvalue` is attained as an actual Z-eigenvalue of `A`. -/
theorem minZEigenvalue_mem_zEigenvalueSet (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) : A.minZEigenvalue ∈ A.zEigenvalueSet := by
  obtain ⟨x, _, hpair, h1, _⟩ := minZEigenvalue_spec hm_even hm hn hA; rw [h1]; exact ⟨x, hpair⟩

/-- `A.minZEigenvalue ≤ A.homogForm x` for every `x ∈ l2UnitSphere n`. -/
theorem minZEigenvalue_le_homogForm_of_mem_l2UnitSphere (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) : A.minZEigenvalue ≤ A.homogForm x := by
  rw [minZEigenvalue_eq_sInf_l2UnitSphere hm_even hm hn hA]
  exact csInf_le ((isCompact_l2UnitSphere n).image (continuous_homogForm A)).bddBelow ⟨x, hx, rfl⟩

/-- Exact degree-`m` Z-eigenvalue lower bound on all of `Fin n → ℝ`. -/
theorem minZEigenvalue_mul_dotProduct_pow_le (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (x : Fin n → ℝ) :
    A.minZEigenvalue * (x ⬝ᵥ x) ^ (m / 2) ≤ A.homogForm x := by
  by_cases hx : x = 0
  · subst hx; rw [homogForm_zero (by omega) A]; simp [zero_pow (by omega : m / 2 ≠ 0)]
  · have hpos : 0 < (x ⬝ᵥ x) ^ (m / 2) := pow_pos (dot_self_pos_of_ne_zero hx) _
    have hle := minZEigenvalue_le_homogForm_of_mem_l2UnitSphere hm_even hm hn hA
      (zNormalize_mem_l2UnitSphere hx)
    rwa [homogForm_zNormalize hm_even A hx, le_div_iff₀ hpos] at hle

/-- Qi (2005) Z-eigenvalue positivity characterization: `A.homogForm x > 0` for all `x ≠ 0` iff
`0 < A.minZEigenvalue`. -/
theorem forall_ne_zero_homogForm_pos_iff_minZEigenvalue_pos (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (∀ x : Fin n → ℝ, x ≠ 0 → 0 < A.homogForm x) ↔ 0 < A.minZEigenvalue := by
  constructor
  · intro hpos; obtain ⟨x, hx⟩ := minZEigenvalue_mem_zEigenvalueSet hm_even hm hn hA
    rw [← hx.homogForm_eq (by omega)]; exact hpos x hx.ne_zero
  · intro hlam x hx
    exact lt_of_lt_of_le (mul_pos hlam (pow_pos (dot_self_pos_of_ne_zero hx) _))
      (minZEigenvalue_mul_dotProduct_pow_le hm_even hm hn hA x)

/-- Nonnegativity characterization via Z-eigenvalues: `A.homogForm x ≥ 0` for all `x` iff
`0 ≤ A.minZEigenvalue`. -/
theorem forall_homogForm_nonneg_iff_minZEigenvalue_nonneg (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (∀ x : Fin n → ℝ, 0 ≤ A.homogForm x) ↔ 0 ≤ A.minZEigenvalue := by
  constructor
  · intro hnn; obtain ⟨x, hx⟩ := minZEigenvalue_mem_zEigenvalueSet hm_even hm hn hA
    rw [← hx.homogForm_eq (by omega)]; exact hnn x
  · intro hlam x
    exact le_trans (mul_nonneg hlam (pow_nonneg (dot_self_nonneg x) _))
      (minZEigenvalue_mul_dotProduct_pow_le hm_even hm hn hA x)

end ZEigenvalue

/-! ### Section 3: H-eigenpairs, H-eigenvalues, and Qi's H-spectral theorem -/

section HEigenvalue
variable {m n : ℕ}

/-- `(lam, x)` is an H-eigenpair of `A` if `x ≠ 0` and
`A.vecContract x = lam • powVec (m - 1) x`. -/
def IsHEigenpair (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ A.vecContract x = lam • powVec (m - 1) x

theorem isHEigenpair_def (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    A.IsHEigenpair lam x = (x ≠ 0 ∧ A.vecContract x = lam • powVec (m - 1) x) := rfl

@[simp, grind =] theorem isHEigenpair_iff (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    A.IsHEigenpair lam x ↔ x ≠ 0 ∧ A.vecContract x = lam • powVec (m - 1) x := Iff.rfl

/-- An H-eigenvector is nonzero. -/
theorem IsHEigenpair.ne_zero {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsHEigenpair lam x) : x ≠ 0 := h.1

/-- The vector contraction equation `A.vecContract x = lam • powVec (m - 1) x` of an
H-eigenpair. -/
theorem IsHEigenpair.vecContract_eq {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsHEigenpair lam x) : A.vecContract x = lam • powVec (m - 1) x := h.2

/-- Nonzero scalar multiples of an H-eigenvector remain H-eigenvectors for the same eigenvalue. -/
theorem IsHEigenpair.smul {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : A.IsHEigenpair lam x) : A.IsHEigenpair lam (c • x) :=
  ⟨smul_ne_zero hc h.1, by rw [vecContract_smul, h.2, powVec_smul, smul_comm]⟩

/-- Negating an H-eigenvector preserves the H-eigenpair. -/
theorem IsHEigenpair.neg {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsHEigenpair lam x) : A.IsHEigenpair lam (-x) := by
  simpa using h.smul (c := -1) (by norm_num)

/-- Evaluating `A.homogForm` at an H-eigenvector yields `lam * ∑ i, x i ^ m` for `0 < m`. -/
theorem IsHEigenpair.homogForm_eq (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : A.IsHEigenpair lam x) :
    A.homogForm x = lam * ∑ i : Fin n, x i ^ m := by
  rw [← dotProduct_vecContract hm, h.2, dotProduct_smul, smul_eq_mul, dotProduct_powVec hm]

/-- On `lpUnitSphere m n`, evaluating `A.homogForm` at an H-eigenvector yields `lam`. -/
theorem IsHEigenpair.homogForm_eq_of_mem_lpUnitSphere (hm : 0 < m) {A : CubicTensor m n ℝ}
    {lam : ℝ} {x : Fin n → ℝ} (hx : x ∈ lpUnitSphere m n) (h : A.IsHEigenpair lam x) :
    A.homogForm x = lam := by rw [h.homogForm_eq hm, mem_lpUnitSphere_iff.mp hx, mul_one]

/-- `lam` is an H-eigenvalue of `A` if there exists an H-eigenvector `x` with eigenvalue `lam`. -/
def IsHEigenvalue (A : CubicTensor m n ℝ) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, A.IsHEigenpair lam x

theorem isHEigenvalue_def (A : CubicTensor m n ℝ) (lam : ℝ) :
    A.IsHEigenvalue lam = ∃ x : Fin n → ℝ, A.IsHEigenpair lam x := rfl

@[simp, grind =] theorem isHEigenvalue_iff (A : CubicTensor m n ℝ) (lam : ℝ) :
    A.IsHEigenvalue lam ↔ ∃ x : Fin n → ℝ, A.IsHEigenpair lam x := Iff.rfl

/-- The set of all real H-eigenvalues of `A`. -/
def hEigenvalueSet (A : CubicTensor m n ℝ) : Set ℝ := {lam | A.IsHEigenvalue lam}

theorem hEigenvalueSet_def (A : CubicTensor m n ℝ) :
    A.hEigenvalueSet = {lam | A.IsHEigenvalue lam} := rfl

@[simp, grind =] theorem mem_hEigenvalueSet_iff (A : CubicTensor m n ℝ) (lam : ℝ) :
    lam ∈ A.hEigenvalueSet ↔ A.IsHEigenvalue lam := Iff.rfl

/-- The infimum (minimum for even symmetric tensors) of the H-eigenvalue spectrum of `A`. -/
noncomputable def minHEigenvalue (A : CubicTensor m n ℝ) : ℝ := sInf A.hEigenvalueSet

theorem minHEigenvalue_def (A : CubicTensor m n ℝ) :
    A.minHEigenvalue = sInf A.hEigenvalueSet := rfl

/-- For even `m > 0`, every H-eigenvalue of `A` is a value of `A.homogForm` on
`lpUnitSphere m n`. -/
theorem hEigenvalueSet_subset_image_lpUnitSphere (hm_even : Even m) (hm : 0 < m)
    (A : CubicTensor m n ℝ) : A.hEigenvalueSet ⊆ A.homogForm '' lpUnitSphere m n := by
  rintro lam ⟨x, hx⟩
  have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even hm_even hx.ne_zero
  have hr : ((∑ i : Fin n, x i ^ m) ^ ((m : ℝ)⁻¹))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.rpow_pos_of_pos hs _).ne'
  have hu := lpNormalize_mem_lpUnitSphere hm_even hm hx.ne_zero
  exact ⟨lpNormalize m x, hu, (hx.smul hr).homogForm_eq_of_mem_lpUnitSphere hm hu⟩

/-- For even `m > 0`, the H-eigenvalue set of any cubic tensor is bounded below. -/
theorem hEigenvalueSet_bddBelow (hm_even : Even m) (hm : 0 < m) (A : CubicTensor m n ℝ) :
    BddBelow A.hEigenvalueSet :=
  ((isCompact_lpUnitSphere hm_even hm n).image (continuous_homogForm A)).bddBelow.mono
    (hEigenvalueSet_subset_image_lpUnitSphere hm_even hm A)

/-- For even `m > 0`, the H-eigenvalue set of any cubic tensor is bounded above. -/
theorem hEigenvalueSet_bddAbove (hm_even : Even m) (hm : 0 < m) (A : CubicTensor m n ℝ) :
    BddAbove A.hEigenvalueSet :=
  ((isCompact_lpUnitSphere hm_even hm n).image (continuous_homogForm A)).bddAbove.mono
    (hEigenvalueSet_subset_image_lpUnitSphere hm_even hm A)

/-- `minHEigenvalue` is a lower bound for all H-eigenvalues of `A` when `m > 0` is even. -/
theorem minHEigenvalue_le_of_isHEigenvalue (hm_even : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} {lam : ℝ} (h : A.IsHEigenvalue lam) : A.minHEigenvalue ≤ lam :=
  csInf_le (hEigenvalueSet_bddBelow hm_even hm A) h

/-- Any minimizer of `A.homogForm` on `lpUnitSphere m n` is an H-eigenvector for symmetric `A`
of even order `m ≥ 2`. -/
theorem isHEigenpair_of_isMinOn_lpUnitSphere (hm_even : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) {x : Fin n → ℝ}
    (hx : x ∈ lpUnitSphere m n) (hmin : IsMinOn A.homogForm (lpUnitSphere m n) x) :
    A.IsHEigenpair (A.homogForm x) x := by
  have hm0 : 0 < m := by omega
  set lam : ℝ := A.homogForm x
  have hle (y : Fin n → ℝ) : lam * (∑ i : Fin n, y i ^ m) ≤ A.homogForm y := by
    by_cases hy : y = 0
    · subst hy; rw [homogForm_zero hm0 A]; simp [zero_pow hm0.ne']
    · have hs : 0 < ∑ i : Fin n, y i ^ m := sum_pow_pos_of_even hm_even hy
      have hu : lam ≤ A.homogForm (lpNormalize m y) :=
        hmin (lpNormalize_mem_lpUnitSphere hm_even hm0 hy)
      rwa [homogForm_lpNormalize hm_even hm0 A hy, le_div_iff₀ hs] at hu
  let ψ : (Fin n → ℝ) → ℝ := fun y ↦ A.homogForm y - lam * ∑ i : Fin n, y i ^ m
  have hψ_min : IsLocalMin ψ x := Filter.Eventually.of_forall fun y ↦ by
    rw [show ψ x = 0 by simp [ψ, lam, mem_lpUnitSphere_iff.mp hx]]; exact sub_nonneg.mpr (hle y)
  have hzero := hψ_min.hasFDerivAt_eq_zero <| (hA.hasFDerivAt_homogForm (by omega) x).sub
    ((hasFDerivAt_sum_pow m x).const_mul lam)
  refine ⟨ne_zero_of_mem_lpUnitSphere hm0 hx, eq_smul_of_dot_fderiv_zero hm0 lam fun v ↦ ?_⟩
  have hv := DFunLike.congr_fun hzero v
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.zero_apply, homogFormFDeriv_apply,
    _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hv
  simpa [dotProduct, powVec_apply] using hv

/-- Qi's existence theorem for the minimum H-eigenpair of a symmetric tensor of even order `m ≥ 2`
and dimension `n ≥ 1`. -/
theorem exists_min_isHEigenpair (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    ∃ x ∈ lpUnitSphere m n, A.IsHEigenpair (A.homogForm x) x ∧
      ∀ y ∈ lpUnitSphere m n, A.homogForm x ≤ A.homogForm y := by
  have hm0 : 0 < m := by omega
  obtain ⟨x, hx, hmin⟩ := (isCompact_lpUnitSphere hm_even hm0 n).exists_isMinOn
    (nonempty_lpUnitSphere hm0 hn) (continuous_homogForm A).continuousOn
  exact ⟨x, hx, isHEigenpair_of_isMinOn_lpUnitSphere hm_even hm hA hx hmin, fun y hy ↦ hmin hy⟩

private lemma minHEigenvalue_spec (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    ∃ x ∈ lpUnitSphere m n, A.IsHEigenpair (A.homogForm x) x ∧
      A.minHEigenvalue = A.homogForm x ∧
      sInf (A.homogForm '' lpUnitSphere m n) = A.homogForm x := by
  have hm0 : 0 < m := by omega
  obtain ⟨x, hx, hpair, hmin⟩ := exists_min_isHEigenpair hm_even hm hn hA
  have h := csInf_eq_pair_of_subset (hEigenvalueSet_subset_image_lpUnitSphere hm_even hm0 A)
    ⟨x, hpair⟩ ((isCompact_lpUnitSphere hm_even hm0 n).image (continuous_homogForm A)).bddBelow
    (by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy)
  exact ⟨x, hx, hpair, h.1, h.2⟩

/-- Every symmetric real cubic tensor of even order `m ≥ 2` and dimension `n ≥ 1` has at least one
H-eigenvalue. -/
theorem hEigenvalueSet_nonempty (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) : A.hEigenvalueSet.Nonempty := by
  obtain ⟨x, _, hpair, _⟩ := exists_min_isHEigenpair hm_even hm hn hA
  exact ⟨A.homogForm x, x, hpair⟩

/-- `minHEigenvalue` coincides with the infimum of `A.homogForm` on `lpUnitSphere m n`. -/
theorem minHEigenvalue_eq_sInf_lpUnitSphere (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.minHEigenvalue = sInf (A.homogForm '' lpUnitSphere m n) := by
  obtain ⟨_, _, _, h1, h2⟩ := minHEigenvalue_spec hm_even hm hn hA; exact h1.trans h2.symm

/-- The infimum `minHEigenvalue` is attained as an actual H-eigenvalue of `A`. -/
theorem minHEigenvalue_mem_hEigenvalueSet (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) : A.minHEigenvalue ∈ A.hEigenvalueSet := by
  obtain ⟨x, _, hpair, h1, _⟩ := minHEigenvalue_spec hm_even hm hn hA; rw [h1]; exact ⟨x, hpair⟩

/-- `A.minHEigenvalue ≤ A.homogForm x` for every `x ∈ lpUnitSphere m n`. -/
theorem minHEigenvalue_le_homogForm_of_mem_lpUnitSphere (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric)
    {x : Fin n → ℝ} (hx : x ∈ lpUnitSphere m n) : A.minHEigenvalue ≤ A.homogForm x := by
  rw [minHEigenvalue_eq_sInf_lpUnitSphere hm_even hm hn hA]
  exact csInf_le ((isCompact_lpUnitSphere hm_even (by omega) n).image
    (continuous_homogForm A)).bddBelow ⟨x, hx, rfl⟩

/-- Exact degree-`m` H-eigenvalue lower bound on all of `Fin n → ℝ`. -/
theorem minHEigenvalue_mul_sum_pow_le (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (x : Fin n → ℝ) :
    A.minHEigenvalue * (∑ i : Fin n, x i ^ m) ≤ A.homogForm x := by
  have hm0 : 0 < m := by omega
  by_cases hx : x = 0
  · subst hx; rw [homogForm_zero hm0 A]; simp [zero_pow hm0.ne']
  · have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even hm_even hx
    have hle := minHEigenvalue_le_homogForm_of_mem_lpUnitSphere hm_even hm hn hA
      (lpNormalize_mem_lpUnitSphere hm_even hm0 hx)
    rwa [homogForm_lpNormalize hm_even hm0 A hx, le_div_iff₀ hs] at hle

/-- Qi (2005) H-eigenvalue positivity characterization: `A.homogForm x > 0` for all `x ≠ 0` iff
`0 < A.minHEigenvalue`. -/
theorem forall_ne_zero_homogForm_pos_iff_minHEigenvalue_pos (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (∀ x : Fin n → ℝ, x ≠ 0 → 0 < A.homogForm x) ↔ 0 < A.minHEigenvalue := by
  constructor
  · intro hpos; obtain ⟨x, hx⟩ := minHEigenvalue_mem_hEigenvalueSet hm_even hm hn hA
    have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even hm_even hx.ne_zero
    have hval : 0 < A.homogForm x := hpos x hx.ne_zero
    rw [hx.homogForm_eq (by omega)] at hval; exact pos_of_mul_pos_left hval hs.le
  · intro hlam x hx
    exact lt_of_lt_of_le (mul_pos hlam (sum_pow_pos_of_even hm_even hx))
      (minHEigenvalue_mul_sum_pow_le hm_even hm hn hA x)

/-- Nonnegativity characterization via H-eigenvalues: `A.homogForm x ≥ 0` for all `x` iff
`0 ≤ A.minHEigenvalue`. -/
theorem forall_homogForm_nonneg_iff_minHEigenvalue_nonneg (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (∀ x : Fin n → ℝ, 0 ≤ A.homogForm x) ↔ 0 ≤ A.minHEigenvalue := by
  constructor
  · intro hnn; obtain ⟨x, hx⟩ := minHEigenvalue_mem_hEigenvalueSet hm_even hm hn hA
    have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even hm_even hx.ne_zero
    have hval : 0 ≤ A.homogForm x := hnn x
    rw [hx.homogForm_eq (by omega)] at hval; exact nonneg_of_mul_nonneg_left hval hs
  · intro hlam x
    exact le_trans (mul_nonneg hlam (sum_pow_nonneg_of_even hm_even x))
      (minHEigenvalue_mul_sum_pow_le hm_even hm hn hA x)

end HEigenvalue

/-! ### Section 4: Comparison between Z-eigenvalues and H-eigenvalues -/

section Comparison
variable {m n : ℕ}

/-- For order `m = 2`, a Z-eigenpair is exactly a unit-norm H-eigenpair. -/
theorem isZEigenpair_two_iff_isHEigenpair (A : CubicTensor 2 n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    A.IsZEigenpair lam x ↔ x ⬝ᵥ x = 1 ∧ A.IsHEigenpair lam x := by
  constructor
  · intro h; exact ⟨h.1, ne_zero_of_mem_l2UnitSphere h.1, by simpa [powVec_one_exp] using h.2⟩
  · rintro ⟨hdot, _, hvec⟩; exact ⟨hdot, by simpa [powVec_one_exp] using hvec⟩

/-- For order `m = 2`, Z-eigenvalues and H-eigenvalues coincide. -/
theorem isZEigenvalue_two_iff_isHEigenvalue (A : CubicTensor 2 n ℝ) (lam : ℝ) :
    A.IsZEigenvalue lam ↔ A.IsHEigenvalue lam := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, ((isZEigenpair_two_iff_isHEigenpair A lam x).mp hx).2⟩
  · rintro ⟨x, hx⟩
    have hr : (Real.sqrt (x ⬝ᵥ x))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero hx.ne_zero)).ne'
    exact ⟨zNormalize x, (isZEigenpair_two_iff_isHEigenpair A lam _).mpr
      ⟨zNormalize_mem_l2UnitSphere hx.ne_zero, hx.smul hr⟩⟩

/-- For order `m = 2`, `zEigenvalueSet` and `hEigenvalueSet` coincide. -/
theorem zEigenvalueSet_two_eq_hEigenvalueSet (A : CubicTensor 2 n ℝ) :
    A.zEigenvalueSet = A.hEigenvalueSet := by
  ext lam; exact isZEigenvalue_two_iff_isHEigenvalue A lam

/-- For order `m = 2`, `minZEigenvalue` and `minHEigenvalue` coincide. -/
theorem minZEigenvalue_two_eq_minHEigenvalue (A : CubicTensor 2 n ℝ) :
    A.minZEigenvalue = A.minHEigenvalue := by
  rw [minZEigenvalue_def, minHEigenvalue_def, zEigenvalueSet_two_eq_hEigenvalueSet]

/-- When `0 ≤ A.minZEigenvalue`, `A.minZEigenvalue ≤ A.minHEigenvalue`. -/
theorem minZEigenvalue_le_minHEigenvalue_of_nonneg (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hnn : 0 ≤ A.minZEigenvalue) :
    A.minZEigenvalue ≤ A.minHEigenvalue := by
  rw [minHEigenvalue_eq_sInf_lpUnitSphere hm_even hm hn hA]
  refine le_csInf ((nonempty_lpUnitSphere (by omega) hn).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  calc A.minZEigenvalue = A.minZEigenvalue * 1 := (mul_one _).symm
    _ ≤ A.minZEigenvalue * (x ⬝ᵥ x) ^ (m / 2) :=
        mul_le_mul_of_nonneg_left (one_le_dotProduct_pow_of_mem_lpUnitSphere hm_even hm hx) hnn
    _ ≤ A.homogForm x := minZEigenvalue_mul_dotProduct_pow_le hm_even hm hn hA x

/-- When `A.minHEigenvalue ≤ 0`, `A.minHEigenvalue ≤ A.minZEigenvalue`. -/
theorem minHEigenvalue_le_minZEigenvalue_of_nonpos (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hnp : A.minHEigenvalue ≤ 0) :
    A.minHEigenvalue ≤ A.minZEigenvalue := by
  rw [minZEigenvalue_eq_sInf_l2UnitSphere hm_even hm hn hA]
  refine le_csInf ((nonempty_l2UnitSphere hn).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  calc A.minHEigenvalue = A.minHEigenvalue * 1 := (mul_one _).symm
    _ ≤ A.minHEigenvalue * ∑ i : Fin n, x i ^ m :=
        mul_le_mul_of_nonpos_left (sum_pow_le_one_of_mem_l2UnitSphere hm_even hm hx) hnp
    _ ≤ A.homogForm x := minHEigenvalue_mul_sum_pow_le hm_even hm hn hA x

/-- Positivity of `minZEigenvalue` and `minHEigenvalue` are equivalent for symmetric even-order
tensors. -/
theorem minZEigenvalue_pos_iff_minHEigenvalue_pos (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    0 < A.minZEigenvalue ↔ 0 < A.minHEigenvalue :=
  (forall_ne_zero_homogForm_pos_iff_minZEigenvalue_pos hm_even hm hn hA).symm.trans
    (forall_ne_zero_homogForm_pos_iff_minHEigenvalue_pos hm_even hm hn hA)

/-- The H-eigenvalue spectrum of `identity m n` is `{1}` whenever `0 < m` and `0 < n`. -/
theorem hEigenvalueSet_identity (hm : 0 < m) (hn : 0 < n) :
    (identity m n : CubicTensor m n ℝ).hEigenvalueSet = {1} := by
  ext lam; simp only [mem_hEigenvalueSet_iff, isHEigenvalue_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx0, hvec⟩; obtain ⟨i, hi⟩ := exists_coord_ne_zero hx0
    have hcon := congrFun hvec i
    rw [vecContract_identity hm, powVec_apply, Pi.smul_apply, smul_eq_mul, powVec_apply] at hcon
    exact (mul_right_cancel₀ (pow_ne_zero _ hi) (by linarith)).symm
  · rintro rfl
    refine ⟨Pi.single ⟨0, hn⟩ 1, ne_zero_of_mem_l2UnitSphere (single_mem_l2UnitSphere ⟨0, hn⟩), ?_⟩
    rw [vecContract_identity hm, one_smul]

/-- The minimum H-eigenvalue of `identity m n` is `1` whenever `0 < m` and `0 < n`. -/
theorem minHEigenvalue_identity (hm : 0 < m) (hn : 0 < n) :
    (identity m n : CubicTensor m n ℝ).minHEigenvalue = 1 := by
  rw [minHEigenvalue_def, hEigenvalueSet_identity hm hn, csInf_singleton]

end Comparison

/-! ### Section 5: Non-vacuity and Z/H separation witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness for membership in `l2UnitSphere 2`. -/
theorem exists_mem_l2UnitSphere_two : ∃ x : Fin 2 → ℝ, x ∈ l2UnitSphere 2 :=
  nonempty_l2UnitSphere (by decide)

/-- Negative witness for membership in `l2UnitSphere 2`. -/
theorem exists_not_mem_l2UnitSphere_two : ∃ x : Fin 2 → ℝ, x ∉ l2UnitSphere 2 :=
  ⟨0, fun h ↦ ne_zero_of_mem_l2UnitSphere h rfl⟩

/-- Positive witness for membership in `lpUnitSphere 4 2`. -/
theorem exists_mem_lpUnitSphere_four_two : ∃ x : Fin 2 → ℝ, x ∈ lpUnitSphere 4 2 :=
  nonempty_lpUnitSphere (by decide) (by decide)

/-- Negative witness for membership in `lpUnitSphere 4 2`. -/
theorem exists_not_mem_lpUnitSphere_four_two : ∃ x : Fin 2 → ℝ, x ∉ lpUnitSphere 4 2 :=
  ⟨0, fun h ↦ ne_zero_of_mem_lpUnitSphere (by decide) h rfl⟩

/-- `(1, ![1, 0])` is a Z-eigenpair of `diagonal ![(1 : ℝ), 2]` of order `4`. -/
theorem isZEigenpair_diagonal_e0 : (diagonal (m := 4) ![(1 : ℝ), 2]).IsZEigenpair 1 ![1, 0] := by
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], ?_⟩
  funext i; rw [vecContract_diagonal (show 0 < 4 by decide)]; fin_cases i <;> norm_num

/-- `(2, ![0, 1])` is a Z-eigenpair of `diagonal ![(1 : ℝ), 2]` of order `4`. -/
theorem isZEigenpair_diagonal_e1 : (diagonal (m := 4) ![(1 : ℝ), 2]).IsZEigenpair 2 ![0, 1] := by
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], ?_⟩
  funext i; rw [vecContract_diagonal (show 0 < 4 by decide)]; fin_cases i <;> norm_num

/-- `(2, ![1, 0])` is not a Z-eigenpair of `diagonal ![(1 : ℝ), 2]` of order `4`. -/
theorem not_isZEigenpair_diagonal_e0_two :
    ¬ (diagonal (m := 4) ![(1 : ℝ), 2]).IsZEigenpair 2 ![1, 0] := by
  intro h; have h0 := congrFun h.2 0
  rw [vecContract_diagonal (show 0 < 4 by decide)] at h0; norm_num at h0

/-- `(1, ![1, 0])` is an H-eigenpair of `diagonal ![(1 : ℝ), 2]` of order `4`. -/
theorem isHEigenpair_diagonal_e0 : (diagonal (m := 4) ![(1 : ℝ), 2]).IsHEigenpair 1 ![1, 0] := by
  refine ⟨fun h ↦ by simpa using congrFun h 0, ?_⟩
  funext i; rw [vecContract_diagonal (show 0 < 4 by decide)]; fin_cases i <;> norm_num

/-- `(2, ![0, 1])` is an H-eigenpair of `diagonal ![(1 : ℝ), 2]` of order `4`. -/
theorem isHEigenpair_diagonal_e1 : (diagonal (m := 4) ![(1 : ℝ), 2]).IsHEigenpair 2 ![0, 1] := by
  refine ⟨fun h ↦ by simpa using congrFun h 1, ?_⟩
  funext i; rw [vecContract_diagonal (show 0 < 4 by decide)]; fin_cases i <;> norm_num

/-- `(2, ![1, 0])` is not an H-eigenpair of `diagonal ![(1 : ℝ), 2]` of order `4`. -/
theorem not_isHEigenpair_diagonal_e0_two :
    ¬ (diagonal (m := 4) ![(1 : ℝ), 2]).IsHEigenpair 2 ![1, 0] := by
  intro h; have h0 := congrFun h.2 0
  rw [vecContract_diagonal (show 0 < 4 by decide)] at h0; norm_num at h0

/-- `(1 / 2, ![1 / √2, 1 / √2])` is a Z-eigenpair of `identity 4 2`. -/
theorem isZEigenpair_identity_four_two_half :
    (identity 4 2 : CubicTensor 4 2 ℝ).IsZEigenpair (1 / 2)
      ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne]; linarith [hsq]
  · funext i
    rw [vecContract_identity (show 0 < 4 by decide), powVec_apply, Pi.smul_apply, smul_eq_mul]
    have hval : ![1 / Real.sqrt 2, 1 / Real.sqrt 2] i = 1 / Real.sqrt 2 := by fin_cases i <;> rfl
    rw [hval, show (4 : ℕ) - 1 = 3 by decide]
    have h3 : (1 / Real.sqrt 2) ^ 3 = (1 / Real.sqrt 2) ^ 2 * (1 / Real.sqrt 2) := by ring
    rw [h3, div_pow, one_pow, hsq]

/-- `0` is not a Z-eigenvalue of `identity 4 2`. -/
theorem not_isZEigenvalue_identity_four_two_zero :
    ¬ (identity 4 2 : CubicTensor 4 2 ℝ).IsZEigenvalue 0 := by
  rintro ⟨x, hx⟩; have hval := hx.homogForm_eq (show 0 < 4 by decide)
  rw [identity_def, homogForm_diagonal (show 0 < 4 by decide)] at hval
  have hpos : 0 < ∑ i : Fin 2, x i ^ 4 := sum_pow_pos_of_even (by decide) hx.ne_zero
  simp only [one_mul] at hval; linarith

/-- `0` is not an H-eigenvalue of `identity 4 2`. -/
theorem not_isHEigenvalue_identity_four_two_zero :
    ¬ (identity 4 2 : CubicTensor 4 2 ℝ).IsHEigenvalue 0 := by
  intro h; have hmem : (0 : ℝ) ∈ (identity 4 2 : CubicTensor 4 2 ℝ).hEigenvalueSet := h
  rw [hEigenvalueSet_identity (show 0 < 4 by decide) (show 0 < 2 by decide)] at hmem
  norm_num at hmem

/-- `1 / 2` is not an H-eigenvalue of `identity 4 2`. -/
theorem not_isHEigenvalue_identity_four_two_half :
    ¬ (identity 4 2 : CubicTensor 4 2 ℝ).IsHEigenvalue (1 / 2) := by
  intro h; have hmem : (1 / 2 : ℝ) ∈ (identity 4 2 : CubicTensor 4 2 ℝ).hEigenvalueSet := h
  rw [hEigenvalueSet_identity (show 0 < 4 by decide) (show 0 < 2 by decide)] at hmem
  norm_num at hmem

/-- Exact minimum Z-eigenvalue of `identity 4 2`: `minZEigenvalue = 1 / 2`. -/
theorem minZEigenvalue_identity_four_two :
    (identity 4 2 : CubicTensor 4 2 ℝ).minZEigenvalue = 1 / 2 := by
  apply le_antisymm
  · exact minZEigenvalue_le_of_isZEigenvalue (show 0 < 4 by decide)
      ⟨_, isZEigenpair_identity_four_two_half⟩
  · rw [minZEigenvalue_eq_sInf_l2UnitSphere (by decide) (by decide) (by decide)
      (isDiagonal_identity 4 2).isSymmetric]
    refine le_csInf ((nonempty_l2UnitSphere (by decide)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [identity_def, homogForm_diagonal (show 0 < 4 by decide)]
    simp only [one_mul, Fin.sum_univ_two]
    have hdot : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      simpa [dot_self_eq_sum_sq, Fin.sum_univ_two] using mem_l2UnitSphere_iff.mp hx
    nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2)]

/-- Exact minimum H-eigenvalue of `identity 4 2`: `minHEigenvalue = 1`. -/
theorem minHEigenvalue_identity_four_two :
    (identity 4 2 : CubicTensor 4 2 ℝ).minHEigenvalue = 1 :=
  minHEigenvalue_identity (by decide) (by decide)

/-- Strict separation between minimum Z-eigenvalue and minimum H-eigenvalue on `identity 4 2`. -/
theorem minZEigenvalue_lt_minHEigenvalue_identity_four_two :
    (identity 4 2 : CubicTensor 4 2 ℝ).minZEigenvalue <
      (identity 4 2 : CubicTensor 4 2 ℝ).minHEigenvalue := by
  rw [minZEigenvalue_identity_four_two, minHEigenvalue_identity_four_two]; norm_num

/-- Positive non-vacuity witness for `IsZEigenpair` on `Fin 2`. -/
theorem exists_isZEigenpair_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ) (x : Fin 2 → ℝ), A.IsZEigenpair lam x :=
  ⟨diagonal ![1, 2], 1, ![1, 0], isZEigenpair_diagonal_e0⟩

/-- Negative witness for `IsZEigenpair` on `Fin 2`. -/
theorem exists_not_isZEigenpair_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ) (x : Fin 2 → ℝ), ¬ A.IsZEigenpair lam x :=
  ⟨diagonal ![1, 2], 2, ![1, 0], not_isZEigenpair_diagonal_e0_two⟩

/-- Positive non-vacuity witness for `IsZEigenvalue` on `Fin 2`. -/
theorem exists_isZEigenvalue_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ), A.IsZEigenvalue lam :=
  ⟨diagonal ![1, 2], 1, ![1, 0], isZEigenpair_diagonal_e0⟩

/-- Negative witness for `IsZEigenvalue` on `Fin 2`. -/
theorem exists_not_isZEigenvalue_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ), ¬ A.IsZEigenvalue lam :=
  ⟨identity 4 2, 0, not_isZEigenvalue_identity_four_two_zero⟩

/-- Positive non-vacuity witness for `IsHEigenpair` on `Fin 2`. -/
theorem exists_isHEigenpair_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ) (x : Fin 2 → ℝ), A.IsHEigenpair lam x :=
  ⟨diagonal ![1, 2], 1, ![1, 0], isHEigenpair_diagonal_e0⟩

/-- Negative witness for `IsHEigenpair` on `Fin 2`. -/
theorem exists_not_isHEigenpair_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ) (x : Fin 2 → ℝ), ¬ A.IsHEigenpair lam x :=
  ⟨diagonal ![1, 2], 2, ![1, 0], not_isHEigenpair_diagonal_e0_two⟩

/-- Positive non-vacuity witness for `IsHEigenvalue` on `Fin 2`. -/
theorem exists_isHEigenvalue_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ), A.IsHEigenvalue lam :=
  ⟨diagonal ![1, 2], 1, ![1, 0], isHEigenpair_diagonal_e0⟩

/-- Negative witness for `IsHEigenvalue` on `Fin 2`. -/
theorem exists_not_isHEigenvalue_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ), ¬ A.IsHEigenvalue lam :=
  ⟨identity 4 2, 0, not_isHEigenvalue_identity_four_two_zero⟩

/-- Strict separation witness: a Z-eigenvalue of `identity 4 2` that is not an H-eigenvalue. -/
theorem exists_isZEigenvalue_not_isHEigenvalue_four_two :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ), A.IsZEigenvalue lam ∧ ¬ A.IsHEigenvalue lam :=
  ⟨identity 4 2, 1 / 2, ⟨_, isZEigenpair_identity_four_two_half⟩,
    not_isHEigenvalue_identity_four_two_half⟩

end Witnesses

end CubicTensor
