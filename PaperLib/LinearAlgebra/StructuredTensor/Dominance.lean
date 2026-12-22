module

public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Positive Semidefiniteness, P₀-Tensors, Z-Tensors, and Diagonal Dominance

Reusable positivity, spectral, and structural theory for cubic tensors
`CubicTensor m n R := (Fin m → Fin n) → R`, building on `StructuredTensor.Basic`,
`StructuredTensor.Positivity`, and `StructuredTensor.Eigenvalue`.

## Main declarations

* Positive semidefiniteness and $P_0$-tensors: `CubicTensor.IsPosSemidef`,
  `CubicTensor.IsP0Tensor` (`_def` / `@[simp, grind =]` `_iff` APIs), closure laws,
  diagonal/identity criteria, odd-order vanishing of `IsPosSemidef`, and the order-2 symmetric
  matrix equivalence `CubicTensor.IsSymmetric.isPosSemidef_two_iff_posSemidef_toMatrix`.
* Song–Qi spectral theory for $P$- and $P_0$-tensors: `CubicTensor.IsPTensor.hEigenvalue_pos`,
  `CubicTensor.IsP0Tensor.hEigenvalue_nonneg`, `CubicTensor.IsPTensor.zEigenvalue_pos`,
  `CubicTensor.IsP0Tensor.zEigenvalue_nonneg`, `CubicTensor.IsZEigenpair.neg_of_odd`,
  `CubicTensor.IsPTensor.not_isZEigenvalue_of_odd`,
  `CubicTensor.IsP0Tensor.zEigenvalue_eq_zero_of_odd`, `CubicTensor.not_isPTensor_of_odd`,
  `CubicTensor.IsSymmetric.isPTensor_iff_isPosDef`, and
  `CubicTensor.IsSymmetric.isP0Tensor_iff_isPosSemidef` (for both even and odd orders `m ≥ 1`).
* $Z$-tensors, row sums, and diagonal dominance: `CubicTensor.IsZTensor`,
  `CubicTensor.rowSum`, `CubicTensor.offDiagRowAbsSum`, `CubicTensor.IsDiagDominant`,
  `CubicTensor.IsStrictlyDiagDominant`, `CubicTensor.IsDiagDominant.isP0Tensor`,
  `CubicTensor.IsStrictlyDiagDominant.isPTensor`,
  `CubicTensor.IsDiagDominant.isPosSemidef_of_isSymmetric`, and
  `CubicTensor.IsStrictlyDiagDominant.isPosDef_of_isSymmetric`.
* Principal sub-tensors and partially all-one tensors: `CubicTensor.principalSubtensor`,
  `CubicTensor.IsPrincipalSubtensor`, closure under `IsSymmetric`, `IsPosDef`, `IsPosSemidef`,
  `IsPTensor`, `IsP0Tensor`, and `IsZTensor`, together with `CubicTensor.partiallyAllOne`,
  `CubicTensor.allOne`, `CubicTensor.homogForm_partiallyAllOne`,
  `CubicTensor.isPosSemidef_partiallyAllOne`, and `CubicTensor.rowSum_partiallyAllOne`.
* Concrete `Fin 2` witnesses: `CubicTensor.p0NonPsdNonPWitness`,
  `CubicTensor.zDiagDomNonSymmWitness`, and positive, negative, and separation `exists_*`
  theorems.

## References

* Pingzhi Yuan, Lihua You, *Some remarks on P, P_0, B and B_0 tensors*, arXiv:1405.1288 (2014)
  (source licensed under CC BY 3.0).
-/

public section

open scoped Matrix

namespace CubicTensor

/-! ### Private algebraic and analytic helpers -/

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma dot_self_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 := by simp [dotProduct, sq]

private lemma dot_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  rw [dot_self_eq_sum_sq]; obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma single_one_ne_zero {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
  have hi := congrFun h i; simp at hi

private lemma homogForm_single_one {m n : ℕ} (A : CubicTensor m n ℝ) (i : Fin n) :
    A.homogForm (Pi.single i 1) = A (fun _ ↦ i) := by
  rw [homogForm_def, Finset.sum_eq_single (fun _ : Fin m ↦ i)]
  · simp
  · intro idx _ hne
    have ⟨k, hk⟩ : ∃ k : Fin m, idx k ≠ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hk]), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma vecContract_single_one_self {m n : ℕ} (hm : 0 < m) (A : CubicTensor m n ℝ)
    (i : Fin n) : A.vecContract (Pi.single i 1) i = A (fun _ ↦ i) := by
  rw [vecContract_apply_of_pos hm, Finset.sum_eq_single (fun _ : Fin m ↦ i)]
  · simp
  · intro idx _ hne; split_ifs with h0
    · have ⟨k, hk⟩ : ∃ k : Fin m, idx k ≠ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have hkne : k ≠ ⟨0, hm⟩ := fun hk0 ↦ hk (by simpa [hk0] using h0)
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩)
        (by simp [Pi.single_eq_of_ne hk]), mul_zero]
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_dot_self {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y ⬝ᵥ y)
      ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2)
      ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_coord i x).pow 2).congr_fderiv ?_
    ext v; simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [show (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2) = fun y ↦ y ⬝ᵥ y from
    funext fun y ↦ (dot_self_eq_sum_sq y).symm] at hsum

private lemma smul_mem_l2UnitSphere_of_pos {n : ℕ} {z : Fin n → ℝ} (hz : 0 < z ⬝ᵥ z) :
    (Real.sqrt (z ⬝ᵥ z))⁻¹ • z ∈ l2UnitSphere n := by
  rw [mem_l2UnitSphere_iff, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hmul : (Real.sqrt (z ⬝ᵥ z))⁻¹ * ((Real.sqrt (z ⬝ᵥ z))⁻¹ * (z ⬝ᵥ z)) =
      (Real.sqrt (z ⬝ᵥ z) ^ 2)⁻¹ * (z ⬝ᵥ z) := by ring
  rw [hmul, Real.sq_sqrt hz.le, inv_mul_cancel₀ hz.ne']

private lemma isZEigenpair_of_isMinOn_l2UnitSphere_pos {m n : ℕ} (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) {x : Fin n → ℝ}
    (hx : x ∈ l2UnitSphere n) (hmin : IsMinOn A.homogForm (l2UnitSphere n) x) :
    A.IsZEigenpair (A.homogForm x) x := by
  set lam : ℝ := A.homogForm x
  have hle (z : Fin n → ℝ) (hz : 0 < z ⬝ᵥ z) :
      lam * (z ⬝ᵥ z) ^ ((m : ℝ) / 2) ≤ A.homogForm z := by
    let r : ℝ := (Real.sqrt (z ⬝ᵥ z))⁻¹
    have hrpow : Real.sqrt (z ⬝ᵥ z) ^ m = (z ⬝ᵥ z) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]; congr 1; ring
    have hpow_pos : 0 < (z ⬝ᵥ z) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hz _
    have hu : lam ≤ A.homogForm (r • z) := hmin (smul_mem_l2UnitSphere_of_pos hz)
    rwa [homogForm_smul, inv_pow, hrpow, ← div_eq_inv_mul, le_div_iff₀ hpow_pos] at hu
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ A.homogForm z - lam * (z ⬝ᵥ z) ^ ((m : ℝ) / 2)
  have hcont_dot : Continuous (fun z : Fin n → ℝ ↦ z ⬝ᵥ z) := by
    rw [show (fun z : Fin n → ℝ ↦ z ⬝ᵥ z) = fun z ↦ ∑ i : Fin n, z i ^ 2 from
      funext dot_self_eq_sum_sq]
    fun_prop
  have hxU : x ∈ {z : Fin n → ℝ | 0 < z ⬝ᵥ z} := by
    rw [Set.mem_ofPred_eq, mem_l2UnitSphere_iff.mp hx]; exact zero_lt_one
  have hφ_min : IsLocalMin φ x := by
    refine Filter.Eventually.mono ((isOpen_lt continuous_const hcont_dot).mem_nhds hxU) ?_
    intro z hz
    rw [show φ x = 0 by simp [φ, lam, mem_l2UnitSphere_iff.mp hx]]
    exact sub_nonneg.mpr (hle z hz)
  have hx_ne : x ⬝ᵥ x ≠ 0 := by rw [mem_l2UnitSphere_iff.mp hx]; exact one_ne_zero
  have hrpow : HasFDerivAt ((fun t : ℝ ↦ t ^ ((m : ℝ) / 2)) ∘ fun z : Fin n → ℝ ↦ z ⬝ᵥ z)
      ((((m : ℝ) / 2) * (x ⬝ᵥ x) ^ ((m : ℝ) / 2 - 1)) • ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx_ne)).comp_hasFDerivAt
      (f := fun z : Fin n → ℝ ↦ z ⬝ᵥ z) x (hasFDerivAt_dot_self x)
  have hzero := hφ_min.hasFDerivAt_eq_zero <|
    (hA.hasFDerivAt_homogForm hm x).sub (hrpow.const_mul lam)
  refine ⟨mem_l2UnitSphere_iff.mp hx, funext fun i ↦ ?_⟩
  have hv := DFunLike.congr_fun hzero (Pi.single i (1 : ℝ))
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.zero_apply, homogFormFDeriv_apply,
    _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mem_l2UnitSphere_iff.mp hx, Real.one_rpow] at hv
  change (m : ℝ) * (A.vecContract x ⬝ᵥ Pi.single i (1 : ℝ)) -
      lam * ((m : ℝ) / 2 * 1 * (2 * (x ⬝ᵥ Pi.single i (1 : ℝ)))) = 0 at hv
  simp only [dotProduct_single, mul_one] at hv
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') (by linarith)

/-! ### Section 1: Positive semidefinite and P₀-tensors -/

section PosSemidefAndP0
variable {m n : ℕ}

/-- A real cubic tensor `A` is **positive semidefinite** if `0 ≤ A.homogForm x` for all
`x : Fin n → ℝ`. -/
@[expose] def IsPosSemidef (A : CubicTensor m n ℝ) : Prop := ∀ x : Fin n → ℝ, 0 ≤ A.homogForm x

/-- Definitional expansion of `CubicTensor.IsPosSemidef`. -/
theorem isPosSemidef_def (A : CubicTensor m n ℝ) :
    A.IsPosSemidef = (∀ x : Fin n → ℝ, 0 ≤ A.homogForm x) := rfl

/-- Characterization of `CubicTensor.IsPosSemidef`. -/
@[simp, grind =] theorem isPosSemidef_iff (A : CubicTensor m n ℝ) :
    A.IsPosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ A.homogForm x := Iff.rfl

/-- Every positive definite cubic tensor of order `0 < m` is positive semidefinite. -/
theorem IsPosDef.isPosSemidef (hm : 0 < m) {A : CubicTensor m n ℝ} (hA : A.IsPosDef) :
    A.IsPosSemidef := hA.homogForm_nonneg hm

/-- Every positive semidefinite cubic tensor is copositive. -/
theorem IsPosSemidef.isCopositive {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef) :
    A.IsCopositive := fun x _ ↦ hA x

/-- The zero tensor is positive semidefinite. -/
theorem isPosSemidef_zero : (0 : CubicTensor m n ℝ).IsPosSemidef := fun x ↦ by
  rw [homogForm_zero_left]

/-- Sum of two positive semidefinite cubic tensors is positive semidefinite. -/
theorem isPosSemidef_add {A B : CubicTensor m n ℝ} (hA : A.IsPosSemidef)
    (hB : B.IsPosSemidef) : (A + B).IsPosSemidef := fun x ↦ by
  rw [homogForm_add]; exact add_nonneg (hA x) (hB x)

/-- Nonnegative scalar multiplication preserves positive semidefiniteness. -/
theorem isPosSemidef_smul {c : ℝ} (hc : 0 ≤ c) {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef) :
    (c • A).IsPosSemidef := fun x ↦ by
  rw [homogForm_smul_left]; exact mul_nonneg hc (hA x)

/-- Positive scalar multiplication preserves and reflects positive semidefiniteness. -/
theorem isPosSemidef_smul_iff {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} :
    (c • A).IsPosSemidef ↔ A.IsPosSemidef :=
  ⟨fun h x ↦ nonneg_of_mul_nonneg_right (by simpa [homogForm_smul_left] using h x) hc,
    isPosSemidef_smul hc.le⟩

/-- Diagonal entries of a positive semidefinite cubic tensor are nonnegative. -/
theorem IsPosSemidef.diag_nonneg {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef) (i : Fin n) :
    0 ≤ A (fun _ ↦ i) := by rw [← homogForm_single_one A i]; exact hA (Pi.single i 1)

/-- Even-order diagonal positive semidefiniteness criterion (`Even m`, `0 < m`). -/
theorem isPosSemidef_diagonal_iff (he : Even m) (hm : 0 < m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsPosSemidef ↔ ∀ i, 0 ≤ d i := by
  refine ⟨fun h i ↦ by rw [← diagonal_apply_const hm d i]; exact h.diag_nonneg i, fun hd x ↦ ?_⟩
  rw [homogForm_diagonal hm]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (he.pow_nonneg (x i))

/-- The even-order identity tensor is positive semidefinite. -/
theorem isPosSemidef_identity (he : Even m) :
    (identity m n : CubicTensor m n ℝ).IsPosSemidef := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro x; rw [homogForm_def]
    exact Finset.sum_nonneg fun idx _ ↦ by simp [identity_apply]
  · rw [identity_def, isPosSemidef_diagonal_iff he hm]; exact fun _ ↦ zero_le_one

/-- Any positive semidefinite cubic tensor of odd order has identically zero homogeneous form. -/
theorem IsPosSemidef.homogForm_eq_zero_of_odd (ho : Odd m) {A : CubicTensor m n ℝ}
    (hA : A.IsPosSemidef) (x : Fin n → ℝ) : A.homogForm x = 0 := by
  have h1 : 0 ≤ A.homogForm x := hA x
  have h2 : 0 ≤ A.homogForm (-x) := hA (-x)
  rw [show (-x) = (-1 : ℝ) • x by simp, homogForm_smul, ho.neg_one_pow, neg_one_mul] at h2
  linarith

/-- Order-2 positive semidefiniteness via quadratic forms (without symmetry). -/
theorem isPosSemidef_two_iff_forall_dotProduct_mulVec_nonneg (A : CubicTensor 2 n ℝ) :
    A.IsPosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A.toMatrix *ᵥ x) := by
  simp_rw [isPosSemidef_iff, homogForm_two_eq_dotProduct_mulVec]

/-- For a symmetric order-2 cubic tensor `A`, `A.IsPosSemidef ↔ A.toMatrix.PosSemidef`. -/
theorem IsSymmetric.isPosSemidef_two_iff_posSemidef_toMatrix {A : CubicTensor 2 n ℝ}
    (hA : A.IsSymmetric) : A.IsPosSemidef ↔ A.toMatrix.PosSemidef := by
  rw [isPosSemidef_two_iff_forall_dotProduct_mulVec_nonneg, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp [hA.isSymm_toMatrix]

/-- A real cubic tensor `A` is a **P₀-tensor** if every `x ≠ 0` has a nonzero coordinate `x i ≠ 0`
with `0 ≤ x i * A.vecContract x i`. -/
@[expose] def IsP0Tensor (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i * A.vecContract x i

/-- Definitional expansion of `CubicTensor.IsP0Tensor`. -/
theorem isP0Tensor_def (A : CubicTensor m n ℝ) :
    A.IsP0Tensor =
      (∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i * A.vecContract x i) := rfl

/-- Characterization of `CubicTensor.IsP0Tensor`. -/
@[simp, grind =] theorem isP0Tensor_iff (A : CubicTensor m n ℝ) :
    A.IsP0Tensor ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i * A.vecContract x i := Iff.rfl

/-- Every P-tensor is a P₀-tensor. -/
theorem IsPTensor.isP0Tensor {A : CubicTensor m n ℝ} (hA : A.IsPTensor) : A.IsP0Tensor := by
  intro x hx; obtain ⟨i, hi⟩ := hA x hx
  refine ⟨i, fun h0 ↦ ?_, hi.le⟩
  rw [h0, zero_mul] at hi; exact lt_irrefl 0 hi

/-- Every positive semidefinite cubic tensor of order `0 < m` is a P₀-tensor. -/
theorem IsPosSemidef.isP0Tensor (hm : 0 < m) {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef) :
    A.IsP0Tensor := by
  intro x hx; obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hx
  by_contra hno; push Not at hno
  have hle : ∀ i : Fin n, x i * A.vecContract x i ≤ 0 := fun i ↦ by
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le
  have hlt : x i₀ * A.vecContract x i₀ < 0 := hno i₀ hi₀
  have hsum : ∑ i : Fin n, x i * A.vecContract x i < 0 :=
    Finset.sum_neg' (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  change x ⬝ᵥ A.vecContract x < 0 at hsum
  rw [dotProduct_vecContract hm] at hsum
  exact not_lt_of_ge (hA x) hsum

/-- Diagonal entries of a P₀-tensor of order `0 < m` are nonnegative. -/
theorem IsP0Tensor.diag_nonneg (hm : 0 < m) {A : CubicTensor m n ℝ} (hA : A.IsP0Tensor)
    (i : Fin n) : 0 ≤ A (fun _ ↦ i) := by
  obtain ⟨j, hj0, hj⟩ := hA (Pi.single i 1) (single_one_ne_zero i)
  have hji : j = i := by
    by_contra hne; exact hj0 (by simp [Pi.single_eq_of_ne hne])
  subst hji; rwa [Pi.single_eq_same, one_mul, vecContract_single_one_self hm A j] at hj

/-- The zero tensor is a P₀-tensor. -/
theorem isP0Tensor_zero : (0 : CubicTensor m n ℝ).IsP0Tensor := fun x hx ↦ by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hx; exact ⟨i, hi, by simp⟩

/-- Positive scalar multiplication preserves and reflects the P₀-tensor property. -/
theorem isP0Tensor_smul_iff {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} :
    (c • A).IsP0Tensor ↔ A.IsP0Tensor := by
  have hmul (x : Fin n → ℝ) (i : Fin n) :
      x i * (c • A).vecContract x i = c * (x i * A.vecContract x i) := by
    rw [vecContract_smul_left, Pi.smul_apply, smul_eq_mul]; ring
  simp only [isP0Tensor_iff, hmul, mul_nonneg_iff_of_pos_left hc]

/-- Even-order diagonal P₀-tensor criterion (`Even m`, `0 < m`). -/
theorem isP0Tensor_diagonal_iff (he : Even m) (hm : 0 < m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsP0Tensor ↔ ∀ i, 0 ≤ d i :=
  ⟨fun h i ↦ by rw [← diagonal_apply_const hm d i]; exact h.diag_nonneg hm i,
    fun hd ↦ ((isPosSemidef_diagonal_iff he hm d).mpr hd).isP0Tensor hm⟩

/-- The even-order identity tensor (`0 < m`) is a P₀-tensor. -/
theorem isP0Tensor_identity (he : Even m) (hm : 0 < m) :
    (identity m n : CubicTensor m n ℝ).IsP0Tensor :=
  (isPosSemidef_identity he).isP0Tensor hm

end PosSemidefAndP0

/-! ### Section 2: Spectral theory of P- and P₀-tensors (Song–Qi) -/

section SpectralTheory
variable {m n : ℕ}

/-- Every H-eigenvalue of an even-order (`0 < m`) P-tensor is strictly positive. -/
theorem IsPTensor.hEigenvalue_pos (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsPTensor) {lam : ℝ} (hlam : A.IsHEigenvalue lam) : 0 < lam := by
  obtain ⟨x, hx⟩ := hlam
  obtain ⟨i, hi⟩ := hA x hx.ne_zero
  have hvec := congrFun hx.vecContract_eq i
  rw [Pi.smul_apply, smul_eq_mul, powVec_apply] at hvec
  rw [hvec, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm] at hi
  exact pos_of_mul_pos_left hi (he.pow_nonneg (x i))

/-- Every H-eigenvalue of an even-order (`0 < m`) P₀-tensor is nonnegative. -/
theorem IsP0Tensor.hEigenvalue_nonneg (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsP0Tensor) {lam : ℝ} (hlam : A.IsHEigenvalue lam) : 0 ≤ lam := by
  obtain ⟨x, hx⟩ := hlam
  obtain ⟨i, hxi, hi⟩ := hA x hx.ne_zero
  have hvec := congrFun hx.vecContract_eq i
  rw [Pi.smul_apply, smul_eq_mul, powVec_apply] at hvec
  rw [hvec, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm] at hi
  exact nonneg_of_mul_nonneg_left hi (he.pow_pos hxi)

/-- Every Z-eigenvalue of a P-tensor is strictly positive (for any order and dimension). -/
theorem IsPTensor.zEigenvalue_pos {A : CubicTensor m n ℝ} (hA : A.IsPTensor) {lam : ℝ}
    (hlam : A.IsZEigenvalue lam) : 0 < lam := by
  obtain ⟨x, hx⟩ := hlam
  obtain ⟨i, hi⟩ := hA x hx.ne_zero
  have hvec := congrFun hx.vecContract_eq i
  rw [Pi.smul_apply, smul_eq_mul] at hvec
  rw [hvec, show x i * (lam * x i) = lam * (x i ^ 2) by ring] at hi
  exact pos_of_mul_pos_left hi (sq_nonneg (x i))

/-- Every Z-eigenvalue of a P₀-tensor is nonnegative (for any order and dimension). -/
theorem IsP0Tensor.zEigenvalue_nonneg {A : CubicTensor m n ℝ} (hA : A.IsP0Tensor) {lam : ℝ}
    (hlam : A.IsZEigenvalue lam) : 0 ≤ lam := by
  obtain ⟨x, hx⟩ := hlam
  obtain ⟨i, hxi, hi⟩ := hA x hx.ne_zero
  have hvec := congrFun hx.vecContract_eq i
  rw [Pi.smul_apply, smul_eq_mul] at hvec
  rw [hvec, show x i * (lam * x i) = lam * (x i ^ 2) by ring] at hi
  exact nonneg_of_mul_nonneg_left hi (sq_pos_of_ne_zero hxi)

/-- For odd order `m > 0`, negating a Z-eigenpair negates its Z-eigenvalue as well. -/
theorem IsZEigenpair.neg_of_odd (ho : Odd m) (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : A.IsZEigenpair lam x) : A.IsZEigenpair (-lam) (-x) := by
  refine ⟨neg_mem_l2UnitSphere h.mem_l2UnitSphere, ?_⟩
  have he : Even (m - 1) := by obtain ⟨k, rfl⟩ := ho; exact ⟨k, by omega⟩
  rw [show -x = (-1 : ℝ) • x by simp, vecContract_smul, he.neg_one_pow, one_smul,
    h.vecContract_eq]
  simp

/-- An odd-order P-tensor has no real Z-eigenvalues. -/
theorem IsPTensor.not_isZEigenvalue_of_odd (ho : Odd m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsPTensor) (lam : ℝ) : ¬ A.IsZEigenvalue lam := by
  rintro ⟨x, hx⟩
  have hpos1 : 0 < lam := hA.zEigenvalue_pos ⟨x, hx⟩
  have hpos2 : 0 < -lam := hA.zEigenvalue_pos ⟨-x, hx.neg_of_odd ho hm⟩
  linarith

/-- Every Z-eigenvalue of an odd-order P₀-tensor is zero. -/
theorem IsP0Tensor.zEigenvalue_eq_zero_of_odd (ho : Odd m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsP0Tensor) {lam : ℝ} (hlam : A.IsZEigenvalue lam) :
    lam = 0 := by
  obtain ⟨x, hx⟩ := hlam
  have hnn1 : 0 ≤ lam := hA.zEigenvalue_nonneg ⟨x, hx⟩
  have hnn2 : 0 ≤ -lam := hA.zEigenvalue_nonneg ⟨-x, hx.neg_of_odd ho hm⟩
  linarith

/-- No odd-order cubic tensor in dimension `0 < n` is a P-tensor. -/
theorem not_isPTensor_of_odd (ho : Odd m) (hn : 0 < n) (A : CubicTensor m n ℝ) :
    ¬ A.IsPTensor := fun hP ↦ by
  let k : Fin n := ⟨0, hn⟩
  let x : Fin n → ℝ := Pi.single k 1
  have he : Even (m - 1) := by obtain ⟨r, rfl⟩ := ho; exact ⟨r, by omega⟩
  have hvec : A.vecContract (-x) = A.vecContract x := by
    rw [show -x = (-1 : ℝ) • x by simp, vecContract_smul, he.neg_one_pow, one_smul]
  obtain ⟨i, hi⟩ := hP x (single_one_ne_zero k)
  have hik : i = k := by by_contra hne; simp [x, Pi.single_eq_of_ne hne] at hi
  rw [hik] at hi
  obtain ⟨j, hj⟩ := hP (-x) (neg_ne_zero.mpr (single_one_ne_zero k))
  have hjk : j = k := by by_contra hne; simp [x, Pi.single_eq_of_ne hne] at hj
  rw [hjk] at hj
  simp only [x, Pi.single_eq_same, one_mul, Pi.neg_apply, neg_mul, hvec] at hi hj
  linarith

/-- A symmetric cubic tensor of order `0 < m` is a P-tensor iff it is positive definite. -/
theorem IsSymmetric.isPTensor_iff_isPosDef (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) : A.IsPTensor ↔ A.IsPosDef := by
  refine ⟨fun hP ↦ ?_, fun hpd ↦ hpd.isPTensor hm⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x hx; exact absurd (funext fun i ↦ Fin.elim0 i) hx
  · rcases Nat.even_or_odd m with he | ho
    · have hm2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := he; omega
      have hlam : 0 < A.minHEigenvalue :=
        hP.hEigenvalue_pos he hm (minHEigenvalue_mem_hEigenvalueSet he hm2 hn hA)
      exact (forall_ne_zero_homogForm_pos_iff_minHEigenvalue_pos he hm2 hn hA).mpr hlam
    · exact absurd hP (not_isPTensor_of_odd ho hn A)

/-- A symmetric cubic tensor of order `0 < m` is a P₀-tensor iff it is positive semidefinite. -/
theorem IsSymmetric.isP0Tensor_iff_isPosSemidef (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) : A.IsP0Tensor ↔ A.IsPosSemidef := by
  refine ⟨fun hP0 ↦ ?_, fun hpsd ↦ hpsd.isP0Tensor hm⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x; rw [show x = 0 from funext fun i ↦ Fin.elim0 i, homogForm_zero hm A]
  · rcases Nat.even_or_odd m with he | ho
    · have hm2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := he; omega
      have hlam : 0 ≤ A.minHEigenvalue :=
        hP0.hEigenvalue_nonneg he hm (minHEigenvalue_mem_hEigenvalueSet he hm2 hn hA)
      exact (forall_homogForm_nonneg_iff_minHEigenvalue_nonneg he hm2 hn hA).mpr hlam
    · by_contra hnot
      rw [isPosSemidef_iff] at hnot; push Not at hnot
      obtain ⟨y, hy_neg⟩ := hnot
      have hy_ne : y ≠ 0 := fun h0 ↦ by
        rw [h0, homogForm_zero hm A] at hy_neg; exact lt_irrefl 0 hy_neg
      obtain ⟨x, hx, hmin⟩ := (isCompact_l2UnitSphere n).exists_isMinOn
        (nonempty_l2UnitSphere hn) (continuous_homogForm A).continuousOn
      have hdot_y : 0 < y ⬝ᵥ y := dot_self_pos_of_ne_zero hy_ne
      let ry : ℝ := (Real.sqrt (y ⬝ᵥ y))⁻¹
      have hry_pos : 0 < ry := inv_pos.mpr (Real.sqrt_pos.mpr hdot_y)
      have hlam_neg : A.homogForm x < 0 := by
        calc A.homogForm x ≤ A.homogForm (ry • y) := hmin (smul_mem_l2UnitSphere_of_pos hdot_y)
          _ = ry ^ m * A.homogForm y := homogForm_smul A ry y
          _ < 0 := mul_neg_of_pos_of_neg (pow_pos hry_pos m) hy_neg
      have hpair := isZEigenpair_of_isMinOn_l2UnitSphere_pos hm hA hx hmin
      have hzero := hP0.zEigenvalue_eq_zero_of_odd ho hm ⟨x, hpair⟩
      linarith

end SpectralTheory

/-! ### Section 3: Z-tensors, row sums, and diagonal dominance -/

section ZTensorDefs
variable {m n : ℕ}

/-- A cubic tensor `A : CubicTensor m n R` is a **Z-tensor** if all its off-diagonal entries
(at multi-indices having two distinct coordinates) are nonpositive (`≤ 0`). -/
@[expose] def IsZTensor {R : Type*} [Zero R] [LE R] (A : CubicTensor m n R) : Prop :=
  ∀ idx : Fin m → Fin n, (∃ j k : Fin m, idx j ≠ idx k) → A idx ≤ 0

/-- Definitional expansion of `CubicTensor.IsZTensor`. -/
theorem isZTensor_def {R : Type*} [Zero R] [LE R] (A : CubicTensor m n R) :
    A.IsZTensor = (∀ idx : Fin m → Fin n, (∃ j k : Fin m, idx j ≠ idx k) → A idx ≤ 0) := rfl

/-- Characterization of `CubicTensor.IsZTensor` by quantifying over distinct mode pairs. -/
@[simp, grind =] theorem isZTensor_iff {R : Type*} [Zero R] [LE R] (A : CubicTensor m n R) :
    A.IsZTensor ↔ ∀ (idx : Fin m → Fin n) (j k : Fin m), idx j ≠ idx k → A idx ≤ 0 := by
  simp only [IsZTensor, forall_exists_index]

/-- An entry of a Z-tensor at a non-constant multi-index matching `i` at `k₀` is nonpositive. -/
theorem IsZTensor.apply_le_zero_of_ne_const {R : Type*} [Zero R] [LE R] {A : CubicTensor m n R}
    (hA : A.IsZTensor) {idx : Fin m → Fin n} {i : Fin n} {k₀ : Fin m}
    (hk₀ : idx k₀ = i) (hne : idx ≠ fun _ ↦ i) : A idx ≤ 0 := by
  have hk : ∃ k : Fin m, idx k ≠ idx k₀ := by
    by_contra hall; push Not at hall; exact hne (funext fun k ↦ (hall k).trans hk₀)
  obtain ⟨k, hkk₀⟩ := hk
  exact hA idx ⟨k, k₀, hkk₀⟩

/-- Order-2 Z-tensor characterization: off-diagonal matrix entries are nonpositive. -/
theorem isZTensor_two_iff_forall_ne {R : Type*} [Zero R] [LE R] (A : CubicTensor 2 n R) :
    A.IsZTensor ↔ ∀ i j : Fin n, i ≠ j → A ![i, j] ≤ 0 := by
  constructor
  · intro h i j hij; exact h ![i, j] ⟨0, 1, by simpa using hij⟩
  · intro h idx ⟨j, k, hjk⟩
    have hidx : idx = ![idx 0, idx 1] := funext fun l ↦ by fin_cases l <;> rfl
    rw [hidx]; refine h (idx 0) (idx 1) ?_
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact hjk
    · exact hjk.symm
    · exact absurd rfl hjk

/-- The zero tensor is a Z-tensor. -/
theorem isZTensor_zero {R : Type*} [Zero R] [Preorder R] : (0 : CubicTensor m n R).IsZTensor :=
  fun _ _ ↦ le_refl 0

/-- Every diagonal cubic tensor is a Z-tensor. -/
theorem IsDiagonal.isZTensor {R : Type*} [Zero R] [Preorder R] {A : CubicTensor m n R}
    (hA : A.IsDiagonal) : A.IsZTensor := fun idx h ↦ by rw [hA idx h]

/-- Sum of two Z-tensors is a Z-tensor. -/
theorem IsZTensor.add {R : Type*} [AddCommMonoid R] [Preorder R] [AddLeftMono R]
    {A B : CubicTensor m n R} (hA : A.IsZTensor) (hB : B.IsZTensor) : (A + B).IsZTensor :=
  fun idx h ↦ add_nonpos (hA idx h) (hB idx h)

/-- Nonnegative scalar multiplication preserves the Z-tensor property. -/
theorem IsZTensor.smul {S R : Type*} [Zero S] [Zero R] [SMulZeroClass S R] [Preorder S]
    [Preorder R] [PosSMulMono S R] {c : S} (hc : 0 ≤ c) {A : CubicTensor m n R}
    (hA : A.IsZTensor) : (c • A).IsZTensor :=
  fun idx h ↦ smul_nonpos_of_nonneg_of_nonpos hc (hA idx h)

end ZTensorDefs

section RowSums
variable {m n : ℕ}

/-- The `i`-th mode-0 row sum `∑_{idx 0 = i} A idx` (zero when `m = 0`). -/
@[expose] def rowSum {R : Type*} [AddCommMonoid R] (A : CubicTensor m n R) (i : Fin n) : R :=
  if h : 0 < m then ∑ idx : Fin m → Fin n, if idx ⟨0, h⟩ = i then A idx else 0 else 0

/-- Definitional expansion of `CubicTensor.rowSum`. -/
theorem rowSum_def {R : Type*} [AddCommMonoid R] (A : CubicTensor m n R) (i : Fin n) :
    A.rowSum i =
      if h : 0 < m then ∑ idx : Fin m → Fin n, if idx ⟨0, h⟩ = i then A idx else 0 else 0 :=
  rfl

/-- Explicit entry formula for `rowSum` when `0 < m`. -/
theorem rowSum_apply_of_pos {R : Type*} [AddCommMonoid R] (hm : 0 < m)
    (A : CubicTensor m n R) (i : Fin n) :
    A.rowSum i = ∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = i then A idx else 0 := by
  simp only [rowSum_def, hm, ↓reduceDIte]

/-- The `i`-th row sum equals the `i`-th coordinate of `A.vecContract (fun _ ↦ 1)`. -/
theorem rowSum_eq_vecContract_one {R : Type*} [CommSemiring R] (A : CubicTensor m n R)
    (i : Fin n) : A.rowSum i = A.vecContract (fun _ ↦ 1) i := by
  by_cases hm : 0 < m
  · rw [rowSum_apply_of_pos hm, vecContract_apply_of_pos hm]; simp
  · simp [rowSum_def, vecContract_apply, hm]

/-- Every row sum of the zero tensor is `0`. -/
@[simp, grind =] theorem rowSum_zero {R : Type*} [AddCommMonoid R] (i : Fin n) :
    (0 : CubicTensor m n R).rowSum i = 0 := by
  by_cases hm : 0 < m
  · simp [rowSum_apply_of_pos hm]
  · simp [rowSum_def, hm]

/-- Row sums are additive in `A`. -/
@[simp] theorem rowSum_add {R : Type*} [AddCommMonoid R] (A B : CubicTensor m n R) (i : Fin n) :
    (A + B).rowSum i = A.rowSum i + B.rowSum i := by
  by_cases hm : 0 < m
  · simp only [rowSum_apply_of_pos hm, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  · simp [rowSum_def, hm]

/-- Row sums are subtractive in `A`. -/
@[simp] theorem rowSum_sub {R : Type*} [AddCommGroup R] (A B : CubicTensor m n R) (i : Fin n) :
    (A - B).rowSum i = A.rowSum i - B.rowSum i := by
  by_cases hm : 0 < m
  · simp only [rowSum_apply_of_pos hm, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  · simp [rowSum_def, hm]

/-- Row sums commute with scalar multiplication on `A`. -/
@[simp] theorem rowSum_smul {S R : Type*} [AddCommMonoid R] [DistribSMul S R] (c : S)
    (A : CubicTensor m n R) (i : Fin n) : (c • A).rowSum i = c • A.rowSum i := by
  by_cases hm : 0 < m
  · simp only [rowSum_apply_of_pos hm, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  · simp [rowSum_def, hm]

/-- Every row sum of a diagonal tensor `diagonal d` of order `0 < m` equals `d i`. -/
theorem rowSum_diagonal {R : Type*} [AddCommMonoid R] (hm : 0 < m) (d : Fin n → R)
    (i : Fin n) : (diagonal (m := m) d).rowSum i = d i := by
  rw [rowSum_apply_of_pos hm, Finset.sum_eq_single (fun _ : Fin m ↦ i)]
  · simp only [↓reduceIte]; exact diagonal_apply_const hm d i
  · intro idx _ hne; split_ifs with h0
    · have ⟨_, hk⟩ : ∃ k : Fin m, idx k ≠ idx ⟨0, hm⟩ := by
        by_contra hall; push Not at hall; exact hne (funext fun k ↦ (hall k).trans h0)
      rw [diagonal_apply_of_ne d hk]
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Splitting `A.rowSum i` into the diagonal entry `A (fun _ ↦ i)` and the off-diagonal sum. -/
theorem rowSum_eq_diag_add_offDiag {R : Type*} [AddCommMonoid R] (hm : 0 < m)
    (A : CubicTensor m n R) (i : Fin n) :
    A.rowSum i = A (fun _ ↦ i) +
      ∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = i ∧ idx ≠ (fun _ ↦ i) then A idx else 0 := by
  rw [rowSum_apply_of_pos hm,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ i))]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ i))]
  simp only [↓reduceIte, ne_eq, not_true_eq_false, and_false, zero_add]
  congr 1; exact Finset.sum_congr rfl fun idx hidx ↦ by simp [Finset.ne_of_mem_erase hidx]

end RowSums

section OffDiagAndDiagDom
variable {m n : ℕ}

/-- The `i`-th off-diagonal absolute row sum of a real cubic tensor `A` (zero when `m = 0`). -/
@[expose] noncomputable def offDiagRowAbsSum (A : CubicTensor m n ℝ) (i : Fin n) : ℝ :=
  if h : 0 < m then
    ∑ idx : Fin m → Fin n, if idx ⟨0, h⟩ = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0
  else 0

/-- Definitional expansion of `CubicTensor.offDiagRowAbsSum`. -/
theorem offDiagRowAbsSum_def (A : CubicTensor m n ℝ) (i : Fin n) :
    A.offDiagRowAbsSum i = if h : 0 < m then
      ∑ idx : Fin m → Fin n, if idx ⟨0, h⟩ = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0
    else 0 := rfl

/-- Explicit entry formula for `offDiagRowAbsSum` when `0 < m`. -/
theorem offDiagRowAbsSum_apply_of_pos (hm : 0 < m) (A : CubicTensor m n ℝ) (i : Fin n) :
    A.offDiagRowAbsSum i =
      ∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0 := by
  simp only [offDiagRowAbsSum_def, hm, ↓reduceDIte]

/-- Every off-diagonal absolute row sum is nonnegative. -/
theorem offDiagRowAbsSum_nonneg (A : CubicTensor m n ℝ) (i : Fin n) :
    0 ≤ A.offDiagRowAbsSum i := by
  by_cases hm : 0 < m
  · rw [offDiagRowAbsSum_apply_of_pos hm]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  · simp [offDiagRowAbsSum_def, hm]

/-- Every off-diagonal absolute row sum of the zero tensor is `0`. -/
@[simp, grind =] theorem offDiagRowAbsSum_zero (i : Fin n) :
    (0 : CubicTensor m n ℝ).offDiagRowAbsSum i = 0 := by
  by_cases hm : 0 < m
  · simp [offDiagRowAbsSum_apply_of_pos hm]
  · simp [offDiagRowAbsSum_def, hm]

/-- Every off-diagonal absolute row sum of a diagonal tensor is `0`. -/
@[simp, grind =] theorem offDiagRowAbsSum_diagonal (d : Fin n → ℝ) (i : Fin n) :
    (diagonal (m := m) d).offDiagRowAbsSum i = 0 := by
  by_cases hm : 0 < m
  · rw [offDiagRowAbsSum_apply_of_pos hm]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
    split_ifs with h
    · have ⟨_, hk⟩ : ∃ k : Fin m, idx k ≠ idx ⟨0, hm⟩ := by
        by_contra hall; push Not at hall; exact h.2 (funext fun k ↦ (hall k).trans h.1)
      rw [diagonal_apply_of_ne d hk, abs_zero]
    · rfl
  · simp [offDiagRowAbsSum_def, hm]

/-- For order `m = 2`, `A.offDiagRowAbsSum i` equals `A.toMatrix.offDiagRowSum i`. -/
theorem offDiagRowAbsSum_two_eq_offDiagRowSum (A : CubicTensor 2 n ℝ) (i : Fin n) :
    A.offDiagRowAbsSum i = A.toMatrix.offDiagRowSum i := by
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun idx ↦ (idx 0, idx 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [offDiagRowAbsSum_apply_of_pos (by decide : 0 < 2), ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type]
  have he (a b : Fin n) : e.symm (a, b) = ![a, b] := rfl
  have hcond (a b : Fin n) : ((![a, b] : Fin 2 → Fin n) 0 = i ∧ ![a, b] ≠ fun _ ↦ i) ↔
      (a = i ∧ b ≠ i) := by
    constructor
    · rintro ⟨rfl, hne⟩; refine ⟨rfl, fun hb ↦ hne (funext fun k ↦ ?_)⟩
      fin_cases k
      · exact rfl
      · exact hb
    · rintro ⟨rfl, hne⟩; exact ⟨rfl, fun h ↦ hne (by simpa using congrFun h 1)⟩
  simp_rw [he, Fin.zero_eta, hcond]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.offDiagRowSum_def, ← Finset.add_sum_erase Finset.univ
      (fun b ↦ if i = i ∧ b ≠ i then |A ![i, b]| else 0) (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun b hb ↦ by
      simp [Finset.ne_of_mem_erase hb, toMatrix_apply, Real.norm_eq_abs]
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- For a Z-tensor of order `0 < m`, `rowSum` equals the diagonal entry minus
`offDiagRowAbsSum`. -/
theorem rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsZTensor) (i : Fin n) :
    A.rowSum i = A (fun _ ↦ i) - A.offDiagRowAbsSum i := by
  rw [rowSum_eq_diag_add_offDiag hm, offDiagRowAbsSum_apply_of_pos hm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs with h
  · rw [abs_of_nonpos (hA.apply_le_zero_of_ne_const h.1 h.2), neg_neg]
  · rw [neg_zero]

/-- A real cubic tensor `A` is **(weakly) diagonally dominant** (with nonnegative diagonal) if
`A.offDiagRowAbsSum i ≤ A (fun _ ↦ i)` for every `i : Fin n`. -/
@[expose] def IsDiagDominant (A : CubicTensor m n ℝ) : Prop :=
  ∀ i : Fin n, A.offDiagRowAbsSum i ≤ A (fun _ ↦ i)

/-- Definitional expansion of `CubicTensor.IsDiagDominant`. -/
theorem isDiagDominant_def (A : CubicTensor m n ℝ) :
    A.IsDiagDominant = (∀ i : Fin n, A.offDiagRowAbsSum i ≤ A (fun _ ↦ i)) := rfl

/-- Characterization of `CubicTensor.IsDiagDominant`. -/
@[simp, grind =] theorem isDiagDominant_iff (A : CubicTensor m n ℝ) :
    A.IsDiagDominant ↔ ∀ i : Fin n, A.offDiagRowAbsSum i ≤ A (fun _ ↦ i) := Iff.rfl

/-- A real cubic tensor `A` is **strictly diagonally dominant** (with positive diagonal) if
`A.offDiagRowAbsSum i < A (fun _ ↦ i)` for every `i : Fin n`. -/
@[expose] def IsStrictlyDiagDominant (A : CubicTensor m n ℝ) : Prop :=
  ∀ i : Fin n, A.offDiagRowAbsSum i < A (fun _ ↦ i)

/-- Definitional expansion of `CubicTensor.IsStrictlyDiagDominant`. -/
theorem isStrictlyDiagDominant_def (A : CubicTensor m n ℝ) :
    A.IsStrictlyDiagDominant = (∀ i : Fin n, A.offDiagRowAbsSum i < A (fun _ ↦ i)) := rfl

/-- Characterization of `CubicTensor.IsStrictlyDiagDominant`. -/
@[simp, grind =] theorem isStrictlyDiagDominant_iff (A : CubicTensor m n ℝ) :
    A.IsStrictlyDiagDominant ↔ ∀ i : Fin n, A.offDiagRowAbsSum i < A (fun _ ↦ i) := Iff.rfl

/-- Every strictly diagonally dominant cubic tensor is weakly diagonally dominant. -/
theorem IsStrictlyDiagDominant.isDiagDominant {A : CubicTensor m n ℝ}
    (hA : A.IsStrictlyDiagDominant) : A.IsDiagDominant := fun i ↦ (hA i).le

/-- Diagonal entries of a weakly diagonally dominant cubic tensor are nonnegative. -/
theorem IsDiagDominant.diag_nonneg {A : CubicTensor m n ℝ} (hA : A.IsDiagDominant) (i : Fin n) :
    0 ≤ A (fun _ ↦ i) := (A.offDiagRowAbsSum_nonneg i).trans (hA i)

/-- Diagonal entries of a strictly diagonally dominant cubic tensor are strictly positive. -/
theorem IsStrictlyDiagDominant.diag_pos {A : CubicTensor m n ℝ}
    (hA : A.IsStrictlyDiagDominant) (i : Fin n) : 0 < A (fun _ ↦ i) :=
  (A.offDiagRowAbsSum_nonneg i).trans_lt (hA i)

/-- The identity cubic tensor is weakly diagonally dominant for every order `m`. -/
theorem isDiagDominant_identity : (identity m n : CubicTensor m n ℝ).IsDiagDominant := fun i ↦ by
  rw [identity_def, offDiagRowAbsSum_diagonal]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [diagonal_apply]
  · rw [diagonal_apply_const hm]; exact zero_le_one

/-- The identity cubic tensor of order `0 < m` is strictly diagonally dominant. -/
theorem isStrictlyDiagDominant_identity (hm : 0 < m) :
    (identity m n : CubicTensor m n ℝ).IsStrictlyDiagDominant := fun i ↦ by
  rw [identity_def, offDiagRowAbsSum_diagonal, diagonal_apply_const hm]; exact zero_lt_one

private lemma prod_abs_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ)
    (h : ∀ k ∈ s, |f k| ≤ M) : ∏ k ∈ s, |f k| ≤ M ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
    have ha : 0 ≤ |f a| := abs_nonneg _
    have hM : 0 ≤ M := ha.trans (h a (Finset.mem_insert_self a s))
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hM

private lemma diag_sub_offDiagRowAbsSum_mul_pow_le (he : Even m) (hm : 0 < m)
    (A : CubicTensor m n ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 ∧ 0 < x i ^ m ∧
      (A (fun _ ↦ i) - A.offDiagRowAbsSum i) * x i ^ m ≤ x i * A.vecContract x i := by
  obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero hx
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |x j|) hne
  have hxi : x i ≠ 0 := by
    intro h0
    have hle : |x j₀| ≤ |x i| := himax j₀ (Finset.mem_univ j₀)
    rw [h0, abs_zero] at hle; exact hj₀ (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  have hpow_pos : 0 < x i ^ m := he.pow_pos hxi
  have hpow_abs : |x i| ^ m = x i ^ m := he.pow_abs (x i)
  refine ⟨i, hxi, hpow_pos, ?_⟩
  rw [vecContract_apply_of_pos hm, Finset.mul_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ i))]
  have hdiag : x i * (if (fun _ : Fin m ↦ i) (⟨0, hm⟩ : Fin m) = i then
      A (fun _ ↦ i) * ∏ _k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), x i else 0) =
      A (fun _ ↦ i) * x i ^ m := by
    simp only [↓reduceIte, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]
  have hoff : -(A.offDiagRowAbsSum i * x i ^ m) ≤
      ∑ idx ∈ Finset.univ.erase (fun _ : Fin m ↦ i),
        x i * (if idx ⟨0, hm⟩ = i then
          A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) else 0) := by
    rw [offDiagRowAbsSum_apply_of_pos hm, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ i))]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_mul, neg_zero, zero_add]
    refine Finset.sum_le_sum fun idx hidx ↦ ?_
    have hne_idx : idx ≠ fun _ ↦ i := Finset.ne_of_mem_erase hidx
    by_cases h0 : idx ⟨0, hm⟩ = i
    · simp only [h0, hne_idx, and_self, ↓reduceIte, not_false_eq_true]
      have hterm_abs :
          |x i * (A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k))| ≤ |A idx| * x i ^ m := by
        rw [abs_mul, abs_mul, Finset.abs_prod, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (A idx))
        calc |x i| * ∏ k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), |x (idx k)|
            ≤ |x i| * |x i| ^ (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card :=
              mul_le_mul_of_nonneg_left (prod_abs_le_pow _ (fun k ↦ x (idx k)) |x i|
                fun k _ ↦ himax (idx k) (Finset.mem_univ _)) (abs_nonneg _)
          _ = |x i| ^ m := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, ← pow_succ', Nat.sub_add_cancel hm]
          _ = x i ^ m := hpow_abs
      linarith [neg_abs_le (x i * (A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)))]
    · simp [h0]
  rw [hdiag]; linarith

/-- Every even-order (`0 < m`) weakly diagonally dominant cubic tensor is a P₀-tensor (without
requiring symmetry). -/
theorem IsDiagDominant.isP0Tensor (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsDiagDominant) : A.IsP0Tensor := by
  intro x hx
  obtain ⟨i, hxi, hpow_pos, hle⟩ := diag_sub_offDiagRowAbsSum_mul_pow_le he hm A hx
  exact ⟨i, hxi, le_trans (mul_nonneg (sub_nonneg.mpr (hA i)) hpow_pos.le) hle⟩

/-- Every even-order (`0 < m`) strictly diagonally dominant cubic tensor is a P-tensor (without
requiring symmetry). -/
theorem IsStrictlyDiagDominant.isPTensor (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsStrictlyDiagDominant) : A.IsPTensor := by
  intro x hx
  obtain ⟨i, _, hpow_pos, hle⟩ := diag_sub_offDiagRowAbsSum_mul_pow_le he hm A hx
  exact ⟨i, lt_of_lt_of_le (mul_pos (sub_pos.mpr (hA i)) hpow_pos) hle⟩

/-- Every symmetric, even-order (`0 < m`), weakly diagonally dominant cubic tensor is positive
semidefinite. -/
theorem IsDiagDominant.isPosSemidef_of_isSymmetric (he : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hdom : A.IsDiagDominant) (hA : A.IsSymmetric) :
    A.IsPosSemidef :=
  (hA.isP0Tensor_iff_isPosSemidef hm).mp (hdom.isP0Tensor he hm)

/-- Every symmetric, even-order (`0 < m`), strictly diagonally dominant cubic tensor is positive
definite. -/
theorem IsStrictlyDiagDominant.isPosDef_of_isSymmetric (he : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hdom : A.IsStrictlyDiagDominant) (hA : A.IsSymmetric) :
    A.IsPosDef :=
  (hA.isPTensor_iff_isPosDef hm).mp (hdom.isPTensor he hm)

end OffDiagAndDiagDom

/-! ### Section 4: Principal sub-tensors and partially all-one tensors -/

section PrincipalSubtensor
variable {m n r : ℕ}

/-- The principal sub-tensor `A[e]` obtained by restricting every mode of `A` along `e : Fin r →
Fin n`. -/
@[expose] def principalSubtensor {R : Type*} (A : CubicTensor m n R) (e : Fin r → Fin n) :
    CubicTensor m r R := fun idx ↦ A (e ∘ idx)

/-- Definitional expansion of `CubicTensor.principalSubtensor`. -/
theorem principalSubtensor_def {R : Type*} (A : CubicTensor m n R) (e : Fin r → Fin n) :
    A.principalSubtensor e = fun idx ↦ A (e ∘ idx) := rfl

/-- Entry evaluation of `CubicTensor.principalSubtensor`. -/
@[simp, grind =] theorem principalSubtensor_apply {R : Type*} (A : CubicTensor m n R)
    (e : Fin r → Fin n) (idx : Fin m → Fin r) : A.principalSubtensor e idx = A (e ∘ idx) := rfl

private def extVec {R : Type*} [AddCommMonoid R] (e : Fin r → Fin n) (x : Fin r → R)
    (j : Fin n) : R :=
  ∑ k : Fin r, if e k = j then x k else 0

private lemma extVec_apply_of_injective {R : Type*} [AddCommMonoid R] {e : Fin r → Fin n}
    (he : Function.Injective e) (x : Fin r → R) (k₀ : Fin r) : extVec e x (e k₀) = x k₀ := by
  rw [extVec, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [he.ne hk]
  · intro h; exact absurd (Finset.mem_univ k₀) h

private lemma extVec_eq_zero_of_not_mem_range {R : Type*} [AddCommMonoid R] {e : Fin r → Fin n}
    (x : Fin r → R) {j : Fin n} (hj : j ∉ Set.range e) : extVec e x j = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : e k ≠ j := fun h ↦ hj ⟨k, h⟩
  simp [hk]

private lemma extVec_ne_zero {R : Type*} [AddCommMonoid R] {e : Fin r → Fin n}
    (he : Function.Injective e) {x : Fin r → R} (hx : x ≠ 0) : extVec e x ≠ 0 := by
  by_contra h0
  apply hx; funext k
  have hk := congrFun h0 (e k)
  simpa [extVec_apply_of_injective he x k] using hk

private lemma homogForm_extVec {R : Type*} [CommSemiring R] (A : CubicTensor m n R)
    (e : Fin r → Fin n) (x : Fin r → R) :
    A.homogForm (extVec e x) = (A.principalSubtensor e).homogForm x := by
  classical
  rw [homogForm_def, homogForm_def]
  have hprod (idx : Fin m → Fin n) : ∏ l : Fin m, extVec e x (idx l) =
      ∑ jdx : Fin m → Fin r, ∏ l : Fin m, (if e (jdx l) = idx l then x (jdx l) else 0) := by
    simpa [extVec, Fintype.piFinset_univ] using
      Fintype.prod_sum fun (l : Fin m) (k : Fin r) ↦ if e k = idx l then x k else 0
  simp_rw [hprod, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  rw [principalSubtensor_apply, Finset.sum_eq_single (e ∘ jdx)]
  · simp only [Function.comp_apply, ↓reduceIte]
  · intro idx _ hne
    have ⟨l, hl⟩ : ∃ l : Fin m, e (jdx l) ≠ idx l := by
      by_contra hall; push Not at hall; exact hne (funext fun l ↦ (hall l).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl]), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma vecContract_extVec_of_injective {R : Type*} [CommSemiring R]
    (A : CubicTensor m n R) {e : Fin r → Fin n} (he : Function.Injective e)
    (x : Fin r → R) (k₀ : Fin r) :
    A.vecContract (extVec e x) (e k₀) = (A.principalSubtensor e).vecContract x k₀ := by
  by_cases hm : 0 < m
  · classical
    rw [vecContract_apply_of_pos hm, vecContract_apply_of_pos hm]
    let T : Finset (Fin m → Fin n) :=
      Finset.univ.filter fun idx : Fin m → Fin n ↦ ∀ l : Fin m, idx l ∈ Set.range e
    have hsub : ∑ idx : Fin m → Fin n,
        (if idx ⟨0, hm⟩ = e k₀ then A idx * ∏ l ∈ Finset.univ.erase ⟨0, hm⟩, extVec e x (idx l)
          else 0) =
        ∑ idx ∈ T, if idx ⟨0, hm⟩ = e k₀ then
          A idx * ∏ l ∈ Finset.univ.erase ⟨0, hm⟩, extVec e x (idx l) else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hni ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hni
      obtain ⟨l, hl⟩ := hni
      split_ifs with h0
      · have hlne : l ≠ ⟨0, hm⟩ := fun h ↦ hl ⟨k₀, by simpa [h] using h0.symm⟩
        have hprod0 : ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, extVec e x (idx k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlne, Finset.mem_univ l⟩)
            (extVec_eq_zero_of_not_mem_range x hl)
        rw [hprod0, mul_zero]
      · rfl
    rw [hsub]
    refine (Finset.sum_bij (fun (jdx : Fin m → Fin r) _ ↦ e ∘ jdx)
      (fun jdx _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ ⟨jdx l, rfl⟩⟩)
      (fun _ _ _ _ h ↦ funext fun l ↦ he (congrFun h l))
      (fun idx hidx ↦ ⟨fun l ↦ ((Finset.mem_filter.mp hidx).2 l).choose, Finset.mem_univ _,
        funext fun l ↦ ((Finset.mem_filter.mp hidx).2 l).choose_spec⟩)
      fun jdx _ ↦ ?_).symm
    simp only [Function.comp_apply, he.eq_iff, extVec_apply_of_injective he,
      principalSubtensor_apply]
  · simp [vecContract_apply, hm]

/-- Principal sub-tensors preserve symmetry. -/
theorem IsSymmetric.principalSubtensor {R : Type*} {A : CubicTensor m n R} (hA : A.IsSymmetric)
    (e : Fin r → Fin n) : (A.principalSubtensor e).IsSymmetric := fun π idx ↦ by
  simpa only [principalSubtensor_apply, Function.comp_assoc] using hA π (e ∘ idx)

/-- Injective principal sub-tensors preserve positive definiteness. -/
theorem IsPosDef.principalSubtensor {A : CubicTensor m n ℝ} (hA : A.IsPosDef)
    {e : Fin r → Fin n} (he : Function.Injective e) : (A.principalSubtensor e).IsPosDef :=
  fun x hx ↦ by rw [← homogForm_extVec]; exact hA _ (extVec_ne_zero he hx)

/-- Principal sub-tensors preserve positive semidefiniteness. -/
theorem IsPosSemidef.principalSubtensor {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef)
    (e : Fin r → Fin n) : (A.principalSubtensor e).IsPosSemidef :=
  fun x ↦ by rw [← homogForm_extVec]; exact hA (extVec e x)

/-- Injective principal sub-tensors preserve the P-tensor property. -/
theorem IsPTensor.principalSubtensor {A : CubicTensor m n ℝ} (hA : A.IsPTensor)
    {e : Fin r → Fin n} (he : Function.Injective e) : (A.principalSubtensor e).IsPTensor := by
  intro x hx
  obtain ⟨j, hj⟩ := hA (extVec e x) (extVec_ne_zero he hx)
  have hmem : j ∈ Set.range e := by
    by_contra hnot
    rw [extVec_eq_zero_of_not_mem_range x hnot, zero_mul] at hj
    exact lt_irrefl 0 hj
  obtain ⟨k, rfl⟩ := hmem
  refine ⟨k, ?_⟩
  rwa [← extVec_apply_of_injective he x k, ← vecContract_extVec_of_injective A he x k]

/-- Injective principal sub-tensors preserve the P₀-tensor property. -/
theorem IsP0Tensor.principalSubtensor {A : CubicTensor m n ℝ} (hA : A.IsP0Tensor)
    {e : Fin r → Fin n} (he : Function.Injective e) : (A.principalSubtensor e).IsP0Tensor := by
  intro x hx
  obtain ⟨j, hj0, hj⟩ := hA (extVec e x) (extVec_ne_zero he hx)
  have hmem : j ∈ Set.range e := by
    by_contra hnot
    exact hj0 (extVec_eq_zero_of_not_mem_range x hnot)
  obtain ⟨k, rfl⟩ := hmem
  refine ⟨k, ?_, ?_⟩
  · rwa [← extVec_apply_of_injective he x k]
  · rwa [← extVec_apply_of_injective he x k, ← vecContract_extVec_of_injective A he x k]

/-- Injective principal sub-tensors preserve the Z-tensor property. -/
theorem IsZTensor.principalSubtensor {R : Type*} [Zero R] [LE R] {A : CubicTensor m n R}
    (hA : A.IsZTensor) {e : Fin r → Fin n} (he : Function.Injective e) :
    (A.principalSubtensor e).IsZTensor := fun idx ⟨j, k, hjk⟩ ↦ hA (e ∘ idx) ⟨j, k, he.ne hjk⟩

/-- `C : CubicTensor m r R` is a **principal sub-tensor** of `A : CubicTensor m n R` if there
exists an embedding `e : Fin r ↪ Fin n` such that `C = A.principalSubtensor e`. -/
@[expose] def IsPrincipalSubtensor {R : Type*} (C : CubicTensor m r R)
    (A : CubicTensor m n R) : Prop :=
  ∃ e : Fin r ↪ Fin n, C = A.principalSubtensor e

/-- Definitional expansion of `CubicTensor.IsPrincipalSubtensor`. -/
theorem isPrincipalSubtensor_def {R : Type*} (C : CubicTensor m r R) (A : CubicTensor m n R) :
    C.IsPrincipalSubtensor A = (∃ e : Fin r ↪ Fin n, C = A.principalSubtensor e) := rfl

/-- Characterization of `CubicTensor.IsPrincipalSubtensor`. -/
@[simp, grind =] theorem isPrincipalSubtensor_iff {R : Type*} (C : CubicTensor m r R)
    (A : CubicTensor m n R) :
    C.IsPrincipalSubtensor A ↔ ∃ e : Fin r ↪ Fin n, C = A.principalSubtensor e := Iff.rfl

/-- Any principal sub-tensor has dimension at most that of the ambient tensor. -/
theorem IsPrincipalSubtensor.card_le {R : Type*} {C : CubicTensor m r R}
    {A : CubicTensor m n R} (h : C.IsPrincipalSubtensor A) : r ≤ n := by
  obtain ⟨e, _⟩ := h; simpa using Fintype.card_le_of_injective e e.injective

end PrincipalSubtensor

section PartiallyAllOne

/-- The order-`m`, dimension-`n` **partially all-one tensor** supported on `J : Finset (Fin n)`:
entries are `1` when every mode index lies in `J`, and `0` otherwise. -/
@[expose] def partiallyAllOne (m : ℕ) {n : ℕ} {R : Type*} [Zero R] [One R]
    (J : Finset (Fin n)) : CubicTensor m n R :=
  fun idx ↦ if ∀ k : Fin m, idx k ∈ J then 1 else 0

/-- Definitional expansion of `CubicTensor.partiallyAllOne`. -/
theorem partiallyAllOne_def (m : ℕ) {n : ℕ} {R : Type*} [Zero R] [One R]
    (J : Finset (Fin n)) :
    (partiallyAllOne m J : CubicTensor m n R) =
      fun idx ↦ if ∀ k : Fin m, idx k ∈ J then 1 else 0 := rfl

/-- Entry evaluation of `CubicTensor.partiallyAllOne`. -/
@[simp, grind =] theorem partiallyAllOne_apply {m n : ℕ} {R : Type*} [Zero R] [One R]
    (J : Finset (Fin n)) (idx : Fin m → Fin n) :
    (partiallyAllOne m J : CubicTensor m n R) idx =
      if ∀ k : Fin m, idx k ∈ J then 1 else 0 := rfl

/-- Every partially all-one tensor is symmetric. -/
theorem isSymmetric_partiallyAllOne (m : ℕ) {n : ℕ} {R : Type*} [Zero R] [One R]
    (J : Finset (Fin n)) : (partiallyAllOne m J : CubicTensor m n R).IsSymmetric := by
  intro π idx; simp only [partiallyAllOne_apply, Function.comp_apply]
  have heq : (∀ k : Fin m, idx (π k) ∈ J) ↔ ∀ k : Fin m, idx k ∈ J :=
    ⟨fun h k ↦ by simpa using h (π.symm k), fun h k ↦ h (π k)⟩
  simp only [heq]

/-- The order-`m`, dimension-`n` all-one cubic tensor with every entry equal to `1`. -/
@[expose] def allOne (m n : ℕ) {R : Type*} [One R] : CubicTensor m n R := fun _ ↦ 1

/-- Definitional expansion of `CubicTensor.allOne`. -/
theorem allOne_def (m n : ℕ) {R : Type*} [One R] :
    (allOne m n : CubicTensor m n R) = fun _ ↦ 1 := rfl

/-- Entry evaluation of `CubicTensor.allOne`. -/
@[simp, grind =] theorem allOne_apply {m n : ℕ} {R : Type*} [One R] (idx : Fin m → Fin n) :
    (allOne m n : CubicTensor m n R) idx = 1 := rfl

/-- `partiallyAllOne m Finset.univ` equals `allOne m n`. -/
theorem partiallyAllOne_univ (m n : ℕ) {R : Type*} [Zero R] [One R] :
    (partiallyAllOne m (Finset.univ : Finset (Fin n)) : CubicTensor m n R) = allOne m n := by
  funext idx; simp [partiallyAllOne_apply, allOne_apply]

variable {m n : ℕ}

/-- Homogeneous form of `partiallyAllOne m J`: `(partiallyAllOne m J).homogForm x = (∑ j ∈ J,
x j) ^ m` for every order `m : ℕ`. -/
theorem homogForm_partiallyAllOne {R : Type*} [CommSemiring R] (J : Finset (Fin n))
    (x : Fin n → R) :
    (partiallyAllOne m J : CubicTensor m n R).homogForm x = (∑ j ∈ J, x j) ^ m := by
  classical
  have hsum : ∑ j ∈ J, x j = ∑ j : Fin n, if j ∈ J then x j else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, show (∑ j : Fin n, if j ∈ J then x j else 0) ^ m =
      ∏ _k : Fin m, ∑ j : Fin n, if j ∈ J then x j else 0 by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [Fintype.prod_sum fun (_k : Fin m) (j : Fin n) ↦ if j ∈ J then x j else 0, homogForm_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hc : ∀ k : Fin m, idx k ∈ J
  · rw [partiallyAllOne_apply]; split_ifs
    rw [one_mul]; exact (Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> simp_all).symm
  · have hnc := hc
    push Not at hnc; obtain ⟨k, hk⟩ := hnc
    rw [partiallyAllOne_apply]; split_ifs
    rw [zero_mul]
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm

/-- Every even-order partially all-one tensor is positive semidefinite. -/
theorem isPosSemidef_partiallyAllOne (he : Even m) (J : Finset (Fin n)) :
    (partiallyAllOne m J : CubicTensor m n ℝ).IsPosSemidef := fun x ↦ by
  rw [homogForm_partiallyAllOne]; exact he.pow_nonneg _

/-- Mode-0 row sum of `partiallyAllOne m J` when `0 < m`. -/
theorem rowSum_partiallyAllOne (hm : 0 < m) {R : Type*} [CommSemiring R]
    (J : Finset (Fin n)) (i : Fin n) :
    (partiallyAllOne m J : CubicTensor m n R).rowSum i =
      if i ∈ J then (J.card : R) ^ (m - 1) else 0 := by
  classical
  let f : Fin m → Fin n → R := fun k j ↦
    if k = ⟨0, hm⟩ then (if j = i ∧ j ∈ J then 1 else 0) else (if j ∈ J then 1 else 0)
  have hp := Fintype.prod_sum f
  have hlhs : ∏ k : Fin m, ∑ j : Fin n, f k j =
      if i ∈ J then (J.card : R) ^ (m - 1) else 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩)]
    have h0 : ∑ j : Fin n, f ⟨0, hm⟩ j = if i ∈ J then 1 else 0 := by
      simp only [f, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hrest : ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ∑ j : Fin n, f k j =
        (J.card : R) ^ (m - 1) := by
      have hterm : ∀ k ∈ Finset.univ.erase ⟨0, hm⟩,
          ∑ j : Fin n, f k j = (J.card : R) := fun k hk ↦ by
        simp [f, Finset.ne_of_mem_erase hk, Finset.sum_ite_mem]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest]; split_ifs <;> simp
  rw [hlhs] at hp
  rw [rowSum_apply_of_pos hm, hp]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases h0 : idx ⟨0, hm⟩ = i
  · by_cases hc : ∀ k : Fin m, idx k ∈ J
    · have hiJ : i ∈ J := h0 ▸ hc ⟨0, hm⟩
      rw [partiallyAllOne_apply]; split_ifs
      exact (Finset.prod_eq_one fun k _ ↦ by
        by_cases hk : k = ⟨0, hm⟩
        · subst hk; simp [f, h0, hiJ]
        · simp [f, hk, hc k]).symm
    · have hnc := hc
      push Not at hnc; obtain ⟨k, hk⟩ := hnc
      rw [partiallyAllOne_apply]; split_ifs
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by
        by_cases hk0 : k = ⟨0, hm⟩
        · subst hk0; simp [f, hk]
        · simp [f, hk0, hk])).symm
  · split_ifs
    exact (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (by simp [f, h0])).symm

end PartiallyAllOne

/-! ### Section 5: Concrete `Fin 2` non-vacuity and separation witnesses -/

section Witnesses

/-- Non-symmetric order-2, dimension-2 tensor `[[1, -3], [0, 0]]`: a P₀-tensor that is neither
positive semidefinite nor a P-tensor. -/
@[expose] def p0NonPsdNonPWitness : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![1, -3], ![0, 0]])

/-- Definitional expansion of `CubicTensor.p0NonPsdNonPWitness`. -/
theorem p0NonPsdNonPWitness_def :
    p0NonPsdNonPWitness = ofMatrix (Matrix.of ![![1, -3], ![0, 0]]) := rfl

/-- Entry evaluation of `CubicTensor.p0NonPsdNonPWitness`. -/
@[simp, grind =] theorem p0NonPsdNonPWitness_apply (idx : Fin 2 → Fin 2) :
    p0NonPsdNonPWitness idx = (![![(1 : ℝ), -3], ![0, 0]]) (idx 0) (idx 1) := rfl

/-- `p0NonPsdNonPWitness` is a P₀-tensor. -/
theorem isP0Tensor_p0NonPsdNonPWitness : p0NonPsdNonPWitness.IsP0Tensor := by
  rw [isP0Tensor_iff]; intro x hx
  simp_rw [vecContract_two_eq_mulVec, p0NonPsdNonPWitness_def, toMatrix_ofMatrix]
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    exact ⟨0, h0, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, mul_self_nonneg]⟩
  · exact ⟨1, h1, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- `p0NonPsdNonPWitness` is not positive semidefinite (value `-2` at `![1, 1]`). -/
theorem not_isPosSemidef_p0NonPsdNonPWitness : ¬ p0NonPsdNonPWitness.IsPosSemidef := fun h ↦ by
  have h0 := h ![1, 1]
  rw [homogForm_two_eq_dotProduct_mulVec, p0NonPsdNonPWitness_def, toMatrix_ofMatrix] at h0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- `p0NonPsdNonPWitness` is not a P-tensor (`(1, 1)` entry is `0`). -/
theorem not_isPTensor_p0NonPsdNonPWitness : ¬ p0NonPsdNonPWitness.IsPTensor := fun h ↦ by
  have hpos := h.diag_pos (by decide : 0 < 2) 1
  norm_num [p0NonPsdNonPWitness_apply] at hpos

/-- Non-symmetric order-2, dimension-2 tensor `[[1, 0], [-5, 6]]`: a strictly diagonally dominant
Z-tensor that is not positive definite (nor positive semidefinite). -/
@[expose] def zDiagDomNonSymmWitness : CubicTensor 2 2 ℝ :=
  ofMatrix (Matrix.of ![![1, 0], ![-5, 6]])

/-- Definitional expansion of `CubicTensor.zDiagDomNonSymmWitness`. -/
theorem zDiagDomNonSymmWitness_def :
    zDiagDomNonSymmWitness = ofMatrix (Matrix.of ![![1, 0], ![-5, 6]]) := rfl

/-- Entry evaluation of `CubicTensor.zDiagDomNonSymmWitness`. -/
@[simp, grind =] theorem zDiagDomNonSymmWitness_apply (idx : Fin 2 → Fin 2) :
    zDiagDomNonSymmWitness idx = (![![(1 : ℝ), 0], ![-5, 6]]) (idx 0) (idx 1) := rfl

/-- `zDiagDomNonSymmWitness` is a Z-tensor. -/
theorem isZTensor_zDiagDomNonSymmWitness : zDiagDomNonSymmWitness.IsZTensor := by
  rw [isZTensor_two_iff_forall_ne]; intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `zDiagDomNonSymmWitness` is strictly diagonally dominant. -/
theorem isStrictlyDiagDominant_zDiagDomNonSymmWitness :
    zDiagDomNonSymmWitness.IsStrictlyDiagDominant := by
  rw [isStrictlyDiagDominant_iff]; intro i
  rw [offDiagRowAbsSum_two_eq_offDiagRowSum, zDiagDomNonSymmWitness_def, toMatrix_ofMatrix]
  (fin_cases i <;> simp [Matrix.offDiagRowSum_def, Fin.sum_univ_two])
  norm_num

/-- `zDiagDomNonSymmWitness` is not positive semidefinite (value `-1` at `![5, 2]`). -/
theorem not_isPosSemidef_zDiagDomNonSymmWitness :
    ¬ zDiagDomNonSymmWitness.IsPosSemidef := fun h ↦ by
  have h0 := h ![5, 2]
  rw [homogForm_two_eq_dotProduct_mulVec, zDiagDomNonSymmWitness_def, toMatrix_ofMatrix] at h0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0

/-- `zDiagDomNonSymmWitness` is not positive definite (value `-1` at `![5, 2]`). -/
theorem not_isPosDef_zDiagDomNonSymmWitness : ¬ zDiagDomNonSymmWitness.IsPosDef := fun h ↦
  not_isPosSemidef_zDiagDomNonSymmWitness (h.isPosSemidef (by decide : 0 < 2))

/-- `coposNonStrictWitness` is positive semidefinite. -/
theorem isPosSemidef_coposNonStrictWitness : coposNonStrictWitness.IsPosSemidef := by
  rw [coposNonStrictWitness_def, isPosSemidef_diagonal_iff (by decide) (by decide)]
  intro i; fin_cases i <;> norm_num

/-- `coposNonStrictWitness` is not positive definite. -/
theorem not_isPosDef_coposNonStrictWitness : ¬ coposNonStrictWitness.IsPosDef := fun h ↦
  not_isStrictlyCopositive_coposNonStrictWitness h.isStrictlyCopositive

/-- `coposNonStrictWitness` is weakly diagonally dominant. -/
theorem isDiagDominant_coposNonStrictWitness : coposNonStrictWitness.IsDiagDominant := by
  rw [isDiagDominant_iff, coposNonStrictWitness_def]
  intro i; rw [offDiagRowAbsSum_diagonal, diagonal_apply_const (by decide : 0 < 2)]
  fin_cases i <;> norm_num

/-- `coposNonStrictWitness` is not strictly diagonally dominant. -/
theorem not_isStrictlyDiagDominant_coposNonStrictWitness :
    ¬ coposNonStrictWitness.IsStrictlyDiagDominant := fun h ↦ by
  have h1 := h.diag_pos 1
  rw [coposNonStrictWitness_def, diagonal_apply_const (by decide : 0 < 2)] at h1
  norm_num at h1

/-- `strictlyCoposWitness` is not positive semidefinite. -/
theorem not_isPosSemidef_strictlyCoposWitness : ¬ strictlyCoposWitness.IsPosSemidef := fun h ↦ by
  have h0 := h ![1, -1]; rw [homogForm_strictlyCoposWitness] at h0; norm_num at h0

/-- `strictlyCoposWitness` is not a P₀-tensor (since it is symmetric and not positive
semidefinite). -/
theorem not_isP0Tensor_strictlyCoposWitness : ¬ strictlyCoposWitness.IsP0Tensor := fun h ↦
  not_isPosSemidef_strictlyCoposWitness
    ((isSymmetric_strictlyCoposWitness.isP0Tensor_iff_isPosSemidef (by decide : 0 < 2)).mp h)

/-- `strictlyCoposWitness` is not a Z-tensor (`(0, 1)` entry is `2 > 0`). -/
theorem not_isZTensor_strictlyCoposWitness : ¬ strictlyCoposWitness.IsZTensor := fun h ↦ by
  have h01 := h ![0, 1] ⟨0, 1, by decide⟩; norm_num [strictlyCoposWitness_apply] at h01

/-- `strictlyCoposWitness` is not weakly diagonally dominant. -/
theorem not_isDiagDominant_strictlyCoposWitness : ¬ strictlyCoposWitness.IsDiagDominant := fun h ↦
  not_isP0Tensor_strictlyCoposWitness (h.isP0Tensor (by decide) (by decide))

/-- Positive non-vacuity witness for `IsPosSemidef` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isPosSemidef_two : ∃ A : CubicTensor 2 2 ℝ, A.IsPosSemidef :=
  ⟨coposNonStrictWitness, isPosSemidef_coposNonStrictWitness⟩

/-- Negative witness for `IsPosSemidef` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isPosSemidef_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsPosSemidef :=
  ⟨strictlyCoposWitness, not_isPosSemidef_strictlyCoposWitness⟩

/-- Positive non-vacuity witness for `IsP0Tensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isP0Tensor_two : ∃ A : CubicTensor 2 2 ℝ, A.IsP0Tensor :=
  ⟨p0NonPsdNonPWitness, isP0Tensor_p0NonPsdNonPWitness⟩

/-- Negative witness for `IsP0Tensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isP0Tensor_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsP0Tensor :=
  ⟨strictlyCoposWitness, not_isP0Tensor_strictlyCoposWitness⟩

/-- Positive non-vacuity witness for `IsZTensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isZTensor_two : ∃ A : CubicTensor 2 2 ℝ, A.IsZTensor :=
  ⟨zDiagDomNonSymmWitness, isZTensor_zDiagDomNonSymmWitness⟩

/-- Negative witness for `IsZTensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isZTensor_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsZTensor :=
  ⟨strictlyCoposWitness, not_isZTensor_strictlyCoposWitness⟩

/-- Positive non-vacuity witness for `IsDiagDominant` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isDiagDominant_two : ∃ A : CubicTensor 2 2 ℝ, A.IsDiagDominant :=
  ⟨coposNonStrictWitness, isDiagDominant_coposNonStrictWitness⟩

/-- Negative witness for `IsDiagDominant` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isDiagDominant_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsDiagDominant :=
  ⟨strictlyCoposWitness, not_isDiagDominant_strictlyCoposWitness⟩

/-- Positive non-vacuity witness for `IsStrictlyDiagDominant` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isStrictlyDiagDominant_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsStrictlyDiagDominant :=
  ⟨zDiagDomNonSymmWitness, isStrictlyDiagDominant_zDiagDomNonSymmWitness⟩

/-- Negative witness for `IsStrictlyDiagDominant` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isStrictlyDiagDominant_two :
    ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsStrictlyDiagDominant :=
  ⟨coposNonStrictWitness, not_isStrictlyDiagDominant_coposNonStrictWitness⟩

/-- Strict separation: `coposNonStrictWitness` is positive semidefinite yet not positive
definite. -/
theorem exists_isPosSemidef_not_isPosDef_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsPosSemidef ∧ ¬ A.IsPosDef :=
  ⟨coposNonStrictWitness, isPosSemidef_coposNonStrictWitness, not_isPosDef_coposNonStrictWitness⟩

/-- Strict separation: `p0NonPsdNonPWitness` is an order-2 P₀-tensor that is neither positive
semidefinite nor a P-tensor. -/
theorem exists_isP0Tensor_not_isPosSemidef_not_isPTensor_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsP0Tensor ∧ ¬ A.IsPosSemidef ∧ ¬ A.IsPTensor :=
  ⟨p0NonPsdNonPWitness, isP0Tensor_p0NonPsdNonPWitness, not_isPosSemidef_p0NonPsdNonPWitness,
    not_isPTensor_p0NonPsdNonPWitness⟩

/-- Strict separation: `zDiagDomNonSymmWitness` is a strictly diagonally dominant Z-tensor that
is not positive definite (because it is non-symmetric). -/
theorem exists_isZTensor_isStrictlyDiagDominant_not_isPosDef_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsZTensor ∧ A.IsStrictlyDiagDominant ∧ ¬ A.IsPosDef :=
  ⟨zDiagDomNonSymmWitness, isZTensor_zDiagDomNonSymmWitness,
    isStrictlyDiagDominant_zDiagDomNonSymmWitness, not_isPosDef_zDiagDomNonSymmWitness⟩

/-- Strict separation: `coposNonStrictWitness` is weakly diagonally dominant yet not strictly
diagonally dominant. -/
theorem exists_isDiagDominant_not_isStrictlyDiagDominant_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsDiagDominant ∧ ¬ A.IsStrictlyDiagDominant :=
  ⟨coposNonStrictWitness, isDiagDominant_coposNonStrictWitness,
    not_isStrictlyDiagDominant_coposNonStrictWitness⟩

end Witnesses

end CubicTensor
