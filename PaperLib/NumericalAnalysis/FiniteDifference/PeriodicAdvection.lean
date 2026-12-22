module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Periodic Cyclic Shift and Three-Point Advection-Diffusion Difference Operators

This module develops periodic and unrestricted two-sided three-point advection-diffusion
difference operators:

1. **Periodic cyclic shift and three-point operator on `EuclideanSpace K (Fin p)`**:
   for `[RCLike K]` and `[NeZero p]`, defines constant vectors (`periodicConst`), the isometric
   cyclic shift equivalence (`periodicShiftIsometry`) and continuous linear operator
   (`periodicShift`), the three-point periodic operator (`periodicAdvDiffOp`), and its Hilbert-space
   adjoint (`adjoint_periodicAdvDiffOp`). Establishes the periodic Fredholm alternative: when
   `kPlus ≠ 0`, `kMinus ≠ 0`, and `(star kMinus / star kPlus) ^ p ≠ 1`, the adjoint kernel is
   spanned by `periodicConst K p 1` (`mem_ker_adjoint_periodicAdvDiffOp_iff_const`,
   `ker_adjoint_periodicAdvDiffOp_eq_span`), `LinearMap.range (periodicAdvDiffOp kPlus kMinus)`
   equals the orthogonal complement of the adjoint kernel (`mem_range_periodicAdvDiffOp_iff_inner`),
   and `periodicConst K p h` lies in the range if and only if `h = 0`
   (`periodicConst_mem_range_periodicAdvDiffOp_iff`,
   `periodicConst_mem_range_periodicAdvDiffOp_real_iff`).
2. **Unrestricted integer-sequence difference operators (`ℤ → F`)**:
   over any commutative ring `[CommRing F]`, defines the primal and formal adjoint three-point
   operators (`seqAdvDiffOp`, `seqAdvDiffAdjoint`) and their linearity API; over any field
   `[Field F]`, characterizes their kernels via geometric progressions
   (`seqAdvDiffOp_eq_zero_iff_zpow`, `seqAdvDiffAdjoint_eq_zero_iff_zpow`), proves non-vanishing
   of `seqAdvDiffAdjoint` on the primal geometric mode when `kPlus + kMinus ≠ 0`
   (`seqAdvDiffAdjoint_zpow_ne_zero`), characterizes the equal-rate and degenerate kernels
   (`seqAdvDiffOp_same_eq_zero_iff_affine`, `seqAdvDiffOp_zero_left_eq_zero_iff`,
   `seqAdvDiffAdjoint_zero_right_eq_zero_iff`), and deduces Liouville boundedness elimination over
   `ℝ` (`eq_const_of_seqAdvDiffOp_eq_zero_of_bdd`, `eq_const_of_seqAdvDiffOp_same_eq_zero_of_bdd`).
3. **Benchmark witnesses**: concrete real realizations on `EuclideanSpace ℝ (Fin 3)` and `ℤ → ℝ`
   (`periodicAdvDiffOp_witness_real`, `seqAdvDiffOp_witness_real`), plus sharpness counterexamples
   for the zero-rate and zero-sum hypotheses.

## Main declarations

* `NumericalAnalysis.periodicConst`, `NumericalAnalysis.periodicShiftIsometry`,
  `NumericalAnalysis.periodicShift`, `NumericalAnalysis.adjoint_periodicShift`,
  `NumericalAnalysis.periodicAdvDiffOp`, `NumericalAnalysis.adjoint_periodicAdvDiffOp`,
  `NumericalAnalysis.mem_ker_adjoint_periodicAdvDiffOp_iff_const`,
  `NumericalAnalysis.ker_adjoint_periodicAdvDiffOp_eq_span`,
  `NumericalAnalysis.mem_range_periodicAdvDiffOp_iff_inner`,
  `NumericalAnalysis.mem_range_periodicAdvDiffOp_iff_sum_eq_zero`,
  `NumericalAnalysis.periodicConst_mem_range_periodicAdvDiffOp_iff`,
  `NumericalAnalysis.periodicConst_mem_range_periodicAdvDiffOp_real_iff`.
* `NumericalAnalysis.seqAdvDiffOp`, `NumericalAnalysis.seqAdvDiffAdjoint`,
  `NumericalAnalysis.seqAdvDiffOp_eq_zero_iff_zpow`,
  `NumericalAnalysis.seqAdvDiffAdjoint_eq_zero_iff_zpow`,
  `NumericalAnalysis.seqAdvDiffAdjoint_zpow_ne_zero`,
  `NumericalAnalysis.seqAdvDiffOp_same_eq_zero_iff_affine`,
  `NumericalAnalysis.eq_const_of_seqAdvDiffOp_eq_zero_of_bdd`,
  `NumericalAnalysis.eq_const_of_seqAdvDiffOp_same_eq_zero_of_bdd`.
* `NumericalAnalysis.periodicAdvDiffOp_witness_real`, `NumericalAnalysis.seqAdvDiffOp_witness_real`.

## References

* Eleonora Agostinelli, Keith L. Chambers, Helen M. Byrne, Mohit P. Dalwadi, *A multiscale
  discrete-to-continuum framework for structured population models*, arXiv:2603.15217 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open scoped InnerProductSpace

section PeriodicOperator

/-- Constant vector in `EuclideanSpace K (Fin p)` with all coordinates equal to `c`. -/
@[expose] def periodicConst (K : Type*) (p : ℕ) (c : K) : EuclideanSpace K (Fin p) :=
  WithLp.toLp 2 (fun _ ↦ c)

/-- Definitional expansion of `periodicConst`. -/
theorem periodicConst_def (K : Type*) (p : ℕ) (c : K) :
    periodicConst K p c = WithLp.toLp 2 (fun _ ↦ c) := rfl

/-- Coordinate evaluation of `periodicConst`. -/
@[simp, grind =]
theorem periodicConst_apply (K : Type*) (p : ℕ) (c : K) (i : Fin p) :
    periodicConst K p c i = c := rfl

/-- The constant vector with entry `0` equals `0` in `EuclideanSpace K (Fin p)`. -/
@[simp, grind =]
theorem periodicConst_zero (K : Type*) [SeminormedAddCommGroup K] (p : ℕ) :
    periodicConst K p 0 = 0 := by ext i; simp

/-- The periodic forward cyclic shift `v ↦ (i ↦ v (i + 1))` as a linear isometric equivalence
on `EuclideanSpace K (Fin p)`. -/
@[expose] noncomputable def periodicShiftIsometry (K : Type*) [RCLike K] (p : ℕ) [NeZero p] :
    EuclideanSpace K (Fin p) ≃ₗᵢ[K] EuclideanSpace K (Fin p) where
  toFun v := WithLp.toLp 2 (fun i ↦ v (i + 1))
  invFun v := WithLp.toLp 2 (fun i ↦ v (i - 1))
  left_inv v := by ext i; exact congrArg v (sub_add_cancel i 1)
  right_inv v := by ext i; exact congrArg v (add_sub_cancel_right i 1)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin p)) (fun i ↦ ‖v i‖ ^ 2)

/-- Coordinate evaluation of `periodicShiftIsometry`. -/
@[simp, grind =]
theorem periodicShiftIsometry_apply (K : Type*) [RCLike K] (p : ℕ) [NeZero p]
    (v : EuclideanSpace K (Fin p)) (i : Fin p) : periodicShiftIsometry K p v i = v (i + 1) := rfl

/-- Coordinate evaluation of the inverse periodic shift `(periodicShiftIsometry K p).symm`. -/
@[simp, grind =]
theorem periodicShiftIsometry_symm_apply (K : Type*) [RCLike K] (p : ℕ) [NeZero p]
    (v : EuclideanSpace K (Fin p)) (i : Fin p) :
    (periodicShiftIsometry K p).symm v i = v (i - 1) := rfl

/-- The periodic forward cyclic shift on `EuclideanSpace K (Fin p)` as a continuous linear
operator. -/
@[expose] noncomputable def periodicShift (K : Type*) [RCLike K] (p : ℕ) [NeZero p] :
    EuclideanSpace K (Fin p) →L[K] EuclideanSpace K (Fin p) :=
  (periodicShiftIsometry K p).toContinuousLinearMap

/-- Definitional expansion of `periodicShift`. -/
theorem periodicShift_def (K : Type*) [RCLike K] (p : ℕ) [NeZero p] :
    periodicShift K p = (periodicShiftIsometry K p).toContinuousLinearMap := rfl

/-- Coordinate evaluation of `periodicShift`. -/
@[simp, grind =]
theorem periodicShift_apply (K : Type*) [RCLike K] (p : ℕ) [NeZero p]
    (v : EuclideanSpace K (Fin p)) (i : Fin p) : periodicShift K p v i = v (i + 1) := rfl

/-- The Hilbert-space adjoint of the forward cyclic shift `periodicShift K p` is the backward
cyclic shift `(periodicShiftIsometry K p).symm.toContinuousLinearMap`. -/
theorem adjoint_periodicShift (K : Type*) [RCLike K] (p : ℕ) [NeZero p] :
    ContinuousLinearMap.adjoint (periodicShift K p) =
      (periodicShiftIsometry K p).symm.toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y; simp only [PiLp.inner_apply, periodicShift_apply]
  refine (Equiv.sum_comp (Equiv.addRight (1 : Fin p))
    (fun i ↦ ⟪(periodicShiftIsometry K p).symm.toContinuousLinearMap x i, y i⟫_K)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- The three-point periodic advection-diffusion difference operator on
`EuclideanSpace K (Fin p)`, sending `v` to
`i ↦ kMinus * v (i + 1) - (kPlus + kMinus) * v i + kPlus * v (i - 1)`. -/
@[expose] noncomputable def periodicAdvDiffOp {K : Type*} [RCLike K] {p : ℕ} [NeZero p]
    (kPlus kMinus : K) : EuclideanSpace K (Fin p) →L[K] EuclideanSpace K (Fin p) :=
  kMinus • periodicShift K p - (kPlus + kMinus) • ContinuousLinearMap.id K _ +
    kPlus • (periodicShiftIsometry K p).symm.toContinuousLinearMap

/-- Definitional expansion of `periodicAdvDiffOp`. -/
theorem periodicAdvDiffOp_def {K : Type*} [RCLike K] {p : ℕ} [NeZero p] (kPlus kMinus : K) :
    periodicAdvDiffOp (K := K) (p := p) kPlus kMinus =
      kMinus • periodicShift K p - (kPlus + kMinus) • ContinuousLinearMap.id K _ +
        kPlus • (periodicShiftIsometry K p).symm.toContinuousLinearMap := rfl

/-- Coordinate evaluation of `periodicAdvDiffOp`. -/
@[simp, grind =]
theorem periodicAdvDiffOp_apply {K : Type*} [RCLike K] {p : ℕ} [NeZero p] (kPlus kMinus : K)
    (v : EuclideanSpace K (Fin p)) (i : Fin p) : periodicAdvDiffOp kPlus kMinus v i =
      kMinus * v (i + 1) - (kPlus + kMinus) * v i + kPlus * v (i - 1) := by
  simp [periodicAdvDiffOp_def, smul_eq_mul]

/-- Every constant vector `periodicConst K p c` lies in the kernel of `periodicAdvDiffOp`. -/
@[simp, grind =]
theorem periodicAdvDiffOp_periodicConst_eq_zero {K : Type*} [RCLike K] {p : ℕ} [NeZero p]
    (kPlus kMinus c : K) :
    periodicAdvDiffOp kPlus kMinus (periodicConst K p c) = 0 := by ext i; simp; ring

/-- Formula for the Hilbert-space adjoint of `periodicAdvDiffOp kPlus kMinus`. -/
theorem adjoint_periodicAdvDiffOp {K : Type*} [RCLike K] {p : ℕ} [NeZero p] (kPlus kMinus : K) :
    ContinuousLinearMap.adjoint (periodicAdvDiffOp (K := K) (p := p) kPlus kMinus) =
      (star kMinus) • (periodicShiftIsometry K p).symm.toContinuousLinearMap -
        (star kPlus + star kMinus) • ContinuousLinearMap.id K _ +
        (star kPlus) • periodicShift K p := by
  have hadj_symm :
      ContinuousLinearMap.adjoint ((periodicShiftIsometry K p).symm.toContinuousLinearMap) =
        periodicShift K p := by rw [← adjoint_periodicShift, ContinuousLinearMap.adjoint_adjoint]
  simp only [periodicAdvDiffOp_def, map_add, map_sub, map_smulₛₗ, RCLike.star_def,
    adjoint_periodicShift, ContinuousLinearMap.adjoint_id, hadj_symm]

/-- Coordinate evaluation of `ContinuousLinearMap.adjoint (periodicAdvDiffOp kPlus kMinus)`. -/
@[simp, grind =]
theorem adjoint_periodicAdvDiffOp_apply {K : Type*} [RCLike K] {p : ℕ} [NeZero p]
    (kPlus kMinus : K) (y : EuclideanSpace K (Fin p)) (i : Fin p) :
    ContinuousLinearMap.adjoint (periodicAdvDiffOp kPlus kMinus) y i = star kPlus * y (i + 1) -
      (star kPlus + star kMinus) * y i + star kMinus * y (i - 1) := by
  rw [adjoint_periodicAdvDiffOp]; simp [smul_eq_mul]; ring

/-- Every constant vector lies in the kernel of the adjoint of `periodicAdvDiffOp`. -/
@[simp, grind =]
theorem adjoint_periodicAdvDiffOp_periodicConst_eq_zero {K : Type*} [RCLike K] {p : ℕ} [NeZero p]
    (kPlus kMinus c : K) :
    ContinuousLinearMap.adjoint (periodicAdvDiffOp kPlus kMinus) (periodicConst K p c) = 0 := by
  ext i; simp; ring

/-- When `kPlus ≠ 0`, `kMinus ≠ 0`, and `(star kMinus / star kPlus) ^ p ≠ 1`, every vector in the
kernel of `ContinuousLinearMap.adjoint (periodicAdvDiffOp kPlus kMinus)` is constant. -/
theorem mem_ker_adjoint_periodicAdvDiffOp_iff_const {K : Type*} [RCLike K] {p : ℕ} [NeZero p]
    {kPlus kMinus : K} (hkPlus : kPlus ≠ 0) (hkMinus : kMinus ≠ 0)
    (hpow : (star kMinus / star kPlus) ^ p ≠ 1) :
    ∀ y ∈ LinearMap.ker (ContinuousLinearMap.adjoint (periodicAdvDiffOp (p := p) kPlus kMinus) :
      EuclideanSpace K (Fin p) →ₗ[K] EuclideanSpace K (Fin p)),
      ∃ c : K, y = periodicConst K p c := by
  intro y hy
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
  let r : K := star kMinus / star kPlus
  let d : Fin p → K := fun i ↦ y (i + 1) - y i
  have hkPlus_star : star kPlus ≠ 0 := star_ne_zero.mpr hkPlus
  have hkMinus_star : star kMinus ≠ 0 := star_ne_zero.mpr hkMinus
  have hr0 : r ≠ 0 := div_ne_zero hkMinus_star hkPlus_star
  have hd_inv : ∀ i : Fin p, r⁻¹ * d (i + 1) = d i := by
    intro i
    have hi : ContinuousLinearMap.adjoint (periodicAdvDiffOp kPlus kMinus) y (i + 1) = 0 := by
      rw [hy]; simp
    rw [adjoint_periodicAdvDiffOp_apply, add_sub_cancel_right] at hi
    have hmul : star kPlus * d (i + 1) = star kMinus * d i := by
      dsimp [d]; simp only [RCLike.star_def] at hi ⊢; linear_combination hi
    calc
      r⁻¹ * d (i + 1) = (star kPlus / star kMinus) * d (i + 1) := by simp [r, inv_div]
      _ = (star kPlus * d (i + 1)) / star kMinus := div_mul_eq_mul_div _ _ _
      _ = (star kMinus * d i) / star kMinus := by rw [hmul]
      _ = d i := mul_div_cancel_left₀ _ hkMinus_star
  have hd_step : ∀ i : Fin p, d (i + 1) = r * d i :=
    fun i ↦ by rw [← hd_inv i, mul_inv_cancel_left₀ hr0]
  have hofNat_succ : ∀ k : ℕ, Fin.ofNat p (k + 1) = Fin.ofNat p k + 1 :=
    fun k ↦ Fin.ext (by simp [Fin.add_def, Nat.add_mod])
  have hofNat_self : ∀ i : Fin p, Fin.ofNat p i.val = i :=
    fun i ↦ Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hd_nat : ∀ k : ℕ, d (Fin.ofNat p k) = r ^ k * d 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [hofNat_succ, hd_step, ih, pow_succ']; ring
  have hd_fin : ∀ i : Fin p, d i = r ^ i.val * d 0 :=
    fun i ↦ by have hi := hd_nat i.val; rwa [hofNat_self i] at hi
  have hsum_d_zero : ∑ i : Fin p, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin p, y (i + 1) = ∑ i : Fin p, y i :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin p)) y
    rw [hshift, sub_self]
  have hsum_d_geom : ∑ i : Fin p, d i = (∑ j ∈ Finset.range p, r ^ j) * d 0 := by
    calc
      ∑ i : Fin p, d i = ∑ i : Fin p, r ^ i.val * d 0 := Finset.sum_congr rfl fun i _ ↦ hd_fin i
      _ = (∑ i : Fin p, r ^ i.val) * d 0 := (Finset.sum_mul _ _ _).symm
      _ = (∑ j ∈ Finset.range p, r ^ j) * d 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ r ^ j) p]
  have hgeom_ne : ∑ j ∈ Finset.range p, r ^ j ≠ 0 := by
    intro hzero; have hmul := geom_sum_mul r p
    rw [hzero, zero_mul, eq_comm, sub_eq_zero] at hmul; exact hpow hmul
  have hd0 : d 0 = 0 :=
    (mul_eq_zero.mp (hsum_d_geom.symm.trans hsum_d_zero)).resolve_left hgeom_ne
  have hy_step : ∀ i : Fin p, y (i + 1) = y i := by
    intro i; have hdi : d i = 0 := by rw [hd_fin i, hd0, mul_zero]
    exact sub_eq_zero.mp hdi
  have hy_nat : ∀ k : ℕ, y (Fin.ofNat p k) = y 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [hofNat_succ, hy_step, ih]
  refine ⟨y 0, ?_⟩; ext i
  have hi := hy_nat i.val; rw [hofNat_self i] at hi; exact hi

/-- Under the non-resonance conditions `kPlus ≠ 0`, `kMinus ≠ 0`, and
`(star kMinus / star kPlus) ^ p ≠ 1`, the kernel of
`ContinuousLinearMap.adjoint (periodicAdvDiffOp kPlus kMinus)` is the one-dimensional span of
`periodicConst K p 1`. -/
theorem ker_adjoint_periodicAdvDiffOp_eq_span {K : Type*} [RCLike K] {p : ℕ} [NeZero p]
    {kPlus kMinus : K} (hkPlus : kPlus ≠ 0) (hkMinus : kMinus ≠ 0)
    (hpow : (star kMinus / star kPlus) ^ p ≠ 1) :
    LinearMap.ker (ContinuousLinearMap.adjoint (periodicAdvDiffOp (p := p) kPlus kMinus) :
        EuclideanSpace K (Fin p) →ₗ[K] EuclideanSpace K (Fin p)) =
      Submodule.span K {periodicConst K p 1} := by
  refine le_antisymm ?_ ?_
  · intro y hy
    obtain ⟨c, rfl⟩ := mem_ker_adjoint_periodicAdvDiffOp_iff_const hkPlus hkMinus hpow y hy
    have hsmul : periodicConst K p c = c • periodicConst K p 1 := by ext i; simp
    rw [hsmul]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact adjoint_periodicAdvDiffOp_periodicConst_eq_zero kPlus kMinus 1

/-- Finite-dimensional Fredholm alternative for `periodicAdvDiffOp kPlus kMinus`: a vector `w`
lies in `LinearMap.range (periodicAdvDiffOp kPlus kMinus)` if and only if `w` is orthogonal to
every vector in the kernel of `ContinuousLinearMap.adjoint (periodicAdvDiffOp kPlus kMinus)`. -/
theorem mem_range_periodicAdvDiffOp_iff_inner {K : Type*} [RCLike K] {p : ℕ} [NeZero p]
    (kPlus kMinus : K) (w : EuclideanSpace K (Fin p)) :
    w ∈ LinearMap.range (periodicAdvDiffOp (p := p) kPlus kMinus :
        EuclideanSpace K (Fin p) →ₗ[K] EuclideanSpace K (Fin p)) ↔
      ∀ y ∈ LinearMap.ker (ContinuousLinearMap.adjoint (periodicAdvDiffOp (p := p) kPlus kMinus) :
        EuclideanSpace K (Fin p) →ₗ[K] EuclideanSpace K (Fin p)),
        ⟪y, w⟫_K = 0 := by
  let T := periodicAdvDiffOp (K := K) (p := p) kPlus kMinus
  rw [← Submodule.mem_orthogonal (ContinuousLinearMap.adjoint T).ker w,
    ← ContinuousLinearMap.orthogonal_range T, Submodule.orthogonal_orthogonal]

/-- Under the non-resonance conditions `kPlus ≠ 0`, `kMinus ≠ 0`, and
`(star kMinus / star kPlus) ^ p ≠ 1`, a vector `w : EuclideanSpace K (Fin p)` lies in
`LinearMap.range (periodicAdvDiffOp kPlus kMinus)` if and only if the sum of its coordinates
vanishes. -/
theorem mem_range_periodicAdvDiffOp_iff_sum_eq_zero {K : Type*} [RCLike K] {p : ℕ} [NeZero p]
    {kPlus kMinus : K} (hkPlus : kPlus ≠ 0) (hkMinus : kMinus ≠ 0)
    (hpow : (star kMinus / star kPlus) ^ p ≠ 1) (w : EuclideanSpace K (Fin p)) :
    w ∈ LinearMap.range (periodicAdvDiffOp (p := p) kPlus kMinus :
        EuclideanSpace K (Fin p) →ₗ[K] EuclideanSpace K (Fin p)) ↔
      ∑ i : Fin p, w i = 0 := by
  rw [mem_range_periodicAdvDiffOp_iff_inner,
    ker_adjoint_periodicAdvDiffOp_eq_span hkPlus hkMinus hpow]
  have hinner_one : ⟪periodicConst K p 1, w⟫_K = ∑ i : Fin p, w i := by simp [PiLp.inner_apply]
  refine ⟨fun h ↦ ?_, fun hsum y hy ↦ ?_⟩
  · rw [← hinner_one]; exact h (periodicConst K p 1) (Submodule.subset_span rfl)
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, hinner_one, hsum, mul_zero]

/-- A constant forcing vector `periodicConst K p h` lies in the range of
`periodicAdvDiffOp kPlus kMinus` if and only if `h = 0`, whenever either `p = 1` or
`kPlus ≠ 0 ∧ kMinus ≠ 0 ∧ (star kMinus / star kPlus) ^ p ≠ 1`. -/
theorem periodicConst_mem_range_periodicAdvDiffOp_iff {K : Type*} [RCLike K] (p : ℕ) [NeZero p]
    (kPlus kMinus h : K)
    (hp : p = 1 ∨ (kPlus ≠ 0 ∧ kMinus ≠ 0 ∧ (star kMinus / star kPlus) ^ p ≠ 1)) :
    periodicConst K p h ∈ LinearMap.range (periodicAdvDiffOp (p := p) kPlus kMinus :
        EuclideanSpace K (Fin p) →ₗ[K] EuclideanSpace K (Fin p)) ↔
      h = 0 := by
  rcases hp with rfl | ⟨hkPlus, hkMinus, hpow⟩
  · refine ⟨fun hmem ↦ ?_, fun hh ↦ ?_⟩
    · rcases hmem with ⟨v, hv⟩
      have hv0 : periodicAdvDiffOp kPlus kMinus v 0 = periodicConst K 1 h 0 :=
        congrArg (fun x : EuclideanSpace K (Fin 1) ↦ x 0) hv
      have h01 : (0 : Fin 1) + 1 = 0 := Subsingleton.elim _ _
      have h01' : (0 : Fin 1) - 1 = 0 := Subsingleton.elim _ _
      simp only [periodicAdvDiffOp_apply, periodicConst_apply, h01, h01'] at hv0
      have hzero : kMinus * v 0 - (kPlus + kMinus) * v 0 + kPlus * v 0 = 0 := by ring
      exact (hzero.symm.trans hv0).symm
    · rw [hh, periodicConst_zero]; exact Submodule.zero_mem _
  · rw [mem_range_periodicAdvDiffOp_iff_sum_eq_zero hkPlus hkMinus hpow]
    simp only [periodicConst_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr (NeZero.ne p))

/-- Real positive-rate specialization of `periodicConst_mem_range_periodicAdvDiffOp_iff`:
for `0 < kPlus`, `0 < kMinus`, `kPlus ≠ kMinus`, and `[NeZero p]`, a constant vector
`periodicConst ℝ p h` lies in `LinearMap.range (periodicAdvDiffOp kPlus kMinus)` if and only if
`h = 0`. -/
theorem periodicConst_mem_range_periodicAdvDiffOp_real_iff (p : ℕ) [NeZero p]
    {kPlus kMinus : ℝ} (hkPlus : 0 < kPlus) (hkMinus : 0 < kMinus) (hne : kPlus ≠ kMinus)
    (h : ℝ) :
    periodicConst ℝ p h ∈ LinearMap.range (periodicAdvDiffOp (p := p) kPlus kMinus :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ↔
      h = 0 := by
  refine periodicConst_mem_range_periodicAdvDiffOp_iff p kPlus kMinus h (Or.inr ?_)
  refine ⟨hkPlus.ne', hkMinus.ne', ?_⟩
  simp only [star_trivial]
  have hr_pos : 0 < kMinus / kPlus := div_pos hkMinus hkPlus
  have hr_ne : kMinus / kPlus ≠ 1 := fun hdiv ↦ hne ((div_eq_one_iff_eq hkPlus.ne').mp hdiv).symm
  exact fun hpow ↦ hr_ne
    ((pow_left_inj₀ hr_pos.le zero_le_one (NeZero.ne p)).mp (hpow.trans (one_pow p).symm))

end PeriodicOperator

section UnrestrictedSequence

section CommRingSeq

variable {F : Type*} [CommRing F]

/-- Three-point advection-diffusion difference operator on two-sided sequences `v : ℤ → F`. -/
@[expose] def seqAdvDiffOp (kPlus kMinus : F) (v : ℤ → F) (n : ℤ) : F :=
  kMinus * v (n + 1) - (kPlus + kMinus) * v n + kPlus * v (n - 1)

/-- Definitional expansion of `seqAdvDiffOp`. -/
theorem seqAdvDiffOp_def (kPlus kMinus : F) (v : ℤ → F) (n : ℤ) :
    seqAdvDiffOp kPlus kMinus v n =
      kMinus * v (n + 1) - (kPlus + kMinus) * v n + kPlus * v (n - 1) := rfl

/-- `seqAdvDiffOp` annihilates constant sequences. -/
@[simp]
theorem seqAdvDiffOp_const (kPlus kMinus c : F) (n : ℤ) :
    seqAdvDiffOp kPlus kMinus (fun _ ↦ c) n = 0 := by simp only [seqAdvDiffOp_def]; ring

/-- `seqAdvDiffOp` is additive in the sequence argument. -/
@[simp, grind =]
theorem seqAdvDiffOp_add (kPlus kMinus : F) (u v : ℤ → F) (n : ℤ) : seqAdvDiffOp kPlus kMinus
    (u + v) n = seqAdvDiffOp kPlus kMinus u n + seqAdvDiffOp kPlus kMinus v n := by
  simp only [seqAdvDiffOp_def, Pi.add_apply]; ring

/-- `seqAdvDiffOp` preserves differences in the sequence argument. -/
@[simp, grind =]
theorem seqAdvDiffOp_sub (kPlus kMinus : F) (u v : ℤ → F) (n : ℤ) : seqAdvDiffOp kPlus kMinus
    (u - v) n = seqAdvDiffOp kPlus kMinus u n - seqAdvDiffOp kPlus kMinus v n := by
  simp only [seqAdvDiffOp_def, Pi.sub_apply]; ring

/-- `seqAdvDiffOp` commutes with negation in the sequence argument. -/
@[simp, grind =]
theorem seqAdvDiffOp_neg (kPlus kMinus : F) (v : ℤ → F) (n : ℤ) :
    seqAdvDiffOp kPlus kMinus (-v) n = -seqAdvDiffOp kPlus kMinus v n := by
  simp only [seqAdvDiffOp_def, Pi.neg_apply]; ring

/-- `seqAdvDiffOp` is homogeneous in the sequence argument. -/
@[simp, grind =]
theorem seqAdvDiffOp_smul (kPlus kMinus c : F) (v : ℤ → F) (n : ℤ) :
    seqAdvDiffOp kPlus kMinus (c • v) n = c * seqAdvDiffOp kPlus kMinus v n := by
  simp only [seqAdvDiffOp_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Formal adjoint three-point difference operator on two-sided sequences `y : ℤ → F`. -/
@[expose] def seqAdvDiffAdjoint (kPlus kMinus : F) (y : ℤ → F) (n : ℤ) : F :=
  kPlus * y (n + 1) - (kPlus + kMinus) * y n + kMinus * y (n - 1)

/-- Definitional expansion of `seqAdvDiffAdjoint`. -/
theorem seqAdvDiffAdjoint_def (kPlus kMinus : F) (y : ℤ → F) (n : ℤ) :
    seqAdvDiffAdjoint kPlus kMinus y n =
      kPlus * y (n + 1) - (kPlus + kMinus) * y n + kMinus * y (n - 1) := rfl

/-- `seqAdvDiffAdjoint kPlus kMinus` coincides with `seqAdvDiffOp kMinus kPlus`. -/
theorem seqAdvDiffAdjoint_eq_seqAdvDiffOp (kPlus kMinus : F) (y : ℤ → F) (n : ℤ) :
    seqAdvDiffAdjoint kPlus kMinus y n = seqAdvDiffOp kMinus kPlus y n := by
  simp only [seqAdvDiffAdjoint_def, seqAdvDiffOp_def, add_comm]

/-- `seqAdvDiffAdjoint` annihilates constant sequences. -/
@[simp]
theorem seqAdvDiffAdjoint_const (kPlus kMinus c : F) (n : ℤ) : seqAdvDiffAdjoint kPlus kMinus
    (fun _ ↦ c) n = 0 := by rw [seqAdvDiffAdjoint_eq_seqAdvDiffOp, seqAdvDiffOp_const]

/-- `seqAdvDiffAdjoint` is additive in the sequence argument. -/
@[simp, grind =]
theorem seqAdvDiffAdjoint_add (kPlus kMinus : F) (u v : ℤ → F) (n : ℤ) : seqAdvDiffAdjoint kPlus
    kMinus (u + v) n = seqAdvDiffAdjoint kPlus kMinus u n + seqAdvDiffAdjoint kPlus kMinus v n := by
  simp only [seqAdvDiffAdjoint_eq_seqAdvDiffOp, seqAdvDiffOp_add]

/-- `seqAdvDiffAdjoint` preserves differences in the sequence argument. -/
@[simp, grind =]
theorem seqAdvDiffAdjoint_sub (kPlus kMinus : F) (u v : ℤ → F) (n : ℤ) : seqAdvDiffAdjoint kPlus
    kMinus (u - v) n = seqAdvDiffAdjoint kPlus kMinus u n - seqAdvDiffAdjoint kPlus kMinus v n := by
  simp only [seqAdvDiffAdjoint_eq_seqAdvDiffOp, seqAdvDiffOp_sub]

/-- `seqAdvDiffAdjoint` commutes with negation in the sequence argument. -/
@[simp, grind =]
theorem seqAdvDiffAdjoint_neg (kPlus kMinus : F) (v : ℤ → F) (n : ℤ) : seqAdvDiffAdjoint kPlus
    kMinus (-v) n = -seqAdvDiffAdjoint kPlus kMinus v n := by
  simp only [seqAdvDiffAdjoint_eq_seqAdvDiffOp, seqAdvDiffOp_neg]

/-- `seqAdvDiffAdjoint` is homogeneous in the sequence argument. -/
@[simp, grind =]
theorem seqAdvDiffAdjoint_smul (kPlus kMinus c : F) (v : ℤ → F) (n : ℤ) : seqAdvDiffAdjoint
    kPlus kMinus (c • v) n = c * seqAdvDiffAdjoint kPlus kMinus v n := by
  simp only [seqAdvDiffAdjoint_eq_seqAdvDiffOp, seqAdvDiffOp_smul]

end CommRingSeq

section FieldSeq

variable {F : Type*} [Field F]

/-- Characterization of the kernel of `seqAdvDiffOp kPlus kMinus` on `ℤ → F` when `kPlus ≠ 0`,
`kMinus ≠ 0`, and `kPlus ≠ kMinus`: every solution has the form `A + B * (kPlus / kMinus) ^ n`.
Both `kPlus ≠ 0` and `kMinus ≠ 0` are necessary on `ℤ` because `(0 : F) ^ (0 : ℤ) = 1`. -/
theorem seqAdvDiffOp_eq_zero_iff_zpow {kPlus kMinus : F} (hkPlus : kPlus ≠ 0)
    (hkMinus : kMinus ≠ 0) (hne : kPlus ≠ kMinus) (v : ℤ → F) :
    (∀ n : ℤ, seqAdvDiffOp kPlus kMinus v n = 0) ↔
      ∃ A B : F, ∀ n : ℤ, v n = A + B * (kPlus / kMinus) ^ n := by
  let r : F := kPlus / kMinus
  have hr0 : r ≠ 0 := div_ne_zero hkPlus hkMinus
  have hr1 : r ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hkMinus).mp h)
  refine ⟨fun hv ↦ ?_, ?_⟩
  · let d : ℤ → F := fun n ↦ v (n + 1) - v n
    have hd_step : ∀ n : ℤ, d (n + 1) = r * d n := by
      intro n; have hn := hv (n + 1); rw [seqAdvDiffOp_def, add_sub_cancel_right] at hn
      have hmul : kMinus * d (n + 1) = kPlus * d n := by dsimp [d]; linear_combination hn
      calc
        d (n + 1) = (kMinus * d (n + 1)) / kMinus := (mul_div_cancel_left₀ _ hkMinus).symm
        _ = (kPlus * d n) / kMinus := by rw [hmul]
        _ = r * d n := by simp [r, div_mul_eq_mul_div]
    have hd_pred : ∀ n : ℤ, d (n - 1) = r⁻¹ * d n := by
      intro n; have hs := hd_step (n - 1); rw [sub_add_cancel] at hs
      rw [hs, inv_mul_cancel_left₀ hr0]
    have hd_zpow : ∀ n : ℤ, d n = r ^ n * d 0 := by
      intro n; refine Int.induction_on n (by simp) (fun i ih ↦ ?_) (fun i ih ↦ ?_)
      · rw [hd_step, ih, zpow_add_one₀ hr0]; ring
      · rw [hd_pred, ih, zpow_sub_one₀ hr0]; ring
    let B : F := d 0 / (r - 1)
    let A : F := v 0 - B
    refine ⟨A, B, fun n ↦ ?_⟩
    have hstep_w : ∀ m : ℤ, (A + B * r ^ (m + 1)) - (A + B * r ^ m) = d m := by
      intro m; rw [zpow_add_one₀ hr0, hd_zpow m]
      have hB : B * (r - 1) = d 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hr1)
      calc
        (A + B * (r ^ m * r)) - (A + B * r ^ m) = B * (r - 1) * r ^ m := by ring
        _ = r ^ m * d 0 := by rw [hB, mul_comm]
    refine Int.induction_on n (by simp [A]) (fun i ih ↦ ?_) (fun i ih ↦ ?_)
    · have hsw := hstep_w (i : ℤ)
      have hvi : v ((i : ℤ) + 1) = v (i : ℤ) + d (i : ℤ) := by dsimp [d]; ring
      rw [hvi, ih]; linear_combination -hsw
    · have hsw := hstep_w (-(i : ℤ) - 1); rw [sub_add_cancel] at hsw
      have hvi : v (-(i : ℤ) - 1) = v (-(i : ℤ)) - d (-(i : ℤ) - 1) := by
        dsimp [d]; rw [sub_add_cancel]; ring
      rw [hvi, ih]; linear_combination hsw
  · rintro ⟨A, B, hv⟩ n
    rw [seqAdvDiffOp_def, hv (n + 1), hv n, hv (n - 1), zpow_add_one₀ hr0, zpow_sub_one₀ hr0]
    have hkr1 : kMinus * r = kPlus := mul_div_cancel₀ _ hkMinus
    have hkr2 : kPlus * r⁻¹ = kMinus := by dsimp [r]; rw [inv_div, mul_div_cancel₀ _ hkPlus]
    calc
      kMinus * (A + B * (r ^ n * r)) - (kPlus + kMinus) * (A + B * r ^ n) +
          kPlus * (A + B * (r ^ n * r⁻¹))
          = (kMinus * r) * B * r ^ n + (kPlus * r⁻¹) * B * r ^ n -
              (kPlus + kMinus) * B * r ^ n := by ring
      _ = 0 := by rw [hkr1, hkr2]; ring

/-- Characterization of the kernel of `seqAdvDiffAdjoint kPlus kMinus` on `ℤ → F` when `kPlus ≠ 0`,
`kMinus ≠ 0`, and `kPlus ≠ kMinus`. -/
theorem seqAdvDiffAdjoint_eq_zero_iff_zpow {kPlus kMinus : F} (hkPlus : kPlus ≠ 0)
    (hkMinus : kMinus ≠ 0) (hne : kPlus ≠ kMinus) (y : ℤ → F) :
    (∀ n : ℤ, seqAdvDiffAdjoint kPlus kMinus y n = 0) ↔
      ∃ A B : F, ∀ n : ℤ, y n = A + B * (kMinus / kPlus) ^ n := by
  simp_rw [seqAdvDiffAdjoint_eq_seqAdvDiffOp]
  exact seqAdvDiffOp_eq_zero_iff_zpow hkMinus hkPlus hne.symm y

/-- Non-vanishing of `seqAdvDiffAdjoint kPlus kMinus` on the primal geometric sequence
`m ↦ (kPlus / kMinus) ^ m` when `kPlus ≠ 0`, `kMinus ≠ 0`, `kPlus ≠ kMinus`, and
`kPlus + kMinus ≠ 0`. -/
theorem seqAdvDiffAdjoint_zpow_ne_zero {kPlus kMinus : F} (hkPlus : kPlus ≠ 0)
    (hkMinus : kMinus ≠ 0) (hne : kPlus ≠ kMinus) (hsum : kPlus + kMinus ≠ 0) (n : ℤ) :
    seqAdvDiffAdjoint kPlus kMinus (fun m : ℤ ↦ (kPlus / kMinus) ^ m) n ≠ 0 := by
  let r : F := kPlus / kMinus
  have hr0 : r ≠ 0 := div_ne_zero hkPlus hkMinus
  rw [seqAdvDiffAdjoint_def, zpow_add_one₀ hr0, zpow_sub_one₀ hr0]
  have hfac :
      kPlus * (r ^ n * r) - (kPlus + kMinus) * r ^ n + kMinus * (r ^ n * r⁻¹) =
        r ^ n * ((kPlus - kMinus) ^ 2 * (kPlus + kMinus) / (kPlus * kMinus)) := by
    dsimp [r]; field_simp; ring
  rw [hfac]
  exact mul_ne_zero (zpow_ne_zero n hr0)
    (div_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hsum)
      (mul_ne_zero hkPlus hkMinus))

/-- Characterization of the equal-rate kernel `seqAdvDiffOp k k v = 0` on `ℤ → F` for `k ≠ 0`
via affine sequences `n ↦ A + B * (n : F)`. -/
theorem seqAdvDiffOp_same_eq_zero_iff_affine {k : F} (hk : k ≠ 0) (v : ℤ → F) :
    (∀ n : ℤ, seqAdvDiffOp k k v n = 0) ↔
      ∃ A B : F, ∀ n : ℤ, v n = A + B * (n : F) := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · let d : ℤ → F := fun n ↦ v (n + 1) - v n
    have hd_const : ∀ n : ℤ, d (n + 1) = d n := by
      intro n; have hn := hv (n + 1); rw [seqAdvDiffOp_def, add_sub_cancel_right] at hn
      have hmul : k * (d (n + 1) - d n) = 0 := by dsimp [d]; linear_combination hn
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk)
    have hd_pred : ∀ n : ℤ, d (n - 1) = d n :=
      fun n ↦ (by have hs := hd_const (n - 1); rw [sub_add_cancel] at hs; exact hs.symm)
    have hd_all : ∀ n : ℤ, d n = d 0 := by
      intro n; refine Int.induction_on n rfl (fun i ih ↦ ?_) (fun i ih ↦ ?_)
      · rw [hd_const, ih]
      · rw [hd_pred, ih]
    refine ⟨v 0, d 0, fun n ↦ ?_⟩
    refine Int.induction_on n (by simp) (fun i ih ↦ ?_) (fun i ih ↦ ?_)
    · have hvi : v ((i : ℤ) + 1) = v (i : ℤ) + d (i : ℤ) := by dsimp [d]; ring
      rw [hvi, ih, hd_all (i : ℤ)]; push_cast; ring
    · have hvi : v (-(i : ℤ) - 1) = v (-(i : ℤ)) - d (-(i : ℤ) - 1) := by
        dsimp [d]; rw [sub_add_cancel]; ring
      rw [hvi, ih, hd_all (-(i : ℤ) - 1)]; push_cast; ring
  · rintro ⟨A, B, hv⟩ n
    rw [seqAdvDiffOp_def, hv (n + 1), hv n, hv (n - 1)]; push_cast; ring

/-- Degenerate left-rate kernel characterization (`kPlus = 0`, `kMinus ≠ 0`): every two-sided
solution of `seqAdvDiffOp 0 kMinus v = 0` is constant. -/
theorem seqAdvDiffOp_zero_left_eq_zero_iff {kMinus : F} (hkMinus : kMinus ≠ 0) (v : ℤ → F) :
    (∀ n : ℤ, seqAdvDiffOp 0 kMinus v n = 0) ↔ ∃ A : F, ∀ n : ℤ, v n = A := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hstep : ∀ n : ℤ, v (n + 1) = v n := by
      intro n; have hn := hv n
      rw [seqAdvDiffOp_def, zero_add, zero_mul, add_zero, ← mul_sub] at hn
      exact sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left hkMinus)
    have hpred : ∀ n : ℤ, v (n - 1) = v n :=
      fun n ↦ (by have hs := hstep (n - 1); rw [sub_add_cancel] at hs; exact hs.symm)
    refine ⟨v 0, fun n ↦ ?_⟩
    refine Int.induction_on n rfl (fun i ih ↦ ?_) (fun i ih ↦ ?_)
    · rw [hstep, ih]
    · rw [hpred, ih]
  · rintro ⟨A, hv⟩ n; rw [seqAdvDiffOp_def, hv (n + 1), hv n, hv (n - 1)]; ring

/-- Degenerate right-rate adjoint kernel characterization (`kMinus = 0`, `kPlus ≠ 0`): every
two-sided solution of `seqAdvDiffAdjoint kPlus 0 y = 0` is constant. -/
theorem seqAdvDiffAdjoint_zero_right_eq_zero_iff {kPlus : F} (hkPlus : kPlus ≠ 0) (y : ℤ → F) :
    (∀ n : ℤ, seqAdvDiffAdjoint kPlus 0 y n = 0) ↔ ∃ A : F, ∀ n : ℤ, y n = A := by
  simp_rw [seqAdvDiffAdjoint_eq_seqAdvDiffOp]
  exact seqAdvDiffOp_zero_left_eq_zero_iff hkPlus y

end FieldSeq

/-- Counterexample showing that `kPlus ≠ 0` is essential in `seqAdvDiffOp_eq_zero_iff_zpow`
over `ℤ`: for `kPlus = 0` and `kMinus = 1`, `v n = (0 / 1 : ℝ) ^ n` is not in the kernel of
`seqAdvDiffOp 0 1` because `(0 : ℝ) ^ (0 : ℤ) = 1`. -/
theorem exists_zpow_seqAdvDiffOp_zero_left_ne_zero :
    ∃ v : ℤ → ℝ, (∃ A B : ℝ, ∀ n : ℤ, v n = A + B * ((0 : ℝ) / 1) ^ n) ∧
      ¬ (∀ n : ℤ, seqAdvDiffOp (0 : ℝ) 1 v n = 0) := by
  refine ⟨fun n : ℤ ↦ ((0 : ℝ) / 1) ^ n, ⟨0, 1, fun n ↦ by simp⟩, fun h ↦ ?_⟩
  have h0 := h 0; simp [seqAdvDiffOp_def] at h0

/-- Counterexample showing that `kMinus ≠ 0` is essential in `seqAdvDiffAdjoint_eq_zero_iff_zpow`
over `ℤ`. -/
theorem exists_zpow_seqAdvDiffAdjoint_zero_right_ne_zero :
    ∃ y : ℤ → ℝ, (∃ A B : ℝ, ∀ n : ℤ, y n = A + B * ((0 : ℝ) / 1) ^ n) ∧
      ¬ (∀ n : ℤ, seqAdvDiffAdjoint (1 : ℝ) 0 y n = 0) := by
  simpa [seqAdvDiffAdjoint_eq_seqAdvDiffOp] using exists_zpow_seqAdvDiffOp_zero_left_ne_zero

/-- Counterexample showing that `kPlus + kMinus ≠ 0` is essential in
`seqAdvDiffAdjoint_zpow_ne_zero`: for `kPlus = 1` and `kMinus = -1`, the primal geometric mode
`m ↦ (1 / (-1) : ℝ) ^ m` is annihilated by `seqAdvDiffAdjoint 1 (-1)`. -/
theorem seqAdvDiffAdjoint_zpow_eq_zero_of_add_eq_zero :
    seqAdvDiffAdjoint (1 : ℝ) (-1) (fun m : ℤ ↦ ((1 : ℝ) / (-1)) ^ m) 0 = 0 := by
  norm_num [seqAdvDiffAdjoint_def]

/-- Liouville-type boundedness elimination for distinct positive rates over `ℝ`: every bounded
two-sided solution of `seqAdvDiffOp kPlus kMinus v = 0` is constant. -/
theorem eq_const_of_seqAdvDiffOp_eq_zero_of_bdd {kPlus kMinus : ℝ} (hkPlus : 0 < kPlus)
    (hkMinus : 0 < kMinus) (hne : kPlus ≠ kMinus) {v : ℤ → ℝ}
    (hv : ∀ n : ℤ, seqAdvDiffOp kPlus kMinus v n = 0) (hbdd : ∃ M : ℝ, ∀ n : ℤ, |v n| ≤ M) :
    ∃ A : ℝ, ∀ n : ℤ, v n = A := by
  obtain ⟨A, B, hv_eq⟩ := (seqAdvDiffOp_eq_zero_iff_zpow hkPlus.ne' hkMinus.ne' hne v).mp hv
  obtain ⟨M, hM⟩ := hbdd
  let r : ℝ := kPlus / kMinus
  have hr_pos : 0 < r := div_pos hkPlus hkMinus
  have hr_ne : r ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hkMinus.ne').mp h)
  have hB_bound : ∀ n : ℤ, |B| * r ^ n ≤ M + |A| := by
    intro n
    calc
      |B| * r ^ n = |B| * |r ^ n| := by rw [abs_of_pos (zpow_pos hr_pos n)]
      _ = |B * r ^ n| := (abs_mul B (r ^ n)).symm
      _ = |v n - A| := by rw [hv_eq n, add_sub_cancel_left]
      _ ≤ |v n| + |A| := abs_sub (v n) A
      _ ≤ M + |A| := by gcongr; exact hM n
  have hB : B = 0 := by
    by_contra hB0
    have hB_pos : 0 < |B| := abs_pos.mpr hB0
    rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
    · have htend := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hr_pos).mpr hr_lt)
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp htend) ((M + |A|) / |B| + 1)
      have hle := hB_bound (-(m : ℤ)); rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
      have hlt : M + |A| < |B| * (r⁻¹) ^ m :=
        (div_lt_iff₀' hB_pos).mp (lt_of_lt_of_le (lt_add_one _) (hm m le_rfl))
      linarith
    · have htend := tendsto_pow_atTop_atTop_of_one_lt hr_gt
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp htend) ((M + |A|) / |B| + 1)
      have hle := hB_bound (m : ℤ); rw [zpow_natCast] at hle
      have hlt : M + |A| < |B| * r ^ m :=
        (div_lt_iff₀' hB_pos).mp (lt_of_lt_of_le (lt_add_one _) (hm m le_rfl))
      linarith
  exact ⟨A, fun n ↦ by rw [hv_eq n, hB, zero_mul, add_zero]⟩

/-- Liouville-type boundedness elimination for equal nonzero rates over `ℝ`: every bounded
two-sided solution of `seqAdvDiffOp k k v = 0` is constant. -/
theorem eq_const_of_seqAdvDiffOp_same_eq_zero_of_bdd {k : ℝ} (hk : k ≠ 0) {v : ℤ → ℝ}
    (hv : ∀ n : ℤ, seqAdvDiffOp k k v n = 0) (hbdd : ∃ M : ℝ, ∀ n : ℤ, |v n| ≤ M) :
    ∃ A : ℝ, ∀ n : ℤ, v n = A := by
  obtain ⟨A, B, hv_eq⟩ := (seqAdvDiffOp_same_eq_zero_iff_affine hk v).mp hv
  obtain ⟨M, hM⟩ := hbdd
  have hB : B = 0 := by
    by_contra hB0
    have hB_pos : 0 < |B| := abs_pos.mpr hB0
    obtain ⟨m, hm⟩ := exists_nat_gt ((M + |A|) / |B|)
    have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
    have hle : |B| * (m : ℝ) ≤ M + |A| := by
      calc
        |B| * (m : ℝ) = |B| * |(m : ℝ)| := by rw [hm_abs]
        _ = |B * ((m : ℤ) : ℝ)| := by rw [← abs_mul]; norm_cast
        _ = |v m - A| := by rw [hv_eq m, add_sub_cancel_left]
        _ ≤ |v m| + |A| := abs_sub (v m) A
        _ ≤ M + |A| := by gcongr; exact hM m
    have hlt : M + |A| < |B| * (m : ℝ) := (div_lt_iff₀' hB_pos).mp hm
    linarith
  exact ⟨A, fun n ↦ by rw [hv_eq n, hB, zero_mul, add_zero]⟩

end UnrestrictedSequence

section Witnesses

/-- Nontrivial benchmark witness on `EuclideanSpace ℝ (Fin 3)` with `kPlus = 1` and `kMinus = 2`:
constant forcing `1` is outside `LinearMap.range`, while mean-zero forcing lies in the range. -/
theorem periodicAdvDiffOp_witness_real :
    periodicConst ℝ 3 (1 : ℝ) ∉ LinearMap.range (periodicAdvDiffOp (p := 3) (1 : ℝ) 2 :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
      WithLp.toLp 2 ![(-1 : ℝ), 1, 0] ∈ LinearMap.range (periodicAdvDiffOp (p := 3) (1 : ℝ) 2 :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  ⟨by rw [periodicConst_mem_range_periodicAdvDiffOp_real_iff 3 one_pos two_pos (by norm_num) 1]
      exact one_ne_zero,
    by rw [mem_range_periodicAdvDiffOp_iff_sum_eq_zero one_ne_zero two_ne_zero (by norm_num)]
       simp [Fin.sum_univ_three]⟩

/-- Nontrivial benchmark witness on `ℤ → ℝ`: for `kPlus = 1` and `kMinus = 2`,
`n ↦ 3 + 5 * (1 / 2 : ℝ) ^ n` lies in the kernel of `seqAdvDiffOp 1 2`, while
`m ↦ (1 / 2 : ℝ) ^ m` is not annihilated by `seqAdvDiffAdjoint 1 2`. -/
theorem seqAdvDiffOp_witness_real :
    (∀ n : ℤ, seqAdvDiffOp (1 : ℝ) 2 (fun m : ℤ ↦ 3 + 5 * ((1 : ℝ) / 2) ^ m) n = 0) ∧
      seqAdvDiffAdjoint (1 : ℝ) 2 (fun m : ℤ ↦ ((1 : ℝ) / 2) ^ m) 0 ≠ 0 :=
  ⟨(seqAdvDiffOp_eq_zero_iff_zpow one_ne_zero two_ne_zero (by norm_num) _).mpr ⟨3, 5, fun _ ↦ rfl⟩,
    seqAdvDiffAdjoint_zpow_ne_zero one_ne_zero two_ne_zero (by norm_num) (by norm_num) 0⟩

end Witnesses

end NumericalAnalysis
