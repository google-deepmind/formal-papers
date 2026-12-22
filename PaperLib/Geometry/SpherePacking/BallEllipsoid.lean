module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.Geometry.Convex.Plank.TarskiBang
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Ball's Ellipsoids, Primitive Vectors, and Exact Sphere-Packing Integrals

Primitive integer vectors, Keith Ball's Bang-lemma ellipsoids, Möbius inversion for Ball's
directional half-sums, and exact evaluation of the unit-ball integral in dimension `n ≥ 2`.

## Main declarations

- **Primitive integer vectors and Bang ellipsoids**: `EuclideanGeometry.IsPrimitiveIntVec`,
  `EuclideanGeometry.exists_primitive_smul_eq`, `EuclideanGeometry.intToEuclid`,
  `EuclideanGeometry.ballEllipsoid`, `EuclideanGeometry.ellipsoidTransform`,
  `EuclideanGeometry.ellipsoidTransform_norm_sq`, `EuclideanGeometry.det_ellipsoidTransform`,
  `EuclideanGeometry.volume_ballEllipsoid`, `EuclideanGeometry.nonzeroLatticeBall`,
  `EuclideanGeometry.primitiveLatticeBall`,
  `EuclideanGeometry.exists_admissible_primitive_ballEllipsoid`.
- **Möbius inversion and exact ball integral**: `EuclideanGeometry.ballHalfSumWeight`,
  `EuclideanGeometry.ballAllSum`, `EuclideanGeometry.ballPrimSum`,
  `EuclideanGeometry.ballAllSum_eq_sum_ballPrimSum`,
  `EuclideanGeometry.ballPrimSum_eq_sum_moebius_ballAllSum`,
  `EuclideanGeometry.ballIntegrand`, `EuclideanGeometry.setIntegral_ballIntegrand_unitBall`.
- **Nontriviality witnesses**: `EuclideanGeometry.isPrimitiveIntVec_stdBasis`,
  `EuclideanGeometry.not_isPrimitiveIntVec_two_smul`.

## References

* William Verreault, *Plank theorems and their applications: a survey*, arXiv:2203.05540 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Filter MeasureTheory Metric Set
open scoped ArithmeticFunction.Moebius BigOperators ENNReal Interval
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Primitive integer vectors and Bang ellipsoids -/

section PrimitiveAndEllipsoid

/-- An integer vector `z : Fin n → ℤ` is primitive if the greatest common divisor of the
absolute values of its coordinates is `1`. -/
def IsPrimitiveIntVec {n : ℕ} (z : Fin n → ℤ) : Prop :=
  Finset.univ.gcd (fun i ↦ (z i).natAbs) = 1

/-- Definitional unfolding of `IsPrimitiveIntVec`. -/
theorem isPrimitiveIntVec_def {n : ℕ} (z : Fin n → ℤ) :
    IsPrimitiveIntVec z = (Finset.univ.gcd (fun i ↦ (z i).natAbs) = 1) := rfl

/-- Characterization of `IsPrimitiveIntVec`. -/
@[simp, grind =]
theorem isPrimitiveIntVec_iff {n : ℕ} {z : Fin n → ℤ} :
    IsPrimitiveIntVec z ↔ Finset.univ.gcd (fun i ↦ (z i).natAbs) = 1 := Iff.rfl

/-- Negation preserves primitivity of integer vectors. -/
theorem isPrimitiveIntVec_neg {n : ℕ} (z : Fin n → ℤ) :
    IsPrimitiveIntVec (-z) ↔ IsPrimitiveIntVec z := by simp [isPrimitiveIntVec_iff]

/-- Every primitive integer vector is nonzero. -/
theorem IsPrimitiveIntVec.ne_zero {n : ℕ} {z : Fin n → ℤ} (hz : IsPrimitiveIntVec z) :
    z ≠ 0 := by
  rintro rfl
  have h0 : (Finset.univ.gcd fun i : Fin n ↦ ((0 : Fin n → ℤ) i).natAbs) = 0 :=
    Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
  rw [isPrimitiveIntVec_iff, h0] at hz; exact absurd hz (by norm_num)

/-- Canonical basis vector witness: `Pi.single i 1` is primitive for `n ≥ 1`. -/
theorem isPrimitiveIntVec_stdBasis {n : ℕ} (i : Fin n) :
    IsPrimitiveIntVec (Pi.single i (1 : ℤ) : Fin n → ℤ) := by
  rw [isPrimitiveIntVec_iff]; apply Nat.dvd_one.mp
  calc Finset.univ.gcd (fun j ↦ ((Pi.single i (1 : ℤ) : Fin n → ℤ) j).natAbs)
      ∣ ((Pi.single i (1 : ℤ) : Fin n → ℤ) i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
    _ = 1 := by simp

/-- Doubling a vector breaks primitivity (`2 • z` is never primitive). -/
theorem not_isPrimitiveIntVec_two_smul {n : ℕ} (z : Fin n → ℤ) :
    ¬ IsPrimitiveIntVec ((2 : ℤ) • z) := by
  rw [isPrimitiveIntVec_iff]
  have hdvd : 2 ∣ Finset.univ.gcd (fun i ↦ (((2 : ℤ) • z) i).natAbs) :=
    Finset.dvd_gcd fun i _ ↦ by simp [Int.natAbs_mul]
  intro h; rw [h] at hdvd; omega

/-- Every nonzero integer vector `z : Fin n → ℤ` factors uniquely as `(k : ℤ) • z₀` with
`0 < k` and `IsPrimitiveIntVec z₀`. -/
theorem exists_primitive_smul_eq {n : ℕ} {z : Fin n → ℤ} (hz : z ≠ 0) :
    ∃ (k : ℕ) (z₀ : Fin n → ℤ),
      0 < k ∧ IsPrimitiveIntVec z₀ ∧ (k : ℤ) • z₀ = z := by
  let g : ℕ := Finset.univ.gcd (fun i ↦ (z i).natAbs)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦
    hi₀ (Int.natAbs_eq_zero.mp (Finset.gcd_eq_zero_iff.mp h0 i₀ (Finset.mem_univ i₀)))
  let z₀ : Fin n → ℤ := fun i ↦ z i / (g : ℤ)
  have hz₀_mul : ∀ i, (g : ℤ) * z₀ i = z i := fun i ↦
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  have hz₀_natAbs : ∀ i, (z₀ i).natAbs = (z i).natAbs / g := fun i ↦ by
    have h := congrArg Int.natAbs (hz₀_mul i)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact (Nat.div_eq_of_eq_mul_right hg_pos h.symm).symm
  refine ⟨g, z₀, hg_pos, ?_, funext hz₀_mul⟩
  rw [isPrimitiveIntVec_iff]; simpa [hz₀_natAbs] using
    Finset.gcd_div_eq_one (Finset.mem_univ i₀) (Int.natAbs_ne_zero.mpr hi₀)

/-- Uniqueness of primitive factorization for nonzero integer vectors. -/
theorem primitive_smul_eq_inj {n : ℕ} {k₁ k₂ : ℕ} {z₁ z₂ : Fin n → ℤ}
    (hk₁ : 0 < k₁) (hz₁ : IsPrimitiveIntVec z₁) (hz₂ : IsPrimitiveIntVec z₂)
    (heq : (k₁ : ℤ) • z₁ = (k₂ : ℤ) • z₂) : k₁ = k₂ ∧ z₁ = z₂ := by
  have hgcd (k : ℕ) (w : Fin n → ℤ) (hw : IsPrimitiveIntVec w) :
      Finset.univ.gcd (fun i ↦ (((k : ℤ) • w) i).natAbs) = k := by
    simp_rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    rw [Finset.gcd_mul_left, isPrimitiveIntVec_iff.mp hw, normalize_eq, mul_one]
  have hk : k₁ = k₂ := by rw [← hgcd k₁ z₁ hz₁, ← hgcd k₂ z₂ hz₂, heq]
  subst hk; refine ⟨rfl, funext fun i ↦ ?_⟩
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk₁.ne') (by simpa using congrFun heq i)

/-- Canonical embedding of `z : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
def intToEuclid {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

/-- Definitional unfolding of `intToEuclid`. -/
theorem intToEuclid_def {n : ℕ} (z : Fin n → ℤ) :
    intToEuclid z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := rfl

/-- Coordinate evaluation of `intToEuclid`. -/
@[simp, grind =]
theorem intToEuclid_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intToEuclid z i = (z i : ℝ) := rfl

/-- Zero commutes with `intToEuclid`. -/
@[simp] theorem intToEuclid_zero {n : ℕ} : intToEuclid (0 : Fin n → ℤ) = 0 := by ext i; simp

/-- Negation commutes with `intToEuclid`. -/
@[simp] theorem intToEuclid_neg {n : ℕ} (z : Fin n → ℤ) :
    intToEuclid (-z) = -intToEuclid z := by ext i; simp

/-- Integer scalar multiplication commutes with `intToEuclid`. -/
theorem intToEuclid_smul_int {n : ℕ} (k : ℤ) (z : Fin n → ℤ) :
    intToEuclid (k • z) = (k : ℝ) • intToEuclid z := by ext i; simp

/-- `intToEuclid z = 0` iff `z = 0`. -/
@[simp] theorem intToEuclid_eq_zero_iff {n : ℕ} {z : Fin n → ℤ} :
    intToEuclid z = 0 ↔ z = 0 :=
  ⟨fun h ↦ funext fun i ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h,
    fun h ↦ by subst h; simp⟩

/-- Every nonzero integer vector has Euclidean norm at least `1`. -/
theorem one_le_norm_intToEuclid {n : ℕ} {z : Fin n → ℤ} (hz : z ≠ 0) :
    1 ≤ ‖intToEuclid z‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have h1 : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intToEuclid z) i)

/-- Ball's ellipsoid `{x ∈ ℝⁿ | ⟪u, x⟫² + ‖x‖² ≤ R²}`. -/
def ballEllipsoid {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪u, x⟫ ^ 2 + ‖x‖ ^ 2 ≤ R ^ 2}

/-- Definitional unfolding of `ballEllipsoid`. -/
theorem ballEllipsoid_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ballEllipsoid u R = {x | ⟪u, x⟫ ^ 2 + ‖x‖ ^ 2 ≤ R ^ 2} := rfl

/-- Membership characterization for `ballEllipsoid`. -/
@[simp, grind =] theorem mem_ballEllipsoid_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ballEllipsoid u R ↔ ⟪u, x⟫ ^ 2 + ‖x‖ ^ 2 ≤ R ^ 2 := Iff.rfl

/-- At `u = 0` and `0 ≤ R`, `ballEllipsoid 0 R` equals `Metric.closedBall 0 R`. -/
@[simp] theorem ballEllipsoid_zero_eq_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ballEllipsoid (0 : EuclideanSpace ℝ (Fin n)) R = Metric.closedBall 0 R := by
  ext x; simp only [mem_ballEllipsoid_iff, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun h ↦ le_of_sq_le_sq h hR, fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2⟩

/-- Linear map `T_u` sending `ballEllipsoid u R` to `closedBall 0 R` by stretching along
`u` by `√(1 + ‖u‖²)`. -/
noncomputable def ellipsoidTransform {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  if u = 0 then LinearMap.id
  else let e₀ : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    LinearMap.id + ((√(1 + ‖u‖ ^ 2) - 1) •
      (InnerProductSpace.toDual ℝ _ e₀).toLinearMap).smulRight e₀

/-- Squared norm identity `‖ellipsoidTransform u x‖² = ⟪u, x⟫² + ‖x‖²`. -/
theorem ellipsoidTransform_norm_sq {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) :
    ‖ellipsoidTransform u x‖ ^ 2 = ⟪u, x⟫ ^ 2 + ‖x‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [ellipsoidTransform, hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let α : ℝ := √(1 + ‖u‖ ^ 2)
    let e₀ : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hT : ellipsoidTransform u x = x + ((α - 1) * ⟪e₀, x⟫) • e₀ := by
      simp only [ellipsoidTransform, hu, ite_false, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]; rfl
    have hu_eq : ⟪u, x⟫ = ‖u‖ * ⟪e₀, x⟫ := by
      dsimp only [e₀]
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
    have hα_sq : α ^ 2 - 1 = ‖u‖ ^ 2 := by
      dsimp only [α]; rw [Real.sq_sqrt (by positivity)]; ring
    have hux : ⟪u, x⟫ ^ 2 = (α ^ 2 - 1) * ⟪e₀, x⟫ ^ 2 := by rw [hu_eq, mul_pow, hα_sq]
    rw [hT, norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm e₀ x, hux]; ring

/-- Determinant of `ellipsoidTransform u` equals `√(1 + ‖u‖²)`. -/
theorem det_ellipsoidTransform {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (ellipsoidTransform u) = √(1 + ‖u‖ ^ 2) := by
  by_cases hu : u = 0
  · simp [ellipsoidTransform, hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let α : ℝ := √(1 + ‖u‖ ^ 2)
    let e₀ : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_orth : Orthonormal ℝ (fun x : ({e₀} : Set (EuclideanSpace ℝ (Fin n))) ↦
        (x : EuclideanSpace ℝ (Fin n))) := by
      rw [orthonormal_iff_ite]; rintro ⟨x, hx⟩ ⟨y, hy⟩
      obtain rfl := Set.mem_singleton_iff.mp hx; obtain rfl := Set.mem_singleton_iff.mp hy
      simp [he₀]
    obtain ⟨U, b, he₀U, hb⟩ := hv_orth.exists_orthonormalBasis_extension
    let i₀ : ↥U := ⟨e₀, by simpa using he₀U (Set.mem_singleton e₀)⟩
    have hb_i₀ : b i₀ = e₀ := by simp [hb, i₀]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (ellipsoidTransform u) =
        Matrix.diagonal fun j : ↥U ↦ if j = i₀ then α else 1 := by
      ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      have hTj : ellipsoidTransform u (b j) = (if j = i₀ then α else 1) • b j := by
        simp only [ellipsoidTransform, hu, ite_false, LinearMap.add_apply, LinearMap.id_apply,
          LinearMap.smulRight_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          InnerProductSpace.toDual_apply_apply, smul_eq_mul]
        have he0 : ‖u‖⁻¹ • u = e₀ := rfl
        by_cases hj : j = i₀
        · subst hj; simp only [ite_true]
          rw [he0, ← hb_i₀, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow, mul_one]
          change b i₀ + (α - 1) • b i₀ = α • b i₀; module
        · simp only [hj, ite_false]
          rw [he0, ← hb_i₀, b.orthonormal.inner_eq_zero (Ne.symm hj), mul_zero,
            zero_smul, add_zero, one_smul]
      change (b.toBasis.repr (ellipsoidTransform u (b j))) i = _
      rw [hTj, map_smul]
      change ((if j = i₀ then α else 1) • b.toBasis.repr (b.toBasis j)) i = _
      rw [b.toBasis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hij : i = j <;> by_cases hj : j = i₀ <;> subst_vars <;> simp_all
    rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal, Finset.prod_eq_single i₀
      (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [α]

/-- Ellipsoid Lebesgue volume identity for `0 ≤ R`:
`volume (ballEllipsoid u R) = ENNReal.ofReal ((√(1 + ‖u‖ ^ 2))⁻¹)` times
`volume (closedBall 0 R)`. -/
theorem volume_ballEllipsoid {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    volume (ballEllipsoid u R) = ENNReal.ofReal ((√(1 + ‖u‖ ^ 2))⁻¹) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := by
  have hα_pos : 0 < √(1 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpre : ballEllipsoid u R = ellipsoidTransform u ⁻¹' Metric.closedBall 0 R := by
    ext x; simp only [mem_ballEllipsoid_iff, mem_preimage, mem_closedBall, dist_zero_right]
    rw [← ellipsoidTransform_norm_sq u x]
    exact ⟨fun h ↦ le_of_sq_le_sq h hR, fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2⟩
  rw [hpre, Measure.addHaar_preimage_linearMap volume
      (by rw [det_ellipsoidTransform]; exact hα_pos.ne'),
    det_ellipsoidTransform, abs_of_pos (inv_pos.mpr hα_pos)]

/-- The finite set of nonzero integer vectors `z ∈ ℤⁿ` with `0 < ‖z‖ < R`. -/
noncomputable def nonzeroLatticeBall (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) :=
  let B : ℤ := ⌊max R 0⌋ + 1
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-B) B).filter fun z ↦
    0 < ‖intToEuclid z‖ ∧ ‖intToEuclid z‖ < R

/-- Exact membership characterization for `nonzeroLatticeBall`. -/
@[simp, grind =] theorem mem_nonzeroLatticeBall_iff {n : ℕ} {R : ℝ} {z : Fin n → ℤ} :
    z ∈ nonzeroLatticeBall n R ↔ 0 < ‖intToEuclid z‖ ∧ ‖intToEuclid z‖ < R := by
  classical
  dsimp only [nonzeroLatticeBall]; rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hpos, hlt⟩ ↦ ?_⟩
  refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, hpos, hlt⟩
  have hle : |(z i : ℝ)| ≤ ‖intToEuclid z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intToEuclid z) i
  have hltB : |(z i : ℝ)| < ((⌊max R 0⌋ + 1 : ℤ) : ℝ) :=
    (lt_of_lt_of_le (hle.trans_lt hlt) (le_max_left R 0)).trans
      (by push_cast; exact Int.lt_floor_add_one (max R 0))
  exact abs_le.mp (by exact_mod_cast hltB : |z i| < ⌊max R 0⌋ + 1).le

/-- The finite set of primitive integer vectors `z ∈ ℤⁿ` with `0 < ‖z‖ < R`. -/
noncomputable def primitiveLatticeBall (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) := by
  classical exact (nonzeroLatticeBall n R).filter IsPrimitiveIntVec

/-- Exact membership characterization for `primitiveLatticeBall`. -/
@[simp, grind =] theorem mem_primitiveLatticeBall_iff {n : ℕ} {R : ℝ} {z : Fin n → ℤ} :
    z ∈ primitiveLatticeBall n R ↔
      IsPrimitiveIntVec z ∧ 0 < ‖intToEuclid z‖ ∧ ‖intToEuclid z‖ < R := by
  classical
  rw [primitiveLatticeBall, Finset.mem_filter, mem_nonzeroLatticeBall_iff]; tauto

private def isLexPos {n : ℕ} (z : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, (∀ j < i, z j = 0) ∧ 0 < z i

private lemma isLexPos_or_neg_of_ne_zero {n : ℕ} {z : Fin n → ℤ} (hz : z ≠ 0) :
    isLexPos z ∨ isLexPos (-z) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ z i ≠ 0
  have hs : s.Nonempty := Finset.filter_nonempty_iff.mpr <|
    let ⟨i, hi⟩ := Function.ne_iff.mp hz; ⟨i, Finset.mem_univ i, hi⟩
  let i₀ := s.min' hs
  have hi₀ : z i₀ ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hmin : ∀ j < i₀, z j = 0 := fun j hj ↦ by_contra fun hj0 ↦
    (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)).not_gt hj
  rcases hi₀.lt_or_gt with hlt | hgt
  · exact Or.inr ⟨i₀, fun j hj ↦ by simp [hmin j hj], by simp [hlt]⟩
  · exact Or.inl ⟨i₀, hmin, hgt⟩

private lemma not_isLexPos_and_neg {n : ℕ} (z : Fin n → ℤ) :
    ¬ (isLexPos z ∧ isLexPos (-z)) := by
  rintro ⟨⟨i₁, h₁, hp₁⟩, ⟨i₂, h₂, hp₂⟩⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := h₂ i₁ hlt; simp only [Pi.neg_apply, neg_eq_zero] at this; linarith
  · simp only [Pi.neg_apply] at hp₂; linarith
  · have := h₁ i₂ hgt; simp only [Pi.neg_apply] at hp₂; linarith

/-- **Ball's primitive Bang-lemma ellipsoid admissibility theorem**: for `n : ℕ` and `R > 0`,
applying Bang's sign lemma over lexicographically positive primitive vectors in
`primitiveLatticeBall n R` yields `u : EuclideanSpace ℝ (Fin n)` admissible for all
`z ∈ ℤⁿ \ {0}` with `‖u‖` bounded by Ball's primitive half-sum. -/
theorem exists_admissible_primitive_ballEllipsoid (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ z : Fin n → ℤ, z ≠ 0 →
        R ^ 2 ≤ ⟪u, intToEuclid z⟫ ^ 2 + ‖intToEuclid z‖ ^ 2) ∧
      let v : EuclideanSpace ℝ (Fin n) := if u = 0 then 0 else ‖u‖⁻¹ • u
      ‖u‖ ≤ (1 / 2 : ℝ) * ∑ z ∈ primitiveLatticeBall n R,
        (|⟪intToEuclid z, v⟫| / ‖intToEuclid z‖) *
          √(R ^ 2 / ‖intToEuclid z‖ ^ 2 - 1) := by
  classical
  let Z := primitiveLatticeBall n R; let ZPos := Z.filter isLexPos
  let eVec : (z : ZPos) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ ‖intToEuclid z.val‖⁻¹ • intToEuclid z.val
  have hz_pos : ∀ z : ZPos, 0 < ‖intToEuclid z.val‖ := fun z ↦
    (mem_primitiveLatticeBall_iff.mp (Finset.mem_filter.mp z.property).1).2.1
  have heVec_norm : ∀ z : ZPos, ‖eVec z‖ = 1 := fun z ↦ by
    rw [show eVec z = ‖intToEuclid z.val‖⁻¹ • intToEuclid z.val from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hz_pos z).le), inv_mul_cancel₀ (hz_pos z).ne']
  let θ : (Fin n → ℤ) → ℝ := fun z ↦ √(R ^ 2 / ‖intToEuclid z‖ ^ 2 - 1)
  obtain ⟨ε, hε⟩ := InnerProductSpace.exists_signs_abs_inner_sub_ge eVec heVec_norm
    (fun _ ↦ 0) (fun z ↦ θ z.val) (fun _ ↦ Real.sqrt_nonneg _)
  let u : EuclideanSpace ℝ (Fin n) :=
    ∑ z : ZPos, ((if ε z then (1 : ℝ) else -1) * θ z.val) • eVec z
  have hnegZ : ∀ {w}, w ∈ Z → -w ∈ Z := fun {w} hw ↦ by
    simpa [Z, mem_primitiveLatticeBall_iff] using mem_primitiveLatticeBall_iff.mp hw
  have hprim_adm : ∀ z₀ : Fin n → ℤ, IsPrimitiveIntVec z₀ →
      R ^ 2 ≤ ⟪u, intToEuclid z₀⟫ ^ 2 + ‖intToEuclid z₀‖ ^ 2 := by
    intro z₀ hz₀
    by_cases hz_mem : z₀ ∈ Z
    · have hz_pos' : 0 < ‖intToEuclid z₀‖ := (mem_primitiveLatticeBall_iff.mp hz_mem).2.1
      have hsub : 1 ≤ R ^ 2 / ‖intToEuclid z₀‖ ^ 2 :=
        (one_le_div (sq_pos_of_pos hz_pos')).mpr
          (pow_le_pow_left₀ hz_pos'.le (mem_primitiveLatticeBall_iff.mp hz_mem).2.2.le 2)
      have hsep_z : θ z₀ ≤ |⟪u, ‖intToEuclid z₀‖⁻¹ • intToEuclid z₀⟫| := by
        rcases isLexPos_or_neg_of_ne_zero hz₀.ne_zero with hp | hn
        · simpa [u, eVec, sub_zero] using hε ⟨z₀, Finset.mem_filter.mpr ⟨hz_mem, hp⟩⟩
        · have hneg : |⟪u, ‖intToEuclid (-z₀)‖⁻¹ • intToEuclid (-z₀)⟫| =
              |⟪u, ‖intToEuclid z₀‖⁻¹ • intToEuclid z₀⟫| := by
            rw [intToEuclid_neg, norm_neg, smul_neg, inner_neg_right, abs_neg]
          simpa [u, eVec, sub_zero, θ, hneg] using
            hε ⟨-z₀, Finset.mem_filter.mpr ⟨hnegZ hz_mem, hn⟩⟩
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsep_z 2
      rw [sq_abs, real_inner_smul_right, mul_pow, inv_pow,
        Real.sq_sqrt (sub_nonneg.mpr hsub)] at hsq
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖intToEuclid z₀‖)
      field_simp [(sq_pos_of_pos hz_pos').ne'] at hmul; linarith
    · have hge : R ≤ ‖intToEuclid z₀‖ := by_contra fun hlt ↦ hz_mem <|
        mem_primitiveLatticeBall_iff.mpr ⟨hz₀,
          norm_pos_iff.mpr (intToEuclid_eq_zero_iff.not.mpr hz₀.ne_zero), not_le.mp hlt⟩
      linarith [pow_le_pow_left₀ hR.le hge 2, sq_nonneg ⟪u, intToEuclid z₀⟫]
  refine ⟨u, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨k, z₀, hk_pos, hz₀, rfl⟩ := exists_primitive_smul_eq hz
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith
    have hid :
        ⟪u, intToEuclid ((k : ℤ) • z₀)⟫ ^ 2 + ‖intToEuclid ((k : ℤ) • z₀)‖ ^ 2 =
          (k : ℝ) ^ 2 * (⟪u, intToEuclid z₀⟫ ^ 2 + ‖intToEuclid z₀‖ ^ 2) := by
      rw [intToEuclid_smul_int, Int.cast_natCast, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg k)]; ring
    rw [hid]
    exact (one_mul (R ^ 2)).symm ▸
      mul_le_mul hk_ge (hprim_adm z₀ hz₀) (by positivity) (by positivity)
  · dsimp only; set v : EuclideanSpace ℝ (Fin n) := if u = 0 then 0 else ‖u‖⁻¹ • u
    have huv : ‖u‖ = ⟪u, v⟫ := by
      by_cases hu0 : u = 0
      · simp [hu0, v]
      · simp only [v, hu0, ite_false, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
        rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0), one_mul]
    let f : (Fin n → ℤ) → ℝ :=
      fun z ↦ (|⟪intToEuclid z, v⟫| / ‖intToEuclid z‖) * θ z
    have hle_pos : ‖u‖ ≤ ∑ z ∈ ZPos, f z := by
      rw [huv, show u = ∑ z : ZPos, ((if ε z then (1 : ℝ) else -1) * θ z.val) • eVec z
        from rfl, sum_inner, ← Finset.sum_coe_sort ZPos f]
      refine Finset.sum_le_sum fun z _ ↦ (le_abs_self _).trans_eq ?_
      dsimp only [eVec, f, θ]; rw [real_inner_smul_left, real_inner_smul_left]
      have hε1 : |(if ε z then (1 : ℝ) else -1)| = 1 := by cases ε z <;> norm_num
      rw [abs_mul, abs_mul, abs_mul, hε1, one_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (inv_nonneg.mpr (hz_pos z).le)]
      simp only [div_eq_mul_inv]; ring
    have hdisj : Disjoint ZPos (ZPos.image Neg.neg) :=
      Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
        exact not_isLexPos_and_neg w ⟨(Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp h1).2⟩
    have hunion : ZPos ∪ ZPos.image Neg.neg = Z := by
      ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, ZPos]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro (⟨h, _⟩ | ⟨w, ⟨hw, _⟩, rfl⟩); exacts [h, hnegZ hw]
      · exact (isLexPos_or_neg_of_ne_zero (intToEuclid_eq_zero_iff.not.mp
          (norm_pos_iff.mp (mem_primitiveLatticeBall_iff.mp h).2.1))).elim
          (fun hp ↦ Or.inl ⟨h, hp⟩) fun hn ↦ Or.inr ⟨-z, ⟨hnegZ h, hn⟩, neg_neg z⟩
    have hsum_neg : ∑ z ∈ ZPos.image Neg.neg, f z = ∑ z ∈ ZPos, f z := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [f, θ, intToEuclid_neg, inner_neg_left, abs_neg]
    have hZ_eq : ∑ z ∈ Z, f z = 2 * ∑ z ∈ ZPos, f z := by
      rw [← hunion, Finset.sum_union hdisj, hsum_neg, two_mul]
    linarith

end PrimitiveAndEllipsoid

/-! ### 2. Möbius inversion and exact ball integral evaluation -/

section MoebiusAndIntegral

/-- Single-vector weight in Ball's Bang-lemma half-sum. -/
noncomputable def ballHalfSumWeight {n : ℕ} (R : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ℤ) : ℝ :=
  (1 / 2 : ℝ) * (|⟪intToEuclid z, v⟫| / ‖intToEuclid z‖) *
    √(R ^ 2 / ‖intToEuclid z‖ ^ 2 - 1)

/-- Definitional unfolding of `ballHalfSumWeight`. -/
theorem ballHalfSumWeight_def {n : ℕ} (R : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    ballHalfSumWeight R v z =
      (1 / 2 : ℝ) * (|⟪intToEuclid z, v⟫| / ‖intToEuclid z‖) *
        √(R ^ 2 / ‖intToEuclid z‖ ^ 2 - 1) := rfl

/-- `ballHalfSumWeight R v z` is nonnegative. -/
theorem ballHalfSumWeight_nonneg {n : ℕ} (R : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ℤ) : 0 ≤ ballHalfSumWeight R v z := by
  dsimp only [ballHalfSumWeight]; positivity

private lemma ballHalfSumWeight_smul_nat {n : ℕ} (R : ℝ) (v : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 0 < k) (z : Fin n → ℤ) :
    ballHalfSumWeight R v ((k : ℤ) • z) = ballHalfSumWeight (R / k) v z := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : |⟪intToEuclid ((k : ℤ) • z), v⟫| / ‖intToEuclid ((k : ℤ) • z)‖ =
      |⟪intToEuclid z, v⟫| / ‖intToEuclid z‖ := by
    rw [intToEuclid_smul_int, Int.cast_natCast, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg hk_pos.le, abs_mul, abs_of_pos hk_pos]
    by_cases hz : ‖intToEuclid z‖ = 0
    · simp [hz]
    · field_simp [hk_pos.ne']
  have h2 : R ^ 2 / ‖intToEuclid ((k : ℤ) • z)‖ ^ 2 =
      (R / k) ^ 2 / ‖intToEuclid z‖ ^ 2 := by
    rw [intToEuclid_smul_int, Int.cast_natCast, norm_smul, Real.norm_of_nonneg hk_pos.le,
      mul_pow, div_pow, div_div, mul_comm ((k : ℝ) ^ 2)]
  simp only [ballHalfSumWeight, h1, h2]

/-- Ball's half-sum over all nonzero lattice points `0 < ‖z‖ < R`. -/
noncomputable def ballAllSum (n : ℕ) (R : ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ z ∈ nonzeroLatticeBall n R, ballHalfSumWeight R v z

/-- Ball's half-sum restricted to primitive lattice points `0 < ‖z‖ < R`. -/
noncomputable def ballPrimSum (n : ℕ) (R : ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ z ∈ primitiveLatticeBall n R, ballHalfSumWeight R v z

/-- Definitional unfolding of `ballAllSum`. -/
theorem ballAllSum_def (n : ℕ) (R : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ballAllSum n R v = ∑ z ∈ nonzeroLatticeBall n R, ballHalfSumWeight R v z := rfl

/-- Definitional unfolding of `ballPrimSum`. -/
theorem ballPrimSum_def (n : ℕ) (R : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ballPrimSum n R v = ∑ z ∈ primitiveLatticeBall n R, ballHalfSumWeight R v z := rfl

private lemma nonzeroLatticeBall_eq_empty_of_le_one {n : ℕ} {R : ℝ} (hR : R ≤ 1) :
    nonzeroLatticeBall n R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
  rw [mem_nonzeroLatticeBall_iff] at hz
  linarith [one_le_norm_intToEuclid (intToEuclid_eq_zero_iff.not.mp (norm_pos_iff.mp hz.1))]

/-- Scaling decomposition:
`ballAllSum n R v = ∑ k ∈ Icc 1 ⌊R⌋₊, ballPrimSum n (R / k) v`. -/
theorem ballAllSum_eq_sum_ballPrimSum (n : ℕ) (R : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ballAllSum n R v = ∑ k ∈ Finset.Icc 1 ⌊R⌋₊, ballPrimSum n (R / k) v := by
  classical
  let gcdOf : (Fin n → ℤ) → ℕ := fun z ↦ Finset.univ.gcd fun i ↦ (z i).natAbs
  have hgcd_smul (k : ℕ) (z : Fin n → ℤ) (hz : IsPrimitiveIntVec z) :
      gcdOf ((k : ℤ) • z) = k := by
    dsimp only [gcdOf]; simp_rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    rw [Finset.gcd_mul_left, isPrimitiveIntVec_iff.mp hz, normalize_eq, mul_one]
  rw [ballAllSum_def, ← Finset.sum_fiberwise_of_maps_to (g := gcdOf)
    (t := Finset.Icc 1 ⌊R⌋₊) (fun z hz ↦ by
      rw [mem_nonzeroLatticeBall_iff] at hz
      obtain ⟨k, z₀, hk_pos, hz₀, rfl⟩ :=
        exists_primitive_smul_eq (intToEuclid_eq_zero_iff.not.mp (norm_pos_iff.mp hz.1))
      rw [hgcd_smul k z₀ hz₀, Finset.mem_Icc]
      have hk_le : (k : ℝ) ≤ ‖intToEuclid ((k : ℤ) • z₀)‖ := by
        rw [intToEuclid_smul_int, Int.cast_natCast, norm_smul,
          Real.norm_of_nonneg (Nat.cast_nonneg k)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_norm_intToEuclid hz₀.ne_zero)
      exact ⟨hk_pos, Nat.le_floor (hk_le.trans hz.2.le)⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  rw [ballPrimSum_def]
  refine (Finset.sum_nbij (fun z ↦ (k : ℤ) • z) ?_ ?_ ?_ ?_).symm
  · intro z hz; rw [mem_primitiveLatticeBall_iff] at hz
    rw [Finset.mem_filter, mem_nonzeroLatticeBall_iff, hgcd_smul k z hz.1, intToEuclid_smul_int,
      Int.cast_natCast, norm_smul, Real.norm_of_nonneg hk_real.le]
    exact ⟨⟨mul_pos hk_real hz.2.1, (lt_div_iff₀' hk_real).mp hz.2.2⟩, rfl⟩
  · intro z₁ _ z₂ _ heq; funext i
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk_pos.ne') (by simpa using congrFun heq i)
  · intro z hz; rw [Finset.mem_coe, Finset.mem_filter, mem_nonzeroLatticeBall_iff] at hz
    obtain ⟨m, z₀, _, hz₀, hmz₀⟩ :=
      exists_primitive_smul_eq (intToEuclid_eq_zero_iff.not.mp (norm_pos_iff.mp hz.1.1))
    have hmk : m = k := by
      have := hgcd_smul m z₀ hz₀; rw [hmz₀, hz.2] at this; exact this.symm
    refine ⟨z₀, ?_, by dsimp only; rw [← hmk, hmz₀]⟩
    rw [Finset.mem_coe, mem_primitiveLatticeBall_iff]
    refine ⟨hz₀, norm_pos_iff.mpr (intToEuclid_eq_zero_iff.not.mpr hz₀.ne_zero), ?_⟩
    have hnorm : (m : ℝ) * ‖intToEuclid z₀‖ = ‖intToEuclid z‖ := by
      rw [← hmz₀, intToEuclid_smul_int, Int.cast_natCast, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg m)]
    rw [lt_div_iff₀' hk_real, ← hmk]; linarith [hz.1.2]
  · intro z _; exact (ballHalfSumWeight_smul_nat R v hk_pos z).symm

private lemma sum_divisors_moebius_real (d : ℕ) :
    ∑ k ∈ d.divisors, (μ k : ℝ) = if d = 1 then 1 else 0 := by
  have h1 : (∑ k ∈ d.divisors, μ k) = if d = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ ↦ f d)
      ArithmeticFunction.moebius_mul_coe_zeta
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmul
  exact_mod_cast h1

/-- Möbius inversion for Ball's primitive sum: for `0 ≤ R`,
`ballPrimSum n R v = ∑ k ∈ Icc 1 ⌊R⌋₊, (μ k : ℝ) * ballAllSum n (R / k) v`. -/
theorem ballPrimSum_eq_sum_moebius_ballAllSum (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (v : EuclideanSpace ℝ (Fin n)) :
    ballPrimSum n R v =
      ∑ k ∈ Finset.Icc 1 ⌊R⌋₊, (μ k : ℝ) * ballAllSum n (R / k) v := by
  classical
  let N := ⌊R⌋₊
  have hR_exp : ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) * ballAllSum n (R / k) v =
      ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 ⌊R / k⌋₊,
        (μ k : ℝ) * ballPrimSum n (R / ((k * m : ℕ) : ℝ)) v := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ballAllSum_eq_sum_ballPrimSum n (R / k) v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [div_div, ← Nat.cast_mul]
  let S₁ : Finset (Σ k : ℕ, ℕ) :=
    (Finset.Icc 1 N).sigma fun k ↦ Finset.Icc 1 ⌊R / k⌋₊
  let S₂ : Finset (Σ d : ℕ, ℕ) := (Finset.Icc 1 N).sigma fun d ↦ d.divisors
  have hswap : ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 ⌊R / k⌋₊,
        (μ k : ℝ) * ballPrimSum n (R / ((k * m : ℕ) : ℝ)) v =
      ∑ d ∈ Finset.Icc 1 N, (∑ k ∈ d.divisors, (μ k : ℝ)) * ballPrimSum n (R / d) v := by
    rw [show (∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 ⌊R / k⌋₊,
          (μ k : ℝ) * ballPrimSum n (R / ((k * m : ℕ) : ℝ)) v) =
        ∑ p ∈ S₁, (μ p.1 : ℝ) * ballPrimSum n (R / ((p.1 * p.2 : ℕ) : ℝ)) v from
        (Finset.sum_sigma (Finset.Icc 1 N) (fun k ↦ Finset.Icc 1 ⌊R / k⌋₊)
          fun p ↦ (μ p.1 : ℝ) * ballPrimSum n (R / ((p.1 * p.2 : ℕ) : ℝ)) v).symm,
      show (∑ d ∈ Finset.Icc 1 N,
            (∑ k ∈ d.divisors, (μ k : ℝ)) * ballPrimSum n (R / d) v) =
        ∑ q ∈ S₂, (μ q.2 : ℝ) * ballPrimSum n (R / q.1) v from by
        dsimp only [S₂]; rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_mul _ _ _]
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 * p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 / q.2⟩)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨k, m⟩ hp
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hp.1.1
      have hkm_le : ((k * m : ℕ) : ℝ) ≤ R := by
        rw [Nat.cast_mul]
        exact ((mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hp.2.2).trans
          (Nat.floor_le (div_nonneg hR hk_pos.le))) hk_pos.le)).trans_eq
          (mul_div_cancel₀ R hk_pos.ne')
      exact ⟨⟨Nat.mul_pos hp.1.1 hp.2.1, Nat.le_floor hkm_le⟩,
        ⟨⟨m, rfl⟩, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩⟩
    · rintro ⟨d, k⟩ hq
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hq.2.1 hq.1.1
      have hk_le : k ≤ d := Nat.le_of_dvd hq.1.1 hq.2.1
      have hm_le : ((d / k : ℕ) : ℝ) ≤ R / k := by
        rw [le_div_iff₀' (Nat.cast_pos.mpr hk_pos), ← Nat.cast_mul, Nat.mul_div_cancel' hq.2.1]
        exact (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le hR)
      exact ⟨⟨hk_pos, hk_le.trans hq.1.2⟩,
        ⟨Nat.div_pos hk_le hk_pos, Nat.le_floor hm_le⟩⟩
    · rintro ⟨k, m⟩ hp; simp only [S₁, Finset.mem_sigma, Finset.mem_Icc] at hp
      ext <;> simp [Nat.mul_div_cancel_left _ hp.1.1]
    · rintro ⟨d, k⟩ hq
      simp only [S₂, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
      ext <;> simp [Nat.mul_div_cancel' hq.2.1]
  rw [hR_exp, hswap]; simp_rw [sum_divisors_moebius_real]
  by_cases hN : 1 ≤ N
  · rw [Finset.sum_eq_single 1 (fun d _ hd1 ↦ by simp [hd1])
      (fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h1)]; simp
  · have hR1 : R < 1 := Nat.floor_eq_zero.mp (by omega : N = 0)
    have hzero : ballPrimSum n R v = 0 := by
      rw [ballPrimSum_def, primitiveLatticeBall, nonzeroLatticeBall_eq_empty_of_le_one hR1.le]
      simp
    rw [show N = 0 by omega, Finset.Icc_eq_empty (by omega), Finset.sum_empty, hzero]

/-- Integrand of Ball's asymptotic volume-normalized half-sum on the unit ball. -/
noncomputable def ballIntegrand {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < ‖x‖ ∧ ‖x‖ ≤ 1 then
    (1 / 2 : ℝ) * (|⟪x, v⟫| / ‖x‖) * √(‖x‖ ^ (-2 : ℝ) - 1)
  else 0

/-- Definitional unfolding of `ballIntegrand`. -/
theorem ballIntegrand_def {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    ballIntegrand v x =
      if 0 < ‖x‖ ∧ ‖x‖ ≤ 1 then
        (1 / 2 : ℝ) * (|⟪x, v⟫| / ‖x‖) * √(‖x‖ ^ (-2 : ℝ) - 1)
      else 0 := rfl

/-- Evaluation of `ballIntegrand` at `0`. -/
@[simp] theorem ballIntegrand_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ballIntegrand v 0 = 0 := by simp [ballIntegrand]

/-- Evaluation of `ballIntegrand` on the punctured unit ball `0 < ‖x‖ ≤ 1`. -/
theorem ballIntegrand_of_pos_le {n : ℕ} {v x : EuclideanSpace ℝ (Fin n)}
    (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ ≤ 1) :
    ballIntegrand v x =
      (1 / 2 : ℝ) * (|⟪x, v⟫| / ‖x‖) * √(‖x‖ ^ (-2 : ℝ) - 1) := by
  simp [ballIntegrand, hx0, hx1]

/-- `ballIntegrand v x` is nonnegative everywhere. -/
theorem ballIntegrand_nonneg {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ballIntegrand v x := by dsimp only [ballIntegrand]; split_ifs <;> positivity

/-- `ballIntegrand v` is Borel measurable. -/
theorem ballIntegrand_measurable {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Measurable (ballIntegrand v) :=
  Measurable.ite ((measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)) (by fun_prop) measurable_const

/-- Pointwise bound `ballIntegrand v x ≤ (1 / 2) * ‖x‖⁻¹` for `‖v‖ = 1` and `x ≠ 0`. -/
theorem ballIntegrand_le_half_inv_norm {n : ℕ} {v x : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) (hx : x ≠ 0) :
    ballIntegrand v x ≤ (1 / 2 : ℝ) * ‖x‖⁻¹ := by
  dsimp only [ballIntegrand]
  split_ifs with h
  · have hcs : |⟪x, v⟫| / ‖x‖ ≤ 1 := (div_le_one h.1).mpr <| by
      simpa [hv, mul_one] using abs_real_inner_le_norm x v
    have hsqrt : √(‖x‖ ^ (-2 : ℝ) - 1) ≤ ‖x‖⁻¹ := by
      rw [Real.sqrt_le_left (inv_nonneg.mpr (norm_nonneg x)),
        Real.rpow_neg (norm_nonneg x), Real.rpow_two, inv_pow]
      linarith
    calc (1 / 2 : ℝ) * (|⟪x, v⟫| / ‖x‖) * √(‖x‖ ^ (-2 : ℝ) - 1)
        ≤ (1 / 2 : ℝ) * 1 * ‖x‖⁻¹ := by gcongr
      _ = (1 / 2 : ℝ) * ‖x‖⁻¹ := by ring
  · positivity

/-- Integrability of `(1 / 2) * ‖x‖⁻¹` on `ball 0 r` in dimension `n ≥ 2`. -/
theorem integrableOn_half_inv_norm_ball {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖⁻¹)
      (Metric.ball 0 r) volume := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - 0‖⁻¹)
      (Metric.ball 0 r) volume := by
    rw [TauCeti.integrableOn_fun_norm_sub_addHaar, finrank_euclideanSpace_fin]
    have hc : ContinuousOn (fun y : ℝ ↦ y ^ (n - 2)) (Set.Icc 0 r) := by fun_prop
    refine ((hc.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have hy_eq : y ^ (n - 1) * y⁻¹ = y ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      field_simp [hy.1.ne']
    simpa [smul_eq_mul] using hy_eq.symm
  have h2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹)
      (Metric.ball 0 r) volume := by
    simpa only [sub_zero] using h1
  exact h2.const_mul _

/-- Integrability of `ballIntegrand v` on `ball 0 r` in dimension `n ≥ 2` for `‖v‖ = 1`. -/
theorem ballIntegrand_integrableOn_ball {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (r : ℝ) :
    IntegrableOn (ballIntegrand v) (Metric.ball 0 r) volume := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine (integrableOn_half_inv_norm_ball hn r).mono'
    (ballIntegrand_measurable v).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
    (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))] with x hx0
  rw [Real.norm_of_nonneg (ballIntegrand_nonneg v x)]
  exact ballIntegrand_le_half_inv_norm hv hx0

private lemma ballIntegrand_integral_eq_single {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ballIntegrand v x =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ballIntegrand (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) x := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases hve : v = e₀
  · subst hve; rfl
  · let T := (ℝ ∙ (e₀ - v))ᗮ.reflection
    have hTe₀ : T e₀ = v := Submodule.reflection_sub (by rw [he₀, hv])
    have hpre : T ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
      ext x; simp [Metric.mem_ball, dist_zero_right]
    rw [← T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding, hpre]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    simp only [ballIntegrand, T.norm_map, ← hTe₀, T.inner_map_map, e₀]

private noncomputable def splitMeasEquiv (m : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)))

private lemma splitMeasEquiv_apply (m : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    splitMeasEquiv m (t, y) = WithLp.toLp 2 (Fin.cons t y.ofLp) := by
  ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

private lemma splitMeasEquiv_norm_sq (m : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖splitMeasEquiv m (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [splitMeasEquiv_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
    EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_splitMeasEquiv (m : ℕ) :
    MeasurePreserving (splitMeasEquiv m)
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin m)))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have h1 : MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (p.1, p.2.ofLp))
      volume (volume : Measure (ℝ × (Fin m → ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin m))
  exact ((PiLp.volume_preserving_toLp (Fin (m + 1))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm)).comp h1

private lemma setIntegral_ball_zero_one_coord_zero {m : ℕ} (hm : 1 ≤ m)
    {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, h (x 0) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        ∫ t in (-1 : ℝ)..1, h t * √(1 - t ^ 2) ^ m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    {p | p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) √(1 - p.1 ^ 2)}
  have hpre : splitMeasEquiv m ⁻¹' Metric.ball 0 1 = S := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_Ioo, S, Set.mem_ofPred]
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, splitMeasEquiv_norm_sq]
    refine ⟨fun hlt ↦ ?_, fun ⟨⟨ht1, ht2⟩, hy⟩ ↦ ?_⟩
    · have ht_sq : t ^ 2 < 1 := by nlinarith [sq_nonneg ‖y‖]
      refine ⟨abs_lt.mp (by nlinarith [sq_abs t]), ?_⟩
      rw [← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (sub_pos.mpr ht_sq).le]
      linarith
    · have hy_sq := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (sub_nonneg.mpr (by nlinarith : t ^ 2 ≤ 1))] at hy_sq; linarith
  have hS_meas : MeasurableSet S := hpre ▸ (splitMeasEquiv m).measurable measurableSet_ball
  have hcomp : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, h (x 0) =
      ∫ p in S, h p.1 := by
    rw [← (measurePreserving_splitMeasEquiv m).setIntegral_preimage_emb
      (splitMeasEquiv m).measurableEmbedding, hpre]
    exact setIntegral_congr_fun hS_meas fun ⟨t, y⟩ _ ↦ by simp [splitMeasEquiv_apply]
  have hS_int : Integrable (S.indicator fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ h p.1)
      (volume.prod volume) := by
    have hS_sub : S ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall 0 1 :=
      fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ⟨⟨ht.1.le, ht.2.le⟩, by
        rw [Metric.mem_closedBall, dist_zero_right]; rw [Metric.mem_ball, dist_zero_right] at hy
        exact hy.le.trans (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t]))⟩
    exact (((hh.comp continuous_fst).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall 0 1))).mono_set hS_sub).integrable_indicator hS_meas
  rw [hcomp, ← integral_indicator hS_meas, Measure.volume_eq_prod, integral_prod _ hS_int]
  have hinner (t : ℝ) :
      ∫ y : EuclideanSpace ℝ (Fin m),
          S.indicator (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ h p.1) (t, y) =
        (Set.Ioo (-1 : ℝ) 1).indicator (fun t ↦
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
            (h t * √(1 - t ^ 2) ^ m)) t := by
    by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hslice :
          (fun y ↦ S.indicator (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ h p.1) (t, y)) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) √(1 - t ^ 2)).indicator
            (fun _ ↦ h t) := by
        ext y; simp [S, Set.indicator, ht.1, ht.2]
      have hr_pos : 0 < √(1 - t ^ 2) :=
        Real.sqrt_pos.mpr (sub_pos.mpr (by rcases ht with ⟨h1, h2⟩; nlinarith))
      rw [hslice, integral_indicator measurableSet_ball, integral_const, smul_eq_mul,
        measureReal_restrict_apply_univ,
        ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume 0 √(1 - t ^ 2),
        ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume 0 1,
        Measure.addHaar_real_closedBall' volume 0 hr_pos.le, finrank_euclideanSpace_fin]
      ring
    · rw [Set.indicator_of_notMem ht]
      have h0 :
          (fun y ↦ S.indicator (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ h p.1) (t, y)) =
            0 :=
        funext fun y ↦ Set.indicator_of_notMem (s := S) (f := fun _ ↦ h t) fun h' ↦ ht h'.1
      rw [h0]; simp
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul]

private lemma sin_pow_ibp_rel {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m - 1) =
      ((m : ℝ) + 1) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m + 1) := by
  let I₁ := ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m - 1)
  let I₂ := ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m + 1)
  have hdiff :
      ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ 2 * Real.sin t ^ (m - 1) = I₁ - I₂ := by
    have hc : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ 2 * Real.sin t ^ (m - 1) =
        ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.sin t ^ (m - 1) - Real.sin t ^ (m + 1)) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        have hp : Real.sin t ^ 2 * Real.sin t ^ (m - 1) = Real.sin t ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [Real.cos_sq', sub_mul, one_mul, hp]
    rw [hc]; exact intervalIntegral.integral_sub
      (f := fun t ↦ Real.sin t ^ (m - 1)) (g := fun t ↦ Real.sin t ^ (m + 1))
      ((by fun_prop : Continuous fun t ↦ Real.sin t ^ (m - 1)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t ↦ Real.sin t ^ (m + 1)).intervalIntegrable _ _)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi / 2)
    (u := Real.cos) (v := fun t ↦ Real.sin t ^ m / (m : ℝ)) (fun t _ ↦ Real.hasDerivAt_cos t)
    (fun t _ ↦ by
      convert ((Real.hasDerivAt_sin t).pow m).div_const (m : ℝ) using 1; field_simp [hm_ne])
    (Real.continuous_sin.neg.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t ↦ Real.cos t * Real.sin t ^ (m - 1)).intervalIntegrable _ _)
  have hL : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t * (Real.cos t * Real.sin t ^ (m - 1)) =
      I₁ - I₂ := by rw [← hdiff]; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hc : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t * (Real.sin t ^ m / (m : ℝ)) =
      (m : ℝ)⁻¹ * I₂ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_div_assoc', ← pow_succ']; ring
  simp only [Real.cos_pi_div_two, Real.cos_zero, Real.sin_zero, zero_pow (by omega : m ≠ 0),
    zero_div, zero_mul, mul_zero, sub_self, neg_mul, intervalIntegral.integral_neg,
    sub_neg_eq_add, zero_add, hL, hc] at H
  have h1 := congrArg (fun x ↦ (m : ℝ) * x)
    (show I₁ - I₂ = (m : ℝ)⁻¹ * I₂ by linarith [H])
  rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul] at h1; linarith

private lemma integral_sqrt_one_sub_sq_mul_pow {m : ℕ} (hm : 1 ≤ m) :
    ∫ r in (0 : ℝ)..1, √(1 - r ^ 2) * r ^ (m - 1) =
      ((m : ℝ) + 1)⁻¹ * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m - 1) := by
  have h := intervalIntegral.integral_comp_mul_deriv (f := Real.sin) (f' := Real.cos)
    (g := fun x : ℝ ↦ √(1 - x ^ 2) * x ^ (m - 1)) (a := 0) (b := Real.pi / 2)
    (fun t _ ↦ Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn (by fun_prop)
  rw [Real.sin_zero, Real.sin_pi_div_two] at h
  have hsub_var : ∫ r in (0 : ℝ)..1, √(1 - r ^ 2) * r ^ (m - 1) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.sin t ^ (m - 1) - Real.sin t ^ (m + 1)) := by
    rw [← h]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
    have hcos : √(1 - Real.sin t ^ 2) = Real.cos t := by
      rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩)]
    have hp : Real.sin t ^ 2 * Real.sin t ^ (m - 1) = Real.sin t ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [Function.comp_apply]
    rw [hcos, mul_right_comm, ← sq, Real.cos_sq', sub_mul, one_mul, hp]
  rw [hsub_var, intervalIntegral.integral_sub
    (f := fun t ↦ Real.sin t ^ (m - 1)) (g := fun t ↦ Real.sin t ^ (m + 1))
    ((by fun_prop : Continuous fun t ↦ Real.sin t ^ (m - 1)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t ↦ Real.sin t ^ (m + 1)).intervalIntegrable _ _)]
  have hrel := sin_pow_ibp_rel hm
  field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; linarith

private lemma volume_real_ball_succ {m : ℕ} (hm : 1 ≤ m) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) =
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m + 1) := by
  have h := setIntegral_ball_zero_one_coord_zero hm (h := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, one_mul] at h
  have hcomp := intervalIntegral.integral_comp_mul_deriv (f := Real.sin) (f' := Real.cos)
    (g := fun t : ℝ ↦ √(1 - t ^ 2) ^ m) (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun θ _ ↦ Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn (by fun_prop)
  rw [Real.sin_neg, Real.sin_pi_div_two] at hcomp
  have hsub : ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) ^ m =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ (m + 1) := by
    rw [← hcomp]; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ; dsimp only [Function.comp_apply]
    rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc hθ), pow_succ]
  have heven : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ (m + 1) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (m + 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos θ ^ (m + 1)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos θ ^ (m + 1)).intervalIntegrable _ _)]
    have hneg := intervalIntegral.integral_comp_neg (fun θ ↦ Real.cos θ ^ (m + 1))
      (a := -(Real.pi / 2)) (b := 0)
    simp only [neg_zero, neg_neg, Real.cos_neg] at hneg; linarith
  have hsin_cos : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (m + 1) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m + 1) := by
    simpa [Real.sin_pi_div_two_sub] using intervalIntegral.integral_comp_sub_left
      (fun t ↦ Real.sin t ^ (m + 1)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  rw [h, hsub, heven, hsin_cos]; ring

private lemma setIntegral_toSphere_abs_coord_zero {m : ℕ} (hm : 1 ≤ m) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        |(θ : EuclideanSpace ℝ (Fin (m + 1))) 0| ∂volume.toSphere =
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  have hFub := setIntegral_ball_zero_one_coord_zero hm (h := fun t : ℝ ↦ |t|) continuous_abs
  have heven : ∫ t in (-1 : ℝ)..1, |t| * √(1 - t ^ 2) ^ m =
      2 * ∫ t in (0 : ℝ)..1, t * √(1 - t ^ 2) ^ m := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      ((by fun_prop : Continuous fun t : ℝ ↦ |t| * √(1 - t ^ 2) ^ m).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦ |t| * √(1 - t ^ 2) ^ m).intervalIntegrable _ _)]
    have hneg := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ |t| * √(1 - t ^ 2) ^ m) (a := -1) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg, neg_sq] at hneg
    have hpos : ∫ t in (0 : ℝ)..1, |t| * √(1 - t ^ 2) ^ m =
        ∫ t in (0 : ℝ)..1, t * √(1 - t ^ 2) ^ m :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; rw [abs_of_nonneg ht.1]
    linarith
  have h01 : ∫ t in (0 : ℝ)..1, t * √(1 - t ^ 2) ^ m = ((m : ℝ) + 2)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_mul_deriv (f := Real.sin) (f' := Real.cos)
      (g := fun t : ℝ ↦ t * √(1 - t ^ 2) ^ m) (a := 0) (b := Real.pi / 2)
      (fun θ _ ↦ Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn (by fun_prop)
    rw [Real.sin_zero, Real.sin_pi_div_two] at hsub
    have htrig : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.sin θ * √(1 - Real.sin θ ^ 2) ^ m) * Real.cos θ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.cos θ ^ (m + 1) :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
        rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩), pow_succ]; ring
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hint_sc : IntervalIntegrable (fun θ ↦ Real.sin θ * Real.cos θ ^ (m + 1)) volume 0
        (Real.pi / 2) :=
      ((by fun_prop : Continuous fun θ ↦ Real.sin θ * Real.cos θ ^ (m + 1)).intervalIntegrable
        _ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
      (f := fun θ ↦ -(Real.cos θ ^ (m + 2)) / ((m : ℝ) + 2))
      (f' := fun θ ↦ Real.sin θ * Real.cos θ ^ (m + 1)) (fun θ _ ↦ by
        convert (((Real.hasDerivAt_cos θ).pow (m + 2)).neg).div_const ((m : ℝ) + 2) using 1
        have h1 : m + 2 - 1 = m + 1 := by omega
        push_cast [h1]; field_simp [hm2]) hint_sc
    rw [← hsub]; dsimp only [Function.comp_apply] at *; rw [htrig, hftc]
    simp [Real.cos_pi_div_two, Real.cos_zero, neg_div, one_div]
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|)
      (Metric.ball 0 1) volume :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hpol := TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball
  rw [finrank_euclideanSpace_fin, Nat.succ_sub_one] at hpol; simp only [smul_eq_mul] at hpol
  have hpol2 : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ m *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          |(s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) 0| ∂volume.toSphere =
      ((m : ℝ) + 2)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        |(θ : EuclideanSpace ℝ (Fin (m + 1))) 0| ∂volume.toSphere := by
    have hcongr : Set.EqOn (fun s : ℝ ↦ s ^ m *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            |(s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) 0| ∂volume.toSphere)
        (fun s : ℝ ↦ s ^ (m + 1) *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            |(θ : EuclideanSpace ℝ (Fin (m + 1))) 0| ∂volume.toSphere)
        (Set.Ioo 0 1) := fun s hs ↦ by
      have hsc : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            |(s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) 0| ∂volume.toSphere =
          s * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            |(θ : EuclideanSpace ℝ (Fin (m + 1))) 0| ∂volume.toSphere := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun θ ↦ by simp [abs_mul, abs_of_pos hs.1])
      dsimp only; rw [hsc]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow, one_pow, zero_pow (by omega), sub_zero]
    push_cast; ring
  apply mul_left_cancel₀ (inv_ne_zero (by positivity : (m : ℝ) + 2 ≠ 0))
  rw [← hpol2, ← hpol, hFub, heven, h01]; ring

/-- **Exact evaluation of Ball's integral on the unit ball**: for `n ≥ 2` and any unit vector
`‖v‖ = 1`,
`∫ x in ball 0 1, ballIntegrand v x = volume.real (closedBall 0 1) * (2 * (n - 1))⁻¹`. -/
theorem setIntegral_ballIntegrand_unitBall {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ballIntegrand v x =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (2 * ((n : ℝ) - 1))⁻¹ := by
  have hn1 : 1 ≤ n := by omega
  rw [ballIntegrand_integral_eq_single hn1 hv]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single ⟨0, hn1⟩ (1 : ℝ)
  have hpol := TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    (ballIntegrand_integrableOn_ball hn (v := e₀) (by simp [e₀]) 1)
  rw [finrank_euclideanSpace_fin, Nat.succ_sub_one] at hpol; simp only [smul_eq_mul] at hpol
  have hpol2 : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ m *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          ballIntegrand e₀ (s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) ∂volume.toSphere =
      ((1 / 2 : ℝ) * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          |(θ : EuclideanSpace ℝ (Fin (m + 1))) 0| ∂volume.toSphere) *
        ∫ s in (0 : ℝ)..1, √(1 - s ^ 2) * s ^ (m - 1) := by
    have hcongr : Set.EqOn (fun s : ℝ ↦ s ^ m *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            ballIntegrand e₀ (s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) ∂volume.toSphere)
        (fun s : ℝ ↦ ((1 / 2 : ℝ) * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            |(θ : EuclideanSpace ℝ (Fin (m + 1))) 0| ∂volume.toSphere) *
            (√(1 - s ^ 2) * s ^ (m - 1))) (Set.Ioo 0 1) := fun s hs ↦ by
      have hs0 : 0 < s := hs.1
      have hsc : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            ballIntegrand e₀ (s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) ∂volume.toSphere =
          ((1 / 2 : ℝ) * (√(1 - s ^ 2) / s)) *
            ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
              |(θ : EuclideanSpace ℝ (Fin (m + 1))) 0| ∂volume.toSphere := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        have hnorm : ‖s • (θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = s := by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
        have hinner : ⟪s • (θ : EuclideanSpace ℝ (Fin (m + 1))), e₀⟫ =
            s * (θ : EuclideanSpace ℝ (Fin (m + 1))) 0 := by
          rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp
        have hsqrt : √(s ^ (-2 : ℝ) - 1) = √(1 - s ^ 2) / s := by
          rw [Real.rpow_neg hs0.le, Real.rpow_two,
            show (s ^ 2)⁻¹ - 1 = (1 - s ^ 2) / s ^ 2 by field_simp [hs0.ne'],
            Real.sqrt_div (sub_nonneg.mpr (pow_le_one₀ hs0.le hs.2.le)), Real.sqrt_sq hs0.le]
        simp only [ballIntegrand, hnorm, hs0, hs.2.le, and_self, ite_true, hinner, abs_mul,
          abs_of_pos hs0, hsqrt]
        field_simp [hs0.ne']
      have hsm : s ^ m = s ^ (m - 1) * s := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      dsimp only; rw [hsc, hsm]; field_simp [hs0.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
    congr 1; rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one]
  have : Nonempty (Fin (m + 1)) := ⟨⟨0, by omega⟩⟩
  rw [hpol, hpol2, setIntegral_toSphere_abs_coord_zero hm, integral_sqrt_one_sub_sq_mul_pow hm,
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume 0 1, volume_real_ball_succ hm]
  have hrel := sin_pow_ibp_rel hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    show ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m - 1) =
      ((m : ℝ) + 1) / (m : ℝ) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (m + 1) by
      field_simp [hm_ne]; linarith]
  field_simp [hm_ne, hm1_ne]

end MoebiusAndIntegral

end EuclideanGeometry
