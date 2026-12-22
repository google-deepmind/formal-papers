module

public import PaperLib.Algebra.Quaternion.HybridNumber
public import PaperLib.Algebra.Quaternion.SplitQuaternion
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Star

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Numbers: Quadratic Norm Form, Functoriality, Split Quaternions, and Product Topology

This module extends `PaperLib.Algebra.Quaternion.HybridNumber` with algebraic, functorial,
normed, and topological infrastructure for Özdemir's hybrid number algebra
`QuaternionAlgebra.HybridNumber R`:

1. **Scalar algebra, quadratic norm form, and unit criterion**: coordinate character form
   `normSq_eq_char`, basis-unit norms, scalar compatibility (`algebraMap_mul_eq_smul`,
   `mul_algebraMap_eq_smul`, `algebraMap_injective`), bundled `normSqForm : QuadraticForm R _`,
   and the sharp unit criterion `isUnit_iff_normSq_isUnit`.
2. **Ring-homomorphism functoriality and field inversion**: `HybridNumber.map` sending
   `f : R →+* S` to `HybridNumber R →+* HybridNumber S`, together with explicit field inversion
   `HybridNumber.inv` over arbitrary fields `K`.
3. **Real hybrid norm and split-quaternion isomorphism**: the multiplicative indefinite real
   hybrid norm `hybridNorm` on `HybridNumber ℝ`, and the characteristic-free `R`-algebra
   isomorphism `toSplitQuaternion : HybridNumber R ≃ₐ[R] SplitQuaternion R` intertwining
   conjugation and the split-signature quadratic form over every commutative ring `R`.
4. **Coordinate homeomorphisms, topological ring structure, and infinite sums**: `equivProd`,
   `equivTuple`, `addEquivProd`, product topology `instTopologicalSpace`, `equivProdHomeomorph`,
   `equivTupleHomeomorph`, `T2Space`, `IsTopologicalAddGroup`, `ContinuousSMul`,
   `IsTopologicalRing`, `ContinuousStar`, and coordinatewise `hasSum_iff` / `summable_iff` /
   `tsum_*`.
5. **Non-vacuity and algebraic witnesses**: noncommutativity (`I_mul_H_ne_H_mul_I`), real
   isotropic zero-divisor (`one_add_H_isotropic_real`), and unit/nilpotent separation over `ℤ`.

## Main declarations

* `QuaternionAlgebra.HybridNumber.normSq_eq_char`, `QuaternionAlgebra.HybridNumber.normSqForm`,
  `QuaternionAlgebra.HybridNumber.isUnit_iff_normSq_isUnit`.
* `QuaternionAlgebra.HybridNumber.map`, `QuaternionAlgebra.HybridNumber.inv`,
  `QuaternionAlgebra.HybridNumber.mul_inv_self`, `QuaternionAlgebra.HybridNumber.inv_mul_self`.
* `QuaternionAlgebra.HybridNumber.hybridNorm`, `QuaternionAlgebra.HybridNumber.hybridNorm_mul`,
  `QuaternionAlgebra.HybridNumber.toSplitQuaternion`,
  `QuaternionAlgebra.HybridNumber.normForm_toSplitQuaternion`.
* `QuaternionAlgebra.HybridNumber.equivProd`, `QuaternionAlgebra.HybridNumber.equivTuple`,
  `QuaternionAlgebra.HybridNumber.equivProdHomeomorph`,
  `QuaternionAlgebra.HybridNumber.equivTupleHomeomorph`,
  `QuaternionAlgebra.HybridNumber.hasSum_iff`, `QuaternionAlgebra.HybridNumber.summable_iff`.

## References

* Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid numbers*,
  arXiv:2405.13074 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace QuaternionAlgebra

namespace HybridNumber

/-! ### 1. Scalar algebra, quadratic norm form, and units -/

section ScalarNormUnits

variable {R : Type*} [CommRing R]

/-- Özdemir character identity
`normSq z = z.re ^ 2 + (z.imI - z.imEps) ^ 2 - z.imEps ^ 2 - z.imH ^ 2`. -/
theorem normSq_eq_char (z : HybridNumber R) :
    normSq z = z.re ^ 2 + (z.imI - z.imEps) ^ 2 - z.imEps ^ 2 - z.imH ^ 2 := by
  simp only [normSq_def]
  ring

@[simp] theorem normSq_zero : normSq (0 : HybridNumber R) = 0 := by
  simp [normSq_def]

@[simp] theorem normSq_one : normSq (1 : HybridNumber R) = 1 := by
  simp [normSq_def]

@[simp] theorem normSq_neg (z : HybridNumber R) : normSq (-z) = normSq z := by
  simp [normSq_def]

@[simp] theorem normSq_algebraMap (r : R) :
    normSq (algebraMap R (HybridNumber R) r) = r ^ 2 := by
  simp [normSq_def]

@[simp] theorem normSq_I : normSq (I : HybridNumber R) = 1 := by
  simp [normSq_def]

@[simp] theorem normSq_eps : normSq (eps : HybridNumber R) = 0 := by
  simp [normSq_def]

@[simp] theorem normSq_H : normSq (H : HybridNumber R) = -1 := by
  simp [normSq_def]

@[simp] theorem normSq_smul (r : R) (z : HybridNumber R) :
    normSq (r • z) = r ^ 2 * normSq z := by
  simp only [normSq_def, smul_re, smul_imI, smul_imEps, smul_imH, smul_eq_mul]
  ring

@[simp] theorem star_I : star (I : HybridNumber R) = -I := by ext <;> simp

@[simp] theorem star_eps : star (eps : HybridNumber R) = -eps := by ext <;> simp

@[simp] theorem star_H : star (H : HybridNumber R) = -H := by ext <;> simp

@[simp] theorem star_algebraMap (r : R) :
    star (algebraMap R (HybridNumber R) r) = algebraMap R (HybridNumber R) r := by
  ext <;> simp

@[simp] theorem star_smul (r : R) (z : HybridNumber R) : star (r • z) = r • star z := by
  ext <;> simp

/-- Left multiplication by `algebraMap R (HybridNumber R) r` equals scalar action `r • z`. -/
theorem algebraMap_mul_eq_smul (r : R) (z : HybridNumber R) :
    algebraMap R (HybridNumber R) r * z = r • z :=
  (Algebra.smul_def r z).symm

/-- Right multiplication by `algebraMap R (HybridNumber R) r` equals scalar action `r • z`. -/
theorem mul_algebraMap_eq_smul (r : R) (z : HybridNumber R) :
    z * algebraMap R (HybridNumber R) r = r • z := by
  rw [← Algebra.commutes, algebraMap_mul_eq_smul]

@[simp] theorem smul_algebraMap (r s : R) :
    r • algebraMap R (HybridNumber R) s = algebraMap R (HybridNumber R) (r * s) := by
  ext <;> simp

/-- The canonical scalar inclusion `algebraMap R (HybridNumber R)` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (HybridNumber R)) := by
  intro r s h
  simpa using congrArg re h

private def twoScalarProdBilin : LinearMap.BilinMap R (HybridNumber R) R :=
  LinearMap.mk₂ R (fun z w ↦ 2 * scalarProd z w)
    (fun z₁ z₂ w ↦ by
      simp only [scalarProd_def, add_re, add_imI, add_imEps, add_imH]
      ring)
    (fun c z w ↦ by
      simp only [scalarProd_def, smul_re, smul_imI, smul_imEps, smul_imH, smul_eq_mul]
      ring)
    (fun z w₁ w₂ ↦ by
      simp only [scalarProd_def, add_re, add_imI, add_imEps, add_imH]
      ring)
    (fun c z w ↦ by
      simp only [scalarProd_def, smul_re, smul_imI, smul_imEps, smul_imH, smul_eq_mul]
      ring)

/-- The indefinite quadratic norm `normSq` bundled as a `QuadraticForm R (HybridNumber R)` over
any commutative ring `R`. -/
@[expose] def normSqForm : QuadraticForm R (HybridNumber R) where
  toFun := normSq
  toFun_smul a z := by rw [normSq_smul, smul_eq_mul, sq]
  exists_companion' := by
    refine ⟨twoScalarProdBilin, fun z w ↦ ?_⟩
    simp only [twoScalarProdBilin, LinearMap.mk₂_apply, normSq_def, scalarProd_def,
      add_re, add_imI, add_imEps, add_imH]
    ring

@[simp] theorem normSqForm_apply (z : HybridNumber R) : normSqForm z = normSq z := rfl

/-- An element `z : HybridNumber R` is a unit if and only if `normSq z` is a unit in `R`. -/
theorem isUnit_iff_normSq_isUnit (z : HybridNumber R) : IsUnit z ↔ IsUnit (normSq z) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨normSq z, normSq (↑(u⁻¹) : HybridNumber R), ?_, ?_⟩, rfl⟩
    · rw [← normSq_mul, ← hu, Units.mul_inv, normSq_one]
    · rw [← normSq_mul, ← hu, Units.inv_mul, normSq_one]
  · rintro ⟨u, hu⟩
    refine ⟨⟨z, ((↑(u⁻¹) : R) • star z), ?_, ?_⟩, rfl⟩
    · rw [Algebra.mul_smul_comm, self_mul_star, smul_algebraMap, ← hu, Units.inv_mul, map_one]
    · rw [Algebra.smul_mul_assoc, star_mul_self, smul_algebraMap, ← hu, Units.inv_mul, map_one]

@[simp] theorem sum_re {ι : Type*} {f : ι → HybridNumber R} (s : Finset ι) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [has, ih]

@[simp] theorem sum_imI {ι : Type*} {f : ι → HybridNumber R} (s : Finset ι) :
    (∑ i ∈ s, f i).imI = ∑ i ∈ s, (f i).imI := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [has, ih]

@[simp] theorem sum_imEps {ι : Type*} {f : ι → HybridNumber R} (s : Finset ι) :
    (∑ i ∈ s, f i).imEps = ∑ i ∈ s, (f i).imEps := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [has, ih]

@[simp] theorem sum_imH {ι : Type*} {f : ι → HybridNumber R} (s : Finset ι) :
    (∑ i ∈ s, f i).imH = ∑ i ∈ s, (f i).imH := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [has, ih]

end ScalarNormUnits

/-! ### 2. Functoriality and field inversion -/

section Functoriality

/-- Ring homomorphism `HybridNumber R →+* HybridNumber S` induced coordinatewise by a ring
homomorphism `f : R →+* S`. -/
@[expose] def map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    HybridNumber R →+* HybridNumber S where
  toFun z := ⟨f z.re, f z.imI, f z.imEps, f z.imH⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

theorem map_def {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : HybridNumber R) :
    map f z = ⟨f z.re, f z.imI, f z.imEps, f z.imH⟩ := rfl

@[simp] theorem map_re {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : HybridNumber R) : (map f z).re = f z.re := rfl

@[simp] theorem map_imI {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : HybridNumber R) : (map f z).imI = f z.imI := rfl

@[simp] theorem map_imEps {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : HybridNumber R) : (map f z).imEps = f z.imEps := rfl

@[simp] theorem map_imH {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : HybridNumber R) : (map f z).imH = f z.imH := rfl

@[simp] theorem map_algebraMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    map f (algebraMap R (HybridNumber R) r) = algebraMap S (HybridNumber S) (f r) := by
  ext <;> simp

@[simp] theorem map_I {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (I : HybridNumber R) = I := by ext <;> simp

@[simp] theorem map_eps {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (eps : HybridNumber R) = eps := by ext <;> simp

@[simp] theorem map_H {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (H : HybridNumber R) = H := by ext <;> simp

@[simp] theorem map_smul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : R) (z : HybridNumber R) : map f (c • z) = f c • map f z := by
  ext <;> simp

@[simp] theorem map_star {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : HybridNumber R) : map f (star z) = star (map f z) := by
  ext <;> simp

@[simp] theorem map_normSq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : HybridNumber R) : normSq (map f z) = f (normSq z) := by
  simp only [normSq_def, map_re, map_imI, map_imEps, map_imH, map_sub, map_add, map_pow, map_mul,
    map_ofNat]

@[simp] theorem map_id {R : Type*} [CommRing R] :
    map (RingHom.id R) = RingHom.id (HybridNumber R) := by
  ext z <;> simp

theorem map_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    map (g.comp f) = (map g).comp (map f) := by
  ext z <;> simp

end Functoriality

section FieldInv

variable {K : Type*} [Field K]

/-- Multiplicative inverse `(normSq z)⁻¹ • star z` on `HybridNumber K` over a field `K`
(totalized to `0` on the null cone `normSq z = 0`). -/
@[expose] def inv (z : HybridNumber K) : HybridNumber K :=
  (normSq z)⁻¹ • star z

theorem inv_def (z : HybridNumber K) : inv z = (normSq z)⁻¹ • star z := rfl

/-- Right inverse `z * inv z = 1` when `normSq z ≠ 0`. -/
theorem mul_inv_self {z : HybridNumber K} (hz : normSq z ≠ 0) : z * inv z = 1 := by
  rw [inv_def, Algebra.mul_smul_comm, self_mul_star, smul_algebraMap, inv_mul_cancel₀ hz, map_one]

/-- Left inverse `inv z * z = 1` when `normSq z ≠ 0`. -/
theorem inv_mul_self {z : HybridNumber K} (hz : normSq z ≠ 0) : inv z * z = 1 := by
  rw [inv_def, Algebra.smul_mul_assoc, star_mul_self, smul_algebraMap, inv_mul_cancel₀ hz, map_one]

theorem inv_eq_zero_of_normSq_eq_zero {z : HybridNumber K} (hz : normSq z = 0) : inv z = 0 := by
  rw [inv_def, hz, inv_zero, zero_smul]

@[simp] theorem inv_zero : inv (0 : HybridNumber K) = 0 :=
  inv_eq_zero_of_normSq_eq_zero normSq_zero

@[simp] theorem inv_one : inv (1 : HybridNumber K) = 1 := by
  rw [inv_def, normSq_one, _root_.inv_one, one_smul, star_one]

theorem normSq_inv {z : HybridNumber K} (hz : normSq z ≠ 0) :
    normSq (inv z) = (normSq z)⁻¹ := by
  rw [inv_def, normSq_smul, normSq_star, inv_pow, sq]
  field_simp [hz]

end FieldInv

/-! ### 3. Real hybrid norm and split-quaternion algebra isomorphism -/

section RealNorm

/-- Real hybrid norm `‖z‖_𝕂 = √|normSq z|` on `HybridNumber ℝ`. -/
@[expose] noncomputable def hybridNorm (z : HybridNumber ℝ) : ℝ := Real.sqrt |normSq z|

theorem hybridNorm_def (z : HybridNumber ℝ) : hybridNorm z = Real.sqrt |normSq z| := rfl

theorem hybridNorm_nonneg (z : HybridNumber ℝ) : 0 ≤ hybridNorm z := Real.sqrt_nonneg _

@[simp] theorem hybridNorm_sq (z : HybridNumber ℝ) : hybridNorm z ^ 2 = |normSq z| :=
  Real.sq_sqrt (abs_nonneg _)

@[simp] theorem hybridNorm_zero : hybridNorm 0 = 0 := by simp [hybridNorm_def]

@[simp] theorem hybridNorm_one : hybridNorm 1 = 1 := by simp [hybridNorm_def]

@[simp] theorem hybridNorm_neg (z : HybridNumber ℝ) : hybridNorm (-z) = hybridNorm z := by
  simp [hybridNorm_def]

@[simp] theorem hybridNorm_star (z : HybridNumber ℝ) : hybridNorm (star z) = hybridNorm z := by
  simp [hybridNorm_def]

@[simp] theorem hybridNorm_smul (c : ℝ) (z : HybridNumber ℝ) :
    hybridNorm (c • z) = |c| * hybridNorm z := by
  rw [hybridNorm_def, normSq_smul, abs_mul, abs_sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, hybridNorm_def]

/-- Multiplicativity of the real hybrid norm: `hybridNorm (z * w) = hybridNorm z * hybridNorm w`. -/
theorem hybridNorm_mul (z w : HybridNumber ℝ) :
    hybridNorm (z * w) = hybridNorm z * hybridNorm w := by
  rw [hybridNorm_def, normSq_mul, abs_mul, Real.sqrt_mul (abs_nonneg _), hybridNorm_def,
    hybridNorm_def]

@[simp] theorem hybridNorm_algebraMap (r : ℝ) :
    hybridNorm (algebraMap ℝ (HybridNumber ℝ) r) = |r| := by
  have h : algebraMap ℝ (HybridNumber ℝ) r = r • (1 : HybridNumber ℝ) := by ext <;> simp
  rw [h, hybridNorm_smul, hybridNorm_one, mul_one]

end RealNorm

section SplitQuaternionEquiv

variable {R : Type*} [CommRing R]

/-- Characteristic-free `R`-algebra isomorphism `HybridNumber R ≃ₐ[R] SplitQuaternion R`
sending `(a, b, c, d) ↦ (a, b - c, -c, d)` (`I ↦ i`, `eps ↦ -i - j`, `H ↦ k`), valid over
every commutative ring `R`. -/
@[expose] def toSplitQuaternion : HybridNumber R ≃ₐ[R] SplitQuaternion R where
  toFun z := ⟨z.re, z.imI - z.imEps, -z.imEps, z.imH⟩
  invFun q := ⟨q.re, q.imI - q.imJ, -q.imJ, q.imK⟩
  left_inv z := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' z w := by
    ext
    · simp only [SplitQuaternion.re_mul, mul_re]; ring
    · simp only [SplitQuaternion.imI_mul, mul_imI, mul_imEps]; ring
    · simp only [SplitQuaternion.imJ_mul, mul_imEps]; ring
    · simp only [SplitQuaternion.imK_mul, mul_imH]; ring
  map_add' z w := by ext <;> simp [sub_eq_add_neg] <;> ring
  map_smul' r z := by ext <;> simp [mul_sub]

@[simp] theorem toSplitQuaternion_re (z : HybridNumber R) :
    (toSplitQuaternion z).re = z.re := rfl

@[simp] theorem toSplitQuaternion_imI (z : HybridNumber R) :
    (toSplitQuaternion z).imI = z.imI - z.imEps := rfl

@[simp] theorem toSplitQuaternion_imJ (z : HybridNumber R) :
    (toSplitQuaternion z).imJ = -z.imEps := rfl

@[simp] theorem toSplitQuaternion_imK (z : HybridNumber R) :
    (toSplitQuaternion z).imK = z.imH := rfl

@[simp] theorem toSplitQuaternion_symm_re (q : SplitQuaternion R) :
    (toSplitQuaternion.symm q).re = q.re := rfl

@[simp] theorem toSplitQuaternion_symm_imI (q : SplitQuaternion R) :
    (toSplitQuaternion.symm q).imI = q.imI - q.imJ := rfl

@[simp] theorem toSplitQuaternion_symm_imEps (q : SplitQuaternion R) :
    (toSplitQuaternion.symm q).imEps = -q.imJ := rfl

@[simp] theorem toSplitQuaternion_symm_imH (q : SplitQuaternion R) :
    (toSplitQuaternion.symm q).imH = q.imK := rfl

@[simp] theorem toSplitQuaternion_I :
    toSplitQuaternion (I : HybridNumber R) = SplitQuaternion.i := by
  ext <;> simp

@[simp] theorem toSplitQuaternion_eps :
    toSplitQuaternion (eps : HybridNumber R) = -SplitQuaternion.i - SplitQuaternion.j := by
  ext <;> simp

@[simp] theorem toSplitQuaternion_H :
    toSplitQuaternion (H : HybridNumber R) = SplitQuaternion.k := by
  ext <;> simp

@[simp] theorem toSplitQuaternion_star (z : HybridNumber R) :
    toSplitQuaternion (star z) = star (toSplitQuaternion z) := by
  ext <;> simp [sub_eq_add_neg]
  ring

@[simp] theorem normForm_toSplitQuaternion (z : HybridNumber R) :
    QuaternionAlgebra.normForm (-1) 0 1 (toSplitQuaternion z) = normSq z := by
  rw [SplitQuaternion.normForm_apply_eq, normSq_def]
  simp only [toSplitQuaternion_re, toSplitQuaternion_imI, toSplitQuaternion_imJ,
    toSplitQuaternion_imK]
  ring

@[simp] theorem normSq_toSplitQuaternion_symm (q : SplitQuaternion R) :
    normSq (toSplitQuaternion.symm q) = QuaternionAlgebra.normForm (-1) 0 1 q := by
  rw [SplitQuaternion.normForm_apply_eq, normSq_def]
  simp only [toSplitQuaternion_symm_re, toSplitQuaternion_symm_imI,
    toSplitQuaternion_symm_imEps, toSplitQuaternion_symm_imH]
  ring

end SplitQuaternionEquiv

/-! ### 4. Coordinate equivalences, product topology, and infinite sums -/

section TopologyAndSums

/-- Equivalence between `HybridNumber R` and `R × R × R × R`. -/
@[expose] def equivProd {R : Type*} : HybridNumber R ≃ R × R × R × R where
  toFun z := (z.re, z.imI, z.imEps, z.imH)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivProd_apply {R : Type*} (z : HybridNumber R) :
    equivProd z = (z.re, z.imI, z.imEps, z.imH) := rfl

@[simp] theorem equivProd_symm_apply {R : Type*} (p : R × R × R × R) :
    equivProd.symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- Equivalence between `HybridNumber R` and `Fin 4 → R`. -/
@[expose] def equivTuple {R : Type*} : HybridNumber R ≃ (Fin 4 → R) where
  toFun z := ![z.re, z.imI, z.imEps, z.imH]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

@[simp] theorem equivTuple_apply {R : Type*} (z : HybridNumber R) :
    equivTuple z = ![z.re, z.imI, z.imEps, z.imH] := rfl

@[simp] theorem equivTuple_symm_apply {R : Type*} (v : Fin 4 → R) :
    equivTuple.symm v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

/-- Additive equivalence between `HybridNumber R` and `R × R × R × R`. -/
@[expose] def addEquivProd {R : Type*} [Add R] : HybridNumber R ≃+ R × R × R × R where
  toEquiv := equivProd
  map_add' _ _ := rfl

@[simp] theorem addEquivProd_apply {R : Type*} [Add R] (z : HybridNumber R) :
    addEquivProd z = (z.re, z.imI, z.imEps, z.imH) := rfl

@[simp] theorem addEquivProd_symm_apply {R : Type*} [Add R] (p : R × R × R × R) :
    addEquivProd.symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- Product topology on `HybridNumber R` induced from `R × R × R × R`. -/
instance instTopologicalSpace {R : Type*} [TopologicalSpace R] :
    TopologicalSpace (HybridNumber R) :=
  TopologicalSpace.induced equivProd inferInstance

theorem isInducing_equivProd {R : Type*} [TopologicalSpace R] :
    Topology.IsInducing (equivProd (R := R)) :=
  ⟨rfl⟩

/-- Homeomorphism `HybridNumber R ≃ₜ R × R × R × R`. -/
@[expose] def equivProdHomeomorph {R : Type*} [TopologicalSpace R] :
    HybridNumber R ≃ₜ R × R × R × R where
  toEquiv := equivProd
  continuous_toFun := isInducing_equivProd.continuous
  continuous_invFun := isInducing_equivProd.continuous_iff.mpr continuous_id

@[simp] theorem equivProdHomeomorph_apply {R : Type*} [TopologicalSpace R]
    (z : HybridNumber R) : equivProdHomeomorph z = (z.re, z.imI, z.imEps, z.imH) := rfl

@[simp] theorem equivProdHomeomorph_symm_apply {R : Type*} [TopologicalSpace R]
    (p : R × R × R × R) : equivProdHomeomorph.symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

@[continuity, fun_prop]
theorem continuous_re {R : Type*} [TopologicalSpace R] :
    Continuous (re : HybridNumber R → R) :=
  continuous_fst.comp isInducing_equivProd.continuous

@[continuity, fun_prop]
theorem continuous_imI {R : Type*} [TopologicalSpace R] :
    Continuous (imI : HybridNumber R → R) :=
  continuous_fst.comp (continuous_snd.comp isInducing_equivProd.continuous)

@[continuity, fun_prop]
theorem continuous_imEps {R : Type*} [TopologicalSpace R] :
    Continuous (imEps : HybridNumber R → R) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp isInducing_equivProd.continuous))

@[continuity, fun_prop]
theorem continuous_imH {R : Type*} [TopologicalSpace R] :
    Continuous (imH : HybridNumber R → R) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp isInducing_equivProd.continuous))

/-- Continuity into `HybridNumber R` is equivalent to continuity of all four coordinates. -/
theorem continuous_iff {X R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → HybridNumber R} :
    Continuous f ↔
      Continuous (fun x ↦ (f x).re) ∧
      Continuous (fun x ↦ (f x).imI) ∧
      Continuous (fun x ↦ (f x).imEps) ∧
      Continuous (fun x ↦ (f x).imH) := by
  rw [isInducing_equivProd.continuous_iff]
  simp only [Function.comp_def, equivProd_apply]
  refine ⟨fun h ↦ ⟨continuous_fst.comp h, continuous_fst.comp (continuous_snd.comp h),
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp h)),
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp h))⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩
  exact h0.prodMk (h1.prodMk (h2.prodMk h3))

/-- Homeomorphism `HybridNumber R ≃ₜ (Fin 4 → R)`. -/
@[expose] def equivTupleHomeomorph {R : Type*} [TopologicalSpace R] :
    HybridNumber R ≃ₜ (Fin 4 → R) where
  toEquiv := equivTuple
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_re
    · exact continuous_imI
    · exact continuous_imEps
    · exact continuous_imH
  continuous_invFun := continuous_iff.mpr
    ⟨continuous_apply 0, continuous_apply 1, continuous_apply 2, continuous_apply 3⟩

@[simp] theorem equivTupleHomeomorph_apply {R : Type*} [TopologicalSpace R]
    (z : HybridNumber R) : equivTupleHomeomorph z = ![z.re, z.imI, z.imEps, z.imH] := rfl

@[simp] theorem equivTupleHomeomorph_symm_apply {R : Type*} [TopologicalSpace R]
    (v : Fin 4 → R) : equivTupleHomeomorph.symm v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

@[continuity, fun_prop]
theorem continuous_algebraMap {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (algebraMap R (HybridNumber R)) :=
  continuous_iff.mpr ⟨continuous_id, continuous_const, continuous_const, continuous_const⟩

instance instT2Space {R : Type*} [TopologicalSpace R] [T2Space R] :
    T2Space (HybridNumber R) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_equivProd, equivProd.injective⟩

instance instContinuousAdd {R : Type*} [Add R] [TopologicalSpace R] [ContinuousAdd R] :
    ContinuousAdd (HybridNumber R) :=
  ⟨continuous_iff.mpr
    ⟨(continuous_re.comp continuous_fst).add (continuous_re.comp continuous_snd),
      (continuous_imI.comp continuous_fst).add (continuous_imI.comp continuous_snd),
      (continuous_imEps.comp continuous_fst).add (continuous_imEps.comp continuous_snd),
      (continuous_imH.comp continuous_fst).add (continuous_imH.comp continuous_snd)⟩⟩

instance instContinuousNeg {R : Type*} [Neg R] [TopologicalSpace R] [ContinuousNeg R] :
    ContinuousNeg (HybridNumber R) :=
  ⟨continuous_iff.mpr
    ⟨continuous_re.neg, continuous_imI.neg, continuous_imEps.neg, continuous_imH.neg⟩⟩

instance instIsTopologicalAddGroup {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalAddGroup R] :
    IsTopologicalAddGroup (HybridNumber R) where

instance instContinuousSMul {R : Type*} [SMul R R] [TopologicalSpace R] [ContinuousSMul R R] :
    ContinuousSMul R (HybridNumber R) :=
  ⟨continuous_iff.mpr
    ⟨continuous_fst.smul (continuous_re.comp continuous_snd),
      continuous_fst.smul (continuous_imI.comp continuous_snd),
      continuous_fst.smul (continuous_imEps.comp continuous_snd),
      continuous_fst.smul (continuous_imH.comp continuous_snd)⟩⟩

instance instContinuousMul {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    ContinuousMul (HybridNumber R) := by
  refine ⟨continuous_iff.mpr ?_⟩
  simp only [mul_re, mul_imI, mul_imEps, mul_imH]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop

instance instIsTopologicalRing {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    IsTopologicalRing (HybridNumber R) where

instance instContinuousStar {R : Type*} [Neg R] [TopologicalSpace R] [ContinuousNeg R] :
    ContinuousStar (HybridNumber R) :=
  ⟨continuous_iff.mpr
    ⟨continuous_re, continuous_imI.neg, continuous_imEps.neg, continuous_imH.neg⟩⟩

section InfiniteSums

variable {ι R : Type*} [CommRing R] [TopologicalSpace R]

/-- `HasSum` in `HybridNumber R` holds if and only if it holds in all four coordinates. -/
theorem hasSum_iff {f : ι → HybridNumber R} {a : HybridNumber R} :
    HasSum f a ↔
      HasSum (fun i ↦ (f i).re) a.re ∧
      HasSum (fun i ↦ (f i).imI) a.imI ∧
      HasSum (fun i ↦ (f i).imEps) a.imEps ∧
      HasSum (fun i ↦ (f i).imH) a.imH := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [HasSum, Function.comp_def, sum_re] using continuous_re.continuousAt.tendsto.comp h
    · simpa [HasSum, Function.comp_def, sum_imI] using continuous_imI.continuousAt.tendsto.comp h
    · simpa [HasSum, Function.comp_def, sum_imEps] using
        continuous_imEps.continuousAt.tendsto.comp h
    · simpa [HasSum, Function.comp_def, sum_imH] using continuous_imH.continuousAt.tendsto.comp h
  · rintro ⟨h0, h1, h2, h3⟩
    rw [HasSum, isInducing_equivProd.tendsto_nhds_iff]
    simp only [Function.comp_def, equivProd_apply, sum_re, sum_imI, sum_imEps, sum_imH]
    exact h0.prodMk_nhds (h1.prodMk_nhds (h2.prodMk_nhds h3))

/-- `Summable` in `HybridNumber R` holds if and only if all four coordinate families are
summable. -/
theorem summable_iff {f : ι → HybridNumber R} :
    Summable f ↔
      Summable (fun i ↦ (f i).re) ∧
      Summable (fun i ↦ (f i).imI) ∧
      Summable (fun i ↦ (f i).imEps) ∧
      Summable (fun i ↦ (f i).imH) := by
  constructor
  · rintro ⟨a, ha⟩
    rcases hasSum_iff.mp ha with ⟨h0, h1, h2, h3⟩
    exact ⟨⟨a.re, h0⟩, ⟨a.imI, h1⟩, ⟨a.imEps, h2⟩, ⟨a.imH, h3⟩⟩
  · rintro ⟨⟨a0, h0⟩, ⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩⟩
    exact ⟨⟨a0, a1, a2, a3⟩, hasSum_iff.mpr ⟨h0, h1, h2, h3⟩⟩

section TSum

variable [T2Space R]

theorem tsum_re {f : ι → HybridNumber R} (hf : Summable f) :
    (∑' i, f i).re = ∑' i, (f i).re :=
  (hasSum_iff.mp hf.hasSum).1.tsum_eq.symm

theorem tsum_imI {f : ι → HybridNumber R} (hf : Summable f) :
    (∑' i, f i).imI = ∑' i, (f i).imI :=
  (hasSum_iff.mp hf.hasSum).2.1.tsum_eq.symm

theorem tsum_imEps {f : ι → HybridNumber R} (hf : Summable f) :
    (∑' i, f i).imEps = ∑' i, (f i).imEps :=
  (hasSum_iff.mp hf.hasSum).2.2.1.tsum_eq.symm

theorem tsum_imH {f : ι → HybridNumber R} (hf : Summable f) :
    (∑' i, f i).imH = ∑' i, (f i).imH :=
  (hasSum_iff.mp hf.hasSum).2.2.2.tsum_eq.symm

end TSum

end InfiniteSums

end TopologyAndSums

/-! ### 5. Non-vacuity and algebraic witnesses -/

section Witnesses

/-- Noncommutativity witness over `ℤ`: `I * H ≠ H * I`. -/
theorem I_mul_H_ne_H_mul_I : (I : HybridNumber ℤ) * H ≠ H * I := by
  intro heq
  have him := congrArg imI heq
  simp at him

/-- Real isotropic zero-divisor and non-unit witness: `1 + H ≠ 0`, `normSq (1 + H) = 0`,
`(1 + H) * (1 - H) = 0`, and `¬ IsUnit (1 + H)`. -/
theorem one_add_H_isotropic_real :
    (1 + (H : HybridNumber ℝ)) ≠ 0 ∧
      normSq (1 + (H : HybridNumber ℝ)) = 0 ∧
      (1 + (H : HybridNumber ℝ)) * (1 - H) = 0 ∧
      ¬ IsUnit (1 + (H : HybridNumber ℝ)) := by
  have hne : (1 + (H : HybridNumber ℝ)) ≠ 0 := by
    intro h
    have hre := congrArg re h
    simp at hre
  have hnorm : normSq (1 + (H : HybridNumber ℝ)) = 0 := by
    simp [normSq_def]
  have hmul : (1 + (H : HybridNumber ℝ)) * (1 - H) = 0 := by
    ext <;> simp
  have hnu : ¬ IsUnit (1 + (H : HybridNumber ℝ)) := by
    rw [isUnit_iff_normSq_isUnit, hnorm]
    exact not_isUnit_zero
  exact ⟨hne, hnorm, hmul, hnu⟩

/-- Separation of non-scalar unit (`I`) and nonzero nilpotent non-unit (`eps`) over `ℤ`. -/
theorem exists_unit_and_nonunit_witness :
    IsUnit (I : HybridNumber ℤ) ∧
      ¬ IsUnit (eps : HybridNumber ℤ) ∧
      (eps : HybridNumber ℤ) ≠ 0 ∧
      (eps : HybridNumber ℤ) ^ 2 = 0 := by
  refine ⟨(isUnit_iff_normSq_isUnit _).mpr (by simp), ?_, ?_, ?_⟩
  · rw [isUnit_iff_normSq_isUnit, normSq_eps]
    exact not_isUnit_zero
  · intro h
    have he := congrArg imEps h
    simp at he
  · rw [sq, eps_mul_eps]

end Witnesses

end HybridNumber

end QuaternionAlgebra
