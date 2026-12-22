module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Idempotents.CleanExchange
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic

import PaperLib.RingTheory.Jacobson.Quotient
import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.ZMod.LocalRing

/-!
# Bleached Rings, Triangular Matrix Idempotent Lifting, and Chen's Strongly J-Clean Theorem

This module develops bleached rings (`Ring.IsBleached`), unit and Jacobson-radical criteria for the
upper-triangular matrix subring `Matrix.upperTriangularSubring (Fin n) R`, Borooah–Diesl–Dorsey's
idempotent workhorse lemma and diagonal lifting theorem (Borooah–Diesl–Dorsey 2007, Lemmas 6 & 7),
Chen's strongly J-clean triangular matrix theorem (Chen 2010, Theorem 4.4), and nontrivial
commutative and noncommutative witnesses:

1. **Bleached rings (`Ring.IsBleached`)**: for `a, b : R`, `Ring.leftMulSubRightMul a b : R →+ R`
   is the additive endomorphism `x ↦ a * x - x * b`. A ring `R` is bleached if both
   `leftMulSubRightMul a b` and `leftMulSubRightMul b a` are surjective whenever `IsUnit a` and
   `b ∈ Ring.jacobson R`. The class is invariant under ring equivalences
   (`RingEquiv.isBleached_iff`) and contains all commutative rings (`CommRing.toIsBleached`), all
   rings with nil Jacobson radical (`Ring.isBleached_of_forall_isNilpotent`), and all rings in which
   every element of `Ring.jacobson R` has a positive power in `Subring.center R`
   (`Ring.isBleached_of_forall_pow_mem_center`).
2. **Units, Jacobson radical, and order-connected interval embeddings for `T_n(R)`**: an upper
   triangular matrix `M : Matrix.upperTriangularSubring ι R` is a two-sided unit in `T_n(R)` iff
   every diagonal entry `M.1 i i` is a unit in `R` (`Matrix.isUnit_upperTriangularSubring_iff`),
   and lies in `Ring.jacobson (Matrix.upperTriangularSubring ι R)` iff every `M.1 i i` lies in
   `Ring.jacobson R` (`Matrix.mem_jacobson_upperTriangularSubring_iff`). The embedding
   `Matrix.intervalEmb` has order-connected range (`Matrix.ordConnected_range_intervalEmb`) for
   `IsUpperTriangular.submatrix_mul`.
3. **Borooah–Diesl–Dorsey idempotent lifting**: the characteristic-free four-case corner analysis
   (`Matrix.upperTriangularSubring.idempotent_workhorse`) and offset-by-offset lifting of commuting
   idempotents from prescribed diagonal entries `eDiag : Fin n → {0, 1}`
   (`Matrix.upperTriangularSubring.exists_idempotent_commute_of_diag`).
4. **Chen's strongly J-clean triangular matrix theorem**: whenever `R` is a bleached local ring with
   `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)`, every matrix `A : T_n(R)` decomposes as
   `E + (A - E)` with `IsIdempotentElem E`, `Commute A E`, and `A - E ∈ Ring.jacobson T_n(R)`
   (`IsLocalRing.exists_commuting_idempotent_sub_mem_jacobson_upperTriangularSubring`), so
   `T_n(R)` is strongly clean
   (`IsLocalRing.isStronglyCleanRing_upperTriangularSubring_of_quotient_equiv_zmod_two`).
5. **Nontrivial positive and separation witnesses**: `ZMod 4` is bleached (`ZMod.isBleached_four`)
   and `T_3(ZMod 4)` is strongly clean
   (`IsLocalRing.isStronglyCleanRing_upperTriangularSubring_fin_three_zmod_four`); the
   noncommutative dual numbers `DualNumber (Quaternion ℝ)` are bleached with nonzero Jacobson
   radical (`DualNumber.isBleached_quaternion_real`); and `ZMod 3` shows that the residue-field
   condition `R ⧸ Ring.jacobson R ≃+* ZMod 2` cannot be omitted in Chen's theorem
   (`ZMod.bleached_local_not_stronglyJClean_three`).

## Main declarations

* `Ring.leftMulSubRightMul`, `Ring.leftMulSubRightMul_def`, `Ring.leftMulSubRightMul_apply`,
  `Ring.IsBleached`, `Ring.isBleached_def`, `Ring.isBleached_iff`, `RingEquiv.isBleached_iff`,
  `CommRing.toIsBleached`, `Ring.isBleached_of_forall_isNilpotent`,
  `Ring.isBleached_of_forall_pow_mem_center`.
* `Matrix.isUnit_upperTriangularSubring_iff`, `Matrix.mem_jacobson_upperTriangularSubring_iff`,
  `Matrix.intervalEmb`, `Matrix.intervalEmb_def`, `Matrix.intervalEmb_apply_val`,
  `Matrix.intervalEmb_zero`, `Matrix.intervalEmb_last`, `Matrix.strictMono_intervalEmb`,
  `Matrix.range_intervalEmb`, `Matrix.ordConnected_range_intervalEmb`.
* `Matrix.upperTriangularSubring.idempotent_workhorse`,
  `Matrix.upperTriangularSubring.exists_idempotent_commute_of_diag`.
* `Ring.isStronglyCleanElem_of_isIdempotentElem_sub_mem_jacobson`,
  `IsLocalRing.exists_commuting_idempotent_sub_mem_jacobson_upperTriangularSubring`,
  `IsLocalRing.isStronglyCleanRing_upperTriangularSubring_of_quotient_equiv_zmod_two`.
* `ZMod.isBleached_four`, `DualNumber.mem_jacobson_iff`,
  `DualNumber.isBleached_quaternion_real`,
  `IsLocalRing.isStronglyCleanRing_upperTriangularSubring_fin_three_zmod_four`,
  `ZMod.bleached_local_not_stronglyJClean_three`.

## References

* G. Borooah, A. J. Diesl, and T. J. Dorsey, *Strongly clean triangular matrix rings over local
  rings*, Journal of Algebra 312 (2007), no. 2, 773–797.
* H. Chen, *On strongly J-clean rings*, Communications in Algebra 38 (2010), no. 10, 3790–3804.
* Arash Javan, Ahmad Moussavi, Peter Danchev, *Generalizing Semi-$n$-Potent Rings*,
  arXiv:2501.14632 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Bleached rings and standard families -/

namespace Ring

section BleachedDefs

variable {R : Type*} [Ring R]

/-- The additive group endomorphism `x ↦ a * x - x * b` on a ring `R`. -/
def leftMulSubRightMul (a b : R) : R →+ R where
  toFun x := a * x - x * b
  map_zero' := by simp
  map_add' x y := by noncomm_ring

/-- Definitional unfolding of `Ring.leftMulSubRightMul`. -/
theorem leftMulSubRightMul_def (a b : R) :
    ⇑(leftMulSubRightMul a b) = fun x ↦ a * x - x * b :=
  rfl

/-- Pointwise evaluation of `Ring.leftMulSubRightMul`. -/
@[simp, grind =]
theorem leftMulSubRightMul_apply (a b x : R) :
    leftMulSubRightMul a b x = a * x - x * b :=
  rfl

variable (R) in
/-- A ring `R` is *bleached* if for every two-sided unit `a : R` and every Jacobson-radical
element `b ∈ Ring.jacobson R`, both additive endomorphisms `x ↦ a * x - x * b` and
`x ↦ b * x - x * a` are surjective. -/
class IsBleached : Prop where
  /-- Both `Ring.leftMulSubRightMul a b` and `Ring.leftMulSubRightMul b a` are surjective whenever
  `IsUnit a` and `b ∈ Ring.jacobson R`. -/
  surjective_leftMulSubRightMul :
    ∀ ⦃a b : R⦄, IsUnit a → b ∈ Ring.jacobson R →
      Function.Surjective (leftMulSubRightMul a b) ∧
        Function.Surjective (leftMulSubRightMul b a)

variable (R) in
/-- Unfolded characterization of `Ring.IsBleached`. -/
theorem isBleached_def :
    IsBleached R ↔
      ∀ ⦃a b : R⦄, IsUnit a → b ∈ Ring.jacobson R →
        Function.Surjective (leftMulSubRightMul a b) ∧
          Function.Surjective (leftMulSubRightMul b a) :=
  ⟨fun h ↦ h.surjective_leftMulSubRightMul, fun h ↦ ⟨h⟩⟩

/-- Logical equivalence for `Ring.IsBleached`. -/
theorem isBleached_iff :
    IsBleached R ↔
      ∀ ⦃a b : R⦄, IsUnit a → b ∈ Ring.jacobson R →
        Function.Surjective (leftMulSubRightMul a b) ∧
          Function.Surjective (leftMulSubRightMul b a) :=
  isBleached_def R

end BleachedDefs

end Ring

namespace RingEquiv

private lemma isBleached_of {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    [Ring.IsBleached R] : Ring.IsBleached S := by
  refine ⟨fun a b ha hb ↦ ?_⟩
  have ha' : IsUnit (e.symm a) := ha.map e.symm
  have hb' : e.symm b ∈ Ring.jacobson R := Ring.le_comap_jacobson (e.symm : S →+* R) hb
  obtain ⟨h1, h2⟩ := Ring.IsBleached.surjective_leftMulSubRightMul ha' hb'
  constructor
  · intro v
    obtain ⟨x, hx⟩ := h1 (e.symm v)
    refine ⟨e x, ?_⟩
    have hx' := congrArg e hx
    simpa [Ring.leftMulSubRightMul_apply] using hx'
  · intro v
    obtain ⟨x, hx⟩ := h2 (e.symm v)
    refine ⟨e x, ?_⟩
    have hx' := congrArg e hx
    simpa [Ring.leftMulSubRightMul_apply] using hx'

/-- Being bleached is invariant under ring equivalences. -/
theorem isBleached_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsBleached R ↔ Ring.IsBleached S :=
  ⟨fun _ ↦ isBleached_of e, fun _ ↦ isBleached_of e.symm⟩

end RingEquiv

namespace CommRing

/-- Every commutative ring is bleached: if `a` is a unit and `b ∈ Ring.jacobson R`, then `a - b`
is a unit, so both `x ↦ (a - b) * x` and `x ↦ -(a - b) * x` are surjective. -/
instance (priority := 100) toIsBleached (R : Type*) [CommRing R] : Ring.IsBleached R where
  surjective_leftMulSubRightMul := by
    rintro a b ⟨u, rfl⟩ hb
    have h1b : IsUnit (1 + (-(↑u⁻¹ : R)) * b) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hb (-(↑u⁻¹ : R))
    have hsub_eq : (u : R) - b = (u : R) * (1 + (-(↑u⁻¹ : R)) * b) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_neg, u.mul_inv, neg_one_mul, ← sub_eq_add_neg]
    obtain ⟨w, hw⟩ := hsub_eq ▸ u.isUnit.mul h1b
    constructor
    · intro v
      refine ⟨↑w⁻¹ * v, ?_⟩
      rw [Ring.leftMulSubRightMul_apply, mul_comm (↑w⁻¹ * v) b, ← sub_mul, ← hw,
        ← mul_assoc, w.mul_inv, one_mul]
    · intro v
      refine ⟨-(↑w⁻¹ * v), ?_⟩
      have hba : b * (-(↑w⁻¹ * v)) - (-(↑w⁻¹ * v)) * (u : R) = ((u : R) - b) * (↑w⁻¹ * v) := by
        ring
      rw [Ring.leftMulSubRightMul_apply, hba, ← hw, ← mul_assoc, w.mul_inv, one_mul]

end CommRing

namespace Ring

section BleachedFamilies

variable {R : Type*} [Ring R]

/-- Every ring in which every element of `Ring.jacobson R` is nilpotent is bleached. -/
theorem isBleached_of_forall_isNilpotent
    (hnil : ∀ b ∈ Ring.jacobson R, IsNilpotent b) : IsBleached R where
  surjective_leftMulSubRightMul := by
    rintro a b ⟨u, rfl⟩ hb
    obtain ⟨m, hm⟩ := hnil b hb
    constructor
    · intro v
      refine ⟨∑ k ∈ Finset.range m, (↑u⁻¹ : R) ^ (k + 1) * v * b ^ k, ?_⟩
      let f : ℕ → R := fun k ↦ (↑u⁻¹ : R) ^ k * v * b ^ k
      have hleft :
          (u : R) * ∑ k ∈ Finset.range m, (↑u⁻¹ : R) ^ (k + 1) * v * b ^ k =
            ∑ k ∈ Finset.range m, f k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f, pow_succ', ← mul_assoc, u.mul_inv, one_mul]
      have hright :
          (∑ k ∈ Finset.range m, (↑u⁻¹ : R) ^ (k + 1) * v * b ^ k) * b =
            ∑ k ∈ Finset.range m, f (k + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f, mul_assoc, ← pow_succ]
      rw [leftMulSubRightMul_apply, hleft, hright, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub']
      simp [f, hm]
    · intro v
      refine ⟨-∑ k ∈ Finset.range m, b ^ k * v * (↑u⁻¹ : R) ^ (k + 1), ?_⟩
      let g : ℕ → R := fun k ↦ b ^ k * v * (↑u⁻¹ : R) ^ k
      have hleft :
          b * (-∑ k ∈ Finset.range m, b ^ k * v * (↑u⁻¹ : R) ^ (k + 1)) =
            -∑ k ∈ Finset.range m, g (k + 1) := by
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [g, ← mul_assoc, ← pow_succ']
      have hright :
          (-∑ k ∈ Finset.range m, b ^ k * v * (↑u⁻¹ : R) ^ (k + 1)) * (u : R) =
            -∑ k ∈ Finset.range m, g k := by
        rw [neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [g, pow_succ, mul_assoc, u.inv_mul, mul_one]
      rw [leftMulSubRightMul_apply, hleft, hright, neg_sub_neg, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub']
      simp [g, hm]

/-- Every ring in which every element of `Ring.jacobson R` has a positive power in
`Subring.center R` is bleached. -/
theorem isBleached_of_forall_pow_mem_center
    (hpow : ∀ b ∈ Ring.jacobson R, ∃ m : ℕ, 1 ≤ m ∧ b ^ m ∈ Subring.center R) :
    IsBleached R where
  surjective_leftMulSubRightMul := by
    rintro a b ha hb
    obtain ⟨m, hm1, hmZ⟩ := hpow b hb
    obtain ⟨k0, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hbmJ : b ^ (k0 + 1) ∈ Ring.jacobson R := by
      rw [pow_succ]
      exact (Ring.jacobson R).mul_mem_left (b ^ k0) hb
    obtain ⟨u, hu⟩ := ha.pow (k0 + 1)
    have h1bm : IsUnit (1 + (-(↑u⁻¹ : R)) * b ^ (k0 + 1)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hbmJ (-(↑u⁻¹ : R))
    have hdiff_eq :
        a ^ (k0 + 1) - b ^ (k0 + 1) = (u : R) * (1 + (-(↑u⁻¹ : R)) * b ^ (k0 + 1)) := by
      rw [← hu, mul_add, mul_one, ← mul_assoc, mul_neg, u.mul_inv, neg_one_mul, ← sub_eq_add_neg]
    obtain ⟨W, hW⟩ := hdiff_eq ▸ u.isUnit.mul h1bm
    have hcenter : ∀ x : R, x * b ^ (k0 + 1) = b ^ (k0 + 1) * x :=
      fun x ↦ Subring.mem_center_iff.mp hmZ x
    constructor
    · intro v
      let w : R := ↑W⁻¹ * v
      refine ⟨∑ k ∈ Finset.range (k0 + 1), a ^ (k0 + 1 - 1 - k) * w * b ^ k, ?_⟩
      let f : ℕ → R := fun k ↦ a ^ (k0 + 1 - k) * w * b ^ k
      have hleft :
          a * ∑ k ∈ Finset.range (k0 + 1), a ^ (k0 + 1 - 1 - k) * w * b ^ k =
            ∑ k ∈ Finset.range (k0 + 1), f k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < k0 + 1 := Finset.mem_range.mp hk
        have hexp : k0 + 1 - k = (k0 + 1 - 1 - k) + 1 := by omega
        simp only [f, ← mul_assoc, hexp, pow_succ']
      have hright :
          (∑ k ∈ Finset.range (k0 + 1), a ^ (k0 + 1 - 1 - k) * w * b ^ k) * b =
            ∑ k ∈ Finset.range (k0 + 1), f (k + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : k0 + 1 - (k + 1) = k0 + 1 - 1 - k := by omega
        simp only [f, hexp, mul_assoc, ← pow_succ]
      rw [leftMulSubRightMul_apply, hleft, hright, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub']
      simp only [f, Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul, hcenter w, ← sub_mul]
      dsimp only [w]
      rw [← hW, ← mul_assoc, W.mul_inv, one_mul]
    · intro v
      let w : R := v * ↑W⁻¹
      refine ⟨-∑ k ∈ Finset.range (k0 + 1), b ^ k * w * a ^ (k0 + 1 - 1 - k), ?_⟩
      let g : ℕ → R := fun k ↦ b ^ k * w * a ^ (k0 + 1 - k)
      have hleft :
          b * (-∑ k ∈ Finset.range (k0 + 1), b ^ k * w * a ^ (k0 + 1 - 1 - k)) =
            -∑ k ∈ Finset.range (k0 + 1), g (k + 1) := by
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : k0 + 1 - (k + 1) = k0 + 1 - 1 - k := by omega
        simp only [g, hexp, ← mul_assoc, ← pow_succ']
      have hright :
          (-∑ k ∈ Finset.range (k0 + 1), b ^ k * w * a ^ (k0 + 1 - 1 - k)) * a =
            -∑ k ∈ Finset.range (k0 + 1), g k := by
        rw [neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < k0 + 1 := Finset.mem_range.mp hk
        have hexp : k0 + 1 - k = (k0 + 1 - 1 - k) + 1 := by omega
        simp only [g, mul_assoc, hexp, pow_succ]
      rw [leftMulSubRightMul_apply, hleft, hright, neg_sub_neg, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub']
      simp only [g, Nat.sub_zero, pow_zero, one_mul, Nat.sub_self, mul_one, ← hcenter w, ← mul_sub]
      dsimp only [w]
      rw [← hW, mul_assoc, W.inv_mul, mul_one]

end BleachedFamilies

end Ring

/-! ### 2. Units, Jacobson radical, and interval embeddings for `upperTriangularSubring` -/

namespace Matrix

section UpperTriangularUnitsAndJacobson

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [Ring R]

/-- An upper-triangular matrix `M : Matrix.upperTriangularSubring ι R` is a two-sided unit in
`Matrix.upperTriangularSubring ι R` if and only if every diagonal entry `M.1 i i` is a unit in `R`.
-/
theorem isUnit_upperTriangularSubring_iff {M : upperTriangularSubring ι R} :
    IsUnit M ↔ ∀ i : ι, IsUnit (M.val i i) := by
  have hM : M.val.IsUpperTriangular := mem_upperTriangularSubring.mp M.property
  rw [← BlockTriangular.exists_blockTriangular_inv_iff_forall_diag (U := M.val) hM]
  constructor
  · rintro ⟨u, rfl⟩
    let v : upperTriangularSubring ι R := ↑u⁻¹
    exact ⟨v.val, mem_upperTriangularSubring.mp v.property,
      congrArg Subtype.val u.mul_inv, congrArg Subtype.val u.inv_mul⟩
  · rintro ⟨V, hV, hMV, hVM⟩
    exact ⟨⟨M, ⟨V, mem_upperTriangularSubring.mpr hV⟩, Subtype.ext hMV, Subtype.ext hVM⟩, rfl⟩

/-- An upper-triangular matrix `M : Matrix.upperTriangularSubring ι R` lies in
`Ring.jacobson (Matrix.upperTriangularSubring ι R)` if and only if every diagonal entry `M.1 i i`
lies in `Ring.jacobson R`. -/
theorem mem_jacobson_upperTriangularSubring_iff {M : upperTriangularSubring ι R} :
    M ∈ Ring.jacobson (upperTriangularSubring ι R) ↔ ∀ i : ι, M.val i i ∈ Ring.jacobson R := by
  have hM : M.val.IsUpperTriangular := mem_upperTriangularSubring.mp M.property
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  simp_rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    isUnit_upperTriangularSubring_iff, Subring.coe_add, OneMemClass.coe_one,
    Subring.coe_mul, Matrix.add_apply, Matrix.one_apply_eq]
  constructor
  · intro h i y
    let Y : upperTriangularSubring ι R :=
      ⟨diagonal (fun _ ↦ y), mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩
    have hdiag : (Y.val * M.val) i i = y * M.val i i := by
      rw [mul_apply_diag_of_isUpperTriangular (blockTriangular_diagonal _) hM i, diagonal_apply_eq]
    simpa [Y, hdiag] using h Y i
  · intro h Y i
    have hY : Y.val.IsUpperTriangular := mem_upperTriangularSubring.mp Y.property
    rw [mul_apply_diag_of_isUpperTriangular hY hM i]
    exact h i (Y.val i i)

end UpperTriangularUnitsAndJacobson

section IntervalEmb

/-- Order-connected interval embedding `Fin (j.1 - i.1 + 1) ↪ Fin n` sending `t ↦ i + t` for
`i ≤ j : Fin n`. -/
def intervalEmb {n : ℕ} (i j : Fin n) (hij : i ≤ j) : Fin (j.val - i.val + 1) ↪ Fin n where
  toFun t := ⟨i.val + t.val, by
    have ht := t.isLt; have hj := j.isLt; have hle : i.val ≤ j.val := hij; omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

/-- Definitional unfolding of `Matrix.intervalEmb`. -/
theorem intervalEmb_def {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    ⇑(intervalEmb i j hij) =
      fun t : Fin (j.val - i.val + 1) ↦ (⟨i.val + t.val, (intervalEmb i j hij t).isLt⟩ : Fin n) :=
  rfl

/-- Natural-number value of `Matrix.intervalEmb i j hij t`. -/
@[simp, grind =]
theorem intervalEmb_apply_val {n : ℕ} (i j : Fin n) (hij : i ≤ j)
    (t : Fin (j.val - i.val + 1)) : (intervalEmb i j hij t).val = i.val + t.val :=
  rfl

/-- `Matrix.intervalEmb` sends `0` to the left endpoint `i`. -/
@[simp]
theorem intervalEmb_zero {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    intervalEmb i j hij 0 = i :=
  Fin.ext (by simp)

/-- `Matrix.intervalEmb` sends `Fin.last (j.1 - i.1)` to the right endpoint `j`. -/
@[simp]
theorem intervalEmb_last {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    intervalEmb i j hij (Fin.last (j.val - i.val)) = j := by
  apply Fin.ext
  have hle : i.val ≤ j.val := hij
  simp only [intervalEmb_apply_val, Fin.val_last]
  omega

/-- `Matrix.intervalEmb` is strictly monotone. -/
theorem strictMono_intervalEmb {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    StrictMono (intervalEmb i j hij) := fun _ _ hab ↦
  Fin.lt_def.mpr (by simp [Fin.lt_def.mp hab])

/-- The range of `Matrix.intervalEmb i j hij` is the closed interval `Set.Icc i j`. -/
theorem range_intervalEmb {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    Set.range (intervalEmb i j hij) = Set.Icc i j := by
  ext k
  simp only [Set.mem_range, Set.mem_Icc, Fin.le_iff_val_le_val]
  constructor
  · rintro ⟨t, rfl⟩
    have ht := t.isLt
    have hle : i.val ≤ j.val := hij
    simp only [intervalEmb_apply_val]
    omega
  · rintro ⟨hik, hkj⟩
    refine ⟨⟨k.val - i.val, by omega⟩, Fin.ext ?_⟩
    simp only [intervalEmb_apply_val]
    omega

/-- The range of `Matrix.intervalEmb i j hij` is order-connected in `Fin n`, allowing direct
application of `Matrix.IsUpperTriangular.submatrix_mul` and `submatrix_pow`. -/
theorem ordConnected_range_intervalEmb {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    Set.OrdConnected (Set.range (intervalEmb i j hij)) :=
  (range_intervalEmb i j hij).symm ▸ Set.ordConnected_Icc

end IntervalEmb

/-! ### 3. Borooah–Diesl–Dorsey idempotent workhorse lemma and diagonal lifting -/

namespace upperTriangularSubring

section Workhorse

variable {R : Type*} [Ring R]

private lemma upper_mul_corner_decomp {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) R} (hX : X.IsUpperTriangular) (hY : Y.IsUpperTriangular)
    (i j : Fin n) :
    (X * Y) i j = ∑ k ∈ Finset.Icc i j, X i k * Y k j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i j))]
  intro k _ hk
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with hki | hjk
  · rw [hX hki, zero_mul]
  · rw [hY hjk, mul_zero]

private lemma sum_Icc_zero_top_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (f : Fin n → R) :
    ∑ k ∈ Finset.Icc (0 : Fin n) ⊤, f k =
      f 0 + (∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, f k) + f ⊤ := by
  have h0top : (0 : Fin n) < ⊤ := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_top]
    omega
  have hIcc : Finset.Icc (0 : Fin n) ⊤ =
      insert 0 (insert ⊤ (Finset.Ioo (0 : Fin n) ⊤)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · intro _
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inl rfl
      · rcases eq_or_ne k ⊤ with rfl | hktop
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨lt_of_le_of_ne (Fin.zero_le k) hk0.symm,
            lt_of_le_of_ne (le_top : k ≤ ⊤) hktop⟩)
    · rintro (rfl | rfl | _) <;> exact ⟨Fin.zero_le _, le_top⟩
  have h0not : (0 : Fin n) ∉ insert ⊤ (Finset.Ioo (0 : Fin n) ⊤) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo]
    rintro (h | ⟨h0, _⟩)
    · exact h0top.ne h
    · exact lt_irrefl _ h0
  have htopnot : (⊤ : Fin n) ∉ Finset.Ioo (0 : Fin n) ⊤ := by
    simp only [Finset.mem_Ioo]
    exact fun ⟨_, h⟩ ↦ lt_irrefl _ h
  rw [hIcc, Finset.sum_insert h0not, Finset.sum_insert htopnot]
  abel

private lemma sum_Ioo_zero_lt_eq {n : ℕ} [NeZero n] {j : Fin n} (hj0 : 0 < j)
    (hjtop : j < ⊤) {X Y : Matrix (Fin n) (Fin n) R}
    (hY : Y.IsUpperTriangular) :
    (X * Y) 0 j =
      X 0 0 * Y 0 j + (∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, X 0 k * Y k j) := by
  have hn2 : 2 ≤ n := by
    have h1 : 0 < j.val := hj0
    have h2 : j.val < (⊤ : Fin n).val := hjtop
    rw [Fin.val_top] at h2
    omega
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc (0 : Fin n) ⊤))]
  · rw [sum_Icc_zero_top_eq hn2, hY hjtop, mul_zero, add_zero]
  · intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk0 | hktop
    · exact absurd hk0 (not_lt.mpr (Fin.zero_le k))
    · exact absurd hktop (not_lt.mpr (le_top : k ≤ ⊤))

private lemma sum_Ioo_lt_top_eq {n : ℕ} [NeZero n] {i : Fin n} (hi0 : 0 < i)
    (hitop : i < ⊤) {X Y : Matrix (Fin n) (Fin n) R}
    (hX : X.IsUpperTriangular) :
    (X * Y) i ⊤ =
      (∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, X i k * Y k ⊤) + X i ⊤ * Y ⊤ ⊤ := by
  have hn2 : 2 ≤ n := by
    have h1 : 0 < i.val := hi0
    have h2 : i.val < (⊤ : Fin n).val := hitop
    rw [Fin.val_top] at h2
    omega
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc (0 : Fin n) ⊤))]
  · rw [sum_Icc_zero_top_eq hn2, hX hi0, zero_mul, zero_add]
  · intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk0 | hktop
    · exact absurd hk0 (not_lt.mpr (Fin.zero_le k))
    · exact absurd hktop (not_lt.mpr (le_top : k ≤ ⊤))

private lemma sum_Ioo_mul_assoc_comm {n : ℕ} [NeZero n] (M : Finset (Fin n))
    (f g : Fin n → Fin n → R) :
    (∑ i ∈ M, ∑ k ∈ M, f i k * g k ⊤) = (∑ k ∈ M, (∑ i ∈ M, f i k) * g k ⊤) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]

/-- **Borooah–Diesl–Dorsey idempotent workhorse lemma**: for `2 ≤ n` and upper-triangular matrices
`A, E : Matrix (Fin n) (Fin n) R` satisfying `(E^2 - E)_{ab} = 0` and `(A E - E A)_{ab} = 0` for
every `(a, b) ≠ (0, ⊤)` with corner entries `E 0 0, E ⊤ ⊤ ∈ {0, 1}`, all four diagonal corner
cases `(1, 1)`, `(0, 0)`, `(1, 0)`, and `(0, 1)` are characterized cleanly over any ring `R` without
requiring `IsUnit (2 : R)`. -/
theorem idempotent_workhorse {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A E : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) (hE : E.IsUpperTriangular)
    (hE2 : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → (E * E - E) a b = 0)
    (hAE : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → (A * E - E * A) a b = 0) :
    ((E 0 0 = 1 ∧ E ⊤ ⊤ = 1) →
      (E * E = E ↔ E 0 ⊤ = -∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, E 0 k * E k ⊤) ∧
      (E * E = E → A * E = E * A)) ∧
    ((E 0 0 = 0 ∧ E ⊤ ⊤ = 0) →
      (E * E = E ↔ E 0 ⊤ = ∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, E 0 k * E k ⊤) ∧
      (E * E = E → A * E = E * A)) ∧
    ((E 0 0 = 1 ∧ E ⊤ ⊤ = 0) →
      E * E = E ∧
      (A * E = E * A ↔
        Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) =
          A 0 ⊤ + ∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, (E 0 k * A k ⊤ - A 0 k * E k ⊤))) ∧
    ((E 0 0 = 0 ∧ E ⊤ ⊤ = 1) →
      E * E = E ∧
      (A * E = E * A ↔
        Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) =
          -A 0 ⊤ + ∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, (E 0 k * A k ⊤ - A 0 k * E k ⊤))) := by
  let M : Finset (Fin n) := Finset.Ioo 0 ⊤
  let S : R := ∑ k ∈ M, E 0 k * E k ⊤
  have hEE_eq_iff : E * E = E ↔ (E * E) 0 ⊤ = E 0 ⊤ := by
    refine ⟨fun h ↦ by rw [h], fun h0t ↦ ?_⟩
    ext a b
    by_cases hab : (a, b) = (0, ⊤)
    · rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
      exact h0t
    · exact sub_eq_zero.mp (hE2 a b hab)
  have hAE_eq_iff : A * E = E * A ↔ (A * E) 0 ⊤ = (E * A) 0 ⊤ := by
    refine ⟨fun h ↦ by rw [h], fun h0t ↦ ?_⟩
    ext a b
    by_cases hab : (a, b) = (0, ⊤)
    · rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
      exact h0t
    · exact sub_eq_zero.mp (hAE a b hab)
  have hEE0top : (E * E) 0 ⊤ = E 0 0 * E 0 ⊤ + S + E 0 ⊤ * E ⊤ ⊤ := by
    rw [upper_mul_corner_decomp hE hE 0 ⊤, sum_Icc_zero_top_eq hn]
  have hAE0top : (A * E) 0 ⊤ =
      A 0 0 * E 0 ⊤ + (∑ k ∈ M, A 0 k * E k ⊤) + A 0 ⊤ * E ⊤ ⊤ := by
    rw [upper_mul_corner_decomp hA hE 0 ⊤, sum_Icc_zero_top_eq hn]
  have hEA0top : (E * A) 0 ⊤ =
      E 0 0 * A 0 ⊤ + (∑ k ∈ M, E 0 k * A k ⊤) + E 0 ⊤ * A ⊤ ⊤ := by
    rw [upper_mul_corner_decomp hE hA 0 ⊤, sum_Icc_zero_top_eq hn]
  have hE0j : ∀ j ∈ M, E 0 0 * E 0 j + ∑ k ∈ M, E 0 k * E k j = E 0 j := by
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    have hne : ((0 : Fin n), j) ≠ (0, ⊤) := fun h ↦ hj'.2.ne (Prod.ext_iff.mp h).2
    have heq := sub_eq_zero.mp (hE2 0 j hne)
    rwa [sum_Ioo_zero_lt_eq hj'.1 hj'.2 hE] at heq
  have hEitop : ∀ i ∈ M, (∑ k ∈ M, E i k * E k ⊤) + E i ⊤ * E ⊤ ⊤ = E i ⊤ := by
    intro i hi
    have hi' := Finset.mem_Ioo.mp hi
    have hne : (i, (⊤ : Fin n)) ≠ (0, ⊤) := fun h ↦ hi'.1.ne' (Prod.ext_iff.mp h).1
    have heq := sub_eq_zero.mp (hE2 i ⊤ hne)
    rwa [sum_Ioo_lt_top_eq hi'.1 hi'.2 hE] at heq
  have hAE0j : ∀ j ∈ M,
      A 0 0 * E 0 j + ∑ k ∈ M, A 0 k * E k j = E 0 0 * A 0 j + ∑ k ∈ M, E 0 k * A k j := by
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    have hne : ((0 : Fin n), j) ≠ (0, ⊤) := fun h ↦ hj'.2.ne (Prod.ext_iff.mp h).2
    have heq := sub_eq_zero.mp (hAE 0 j hne)
    rwa [sum_Ioo_zero_lt_eq hj'.1 hj'.2 hE, sum_Ioo_zero_lt_eq hj'.1 hj'.2 hA] at heq
  have hAEitop : ∀ i ∈ M,
      (∑ k ∈ M, A i k * E k ⊤) + A i ⊤ * E ⊤ ⊤ =
        (∑ k ∈ M, E i k * A k ⊤) + E i ⊤ * A ⊤ ⊤ := by
    intro i hi
    have hi' := Finset.mem_Ioo.mp hi
    have hne : (i, (⊤ : Fin n)) ≠ (0, ⊤) := fun h ↦ hi'.1.ne' (Prod.ext_iff.mp h).1
    have heq := sub_eq_zero.mp (hAE i ⊤ hne)
    rwa [sum_Ioo_lt_top_eq hi'.1 hi'.2 hA, sum_Ioo_lt_top_eq hi'.1 hi'.2 hE] at heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨he0, he1⟩
    have hEF0 : ∀ j ∈ M, ∑ k ∈ M, E 0 k * E k j = 0 := fun j hj ↦ by
      have h := hE0j j hj
      rw [he0, one_mul] at h
      exact add_left_cancel (h.trans (add_zero (E 0 j)).symm)
    have hEF1 : ∀ i ∈ M, ∑ k ∈ M, E i k * E k ⊤ = 0 := fun i hi ↦ by
      have h := hEitop i hi
      rw [he1, mul_one] at h
      exact add_right_cancel (h.trans (zero_add (E i ⊤)).symm)
    have hiff : E * E = E ↔ E 0 ⊤ = -S := by
      rw [hEE_eq_iff, hEE0top, he0, he1, one_mul, mul_one]
      constructor
      · intro h
        exact eq_neg_of_add_eq_zero_left (add_right_cancel (h.trans (zero_add (E 0 ⊤)).symm))
      · intro hz
        rw [hz, neg_add_cancel, zero_add]
    refine ⟨hiff, fun hEE ↦ ?_⟩
    have hz : E 0 ⊤ = -S := hiff.mp hEE
    rw [hAE_eq_iff, hAE0top, hEA0top, he0, he1, one_mul, mul_one, hz]
    have hdouble1 : ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * A k ⊤ = 0 := by
      have hswap :
          ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * A k ⊤ =
            ∑ k ∈ M, (∑ i ∈ M, E 0 i * E i k) * A k ⊤ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul M _ _).symm
      rw [hswap]
      exact Finset.sum_eq_zero fun k hk ↦ by rw [hEF0 k hk, zero_mul]
    have hdouble2 : ∑ k ∈ M, ∑ i ∈ M, A 0 i * E i k * E k ⊤ = 0 := by
      have hswap :
          ∑ k ∈ M, ∑ i ∈ M, A 0 i * E i k * E k ⊤ =
            ∑ i ∈ M, A 0 i * ∑ k ∈ M, E i k * E k ⊤ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      rw [hswap]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hEF1 i hi, mul_zero]
    have hLHS :
        A 0 0 * -S + ∑ k ∈ M, A 0 k * E k ⊤ + A 0 ⊤ =
          A 0 ⊤ - ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤ := by
      have haE0k : ∀ k ∈ M,
          A 0 0 * E 0 k = A 0 k + (∑ i ∈ M, E 0 i * A i k) - ∑ i ∈ M, A 0 i * E i k := by
        intro k hk
        have h := hAE0j k hk
        rw [he0, one_mul] at h
        exact eq_sub_of_add_eq h
      calc A 0 0 * -S + ∑ k ∈ M, A 0 k * E k ⊤ + A 0 ⊤
          = -∑ k ∈ M, (A 0 0 * E 0 k) * E k ⊤ + ∑ k ∈ M, A 0 k * E k ⊤ + A 0 ⊤ := by
            simp only [S, mul_neg, Finset.mul_sum, mul_assoc]
        _ = -∑ k ∈ M, ((A 0 k + ∑ i ∈ M, E 0 i * A i k - ∑ i ∈ M, A 0 i * E i k) * E k ⊤) +
              ∑ k ∈ M, A 0 k * E k ⊤ + A 0 ⊤ := by
            congr 2; congr 1
            exact Finset.sum_congr rfl fun k hk ↦ by rw [haE0k k hk]
        _ = -(∑ k ∈ M, A 0 k * E k ⊤ + (∑ k ∈ M, ∑ i ∈ M, E 0 i * A i k * E k ⊤) -
                ∑ k ∈ M, ∑ i ∈ M, A 0 i * E i k * E k ⊤) +
              ∑ k ∈ M, A 0 k * E k ⊤ + A 0 ⊤ := by
            congr 2; congr 1
            simp only [sub_mul, add_mul, Finset.sum_mul, Finset.sum_sub_distrib,
              Finset.sum_add_distrib]
        _ = A 0 ⊤ - ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤ := by
            rw [hdouble2, sub_zero, neg_add, Finset.sum_comm]
            abel
    have hRHS :
        A 0 ⊤ + ∑ k ∈ M, E 0 k * A k ⊤ + -S * A ⊤ ⊤ =
          A 0 ⊤ - ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤ := by
      have hEitopA : ∀ i ∈ M,
          E i ⊤ * A ⊤ ⊤ = (∑ k ∈ M, A i k * E k ⊤) + A i ⊤ - ∑ k ∈ M, E i k * A k ⊤ := by
        intro i hi
        have h := hAEitop i hi
        rw [he1, mul_one] at h
        calc E i ⊤ * A ⊤ ⊤
            = ((∑ k ∈ M, E i k * A k ⊤) + E i ⊤ * A ⊤ ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by abel
          _ = (∑ k ∈ M, A i k * E k ⊤) + A i ⊤ - ∑ k ∈ M, E i k * A k ⊤ := by rw [← h]
      calc A 0 ⊤ + ∑ k ∈ M, E 0 k * A k ⊤ + -S * A ⊤ ⊤
          = A 0 ⊤ + ∑ i ∈ M, E 0 i * A i ⊤ - ∑ i ∈ M, E 0 i * (E i ⊤ * A ⊤ ⊤) := by
            simp only [S, neg_mul, Finset.sum_mul, mul_assoc, sub_eq_add_neg]
        _ = A 0 ⊤ + ∑ i ∈ M, E 0 i * A i ⊤ -
              ∑ i ∈ M, E 0 i * ((∑ k ∈ M, A i k * E k ⊤) + A i ⊤ - ∑ k ∈ M, E i k * A k ⊤) := by
            congr 1
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hEitopA i hi]
        _ = A 0 ⊤ + ∑ i ∈ M, E 0 i * A i ⊤ -
              ((∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) + (∑ i ∈ M, E 0 i * A i ⊤) -
                ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * A k ⊤) := by
            congr 1
            simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, mul_assoc]
        _ = A 0 ⊤ - ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤ := by
            rw [hdouble1, sub_zero]
            abel
    exact hLHS.trans hRHS.symm
  · rintro ⟨he0, he1⟩
    have hEF0 : ∀ j ∈ M, ∑ k ∈ M, E 0 k * E k j = E 0 j := fun j hj ↦ by
      have h := hE0j j hj
      rwa [he0, zero_mul, zero_add] at h
    have hEF1 : ∀ i ∈ M, ∑ k ∈ M, E i k * E k ⊤ = E i ⊤ := fun i hi ↦ by
      have h := hEitop i hi
      rwa [he1, mul_zero, add_zero] at h
    have hiff : E * E = E ↔ E 0 ⊤ = S := by
      rw [hEE_eq_iff, hEE0top, he0, he1, zero_mul, mul_zero, zero_add, add_zero, eq_comm]
    refine ⟨hiff, fun hEE ↦ ?_⟩
    have hz : E 0 ⊤ = S := hiff.mp hEE
    rw [hAE_eq_iff, hAE0top, hEA0top, he0, he1, zero_mul, mul_zero, add_zero, zero_add, hz]
    have hdouble1 :
        ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * A k ⊤ = ∑ k ∈ M, E 0 k * A k ⊤ := by
      have hswap :
          ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * A k ⊤ =
            ∑ k ∈ M, (∑ i ∈ M, E 0 i * E i k) * A k ⊤ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul M _ _).symm
      rw [hswap]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hEF0 k hk]
    have hdouble2 :
        ∑ k ∈ M, ∑ i ∈ M, A 0 i * E i k * E k ⊤ = ∑ i ∈ M, A 0 i * E i ⊤ := by
      have hswap :
          ∑ k ∈ M, ∑ i ∈ M, A 0 i * E i k * E k ⊤ =
            ∑ i ∈ M, A 0 i * ∑ k ∈ M, E i k * E k ⊤ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      rw [hswap]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hEF1 i hi]
    have hLHS :
        A 0 0 * S + ∑ k ∈ M, A 0 k * E k ⊤ =
          ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤ := by
      have haE0k : ∀ k ∈ M,
          A 0 0 * E 0 k = (∑ i ∈ M, E 0 i * A i k) - ∑ i ∈ M, A 0 i * E i k := by
        intro k hk
        have h := hAE0j k hk
        rw [he0, zero_mul, zero_add] at h
        exact eq_sub_of_add_eq h
      calc A 0 0 * S + ∑ k ∈ M, A 0 k * E k ⊤
          = ∑ k ∈ M, (A 0 0 * E 0 k) * E k ⊤ + ∑ k ∈ M, A 0 k * E k ⊤ := by
            simp only [S, Finset.mul_sum, mul_assoc]
        _ = ∑ k ∈ M, ((∑ i ∈ M, E 0 i * A i k - ∑ i ∈ M, A 0 i * E i k) * E k ⊤) +
              ∑ k ∈ M, A 0 k * E k ⊤ := by
            congr 1
            exact Finset.sum_congr rfl fun k hk ↦ by rw [haE0k k hk]
        _ = (∑ k ∈ M, ∑ i ∈ M, E 0 i * A i k * E k ⊤) -
              (∑ k ∈ M, ∑ i ∈ M, A 0 i * E i k * E k ⊤) + ∑ k ∈ M, A 0 k * E k ⊤ := by
            congr 1
            simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
        _ = ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤ := by
            rw [hdouble2, sub_add_cancel, Finset.sum_comm]
    have hRHS :
        (∑ k ∈ M, E 0 k * A k ⊤) + S * A ⊤ ⊤ =
          ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤ := by
      have hEitopA : ∀ i ∈ M,
          E i ⊤ * A ⊤ ⊤ = (∑ k ∈ M, A i k * E k ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by
        intro i hi
        have h := hAEitop i hi
        rw [he1, mul_zero, add_zero] at h
        calc E i ⊤ * A ⊤ ⊤
            = ((∑ k ∈ M, E i k * A k ⊤) + E i ⊤ * A ⊤ ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by abel
          _ = (∑ k ∈ M, A i k * E k ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by rw [← h]
      calc (∑ k ∈ M, E 0 k * A k ⊤) + S * A ⊤ ⊤
          = (∑ i ∈ M, E 0 i * A i ⊤) + ∑ i ∈ M, E 0 i * (E i ⊤ * A ⊤ ⊤) := by
            simp only [S, Finset.sum_mul, mul_assoc]
        _ = (∑ i ∈ M, E 0 i * A i ⊤) +
              ∑ i ∈ M, E 0 i * ((∑ k ∈ M, A i k * E k ⊤) - ∑ k ∈ M, E i k * A k ⊤) := by
            congr 1
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hEitopA i hi]
        _ = (∑ i ∈ M, E 0 i * A i ⊤) +
              ((∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) -
                ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * A k ⊤) := by
            congr 1
            simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
        _ = ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤ := by
            rw [hdouble1]
            abel
    exact hLHS.trans hRHS.symm
  · rintro ⟨he0, he1⟩
    have hEF0 : ∀ j ∈ M, ∑ k ∈ M, E 0 k * E k j = 0 := fun j hj ↦ by
      have h := hE0j j hj
      rw [he0, one_mul] at h
      exact add_left_cancel (h.trans (add_zero (E 0 j)).symm)
    have hEF1 : ∀ i ∈ M, ∑ k ∈ M, E i k * E k ⊤ = E i ⊤ := fun i hi ↦ by
      have h := hEitop i hi
      rwa [he1, mul_zero, add_zero] at h
    have hS0 : S = 0 := by
      calc S = ∑ i ∈ M, E 0 i * ∑ k ∈ M, E i k * E k ⊤ :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hEF1 i hi]
        _ = ∑ i ∈ M, ∑ k ∈ M, (E 0 i * E i k) * E k ⊤ :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ k ∈ M, (∑ i ∈ M, E 0 i * E i k) * E k ⊤ :=
            sum_Ioo_mul_assoc_comm M (fun i k ↦ E 0 i * E i k) (fun k _ ↦ E k ⊤)
        _ = 0 := Finset.sum_eq_zero fun k hk ↦ by rw [hEF0 k hk, zero_mul]
    have hEE : E * E = E := by
      rw [hEE_eq_iff, hEE0top, he0, he1, one_mul, mul_zero, hS0, add_zero, add_zero]
    refine ⟨hEE, ?_⟩
    rw [hAE_eq_iff, hAE0top, hEA0top, he0, he1, mul_zero, add_zero, one_mul,
      Ring.leftMulSubRightMul_apply]
    have hdiff :
        A 0 0 * E 0 ⊤ + (∑ k ∈ M, A 0 k * E k ⊤) -
            (A 0 ⊤ + (∑ k ∈ M, E 0 k * A k ⊤) + E 0 ⊤ * A ⊤ ⊤) =
          (A 0 0 * E 0 ⊤ - E 0 ⊤ * A ⊤ ⊤) -
            (A 0 ⊤ + ∑ k ∈ M, (E 0 k * A k ⊤ - A 0 k * E k ⊤)) := by
      rw [Finset.sum_sub_distrib]
      abel
    constructor
    · intro h
      exact sub_eq_zero.mp (hdiff ▸ sub_eq_zero.mpr h)
    · intro h
      exact sub_eq_zero.mp (hdiff.symm ▸ sub_eq_zero.mpr h)
  · rintro ⟨he0, he1⟩
    have hEF0 : ∀ j ∈ M, ∑ k ∈ M, E 0 k * E k j = E 0 j := fun j hj ↦ by
      have h := hE0j j hj
      rwa [he0, zero_mul, zero_add] at h
    have hEF1 : ∀ i ∈ M, ∑ k ∈ M, E i k * E k ⊤ = 0 := fun i hi ↦ by
      have h := hEitop i hi
      rw [he1, mul_one] at h
      exact add_right_cancel (h.trans (zero_add (E i ⊤)).symm)
    have hS0 : S = 0 := by
      calc S = ∑ j ∈ M, (∑ i ∈ M, E 0 i * E i j) * E j ⊤ :=
            Finset.sum_congr rfl fun j hj ↦ by rw [hEF0 j hj]
        _ = ∑ i ∈ M, ∑ j ∈ M, E 0 i * (E i j * E j ⊤) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
        _ = ∑ i ∈ M, E 0 i * ∑ j ∈ M, E i j * E j ⊤ :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum M _ _).symm
        _ = 0 := Finset.sum_eq_zero fun i hi ↦ by rw [hEF1 i hi, mul_zero]
    have hEE : E * E = E := by
      rw [hEE_eq_iff, hEE0top, he0, he1, zero_mul, mul_one, hS0, add_zero, zero_add]
    refine ⟨hEE, ?_⟩
    rw [hAE_eq_iff, hAE0top, hEA0top, he0, he1, mul_one, zero_mul, zero_add,
      Ring.leftMulSubRightMul_apply]
    have hdiff :
        A 0 0 * E 0 ⊤ + (∑ k ∈ M, A 0 k * E k ⊤) + A 0 ⊤ -
            ((∑ k ∈ M, E 0 k * A k ⊤) + E 0 ⊤ * A ⊤ ⊤) =
          (A 0 0 * E 0 ⊤ - E 0 ⊤ * A ⊤ ⊤) -
            (-A 0 ⊤ + ∑ k ∈ M, (E 0 k * A k ⊤ - A 0 k * E k ⊤)) := by
      rw [Finset.sum_sub_distrib]
      abel
    constructor
    · intro h
      exact sub_eq_zero.mp (hdiff ▸ sub_eq_zero.mpr h)
    · intro h
      exact sub_eq_zero.mp (hdiff.symm ▸ sub_eq_zero.mpr h)

private lemma mul_left_corner_update_ne {n : ℕ} [NeZero n]
    {X Y Y' : Matrix (Fin n) (Fin n) R}
    (hX : X.IsUpperTriangular)
    (hYY' : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → Y' a b = Y a b)
    {a b : Fin n} (hab : (a, b) ≠ (0, ⊤)) :
    (X * Y') a b = (X * Y) a b := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkb : (k, b) = (0, ⊤)
  · rcases Prod.ext_iff.mp hkb with ⟨rfl, rfl⟩
    have ha0 : 0 < a := lt_of_le_of_ne (Fin.zero_le a) fun h ↦ hab (Prod.ext h.symm rfl)
    rw [hX ha0, zero_mul, zero_mul]
  · rw [hYY' k b hkb]

private lemma mul_right_corner_update_ne {n : ℕ} [NeZero n]
    {X X' Y : Matrix (Fin n) (Fin n) R}
    (hY : Y.IsUpperTriangular)
    (hXX' : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → X' a b = X a b)
    {a b : Fin n} (hab : (a, b) ≠ (0, ⊤)) :
    (X' * Y) a b = (X * Y) a b := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hak : (a, k) = (0, ⊤)
  · rcases Prod.ext_iff.mp hak with ⟨rfl, rfl⟩
    have hbtop : b < ⊤ := lt_of_le_of_ne le_top fun h ↦ hab (Prod.ext rfl h)
    rw [hY hbtop, mul_zero, mul_zero]
  · rw [hXX' a k hak]

private lemma exists_corner_entry_of_workhorse {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A E : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) (hE : E.IsUpperTriangular)
    (hE2 : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → (E * E - E) a b = 0)
    (hAE : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → (A * E - E * A) a b = 0)
    (h0 : E 0 0 = 0 ∨ E 0 0 = 1) (h1 : E ⊤ ⊤ = 0 ∨ E ⊤ ⊤ = 1)
    (hcase : E 0 0 = E ⊤ ⊤ ∨ Function.Surjective (Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤))) :
    ∃ z : R,
      let E' : Matrix (Fin n) (Fin n) R := Matrix.of fun a b ↦ if a = 0 ∧ b = ⊤ then z else E a b
      E'.IsUpperTriangular ∧ E' * E' = E' ∧ A * E' = E' * A := by
  have h0top : (0 : Fin n) < ⊤ := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_top]
    omega
  let upd (z : R) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun a b ↦ if a = 0 ∧ b = ⊤ then z else E a b
  have upd_tri (z : R) : (upd z).IsUpperTriangular := by
    intro a b hba
    have hnot : ¬ (a = 0 ∧ b = ⊤) := by
      rintro ⟨rfl, rfl⟩
      exact (lt_asymm h0top hba)
    simp [upd, hnot, hE hba]
  have upd_ne (z : R) (a b : Fin n) (hab : (a, b) ≠ (0, ⊤)) : upd z a b = E a b := by
    have hnot : ¬ (a = 0 ∧ b = ⊤) := fun h ↦ hab (Prod.ext h.1 h.2)
    simp [upd, hnot]
  have upd_00 (z : R) : upd z 0 0 = E 0 0 :=
    upd_ne z 0 0 fun h ↦ h0top.ne (Prod.ext_iff.mp h).2
  have upd_toptop (z : R) : upd z ⊤ ⊤ = E ⊤ ⊤ :=
    upd_ne z ⊤ ⊤ fun h ↦ h0top.ne (Prod.ext_iff.mp h).1.symm
  have upd_0top (z : R) : upd z 0 ⊤ = z := by simp [upd]
  have upd_hE2 (z : R) (a b : Fin n) (hab : (a, b) ≠ (0, ⊤)) :
      (upd z * upd z - upd z) a b = 0 := by
    rw [Matrix.sub_apply,
      mul_left_corner_update_ne (upd_tri z) (upd_ne z) hab,
      mul_right_corner_update_ne hE (upd_ne z) hab,
      upd_ne z a b hab]
    exact hE2 a b hab
  have upd_hAE (z : R) (a b : Fin n) (hab : (a, b) ≠ (0, ⊤)) :
      (A * upd z - upd z * A) a b = 0 := by
    rw [Matrix.sub_apply,
      mul_left_corner_update_ne hA (upd_ne z) hab,
      mul_right_corner_update_ne hA (upd_ne z) hab]
    exact hAE a b hab
  let S : R := ∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, E 0 k * E k ⊤
  let T : R := ∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, (E 0 k * A k ⊤ - A 0 k * E k ⊤)
  have upd_S (z : R) :
      (∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, upd z 0 k * upd z k ⊤) = S :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_Ioo.mp hk
      rw [upd_ne z 0 k (fun h ↦ hk'.2.ne (Prod.ext_iff.mp h).2),
        upd_ne z k ⊤ (fun h ↦ hk'.1.ne' (Prod.ext_iff.mp h).1)]
  have upd_T (z : R) :
      (∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, (upd z 0 k * A k ⊤ - A 0 k * upd z k ⊤)) = T :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_Ioo.mp hk
      rw [upd_ne z 0 k (fun h ↦ hk'.2.ne (Prod.ext_iff.mp h).2),
        upd_ne z k ⊤ (fun h ↦ hk'.1.ne' (Prod.ext_iff.mp h).1)]
  have hwork (z : R) := idempotent_workhorse hn hA (upd_tri z) (upd_hE2 z) (upd_hAE z)
  rcases h0 with h00 | h00 <;> rcases h1 with h11 | h11
  · refine ⟨S, upd_tri S, ?_⟩
    have hw := (hwork S).2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
    have hEE : upd S * upd S = upd S := hw.1.mpr (by rw [upd_0top, upd_S])
    exact ⟨hEE, hw.2 hEE⟩
  · rcases hcase with hdiag_eq | hsurj
    · have : Subsingleton R := subsingleton_of_zero_eq_one (by rw [← h00, ← h11, hdiag_eq])
      exact ⟨0, upd_tri 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · obtain ⟨z, hz⟩ := hsurj (-A 0 ⊤ + T)
      refine ⟨z, upd_tri z, ?_⟩
      have hw := (hwork z).2.2.2 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
      exact ⟨hw.1, hw.2.mpr (by rw [upd_0top, upd_T, hz])⟩
  · rcases hcase with hdiag_eq | hsurj
    · have : Subsingleton R := subsingleton_of_zero_eq_one (by rw [← h11, ← h00, hdiag_eq])
      exact ⟨0, upd_tri 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · obtain ⟨z, hz⟩ := hsurj (A 0 ⊤ + T)
      refine ⟨z, upd_tri z, ?_⟩
      have hw := (hwork z).2.2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
      exact ⟨hw.1, hw.2.mpr (by rw [upd_0top, upd_T, hz])⟩
  · refine ⟨-S, upd_tri (-S), ?_⟩
    have hw := (hwork (-S)).1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
    have hEE : upd (-S) * upd (-S) = upd (-S) := hw.1.mpr (by rw [upd_0top, upd_S])
    exact ⟨hEE, hw.2 hEE⟩

end Workhorse

section DiagonalLifting

variable {R : Type*} [Ring R]

private lemma upper_mul_sub_eq_of_lt {n : ℕ} {A E E' : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hE : E.IsUpperTriangular) (hE' : E'.IsUpperTriangular)
    {k : ℕ} (hagree : ∀ a b : Fin n, b.val - a.val < k → E' a b = E a b)
    {i j : Fin n} (hij : j.val - i.val < k) :
    (E' * E' - E') i j = (E * E - E) i j ∧ (A * E' - E' * A) i j = (A * E - E * A) i j := by
  have hEE : (E' * E') i j = (E * E) i j := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hit : t < i
    · simp only [hE' hit, hE hit, zero_mul]
    · by_cases htj : j < t
      · simp only [hE' htj, hE htj, mul_zero]
      · have hi1 : i.val ≤ t.val := not_lt.mp hit
        have hj1 : t.val ≤ j.val := not_lt.mp htj
        rw [hagree i t (by omega), hagree t j (by omega)]
  have hAE : (A * E') i j = (A * E) i j := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hit : t < i
    · simp only [hA hit, zero_mul]
    · by_cases htj : j < t
      · simp only [hE' htj, hE htj, mul_zero]
      · have hi1 : i.val ≤ t.val := not_lt.mp hit
        have hj1 : t.val ≤ j.val := not_lt.mp htj
        rw [hagree t j (by omega)]
  have hEA : (E' * A) i j = (E * A) i j := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hit : t < i
    · simp only [hE' hit, hE hit, zero_mul]
    · by_cases htj : j < t
      · simp only [hA htj, mul_zero]
      · have hi1 : i.val ≤ t.val := not_lt.mp hit
        have hj1 : t.val ≤ j.val := not_lt.mp htj
        rw [hagree i t (by omega)]
  exact ⟨by rw [Matrix.sub_apply, Matrix.sub_apply, hEE, hagree i j hij],
    by rw [Matrix.sub_apply, Matrix.sub_apply, hAE, hEA]⟩

/-- **Borooah–Diesl–Dorsey diagonal idempotent lifting**: over any ring `R`, given
`A : upperTriangularSubring (Fin n) R` and a diagonal template `eDiag : Fin n → {0, 1}` that is
constant on every pair `i < j` for which `Ring.leftMulSubRightMul (A.1 i i) (A.1 j j)` is not
surjective, there exists a commuting idempotent `E : upperTriangularSubring (Fin n) R` with
diagonal `E.1 i i = eDiag i`. -/
theorem exists_idempotent_commute_of_diag {n : ℕ}
    (A : upperTriangularSubring (Fin n) R) (eDiag : Fin n → R)
    (he : ∀ i : Fin n, eDiag i = 0 ∨ eDiag i = 1)
    (hsurj : ∀ i j : Fin n, i < j →
      ¬ Function.Surjective (Ring.leftMulSubRightMul (A.val i i) (A.val j j)) →
        eDiag i = eDiag j) :
    ∃ E : upperTriangularSubring (Fin n) R,
      IsIdempotentElem E ∧ Commute A E ∧ ∀ i : Fin n, E.val i i = eDiag i := by
  classical
  have hA : A.val.IsUpperTriangular := mem_upperTriangularSubring.mp A.property
  have hind : ∀ m : ℕ, ∃ E : Matrix (Fin n) (Fin n) R,
      E.IsUpperTriangular ∧ (∀ i : Fin n, E i i = eDiag i) ∧
        ∀ i j : Fin n, j.val - i.val < m + 1 →
          (E * E - E) i j = 0 ∧ (A.val * E - E * A.val) i j = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨Matrix.diagonal eDiag, blockTriangular_diagonal eDiag,
        fun i ↦ Matrix.diagonal_apply_eq eDiag i, fun i j hij ↦ ?_⟩
      have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
      rcases lt_or_eq_of_le hji with hlt | rfl
      · have hE : (Matrix.diagonal eDiag).IsUpperTriangular := blockTriangular_diagonal eDiag
        rw [Matrix.sub_apply, (hE.mul hE) hlt, hE hlt, sub_zero,
          Matrix.sub_apply, (hA.mul hE) hlt, (hE.mul hA) hlt, sub_zero]
        exact ⟨rfl, rfl⟩
      · have hE : (Matrix.diagonal eDiag).IsUpperTriangular := blockTriangular_diagonal eDiag
        rw [Matrix.sub_apply, mul_apply_diag_of_isUpperTriangular hE hE j,
          Matrix.diagonal_apply_eq, Matrix.sub_apply,
          mul_apply_diag_of_isUpperTriangular hA hE j,
          mul_apply_diag_of_isUpperTriangular hE hA j,
          Matrix.diagonal_apply_eq]
        rcases he j with hj0 | hj1
        · simp [hj0]
        · simp [hj1]
    | succ m ih =>
      obtain ⟨E, hE, hdiag, hstep⟩ := ih
      let k : ℕ := m + 1
      have hcorner (i j : Fin n) (hdiff : j.val - i.val = k) :
          ∃ z : R,
            let e := Matrix.intervalEmb i j (Fin.le_iff_val_le_val.mpr (by omega))
            let E' : Matrix (Fin (j.val - i.val + 1)) (Fin (j.val - i.val + 1)) R :=
              Matrix.of fun p q ↦ if p = 0 ∧ q = ⊤ then z else E.submatrix e e p q
            E'.IsUpperTriangular ∧ E' * E' = E' ∧
              A.val.submatrix e e * E' = E' * A.val.submatrix e e := by
        have hij_le : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
        have hij_lt : i < j := Fin.lt_def.mpr (by omega)
        let e := Matrix.intervalEmb i j hij_le
        have hn2 : 2 ≤ j.val - i.val + 1 := by omega
        have he_ord := Matrix.ordConnected_range_intervalEmb i j hij_le
        have hAsub : (A.val.submatrix e e).IsUpperTriangular :=
          hA.submatrix_of_strictMono (Matrix.strictMono_intervalEmb i j hij_le)
        have hEsub : (E.submatrix e e).IsUpperTriangular :=
          hE.submatrix_of_strictMono (Matrix.strictMono_intervalEmb i j hij_le)
        have hEsub2 : ∀ p q : Fin (j.val - i.val + 1), (p, q) ≠ (0, ⊤) →
            (E.submatrix e e * E.submatrix e e - E.submatrix e e) p q = 0 := by
          intro p q hpq
          rw [← hE.submatrix_mul hE e he_ord, Matrix.sub_apply, Matrix.submatrix_apply,
            Matrix.submatrix_apply, ← Matrix.sub_apply]
          by_cases hqp : q < p
          · rw [Matrix.sub_apply, (hE.mul hE) (Matrix.strictMono_intervalEmb i j hij_le hqp),
              hE (Matrix.strictMono_intervalEmb i j hij_le hqp), sub_zero]
          · have hpq_le : p ≤ q := not_lt.mp hqp
            have hlt_k : (e q).val - (e p).val < k := by
              have hne : ¬ (p.val = 0 ∧ q.val = j.val - i.val) := by
                rintro ⟨hp0, hqt⟩
                apply hpq
                ext <;> simp [hp0, hqt, Fin.val_top]
              have hp1 : p.val ≤ q.val := hpq_le
              have hq1 : q.val ≤ j.val - i.val := by have := q.isLt; omega
              simp only [e, Matrix.intervalEmb_apply_val]
              omega
            exact (hstep (e p) (e q) hlt_k).1
        have hAEsub : ∀ p q : Fin (j.val - i.val + 1), (p, q) ≠ (0, ⊤) →
            (A.val.submatrix e e * E.submatrix e e -
              E.submatrix e e * A.val.submatrix e e) p q = 0 := by
          intro p q hpq
          rw [← hA.submatrix_mul hE e he_ord, ← hE.submatrix_mul hA e he_ord,
            Matrix.sub_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, ← Matrix.sub_apply]
          by_cases hqp : q < p
          · rw [Matrix.sub_apply, (hA.mul hE) (Matrix.strictMono_intervalEmb i j hij_le hqp),
              (hE.mul hA) (Matrix.strictMono_intervalEmb i j hij_le hqp), sub_zero]
          · have hpq_le : p ≤ q := not_lt.mp hqp
            have hlt_k : (e q).val - (e p).val < k := by
              have hne : ¬ (p.val = 0 ∧ q.val = j.val - i.val) := by
                rintro ⟨hp0, hqt⟩
                apply hpq
                ext <;> simp [hp0, hqt, Fin.val_top]
              have hp1 : p.val ≤ q.val := hpq_le
              have hq1 : q.val ≤ j.val - i.val := by have := q.isLt; omega
              simp only [e, Matrix.intervalEmb_apply_val]
              omega
            exact (hstep (e p) (e q) hlt_k).2
        have hsub00 : E.submatrix e e 0 0 = eDiag i := by
          simp [e, hdiag i]
        have hsubtt : E.submatrix e e ⊤ ⊤ = eDiag j := by
          have htop : (⊤ : Fin (j.val - i.val + 1)) = Fin.last (j.val - i.val) := rfl
          simp [e, htop, hdiag j]
        have hA00 : A.val.submatrix e e 0 0 = A.val i i := by simp [e]
        have hAtt : A.val.submatrix e e ⊤ ⊤ = A.val j j := by
          have htop : (⊤ : Fin (j.val - i.val + 1)) = Fin.last (j.val - i.val) := rfl
          simp [e, htop]
        have hcase : E.submatrix e e 0 0 = E.submatrix e e ⊤ ⊤ ∨
            Function.Surjective
              (Ring.leftMulSubRightMul (A.val.submatrix e e 0 0) (A.val.submatrix e e ⊤ ⊤)) := by
          rw [hsub00, hsubtt, hA00, hAtt, or_iff_not_imp_right]
          exact hsurj i j hij_lt
        exact exists_corner_entry_of_workhorse hn2 hAsub hEsub hEsub2 hAEsub
          (hsub00 ▸ he i) (hsubtt ▸ he j) hcase
      let E' : Matrix (Fin n) (Fin n) R :=
        Matrix.of fun i j ↦
          if hdiff : j.val - i.val = k then (hcorner i j hdiff).choose else E i j
      have hE'tri : E'.IsUpperTriangular := by
        intro i j hji
        have hneq : j.val - i.val ≠ k := by
          have hlt : j.val < i.val := hji
          omega
        simp [E', hneq, hE hji]
      have hE'diag : ∀ i : Fin n, E' i i = eDiag i := fun i ↦ by
        have hneq : i.val - i.val ≠ k := by omega
        simp [E', hdiag i]
      have hE'agree : ∀ a b : Fin n, b.val - a.val < k → E' a b = E a b := fun a b hab ↦ by
        have hneq : b.val - a.val ≠ k := by omega
        simp [E', hneq]
      refine ⟨E', hE'tri, hE'diag, fun i j hij ↦ ?_⟩
      by_cases hlt : j.val - i.val < k
      · obtain ⟨h1, h2⟩ := upper_mul_sub_eq_of_lt hA hE hE'tri hE'agree hlt
        exact ⟨h1.trans (hstep i j hlt).1, h2.trans (hstep i j hlt).2⟩
      · have hdiff : j.val - i.val = k := by omega
        have hij_le : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
        let e := Matrix.intervalEmb i j hij_le
        have he_ord := Matrix.ordConnected_range_intervalEmb i j hij_le
        have hspec := (hcorner i j hdiff).choose_spec
        let E_loc : Matrix (Fin (j.val - i.val + 1)) (Fin (j.val - i.val + 1)) R :=
          Matrix.of fun p q ↦
            if p = 0 ∧ q = ⊤ then (hcorner i j hdiff).choose else E.submatrix e e p q
        have hsub_eq : E'.submatrix e e = E_loc := by
          ext p q
          simp only [Matrix.submatrix_apply, E_loc, Matrix.of_apply]
          by_cases hpq : p = 0 ∧ q = ⊤
          · rcases hpq with ⟨rfl, rfl⟩
            have htop : (⊤ : Fin (j.val - i.val + 1)) = Fin.last (j.val - i.val) := rfl
            simp only [e, Matrix.intervalEmb_zero, htop, Matrix.intervalEmb_last,
              and_self, ↓reduceIte, E', Matrix.of_apply]
            split_ifs
            rfl
          · have hneq : (e q).val - (e p).val ≠ k := by
              have hne : ¬ (p.val = 0 ∧ q.val = j.val - i.val) := by
                rintro ⟨hp0, hqt⟩
                apply hpq
                exact ⟨Fin.ext hp0, Fin.ext (by simpa [Fin.val_top] using hqt)⟩
              have hq1 : q.val ≤ j.val - i.val := by have := q.isLt; omega
              simp only [e, Matrix.intervalEmb_apply_val]
              omega
            simp only [hpq, ↓reduceIte, E', Matrix.of_apply]
            split_ifs with heq <;> first | rfl | exact False.elim (hneq heq)
        have htop : (⊤ : Fin (j.val - i.val + 1)) = Fin.last (j.val - i.val) := rfl
        have hE'sub_mul : (E' * E') i j = (E_loc * E_loc) 0 ⊤ := by
          have h := congrArg (fun M : Matrix _ _ R ↦ M 0 ⊤) (hE'tri.submatrix_mul hE'tri e he_ord)
          simpa [e, htop, hsub_eq] using h
        have hAE'sub_mul : (A.val * E') i j = (A.val.submatrix e e * E_loc) 0 ⊤ := by
          have h := congrArg (fun M : Matrix _ _ R ↦ M 0 ⊤) (hA.submatrix_mul hE'tri e he_ord)
          simpa [e, htop, hsub_eq] using h
        have hE'Asub_mul : (E' * A.val) i j = (E_loc * A.val.submatrix e e) 0 ⊤ := by
          have h := congrArg (fun M : Matrix _ _ R ↦ M 0 ⊤) (hE'tri.submatrix_mul hA e he_ord)
          simpa [e, htop, hsub_eq] using h
        have hE'ij_eq : E' i j = E_loc 0 ⊤ := by
          have h := congrArg (fun M : Matrix _ _ R ↦ M 0 ⊤) hsub_eq
          simpa [e, htop] using h
        refine ⟨?_, ?_⟩
        · rw [Matrix.sub_apply, hE'sub_mul, hE'ij_eq, hspec.2.1, sub_self]
        · rw [Matrix.sub_apply, hAE'sub_mul, hE'Asub_mul, hspec.2.2, sub_self]
  obtain ⟨E, hE, hdiag, hfull⟩ := hind n
  have hlt_n : ∀ i j : Fin n, j.val - i.val < n + 1 := fun i j ↦ by
    have := j.isLt
    omega
  refine ⟨⟨E, mem_upperTriangularSubring.mpr hE⟩, ?_, ?_, hdiag⟩
  · ext i j
    exact sub_eq_zero.mp (hfull i j (hlt_n i j)).1
  · ext i j
    exact sub_eq_zero.mp (hfull i j (hlt_n i j)).2

end DiagonalLifting

end upperTriangularSubring

end Matrix

/-! ### 4. Chen's strongly J-clean triangular matrix theorem (`[csj, Theorem 4.4]`) -/

namespace Ring

/-- Any element `x` of a ring `R` admitting a commuting idempotent `e` with
`x - e ∈ Ring.jacobson R` (i.e., a *strongly J-clean* decomposition) is strongly clean via
`x = (1 - e) + (x - (1 - e))`. -/
theorem isStronglyCleanElem_of_isIdempotentElem_sub_mem_jacobson {R : Type*} [Ring R]
    {x e : R} (he : IsIdempotentElem e) (hcomm : Commute x e)
    (hsub : x - e ∈ Ring.jacobson R) : IsStronglyCleanElem x := by
  rw [isStronglyCleanElem_iff_commute_self]
  have hinv : (2 * e - 1) * (2 * e - 1) = 1 := by
    have key : (2 * e - 1) * (2 * e - 1) = 4 * (e * e - e) + 1 := by noncomm_ring
    rw [key, he.eq, sub_self, mul_zero, zero_add]
  have hu2e : IsUnit (2 * e - 1) := isUnit_iff_exists.mpr ⟨2 * e - 1, hinv, hinv⟩
  have huJ : IsUnit (1 + (2 * e - 1) * (x - e)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hsub (2 * e - 1)
  have hprod : (2 * e - 1) * (1 + (2 * e - 1) * (x - e)) = x - (1 - e) := by
    calc (2 * e - 1) * (1 + (2 * e - 1) * (x - e))
        = (2 * e - 1) + ((2 * e - 1) * (2 * e - 1)) * (x - e) := by noncomm_ring
      _ = (2 * e - 1) + (x - e) := by rw [hinv, one_mul]
      _ = x - (1 - e) := by noncomm_ring
  exact ⟨1 - e, he.one_sub, hprod ▸ hu2e.mul huJ, (Commute.one_left x).sub_left hcomm.symm⟩

end Ring

namespace IsLocalRing

section ChenStronglyJClean

/-- **Chen's strongly J-clean triangular matrix theorem**: if `R` is a bleached local ring with
residue division ring isomorphic to `ZMod 2`, then every upper-triangular matrix
`A : Matrix.upperTriangularSubring (Fin n) R` decomposes as `E + (A - E)` with
`IsIdempotentElem E`, `Commute A E`, and
`A - E ∈ Ring.jacobson (Matrix.upperTriangularSubring (Fin n) R)`. -/
theorem exists_commuting_idempotent_sub_mem_jacobson_upperTriangularSubring
    {R : Type*} [Ring R] [IsLocalRing R] [Ring.IsBleached R]
    (hquot : Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2))
    {n : ℕ} (A : Matrix.upperTriangularSubring (Fin n) R) :
    ∃ E : Matrix.upperTriangularSubring (Fin n) R,
      IsIdempotentElem E ∧ Commute A E ∧
        A - E ∈ Ring.jacobson (Matrix.upperTriangularSubring (Fin n) R) := by
  classical
  obtain ⟨e⟩ := hquot
  let eDiag : Fin n → R := fun i ↦ if A.val i i ∈ Ring.jacobson R then 0 else 1
  have he : ∀ i : Fin n, eDiag i = 0 ∨ eDiag i = 1 := fun i ↦ by
    by_cases hi : A.val i i ∈ Ring.jacobson R <;> simp [eDiag, hi]
  have hsurj : ∀ i j : Fin n, i < j →
      ¬ Function.Surjective (Ring.leftMulSubRightMul (A.val i i) (A.val j j)) →
        eDiag i = eDiag j := by
    intro i j _ hnsurj
    by_contra hne
    by_cases hi : A.val i i ∈ Ring.jacobson R <;> by_cases hj : A.val j j ∈ Ring.jacobson R
    · simp [eDiag, hi, hj] at hne
    · have huj : IsUnit (A.val j j) :=
        not_not.mp (mt TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hj)
      exact hnsurj (Ring.IsBleached.surjective_leftMulSubRightMul huj hi).2
    · have hui : IsUnit (A.val i i) :=
        not_not.mp (mt TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hi)
      exact hnsurj (Ring.IsBleached.surjective_leftMulSubRightMul hui hj).1
    · simp [eDiag, hi, hj] at hne
  obtain ⟨E, hEidem, hEcomm, hEdiag⟩ :=
    Matrix.upperTriangularSubring.exists_idempotent_commute_of_diag A eDiag he hsurj
  refine ⟨E, hEidem, hEcomm, Matrix.mem_jacobson_upperTriangularSubring_iff.mpr fun i ↦ ?_⟩
  change A.val i i - E.val i i ∈ Ring.jacobson R
  rw [hEdiag i]
  by_cases hi : A.val i i ∈ Ring.jacobson R
  · simp [eDiag, hi]
  · simp only [eDiag, hi, ↓reduceIte]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (e (Ideal.Quotient.mk (Ring.jacobson R) (A.val i i))) with h0 | h1
    · exfalso
      apply hi
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact e.injective (h0.trans (map_zero e).symm)
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact e.injective (h1.trans (map_one e).symm)

/-- Under the hypotheses of Chen's theorem (`[IsLocalRing R]`, `[Ring.IsBleached R]`,
`Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)`), the upper-triangular matrix ring
`Matrix.upperTriangularSubring (Fin n) R` is strongly clean for every `n : ℕ`. -/
theorem isStronglyCleanRing_upperTriangularSubring_of_quotient_equiv_zmod_two
    {R : Type*} [Ring R] [IsLocalRing R] [Ring.IsBleached R]
    (hquot : Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)) (n : ℕ) :
    Ring.IsStronglyCleanRing (Matrix.upperTriangularSubring (Fin n) R) :=
  ⟨fun A ↦ by
    obtain ⟨E, hE, hcomm, hsub⟩ :=
      exists_commuting_idempotent_sub_mem_jacobson_upperTriangularSubring hquot A
    exact Ring.isStronglyCleanElem_of_isIdempotentElem_sub_mem_jacobson hE hcomm hsub⟩

end ChenStronglyJClean

end IsLocalRing

/-! ### 5. Nontrivial positive and separation witnesses -/

namespace ZMod

/-- The commutative local ring `ZMod 4` (with nonzero nilpotent radical `(2)`) is bleached. -/
theorem isBleached_four : Ring.IsBleached (ZMod 4) :=
  CommRing.toIsBleached (ZMod 4)

end ZMod

namespace DualNumber

/-- Over any (not necessarily commutative) ring `R`, a dual number `x : DualNumber R` lies in
`Ring.jacobson (DualNumber R)` if and only if its scalar part `x.fst` lies in `Ring.jacobson R`. -/
theorem mem_jacobson_iff {R : Type*} [Ring R] {x : DualNumber R} :
    x ∈ Ring.jacobson (DualNumber R) ↔ x.fst ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  simp_rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
    TrivSqZeroExt.fst_mul]
  exact ⟨fun h r ↦ h (TrivSqZeroExt.inl r), fun h y ↦ h y.fst⟩

/-- The noncommutative dual numbers `DualNumber (Quaternion ℝ)` over Hamilton's real quaternions
are bleached (since every element of their Jacobson radical has square zero). -/
theorem isBleached_quaternion_real : Ring.IsBleached (DualNumber (Quaternion ℝ)) := by
  refine Ring.isBleached_of_forall_isNilpotent fun b hb ↦ ?_
  have hfst : b.fst ∈ Ring.jacobson (Quaternion ℝ) := mem_jacobson_iff.mp hb
  rw [IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_bot] at hfst
  refine ⟨2, ?_⟩
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq b, hfst, TrivSqZeroExt.inl_zero, zero_add,
    sq, TrivSqZeroExt.inr_mul_inr]

end DualNumber

namespace IsLocalRing

private lemma ker_castHom_zmod_four :
    RingHom.ker (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = Ring.jacobson (ZMod 4) := by
  ext x
  rw [RingHom.mem_ker, Ring.jacobson_zmod_four, Ideal.mem_span_singleton']
  revert x
  decide

/-- Concrete witness of Chen's theorem: `Matrix.upperTriangularSubring (Fin 3) (ZMod 4)` is
strongly clean (`ZMod 4` is a commutative local bleached ring with radical quotient `≃+* ZMod 2`).
-/
theorem isStronglyCleanRing_upperTriangularSubring_fin_three_zmod_four :
    Ring.IsStronglyCleanRing (Matrix.upperTriangularSubring (Fin 3) (ZMod 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  let _ : Ring.IsBleached (ZMod 4) := ZMod.isBleached_four
  have hquot : Nonempty ((ZMod 4 ⧸ Ring.jacobson (ZMod 4)) ≃+* ZMod 2) :=
    ⟨(Ideal.quotEquivOfEq ker_castHom_zmod_four.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective (by decide : 2 ∣ 4)))⟩
  exact isStronglyCleanRing_upperTriangularSubring_of_quotient_equiv_zmod_two hquot 3

end IsLocalRing

namespace ZMod

/-- Separation witness showing that `(R ⧸ Ring.jacobson R) ≃+* ZMod 2` cannot be omitted in Chen's
strongly J-clean triangular matrix theorem: `ZMod 3` is a nontrivial commutative local bleached
ring, yet `Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ZMod 3))` admits no strongly J-clean
decomposition in `Matrix.upperTriangularSubring (Fin 2) (ZMod 3)`. -/
theorem bleached_local_not_stronglyJClean_three :
    IsLocalRing (ZMod 3) ∧ Ring.IsBleached (ZMod 3) ∧
      ∃ A : Matrix.upperTriangularSubring (Fin 2) (ZMod 3),
        ¬ ∃ E : Matrix.upperTriangularSubring (Fin 2) (ZMod 3),
          IsIdempotentElem E ∧ Commute A E ∧
            A - E ∈ Ring.jacobson (Matrix.upperTriangularSubring (Fin 2) (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : IsLocalRing (ZMod 3) := inferInstanceAs (IsLocalRing (ZMod (3 ^ 1)))
  refine ⟨inferInstance, CommRing.toIsBleached (ZMod 3), ?_⟩
  let A : Matrix.upperTriangularSubring (Fin 2) (ZMod 3) :=
    ⟨Matrix.diagonal (fun _ ↦ (2 : ZMod 3)),
      Matrix.mem_upperTriangularSubring.mpr (Matrix.blockTriangular_diagonal _)⟩
  refine ⟨A, ?_⟩
  rintro ⟨E, hE, -, hsub⟩
  have hJ0 : (A - E).val 0 0 ∈ Ring.jacobson (ZMod 3) :=
    Matrix.mem_jacobson_upperTriangularSubring_iff.mp hsub 0
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hJ0
  have hunit1 : IsUnit (1 + (1 : ZMod 3) * (A.val 0 0 - E.val 0 0)) := hJ0 1
  have hunit2 : IsUnit (1 + (-1 : ZMod 3) * (A.val 0 0 - E.val 0 0)) := hJ0 (-1)
  have hA00 : A.val 0 0 = 2 := by simp [A]
  have hE00_sq : E.val 0 0 * E.val 0 0 = E.val 0 0 := by
    have hEm := Matrix.mem_upperTriangularSubring.mp E.property
    rw [← Matrix.mul_apply_diag_of_isUpperTriangular hEm hEm 0]
    exact congrArg (fun M : Matrix.upperTriangularSubring (Fin 2) (ZMod 3) ↦ M.val 0 0) hE.eq
  have hE00_cases : E.val 0 0 = 0 ∨ E.val 0 0 = 1 := by
    have hmul := mul_eq_zero.mp (show E.val 0 0 * (E.val 0 0 - 1) = 0 by
      rw [mul_sub, mul_one, hE00_sq, sub_self])
    rcases hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rw [hA00] at hunit1 hunit2
  rcases hE00_cases with h0 | h1
  · rw [h0, sub_zero, one_mul] at hunit1
    have hzero : (1 + 2 : ZMod 3) = 0 := by rfl
    rw [hzero] at hunit1
    exact not_isUnit_zero hunit1
  · rw [h1] at hunit2
    have hzero : (1 + (-1 : ZMod 3) * (2 - 1)) = 0 := by ring
    rw [hzero] at hunit2
    exact not_isUnit_zero hunit2

end ZMod
