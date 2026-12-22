/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.SymmetricBanach
public import TauCeti.Analysis.Normed.Algebra.SeparatingIdeal.Semisimple
public import TauCeti.Analysis.Normed.Ring.TwoSidedIdeal

import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.Topology.Algebra.Ring.MaximalIdeals

/-!
# Automatic Involution Continuity on Semisimple Banach `⋆`-Algebras and Jacobson Quotients

This module establishes Johnson's automatic continuity of the involution on semisimple unital
complex Banach `⋆`-algebras and transfers spectra and Hermiticity to `A ⧸ rad(A)`:

1. **Conjugate-opposite Banach algebra** (`StarAlgebra.ConjOpposite`): `B` with reversed
   multiplication `x * y = op (y.unop * x.unop)` and conjugate scalar action
   `c • x = op ((star c) • x.unop)`.
2. **Automatic continuity of `star` on semisimple Banach `⋆`-algebras**
   (`StarAlgebra.star_mem_jacobson_iff`, `StarAlgebra.continuousStar_of_jacobson_eq_bot`).
3. **Jacobson quotient Banach `⋆`-algebra** (`StarAlgebra.JacobsonQuotient`,
   `StarAlgebra.JacobsonQuotient.mkStarAlgHom`,
   `StarAlgebra.JacobsonQuotient.spectrum_mkRingHom_eq`), preserving spectra and Hermiticity
   while possessing a continuous involution.
4. **Unconditional Pták spectral radius inequality**
   (`StarAlgebra.IsHermitianStarAlgebra.norm_le_ptakRadius_of_mem_spectrum`,
   `StarAlgebra.IsHermitianStarAlgebra.spectralRadius_le_ofReal_ptakRadius`) without
   `[ContinuousStar A]`.

## References

* Rudi Brits, Muhammad Hassen, Cheick Toure, *The Multiplicative Kowalski-Slodkowski Theorem for
  Hermitian Algebras*, arXiv:2509.03663 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace StarAlgebra

/-! ### Conjugate-opposite algebra and automatic involution continuity -/

/-- The conjugate-opposite unital Banach algebra of `B` with reversed multiplication
`x * y = op (y.unop * x.unop)` and conjugate scalar action `c • x = op ((star c) • x.unop)`. -/
@[ext]
structure ConjOpposite (B : Type*) where
  /-- Construct an element of `ConjOpposite B` from `B`. -/
  op ::
  /-- Extract the underlying element of `B`. -/
  unop : B

namespace ConjOpposite

section Instances

variable {B : Type*}

instance instAddCommGroup [AddCommGroup B] : AddCommGroup (ConjOpposite B) where
  zero := ⟨0⟩
  add x y := ⟨x.unop + y.unop⟩
  neg x := ⟨-x.unop⟩
  sub x y := ⟨x.unop - y.unop⟩
  add_assoc x y z := ConjOpposite.ext (add_assoc x.unop y.unop z.unop)
  zero_add x := ConjOpposite.ext (zero_add x.unop)
  add_zero x := ConjOpposite.ext (add_zero x.unop)
  nsmul n x := ⟨n • x.unop⟩
  nsmul_zero x := ConjOpposite.ext (zero_nsmul x.unop)
  nsmul_succ n x := ConjOpposite.ext (succ_nsmul x.unop n)
  zsmul n x := ⟨n • x.unop⟩
  zsmul_zero' x := ConjOpposite.ext (zero_zsmul x.unop)
  zsmul_succ' n x := ConjOpposite.ext (by
    change Int.ofNat n.succ • x.unop = Int.ofNat n • x.unop + x.unop
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := ConjOpposite.ext (by
    change Int.negSucc n • x.unop = -(Int.ofNat n.succ • x.unop)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel x := ConjOpposite.ext (neg_add_cancel x.unop)
  add_comm x y := ConjOpposite.ext (add_comm x.unop y.unop)
  sub_eq_add_neg x y := ConjOpposite.ext (sub_eq_add_neg x.unop y.unop)

@[simp, grind =] theorem unop_zero [AddCommGroup B] : (0 : ConjOpposite B).unop = 0 := rfl

@[simp, grind =] theorem unop_add [AddCommGroup B] (x y : ConjOpposite B) :
    (x + y).unop = x.unop + y.unop := rfl

@[simp, grind =] theorem unop_neg [AddCommGroup B] (x : ConjOpposite B) : (-x).unop = -x.unop := rfl

@[simp, grind =] theorem unop_sub [AddCommGroup B] (x y : ConjOpposite B) :
    (x - y).unop = x.unop - y.unop := rfl

instance instRing [Ring B] : Ring (ConjOpposite B) where
  __ := instAddCommGroup
  one := ⟨1⟩
  mul x y := ⟨y.unop * x.unop⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  left_distrib x y z := ConjOpposite.ext (right_distrib y.unop z.unop x.unop)
  right_distrib x y z := ConjOpposite.ext (left_distrib z.unop x.unop y.unop)
  zero_mul x := ConjOpposite.ext (mul_zero x.unop)
  mul_zero x := ConjOpposite.ext (zero_mul x.unop)
  mul_assoc x y z := ConjOpposite.ext (mul_assoc z.unop y.unop x.unop).symm
  one_mul x := ConjOpposite.ext (mul_one x.unop)
  mul_one x := ConjOpposite.ext (one_mul x.unop)
  npow n x := ⟨x.unop ^ n⟩
  npow_zero x := ConjOpposite.ext (pow_zero x.unop)
  npow_succ n x := ConjOpposite.ext (pow_succ' x.unop n)
  natCast_zero := ConjOpposite.ext Nat.cast_zero
  natCast_succ n := ConjOpposite.ext (Nat.cast_succ n)
  intCast_ofNat n := ConjOpposite.ext (Int.cast_natCast n)
  intCast_negSucc n := ConjOpposite.ext (Int.cast_negSucc n)

@[simp, grind =] theorem unop_one [Ring B] : (1 : ConjOpposite B).unop = 1 := rfl

@[simp, grind =] theorem unop_mul [Ring B] (x y : ConjOpposite B) :
    (x * y).unop = y.unop * x.unop := rfl

noncomputable instance instNormedRing [NormedRing B] : NormedRing (ConjOpposite B) where
  __ := instRing
  norm x := ‖x.unop‖
  dist x y := dist x.unop y.unop
  dist_self x := dist_self x.unop
  dist_comm x y := dist_comm x.unop y.unop
  dist_triangle x y z := dist_triangle x.unop y.unop z.unop
  eq_of_dist_eq_zero h := ConjOpposite.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.unop y.unop = ‖(-x + y).unop‖
    rw [unop_add, unop_neg, dist_eq_norm_neg_add]
  norm_mul_le x y := by
    change ‖(x * y).unop‖ ≤ ‖x.unop‖ * ‖y.unop‖
    rw [unop_mul, mul_comm ‖x.unop‖]
    exact norm_mul_le y.unop x.unop

@[simp, grind =] theorem norm_def [NormedRing B] (x : ConjOpposite B) : ‖x‖ = ‖x.unop‖ := rfl

instance instCompleteSpace [NormedRing B] [CompleteSpace B] :
    CompleteSpace (ConjOpposite B) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hf' : CauchySeq (fun n ↦ (f n).unop) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hf ε hε
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hf'
    refine ⟨⟨x⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    exact Metric.tendsto_atTop.mp hx ε hε

instance instSMulComplex {B : Type*} [SMul ℂ B] : SMul ℂ (ConjOpposite B) where
  smul c x := ⟨(star c) • x.unop⟩

@[simp, grind =] theorem unop_smul {B : Type*} [SMul ℂ B] (c : ℂ) (x : ConjOpposite B) :
    (c • x).unop = (star c) • x.unop := rfl

noncomputable instance instAlgebraComplex [Ring B] [Algebra ℂ B] :
    Algebra ℂ (ConjOpposite B) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ B (star c)⟩
      map_one' := ConjOpposite.ext (by simp)
      map_mul' := fun c₁ c₂ ↦ ConjOpposite.ext (by
        change algebraMap ℂ B (star (c₁ * c₂)) =
          algebraMap ℂ B (star c₂) * algebraMap ℂ B (star c₁)
        rw [star_mul, map_mul])
      map_zero' := ConjOpposite.ext (by simp)
      map_add' := fun c₁ c₂ ↦ ConjOpposite.ext (by
        change algebraMap ℂ B (star (c₁ + c₂)) =
          algebraMap ℂ B (star c₁) + algebraMap ℂ B (star c₂)
        rw [star_add, map_add]) }
  commutes' c x := ConjOpposite.ext (by
    change x.unop * algebraMap ℂ B (star c) = algebraMap ℂ B (star c) * x.unop
    exact (Algebra.commute_algebraMap_left (star c) x.unop).symm)
  smul_def' c x := ConjOpposite.ext (by
    change (star c) • x.unop = x.unop * algebraMap ℂ B (star c)
    rw [Algebra.smul_def, Algebra.commute_algebraMap_left])

@[simp, grind =] theorem unop_algebraMap [Ring B] [Algebra ℂ B] (c : ℂ) :
    (algebraMap ℂ (ConjOpposite B) c).unop = algebraMap ℂ B (star c) := rfl

noncomputable instance instNormedAlgebraComplex [NormedRing B] [NormedAlgebra ℂ B] :
    NormedAlgebra ℂ (ConjOpposite B) where
  toAlgebra := instAlgebraComplex
  norm_smul_le c x := by
    rw [norm_def, norm_def, unop_smul]
    simpa only [Complex.norm_conj, Complex.star_def] using norm_smul_le (star c) x.unop

end Instances

/-- The conjugate-opposite algebra isomorphism `b ↦ op (star b)` from `B` to `ConjOpposite B`. -/
def starConjAlgHom (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] :
    B →ₐ[ℂ] ConjOpposite B where
  toFun b := ⟨star b⟩
  map_one' := ConjOpposite.ext (by simp)
  map_mul' x y := ConjOpposite.ext (by simp)
  map_zero' := ConjOpposite.ext (by simp)
  map_add' x y := ConjOpposite.ext (by simp)
  commutes' c := ConjOpposite.ext (by simp [Algebra.algebraMap_eq_smul_one])

@[simp, grind =] theorem unop_starConjAlgHom {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] (b : B) :
    (starConjAlgHom B b).unop = star b := rfl

theorem starConjAlgHom_surjective (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] : Function.Surjective (starConjAlgHom B) :=
  fun x ↦ ⟨star x.unop, ConjOpposite.ext (star_star x.unop)⟩

theorem jacobson_eq_bot_of_jacobson_eq_bot (B : Type*) [Ring B] (hB : Ring.jacobson B = ⊥) :
    Ring.jacobson (ConjOpposite B) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx' : x.unop ∈ Ring.jacobson B := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro a
    obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx ⟨a⟩
    have hmul1 : (1 + x.unop * a) * (↑u⁻¹ : ConjOpposite B).unop = 1 := by
      have h1 : ((↑u⁻¹ : ConjOpposite B) * (1 + ⟨a⟩ * x)).unop = 1 := by
        rw [← hu, Units.inv_mul, unop_one]
      simpa using h1
    have hmul2 : (↑u⁻¹ : ConjOpposite B).unop * (1 + x.unop * a) = 1 := by
      have h2 : ((1 + ⟨a⟩ * x) * (↑u⁻¹ : ConjOpposite B)).unop = 1 := by
        rw [← hu, Units.mul_inv, unop_one]
      simpa using h2
    exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, hmul1⟩, ⟨_, hmul2⟩⟩
  rw [hB, Ideal.mem_bot] at hx'
  exact ConjOpposite.ext hx'

end ConjOpposite

/-- **Star invariance of the Jacobson radical**: in any unital `⋆`-ring `A`, `star x ∈ rad(A)` if
and only if `x ∈ rad(A)`. -/
theorem star_mem_jacobson_iff {A : Type*} [Ring A] [StarRing A] {x : A} :
    star x ∈ Ring.jacobson A ↔ x ∈ Ring.jacobson A := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left, star_involutive.surjective.forall]
  refine forall_congr' fun z ↦ ?_
  rw [← isUnit_star]
  simp

/-- **Automatic continuity of `star` on semisimple Banach `⋆`-algebras**: if `B` is a unital
complex Banach `⋆`-algebra with `Ring.jacobson B = ⊥`, then `star : B → B` is continuous. -/
theorem continuousStar_of_jacobson_eq_bot (B : Type*) [NormedRing B] [StarRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [StarModule ℂ B] (hB : Ring.jacobson B = ⊥) :
    ContinuousStar B := by
  have hrad : Ring.jacobson (ConjOpposite B) = ⊥ :=
    ConjOpposite.jacobson_eq_bot_of_jacobson_eq_bot B hB
  have hcont : Continuous (ConjOpposite.starConjAlgHom B).toNonUnitalAlgHom :=
    (ConjOpposite.starConjAlgHom B).toNonUnitalAlgHom.continuous_of_surjective_of_jacobson_eq_bot
      (ConjOpposite.starConjAlgHom_surjective B) hrad
  refine ⟨?_⟩
  have hstar_eq : (star : B → B) =
      ConjOpposite.unop ∘ (ConjOpposite.starConjAlgHom B).toNonUnitalAlgHom := rfl
  rw [hstar_eq]
  have hunop : Continuous (ConjOpposite.unop (B := B)) :=
    Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ h ↦ h⟩
  exact hunop.comp hcont

/-! ### Quotient Banach `⋆`-algebra modulo the Jacobson radical -/

/-- The quotient Banach `⋆`-algebra `A ⧸ rad(A)` of a unital complex Banach `⋆`-algebra `A`
modulo its Jacobson radical `(Ring.jacobson A).toTwoSided`. -/
@[ext]
structure JacobsonQuotient (A : Type*) [Ring A] where
  /-- Construct an element of `JacobsonQuotient A` from `A ⧸ (Ring.jacobson A).toTwoSided`. -/
  mk ::
  /-- Extract the underlying quotient class in `A ⧸ (Ring.jacobson A).toTwoSided`. -/
  toQuotient : A ⧸ (Ring.jacobson A).toTwoSided

namespace JacobsonQuotient

section RingQuot

variable {A : Type*} [Ring A]

instance instAddCommGroup : AddCommGroup (JacobsonQuotient A) where
  zero := ⟨0⟩
  add x y := ⟨x.toQuotient + y.toQuotient⟩
  neg x := ⟨-x.toQuotient⟩
  sub x y := ⟨x.toQuotient - y.toQuotient⟩
  add_assoc x y z := JacobsonQuotient.ext (add_assoc _ _ _)
  zero_add x := JacobsonQuotient.ext (zero_add _)
  add_zero x := JacobsonQuotient.ext (add_zero _)
  nsmul n x := ⟨n • x.toQuotient⟩
  nsmul_zero x := JacobsonQuotient.ext (zero_nsmul _)
  nsmul_succ n x := JacobsonQuotient.ext (succ_nsmul _ n)
  zsmul n x := ⟨n • x.toQuotient⟩
  zsmul_zero' x := JacobsonQuotient.ext (zero_zsmul _)
  zsmul_succ' n x := JacobsonQuotient.ext (by
    change Int.ofNat n.succ • x.toQuotient = Int.ofNat n • x.toQuotient + x.toQuotient
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := JacobsonQuotient.ext (by
    change Int.negSucc n • x.toQuotient = -(Int.ofNat n.succ • x.toQuotient)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel x := JacobsonQuotient.ext (neg_add_cancel _)
  add_comm x y := JacobsonQuotient.ext (add_comm _ _)
  sub_eq_add_neg x y := JacobsonQuotient.ext (sub_eq_add_neg _ _)

@[simp, grind =] theorem toQuotient_zero : (0 : JacobsonQuotient A).toQuotient = 0 := rfl

@[simp, grind =] theorem toQuotient_add (x y : JacobsonQuotient A) :
    (x + y).toQuotient = x.toQuotient + y.toQuotient := rfl

@[simp, grind =] theorem toQuotient_neg (x : JacobsonQuotient A) :
    (-x).toQuotient = -x.toQuotient := rfl

@[simp, grind =] theorem toQuotient_sub (x y : JacobsonQuotient A) :
    (x - y).toQuotient = x.toQuotient - y.toQuotient := rfl

instance instRing : Ring (JacobsonQuotient A) where
  one := ⟨1⟩
  mul x y := ⟨x.toQuotient * y.toQuotient⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  left_distrib _ _ _ := JacobsonQuotient.ext (left_distrib _ _ _)
  right_distrib _ _ _ := JacobsonQuotient.ext (right_distrib _ _ _)
  zero_mul _ := JacobsonQuotient.ext (zero_mul _)
  mul_zero _ := JacobsonQuotient.ext (mul_zero _)
  mul_assoc _ _ _ := JacobsonQuotient.ext (mul_assoc _ _ _)
  one_mul _ := JacobsonQuotient.ext (one_mul _)
  mul_one _ := JacobsonQuotient.ext (mul_one _)
  npow n x := ⟨x.toQuotient ^ n⟩
  npow_zero x := JacobsonQuotient.ext (pow_zero x.toQuotient)
  npow_succ n x := JacobsonQuotient.ext (pow_succ x.toQuotient n)
  natCast_zero := JacobsonQuotient.ext Nat.cast_zero
  natCast_succ n := JacobsonQuotient.ext (Nat.cast_succ n)
  intCast_ofNat n := JacobsonQuotient.ext (Int.cast_natCast n)
  intCast_negSucc n := JacobsonQuotient.ext (Int.cast_negSucc n)

@[simp, grind =] theorem toQuotient_one : (1 : JacobsonQuotient A).toQuotient = 1 := rfl

@[simp, grind =] theorem toQuotient_mul (x y : JacobsonQuotient A) :
    (x * y).toQuotient = x.toQuotient * y.toQuotient := rfl

instance instNontrivial [Nontrivial A] : Nontrivial (JacobsonQuotient A) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hmem : (1 : A) ∈ Ring.jacobson A := by
    rw [← Ideal.mem_toTwoSided,
      ← TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := (Ring.jacobson A).toTwoSided),
      TwoSidedIdeal.Quotient.mk_one]
    exact congrArg toQuotient h
  have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem (-1)
  simp at hu

/-- Canonical quotient map `mkRingHom : A →+* JacobsonQuotient A`. -/
def mkRingHom : A →+* JacobsonQuotient A where
  toFun a := ⟨TwoSidedIdeal.Quotient.mk (Ring.jacobson A).toTwoSided a⟩
  map_one' := JacobsonQuotient.ext (TwoSidedIdeal.Quotient.mk_one (Ring.jacobson A).toTwoSided)
  map_mul' a b := JacobsonQuotient.ext (map_mul _ a b)
  map_zero' := JacobsonQuotient.ext (map_zero _)
  map_add' a b := JacobsonQuotient.ext (map_add _ a b)

@[simp, grind =] theorem toQuotient_mkRingHom (a : A) :
    (mkRingHom a).toQuotient = TwoSidedIdeal.Quotient.mk (Ring.jacobson A).toTwoSided a :=
  rfl

theorem mkRingHom_surjective : Function.Surjective (mkRingHom (A := A)) := by
  intro x
  obtain ⟨a, ha⟩ := TwoSidedIdeal.Quotient.mk_surjective (Ring.jacobson A).toTwoSided x.toQuotient
  exact ⟨a, JacobsonQuotient.ext ha⟩

@[simp, grind =] theorem mkRingHom_eq_zero_iff {a : A} :
    mkRingHom a = 0 ↔ a ∈ Ring.jacobson A := by
  rw [← Ideal.mem_toTwoSided, ← TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← toQuotient_mkRingHom,
    ← toQuotient_zero]
  exact ⟨fun h ↦ h ▸ rfl, JacobsonQuotient.ext⟩

theorem mkRingHom_eq_iff {a b : A} :
    mkRingHom a = mkRingHom b ↔ a - b ∈ Ring.jacobson A := by
  rw [← sub_eq_zero, ← map_sub, mkRingHom_eq_zero_iff]

/-- Units lift modulo `Ring.jacobson A`. -/
instance isLocalHom_mkRingHom : IsLocalHom (mkRingHom (A := A)) where
  map_nonunit a ha := by
    rcases ha with ⟨u, hu⟩
    obtain ⟨b, hb⟩ := mkRingHom_surjective (A := A) (↑u⁻¹ : JacobsonQuotient A)
    have h1 : 1 - a * b ∈ Ring.jacobson A := by
      rw [← mkRingHom_eq_zero_iff, map_sub, map_one, map_mul, ← hu, hb, Units.mul_inv, sub_self]
    have h2 : 1 - b * a ∈ Ring.jacobson A := by
      rw [← mkRingHom_eq_zero_iff, map_sub, map_one, map_mul, ← hu, hb, Units.inv_mul, sub_self]
    obtain ⟨v₁, hv₁⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h1 (-1)
    obtain ⟨v₂, hv₂⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h2 (-1)
    have hr : a * (b * (↑v₁⁻¹ : A)) = 1 := by
      have hab : a * b = (v₁ : A) := by
        calc a * b = 1 + (-1 : A) * (1 - a * b) := by noncomm_ring
          _ = (v₁ : A) := hv₁.symm
      rw [← mul_assoc, hab, Units.mul_inv]
    have hl : ((↑v₂⁻¹ : A) * b) * a = 1 := by
      have hba : b * a = (v₂ : A) := by
        calc b * a = 1 + (-1 : A) * (1 - b * a) := by noncomm_ring
          _ = (v₂ : A) := hv₂.symm
      rw [mul_assoc, hba, Units.inv_mul]
    exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, hr⟩, ⟨_, hl⟩⟩

@[grind =] theorem isUnit_mkRingHom_iff {a : A} :
    IsUnit (mkRingHom a) ↔ IsUnit a :=
  ⟨isUnit_of_map_unit mkRingHom a, fun h ↦ h.map mkRingHom⟩

/-- `JacobsonQuotient A` has trivial Jacobson radical (`Ring.jacobson (JacobsonQuotient A) = ⊥`). -/
@[simp] theorem jacobson_eq_bot : Ring.jacobson (JacobsonQuotient A) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := mkRingHom_surjective (A := A) x
  rw [Ideal.mem_bot, mkRingHom_eq_zero_iff, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  rw [← isUnit_mkRingHom_iff, map_add, map_one, map_mul]
  exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx (mkRingHom y)

end RingQuot

section StarQuot

variable {A : Type*} [Ring A] [StarRing A]

/-- Additive homomorphism `a ↦ mkRingHom (star a)` descending to `JacobsonQuotient A`. -/
def starAddHom : A →+ JacobsonQuotient A where
  toFun a := mkRingHom (star a)
  map_zero' := by simp
  map_add' a b := by rw [star_add, map_add]

/-- Induced involution on `JacobsonQuotient A` lifted modulo `Ring.jacobson A`. -/
def starFun : JacobsonQuotient A → JacobsonQuotient A :=
  fun x ↦ QuotientAddGroup.lift (AddSubgroup.ofClass (Ring.jacobson A).toTwoSided) starAddHom
    (fun a ha ↦ by
      change mkRingHom (star a) = 0
      rw [mkRingHom_eq_zero_iff, star_mem_jacobson_iff]
      exact Ideal.mem_toTwoSided.mp ha)
    x.toQuotient

private lemma starFun_mkRingHom (a : A) :
    starFun (mkRingHom a) = mkRingHom (star a) := by
  change QuotientAddGroup.lift _ starAddHom _
    (TwoSidedIdeal.Quotient.mk (Ring.jacobson A).toTwoSided a) = _
  rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
  exact QuotientAddGroup.lift_mk _ _ _

instance instStarRing : StarRing (JacobsonQuotient A) where
  star := starFun
  star_involutive x := by
    obtain ⟨a, rfl⟩ := mkRingHom_surjective (A := A) x
    rw [starFun_mkRingHom, starFun_mkRingHom, star_star]
  star_add x y := by
    obtain ⟨a, rfl⟩ := mkRingHom_surjective (A := A) x
    obtain ⟨b, rfl⟩ := mkRingHom_surjective (A := A) y
    change starFun (mkRingHom a + mkRingHom b) = starFun (mkRingHom a) + starFun (mkRingHom b)
    rw [← map_add, starFun_mkRingHom, starFun_mkRingHom, starFun_mkRingHom, star_add, map_add]
  star_mul x y := by
    obtain ⟨a, rfl⟩ := mkRingHom_surjective (A := A) x
    obtain ⟨b, rfl⟩ := mkRingHom_surjective (A := A) y
    change starFun (mkRingHom a * mkRingHom b) = starFun (mkRingHom b) * starFun (mkRingHom a)
    rw [← map_mul, starFun_mkRingHom, starFun_mkRingHom, starFun_mkRingHom, star_mul, map_mul]

@[simp, grind =] theorem star_mkRingHom (a : A) :
    star (mkRingHom a) = mkRingHom (star a) :=
  starFun_mkRingHom a

end StarQuot

section NormedAlgQuot

local instance instIsClosedJacobsonTwoSided {A : Type*} [NormedRing A]
    [CompleteSpace A] : IsClosed ((Ring.jacobson A).toTwoSided : Set A) := by
  rw [Ideal.coe_toTwoSided]
  exact Ring.isClosed_jacobson_of_isOpen_isUnit Units.isOpen

noncomputable instance instNormedRing {A : Type*} [NormedRing A]
    [CompleteSpace A] : NormedRing (JacobsonQuotient A) where
  __ := instRing
  norm x := ‖x.toQuotient‖
  dist x y := dist x.toQuotient y.toQuotient
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  eq_of_dist_eq_zero h := JacobsonQuotient.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.toQuotient y.toQuotient = ‖(-x + y).toQuotient‖
    rw [toQuotient_add, toQuotient_neg, dist_eq_norm_neg_add]
  norm_mul_le x y := by
    change ‖(x * y).toQuotient‖ ≤ ‖x.toQuotient‖ * ‖y.toQuotient‖
    rw [toQuotient_mul]
    exact norm_mul_le _ _

@[simp, grind =] theorem norm_def {A : Type*} [NormedRing A]
    [CompleteSpace A] (x : JacobsonQuotient A) : ‖x‖ = ‖x.toQuotient‖ := rfl

instance instCompleteSpace {A : Type*} [NormedRing A]
    [CompleteSpace A] : CompleteSpace (JacobsonQuotient A) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hf' : CauchySeq (fun n ↦ (f n).toQuotient) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hf ε hε
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hf'
    refine ⟨⟨x⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    exact Metric.tendsto_atTop.mp hx ε hε

/-- Quotient norm contraction `‖mkRingHom a‖ ≤ ‖a‖`. -/
theorem norm_mkRingHom_le {A : Type*} [NormedRing A] [CompleteSpace A]
    (a : A) : ‖mkRingHom a‖ ≤ ‖a‖ := by
  rw [norm_def, toQuotient_mkRingHom]
  exact TwoSidedIdeal.Quotient.norm_mk_le (Ring.jacobson A).toTwoSided a

/-- Continuity of the canonical quotient map `mkRingHom`. -/
@[fun_prop] theorem continuous_mkRingHom {A : Type*} [NormedRing A]
    [CompleteSpace A] : Continuous (mkRingHom (A := A)) :=
  AddMonoidHomClass.continuous_of_bound mkRingHom 1 fun a ↦ by
    simpa only [one_mul] using norm_mkRingHom_le a

instance instSMulComplex {A : Type*} [Ring A] [Algebra ℂ A] : SMul ℂ (JacobsonQuotient A) where
  smul c x := ⟨c • x.toQuotient⟩

@[simp, grind =] theorem toQuotient_smul {A : Type*} [Ring A] [Algebra ℂ A]
    (c : ℂ) (x : JacobsonQuotient A) :
    (c • x).toQuotient = c • x.toQuotient := rfl

noncomputable instance instAlgebraComplex {A : Type*} [Ring A] [Algebra ℂ A] :
    Algebra ℂ (JacobsonQuotient A) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ mkRingHom (algebraMap ℂ A c)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  commutes' c x := by
    obtain ⟨a, rfl⟩ := mkRingHom_surjective (A := A) x
    change mkRingHom (algebraMap ℂ A c) * mkRingHom a = mkRingHom a * mkRingHom (algebraMap ℂ A c)
    rw [← map_mul, ← map_mul, Algebra.commutes]
  smul_def' c x := by
    obtain ⟨a, rfl⟩ := mkRingHom_surjective (A := A) x
    refine JacobsonQuotient.ext ?_
    change c • (mkRingHom a).toQuotient =
      (mkRingHom (algebraMap ℂ A c) * mkRingHom a).toQuotient
    rw [toQuotient_mul, toQuotient_mkRingHom, toQuotient_mkRingHom, ← map_mul, ← Algebra.smul_def,
      ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk,
      ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
    rfl

noncomputable instance instNormedAlgebra {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] : NormedAlgebra ℂ (JacobsonQuotient A) where
  toAlgebra := instAlgebraComplex
  norm_smul_le c x := by
    rw [norm_def, norm_def, toQuotient_smul]
    exact norm_smul_le c x.toQuotient

@[simp, grind =] theorem algebraMap_eq_mkRingHom {A : Type*} [Ring A] [Algebra ℂ A]
    (z : ℂ) :
    algebraMap ℂ (JacobsonQuotient A) z = mkRingHom (algebraMap ℂ A z) :=
  rfl

/-- Spectrum preservation `spectrum ℂ (mkRingHom a) = spectrum ℂ a` in `JacobsonQuotient A`. -/
@[simp, grind =] theorem spectrum_mkRingHom_eq {A : Type*} [Ring A] [Algebra ℂ A]
    (a : A) :
    spectrum ℂ (mkRingHom a) = spectrum ℂ a := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff, algebraMap_eq_mkRingHom z, ← map_sub,
    isUnit_mkRingHom_iff]

/-- Quasispectrum preservation `quasispectrum ℂ (mkRingHom a) = quasispectrum ℂ a`. -/
@[simp, grind =] theorem quasispectrum_mkRingHom_eq {A : Type*} [Ring A] [Algebra ℂ A]
    (a : A) :
    quasispectrum ℂ (mkRingHom a) = quasispectrum ℂ a := by
  rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero,
    spectrum_mkRingHom_eq]

instance instStarModule {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] :
    StarModule ℂ (JacobsonQuotient A) where
  star_smul c x := by
    obtain ⟨a, rfl⟩ := mkRingHom_surjective (A := A) x
    have hsm : c • mkRingHom a = mkRingHom (c • a) := by
      rw [Algebra.smul_def, Algebra.smul_def, algebraMap_eq_mkRingHom, ← map_mul]
    rw [hsm, star_mkRingHom, star_mkRingHom, star_smul, Algebra.smul_def, Algebra.smul_def,
      algebraMap_eq_mkRingHom, ← map_mul]

/-- Canonical surjective unital `⋆`-algebra quotient homomorphism `A →⋆ₐ[ℂ] JacobsonQuotient A`. -/
def mkStarAlgHom {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] :
    A →⋆ₐ[ℂ] JacobsonQuotient A where
  toFun := mkRingHom
  map_one' := mkRingHom.map_one
  map_mul' := mkRingHom.map_mul
  map_zero' := mkRingHom.map_zero
  map_add' := mkRingHom.map_add
  commutes' c := (algebraMap_eq_mkRingHom c).symm
  map_star' a := (star_mkRingHom a).symm

@[simp, grind =] theorem coe_mkStarAlgHom {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] :
    (mkStarAlgHom (A := A) : A → JacobsonQuotient A) = mkRingHom := by
  ext a
  rfl

theorem mkStarAlgHom_surjective {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] :
    Function.Surjective (mkStarAlgHom (A := A)) :=
  mkRingHom_surjective

@[fun_prop] theorem continuous_mkStarAlgHom {A : Type*} [NormedRing A] [StarRing A]
    [Algebra ℂ A] [CompleteSpace A] :
    Continuous (mkStarAlgHom (A := A)) :=
  continuous_mkRingHom

@[grind =] theorem ptakRadius_mkStarAlgHom {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) :
    ptakRadius (mkStarAlgHom a) = ptakRadius a := by
  rw [ptakRadius_def, ptakRadius_def, coe_mkStarAlgHom, star_mkRingHom, ← map_mul,
    quasispectrum_mkRingHom_eq]

@[grind =] theorem mem_spectralNonnegCone_mkStarAlgHom_iff {A : Type*} [Ring A]
    [StarRing A] [Algebra ℂ A] {h : A}
    (hh : IsSelfAdjoint h) :
    mkStarAlgHom h ∈ spectralNonnegCone (JacobsonQuotient A) ↔ h ∈ spectralNonnegCone A := by
  rw [mem_spectralNonnegCone_iff, mem_spectralNonnegCone_iff, coe_mkStarAlgHom,
    spectrum_mkRingHom_eq]
  have hsa : IsSelfAdjoint (mkRingHom h) ↔ IsSelfAdjoint h := by
    rw [IsSelfAdjoint, star_mkRingHom, hh.star_eq]
    simp [hh]
  exact and_congr_left fun _ ↦ hsa

/-- Automatic continuity of `star` on `JacobsonQuotient A`. -/
instance instContinuousStar {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [StarModule ℂ A] : ContinuousStar (JacobsonQuotient A) :=
  continuousStar_of_jacobson_eq_bot (JacobsonQuotient A) jacobson_eq_bot

/-- Hermiticity transfers from `A` to `JacobsonQuotient A`. -/
instance instIsHermitianStarAlgebra {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [IsHermitianStarAlgebra A] :
    IsHermitianStarAlgebra (JacobsonQuotient A) where
  im_eq_zero_of_isSelfAdjoint {h} hh z hz := by
    obtain ⟨a, rfl⟩ := mkStarAlgHom_surjective (A := A) h
    set h₀ : A := (2⁻¹ : ℂ) • (a + star a)
    have hh₀_sa : IsSelfAdjoint h₀ := by
      rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
      simp [h₀]
    have hmk : mkStarAlgHom h₀ = mkStarAlgHom a := by
      have hh' : star (mkStarAlgHom a) = mkStarAlgHom a := hh.star_eq
      have h2 : mkStarAlgHom a + mkStarAlgHom a = (2 : ℂ) • mkStarAlgHom a := by
        rw [show (2 : ℂ) = 1 + 1 from one_add_one_eq_two.symm, add_smul, one_smul]
      rw [map_smul, map_add, map_star, hh', h2, smul_smul]
      norm_num
    rw [← hmk, coe_mkStarAlgHom, spectrum_mkRingHom_eq] at hz
    exact IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hh₀_sa z hz

end NormedAlgQuot

end JacobsonQuotient

/-! ### Unconditional Pták inequality (without `ContinuousStar A`) -/

namespace IsHermitianStarAlgebra

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarModule ℂ A] [IsHermitianStarAlgebra A]

/-- **Pták's Fundamental Spectral Radius Inequality (spectrum form, without `ContinuousStar A`)**:
in any unital Hermitian complex Banach `⋆`-algebra `A`, `‖z‖ ≤ ptakRadius a` for every
`z ∈ spectrum ℂ a`. -/
theorem norm_le_ptakRadius_of_mem_spectrum (a : A) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    ‖z‖ ≤ ptakRadius a := by
  have hz' : z ∈ spectrum ℂ (JacobsonQuotient.mkStarAlgHom a) := by
    rw [JacobsonQuotient.coe_mkStarAlgHom, JacobsonQuotient.spectrum_mkRingHom_eq]
    exact hz
  exact (StarAlgebra.norm_le_ptakRadius_of_mem_spectrum
    (JacobsonQuotient.mkStarAlgHom a) hz').trans_eq (JacobsonQuotient.ptakRadius_mkStarAlgHom a)

/-- **Pták's Fundamental Spectral Radius Inequality (quasispectrum form, without
`ContinuousStar A`)**. -/
theorem norm_le_ptakRadius_of_mem_quasispectrum (a : A) {z : ℂ}
    (hz : z ∈ quasispectrum ℂ a) : ‖z‖ ≤ ptakRadius a := by
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hz
  exact hz.elim (norm_le_ptakRadius_of_mem_spectrum a)
    fun h0 ↦ h0 ▸ norm_zero.trans_le (ptakRadius_nonneg a)

/-- Real supremum form of Pták's fundamental inequality without `ContinuousStar A`. -/
theorem sSup_norm_quasispectrum_le_ptakRadius (a : A) :
    sSup ((‖·‖) '' quasispectrum ℂ a) ≤ ptakRadius a := by
  refine csSup_le ⟨0, ⟨0, quasispectrum.zero_mem ℂ a, norm_zero⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact norm_le_ptakRadius_of_mem_quasispectrum a hz

/-- `ℝ≥0∞` spectral radius form of Pták's fundamental inequality without `ContinuousStar A`. -/
theorem spectralRadius_le_ofReal_ptakRadius (a : A) :
    spectralRadius ℂ a ≤ ENNReal.ofReal (ptakRadius a) := by
  refine iSup₂_le fun z hz ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_ptakRadius_of_mem_quasispectrum a hz)

end IsHermitianStarAlgebra

end StarAlgebra
