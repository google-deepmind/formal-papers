/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.TwoSidedIdeal.MaxLeftQuotient

import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The Extended Centroid and Martindale's Linear Independence Theorem

This module defines the extended centroid `Ring.ExtendedCentroid R` of an associative unital ring
`R` as the center of its Utumi maximal left ring of quotients `Ring.MaxLeftQuotient R`, proves
that `Ring.ExtendedCentroid R` is a field whenever `R` is a prime ring, and establishes the
one-sided and full two-sided Martindale–Brešar linear independence theorems over the extended
centroid. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Ring.ExtendedCentroid`: the extended centroid `C(R) = Z(MaxLeftQuotient R)` of a ring `R`,
  equipped with `CommRing` and `Algebra (ExtendedCentroid R) (MaxLeftQuotient R)` instances.
* `Ring.ExtendedCentroid.equivCenter`: the canonical ring isomorphism
  `ExtendedCentroid R ≃+* Subring.center (MaxLeftQuotient R)`.
* `Ring.ExtendedCentroid.centerHom`: the canonical injective ring embedding
  `Subring.center R →+* ExtendedCentroid R`.

## Main results

* `Ring.ExtendedCentroid.isField`, `Ring.ExtendedCentroid.instFieldExtendedCentroid`: the extended
  centroid of a prime ring is a field.
* `Ring.ExtendedCentroid.eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_right`,
  `Ring.ExtendedCentroid.eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_left`:
  one-sided Martindale linear independence theorems over the extended centroid.
* `Ring.ExtendedCentroid.exists_smul_eq_of_mul_coeHom_mul_eq`,
  `Ring.ExtendedCentroid.not_linearIndependent_of_mul_coeHom_mul_eq`: two-element proportionality
  and linear dependence corollaries of Martindale's theorem.
* `Ring.ExtendedCentroid.mem_span_right_of_sum_mul_coeHom_mul_eq_of_linearIndependent_left`,
  `Ring.ExtendedCentroid.mem_span_left_of_sum_mul_coeHom_mul_eq_of_linearIndependent_right`:
  full two-sided Martindale–Brešar linear independence theorems.
* `Ring.ExtendedCentroid.exists_smul_eq_matrix_rat`,
  `Ring.ExtendedCentroid.prod_rat_sharpness_witness`: positive (`M₂(ℚ)`) and sharpness (`ℚ × ℚ`)
  witnesses illustrating the primality hypothesis.

## References

* Y. Utumi, *On quotient rings*, Osaka Mathematical Journal 8 (1956), 1--18,
  doi:10.18910/8001.
* W. S. Martindale III, *Prime rings satisfying a generalized polynomial identity*, Journal of
  Algebra 12 (1969), 576--584, doi:10.1016/0021-8693(69)90029-5.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, New
  York (1999), doi:10.1007/978-1-4612-0525-8.
* M. Brešar, *Introduction to Noncommutative Algebra*, Universitext, Springer, Cham (2014),
  doi:10.1007/978-3-319-08693-4.
* Xiaofei Qi, Jinchuan Hou, *Strong skew commutativity preserving maps on von Neumann algebras*,
  arXiv:1204.1841 (2012) (source licensed under CC BY 3.0).

## Tags

extended centroid, Utumi quotient ring, prime ring, Martindale lemma, Brešar theorem
-/

public section

namespace Ring

universe u

/-- The extended centroid `C(R)` of an associative unital ring `R`, defined as the center of its
maximal left ring of quotients `MaxLeftQuotient R`. -/
@[ext]
structure ExtendedCentroid (R : Type u) [Ring R] : Type u where
  /-- The underlying central element of `MaxLeftQuotient R`. -/
  val : MaxLeftQuotient R
  /-- Proof that `val` lies in the center of `MaxLeftQuotient R`. -/
  mem_center : val ∈ Set.center (MaxLeftQuotient R)

namespace ExtendedCentroid

section Basic

variable {R : Type u} [Ring R]

/-- The projection `ExtendedCentroid.val : ExtendedCentroid R → MaxLeftQuotient R` is injective. -/
theorem val_injective : Function.Injective (ExtendedCentroid.val (R := R)) :=
  fun _ _ h ↦ ExtendedCentroid.ext h

/-- Injectivity equivalence for `ExtendedCentroid.val`. -/
@[simp]
theorem val_inj {c₁ c₂ : ExtendedCentroid R} : c₁.val = c₂.val ↔ c₁ = c₂ :=
  val_injective.eq_iff

instance instZero : Zero (ExtendedCentroid R) :=
  ⟨⟨0, Set.zero_mem_center⟩⟩

instance instOne : One (ExtendedCentroid R) :=
  ⟨⟨1, Set.one_mem_center⟩⟩

instance instAdd : Add (ExtendedCentroid R) :=
  ⟨fun c₁ c₂ ↦ ⟨c₁.val + c₂.val, Set.add_mem_center c₁.mem_center c₂.mem_center⟩⟩

instance instNeg : Neg (ExtendedCentroid R) :=
  ⟨fun c ↦ ⟨-c.val, Set.neg_mem_center c.mem_center⟩⟩

instance instSub : Sub (ExtendedCentroid R) :=
  ⟨fun c₁ c₂ ↦ ⟨c₁.val - c₂.val, (Subring.center _).sub_mem c₁.mem_center c₂.mem_center⟩⟩

instance instMul : Mul (ExtendedCentroid R) :=
  ⟨fun c₁ c₂ ↦ ⟨c₁.val * c₂.val, Set.mul_mem_center c₁.mem_center c₂.mem_center⟩⟩

instance instCommRing : CommRing (ExtendedCentroid R) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  mul := (· * ·)
  nsmul n c := ⟨n • c.val, nsmul_mem (show c.val ∈ Subring.center _ from c.mem_center) n⟩
  zsmul n c := ⟨n • c.val, (Subring.center _).zsmul_mem c.mem_center n⟩
  npow n c := ⟨c.val ^ n, (Subring.center _).pow_mem c.mem_center n⟩
  natCast n := ⟨n, Set.natCast_mem_center _ n⟩
  intCast n := ⟨n, Set.intCast_mem_center _ n⟩
  add_assoc a b c := val_injective (add_assoc a.val b.val c.val)
  zero_add a := val_injective (zero_add a.val)
  add_zero a := val_injective (add_zero a.val)
  nsmul_zero a := val_injective (zero_nsmul a.val)
  nsmul_succ n a := val_injective (succ_nsmul a.val n)
  add_comm a b := val_injective (add_comm a.val b.val)
  mul_assoc a b c := val_injective (mul_assoc a.val b.val c.val)
  one_mul a := val_injective (one_mul a.val)
  mul_one a := val_injective (mul_one a.val)
  npow_zero a := val_injective (pow_zero a.val)
  npow_succ n a := val_injective (pow_succ a.val n)
  zero_mul a := val_injective (zero_mul a.val)
  mul_zero a := val_injective (mul_zero a.val)
  left_distrib a b c := val_injective (left_distrib a.val b.val c.val)
  right_distrib a b c := val_injective (right_distrib a.val b.val c.val)
  natCast_zero := val_injective Nat.cast_zero
  natCast_succ n := val_injective (Nat.cast_succ n)
  sub_eq_add_neg a b := val_injective (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := val_injective (zero_zsmul a.val)
  zsmul_succ' n a := val_injective (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := val_injective (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := val_injective (neg_add_cancel a.val)
  intCast_ofNat n := val_injective (Int.cast_natCast n)
  intCast_negSucc n := val_injective (Int.cast_negSucc n)
  mul_comm a b := val_injective (Subring.mem_center_iff.mp a.mem_center b.val).symm

@[simp] theorem coe_zero : (0 : ExtendedCentroid R).val = 0 := rfl

@[simp] theorem coe_one : (1 : ExtendedCentroid R).val = 1 := rfl

@[simp] theorem coe_add (a b : ExtendedCentroid R) : (a + b).val = a.val + b.val := rfl

@[simp] theorem coe_neg (a : ExtendedCentroid R) : (-a).val = -a.val := rfl

@[simp] theorem coe_sub (a b : ExtendedCentroid R) : (a - b).val = a.val - b.val := rfl

@[simp] theorem coe_mul (a b : ExtendedCentroid R) : (a * b).val = a.val * b.val := rfl

theorem coe_nsmul (n : ℕ) (a : ExtendedCentroid R) : (n • a).val = n • a.val := rfl

theorem coe_zsmul (n : ℤ) (a : ExtendedCentroid R) : (n • a).val = n • a.val := rfl

@[simp] theorem coe_pow (a : ExtendedCentroid R) (n : ℕ) : (a ^ n).val = a.val ^ n := rfl

@[simp] theorem coe_natCast (n : ℕ) : (n : ExtendedCentroid R).val = n := rfl

@[simp] theorem coe_intCast (n : ℤ) : (n : ExtendedCentroid R).val = n := rfl

instance instSMul : SMul (ExtendedCentroid R) (MaxLeftQuotient R) :=
  ⟨fun c q ↦ c.val * q⟩

/-- Scalar multiplication by `ExtendedCentroid R` on `MaxLeftQuotient R`. -/
@[simp]
theorem smul_def (c : ExtendedCentroid R) (q : MaxLeftQuotient R) : c • q = c.val * q := rfl

instance instModule : Module (ExtendedCentroid R) (MaxLeftQuotient R) where
  smul := (· • ·)
  one_smul q := by simp only [smul_def, coe_one, one_mul]
  mul_smul c₁ c₂ q := by simp only [smul_def, coe_mul, mul_assoc]
  smul_zero c := by simp only [smul_def, mul_zero]
  smul_add c q₁ q₂ := by simp only [smul_def, mul_add]
  add_smul c₁ c₂ q := by simp only [smul_def, coe_add, add_mul]
  zero_smul q := by simp only [smul_def, coe_zero, zero_mul]

instance instAlgebra : Algebra (ExtendedCentroid R) (MaxLeftQuotient R) where
  algebraMap :=
    { toFun := ExtendedCentroid.val
      map_one' := coe_one
      map_mul' := coe_mul
      map_zero' := coe_zero
      map_add' := coe_add }
  commutes' c q := (Subring.mem_center_iff.mp c.mem_center q).symm
  smul_def' _ _ := rfl

/-- Evaluation of `algebraMap (ExtendedCentroid R) (MaxLeftQuotient R)`. -/
@[simp]
theorem algebraMap_apply (c : ExtendedCentroid R) :
    algebraMap (ExtendedCentroid R) (MaxLeftQuotient R) c = c.val := rfl

/-- Canonical ring isomorphism between `ExtendedCentroid R` and
`Subring.center (MaxLeftQuotient R)`. -/
def equivCenter : ExtendedCentroid R ≃+* Subring.center (MaxLeftQuotient R) where
  toFun c := ⟨c.val, c.mem_center⟩
  invFun z := ⟨z.val, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem equivCenter_apply (c : ExtendedCentroid R) :
    (equivCenter c : MaxLeftQuotient R) = c.val := by rfl

@[simp]
theorem equivCenter_symm_apply_val (z : Subring.center (MaxLeftQuotient R)) :
    (equivCenter.symm z).val = z.val := by rfl

/-- Canonical embedding of the center `Subring.center R` into `ExtendedCentroid R`. -/
def centerHom : Subring.center R →+* ExtendedCentroid R where
  toFun z := ⟨MaxLeftQuotient.coeHom z.val,
    MaxLeftQuotient.coeHom_mem_center_of_mem_center z.property⟩
  map_one' := by ext; exact map_one MaxLeftQuotient.coeHom
  map_mul' _ _ := by ext; exact map_mul MaxLeftQuotient.coeHom _ _
  map_zero' := by ext; exact map_zero MaxLeftQuotient.coeHom
  map_add' _ _ := by ext; exact map_add MaxLeftQuotient.coeHom _ _

@[simp]
theorem centerHom_apply_val (z : Subring.center R) :
    (centerHom z).val = MaxLeftQuotient.coeHom z.val := by rfl

/-- The canonical embedding `centerHom : Subring.center R →+* ExtendedCentroid R` is injective. -/
theorem centerHom_injective : Function.Injective (centerHom (R := R)) := by
  intro z₁ z₂ h
  exact Subtype.ext (MaxLeftQuotient.coeHom_injective (congrArg val h))

/-- Injectivity equivalence for `centerHom`. -/
@[simp]
theorem centerHom_inj {z₁ z₂ : Subring.center R} : centerHom z₁ = centerHom z₂ ↔ z₁ = z₂ :=
  centerHom_injective.eq_iff

private lemma mul_coeHom_smul_right (x : MaxLeftQuotient R) (X : R)
    (c : ExtendedCentroid R) (y : MaxLeftQuotient R) :
    x * MaxLeftQuotient.coeHom X * (c • y) = (c • x) * MaxLeftQuotient.coeHom X * y := by
  have hc := Subring.mem_center_iff.mp c.mem_center (x * MaxLeftQuotient.coeHom X)
  rw [smul_def, smul_def, ← mul_assoc (x * MaxLeftQuotient.coeHom X), hc]
  simp only [mul_assoc]

private lemma sum_mul_coeHom_sum_smul_right {n k : ℕ}
    (A : Fin n → MaxLeftQuotient R) (γ : Fin n → Fin k → ExtendedCentroid R)
    (E : Fin k → MaxLeftQuotient R) (X : R) :
    ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * (∑ s : Fin k, γ i s • E s) =
      ∑ s : Fin k, (∑ i : Fin n, γ i s • A i) * MaxLeftQuotient.coeHom X * E s := by
  calc
    ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * (∑ s : Fin k, γ i s • E s)
        = ∑ i : Fin n, ∑ s : Fin k, (γ i s • A i) * MaxLeftQuotient.coeHom X * E s := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ mul_coeHom_smul_right (A i) X (γ i s) (E s)
    _ = ∑ s : Fin k, (∑ i : Fin n, γ i s • A i) * MaxLeftQuotient.coeHom X * E s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]

private lemma sum_sum_smul_mul_coeHom_left {n k : ℕ}
    (γ : Fin n → Fin k → ExtendedCentroid R) (E : Fin k → MaxLeftQuotient R)
    (B : Fin n → MaxLeftQuotient R) (X : R) :
    ∑ i : Fin n, (∑ s : Fin k, γ i s • E s) * MaxLeftQuotient.coeHom X * B i =
      ∑ s : Fin k, E s * MaxLeftQuotient.coeHom X * (∑ i : Fin n, γ i s • B i) := by
  calc
    ∑ i : Fin n, (∑ s : Fin k, γ i s • E s) * MaxLeftQuotient.coeHom X * B i
        = ∑ i : Fin n, ∑ s : Fin k, E s * MaxLeftQuotient.coeHom X * (γ i s • B i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ (mul_coeHom_smul_right (E s) X (γ i s) (B i)).symm
    _ = ∑ s : Fin k, E s * MaxLeftQuotient.coeHom X * (∑ i : Fin n, γ i s • B i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.mul_sum]

end Basic

section FieldStructure

variable {R : Type u} [Ring R] [IsPrimeRing R]

private lemma range_isDense_of_mem_center_ne_zero {q : MaxLeftQuotient R}
    (hq_mem : q ∈ Set.center (MaxLeftQuotient R)) (hq_ne : q ≠ 0)
    {L : Ideal R} (hL : L.IsDense) (f : L →ₗ[R] R)
    (hq_eq : q = MaxLeftQuotient.ofDenseLinearMap L hL f) :
    Ideal.IsDense (LinearMap.range f) := by
  rw [Ideal.isDense_iff]
  intro x y hx
  let M : Ideal R := L ⊓ Submodule.comap (LinearMap.mulRight R y) L
  have hM : M.IsDense := hL.inf (hL.comap_mulRight y)
  have hmul_mem : ∀ (l : R) (hl : l ∈ M), f ⟨l, hl.1⟩ * y ∈ LinearMap.range f := by
    intro l hl
    have hcomm : q * MaxLeftQuotient.coeHom y = MaxLeftQuotient.coeHom y * q :=
      (Subring.mem_center_iff.mp hq_mem (MaxLeftQuotient.coeHom y)).symm
    have heq : MaxLeftQuotient.coeHom (f ⟨l, hl.1⟩ * y) =
        MaxLeftQuotient.coeHom (f ⟨l * y, hl.2⟩) := by
      calc
        MaxLeftQuotient.coeHom (f ⟨l, hl.1⟩ * y)
            = MaxLeftQuotient.coeHom (f ⟨l, hl.1⟩) * MaxLeftQuotient.coeHom y := by
          rw [map_mul]
        _ = (MaxLeftQuotient.coeHom l * q) * MaxLeftQuotient.coeHom y := by
          rw [hq_eq, MaxLeftQuotient.coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl.1⟩]
        _ = MaxLeftQuotient.coeHom l * (q * MaxLeftQuotient.coeHom y) := by rw [mul_assoc]
        _ = MaxLeftQuotient.coeHom l * (MaxLeftQuotient.coeHom y * q) := by rw [hcomm]
        _ = MaxLeftQuotient.coeHom (l * y) * q := by rw [← mul_assoc, ← map_mul]
        _ = MaxLeftQuotient.coeHom (f ⟨l * y, hl.2⟩) := by
          rw [hq_eq, MaxLeftQuotient.coeHom_mul_ofDenseLinearMap L hL f ⟨l * y, hl.2⟩]
    exact ⟨⟨l * y, hl.2⟩, (MaxLeftQuotient.coeHom_injective heq).symm⟩
  have hne : ∃ (l : R) (hl : l ∈ M), f ⟨l, hl.1⟩ * x ≠ 0 := by
    by_contra! hall
    have hqx : q * MaxLeftQuotient.coeHom x = 0 := by
      refine MaxLeftQuotient.eq_zero_of_forall_coeHom_mul_eq_zero hM fun l hl ↦ ?_
      calc
        MaxLeftQuotient.coeHom l * (q * MaxLeftQuotient.coeHom x)
            = (MaxLeftQuotient.coeHom l * q) * MaxLeftQuotient.coeHom x := by rw [mul_assoc]
        _ = MaxLeftQuotient.coeHom (f ⟨l, hl.1⟩) * MaxLeftQuotient.coeHom x := by
          rw [hq_eq, MaxLeftQuotient.coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl.1⟩]
        _ = MaxLeftQuotient.coeHom (f ⟨l, hl.1⟩ * x) := by rw [← map_mul]
        _ = 0 := by rw [hall l hl, map_zero]
    have hsand : ∀ z : MaxLeftQuotient R, q * z * MaxLeftQuotient.coeHom x = 0 := fun z ↦ by
      rw [← Subring.mem_center_iff.mp hq_mem z, mul_assoc, hqx, mul_zero]
    have hprime : IsPrimeRing (MaxLeftQuotient R) := MaxLeftQuotient.instIsPrimeRing
    rcases (isPrimeRing_iff_forall_mul_mul_eq_zero.mp hprime).2
        q (MaxLeftQuotient.coeHom x) hsand with hq0 | hx0
    · exact hq_ne hq0
    · exact hx (MaxLeftQuotient.coeHom_injective
        (hx0.trans (map_zero MaxLeftQuotient.coeHom).symm))
  obtain ⟨l, hl, hflx⟩ := hne
  exact ⟨f ⟨l, hl.1⟩, hmul_mem l hl, hflx⟩

private lemma injective_of_mem_center_ne_zero {q : MaxLeftQuotient R}
    (hq_mem : q ∈ Set.center (MaxLeftQuotient R)) (hq_ne : q ≠ 0)
    {L : Ideal R} (hL : L.IsDense) (f : L →ₗ[R] R)
    (hq_eq : q = MaxLeftQuotient.ofDenseLinearMap L hL f) :
    Function.Injective f := by
  intro l₁ l₂ hl
  apply sub_eq_zero.mp
  set d : L := l₁ - l₂
  have hd : f d = 0 := by simp [d, hl]
  have hmul : MaxLeftQuotient.coeHom (d : R) * q = 0 := by
    rw [hq_eq, MaxLeftQuotient.coeHom_mul_ofDenseLinearMap L hL f d, hd, map_zero]
  have hsand : ∀ z : MaxLeftQuotient R, MaxLeftQuotient.coeHom (d : R) * z * q = 0 := fun z ↦ by
    rw [mul_assoc, Subring.mem_center_iff.mp hq_mem z, ← mul_assoc, hmul, zero_mul]
  have hprime : IsPrimeRing (MaxLeftQuotient R) := MaxLeftQuotient.instIsPrimeRing
  rcases (isPrimeRing_iff_forall_mul_mul_eq_zero.mp hprime).2
      (MaxLeftQuotient.coeHom (d : R)) q hsand with hd0 | hq0
  · exact Subtype.ext (MaxLeftQuotient.coeHom_injective
      (hd0.trans (map_zero MaxLeftQuotient.coeHom).symm))
  · exact absurd hq0 hq_ne

/-- When `R` is a prime ring, `ExtendedCentroid R` satisfies the `IsField` predicate. -/
theorem isField : IsField (ExtendedCentroid R) where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {c} hc := by
    -- Step 1: Represent `c.val` on a dense left ideal `L` and invert `f : L ≃ₗ[R] range f`.
    have hq_ne : c.val ≠ 0 := fun h ↦ hc (val_injective h)
    obtain ⟨L, hL, f, hq_eq⟩ := MaxLeftQuotient.exists_dense_linearMap c.val
    have hK : Ideal.IsDense (LinearMap.range f) :=
      range_isDense_of_mem_center_ne_zero c.mem_center hq_ne hL f hq_eq
    have hf_inj : Function.Injective f :=
      injective_of_mem_center_ne_zero c.mem_center hq_ne hL f hq_eq
    let e : L ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf_inj
    let g : LinearMap.range f →ₗ[R] R := L.subtype.comp e.symm.toLinearMap
    let qInv : MaxLeftQuotient R := MaxLeftQuotient.ofDenseLinearMap (LinearMap.range f) hK g
    -- Step 2: Verify `c.val * qInv = 1` and `qInv * c.val = 1` by dense left cancellation.
    have hmul_right : c.val * qInv = 1 := by
      refine MaxLeftQuotient.eq_of_forall_coeHom_mul_eq hL fun l hl ↦ ?_
      have he_eq : e ⟨l, hl⟩ = ⟨f ⟨l, hl⟩, ⟨l, hl⟩, rfl⟩ := rfl
      have hge : g ⟨f ⟨l, hl⟩, ⟨l, hl⟩, rfl⟩ = l := by
        change L.subtype (e.symm ⟨f ⟨l, hl⟩, ⟨l, hl⟩, rfl⟩) = l
        rw [← he_eq, e.symm_apply_apply]; rfl
      calc
        MaxLeftQuotient.coeHom l * (c.val * qInv)
            = (MaxLeftQuotient.coeHom l * c.val) * qInv := by rw [mul_assoc]
        _ = MaxLeftQuotient.coeHom (f ⟨l, hl⟩) * qInv := by
          rw [hq_eq, MaxLeftQuotient.coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩]
        _ = MaxLeftQuotient.coeHom (g ⟨f ⟨l, hl⟩, ⟨l, hl⟩, rfl⟩) :=
          MaxLeftQuotient.coeHom_mul_ofDenseLinearMap (LinearMap.range f) hK g
            ⟨f ⟨l, hl⟩, ⟨l, hl⟩, rfl⟩
        _ = MaxLeftQuotient.coeHom l := by rw [hge]
        _ = MaxLeftQuotient.coeHom l * 1 := by rw [mul_one]
    have hmul_left : qInv * c.val = 1 := by
      refine MaxLeftQuotient.eq_of_forall_coeHom_mul_eq hK fun m hm ↦ ?_
      obtain ⟨l, hl⟩ := hm
      have he_eq : e l = ⟨m, ⟨l, hl⟩⟩ := Subtype.ext hl
      have hgm : g ⟨m, ⟨l, hl⟩⟩ = l := by
        change L.subtype (e.symm ⟨m, ⟨l, hl⟩⟩) = l
        rw [← he_eq, e.symm_apply_apply]; rfl
      calc
        MaxLeftQuotient.coeHom m * (qInv * c.val)
            = (MaxLeftQuotient.coeHom m * qInv) * c.val := by rw [mul_assoc]
        _ = MaxLeftQuotient.coeHom (g ⟨m, ⟨l, hl⟩⟩) * c.val :=
          congrArg (· * c.val) (MaxLeftQuotient.coeHom_mul_ofDenseLinearMap
            (LinearMap.range f) hK g ⟨m, ⟨l, hl⟩⟩)
        _ = MaxLeftQuotient.coeHom (l : R) * c.val := by rw [hgm]
        _ = MaxLeftQuotient.coeHom (f l) := by
          rw [hq_eq, MaxLeftQuotient.coeHom_mul_ofDenseLinearMap L hL f l]
        _ = MaxLeftQuotient.coeHom m := by rw [hl]
        _ = MaxLeftQuotient.coeHom m * 1 := by rw [mul_one]
    -- Step 3: Deduce that `qInv` is central in `MaxLeftQuotient R`.
    have hmem : qInv ∈ Set.center (MaxLeftQuotient R) := by
      rw [← Subring.coe_center, SetLike.mem_coe, Subring.mem_center_iff]
      intro z
      have hcomm : z * c.val = c.val * z := Subring.mem_center_iff.mp c.mem_center z
      calc
        z * qInv = (qInv * c.val) * z * qInv := by rw [hmul_left, one_mul]
        _ = qInv * (c.val * z) * qInv := by simp only [mul_assoc]
        _ = qInv * (z * c.val) * qInv := by rw [← hcomm]
        _ = qInv * z * (c.val * qInv) := by simp only [mul_assoc]
        _ = qInv * z := by rw [hmul_right, mul_one]
    exact ⟨⟨qInv, hmem⟩, val_injective hmul_right⟩

/-- When `R` is a prime ring, its extended centroid `ExtendedCentroid R` is a field. -/
noncomputable instance instFieldExtendedCentroid : Field (ExtendedCentroid R) := by
  classical
  exact
    { instCommRing with
      exists_pair_ne := isField.exists_pair_ne
      inv := fun c ↦ if hc : c = 0 then 0 else Classical.choose (isField.mul_inv_cancel hc)
      inv_zero := dite_eq_left rfl
      mul_inv_cancel := fun c hc ↦ by
        rw [dite_eq_right hc]
        exact Classical.choose_spec (isField.mul_inv_cancel hc)
      nnqsmul := _
      qsmul := _ }

end FieldStructure

section MartindaleBresar

variable {R : Type u} [Ring R] [IsPrimeRing R]

private lemma exists_smul_coeHom_eq_of_mul_eq {a b : R} (hb : b ≠ 0)
    (h : ∀ X : R, a * X * b = b * X * a) :
    ∃ c : ExtendedCentroid R, c.val * MaxLeftQuotient.coeHom b = MaxLeftQuotient.coeHom a := by
  -- Step 1: Factor `b * r ↦ a * r` through the dense left ideal `R b R = range ψ`.
  let vb : R → R := fun r ↦ b * r
  let va : R → R := fun r ↦ a * r
  let ψ : (R →₀ R) →ₗ[R] R := Finsupp.linearCombination R vb
  let φ : (R →₀ R) →ₗ[R] R := Finsupp.linearCombination R va
  have hker : LinearMap.ker ψ ≤ LinearMap.ker φ := by
    intro g hg
    rw [LinearMap.mem_ker] at hg ⊢
    refine ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 b (φ g)
      fun X ↦ ?_).resolve_left hb
    calc
      b * X * φ g = b * X * g.sum (fun r x ↦ x * (a * r)) := by
        simp [φ, va, Finsupp.linearCombination_apply]
      _ = g.sum (fun r x ↦ b * X * (x * (a * r))) := by rw [Finsupp.mul_sum]
      _ = g.sum (fun r x ↦ (b * (X * x) * a) * r) :=
        Finsupp.sum_congr fun r _ ↦ by simp only [mul_assoc]
      _ = g.sum (fun r x ↦ (a * (X * x) * b) * r) :=
        Finsupp.sum_congr fun r _ ↦ by rw [h (X * g r)]
      _ = g.sum (fun r x ↦ a * X * (x * (b * r))) :=
        Finsupp.sum_congr fun r _ ↦ by simp only [mul_assoc]
      _ = a * X * g.sum (fun r x ↦ x * (b * r)) := by rw [← Finsupp.mul_sum]
      _ = a * X * ψ g := by simp [ψ, vb, Finsupp.linearCombination_apply]
      _ = 0 := by rw [hg, mul_zero]
  have hrange : Ideal.IsDense (LinearMap.range ψ) := by
    rw [Ideal.isDense_iff]
    intro x y hx
    have hprod : ¬ ∀ t : R, b * t * x = 0 := fun hall ↦
      ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 b x hall).elim hb hx
    push Not at hprod
    obtain ⟨t, ht⟩ := hprod
    refine ⟨b * t, ⟨Finsupp.single (t * y) 1, ?_⟩, ht⟩
    simp [ψ, vb, mul_assoc]
  let f : LinearMap.range ψ →ₗ[R] R :=
    ((LinearMap.ker ψ).liftQ φ hker).comp ψ.quotKerEquivRange.symm.toLinearMap
  have hmem : ∀ r : R, b * r ∈ LinearMap.range ψ := fun r ↦
    ⟨Finsupp.single r 1, by simp [ψ, vb]⟩
  have hf_apply : ∀ r : R, f ⟨b * r, hmem r⟩ = a * r := fun r ↦ by
    have hq : ψ.quotKerEquivRange.symm ⟨b * r, hmem r⟩ =
        (LinearMap.ker ψ).mkQ (Finsupp.single r 1) := by
      have hψ : ψ (Finsupp.single r 1) = b * r := by simp [ψ, vb]
      simpa only [hψ] using ψ.quotKerEquivRange_symm_apply_image (Finsupp.single r 1)
        (hψ.symm ▸ hmem r)
    change ((LinearMap.ker ψ).liftQ φ hker) (ψ.quotKerEquivRange.symm ⟨b * r, hmem r⟩) = a * r
    rw [hq, Submodule.mkQ_apply, Submodule.liftQ_apply]
    simp [φ, va]
  -- Step 2: Form `q = [range ψ, f]` and verify centrality in `MaxLeftQuotient R`.
  let q : MaxLeftQuotient R := MaxLeftQuotient.ofDenseLinearMap (LinearMap.range ψ) hrange f
  have hq_mul : ∀ r : R, MaxLeftQuotient.coeHom (b * r) * q = MaxLeftQuotient.coeHom (a * r) :=
    fun r ↦ by
      rw [MaxLeftQuotient.coeHom_mul_ofDenseLinearMap (LinearMap.range ψ) hrange f ⟨b * r, hmem r⟩,
        hf_apply r]
  have hq_center : q ∈ Set.center (MaxLeftQuotient R) := by
    rw [MaxLeftQuotient.mem_center_iff_forall_mul_coeHom_eq]
    intro Z
    refine MaxLeftQuotient.eq_of_forall_coeHom_mul_eq hrange fun m hm ↦ ?_
    obtain ⟨g, rfl⟩ := hm
    induction g using Finsupp.induction with
    | zero => simp
    | single_add r x g _ _ hg =>
      have hψ_add : ψ (Finsupp.single r x + g) = x * (b * r) + ψ g := by
        rw [map_add, Finsupp.linearCombination_single, smul_eq_mul]
      rw [hψ_add, map_add, add_mul, add_mul, hg]
      congr 1
      calc
        MaxLeftQuotient.coeHom (x * (b * r)) * (q * MaxLeftQuotient.coeHom Z)
            = MaxLeftQuotient.coeHom x *
                ((MaxLeftQuotient.coeHom (b * r) * q) * MaxLeftQuotient.coeHom Z) := by
          rw [map_mul]; simp only [mul_assoc]
        _ = MaxLeftQuotient.coeHom x * MaxLeftQuotient.coeHom (a * (r * Z)) := by
          rw [hq_mul r, ← map_mul, mul_assoc]
        _ = MaxLeftQuotient.coeHom x * (MaxLeftQuotient.coeHom (b * (r * Z)) * q) := by
          rw [hq_mul (r * Z)]
        _ = MaxLeftQuotient.coeHom (x * (b * r)) * (MaxLeftQuotient.coeHom Z * q) := by
          simp only [map_mul, mul_assoc]
  refine ⟨⟨q, hq_center⟩, ?_⟩
  have hcomm : q * MaxLeftQuotient.coeHom b = MaxLeftQuotient.coeHom b * q :=
    (Subring.mem_center_iff.mp hq_center (MaxLeftQuotient.coeHom b)).symm
  calc
    (⟨q, hq_center⟩ : ExtendedCentroid R).val * MaxLeftQuotient.coeHom b
        = MaxLeftQuotient.coeHom (b * 1) * q := by rw [mul_one, hcomm]
    _ = MaxLeftQuotient.coeHom (a * 1) := hq_mul 1
    _ = MaxLeftQuotient.coeHom a := by rw [mul_one]

/-- One-sided Martindale linear independence theorem (right-independent form): if
`∑ i, P i * coeHom X * Q i = 0` for all `X : R` and `Q` is linearly independent over
`ExtendedCentroid R`, then `P i = 0` for all `i`. -/
theorem eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_right :
    ∀ {n : ℕ} {P Q : Fin n → MaxLeftQuotient R},
      (∀ X : R, ∑ i : Fin n, P i * MaxLeftQuotient.coeHom X * Q i = 0) →
      LinearIndependent (ExtendedCentroid R) Q →
      ∀ i : Fin n, P i = 0
  | 0, _, _, _, _ => fun i ↦ Fin.elim0 i
  | k + 1, P, Q, hsum, hQ => by
    by_cases hzero : ∃ i₀ : Fin (k + 1), P i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hsum' : ∀ X : R, ∑ j : Fin k,
          P (i₀.succAbove j) * MaxLeftQuotient.coeHom X * Q (i₀.succAbove j) = 0 := by
        intro X
        have hsplit := Fin.sum_univ_succAbove
          (fun i ↦ P i * MaxLeftQuotient.coeHom X * Q i) i₀
        rw [hsum X, hi₀, zero_mul, zero_mul, zero_add] at hsplit
        exact hsplit.symm
      have ih := eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_right hsum'
        (hQ.comp i₀.succAbove Fin.succAbove_right_injective)
      intro i
      rcases eq_or_ne i i₀ with rfl | hne
      · exact hi₀
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ih j
    · push Not at hzero
      exfalso
      -- Step 1: Represent all `P i` on a common dense ideal `L` and pick `l₀` with `f 0 l₀ ≠ 0`.
      obtain ⟨L, hL, f, hf⟩ := MaxLeftQuotient.exists_dense_forall_linearMap P
      have hl₀ : ∃ l₀ : L, f 0 l₀ ≠ 0 := by
        by_contra! hall
        exact hzero 0 (MaxLeftQuotient.eq_zero_of_forall_coeHom_mul_eq_zero hL fun l hl ↦ by
          rw [hf 0 ⟨l, hl⟩, hall ⟨l, hl⟩, map_zero])
      obtain ⟨l₀, ha₀⟩ := hl₀
      have hf_sum : ∀ (l : L) (X : R),
          ∑ i : Fin (k + 1), MaxLeftQuotient.coeHom (f i l) *
            MaxLeftQuotient.coeHom X * Q i = 0 := fun l X ↦ by
        calc
          ∑ i : Fin (k + 1), MaxLeftQuotient.coeHom (f i l) * MaxLeftQuotient.coeHom X * Q i
              = ∑ i : Fin (k + 1),
                  MaxLeftQuotient.coeHom (l : R) * (P i * MaxLeftQuotient.coeHom X * Q i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← hf i l]; simp only [mul_assoc]
          _ = MaxLeftQuotient.coeHom (l : R) *
                ∑ i : Fin (k + 1), P i * MaxLeftQuotient.coeHom X * Q i := by
            rw [Finset.mul_sum]
          _ = 0 := by rw [hsum X, mul_zero]
      -- Step 2: Eliminate the `i = 0` term and invoke the induction hypothesis on `Q 1, ..., Q k`.
      have hcomm_f : ∀ (l : L) (Y : R) (j : Fin k),
          f j.succ l₀ * Y * f 0 l = f 0 l₀ * Y * f j.succ l := by
        intro l Y
        have hsub : ∀ Z : R, ∑ j : Fin k,
            MaxLeftQuotient.coeHom (f j.succ l₀ * Y * f 0 l - f 0 l₀ * Y * f j.succ l) *
              MaxLeftQuotient.coeHom Z * Q j.succ = 0 := fun Z ↦ by
          have h1 : ∑ i : Fin (k + 1), MaxLeftQuotient.coeHom (f i l₀ * Y * f 0 l) *
              MaxLeftQuotient.coeHom Z * Q i = 0 := by
            simpa only [map_mul, mul_assoc] using hf_sum l₀ (Y * f 0 l * Z)
          have h2 : ∑ i : Fin (k + 1), MaxLeftQuotient.coeHom (f 0 l₀ * Y * f i l) *
              MaxLeftQuotient.coeHom Z * Q i = 0 := by
            calc
              ∑ i : Fin (k + 1), MaxLeftQuotient.coeHom (f 0 l₀ * Y * f i l) *
                  MaxLeftQuotient.coeHom Z * Q i
                  = MaxLeftQuotient.coeHom (f 0 l₀ * Y) *
                      ∑ i : Fin (k + 1),
                        MaxLeftQuotient.coeHom (f i l) * MaxLeftQuotient.coeHom Z * Q i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [map_mul]; simp only [mul_assoc]
              _ = 0 := by rw [hf_sum l Z, mul_zero]
          have hdiff := congrArg₂ (· - ·) h1 h2
          rw [sub_self, Fin.sum_univ_succ, Fin.sum_univ_succ, add_sub_add_left_eq_sub,
            ← Finset.sum_sub_distrib] at hdiff
          calc
            ∑ j : Fin k, MaxLeftQuotient.coeHom
                  (f j.succ l₀ * Y * f 0 l - f 0 l₀ * Y * f j.succ l) *
                MaxLeftQuotient.coeHom Z * Q j.succ
                = ∑ j : Fin k, (MaxLeftQuotient.coeHom (f j.succ l₀ * Y * f 0 l) *
                    MaxLeftQuotient.coeHom Z * Q j.succ -
                    MaxLeftQuotient.coeHom (f 0 l₀ * Y * f j.succ l) *
                    MaxLeftQuotient.coeHom Z * Q j.succ) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, sub_mul, sub_mul]
            _ = 0 := hdiff
        have ih := eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_right hsub
          (hQ.comp Fin.succ (Fin.succ_injective k))
        intro j
        exact sub_eq_zero.mp (MaxLeftQuotient.coeHom_injective
          ((ih j).trans (map_zero MaxLeftQuotient.coeHom).symm))
      -- Step 3: Express each `P j.succ` as a central multiple `c j • P 0`.
      have hc : ∀ j : Fin k, ∃ c : ExtendedCentroid R,
          c.val * MaxLeftQuotient.coeHom (f 0 l₀) = MaxLeftQuotient.coeHom (f j.succ l₀) :=
        fun j ↦ exists_smul_coeHom_eq_of_mul_eq ha₀ fun Y ↦ hcomm_f l₀ Y j
      choose c hc_eq using hc
      have hP_eq : ∀ j : Fin k, P j.succ = c j • P 0 := fun j ↦ by
        symm
        apply sub_eq_zero.mp
        refine MaxLeftQuotient.eq_zero_of_forall_coeHom_mul_eq_zero hL fun l hl ↦ ?_
        have hfl_diff : (c j).val * MaxLeftQuotient.coeHom (f 0 ⟨l, hl⟩) -
            MaxLeftQuotient.coeHom (f j.succ ⟨l, hl⟩) = 0 := by
          refine MaxLeftQuotient.eq_zero_of_forall_coeHom_mul_coeHom_mul_eq_zero ha₀ fun Y ↦ ?_
          have hccomm : (c j).val * (MaxLeftQuotient.coeHom (f 0 l₀) *
              MaxLeftQuotient.coeHom Y) =
              (MaxLeftQuotient.coeHom (f 0 l₀) * MaxLeftQuotient.coeHom Y) * (c j).val :=
            (Subring.mem_center_iff.mp (c j).mem_center _).symm
          rw [mul_sub]
          calc
            MaxLeftQuotient.coeHom (f 0 l₀) * MaxLeftQuotient.coeHom Y *
                  ((c j).val * MaxLeftQuotient.coeHom (f 0 ⟨l, hl⟩)) -
                MaxLeftQuotient.coeHom (f 0 l₀) * MaxLeftQuotient.coeHom Y *
                  MaxLeftQuotient.coeHom (f j.succ ⟨l, hl⟩)
                = ((c j).val * MaxLeftQuotient.coeHom (f 0 l₀)) *
                    MaxLeftQuotient.coeHom Y * MaxLeftQuotient.coeHom (f 0 ⟨l, hl⟩) -
                  MaxLeftQuotient.coeHom (f 0 l₀ * Y * f j.succ ⟨l, hl⟩) := by
              rw [← mul_assoc (MaxLeftQuotient.coeHom (f 0 l₀) * MaxLeftQuotient.coeHom Y),
                ← hccomm, map_mul, map_mul]
              simp only [mul_assoc]
            _ = MaxLeftQuotient.coeHom (f j.succ l₀ * Y * f 0 ⟨l, hl⟩) -
                  MaxLeftQuotient.coeHom (f 0 l₀ * Y * f j.succ ⟨l, hl⟩) := by
              rw [hc_eq j, ← map_mul, ← map_mul]
            _ = 0 := by rw [hcomm_f ⟨l, hl⟩ Y j, sub_self]
        calc
          MaxLeftQuotient.coeHom l * (c j • P 0 - P j.succ)
              = (c j).val * (MaxLeftQuotient.coeHom l * P 0) -
                  MaxLeftQuotient.coeHom l * P j.succ := by
            have hlcomm := Subring.mem_center_iff.mp (c j).mem_center (MaxLeftQuotient.coeHom l)
            rw [mul_sub, smul_def, ← mul_assoc, hlcomm, mul_assoc]
          _ = (c j).val * MaxLeftQuotient.coeHom (f 0 ⟨l, hl⟩) -
                MaxLeftQuotient.coeHom (f j.succ ⟨l, hl⟩) := by
            rw [hf 0 ⟨l, hl⟩, hf j.succ ⟨l, hl⟩]
          _ = 0 := hfl_diff
      -- Step 4: Collapse the sum to a nontrivial linear relation on `Q`, contradicting `hQ`.
      have hQ_comb : ∀ X : R,
          P 0 * MaxLeftQuotient.coeHom X * (Q 0 + ∑ j : Fin k, c j • Q j.succ) = 0 := fun X ↦ by
        calc
          P 0 * MaxLeftQuotient.coeHom X * (Q 0 + ∑ j : Fin k, c j • Q j.succ)
              = P 0 * MaxLeftQuotient.coeHom X * Q 0 +
                  ∑ j : Fin k, (c j • P 0) * MaxLeftQuotient.coeHom X * Q j.succ := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ mul_coeHom_smul_right (P 0) X (c j) (Q j.succ)
          _ = ∑ i : Fin (k + 1), P i * MaxLeftQuotient.coeHom X * Q i := by
            rw [Fin.sum_univ_succ]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hP_eq j]
          _ = 0 := hsum X
      have hQ_zero : Q 0 + ∑ j : Fin k, c j • Q j.succ = 0 :=
        (MaxLeftQuotient.eq_zero_or_eq_zero_of_forall_mul_coeHom_mul_eq_zero hQ_comb).resolve_left
          (hzero 0)
      let d : Fin (k + 1) → ExtendedCentroid R := Fin.cases 1 c
      have hlin : ∑ i : Fin (k + 1), d i • Q i = 0 := by
        rw [Fin.sum_univ_succ]
        simpa only [d, Fin.cases_zero, one_smul, Fin.cases_succ] using hQ_zero
      have h10 : (1 : ExtendedCentroid R) = 0 := by
        have h := linearIndependent_iff'.mp hQ Finset.univ d hlin 0 (Finset.mem_univ 0)
        simpa only [d, Fin.cases_zero] using h
      exact one_ne_zero h10

/-- One-sided Martindale linear independence theorem (left-independent form): if
`∑ i, P i * coeHom X * Q i = 0` for all `X : R` and `P` is linearly independent over
`ExtendedCentroid R`, then `Q i = 0` for all `i`. -/
theorem eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_left
    {n : ℕ} {P Q : Fin n → MaxLeftQuotient R}
    (hsum : ∀ X : R, ∑ i : Fin n, P i * MaxLeftQuotient.coeHom X * Q i = 0)
    (hP : LinearIndependent (ExtendedCentroid R) P) :
    ∀ i : Fin n, Q i = 0 := by
  let W : Submodule (ExtendedCentroid R) (MaxLeftQuotient R) :=
    Submodule.span (ExtendedCentroid R) (Set.range Q)
  have hfin : Module.Finite (ExtendedCentroid R) W :=
    Module.Finite.span_of_finite (ExtendedCentroid R) (Set.finite_range Q)
  let b := Module.finBasis (ExtendedCentroid R) W
  let m := Module.finrank (ExtendedCentroid R) W
  let B : Fin m → MaxLeftQuotient R := fun j ↦ (b j).val
  have hB : LinearIndependent (ExtendedCentroid R) B :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  let c : Fin n → Fin m → ExtendedCentroid R :=
    fun i j ↦ b.repr ⟨Q i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hQ_rep : ∀ i : Fin n, Q i = ∑ j : Fin m, c i j • B j := fun i ↦ by
    have hsum_b := congrArg Subtype.val
      (b.sum_repr ⟨Q i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simpa only [Submodule.coe_sum, SetLike.val_smul, B, c] using hsum_b.symm
  have hsum_B : ∀ X : R,
      ∑ j : Fin m, (∑ i : Fin n, c i j • P i) * MaxLeftQuotient.coeHom X * B j = 0 := fun X ↦ by
    calc
      ∑ j : Fin m, (∑ i : Fin n, c i j • P i) * MaxLeftQuotient.coeHom X * B j
          = ∑ i : Fin n, P i * MaxLeftQuotient.coeHom X * (∑ j : Fin m, c i j • B j) :=
        (sum_mul_coeHom_sum_smul_right P c B X).symm
      _ = ∑ i : Fin n, P i * MaxLeftQuotient.coeHom X * Q i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hQ_rep i]
      _ = 0 := hsum X
  have hP_zero := eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_right hsum_B hB
  have hc_zero : ∀ j i, c i j = 0 := fun j ↦
    linearIndependent_iff'.mp hP Finset.univ (fun i ↦ c i j) (hP_zero j)
      |> fun h i ↦ h i (Finset.mem_univ i)
  intro i
  rw [hQ_rep i]
  simp only [hc_zero, zero_smul, Finset.sum_const_zero]

/-- Two-element Martindale theorem: if `a ≠ 0` and `a * coeHom X * b = b * coeHom X * a` for
all `X : R`, then `b = c • a` for some `c : ExtendedCentroid R`. -/
theorem exists_smul_eq_of_mul_coeHom_mul_eq {a b : MaxLeftQuotient R} (ha : a ≠ 0)
    (h : ∀ X : R, a * MaxLeftQuotient.coeHom X * b = b * MaxLeftQuotient.coeHom X * a) :
    ∃ c : ExtendedCentroid R, b = c • a := by
  let P : Fin 2 → MaxLeftQuotient R := ![a, -b]
  let Q : Fin 2 → MaxLeftQuotient R := ![b, a]
  have hsum : ∀ X : R, ∑ i : Fin 2, P i * MaxLeftQuotient.coeHom X * Q i = 0 := fun X ↦ by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, P, Q, neg_mul]
    rw [h X, add_neg_cancel]
  have hnot : ¬ LinearIndependent (ExtendedCentroid R) P := fun hlin ↦
    ha (eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_left hsum hlin 1)
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨g, hg_sum, i₀, hi₀⟩ := hnot
  have hg : g 0 • a + g 1 • (-b) = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, P] using hg_sum
  have hg1 : g 1 ≠ 0 := by
    intro hg1_zero
    rw [hg1_zero, zero_smul, add_zero] at hg
    have hg0_zero : g 0 = 0 := by
      by_contra hg0_ne
      have h1 : a = 0 := by
        calc
          a = (g 0)⁻¹ • (g 0 • a) := by rw [smul_smul, inv_mul_cancel₀ hg0_ne, one_smul]
          _ = (g 0)⁻¹ • 0 := by rw [hg]
          _ = 0 := smul_zero _
      exact ha h1
    fin_cases i₀ <;> contradiction
  refine ⟨(g 1)⁻¹ * g 0, ?_⟩
  have hgb : g 1 • b = g 0 • a := by
    rw [smul_neg, ← sub_eq_add_neg] at hg
    exact (eq_of_sub_eq_zero hg).symm
  calc
    b = (g 1)⁻¹ • (g 1 • b) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
    _ = ((g 1)⁻¹ * g 0) • a := by rw [hgb, smul_smul]

/-- Two-element linear dependence corollary: if `a * coeHom X * b = b * coeHom X * a` for all
`X : R`, then `![a, b]` is not linearly independent over `ExtendedCentroid R`. -/
theorem not_linearIndependent_of_mul_coeHom_mul_eq {a b : MaxLeftQuotient R}
    (h : ∀ X : R, a * MaxLeftQuotient.coeHom X * b = b * MaxLeftQuotient.coeHom X * a) :
    ¬ LinearIndependent (ExtendedCentroid R) ![a, b] := by
  intro hlin
  by_cases ha : a = 0
  · exact hlin.ne_zero 0 ha
  · obtain ⟨c, rfl⟩ := exists_smul_eq_of_mul_coeHom_mul_eq ha h
    have hdep : ∑ i : Fin 2, ![c, -1] i • ![a, c • a] i = 0 := by
      simp [Fin.sum_univ_two]
    have h0 := linearIndependent_iff'.mp hlin Finset.univ ![c, -1] hdep 1 (Finset.mem_univ 1)
    simp at h0

private lemma exists_basis_sum_elim_of_span {V : Type*} [AddCommGroup V]
    [Module (ExtendedCentroid R) V] {n : ℕ} (B : Fin n → V)
    (W : Submodule (ExtendedCentroid R) V) [Module.Finite (ExtendedCentroid R) W] :
    ∃ (k r : ℕ) (E : Fin k → V) (U : Fin r → V),
      LinearIndependent (ExtendedCentroid R) (Sum.elim E U) ∧
      (∀ s : Fin k, E s ∈ W) ∧
      (∀ w ∈ W, ∃ α : Fin k → ExtendedCentroid R, w = ∑ s : Fin k, α s • E s) ∧
      (∀ i : Fin n, ∃ (γ : Fin k → ExtendedCentroid R) (β : Fin r → ExtendedCentroid R),
        B i = ∑ s : Fin k, γ s • E s + ∑ t : Fin r, β t • U t) := by
  let bW := Module.finBasis (ExtendedCentroid R) W
  let k := Module.finrank (ExtendedCentroid R) W
  let E : Fin k → V := fun s ↦ (bW s).val
  have hE : LinearIndependent (ExtendedCentroid R) E :=
    bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hW_mem : ∀ s : Fin k, E s ∈ W := fun s ↦ (bW s).property
  have hW_rep : ∀ w ∈ W, ∃ α : Fin k → ExtendedCentroid R, w = ∑ s : Fin k, α s • E s := by
    intro w hw
    refine ⟨fun s ↦ bW.repr ⟨w, hw⟩ s, ?_⟩
    have hsum := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩)
    simpa only [Submodule.coe_sum, SetLike.val_smul, E] using hsum.symm
  let Vq : Submodule (ExtendedCentroid R) (V ⧸ W) :=
    Submodule.span (ExtendedCentroid R) (Set.range (fun i ↦ W.mkQ (B i)))
  have hfin_q : Module.Finite (ExtendedCentroid R) Vq :=
    Module.Finite.span_of_finite (ExtendedCentroid R) (Set.finite_range _)
  let bq := Module.finBasis (ExtendedCentroid R) Vq
  let r := Module.finrank (ExtendedCentroid R) Vq
  have hu_mem : ∀ t : Fin r, ∃ u : V, W.mkQ u = (bq t).val :=
    fun t ↦ W.mkQ_surjective (bq t).val
  choose U hU using hu_mem
  have hEU : LinearIndependent (ExtendedCentroid R) (Sum.elim E U) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hq_sum : ∑ t : Fin r, g (Sum.inr t) • (bq t).val = 0 := by
      have hmk := congrArg W.mkQ hg
      rw [map_zero, map_sum, Fintype.sum_sum_type] at hmk
      simp only [Sum.elim_inl, Sum.elim_inr] at hmk
      have hE0 : ∑ s : Fin k, W.mkQ (g (Sum.inl s) • E s) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (bW s).property,
            smul_zero]
      rw [hE0, zero_add] at hmk
      simpa only [map_smul, hU] using hmk
    have hq_indep : LinearIndependent (ExtendedCentroid R) (fun t : Fin r ↦ (bq t).val) :=
      bq.linearIndependent.map' Vq.subtype (Submodule.ker_subtype Vq)
    have hg_right : ∀ t : Fin r, g (Sum.inr t) = 0 :=
      linearIndependent_iff'.mp hq_indep Finset.univ (fun t ↦ g (Sum.inr t)) hq_sum
        |> fun h t ↦ h t (Finset.mem_univ t)
    have hE_sum : ∑ s : Fin k, g (Sum.inl s) • E s = 0 := by
      rw [Fintype.sum_sum_type] at hg
      simp only [Sum.elim_inl, Sum.elim_inr] at hg
      have hU0 : ∑ t : Fin r, g (Sum.inr t) • U t = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by rw [hg_right t, zero_smul]
      rwa [hU0, add_zero] at hg
    have hg_left : ∀ s : Fin k, g (Sum.inl s) = 0 :=
      linearIndependent_iff'.mp hE Finset.univ (fun s ↦ g (Sum.inl s)) hE_sum
        |> fun h s ↦ h s (Finset.mem_univ s)
    rintro (s | t)
    · exact hg_left s
    · exact hg_right t
  refine ⟨k, r, E, U, hEU, hW_mem, hW_rep, fun i ↦ ?_⟩
  let β : Fin r → ExtendedCentroid R :=
    fun t ↦ bq.repr ⟨W.mkQ (B i), Submodule.subset_span ⟨i, rfl⟩⟩ t
  have hdiff_mem : B i - ∑ t : Fin r, β t • U t ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero W]
    change W.mkQ (B i - ∑ t : Fin r, β t • U t) = 0
    rw [map_sub, map_sum]
    have hsum_q := congrArg Subtype.val
      (bq.sum_repr ⟨W.mkQ (B i), Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, ← hU] at hsum_q
    have hsum_q' : ∑ t : Fin r, W.mkQ (β t • U t) = W.mkQ (B i) := by
      simpa only [map_smul] using hsum_q
    rw [hsum_q', sub_self]
  obtain ⟨γ, hγ⟩ := hW_rep _ hdiff_mem
  exact ⟨γ, β, eq_add_of_sub_eq hγ⟩

/-- Full two-sided Brešar–Martindale theorem (right span form): if
`∑ i, A i * coeHom X * B i = ∑ j, C_ j * coeHom X * D j` for all `X : R` and `A` is linearly
independent over `ExtendedCentroid R`, then every `B i` lies in the `ExtendedCentroid R`-span
of `Set.range D`. -/
theorem mem_span_right_of_sum_mul_coeHom_mul_eq_of_linearIndependent_left
    {n m : ℕ} {A B : Fin n → MaxLeftQuotient R} {C_ D : Fin m → MaxLeftQuotient R}
    (hsum : ∀ X : R, ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * B i =
      ∑ j : Fin m, C_ j * MaxLeftQuotient.coeHom X * D j)
    (hA : LinearIndependent (ExtendedCentroid R) A) :
    ∀ i : Fin n, B i ∈ Submodule.span (ExtendedCentroid R) (Set.range D) := by
  let W : Submodule (ExtendedCentroid R) (MaxLeftQuotient R) :=
    Submodule.span (ExtendedCentroid R) (Set.range D)
  have hfinW : Module.Finite (ExtendedCentroid R) W :=
    Module.Finite.span_of_finite (ExtendedCentroid R) (Set.finite_range D)
  obtain ⟨k, r, E, U, hEU, hE_mem, hW_rep, hB_rep⟩ := exists_basis_sum_elim_of_span B W
  have hD_rep : ∀ j : Fin m, ∃ α : Fin k → ExtendedCentroid R,
      D j = ∑ s : Fin k, α s • E s :=
    fun j ↦ hW_rep (D j) (Submodule.subset_span ⟨j, rfl⟩)
  choose α hα using hD_rep
  choose γ β hγβ using hB_rep
  let P_all : Fin (k + r) → MaxLeftQuotient R :=
    (Sum.elim (fun s ↦ ∑ i : Fin n, γ i s • A i - ∑ j : Fin m, α j s • C_ j)
      (fun t ↦ ∑ i : Fin n, β i t • A i)) ∘ finSumFinEquiv.symm
  let Q_all : Fin (k + r) → MaxLeftQuotient R := (Sum.elim E U) ∘ finSumFinEquiv.symm
  have hQ_all : LinearIndependent (ExtendedCentroid R) Q_all :=
    hEU.comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have hsum_all : ∀ X : R,
      ∑ z : Fin (k + r), P_all z * MaxLeftQuotient.coeHom X * Q_all z = 0 := fun X ↦ by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hL : ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * B i =
        ∑ s : Fin k, (∑ i : Fin n, γ i s • A i) * MaxLeftQuotient.coeHom X * E s +
        ∑ t : Fin r, (∑ i : Fin n, β i t • A i) * MaxLeftQuotient.coeHom X * U t := by
      calc
        ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * B i
            = ∑ i : Fin n,
                (A i * MaxLeftQuotient.coeHom X * (∑ s : Fin k, γ i s • E s) +
                 A i * MaxLeftQuotient.coeHom X * (∑ t : Fin r, β i t • U t)) :=
          Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hγβ i, mul_add]
        _ = ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * (∑ s : Fin k, γ i s • E s) +
              ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * (∑ t : Fin r, β i t • U t) :=
          Finset.sum_add_distrib
        _ = _ := by
          rw [sum_mul_coeHom_sum_smul_right A γ E X, sum_mul_coeHom_sum_smul_right A β U X]
    have hR : ∑ j : Fin m, C_ j * MaxLeftQuotient.coeHom X * D j =
        ∑ s : Fin k, (∑ j : Fin m, α j s • C_ j) * MaxLeftQuotient.coeHom X * E s := by
      calc
        ∑ j : Fin m, C_ j * MaxLeftQuotient.coeHom X * D j
            = ∑ j : Fin m, C_ j * MaxLeftQuotient.coeHom X * (∑ s : Fin k, α j s • E s) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hα j]
        _ = _ := sum_mul_coeHom_sum_smul_right C_ α E X
    have hdiff := sub_eq_zero.mpr (hsum X)
    rw [hL, hR] at hdiff
    calc
      ∑ s : Fin k, P_all (finSumFinEquiv (Sum.inl s)) * MaxLeftQuotient.coeHom X *
            Q_all (finSumFinEquiv (Sum.inl s)) +
          ∑ t : Fin r, P_all (finSumFinEquiv (Sum.inr t)) * MaxLeftQuotient.coeHom X *
            Q_all (finSumFinEquiv (Sum.inr t))
          = (∑ s : Fin k, (∑ i : Fin n, γ i s • A i) * MaxLeftQuotient.coeHom X * E s +
              ∑ t : Fin r, (∑ i : Fin n, β i t • A i) * MaxLeftQuotient.coeHom X * U t) -
            ∑ s : Fin k, (∑ j : Fin m, α j s • C_ j) * MaxLeftQuotient.coeHom X * E s := by
        simp only [P_all, Q_all, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
          Sum.elim_inr, sub_mul]
        rw [Finset.sum_sub_distrib, add_sub_right_comm]
      _ = 0 := hdiff
  have hP_zero := eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_right hsum_all hQ_all
  have hβ_zero : ∀ t i, β i t = 0 := fun t ↦ by
    have hsum_t : ∑ i : Fin n, β i t • A i = 0 := by
      simpa only [P_all, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using
        hP_zero (finSumFinEquiv (Sum.inr t))
    exact fun i ↦ linearIndependent_iff'.mp hA Finset.univ (fun i ↦ β i t) hsum_t i
      (Finset.mem_univ i)
  intro i
  rw [hγβ i]
  have hU0 : ∑ t : Fin r, β i t • U t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hβ_zero t i, zero_smul]
  rw [hU0, add_zero]
  exact Submodule.sum_mem W fun s _ ↦ Submodule.smul_mem W _ (hE_mem s)

/-- Full two-sided Brešar–Martindale theorem (left span form): if
`∑ i, A i * coeHom X * B i = ∑ j, C_ j * coeHom X * D j` for all `X : R` and `B` is linearly
independent over `ExtendedCentroid R`, then every `A i` lies in the `ExtendedCentroid R`-span
of `Set.range C_`. -/
theorem mem_span_left_of_sum_mul_coeHom_mul_eq_of_linearIndependent_right
    {n m : ℕ} {A B : Fin n → MaxLeftQuotient R} {C_ D : Fin m → MaxLeftQuotient R}
    (hsum : ∀ X : R, ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * B i =
      ∑ j : Fin m, C_ j * MaxLeftQuotient.coeHom X * D j)
    (hB : LinearIndependent (ExtendedCentroid R) B) :
    ∀ i : Fin n, A i ∈ Submodule.span (ExtendedCentroid R) (Set.range C_) := by
  let W : Submodule (ExtendedCentroid R) (MaxLeftQuotient R) :=
    Submodule.span (ExtendedCentroid R) (Set.range C_)
  have hfinW : Module.Finite (ExtendedCentroid R) W :=
    Module.Finite.span_of_finite (ExtendedCentroid R) (Set.finite_range C_)
  obtain ⟨k, r, E, U, hEU, hE_mem, hW_rep, hA_rep⟩ := exists_basis_sum_elim_of_span A W
  have hC_rep : ∀ j : Fin m, ∃ α : Fin k → ExtendedCentroid R,
      C_ j = ∑ s : Fin k, α s • E s :=
    fun j ↦ hW_rep (C_ j) (Submodule.subset_span ⟨j, rfl⟩)
  choose α hα using hC_rep
  choose γ β hγβ using hA_rep
  let P_all : Fin (k + r) → MaxLeftQuotient R := (Sum.elim E U) ∘ finSumFinEquiv.symm
  let Q_all : Fin (k + r) → MaxLeftQuotient R :=
    (Sum.elim (fun s ↦ ∑ i : Fin n, γ i s • B i - ∑ j : Fin m, α j s • D j)
      (fun t ↦ ∑ i : Fin n, β i t • B i)) ∘ finSumFinEquiv.symm
  have hP_all : LinearIndependent (ExtendedCentroid R) P_all :=
    hEU.comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have hsum_all : ∀ X : R,
      ∑ z : Fin (k + r), P_all z * MaxLeftQuotient.coeHom X * Q_all z = 0 := fun X ↦ by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hL : ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * B i =
        ∑ s : Fin k, E s * MaxLeftQuotient.coeHom X * (∑ i : Fin n, γ i s • B i) +
        ∑ t : Fin r, U t * MaxLeftQuotient.coeHom X * (∑ i : Fin n, β i t • B i) := by
      calc
        ∑ i : Fin n, A i * MaxLeftQuotient.coeHom X * B i
            = ∑ i : Fin n,
                ((∑ s : Fin k, γ i s • E s) * MaxLeftQuotient.coeHom X * B i +
                 (∑ t : Fin r, β i t • U t) * MaxLeftQuotient.coeHom X * B i) :=
          Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hγβ i, add_mul, add_mul]
        _ = ∑ i : Fin n, (∑ s : Fin k, γ i s • E s) * MaxLeftQuotient.coeHom X * B i +
              ∑ i : Fin n, (∑ t : Fin r, β i t • U t) * MaxLeftQuotient.coeHom X * B i :=
          Finset.sum_add_distrib
        _ = _ := by
          rw [sum_sum_smul_mul_coeHom_left γ E B X, sum_sum_smul_mul_coeHom_left β U B X]
    have hR : ∑ j : Fin m, C_ j * MaxLeftQuotient.coeHom X * D j =
        ∑ s : Fin k, E s * MaxLeftQuotient.coeHom X * (∑ j : Fin m, α j s • D j) := by
      calc
        ∑ j : Fin m, C_ j * MaxLeftQuotient.coeHom X * D j
            = ∑ j : Fin m, (∑ s : Fin k, α j s • E s) * MaxLeftQuotient.coeHom X * D j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hα j]
        _ = _ := sum_sum_smul_mul_coeHom_left α E D X
    have hdiff := sub_eq_zero.mpr (hsum X)
    rw [hL, hR] at hdiff
    calc
      ∑ s : Fin k, P_all (finSumFinEquiv (Sum.inl s)) * MaxLeftQuotient.coeHom X *
            Q_all (finSumFinEquiv (Sum.inl s)) +
          ∑ t : Fin r, P_all (finSumFinEquiv (Sum.inr t)) * MaxLeftQuotient.coeHom X *
            Q_all (finSumFinEquiv (Sum.inr t))
          = (∑ s : Fin k, E s * MaxLeftQuotient.coeHom X * (∑ i : Fin n, γ i s • B i) +
              ∑ t : Fin r, U t * MaxLeftQuotient.coeHom X * (∑ i : Fin n, β i t • B i)) -
            ∑ s : Fin k, E s * MaxLeftQuotient.coeHom X * (∑ j : Fin m, α j s • D j) := by
        simp only [P_all, Q_all, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
          Sum.elim_inr, mul_sub]
        rw [Finset.sum_sub_distrib, add_sub_right_comm]
      _ = 0 := hdiff
  have hQ_zero := eq_zero_of_sum_mul_coeHom_mul_eq_zero_of_linearIndependent_left hsum_all hP_all
  have hβ_zero : ∀ t i, β i t = 0 := fun t ↦ by
    have hsum_t : ∑ i : Fin n, β i t • B i = 0 := by
      simpa only [Q_all, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using
        hQ_zero (finSumFinEquiv (Sum.inr t))
    exact fun i ↦ linearIndependent_iff'.mp hB Finset.univ (fun i ↦ β i t) hsum_t i
      (Finset.mem_univ i)
  intro i
  rw [hγβ i]
  have hU0 : ∑ t : Fin r, β i t • U t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hβ_zero t i, zero_smul]
  rw [hU0, add_zero]
  exact Submodule.sum_mem W fun s _ ↦ Submodule.smul_mem W _ (hE_mem s)

end MartindaleBresar

section Witnesses

/-- Positive witness on `Matrix (Fin 2) (Fin 2) ℚ`: `Matrix (Fin 2) (Fin 2) ℚ` is a prime ring,
its extended centroid is a field, and any `A, B` with `A ≠ 0` satisfying `A * X * B = B * X * A`
for all `X` become proportional over the extended centroid. -/
theorem exists_smul_eq_matrix_rat :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
    (∀ (A B : Matrix (Fin 2) (Fin 2) ℚ), A ≠ 0 →
      (∀ X : Matrix (Fin 2) (Fin 2) ℚ, A * X * B = B * X * A) →
      ∃ c : ExtendedCentroid (Matrix (Fin 2) (Fin 2) ℚ),
        MaxLeftQuotient.coeHom B = c • MaxLeftQuotient.coeHom A) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℚ), A ≠ 0 ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℚ, A * X * B = B * X * A) ∧
      ∃ c : ExtendedCentroid (Matrix (Fin 2) (Fin 2) ℚ),
        MaxLeftQuotient.coeHom B = c • MaxLeftQuotient.coeHom A) := by
  have hprime : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
    matrix_isPrimeRing_iff.mpr (@IsSimpleRing.toIsPrimeRing ℚ _ (DivisionRing.isSimpleRing ℚ))
  refine ⟨hprime, fun A B hA hcomm ↦ ?_, ?_⟩
  · have hA' : MaxLeftQuotient.coeHom A ≠ 0 := fun h ↦
      hA (MaxLeftQuotient.coeHom_injective (h.trans (map_zero MaxLeftQuotient.coeHom).symm))
    exact @exists_smul_eq_of_mul_coeHom_mul_eq _ _ hprime _ _ hA' fun X ↦ by
      simp only [← map_mul, hcomm X]
  · refine ⟨1, (Nat.cast 3 : Matrix (Fin 2) (Fin 2) ℚ), one_ne_zero, fun X ↦ ?_, ?_⟩
    · rw [one_mul, mul_one, (Nat.cast_commute 3 X).eq]
    · exact ⟨Nat.cast 3, by rw [smul_def, map_one, mul_one, coe_natCast, map_natCast]⟩

/-- Sharpness witness on `ℚ × ℚ`: without primality, `(1, 0)` and `(0, 1)` are `ℚ`-linearly
independent and satisfy `(1, 0) * X * (0, 1) = (0, 1) * X * (1, 0)` for all `X`, yet are not
proportional over `ExtendedCentroid (ℚ × ℚ)`, and `ExtendedCentroid (ℚ × ℚ)` has zero divisors. -/
theorem prod_rat_sharpness_witness :
    ¬ IsPrimeRing (ℚ × ℚ) ∧
    (∀ X : ℚ × ℚ, MaxLeftQuotient.coeHom ((1, 0) : ℚ × ℚ) * MaxLeftQuotient.coeHom X *
        MaxLeftQuotient.coeHom ((0, 1) : ℚ × ℚ) =
      MaxLeftQuotient.coeHom ((0, 1) : ℚ × ℚ) * MaxLeftQuotient.coeHom X *
        MaxLeftQuotient.coeHom ((1, 0) : ℚ × ℚ)) ∧
    LinearIndependent ℚ ![((1, 0) : ℚ × ℚ), (0, 1)] ∧
    (¬ ∃ c : ExtendedCentroid (ℚ × ℚ),
      MaxLeftQuotient.coeHom ((0, 1) : ℚ × ℚ) = c • MaxLeftQuotient.coeHom ((1, 0) : ℚ × ℚ)) ∧
    (∃ c₁ c₂ : ExtendedCentroid (ℚ × ℚ), c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ * c₂ = 0) := by
  refine ⟨MaxLeftQuotient.not_isPrimeRing_prod_rat, fun X ↦ ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have h0 : ((1, 0) : ℚ × ℚ) * X * (0, 1) = (0, 1) * X * (1, 0) := by ext <;> simp
    rw [h0]
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h01 := congrArg Prod.fst hg
    have h02 := congrArg Prod.snd hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add, Prod.fst_zero, Prod.snd_zero] at h01 h02
    fin_cases i
    · exact h01
    · exact h02
  · rintro ⟨c, hc⟩
    have h0 := congrArg (· * MaxLeftQuotient.coeHom ((0, 1) : ℚ × ℚ)) hc
    rw [smul_def, mul_assoc, ← map_mul, ← map_mul] at h0
    have h01 : ((0, 1) : ℚ × ℚ) * (0, 1) = (0, 1) := by ext <;> simp
    have h10 : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by ext <;> simp
    rw [h01, h10, map_zero, mul_zero] at h0
    exact one_ne_zero (congrArg Prod.snd (MaxLeftQuotient.coeHom_injective
      (h0.trans (map_zero MaxLeftQuotient.coeHom).symm)))
  · let z₁ : Subring.center (ℚ × ℚ) := ⟨(1, 0), Subring.mem_center_iff.mpr fun g ↦ mul_comm _ _⟩
    let z₂ : Subring.center (ℚ × ℚ) := ⟨(0, 1), Subring.mem_center_iff.mpr fun g ↦ mul_comm _ _⟩
    refine ⟨centerHom z₁, centerHom z₂, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg Prod.fst (Subtype.ext_iff.mp (centerHom_injective
        (h.trans (map_zero centerHom).symm)))
      exact one_ne_zero h1
    · intro h
      have h2 := congrArg Prod.snd (Subtype.ext_iff.mp (centerHom_injective
        (h.trans (map_zero centerHom).symm)))
      exact one_ne_zero h2
    · rw [← map_mul]
      have hz : z₁ * z₂ = 0 := by ext <;> simp [z₁, z₂]
      rw [hz, map_zero]

end Witnesses

end ExtendedCentroid

end Ring
