module

public import PaperLib.Algebra.OreExtension.Division
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Data.Rat.Init
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Right-Coefficient Ore Extensions, Two-Sided Monic Quotients, and Horner Frobenius Duality

Over an arbitrary unital ring `B` (no commutativity or domain hypotheses) and ring automorphism
`ρ : B ≃+* B`, this module develops right-coefficient Ore extensions `B[X; ρ, D]`, two-sided monic
polynomials and quotient rings `B[X; ρ, D] / f B[X; ρ, D]`, free right and left `B`-module bases,
Horner Frobenius biorthogonality, universal derivation lifting, and commutative and twisted
dual-number witnesses.

## Main declarations

- `RightSigmaDerivation`, `leftTwist`, `RightSigmaDerivation.toLeftSigmaDerivation`,
  `RightOreExtension`, `RightOreExtension.{C_mul_X, C_mul_X_pow_zero, C_mul_X_pow_id}`,
  `rightCoeff`, `Monic.rightCoeff_natDegree`.
- `IsTwoSidedMonic`, `isTwoSidedMonic_of_generators`, `mem_twoSidedIdeal_span_iff_exists_mul_left`,
  `mem_twoSidedIdeal_span_iff_exists_mul_right`, `mem_twoSidedIdeal_span_iff_modByUnit_eq_zero`,
  `TwoSidedQuotient`, `quotMk`, `quotLift`, `baseHom`, `gen`, `baseHom_mul_gen`,
  `gen_pow_natDegree_add_sum`.
- `quotRem`, `rightBasisEquiv`, `leftBasisEquiv`, `baseHom_injective`,
  `mul_baseHom_eq_zero_of_mem_nonZeroDivisors`, `baseHom_mul_eq_zero_of_mem_nonZeroDivisors`.
- `hornerElem`, `hornerElem_pred`, `gen_mul_hornerElem_succ`, `gen_mul_hornerElem_zero`,
  `topRightCoeff`, `topRightCoeff_gen_pow_mul_hornerElem`, `eq_sum_hornerElem_mul_topRightCoeff`,
  `sum_baseHom_topRightCoeff_mul_hornerElem_mul_gen_pow`.
- `liftDer`, `liftDer_{mul,C,X,unique}`, `quotLiftDer`, `quotLiftDer_{mul,baseHom,gen,unique}`.
- `isTwoSidedMonic_and_nontrivial_X_sq_add_one_int`, `dualNegRat`,
  `isTwoSidedMonic_X_sq_add_X_mul_C_eps_dualNumber_rat`,
  `monic_and_not_isTwoSidedMonic_X_add_one_dualNumber_rat`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. Right-coefficient Ore extensions `B[X; ρ, D]` and right coefficients -/

section RightOre

variable {B : Type*} [Ring B]

/-- A right `ρ`-derivation on a ring `B` for `ρ : B ≃+* B`: an additive map `D : B →+ B`
satisfying `D (a * b) = D a * ρ b + a * D b`. -/
structure RightSigmaDerivation (ρ : B ≃+* B) extends B →+ B where
  /-- The right `ρ`-Leibniz rule `D (a * b) = D a * ρ b + a * D b`. -/
  map_mul' (a b : B) : toAddMonoidHom (a * b) = toAddMonoidHom a * ρ b + a * toAddMonoidHom b

namespace RightSigmaDerivation

variable {ρ : B ≃+* B}

instance instFunLike : FunLike (RightSigmaDerivation ρ) B B where
  coe D := D.toAddMonoidHom
  coe_injective D E h := by cases D; cases E; congr; exact AddMonoidHom.ext (congrFun h)

instance instAddMonoidHomClass : AddMonoidHomClass (RightSigmaDerivation ρ) B B where
  map_add D := D.toAddMonoidHom.map_add
  map_zero D := D.toAddMonoidHom.map_zero

@[ext] theorem ext {D E : RightSigmaDerivation ρ} (h : ∀ a, D a = E a) : D = E :=
  DFunLike.ext _ _ h

/-- The underlying additive homomorphism determines a right `ρ`-derivation uniquely. -/
theorem toAddMonoidHom_injective :
    Function.Injective (toAddMonoidHom : RightSigmaDerivation ρ → (B →+ B)) :=
  fun _ _ h ↦ ext fun a ↦ DFunLike.congr_fun h a

@[simp, grind =] theorem coe_toAddMonoidHom (D : RightSigmaDerivation ρ) :
    ⇑D.toAddMonoidHom = D := rfl

@[simp, grind =] theorem map_mul (D : RightSigmaDerivation ρ) (a b : B) :
    D (a * b) = D a * ρ b + a * D b := D.map_mul' a b

@[simp, grind =] theorem map_one (D : RightSigmaDerivation ρ) : D 1 = 0 := by
  have h := D.map_mul 1 1; rw [mul_one, one_mul, _root_.map_one ρ, mul_one] at h
  exact add_eq_left.mp h.symm

/-- The zero right `ρ`-derivation. -/
def zero (ρ : B ≃+* B) : RightSigmaDerivation ρ := ⟨0, fun _ _ ↦ by simp⟩

instance instZero : Zero (RightSigmaDerivation ρ) := ⟨zero ρ⟩

instance instAdd : Add (RightSigmaDerivation ρ) :=
  ⟨fun D E ↦ ⟨D.toAddMonoidHom + E.toAddMonoidHom, fun a b ↦ by
    simp only [AddMonoidHom.add_apply, coe_toAddMonoidHom, map_mul, add_mul, mul_add]; abel⟩⟩

instance instNeg : Neg (RightSigmaDerivation ρ) :=
  ⟨fun D ↦ ⟨-D.toAddMonoidHom, fun a b ↦ by
    simp only [AddMonoidHom.neg_apply, coe_toAddMonoidHom, map_mul, neg_mul, mul_neg, neg_add]⟩⟩

instance instSub : Sub (RightSigmaDerivation ρ) :=
  ⟨fun D E ↦ ⟨D.toAddMonoidHom - E.toAddMonoidHom, fun a b ↦ by
    simp only [AddMonoidHom.sub_apply, coe_toAddMonoidHom, map_mul, sub_mul, mul_sub]; abel⟩⟩

instance instNSMul : SMul ℕ (RightSigmaDerivation ρ) :=
  ⟨fun n D ↦ ⟨n • D.toAddMonoidHom, fun a b ↦ by
    simp only [AddMonoidHom.smul_apply, coe_toAddMonoidHom, map_mul, nsmul_add, smul_mul_assoc,
      mul_smul_comm]⟩⟩

instance instZSMul : SMul ℤ (RightSigmaDerivation ρ) :=
  ⟨fun n D ↦ ⟨n • D.toAddMonoidHom, fun a b ↦ by
    simp only [AddMonoidHom.smul_apply, coe_toAddMonoidHom, map_mul, zsmul_add, smul_mul_assoc,
      mul_smul_comm]⟩⟩

@[simp, grind =] theorem zero_apply (a : B) : (0 : RightSigmaDerivation ρ) a = 0 := rfl

@[simp, grind =] theorem zero_eq : zero ρ = (0 : RightSigmaDerivation ρ) := rfl

@[simp, grind =] theorem add_apply (D E : RightSigmaDerivation ρ) (a : B) :
    (D + E) a = D a + E a := rfl

@[simp, grind =] theorem neg_apply (D : RightSigmaDerivation ρ) (a : B) : (-D) a = -D a := rfl

@[simp, grind =] theorem sub_apply (D E : RightSigmaDerivation ρ) (a : B) :
    (D - E) a = D a - E a := rfl

instance instAddCommGroup : AddCommGroup (RightSigmaDerivation ρ) :=
  toAddMonoidHom_injective.addCommGroup toAddMonoidHom rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end RightSigmaDerivation

variable [Algebra ℤ B]

/-- The inverse twist `ρ.symm` packaged as a `ℤ`-algebra endomorphism using the ambient
`[Algebra ℤ B]` instance so concrete rings remain diamond-free. -/
def leftTwist (ρ : B ≃+* B) : B →ₐ[ℤ] B where
  __ := ρ.symm.toRingHom
  commutes' n := by
    change ρ.symm (algebraMap ℤ B n) = algebraMap ℤ B n; rw [eq_intCast, map_intCast]

@[simp, grind =] theorem leftTwist_apply (ρ : B ≃+* B) (b : B) : leftTwist ρ b = ρ.symm b := rfl

theorem leftTwist_bijective (ρ : B ≃+* B) : Function.Bijective (leftTwist ρ) := ρ.symm.bijective

/-- Convert a right `ρ`-derivation `D` into the left `leftTwist ρ`-derivation
`b ↦ -D (ρ.symm b)`. -/
def RightSigmaDerivation.toLeftSigmaDerivation {ρ : B ≃+* B} (D : RightSigmaDerivation ρ) :
    SigmaDerivation (leftTwist ρ) where
  toLinearMap :=
    @LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) B B _ _ Algebra.toModule Algebra.toModule
      ⟨fun b ↦ -D (ρ.symm b), fun a b ↦ by rw [map_add, map_add, neg_add]⟩ fun n b ↦ by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul,
          map_zsmul ρ.symm, map_zsmul D, smul_neg]
  leibniz' a b := by
    change -D (ρ.symm (a * b)) = ρ.symm a * (-D (ρ.symm b)) + (-D (ρ.symm a)) * b
    rw [_root_.map_mul ρ.symm, D.map_mul, ρ.apply_symm_apply, neg_add, neg_mul, mul_neg, add_comm]
  map_one' := by change -D (ρ.symm 1) = 0; rw [_root_.map_one ρ.symm, D.map_one, neg_zero]

@[simp, grind =] theorem RightSigmaDerivation.toLeftSigmaDerivation_apply {ρ : B ≃+* B}
    (D : RightSigmaDerivation ρ) (b : B) : D.toLeftSigmaDerivation b = -D (ρ.symm b) := rfl

@[simp, grind =] theorem RightSigmaDerivation.toLeftSigmaDerivation_zero {ρ : B ≃+* B} :
    (0 : RightSigmaDerivation ρ).toLeftSigmaDerivation = 0 := by ext b; simp

/-- The right-coefficient Ore extension `B[X; ρ, D]`, canonically identified with
`TauCeti.OreExtension (leftTwist ρ) D.toLeftSigmaDerivation`. -/
abbrev RightOreExtension (ρ : B ≃+* B) (D : RightSigmaDerivation ρ) :=
  OreExtension (leftTwist ρ) D.toLeftSigmaDerivation

namespace RightOreExtension

variable {ρ : B ≃+* B} {D : RightSigmaDerivation ρ}

/-- **Right Ore commutation law**: `C a * X = X * C (ρ a) + C (D a)`. -/
theorem C_mul_X (a : B) : (C a : RightOreExtension ρ D) * X = X * C (ρ a) + C (D a) := by
  have h := X_mul_C (σ := leftTwist ρ) (δ := D.toLeftSigmaDerivation) (ρ a)
  rw [leftTwist_apply, RightSigmaDerivation.toLeftSigmaDerivation_apply, ρ.symm_apply_apply,
    map_neg] at h
  rw [h, add_assoc, neg_add_cancel, add_zero]

/-- Right commutation in the pure skew polynomial extension `RightOreExtension ρ 0`. -/
theorem C_mul_X_zero (a : B) : (C a : RightOreExtension ρ 0) * X = X * C (ρ a) := by
  rw [C_mul_X, RightSigmaDerivation.zero_apply, map_zero, add_zero]

/-- Iterated right skew commutation `C a * X ^ n = X ^ n * C (ρ^[n] a)` when `D = 0`. -/
theorem C_mul_X_pow_zero (n : ℕ) (a : B) :
    (C a : RightOreExtension ρ 0) * X ^ n = X ^ n * C ((ρ : B → B)^[n] a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, C_mul_X_zero, ← mul_assoc, ← pow_succ,
      Function.iterate_succ_apply']

/-- Right differential commutation `C a * X = X * C a + C (D a)` when `ρ = RingEquiv.refl B`. -/
theorem C_mul_X_id (D : RightSigmaDerivation (RingEquiv.refl B)) (a : B) :
    (C a : RightOreExtension (RingEquiv.refl B) D) * X = X * C a + C (D a) := by
  simpa using C_mul_X (ρ := RingEquiv.refl B) (D := D) a

/-- **Higher right-Leibniz binomial formula** in `RightOreExtension (RingEquiv.refl B) D`. -/
theorem C_mul_X_pow_id (D : RightSigmaDerivation (RingEquiv.refl B)) (n : ℕ) (a : B) :
    (C a : RightOreExtension (RingEquiv.refl B) D) * X ^ n =
      ∑ j ∈ Finset.range (n + 1),
        n.choose j • ((X : RightOreExtension (RingEquiv.refl B) D) ^ j *
          C ((D : B → B)^[n - j] a)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let T : ℕ → ℕ → RightOreExtension (RingEquiv.refl B) D :=
      fun n j ↦ (X : RightOreExtension (RingEquiv.refl B) D) ^ j * C ((D : B → B)^[n - j] a)
    have hmul : (C a : RightOreExtension (RingEquiv.refl B) D) * X ^ (m + 1) =
        (∑ j ∈ Finset.range (m + 1), m.choose j • T (m + 1) (j + 1)) +
          ∑ j ∈ Finset.range (m + 1), m.choose j • T (m + 1) j := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; dsimp only [T]
      rw [smul_mul_assoc, mul_assoc, C_mul_X_id, mul_add, ← mul_assoc, ← pow_succ,
        Nat.succ_sub_succ_eq_sub, Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        Function.iterate_succ_apply', nsmul_add]
    have h2 : ∑ j ∈ Finset.range (m + 1), m.choose j • T (m + 1) j =
        (∑ j ∈ Finset.range (m + 1), m.choose (j + 1) • T (m + 1) (j + 1)) + T (m + 1) 0 := by
      rw [Finset.sum_range_succ' _ m, Nat.choose_zero_right, one_nsmul,
        Finset.sum_range_succ (fun j ↦ m.choose (j + 1) • T (m + 1) (j + 1)) m,
        Nat.choose_succ_self, zero_nsmul, add_zero]
    rw [hmul, h2, ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (m + 1),
      Nat.choose_zero_right, one_nsmul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_nsmul, Nat.choose_succ_succ]

end RightOreExtension

section RightCoeffAPI

variable {ρ : B ≃+* B} {D : RightSigmaDerivation ρ}

omit [Algebra ℤ B] in
private theorem iterate_apply_iterate_symm (ρ : B ≃+* B) :
    ∀ n a, (ρ : B → B)^[n] ((ρ.symm : B → B)^[n] a) = a
  | 0, _ => rfl
  | n + 1, a => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ρ.apply_symm_apply,
      iterate_apply_iterate_symm ρ n a]

omit [Algebra ℤ B] in
private theorem iterate_ringEquiv_mul (ρ : B ≃+* B) :
    ∀ n a b, (ρ : B → B)^[n] (a * b) = (ρ : B → B)^[n] a * (ρ : B → B)^[n] b
  | 0, _, _ => rfl
  | n + 1, a, b => by simp only [Function.iterate_succ_apply', map_mul, iterate_ringEquiv_mul ρ n]

/-- The `n`-th right coefficient of `p : RightOreExtension ρ D`. -/
def rightCoeff (p : RightOreExtension ρ D) (n : ℕ) : B :=
  rightCoeffLinearEquiv (k := ℤ) (leftTwist_bijective ρ) p n

theorem rightCoeff_def (p : RightOreExtension ρ D) (n : ℕ) :
    rightCoeff p n = rightCoeffLinearEquiv (k := ℤ) (leftTwist_bijective ρ) p n := rfl

@[simp, grind =] theorem rightCoeff_zero (n : ℕ) :
    rightCoeff (0 : RightOreExtension ρ D) n = 0 := by simp [rightCoeff]

@[simp, grind =] theorem rightCoeff_add (p q : RightOreExtension ρ D) (n : ℕ) :
    rightCoeff (p + q) n = rightCoeff p n + rightCoeff q n := by simp [rightCoeff]

@[simp, grind =] theorem rightCoeff_sub (p q : RightOreExtension ρ D) (n : ℕ) :
    rightCoeff (p - q) n = rightCoeff p n - rightCoeff q n := by simp [rightCoeff]

@[simp, grind =] theorem rightCoeff_neg (p : RightOreExtension ρ D) (n : ℕ) :
    rightCoeff (-p) n = -rightCoeff p n := by simp [rightCoeff]

@[simp, grind =] theorem rightCoeff_mul_C (p : RightOreExtension ρ D) (a : B) (n : ℕ) :
    rightCoeff (p * C a) n = rightCoeff p n * a := by simp [rightCoeff]

@[simp, grind =] theorem rightCoeff_X_pow (m n : ℕ) :
    rightCoeff ((X : RightOreExtension ρ D) ^ m) n = if m = n then 1 else 0 := by
  rw [rightCoeff, rightCoeffLinearEquiv_X_pow, Finsupp.single_apply]
  simp only [eq_comm]

theorem rightCoeff_X_pow_mul_C (m : ℕ) (a : B) (n : ℕ) :
    rightCoeff ((X : RightOreExtension ρ D) ^ m * C a) n = if m = n then a else 0 := by
  rw [rightCoeff_mul_C, rightCoeff_X_pow]; split_ifs <;> simp

@[simp, grind =] theorem rightCoeff_C (a : B) (n : ℕ) :
    rightCoeff (C a : RightOreExtension ρ D) n = if 0 = n then a else 0 := by
  simpa using rightCoeff_X_pow_mul_C (ρ := ρ) (D := D) 0 a n

@[simp, grind =] theorem rightCoeff_X (n : ℕ) :
    rightCoeff (X : RightOreExtension ρ D) n = if 1 = n then 1 else 0 := by
  simpa using rightCoeff_X_pow (ρ := ρ) (D := D) 1 n

/-- Right coefficients commute with finite sums. -/
theorem rightCoeff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → RightOreExtension ρ D) (n : ℕ) :
    rightCoeff (∑ i ∈ s, f i) n = ∑ i ∈ s, rightCoeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rightCoeff_add, ih]

/-- Two elements of `RightOreExtension ρ D` agree when all their right coefficients agree. -/
theorem rightCoeff_ext {p q : RightOreExtension ρ D}
    (h : ∀ n, rightCoeff p n = rightCoeff q n) : p = q :=
  (rightCoeffLinearEquiv (k := ℤ) (leftTwist_bijective ρ)).injective (Finsupp.ext h)

private theorem natDegree_eq_rightCoeff_sup (p : RightOreExtension ρ D) :
    p.natDegree = (rightCoeffLinearEquiv (k := ℤ) (leftTwist_bijective ρ) p).support.sup id := by
  conv_lhs => rw [← ofRightCoeff_rightCoeffLinearEquiv (leftTwist_bijective ρ) p]
  exact natDegree_ofRightCoeff (leftTwist_bijective ρ).injective _

/-- Right coefficients strictly above `p.natDegree` vanish. -/
theorem rightCoeff_eq_zero_of_natDegree_lt {p : RightOreExtension ρ D} {n : ℕ}
    (h : p.natDegree < n) : rightCoeff p n = 0 :=
  Finsupp.notMem_support_iff.mp fun hmem ↦
    (Finset.le_sup (f := id) hmem).not_gt (natDegree_eq_rightCoeff_sup p ▸ h)

/-- Right-coefficient expansion over `Finset.range m` whenever `p.natDegree < m`. -/
theorem eq_sum_X_pow_mul_C_rightCoeff_of_natDegree_lt {p : RightOreExtension ρ D} {m : ℕ}
    (hm : p.natDegree < m) : p = ∑ i ∈ Finset.range m, X ^ i * C (rightCoeff p i) := by
  refine rightCoeff_ext fun n ↦ ?_; rw [rightCoeff_finsetSum]
  by_cases hn : n < m
  · rw [Finset.sum_eq_single n (fun _ _ hin ↦ by simp [hin])
      (fun hmem ↦ absurd (Finset.mem_range.mpr hn) hmem)]; simp
  · rw [rightCoeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hm (not_lt.mp hn))]
    exact (Finset.sum_eq_zero fun _ hi ↦ by
      simp [ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (not_lt.mp hn))]).symm

/-- Right-coefficient expansion `p = ∑ i ∈ range (p.natDegree + 1), X ^ i * C (rightCoeff p i)`. -/
theorem eq_sum_X_pow_mul_C_rightCoeff (p : RightOreExtension ρ D) :
    p = ∑ i ∈ Finset.range (p.natDegree + 1), X ^ i * C (rightCoeff p i) :=
  eq_sum_X_pow_mul_C_rightCoeff_of_natDegree_lt (Nat.lt_succ_self p.natDegree)

/-- At any upper bound `m ≥ p.natDegree`, `coeff p m = ρ.symm^[m] (rightCoeff p m)`. -/
theorem coeff_eq_iterate_symm_rightCoeff_of_natDegree_le {p : RightOreExtension ρ D} {m : ℕ}
    (hm : p.natDegree ≤ m) : coeff p m = (ρ.symm : B → B)^[m] (rightCoeff p m) := by
  have hdeg := natDegree_eq_rightCoeff_sup p
  conv_lhs => rw [← ofRightCoeff_rightCoeffLinearEquiv (leftTwist_bijective ρ) p]
  exact coeff_ofRightCoeff_of_forall_le fun _ hn ↦ (Finset.le_sup (f := id) hn).trans (hdeg ▸ hm)

/-- At any degree upper bound `m ≥ p.natDegree`, left multiplication by `C α` multiplies the
`m`-th right coefficient on the left by `ρ^[m] α`. -/
theorem rightCoeff_C_mul_of_natDegree_le (α : B) {p : RightOreExtension ρ D} {m : ℕ}
    (hm : p.natDegree ≤ m) : rightCoeff (C α * p) m = (ρ : B → B)^[m] α * rightCoeff p m := by
  have h1 := coeff_eq_iterate_symm_rightCoeff_of_natDegree_le
    ((natDegree_mul_le (C α) p).trans (by rw [natDegree_C, zero_add]; exact hm) :
      (C α * p).natDegree ≤ m)
  rw [coeff_C_mul, coeff_eq_iterate_symm_rightCoeff_of_natDegree_le hm] at h1
  have h2 := congrArg ((ρ : B → B)^[m]) h1
  rw [iterate_ringEquiv_mul, iterate_apply_iterate_symm, iterate_apply_iterate_symm] at h2
  exact h2.symm

@[grind =] theorem Monic.rightCoeff_natDegree {f : RightOreExtension ρ D} (hf : f.Monic) :
    rightCoeff f f.natDegree = 1 := by
  have h := coeff_eq_iterate_symm_rightCoeff_of_natDegree_le (p := f) le_rfl
  rw [← leadingCoeff_def, monic_iff.mp hf] at h
  have h1 := congrArg ((ρ : B → B)^[f.natDegree]) h
  rw [Function.iterate_fixed (map_one ρ), iterate_apply_iterate_symm] at h1; exact h1.symm

end RightCoeffAPI
end RightOre

/-! ### 2. Two-sided monic polynomials and quotient rings `TwoSidedQuotient f` -/

section TwoSidedMonic

variable {B : Type*} [Ring B] [Algebra ℤ B] {ρ : B ≃+* B} {D : RightSigmaDerivation ρ}

/-- A polynomial `f : RightOreExtension ρ D` is *two-sided monic* if it is monic and its principal
left ideal equals its principal right ideal. -/
def IsTwoSidedMonic (f : RightOreExtension ρ D) : Prop :=
  f.Monic ∧ ∀ p : RightOreExtension ρ D, (∃ q, p * f = f * q) ∧ (∃ q, f * p = q * f)

@[simp, grind =] theorem isTwoSidedMonic_iff {f : RightOreExtension ρ D} :
    IsTwoSidedMonic f ↔
      f.Monic ∧ ∀ p : RightOreExtension ρ D, (∃ q, p * f = f * q) ∧ (∃ q, f * p = q * f) :=
  Iff.rfl

/-- Every two-sided monic Ore polynomial is monic. -/
theorem IsTwoSidedMonic.monic {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f) : f.Monic :=
  hf.1

/-- A monic polynomial is two-sided monic once the two-sided condition holds on `C a` and `X`. -/
theorem isTwoSidedMonic_of_generators {f : RightOreExtension ρ D} (hf : f.Monic)
    (hC : ∀ a : B, (∃ q, C a * f = f * q) ∧ (∃ q, f * C a = q * f))
    (hX : (∃ q, X * f = f * q) ∧ (∃ q, f * X = q * f)) : IsTwoSidedMonic f := by
  refine ⟨hf, fun p ↦ ?_⟩
  induction p using induction_on_mul with
  | C a => exact hC a
  | X => exact hX
  | add _ _ h₁ h₂ =>
    rcases h₁ with ⟨⟨q₁, hq₁⟩, ⟨r₁, hr₁⟩⟩; rcases h₂ with ⟨⟨q₂, hq₂⟩, ⟨r₂, hr₂⟩⟩
    exact ⟨⟨q₁ + q₂, by rw [add_mul, mul_add, hq₁, hq₂]⟩,
      ⟨r₁ + r₂, by rw [mul_add, add_mul, hr₁, hr₂]⟩⟩
  | mul _ _ h₁ h₂ =>
    rcases h₁ with ⟨⟨q₁, hq₁⟩, ⟨r₁, hr₁⟩⟩; rcases h₂ with ⟨⟨q₂, hq₂⟩, ⟨r₂, hr₂⟩⟩
    exact ⟨⟨q₁ * q₂, by rw [mul_assoc, hq₂, ← mul_assoc, hq₁, mul_assoc]⟩,
      ⟨r₁ * r₂, by rw [← mul_assoc, hr₁, mul_assoc, hr₂, ← mul_assoc]⟩⟩

/-- For two-sided monic `f`, `p ∈ TwoSidedIdeal.span {f} ↔ ∃ q, p = q * f`. -/
theorem mem_twoSidedIdeal_span_iff_exists_mul_left {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) {p : RightOreExtension ρ D} :
    p ∈ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)) ↔ ∃ q, p = q * f := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸
      TwoSidedIdeal.mul_mem_left _ q f (TwoSidedIdeal.subset_span (Set.mem_singleton f))⟩
  induction hp using TwoSidedIdeal.span_induction with
  | mem _ hx => rcases Set.mem_singleton_iff.mp hx with rfl; exact ⟨1, (one_mul _).symm⟩
  | zero => exact ⟨0, (zero_mul f).symm⟩
  | add _ _ _ _ hx hy =>
    rcases hx with ⟨qx, rfl⟩; rcases hy with ⟨qy, rfl⟩; exact ⟨qx + qy, (add_mul qx qy f).symm⟩
  | neg _ _ hx => rcases hx with ⟨qx, rfl⟩; exact ⟨-qx, (neg_mul qx f).symm⟩
  | left_absorb a _ _ hx => rcases hx with ⟨qx, rfl⟩; exact ⟨a * qx, (mul_assoc a qx f).symm⟩
  | right_absorb b _ _ hx =>
    rcases hx with ⟨qx, rfl⟩; obtain ⟨qb, hqb⟩ := (hf.2 b).2
    exact ⟨qx * qb, by rw [mul_assoc, hqb, mul_assoc]⟩

/-- For two-sided monic `f`, `p ∈ TwoSidedIdeal.span {f} ↔ ∃ q, p = f * q`. -/
theorem mem_twoSidedIdeal_span_iff_exists_mul_right {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) {p : RightOreExtension ρ D} :
    p ∈ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)) ↔ ∃ q, p = f * q := by
  rw [mem_twoSidedIdeal_span_iff_exists_mul_left hf]
  exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ (hf.2 q).1, fun ⟨q, hq⟩ ↦ hq ▸ (hf.2 q).2⟩

/-- For two-sided monic `f`, `p ∈ TwoSidedIdeal.span {f} ↔ modByUnit p ... = 0`. -/
theorem mem_twoSidedIdeal_span_iff_modByUnit_eq_zero {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) {p : RightOreExtension ρ D} :
    p ∈ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)) ↔
      modByUnit p hf.monic.isUnit_leadingCoeff = 0 := by
  rw [mem_twoSidedIdeal_span_iff_exists_mul_left hf,
    modByUnit_eq_zero_iff_exists_mul p hf.monic.isUnit_leadingCoeff]

/-- Any element of `TwoSidedIdeal.span {f}` with degree strictly less than `f.natDegree` is `0`. -/
theorem eq_zero_of_mem_twoSidedIdeal_span_of_natDegree_lt {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) {p : RightOreExtension ρ D}
    (hp : p ∈ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)))
    (hdeg : p.natDegree < f.natDegree) : p = 0 := by
  obtain ⟨q, rfl⟩ := (mem_twoSidedIdeal_span_iff_exists_mul_left hf).mp hp
  by_cases hq : q = 0
  · simp [hq]
  · have := hf.monic.natDegree_mul hq; omega

/-- The canonical quotient ring `RightOreExtension ρ D ⧸ TwoSidedIdeal.span {f}`. -/
abbrev TwoSidedQuotient (f : RightOreExtension ρ D) :=
  RightOreExtension ρ D ⧸ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D))

/-- The canonical surjective unital quotient homomorphism. -/
def quotMk (f : RightOreExtension ρ D) : RightOreExtension ρ D →+* TwoSidedQuotient f :=
  TwoSidedIdeal.Quotient.mkRingHom (TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)))

theorem quotMk_def (f p : RightOreExtension ρ D) :
    quotMk f p = TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {f}) p :=
  congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom _) p

theorem quotMk_surjective (f : RightOreExtension ρ D) : Function.Surjective (quotMk f) := by
  simpa only [quotMk, TwoSidedIdeal.Quotient.coe_mkRingHom] using
    TwoSidedIdeal.Quotient.mk_surjective (TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)))

@[simp, grind =] theorem quotMk_eq_zero_iff (f p : RightOreExtension ρ D) :
    quotMk f p = 0 ↔ p ∈ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)) := by
  rw [quotMk_def]; exact TwoSidedIdeal.Quotient.eq_zero_iff_mem

@[simp, grind =] theorem quotMk_self (f : RightOreExtension ρ D) : quotMk f f = 0 :=
  (quotMk_eq_zero_iff f f).mpr (TwoSidedIdeal.subset_span (Set.mem_singleton f))

/-- Universal descent of a unital ring homomorphism sending `f` to `0` to `TwoSidedQuotient f`. -/
def quotLift (f : RightOreExtension ρ D) {S : Type*} [Ring S]
    (φ : RightOreExtension ρ D →+* S) (hφ : φ f = 0) : TwoSidedQuotient f →+* S :=
  { TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)))
      φ.toNonUnitalRingHom (fun _ ha ↦ (TwoSidedIdeal.mem_ker _).mp <|
        (TwoSidedIdeal.span_le.mpr fun _ hx ↦
          Set.mem_singleton_iff.mp hx ▸ (TwoSidedIdeal.mem_ker _).mpr hφ) ha) with
    map_one' := by
      change TwoSidedIdeal.Quotient.lift _ _ _ (1 : TwoSidedQuotient f) = 1
      rw [← TwoSidedIdeal.Quotient.mk_one, TwoSidedIdeal.Quotient.lift_mk]; exact map_one φ }

@[simp, grind =] theorem quotLift_quotMk (f : RightOreExtension ρ D) {S : Type*} [Ring S]
    (φ : RightOreExtension ρ D →+* S) (hφ : φ f = 0) (p : RightOreExtension ρ D) :
    quotLift f φ hφ (quotMk f p) = φ p := by
  rw [quotMk_def]; exact TwoSidedIdeal.Quotient.lift_mk _ _ _ p

@[simp, grind =] theorem quotLift_comp_quotMk (f : RightOreExtension ρ D) {S : Type*} [Ring S]
    (φ : RightOreExtension ρ D →+* S) (hφ : φ f = 0) :
    (quotLift f φ hφ).comp (quotMk f) = φ := RingHom.ext fun p ↦ quotLift_quotMk f φ hφ p

theorem quotRingHom_ext {f : RightOreExtension ρ D} {S : Type*} [Ring S]
    {φ ψ : TwoSidedQuotient f →+* S} (h : φ.comp (quotMk f) = ψ.comp (quotMk f)) : φ = ψ :=
  RingHom.ext fun z ↦ by obtain ⟨p, rfl⟩ := quotMk_surjective f z; exact DFunLike.congr_fun h p

/-- The canonical coefficient ring homomorphism `B →+* TwoSidedQuotient f`. -/
def baseHom (f : RightOreExtension ρ D) : B →+* TwoSidedQuotient f := (quotMk f).comp CRingHom

/-- The image of the indeterminate `X` in `TwoSidedQuotient f`. -/
def gen (f : RightOreExtension ρ D) : TwoSidedQuotient f := quotMk f X

@[simp, grind =] theorem quotMk_C (f : RightOreExtension ρ D) (a : B) :
    quotMk f (C a) = baseHom f a := by simp [baseHom, CRingHom_eq_C]

@[simp, grind =] theorem quotMk_X (f : RightOreExtension ρ D) : quotMk f X = gen f := rfl

/-- Right Ore commutation relation in `TwoSidedQuotient f`. -/
theorem baseHom_mul_gen (f : RightOreExtension ρ D) (a : B) :
    baseHom f a * gen f = gen f * baseHom f (ρ a) + baseHom f (D a) := by
  rw [← quotMk_C, ← quotMk_X, ← map_mul, RightOreExtension.C_mul_X, map_add, map_mul,
    quotMk_X, quotMk_C, quotMk_C]

/-- Monic polynomial relation in `TwoSidedQuotient f`. -/
theorem gen_pow_natDegree_add_sum {f : RightOreExtension ρ D} (hf : f.Monic) :
    gen f ^ f.natDegree +
      ∑ i ∈ Finset.range f.natDegree, gen f ^ i * baseHom f (rightCoeff f i) = 0 := by
  have h := congrArg (quotMk f) (eq_sum_X_pow_mul_C_rightCoeff f)
  rw [quotMk_self, Finset.sum_range_succ, map_add, map_mul, map_pow, quotMk_X, quotMk_C,
    hf.rightCoeff_natDegree, map_one, mul_one, map_sum, add_comm] at h
  exact (congrArg (gen f ^ f.natDegree + ·) <|
    Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, map_pow, quotMk_X, quotMk_C]).trans h.symm

end TwoSidedMonic

/-! ### 3. Free right and left `B`-bases of `TwoSidedQuotient f` -/

section FreeBases

variable {B : Type*} [Ring B] [Algebra ℤ B] {ρ : B ≃+* B} {D : RightSigmaDerivation ρ}

private theorem natDegree_finsetSum_lt {ι : Type*} {s : Finset ι}
    {g : ι → RightOreExtension ρ D} {m : ℕ} (hm : 0 < m)
    (h : ∀ i ∈ s, (g i).natDegree < m) : (∑ i ∈ s, g i).natDegree < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (natDegree_add_le _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private theorem quotMk_eq_quotientMk (f p : RightOreExtension ρ D) :
    quotMk f p = Quotient.mk'' p := by
  rw [quotMk_def, ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]; rfl

/-- The canonical remainder representative of a class in `TwoSidedQuotient f` (`0` or degree
strictly below `f.natDegree`). -/
@[no_expose] def quotRem {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (z : TwoSidedQuotient f) : RightOreExtension ρ D :=
  Quotient.liftOn' z (fun p ↦ modByUnit p hf.monic.isUnit_leadingCoeff) fun p q hpq ↦ by
    have hsub : p - q ∈ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)) := by
      rw [← quotMk_eq_zero_iff, map_sub, quotMk_eq_quotientMk, quotMk_eq_quotientMk,
        Quotient.sound' hpq, sub_self]
    obtain ⟨s, hs⟩ := (mem_twoSidedIdeal_span_iff_exists_mul_left hf).mp hsub
    have hp : p = (s + divByUnit q hf.monic.isUnit_leadingCoeff) * f +
        modByUnit q hf.monic.isUnit_leadingCoeff := by
      rw [add_mul, add_assoc, divByUnit_mul_add_modByUnit, ← hs, sub_add_cancel]
    exact (eq_divByUnit_and_modByUnit_of_eq hf.monic.isUnit_leadingCoeff hp
      (modByUnit_eq_zero_or_natDegree_lt q hf.monic.isUnit_leadingCoeff)).2.symm

private theorem quotRem_quotMk {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (p : RightOreExtension ρ D) :
    quotRem hf (quotMk f p) = modByUnit p hf.monic.isUnit_leadingCoeff := by
  rw [quotMk_eq_quotientMk]; rfl

private theorem quotRem_quotMk_of_natDegree_lt {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    {p : RightOreExtension ρ D} (hp : p.natDegree < f.natDegree) : quotRem hf (quotMk f p) = p := by
  rw [quotRem_quotMk]
  exact (eq_divByUnit_and_modByUnit_of_eq (s := 0) hf.monic.isUnit_leadingCoeff (by simp)
    (Or.inr hp)).2.symm

private theorem quotMk_quotRem {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (z : TwoSidedQuotient f) : quotMk f (quotRem hf z) = z := by
  obtain ⟨p, rfl⟩ := quotMk_surjective f z; rw [quotRem_quotMk]
  have h := congrArg (quotMk f) (divByUnit_mul_add_modByUnit p hf.monic.isUnit_leadingCoeff)
  rw [map_add, map_mul, quotMk_self, mul_zero, zero_add] at h; exact h

private theorem quotRem_eq_zero_or_natDegree_lt {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (z : TwoSidedQuotient f) : quotRem hf z = 0 ∨ (quotRem hf z).natDegree < f.natDegree := by
  obtain ⟨p, rfl⟩ := quotMk_surjective f z
  rw [quotRem_quotMk]; exact modByUnit_eq_zero_or_natDegree_lt p hf.monic.isUnit_leadingCoeff

/-- Free right `B`-basis equivalence `(Fin f.natDegree → B) ≃+ TwoSidedQuotient f`. -/
def rightBasisEquiv {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f) :
    (Fin f.natDegree → B) ≃+ TwoSidedQuotient f where
  toFun c := ∑ i : Fin f.natDegree, gen f ^ (i : ℕ) * baseHom f (c i)
  invFun z i := rightCoeff (quotRem hf z) (i : ℕ)
  left_inv c := by
    by_cases hm : f.natDegree = 0
    · funext i; exact absurd i.isLt (by omega)
    · let p : RightOreExtension ρ D := ∑ j : Fin f.natDegree, X ^ (j : ℕ) * C (c j)
      have hp_mk : quotMk f p = ∑ j : Fin f.natDegree, gen f ^ (j : ℕ) * baseHom f (c j) := by
        simp [p, map_sum, map_mul, map_pow]
      have hp_deg : p.natDegree < f.natDegree := natDegree_finsetSum_lt (Nat.pos_of_ne_zero hm)
        fun j _ ↦ (natDegree_X_pow_mul_C_le (j : ℕ) (c j)).trans_lt j.isLt
      funext i; dsimp only
      rw [← hp_mk, quotRem_quotMk_of_natDegree_lt hf hp_deg, rightCoeff_finsetSum,
        Finset.sum_eq_single i
          (fun j _ hji ↦ by simp [show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hji (Fin.ext h)])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  right_inv z := by
    dsimp only; conv_rhs => rw [← quotMk_quotRem hf z]
    rcases quotRem_eq_zero_or_natDegree_lt hf z with hr0 | hrlt
    · simp [hr0]
    · conv_rhs =>
        rw [(eq_sum_X_pow_mul_C_rightCoeff_of_natDegree_lt hrlt).trans
          (Fin.sum_univ_eq_sum_range (fun i ↦ X ^ i * C (rightCoeff (quotRem hf z) i))
            f.natDegree).symm]
      simp only [map_sum, map_mul, map_pow, quotMk_X, quotMk_C]
  map_add' _ _ := by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem rightBasisEquiv_apply {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (c : Fin f.natDegree → B) :
    rightBasisEquiv hf c = ∑ i : Fin f.natDegree, gen f ^ (i : ℕ) * baseHom f (c i) := rfl

theorem rightBasisEquiv_symm_quotMk_of_natDegree_lt {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) {p : RightOreExtension ρ D} (hp : p.natDegree < f.natDegree)
    (i : Fin f.natDegree) : (rightBasisEquiv hf).symm (quotMk f p) i = rightCoeff p (i : ℕ) := by
  change rightCoeff (quotRem hf (quotMk f p)) (i : ℕ) = rightCoeff p (i : ℕ)
  rw [quotRem_quotMk_of_natDegree_lt hf hp]

theorem rightBasisEquiv_mul_right {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (c : Fin f.natDegree → B) (b : B) :
    rightBasisEquiv hf (fun i ↦ c i * b) = rightBasisEquiv hf c * baseHom f b := by
  simp only [rightBasisEquiv_apply, Finset.sum_mul, map_mul, mul_assoc]

@[simp, grind =] theorem rightBasisEquiv_symm_mul_baseHom {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) (z : TwoSidedQuotient f) (b : B) (i : Fin f.natDegree) :
    (rightBasisEquiv hf).symm (z * baseHom f b) i = (rightBasisEquiv hf).symm z i * b :=
  congrFun ((rightBasisEquiv hf).symm_apply_eq.mpr
    (by rw [rightBasisEquiv_mul_right, AddEquiv.apply_symm_apply] :
      rightBasisEquiv hf (fun j ↦ (rightBasisEquiv hf).symm z j * b) = z * baseHom f b).symm) i

/-- When `f` is two-sided monic of positive degree, `baseHom f` is injective. -/
theorem baseHom_injective {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (hm : 0 < f.natDegree) : Function.Injective (baseHom f) := fun a b hab ↦ by
  have hmem : C (a - b) ∈ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)) := by
    rw [← quotMk_eq_zero_iff, map_sub C, map_sub (quotMk f), quotMk_C, quotMk_C, hab, sub_self]
  exact sub_eq_zero.mp (C_injective <|
    (eq_zero_of_mem_twoSidedIdeal_span_of_natDegree_lt hf hmem
      (by rw [natDegree_C]; exact hm)).trans (map_zero C).symm)

/-- Right multiplication by `baseHom f b` for `b ∈ nonZeroDivisors B` has trivial kernel. -/
theorem mul_baseHom_eq_zero_of_mem_nonZeroDivisors {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) {b : B} (hb : b ∈ nonZeroDivisors B)
    {z : TwoSidedQuotient f} (hz : z * baseHom f b = 0) : z = 0 := by
  apply (rightBasisEquiv hf).symm.injective; funext i
  exact (hb.2 _ (by rw [← rightBasisEquiv_symm_mul_baseHom hf z b i, hz, map_zero,
    Pi.zero_apply])).trans (by simp)

/-- Free left `B`-basis equivalence `(Fin f.natDegree → B) ≃+ TwoSidedQuotient f`. -/
def leftBasisEquiv {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f) :
    (Fin f.natDegree → B) ≃+ TwoSidedQuotient f where
  toFun c := ∑ i : Fin f.natDegree, baseHom f (c i) * gen f ^ (i : ℕ)
  invFun z i := coeff (quotRem hf z) (i : ℕ)
  left_inv c := by
    by_cases hm : f.natDegree = 0
    · funext i; exact absurd i.isLt (by omega)
    · let p : RightOreExtension ρ D := ∑ j : Fin f.natDegree, monomial (j : ℕ) (c j)
      have hp_mk : quotMk f p = ∑ j : Fin f.natDegree, baseHom f (c j) * gen f ^ (j : ℕ) := by
        simp [p, ← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow]
      have hp_deg : p.natDegree < f.natDegree := natDegree_finsetSum_lt (Nat.pos_of_ne_zero hm)
        fun j _ ↦ (natDegree_monomial_le (j : ℕ) (c j)).trans_lt j.isLt
      funext i; dsimp only
      rw [← hp_mk, quotRem_quotMk_of_natDegree_lt hf hp_deg, finsetSum_coeff,
        Finset.sum_eq_single i
          (fun j _ hji ↦ by simp [show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hji (Fin.ext h)])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  right_inv z := by
    dsimp only; conv_rhs => rw [← quotMk_quotRem hf z]
    rcases quotRem_eq_zero_or_natDegree_lt hf z with hr0 | hrlt
    · simp [hr0]
    · have hr_sum : quotRem hf z =
          ∑ i : Fin f.natDegree, C (coeff (quotRem hf z) (i : ℕ)) * X ^ (i : ℕ) := by
        refine ext fun n ↦ ?_; rw [finsetSum_coeff]
        by_cases hn : n < f.natDegree
        · rw [Finset.sum_eq_single ⟨n, hn⟩
            (fun j _ hjn ↦ by
              simp [C_mul_X_pow_eq_monomial, show (j : ℕ) ≠ n from fun h ↦ hjn (Fin.ext h)])
            (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]; simp [C_mul_X_pow_eq_monomial]
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hrlt (not_lt.mp hn))]
          exact (Finset.sum_eq_zero fun j _ ↦ by
            simp [C_mul_X_pow_eq_monomial, ne_of_lt (lt_of_lt_of_le j.isLt (not_lt.mp hn))]).symm
      conv_rhs => rw [hr_sum]
      simp only [map_sum, map_mul, map_pow, quotMk_C, quotMk_X]
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem leftBasisEquiv_apply {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (c : Fin f.natDegree → B) :
    leftBasisEquiv hf c = ∑ i : Fin f.natDegree, baseHom f (c i) * gen f ^ (i : ℕ) := rfl

theorem leftBasisEquiv_symm_quotMk_of_natDegree_lt {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) {p : RightOreExtension ρ D} (hp : p.natDegree < f.natDegree)
    (i : Fin f.natDegree) : (leftBasisEquiv hf).symm (quotMk f p) i = coeff p (i : ℕ) := by
  change coeff (quotRem hf (quotMk f p)) (i : ℕ) = coeff p (i : ℕ)
  rw [quotRem_quotMk_of_natDegree_lt hf hp]

theorem leftBasisEquiv_mul_left {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (b : B) (c : Fin f.natDegree → B) :
    leftBasisEquiv hf (fun i ↦ b * c i) = baseHom f b * leftBasisEquiv hf c := by
  simp only [leftBasisEquiv_apply, Finset.mul_sum, map_mul, mul_assoc]

@[simp, grind =] theorem leftBasisEquiv_symm_baseHom_mul {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) (b : B) (z : TwoSidedQuotient f) (i : Fin f.natDegree) :
    (leftBasisEquiv hf).symm (baseHom f b * z) i = b * (leftBasisEquiv hf).symm z i :=
  congrFun ((leftBasisEquiv hf).symm_apply_eq.mpr
    (by rw [leftBasisEquiv_mul_left, AddEquiv.apply_symm_apply] :
      leftBasisEquiv hf (fun j ↦ b * (leftBasisEquiv hf).symm z j) = baseHom f b * z).symm) i

/-- Left multiplication by `baseHom f b` for `b ∈ nonZeroDivisors B` has trivial kernel. -/
theorem baseHom_mul_eq_zero_of_mem_nonZeroDivisors {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) {b : B} (hb : b ∈ nonZeroDivisors B)
    {z : TwoSidedQuotient f} (hz : baseHom f b * z = 0) : z = 0 := by
  apply (leftBasisEquiv hf).symm.injective; funext i
  exact (hb.1 _ (by rw [← leftBasisEquiv_symm_baseHom_mul hf b z i, hz, map_zero,
    Pi.zero_apply])).trans (by simp)

end FreeBases

/-! ### 4. Horner elements and Frobenius biorthogonality -/

section HornerFrobenius

variable {B : Type*} [Ring B] [Algebra ℤ B] {ρ : B ≃+* B} {D : RightSigmaDerivation ρ}

/-- The `j`-th Horner element `∑_{k = j + 1}^{deg f} gen f ^ (k - j - 1) * baseHom f (b_k)`. -/
def hornerElem (f : RightOreExtension ρ D) (j : ℕ) : TwoSidedQuotient f :=
  ∑ k ∈ Finset.Icc (j + 1) f.natDegree, gen f ^ (k - j - 1) * baseHom f (rightCoeff f k)

theorem hornerElem_def (f : RightOreExtension ρ D) (j : ℕ) :
    hornerElem f j =
      ∑ k ∈ Finset.Icc (j + 1) f.natDegree, gen f ^ (k - j - 1) * baseHom f (rightCoeff f k) := rfl

@[grind =] theorem hornerElem_pred {f : RightOreExtension ρ D}
    (hf : f.Monic) (hm : 0 < f.natDegree) : hornerElem f (f.natDegree - 1) = 1 := by
  rw [hornerElem_def, Nat.sub_add_cancel hm, Finset.Icc_self, Finset.sum_singleton,
    show f.natDegree - (f.natDegree - 1) - 1 = 0 by omega, pow_zero, one_mul,
    hf.rightCoeff_natDegree, map_one]

/-- Horner downward recurrence
`gen f * hornerElem f (j + 1) + baseHom f (b_{j+1}) = hornerElem f j`. -/
theorem gen_mul_hornerElem_succ {f : RightOreExtension ρ D} {j : ℕ} (hj : j + 1 < f.natDegree) :
    gen f * hornerElem f (j + 1) + baseHom f (rightCoeff f (j + 1)) = hornerElem f j := by
  rw [hornerElem_def, hornerElem_def, Finset.mul_sum,
    show Finset.Icc (j + 1) f.natDegree = insert (j + 1) (Finset.Icc (j + 2) f.natDegree) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    show j + 1 - j - 1 = 0 by omega, pow_zero, one_mul, add_comm]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
    have := (Finset.mem_Icc.mp hk).1
    rw [← mul_assoc, ← pow_succ', show k - (j + 1) - 1 + 1 = k - j - 1 by omega]

/-- Bottom Horner identity `gen f * hornerElem f 0 + baseHom f (rightCoeff f 0) = 0`. -/
theorem gen_mul_hornerElem_zero (f : RightOreExtension ρ D) :
    gen f * hornerElem f 0 + baseHom f (rightCoeff f 0) = 0 := by
  have hf := congrArg (quotMk f) (eq_sum_X_pow_mul_C_rightCoeff f)
  rw [quotMk_self, map_sum] at hf
  rw [hornerElem_def, Finset.mul_sum, hf,
    show Finset.range (f.natDegree + 1) = insert 0 (Finset.Icc 1 f.natDegree) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_zero, one_mul, quotMk_C, add_comm]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
    have := (Finset.mem_Icc.mp hk).1
    rw [map_mul, map_pow, quotMk_X, quotMk_C, ← mul_assoc, ← pow_succ',
      show k - 0 - 1 + 1 = k by omega]

section TopRightCoeff

variable {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f) (hm : 0 < f.natDegree)

/-- The top right-coefficient Frobenius functional `TwoSidedQuotient f →+ B`. -/
def topRightCoeff : TwoSidedQuotient f →+ B :=
  (Pi.evalAddMonoidHom (fun _ : Fin f.natDegree ↦ B)
    ⟨f.natDegree - 1, Nat.sub_lt hm one_pos⟩).comp (rightBasisEquiv hf).symm.toAddMonoidHom

theorem topRightCoeff_apply (z : TwoSidedQuotient f) :
    topRightCoeff hf hm z =
      (rightBasisEquiv hf).symm z ⟨f.natDegree - 1, Nat.sub_lt hm one_pos⟩ := rfl

@[simp, grind =] theorem topRightCoeff_mul_baseHom (z : TwoSidedQuotient f) (b : B) :
    topRightCoeff hf hm (z * baseHom f b) = topRightCoeff hf hm z * b :=
  rightBasisEquiv_symm_mul_baseHom hf z b ⟨f.natDegree - 1, Nat.sub_lt hm one_pos⟩

@[simp, grind =] theorem topRightCoeff_baseHom_mul (α : B) (z : TwoSidedQuotient f) :
    topRightCoeff hf hm (baseHom f α * z) =
      (ρ : B → B)^[f.natDegree - 1] α * topRightCoeff hf hm z := by
  let p : RightOreExtension ρ D :=
    ∑ i : Fin f.natDegree, X ^ (i : ℕ) * C ((rightBasisEquiv hf).symm z i)
  have hp_mk : quotMk f p = z :=
    (by simp only [p, rightBasisEquiv_apply, map_sum, map_mul, map_pow, quotMk_X, quotMk_C] :
      quotMk f p = rightBasisEquiv hf ((rightBasisEquiv hf).symm z)).trans
      ((rightBasisEquiv hf).apply_symm_apply z)
  have hp_deg : p.natDegree < f.natDegree :=
    natDegree_finsetSum_lt hm fun i _ ↦ (natDegree_X_pow_mul_C_le (i : ℕ) _).trans_lt i.isLt
  have hCp_deg : (C α * p).natDegree < f.natDegree :=
    (natDegree_mul_le _ _).trans_lt (by rw [natDegree_C, zero_add]; exact hp_deg)
  rw [← hp_mk, ← quotMk_C, ← map_mul, topRightCoeff_apply,
    rightBasisEquiv_symm_quotMk_of_natDegree_lt hf hCp_deg,
    rightCoeff_C_mul_of_natDegree_le α (Nat.le_sub_one_of_lt hp_deg),
    topRightCoeff_apply, rightBasisEquiv_symm_quotMk_of_natDegree_lt hf hp_deg]

/-- **Horner Frobenius biorthogonality**:
`topRightCoeff hf hm (gen f ^ i * hornerElem f j) = if i = j then 1 else 0`. -/
theorem topRightCoeff_gen_pow_mul_hornerElem {i j : ℕ}
    (hi : i < f.natDegree) (hj : j < f.natDegree) :
    topRightCoeff hf hm (gen f ^ i * hornerElem f j) = if i = j then 1 else 0 := by
  let H : RightOreExtension ρ D :=
    ∑ k ∈ Finset.Icc (j + 1) f.natDegree, X ^ (k - j - 1) * C (rightCoeff f k)
  have hH_mk : quotMk f H = hornerElem f j := by
    rw [hornerElem_def, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, map_pow, quotMk_X, quotMk_C]
  by_cases hij : i ≤ j
  · let p : RightOreExtension ρ D :=
      ∑ k ∈ Finset.Icc (j + 1) f.natDegree, X ^ (i + (k - j - 1)) * C (rightCoeff f k)
    have hp_mk : quotMk f p = gen f ^ i * hornerElem f j := by
      rw [← hH_mk, ← quotMk_X, ← map_pow, ← map_mul]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← pow_add]
    have hp_deg : p.natDegree < f.natDegree := natDegree_finsetSum_lt hm fun _ hk ↦ by
      have := (Finset.mem_Icc.mp hk).2; exact (natDegree_X_pow_mul_C_le _ _).trans_lt (by omega)
    rw [← hp_mk, topRightCoeff_apply, rightBasisEquiv_symm_quotMk_of_natDegree_lt hf hp_deg,
      rightCoeff_finsetSum]; dsimp only; split_ifs with heq
    · subst heq
      rw [Finset.sum_eq_single f.natDegree
        (fun k hk _ ↦ by
          have := Finset.mem_Icc.mp hk; simp [show i + (k - i - 1) ≠ f.natDegree - 1 by omega])
        (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem)]
      simp [show i + (f.natDegree - i - 1) = f.natDegree - 1 by omega,
        hf.monic.rightCoeff_natDegree]
    · exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_Icc.mp hk; simp [show i + (k - j - 1) ≠ f.natDegree - 1 by omega]
  · have hji : j < i := not_le.mp hij; simp only [ne_of_gt hji, ↓reduceIte]
    let R : RightOreExtension ρ D := ∑ k ∈ Finset.range (j + 1), X ^ k * C (rightCoeff f k)
    have hgenH : gen f ^ (j + 1) * hornerElem f j = -quotMk f R := by
      have h0 : quotMk f (X ^ (j + 1) * H + R) = 0 := by
        rw [show X ^ (j + 1) * H =
            ∑ k ∈ Finset.Icc (j + 1) f.natDegree, X ^ k * C (rightCoeff f k) by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have := (Finset.mem_Icc.mp hk).1
            rw [← mul_assoc, ← pow_add, show j + 1 + (k - j - 1) = k by omega],
          add_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
            have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega),
          show Finset.range (j + 1) ∪ Finset.Icc (j + 1) f.natDegree =
            Finset.range (f.natDegree + 1) by
            ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega,
          ← eq_sum_X_pow_mul_C_rightCoeff, quotMk_self]
      rw [map_add, map_mul, map_pow, quotMk_X, hH_mk] at h0; exact eq_neg_of_add_eq_zero_left h0
    let p : RightOreExtension ρ D :=
      -(∑ k ∈ Finset.range (j + 1), X ^ (i - (j + 1) + k) * C (rightCoeff f k))
    have hp_mk : quotMk f p = gen f ^ i * hornerElem f j := by
      conv_rhs => rw [show i = i - (j + 1) + (j + 1) by omega, pow_add, mul_assoc, hgenH, mul_neg]
      rw [map_neg, neg_inj, ← quotMk_X, ← map_pow, ← map_mul]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← pow_add]
    have hp_deg_lt : p.natDegree < f.natDegree - 1 := by
      rw [natDegree_neg]; exact natDegree_finsetSum_lt (by omega) fun _ hk ↦ by
        have := Finset.mem_range.mp hk; exact (natDegree_X_pow_mul_C_le _ _).trans_lt (by omega)
    rw [← hp_mk, topRightCoeff_apply,
      rightBasisEquiv_symm_quotMk_of_natDegree_lt hf (lt_of_lt_of_le hp_deg_lt (Nat.sub_le _ _))]
    exact rightCoeff_eq_zero_of_natDegree_lt hp_deg_lt

/-- **Horner reconstruction**: every `z : TwoSidedQuotient f` expands in the Horner basis with
coordinates `topRightCoeff hf hm (gen f ^ j * z)`. -/
theorem eq_sum_hornerElem_mul_topRightCoeff (z : TwoSidedQuotient f) :
    z = ∑ j : Fin f.natDegree,
      hornerElem f (j : ℕ) * baseHom f (topRightCoeff hf hm (gen f ^ (j : ℕ) * z)) := by
  let Φ : TwoSidedQuotient f →+ TwoSidedQuotient f :=
    { toFun := fun w ↦ ∑ j : Fin f.natDegree,
        hornerElem f (j : ℕ) * baseHom f (topRightCoeff hf hm (gen f ^ (j : ℕ) * w))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_add, map_add, map_add, mul_add] }
  have hΦ_mul : ∀ w (b : B), Φ w = w → Φ (w * baseHom f b) = w * baseHom f b := fun w b hw ↦ by
    suffices hlin : Φ (w * baseHom f b) = Φ w * baseHom f b by rw [hlin, hw]
    simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc (gen f ^ (j : ℕ)), topRightCoeff_mul_baseHom, map_mul, mul_assoc]
  have hΦ_horner : ∀ k : Fin f.natDegree, Φ (hornerElem f (k : ℕ)) = hornerElem f (k : ℕ) :=
    fun k ↦ by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by
          simp [topRightCoeff_gen_pow_mul_hornerElem hf hm j.isLt k.isLt,
            show (j : ℕ) ≠ (k : ℕ) from fun h ↦ hjk (Fin.ext h)])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [topRightCoeff_gen_pow_mul_hornerElem hf hm k.isLt k.isLt]
  have hΦ_pow : ∀ d : ℕ, d < f.natDegree → Φ (gen f ^ d) = gen f ^ d := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd; let j : Fin f.natDegree := ⟨f.natDegree - 1 - d, by omega⟩
      have hjv : (j : ℕ) = f.natDegree - 1 - d := rfl
      have hsplit : hornerElem f (j : ℕ) = gen f ^ d +
          ∑ k ∈ Finset.Icc ((j : ℕ) + 1) (f.natDegree - 1),
            gen f ^ (k - (j : ℕ) - 1) * baseHom f (rightCoeff f k) := by
        rw [hornerElem_def,
          show Finset.Icc ((j : ℕ) + 1) f.natDegree =
            insert f.natDegree (Finset.Icc ((j : ℕ) + 1) (f.natDegree - 1)) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          hf.monic.rightCoeff_natDegree, map_one, mul_one,
          show f.natDegree - (j : ℕ) - 1 = d by omega]
      rw [eq_sub_of_add_eq hsplit.symm, map_sub, hΦ_horner j, map_sum]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_; have := Finset.mem_Icc.mp hk
      exact hΦ_mul _ _ (ih (k - (j : ℕ) - 1) (by omega) (by omega))
  have hz : Φ z = z := by
    conv_lhs => rw [← (rightBasisEquiv hf).apply_symm_apply z, rightBasisEquiv_apply, map_sum]
    conv_rhs => rw [← (rightBasisEquiv hf).apply_symm_apply z, rightBasisEquiv_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hΦ_mul _ _ (hΦ_pow i i.isLt)
  exact hz.symm

/-- **Twisted left-basis identity**: if `h` semicommutes with `baseHom f` via `ρ^[f.natDegree - 1]`,
then `∑ k, baseHom f (topRightCoeff hf hm (u * hornerElem f k)) * h * gen f ^ k = h * u`. -/
theorem sum_baseHom_topRightCoeff_mul_hornerElem_mul_gen_pow {h : TwoSidedQuotient f}
    (hh : ∀ α : B, baseHom f ((ρ : B → B)^[f.natDegree - 1] α) * h = h * baseHom f α)
    (u : TwoSidedQuotient f) :
    ∑ k : Fin f.natDegree,
        baseHom f (topRightCoeff hf hm (u * hornerElem f (k : ℕ))) * h * gen f ^ (k : ℕ) =
      h * u := by
  let c := (leftBasisEquiv hf).symm u
  have hu : u = ∑ i : Fin f.natDegree, baseHom f (c i) * gen f ^ (i : ℕ) :=
    ((leftBasisEquiv hf).apply_symm_apply u).symm
  conv_lhs => rw [hu]
  conv_rhs => rw [hu, Finset.mul_sum]
  simp_rw [Finset.sum_mul, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i
    (fun k _ hki ↦ by
      rw [mul_assoc (baseHom f (c i)), topRightCoeff_baseHom_mul,
        topRightCoeff_gen_pow_mul_hornerElem hf hm i.isLt k.isLt]
      simp [show (i : ℕ) ≠ (k : ℕ) from fun h ↦ hki (Fin.ext h.symm)])
    (fun hi ↦ absurd (Finset.mem_univ i) hi),
    mul_assoc (baseHom f (c i)), topRightCoeff_baseHom_mul,
    topRightCoeff_gen_pow_mul_hornerElem hf hm i.isLt i.isLt]
  simp [hh (c i), mul_assoc]

end TopRightCoeff
end HornerFrobenius

/-! ### 5. Universal derivation lifting via `2 × 2` upper-triangular matrices -/

section DerivationLifting

variable {B S : Type*} [Ring B] [Algebra ℤ B] [Ring S] {ρ : B ≃+* B} {D : RightSigmaDerivation ρ}

section LiftDer

variable (φ : RightOreExtension ρ D →+* S) (g : S) (hg : ∀ α : B, φ (C α) * g = g * φ (C (ρ α)))

private def liftDerMatrixHom : RightOreExtension ρ D →+* Matrix (Fin 2) (Fin 2) S :=
  let diag : B →+* Matrix (Fin 2) (Fin 2) S :=
    { toFun := fun b ↦ Matrix.of fun i j : Fin 2 ↦ if i = j then φ (C b) else 0
      map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [C_one]
      map_mul' := fun _ _ ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, C_mul]
      map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }
  let matX : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then φ X else if i = 0 ∧ j = 1 then g
      else if i = 1 ∧ j = 1 then φ X else 0
  lift diag matX fun b ↦ by
    ext i j; have hore := oreRelation_of_ringHom φ b
    have hcomm : g * φ (C b) = φ (C (leftTwist ρ b)) * g := by
      simpa [leftTwist_apply, ρ.apply_symm_apply] using (hg (ρ.symm b)).symm
    fin_cases i <;> fin_cases j
    · simpa [diag, matX, Matrix.mul_apply, Fin.sum_univ_two] using hore
    · simpa [diag, matX, Matrix.mul_apply, Fin.sum_univ_two] using hcomm
    · simp [diag, matX, Matrix.mul_apply]
    · simpa [diag, matX, Matrix.mul_apply, Fin.sum_univ_two] using hore

private theorem liftDerMatrixHom_entries (p : RightOreExtension ρ D) :
    liftDerMatrixHom φ g hg p 0 0 = φ p ∧
      liftDerMatrixHom φ g hg p 1 0 = 0 ∧ liftDerMatrixHom φ g hg p 1 1 = φ p := by
  induction p using induction_on_mul with
  | C _ => simp [liftDerMatrixHom]
  | X => simp [liftDerMatrixHom]
  | add _ _ hp hq =>
    simp only [map_add, Matrix.add_apply, hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2, add_zero,
      and_self]
  | mul _ _ hp hq =>
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1,
      hq.2.2, mul_zero, zero_mul, add_zero, zero_add, and_self]

/-- Universal `φ`-derivation `RightOreExtension ρ D →+ S` vanishing on `C α` and sending `X` to `g`,
built via the `(0, 1)`-entry of a `2 × 2` upper-triangular matrix lift. -/
@[no_expose] def liftDer : RightOreExtension ρ D →+ S where
  toFun p := liftDerMatrixHom φ g hg p 0 1
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp, grind =] theorem liftDer_C (α : B) : liftDer φ g hg (C α) = 0 := by
  simp [liftDer, liftDerMatrixHom]

@[simp, grind =] theorem liftDer_X : liftDer φ g hg X = g := by simp [liftDer, liftDerMatrixHom]

/-- `liftDer φ g hg` satisfies the `φ`-Leibniz rule. -/
theorem liftDer_mul (p q : RightOreExtension ρ D) :
    liftDer φ g hg (p * q) = liftDer φ g hg p * φ q + φ p * liftDer φ g hg q := by
  have hp := liftDerMatrixHom_entries φ g hg p; have hq := liftDerMatrixHom_entries φ g hg q
  simp only [liftDer, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hp.1, hq.2.2, add_comm]

/-- Uniqueness of `liftDer`. -/
theorem liftDer_unique (d : RightOreExtension ρ D →+ S)
    (hmul : ∀ p q, d (p * q) = d p * φ q + φ p * d q)
    (hC : ∀ α, d (C α) = 0) (hX : d X = g) : d = liftDer φ g hg := by
  ext p
  induction p using induction_on_mul with
  | C _ => rw [hC, liftDer_C]
  | X => rw [hX, liftDer_X]
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | mul _ _ hp hq => rw [hmul, liftDer_mul, hp, hq]

end LiftDer

section QuotLiftDer

/-- Helper transporting `baseHom f α * g = g * baseHom f (ρ α)` to `quotMk f (C α)` without an
inline tactic proof in the public signature of `quotLiftDer`. -/
theorem quotMk_C_mul_eq_of_baseHom (f : RightOreExtension ρ D) (g : TwoSidedQuotient f)
    (hg : ∀ α : B, baseHom f α * g = g * baseHom f (ρ α)) (α : B) :
    quotMk f (C α) * g = g * quotMk f (C (ρ α)) := by
  simpa only [quotMk_C] using hg α

variable (f : RightOreExtension ρ D) (g : TwoSidedQuotient f)
  (hg : ∀ α : B, baseHom f α * g = g * baseHom f (ρ α))
  (hf0 : liftDer (quotMk f) g (quotMk_C_mul_eq_of_baseHom f g hg) f = 0)

/-- Descent of `liftDer (quotMk f) g hg` to a `B`-derivation on `TwoSidedQuotient f` whenever
`liftDer (quotMk f) g hg f = 0`. -/
def quotLiftDer : TwoSidedQuotient f →+ TwoSidedQuotient f :=
  QuotientAddGroup.lift
    (AddSubgroup.ofClass (TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D))))
    (liftDer (quotMk f) g (quotMk_C_mul_eq_of_baseHom f g hg)) fun x hx ↦ by
      have hx' : x ∈ TwoSidedIdeal.span ({f} : Set (RightOreExtension ρ D)) := hx; clear hx
      change liftDer (quotMk f) g (quotMk_C_mul_eq_of_baseHom f g hg) x = 0
      induction hx' using TwoSidedIdeal.span_induction with
      | mem _ hy => rcases Set.mem_singleton_iff.mp hy with rfl; exact hf0
      | zero => exact map_zero _
      | add _ _ _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | neg _ _ hy => rw [map_neg, hy, neg_zero]
      | left_absorb _ _ hy ihy =>
        rw [liftDer_mul, (quotMk_eq_zero_iff f _).mpr hy, ihy, mul_zero, mul_zero, add_zero]
      | right_absorb _ _ hy ihy =>
        rw [liftDer_mul, (quotMk_eq_zero_iff f _).mpr hy, ihy, zero_mul, zero_mul, add_zero]

@[simp, grind =] theorem quotLiftDer_quotMk (p : RightOreExtension ρ D) :
    quotLiftDer f g hg hf0 (quotMk f p) =
      liftDer (quotMk f) g (quotMk_C_mul_eq_of_baseHom f g hg) p := by
  rw [quotMk_def, ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
  exact QuotientAddGroup.lift_mk _ _ p

@[simp, grind =] theorem quotLiftDer_baseHom (α : B) :
    quotLiftDer f g hg hf0 (baseHom f α) = 0 := by rw [← quotMk_C, quotLiftDer_quotMk, liftDer_C]

@[simp, grind =] theorem quotLiftDer_gen : quotLiftDer f g hg hf0 (gen f) = g := by
  rw [← quotMk_X, quotLiftDer_quotMk, liftDer_X]

/-- `quotLiftDer f g hg hf0` is a derivation on `TwoSidedQuotient f`. -/
theorem quotLiftDer_mul (a b : TwoSidedQuotient f) :
    quotLiftDer f g hg hf0 (a * b) =
      quotLiftDer f g hg hf0 a * b + a * quotLiftDer f g hg hf0 b := by
  obtain ⟨p, rfl⟩ := quotMk_surjective f a; obtain ⟨q, rfl⟩ := quotMk_surjective f b
  rw [← map_mul, quotLiftDer_quotMk, liftDer_mul, quotLiftDer_quotMk, quotLiftDer_quotMk]

/-- Uniqueness of `quotLiftDer`. -/
theorem quotLiftDer_unique (d : TwoSidedQuotient f →+ TwoSidedQuotient f)
    (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    (hB : ∀ α, d (baseHom f α) = 0) (hX : d (gen f) = g) : d = quotLiftDer f g hg hf0 := by
  have hcomp := liftDer_unique (quotMk f) g (fun α ↦ by simpa only [quotMk_C] using hg α)
    (d.comp (quotMk f).toAddMonoidHom) (fun p q ↦ by simp [hmul])
    (fun α ↦ by simpa [quotMk_C] using hB α) (by simpa [quotMk_X] using hX)
  ext z; obtain ⟨p, rfl⟩ := quotMk_surjective f z
  rw [quotLiftDer_quotMk]; exact DFunLike.congr_fun hcomp p

end QuotLiftDer
end DerivationLifting

/-! ### 6. Nontrivial commutative and twisted dual-number witnesses -/

section Witnesses

/-- In `RightOreExtension (RingEquiv.refl ℤ) 0`, `X ^ 2 + 1` is two-sided monic of degree `2` with
nontrivial quotient ring. -/
theorem isTwoSidedMonic_and_nontrivial_X_sq_add_one_int :
    let f : RightOreExtension (RingEquiv.refl ℤ) 0 := X ^ 2 + 1
    IsTwoSidedMonic f ∧ f.natDegree = 2 ∧ Nontrivial (TwoSidedQuotient f) := by
  intro f
  have hdeg : f.natDegree = 2 := le_antisymm
    ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
    (le_natDegree_of_ne_zero (by simp [f, ← C_one, X_pow_eq_monomial]))
  have hmonic : f.Monic := by
    rw [monic_iff, leadingCoeff_def, hdeg]; simp [f, ← C_one, X_pow_eq_monomial]
  have hcomm : ∀ p q : RightOreExtension (RingEquiv.refl ℤ) 0, p * q = q * p :=
    mul_comm_iff.mpr ⟨mul_comm, AlgHom.ext fun _ ↦ rfl, by simp⟩
  have hts : IsTwoSidedMonic f := ⟨hmonic, fun p ↦ ⟨⟨p, hcomm p f⟩, ⟨p, hcomm f p⟩⟩⟩
  exact ⟨hts, hdeg, ⟨⟨baseHom f 0, baseHom f 1,
    fun h ↦ zero_ne_one (baseHom_injective hts (by omega) h)⟩⟩⟩

/-- The sign-flipping ring involution `a + b ε ↦ a - b ε` on `DualNumber ℚ`. -/
def dualNegRat : DualNumber ℚ ≃+* DualNumber ℚ where
  toFun x := TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd
  invFun x := TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' _ _ := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_sub,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        sub_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
  map_add' _ _ := by ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm]

@[simp, grind =] theorem dualNegRat_symm : dualNegRat.symm = dualNegRat := rfl

@[simp, grind =] theorem dualNegRat_eps : dualNegRat DualNumber.eps = -DualNumber.eps := by
  ext <;> simp [dualNegRat, DualNumber.eps, -DualNumber.inr_eq_smul_eps]

/-- Over `DualNumber ℚ` with `dualNegRat`, `f = X ^ 2 + X * C DualNumber.eps` is two-sided monic of
degree `2` with nontrivial quotient ring and `rightCoeff f 1 ≠ dualNegRat (rightCoeff f 1)`. -/
theorem isTwoSidedMonic_X_sq_add_X_mul_C_eps_dualNumber_rat :
    let f : RightOreExtension dualNegRat 0 := X ^ 2 + X * C DualNumber.eps
    IsTwoSidedMonic f ∧ f.natDegree = 2 ∧ Nontrivial (TwoSidedQuotient f) ∧
      rightCoeff f 1 ≠ dualNegRat (rightCoeff f 1) := by
  intro f
  have hXe_deg : (X * C DualNumber.eps : RightOreExtension dualNegRat 0).natDegree ≤ 1 := by
    simpa [pow_one] using natDegree_X_pow_mul_C_le (σ := leftTwist dualNegRat)
      (δ := (0 : RightSigmaDerivation dualNegRat).toLeftSigmaDerivation) 1 DualNumber.eps
  have hc2 : coeff f 2 = 1 := by
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (hXe_deg.trans_lt (by omega)), add_zero,
      X_pow_eq_monomial, coeff_monomial]; simp
  have hdeg : f.natDegree = 2 := le_antisymm
    ((natDegree_add_le _ _).trans (max_le (by simp) (hXe_deg.trans (by omega))))
    (le_natDegree_of_ne_zero (by rw [hc2]; exact one_ne_zero))
  have hmonic : f.Monic := by rw [monic_iff, leadingCoeff_def, hdeg, hc2]
  have hC : ∀ a : DualNumber ℚ, (C a : RightOreExtension dualNegRat 0) * f = f * C a := fun a ↦ by
    have h1 : (C a : RightOreExtension dualNegRat 0) * X ^ 2 = X ^ 2 * C a := by
      have hpow := RightOreExtension.C_mul_X_pow_zero (ρ := dualNegRat) 2 a
      rwa [show (dualNegRat : DualNumber ℚ → DualNumber ℚ)^[2] a = a by
        simpa [Function.iterate_succ_apply'] using dualNegRat.symm_apply_apply a] at hpow
    have hmul : dualNegRat a * DualNumber.eps = DualNumber.eps * a := by
      ext <;> simp [dualNegRat, DualNumber.eps, -DualNumber.inr_eq_smul_eps]
    dsimp only [f]; rw [mul_add, add_mul, h1, ← mul_assoc, RightOreExtension.C_mul_X_zero,
      mul_assoc, mul_assoc, ← C_mul, ← C_mul, hmul]
  set e2 : DualNumber ℚ := DualNumber.eps + DualNumber.eps
  have heps_e2 : DualNumber.eps * e2 = 0 := by
    ext <;> simp [e2, DualNumber.eps, -DualNumber.inr_eq_smul_eps]
  have hneg : (C DualNumber.eps : RightOreExtension dualNegRat 0) * X =
      X * C (-DualNumber.eps) := by rw [RightOreExtension.C_mul_X_zero, dualNegRat_eps]
  have hXf : (X : RightOreExtension dualNegRat 0) * f = f * (X + C e2) := by
    calc X * f = X ^ 3 + X ^ 2 * C DualNumber.eps := by
          dsimp only [f]; rw [mul_add, ← mul_assoc, ← sq, ← pow_succ']
      _ = X ^ 3 + X ^ 2 * C (-DualNumber.eps) + X ^ 2 * C e2 + X * C (DualNumber.eps * e2) := by
          rw [heps_e2, map_zero, mul_zero, add_zero, add_assoc, ← mul_add, ← map_add,
            show -DualNumber.eps + e2 = DualNumber.eps by
              ext <;> simp [e2, DualNumber.eps, -DualNumber.inr_eq_smul_eps]]
      _ = f * (X + C e2) := by
          dsimp only [f]; rw [add_mul, mul_add (X ^ 2), mul_add (X * C DualNumber.eps),
            mul_assoc X (C DualNumber.eps) X, hneg, ← mul_assoc X X, ← sq, ← pow_succ,
            mul_assoc X (C DualNumber.eps), ← C_mul]; abel
  have hfX : f * (X : RightOreExtension dualNegRat 0) = (X - C e2) * f := by
    have hC2f : C e2 * f = X ^ 2 * C e2 := by
      rw [hC]; dsimp only [f]
      rw [add_mul, mul_assoc, ← C_mul, heps_e2, map_zero, mul_zero, add_zero]
    calc f * X = X ^ 3 + X ^ 2 * C (-DualNumber.eps) := by
          dsimp only [f]; rw [add_mul, mul_assoc, hneg, ← pow_succ, ← mul_assoc X X, ← sq]
      _ = (X ^ 3 + X ^ 2 * C DualNumber.eps) - X ^ 2 * C e2 := by
          rw [← show DualNumber.eps - e2 = -DualNumber.eps by
            ext <;> simp [e2, DualNumber.eps, -DualNumber.inr_eq_smul_eps],
            map_sub, mul_sub, add_sub_assoc]
      _ = (X - C e2) * f := by
          rw [sub_mul, hC2f]; dsimp only [f]; rw [mul_add, ← mul_assoc, ← sq, ← pow_succ']
  have hts : IsTwoSidedMonic f :=
    isTwoSidedMonic_of_generators hmonic (fun a ↦ ⟨⟨C a, hC a⟩, ⟨C a, (hC a).symm⟩⟩)
      ⟨⟨X + C e2, hXf⟩, ⟨X - C e2, hfX⟩⟩
  have hne : rightCoeff f 1 ≠ dualNegRat (rightCoeff f 1) := fun h ↦ by
    have hrc1 : rightCoeff f 1 = DualNumber.eps := by
      dsimp only [f]; rw [rightCoeff_add, rightCoeff_X_pow, rightCoeff_mul_C, rightCoeff_X]; simp
    rw [hrc1, dualNegRat_eps] at h; have hsnd := congrArg TrivSqZeroExt.snd h
    simp [DualNumber.eps, -DualNumber.inr_eq_smul_eps] at hsnd; norm_num at hsnd
  exact ⟨hts, hdeg, ⟨⟨baseHom f 0, baseHom f 1,
    fun h ↦ zero_ne_one (baseHom_injective hts (by omega) h)⟩⟩, hne⟩

/-- In `RightOreExtension dualNegRat 0`, `X + 1` is monic yet not two-sided monic. -/
theorem monic_and_not_isTwoSidedMonic_X_add_one_dualNumber_rat :
    let g : RightOreExtension dualNegRat 0 := X + 1
    g.Monic ∧ ¬ IsTwoSidedMonic g := by
  intro g
  have hdeg : g.natDegree = 1 := le_antisymm
    ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
    (le_natDegree_of_ne_zero (by simp [g, ← C_one]))
  have hmonic : g.Monic := by rw [monic_iff, leadingCoeff_def, hdeg]; simp [g, ← C_one]
  refine ⟨hmonic, fun hts ↦ ?_⟩; obtain ⟨q, hq⟩ := (hts.2 (C DualNumber.eps)).1
  have hq0 : q.natDegree = 0 := by
    by_contra hne
    have hdeg_rhs : (g * q).natDegree = 1 + q.natDegree :=
      ((natDegree_mul_le g q).trans (by rw [hdeg])).antisymm (le_natDegree_of_ne_zero <| by
        rw [← hdeg, coeff_mul_degree_add_degree, monic_iff.mp hmonic, one_mul]; intro h0
        exact (fun h ↦ hne (by rw [h, natDegree_zero])) (leadingCoeff_eq_zero.mp <|
          ((leftTwist_bijective dualNegRat).injective.iterate g.natDegree).eq_iff.mp
            (h0.trans (iterate_map_zero (leftTwist dualNegRat) g.natDegree).symm)))
    have hdeg_lhs : (C DualNumber.eps * g : RightOreExtension dualNegRat 0).natDegree ≤ 1 :=
      (natDegree_mul_le _ _).trans (by rw [natDegree_C, zero_add, hdeg])
    rw [hq, hdeg_rhs] at hdeg_lhs; omega
  have hlhs : (C DualNumber.eps : RightOreExtension dualNegRat 0) * g =
      X * C (-DualNumber.eps) + C DualNumber.eps := by
    dsimp only [g]; rw [mul_add, mul_one, RightOreExtension.C_mul_X_zero, dualNegRat_eps]
  have hrhs : g * q = X * C (coeff q 0) + C (coeff q 0) := by
    conv_lhs => rw [eq_C_coeff_zero_of_natDegree_eq_zero hq0]
    dsimp only [g]; rw [add_mul, one_mul]
  rw [hlhs, hrhs] at hq
  have h1 := congrArg (fun p ↦ rightCoeff p 1) hq; have h0 := congrArg (fun p ↦ rightCoeff p 0) hq
  simp only [rightCoeff_add, rightCoeff_mul_C, rightCoeff_X, rightCoeff_C, ↓reduceIte,
    Nat.one_ne_zero, Nat.zero_ne_one, one_mul, zero_mul, zero_add, add_zero] at h1 h0
  have hsnd := congrArg TrivSqZeroExt.snd (h1.trans h0.symm)
  simp [DualNumber.eps, -DualNumber.inr_eq_smul_eps] at hsnd; norm_num at hsnd

end Witnesses

end TauCeti.OreExtension
