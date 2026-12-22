/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Skew-Monoid Difference Operators, Regular Shift Loci, and Abstract Wronski Formulas

This module develops three foundational algebraic and analytic tools for commuting families of
difference operators:

1. **Skew-monoid difference operator algebras (`RuijsenaarsMacdonald.ShiftDiffOp`)**: for an
additive monoid
   `M` acting on a `k`-algebra `R` via `act : Multiplicative M →* (R →ₐ[k] R)`, the ring and
   `k`-algebra of finite formal sums $\sum_{m \in M} r_m T^m$ with skewed multiplication
   $T^{m_1} r = \mathrm{act}(m_1)(r) T^{m_1}$, together with its canonical evaluation `k`-algebra
   homomorphism `evalHom` into $\mathrm{End}_k(R)$.
2. **Regular shift locus (`Complex.RegularShiftLocus`)**: the complement in $\mathbb{C}^n$ of the
   zero hyperplanes $\{x_i - x_j + k \delta = 0 \mid i \ne j,\, k \in \mathbb{Z}\}$ for a nonzero
   entire function $f : \mathbb{C} \to \mathbb{C}$, shown to be $\delta \mathbb{Z}^n$-invariant,
   dense, and nonempty, with faithful `evalHom` representation for $\delta \ne 0$.
3. **Abstract Wronski recurrence**: algebra membership (`RuijsenaarsMacdonald.wronski_mem_adjoin`),
forward and
   symmetric Hessenberg determinant formulas (`RuijsenaarsMacdonald.wronski_det_eq`,
   `RuijsenaarsMacdonald.wronski_det_eq_symm`), and the explicit composition expansion
   (`RuijsenaarsMacdonald.wronski_composition_eq`) derived from a Wronski-type recurrence over a
   field $K$.

## Main declarations

* `RuijsenaarsMacdonald.ShiftDiffOp`, `RuijsenaarsMacdonald.ShiftDiffOp.single`,
  `RuijsenaarsMacdonald.ShiftDiffOp.C`,
  `RuijsenaarsMacdonald.ShiftDiffOp.shiftOp`, `RuijsenaarsMacdonald.ShiftDiffOp.evalHom`:
  skew-monoid difference operator
  algebra and evaluation homomorphism.
* `Complex.RegularShiftLocus`, `Complex.mem_regularShiftLocus_add_zsmul`,
  `Complex.dense_regularShiftLocus`, `Complex.nonempty_regularShiftLocus`, `Complex.shiftAct`,
  `RuijsenaarsMacdonald.ShiftDiffOp.evalHom_shiftAct_injective`: regular shift locus, shift action,
  and
  faithfulness of evaluation for $\delta \ne 0$.
* `RuijsenaarsMacdonald.wronski_mem_adjoin`, `RuijsenaarsMacdonald.wronski_det_eq`,
  `RuijsenaarsMacdonald.wronski_det_eq_symm`,
  `RuijsenaarsMacdonald.wronski_composition_eq`: algebra membership, Hessenberg determinant
  formulas, and
  composition expansion from an abstract Wronski recurrence.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

/-! ### 1. General skew-monoid difference operator algebra -/

namespace RuijsenaarsMacdonald

section ShiftDiffOpDef

/-- The algebra of formal finite-support shift difference operators $\sum_{m \in M} r_m T^m$
with coefficients in `R`, shifts indexed by an additive monoid `M`, and skewing action
`act : Multiplicative M →* (R →ₐ[k] R)`. -/
@[ext]
structure ShiftDiffOp {k R M : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    [AddCommMonoid M] (act : Multiplicative M →* (R →ₐ[k] R)) where
  /-- Construct a difference operator from its finitely supported coefficient map. -/
  ofFinsupp ::
  /-- The finitely supported coefficient map `M →₀ R` of a difference operator. -/
  toFinsupp : M →₀ R

namespace ShiftDiffOp

noncomputable section

section AddCommGroup

variable {k R M : Type*} [CommSemiring k] [Ring R] [Algebra k R] [AddCommMonoid M]
  {act : Multiplicative M →* (R →ₐ[k] R)}

/-- `toFinsupp` is injective on `ShiftDiffOp act`. -/
theorem toFinsupp_injective : Function.Injective (toFinsupp : ShiftDiffOp act → M →₀ R) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ofFinsupp h

@[simp] theorem toFinsupp_inj {a b : ShiftDiffOp act} : a.toFinsupp = b.toFinsupp ↔ a = b :=
  toFinsupp_injective.eq_iff

@[simp] theorem ofFinsupp_toFinsupp (a : ShiftDiffOp act) : ofFinsupp a.toFinsupp = a := rfl

@[simp] theorem toFinsupp_ofFinsupp (f : M →₀ R) :
    (ofFinsupp f : ShiftDiffOp act).toFinsupp = f := rfl

/-- Zero operator in `ShiftDiffOp act`. -/
instance : Zero (ShiftDiffOp act) := ⟨⟨0⟩⟩

/-- Addition of difference operators in `ShiftDiffOp act`. -/
instance : Add (ShiftDiffOp act) := ⟨fun a b ↦ ⟨a.toFinsupp + b.toFinsupp⟩⟩

/-- Negation of a difference operator in `ShiftDiffOp act`. -/
instance : Neg (ShiftDiffOp act) := ⟨fun a ↦ ⟨-a.toFinsupp⟩⟩

/-- Subtraction of difference operators in `ShiftDiffOp act`. -/
instance : Sub (ShiftDiffOp act) := ⟨fun a b ↦ ⟨a.toFinsupp - b.toFinsupp⟩⟩

/-- Natural number scalar multiplication on `ShiftDiffOp act`. -/
instance : SMul ℕ (ShiftDiffOp act) := ⟨fun n a ↦ ⟨n • a.toFinsupp⟩⟩

/-- Integer scalar multiplication on `ShiftDiffOp act`. -/
instance : SMul ℤ (ShiftDiffOp act) := ⟨fun z a ↦ ⟨z • a.toFinsupp⟩⟩

/-- Base scalar multiplication by `k` on `ShiftDiffOp act`. -/
instance : SMul k (ShiftDiffOp act) := ⟨fun c a ↦ ⟨c • a.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_zero : (0 : ShiftDiffOp act).toFinsupp = 0 := rfl

@[simp, grind =] theorem toFinsupp_add (a b : ShiftDiffOp act) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_neg (a : ShiftDiffOp act) : (-a).toFinsupp = -a.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_sub (a b : ShiftDiffOp act) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_smul (c : k) (a : ShiftDiffOp act) :
    (c • a).toFinsupp = c • a.toFinsupp := rfl

/-- Additive commutative group structure on `ShiftDiffOp act`. -/
instance : AddCommGroup (ShiftDiffOp act) :=
  toFinsupp_injective.addCommGroup toFinsupp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `k`-module structure on `ShiftDiffOp act`. -/
instance : Module k (ShiftDiffOp act) :=
  toFinsupp_injective.module k ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Default element `0` for `ShiftDiffOp act`. -/
instance : Inhabited (ShiftDiffOp act) := ⟨0⟩

end AddCommGroup

section Single

variable {k R M : Type*} [CommSemiring k] [Ring R] [Algebra k R] [AddCommMonoid M]
  {act : Multiplicative M →* (R →ₐ[k] R)}

/-- Monomial shift difference operator `r T^m` supported at `m : M` with coefficient `r : R`. -/
def single (m : M) (r : R) : ShiftDiffOp act := ⟨Finsupp.single m r⟩

/-- Definitional unfolding of `ShiftDiffOp.single`. -/
theorem single_def (m : M) (r : R) : (single m r : ShiftDiffOp act) = ⟨Finsupp.single m r⟩ := rfl

@[simp, grind =] theorem toFinsupp_single (m : M) (r : R) :
    (single m r : ShiftDiffOp act).toFinsupp = Finsupp.single m r := rfl

@[simp, grind =] theorem single_zero (m : M) : (single m (0 : R) : ShiftDiffOp act) = 0 :=
  toFinsupp_injective (Finsupp.single_zero m)

@[simp, grind =] theorem single_add (m : M) (r₁ r₂ : R) :
    (single m (r₁ + r₂) : ShiftDiffOp act) = single m r₁ + single m r₂ :=
  toFinsupp_injective (Finsupp.single_add m r₁ r₂)

@[simp, grind =] theorem single_neg (m : M) (r : R) :
    (single m (-r) : ShiftDiffOp act) = -single m r :=
  toFinsupp_injective (Finsupp.single_neg m r)

@[simp, grind =] theorem single_sub (m : M) (r₁ r₂ : R) :
    (single m (r₁ - r₂) : ShiftDiffOp act) = single m r₁ - single m r₂ :=
  toFinsupp_injective (Finsupp.single_sub m r₁ r₂)

@[simp, grind =] theorem smul_single (c : k) (m : M) (r : R) :
    c • (single m r : ShiftDiffOp act) = single m (c • r) :=
  toFinsupp_injective (Finsupp.smul_single c m r)

/-- `single m` is injective for every `m : M`. -/
theorem single_injective (m : M) : Function.Injective (single m : R → ShiftDiffOp act) :=
  fun _ _ h ↦ Finsupp.single_injective m (congrArg toFinsupp h)

@[simp] theorem single_inj (m : M) {r₁ r₂ : R} :
    (single m r₁ : ShiftDiffOp act) = single m r₂ ↔ r₁ = r₂ := (single_injective m).eq_iff

@[simp] theorem single_eq_zero (m : M) {r : R} :
    (single m r : ShiftDiffOp act) = 0 ↔ r = 0 := by rw [← single_zero m, single_inj]

/-- `ShiftDiffOp act` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (ShiftDiffOp act) :=
  ⟨⟨single 0 1, 0, fun h ↦ one_ne_zero ((single_eq_zero 0).mp h)⟩⟩

/-- Sum of `toFinsupp` over `single` recovers any element of `ShiftDiffOp act`. -/
@[simp]
theorem sum_toFinsupp_single (a : ShiftDiffOp act) :
    (a.toFinsupp.sum fun m r ↦ (single m r : ShiftDiffOp act)) = a := by
  apply toFinsupp_injective
  have h : (a.toFinsupp.sum fun m r ↦ (single m r : ShiftDiffOp act)).toFinsupp =
      a.toFinsupp.sum fun m r ↦ (single m r : ShiftDiffOp act).toFinsupp :=
    map_finsuppSum (⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ : ShiftDiffOp act →+ (M →₀ R))
      a.toFinsupp (fun m r ↦ (single m r : ShiftDiffOp act))
  rw [h]; simp only [toFinsupp_single, Finsupp.sum_single]

/-- Additive induction principle on `ShiftDiffOp act` via `0`, `single m r`, and `+`. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {p : ShiftDiffOp act → Prop} (a : ShiftDiffOp act)
    (zero : p 0) (single : ∀ m r, p (single m r)) (add : ∀ x y, p x → p y → p (x + y)) : p a := by
  rw [← sum_toFinsupp_single a]
  exact Finset.sum_induction _ _ add zero fun m _ ↦ single m (a.toFinsupp m)

end Single

section RingAlgebra

variable {k R M : Type*} [CommSemiring k] [Ring R] [Algebra k R] [AddCommMonoid M]
  {act : Multiplicative M →* (R →ₐ[k] R)}

/-- Identity operator `1 = single 0 1` in `ShiftDiffOp act`. -/
instance : One (ShiftDiffOp act) := ⟨single 0 1⟩

/-- Skewed multiplication in `ShiftDiffOp act`. -/
instance : Mul (ShiftDiffOp act) :=
  ⟨fun a b ↦ a.toFinsupp.sum fun m₁ r₁ ↦
    b.toFinsupp.sum fun m₂ r₂ ↦ single (m₁ + m₂) (r₁ * act (Multiplicative.ofAdd m₁) r₂)⟩

/-- Definitional unfolding of `1 : ShiftDiffOp act`. -/
theorem one_def : (1 : ShiftDiffOp act) = single 0 1 := rfl

/-- Definitional unfolding of multiplication on `ShiftDiffOp act`. -/
theorem mul_def (a b : ShiftDiffOp act) :
    a * b = a.toFinsupp.sum fun m₁ r₁ ↦
      b.toFinsupp.sum fun m₂ r₂ ↦ single (m₁ + m₂) (r₁ * act (Multiplicative.ofAdd m₁) r₂) := rfl

@[simp, grind =] theorem toFinsupp_one : (1 : ShiftDiffOp act).toFinsupp = Finsupp.single 0 1 := rfl

@[simp, grind =] theorem single_zero_one : (single (0 : M) (1 : R) : ShiftDiffOp act) = 1 := rfl

@[simp, grind =]
theorem single_mul_single (m₁ m₂ : M) (r₁ r₂ : R) :
    (single m₁ r₁ : ShiftDiffOp act) * single m₂ r₂ =
      single (m₁ + m₂) (r₁ * act (Multiplicative.ofAdd m₁) r₂) := by
  rw [mul_def, toFinsupp_single, Finsupp.sum_single_index]
  · rw [toFinsupp_single, Finsupp.sum_single_index]; simp [mul_zero]
  · simp [zero_mul]

/-- Non-unital non-associative semiring structure on `ShiftDiffOp act`. -/
instance : NonUnitalNonAssocSemiring (ShiftDiffOp act) where
  left_distrib a b c := by
    classical
    simp only [mul_def, toFinsupp_add, ← Finsupp.sum_add]
    exact Finsupp.sum_congr fun m₁ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp)
      fun m₂ x y ↦ by simp [mul_add]
  right_distrib a b c := by
    classical
    simp only [mul_def, toFinsupp_add]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun m₁ x y ↦ ?_
    simp only [add_mul, single_add, Finsupp.sum_add]
  zero_mul a := by simp [mul_def]
  mul_zero a := by simp [mul_def]

/-- Ring structure on `ShiftDiffOp act` with skewed multiplication
`single m₁ r₁ * single m₂ r₂ = single (m₁ + m₂) (r₁ * act (Multiplicative.ofAdd m₁) r₂)`. -/
instance : Ring (ShiftDiffOp act) where
  mul_assoc a b c := by
    induction a using induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, add_mul, hx, hy, ← add_mul]
    | single m₁ r₁ =>
      induction b using induction_on with
      | zero => simp
      | add x y hx hy => rw [mul_add, add_mul, hx, hy, ← mul_add, ← add_mul]
      | single m₂ r₂ =>
        induction c using induction_on with
        | zero => simp
        | add x y hx hy => rw [mul_add, mul_add, hx, hy, ← mul_add]
        | single m₃ r₃ =>
          simp only [single_mul_single, add_assoc, ofAdd_add, map_mul, AlgHom.mul_apply, mul_assoc]
  one_mul a := by
    induction a using induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, hx, hy]
    | single m r => rw [one_def, single_mul_single]; simp
  mul_one a := by
    induction a using induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, hx, hy]
    | single m r => rw [one_def, single_mul_single]; simp

/-- `k`-algebra structure on `ShiftDiffOp act`. -/
instance : Algebra k (ShiftDiffOp act) :=
  _root_.Algebra.ofModule
    (fun c a b ↦ by
      induction a using induction_on with
      | zero => simp
      | add x y hx hy => rw [smul_add, add_mul, add_mul, smul_add, hx, hy]
      | single m₁ r₁ =>
        induction b using induction_on with
        | zero => simp
        | add x y hx hy => rw [mul_add, mul_add, smul_add, hx, hy]
        | single m₂ r₂ => simp)
    (fun c a b ↦ by
      induction a using induction_on with
      | zero => simp
      | add x y hx hy => rw [add_mul, add_mul, smul_add, hx, hy]
      | single m₁ r₁ =>
        induction b using induction_on with
        | zero => simp
        | add x y hx hy => rw [smul_add, mul_add, mul_add, smul_add, hx, hy]
        | single m₂ r₂ => simp)

/-- Embedding of `R` into `ShiftDiffOp act` as zeroth-order multiplication operators `r T^0`. -/
def C : R →ₐ[k] ShiftDiffOp act where
  toFun := single 0
  map_one' := rfl
  map_mul' r₁ r₂ := by rw [single_mul_single, zero_add, ofAdd_zero, map_one, AlgHom.one_apply]
  map_zero' := single_zero 0
  map_add' := single_add 0
  commutes' c := by
    change single (0 : M) (algebraMap k R c) = c • (1 : ShiftDiffOp act)
    rw [one_def, smul_single, Algebra.smul_def, mul_one]

/-- Definitional unfolding of `ShiftDiffOp.C`. -/
theorem C_def (r : R) : (C r : ShiftDiffOp act) = single 0 r := rfl

@[simp, grind =] theorem toFinsupp_C (r : R) :
    (C r : ShiftDiffOp act).toFinsupp = Finsupp.single 0 r := rfl

@[simp] theorem C_inj {r₁ r₂ : R} : (C r₁ : ShiftDiffOp act) = C r₂ ↔ r₁ = r₂ := single_inj 0

@[simp] theorem C_eq_zero {r : R} : (C r : ShiftDiffOp act) = 0 ↔ r = 0 := single_eq_zero 0

/-- `algebraMap` into `ShiftDiffOp act` factors through `C` and `algebraMap k R`. -/
theorem algebraMap_apply (c : k) : algebraMap k (ShiftDiffOp act) c = C (algebraMap k R c) := by
  change c • (1 : ShiftDiffOp act) = single 0 (algebraMap k R c)
  rw [one_def, smul_single, Algebra.smul_def, mul_one]

/-- Pure shift operator `T^m = 1 · T^m` associated with `m : M`. -/
def shiftOp (m : M) : ShiftDiffOp act := single m 1

/-- Definitional unfolding of `ShiftDiffOp.shiftOp`. -/
theorem shiftOp_def (m : M) : (shiftOp m : ShiftDiffOp act) = single m 1 := rfl

@[simp, grind =] theorem toFinsupp_shiftOp (m : M) :
    (shiftOp m : ShiftDiffOp act).toFinsupp = Finsupp.single m 1 := rfl

@[simp, grind =] theorem shiftOp_zero : (shiftOp (0 : M) : ShiftDiffOp act) = 1 := rfl

@[simp, grind =] theorem shiftOp_mul_shiftOp (m₁ m₂ : M) :
    (shiftOp m₁ : ShiftDiffOp act) * shiftOp m₂ = shiftOp (m₁ + m₂) := by simp [shiftOp_def]

@[simp, grind =] theorem shiftOp_pow (m : M) (n : ℕ) :
    (shiftOp m : ShiftDiffOp act) ^ n = shiftOp (n • m) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, shiftOp_mul_shiftOp, succ_nsmul]

@[simp, grind =] theorem C_mul_shiftOp (r : R) (m : M) :
    (C r : ShiftDiffOp act) * shiftOp m = single m r := by simp [C_def, shiftOp_def]

@[simp, grind =] theorem shiftOp_mul_C (m : M) (r : R) :
    (shiftOp m : ShiftDiffOp act) * C r = single m (act (Multiplicative.ofAdd m) r) := by
  simp [C_def, shiftOp_def]

/-- Factorization of `single m r` as `C r * shiftOp m`. -/
theorem single_eq_C_mul_shiftOp (m : M) (r : R) :
    (single m r : ShiftDiffOp act) = C r * shiftOp m := (C_mul_shiftOp r m).symm

/-- `shiftOp` is injective when `R` is nontrivial. -/
theorem shiftOp_injective [Nontrivial R] :
    Function.Injective (shiftOp : M → ShiftDiffOp act) := fun m₁ m₂ h ↦ by
  by_contra hm
  have h1 := congrArg (fun x : ShiftDiffOp act ↦ x.toFinsupp m₁) h
  simp [hm] at h1

@[simp] theorem shiftOp_inj [Nontrivial R] {m₁ m₂ : M} :
    (shiftOp m₁ : ShiftDiffOp act) = shiftOp m₂ ↔ m₁ = m₂ := shiftOp_injective.eq_iff

/-- Canonical `k`-algebra evaluation homomorphism sending `∑ r_m T^m` to the `k`-linear
endomorphism `f ↦ ∑ r_m * act (Multiplicative.ofAdd m) f` of `R`. -/
def evalHom : ShiftDiffOp act →ₐ[k] (R →ₗ[k] R) where
  toFun a := a.toFinsupp.sum fun m r ↦
    (LinearMap.mulLeft k r).comp (act (Multiplicative.ofAdd m)).toLinearMap
  map_one' := by
    rw [one_def, toFinsupp_single, Finsupp.sum_single_index (by ext f; simp)]; ext f; simp
  map_mul' a b := by
    classical
    have hz (m : M) :
        (LinearMap.mulLeft k (0 : R)).comp (act (Multiplicative.ofAdd m)).toLinearMap = 0 := by
      ext f; simp
    have hadd (u v : ShiftDiffOp act) :
        ((u + v).toFinsupp.sum fun m r ↦
          (LinearMap.mulLeft k r).comp (act (Multiplicative.ofAdd m)).toLinearMap) =
          (u.toFinsupp.sum fun m r ↦
            (LinearMap.mulLeft k r).comp (act (Multiplicative.ofAdd m)).toLinearMap) +
            (v.toFinsupp.sum fun m r ↦
              (LinearMap.mulLeft k r).comp (act (Multiplicative.ofAdd m)).toLinearMap) :=
      Finsupp.sum_add_index' hz (fun _ _ _ ↦ by ext f; simp [add_mul])
    induction a using induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, hadd, hadd, hx, hy, ← add_mul]
    | single m₁ r₁ =>
      induction b using induction_on with
      | zero => simp
      | add x y hx hy => rw [mul_add, hadd, hadd, hx, hy, ← mul_add]
      | single m₂ r₂ =>
        rw [single_mul_single]; simp only [toFinsupp_single]
        rw [Finsupp.sum_single_index (hz _), Finsupp.sum_single_index (hz _),
          Finsupp.sum_single_index (hz _)]
        ext f; simp [ofAdd_add, map_mul]
  map_zero' := by simp
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ ↦ by ext f; simp) (fun _ _ _ ↦ by ext f; simp [add_mul])
  commutes' c := by
    rw [algebraMap_apply, C_def, toFinsupp_single, Finsupp.sum_single_index (by ext f; simp)]
    ext f; simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional expansion of `evalHom`. -/
theorem evalHom_def (a : ShiftDiffOp act) : evalHom a = a.toFinsupp.sum fun m r ↦
    (LinearMap.mulLeft k r).comp (act (Multiplicative.ofAdd m)).toLinearMap := rfl

/-- Pointwise evaluation formula for `evalHom a f`. -/
theorem evalHom_apply (a : ShiftDiffOp act) (f : R) :
    evalHom a f = a.toFinsupp.sum fun m r ↦ r * act (Multiplicative.ofAdd m) f := by
  change (a.toFinsupp.sum fun m r ↦
    (LinearMap.mulLeft k r).comp (act (Multiplicative.ofAdd m)).toLinearMap) f = _
  rw [Finsupp.sum, LinearMap.sum_apply]; rfl

@[simp, grind =] theorem evalHom_single (m : M) (r f : R) :
    evalHom (single m r : ShiftDiffOp act) f = r * act (Multiplicative.ofAdd m) f := by
  rw [evalHom_apply, toFinsupp_single, Finsupp.sum_single_index (zero_mul _)]

@[simp, grind =] theorem evalHom_C (r f : R) : evalHom (C r : ShiftDiffOp act) f = r * f := by
  rw [C_def, evalHom_single, ofAdd_zero, map_one, AlgHom.one_apply]

@[simp, grind =] theorem evalHom_shiftOp (m : M) (f : R) :
    evalHom (shiftOp m : ShiftDiffOp act) f = act (Multiplicative.ofAdd m) f := by
  rw [shiftOp_def, evalHom_single, one_mul]

end RingAlgebra

end

end ShiftDiffOp

end ShiftDiffOpDef

end RuijsenaarsMacdonald

/-! ### 2. Regular shift locus on $\mathbb{C}^n$ and faithful shift action -/

namespace Complex

section RegularShiftLocus

/-- The regular shift locus in $\mathbb{C}^n$ associated with $f : \mathbb{C} \to \mathbb{C}$ and
step $\delta \in \mathbb{C}$: points $x$ where $f(x_i - x_j + k \delta) \ne 0$ for all $i \ne j$
and $k \in \mathbb{Z}$. -/
def RegularShiftLocus (f : ℂ → ℂ) (n : ℕ) (δ : ℂ) : Set (Fin n → ℂ) :=
  {x | ∀ i j : Fin n, i ≠ j → ∀ k : ℤ, f (x i - x j + (k : ℂ) * δ) ≠ 0}

/-- Definitional expansion of `Complex.RegularShiftLocus`. -/
theorem regularShiftLocus_def (f : ℂ → ℂ) (n : ℕ) (δ : ℂ) :
    RegularShiftLocus f n δ =
      {x | ∀ i j : Fin n, i ≠ j → ∀ k : ℤ, f (x i - x j + (k : ℂ) * δ) ≠ 0} := rfl

@[simp, grind =]
theorem mem_regularShiftLocus_iff {f : ℂ → ℂ} {n : ℕ} {δ : ℂ} {x : Fin n → ℂ} :
    x ∈ RegularShiftLocus f n δ ↔
      ∀ i j : Fin n, i ≠ j → ∀ k : ℤ, f (x i - x j + (k : ℂ) * δ) ≠ 0 := Iff.rfl

/-- Shift invariance of `RegularShiftLocus f n δ` under integer $\delta$-translations (`iff`
form). -/
theorem mem_regularShiftLocus_add_zsmul_iff {f : ℂ → ℂ} {n : ℕ} {δ : ℂ}
    (x : Fin n → ℂ) (ν : Fin n → ℤ) :
    (fun i ↦ x i + (ν i : ℂ) * δ) ∈ RegularShiftLocus f n δ ↔
      x ∈ RegularShiftLocus f n δ := by
  refine ⟨fun hx i j hij k ↦ ?_, fun hx i j hij k ↦ ?_⟩
  · convert hx i j hij (k - ν i + ν j) using 2; push_cast; ring
  · convert hx i j hij (k + ν i - ν j) using 2; push_cast; ring

/-- Shift invariance of `RegularShiftLocus f n δ` under integer $\delta$-translations. -/
theorem mem_regularShiftLocus_add_zsmul {f : ℂ → ℂ} {n : ℕ} {δ : ℂ}
    {x : Fin n → ℂ} (hx : x ∈ RegularShiftLocus f n δ) (ν : Fin n → ℤ) :
    (fun i ↦ x i + (ν i : ℂ) * δ) ∈ RegularShiftLocus f n δ :=
  (mem_regularShiftLocus_add_zsmul_iff x ν).mpr hx

/-- Shift invariance of `RegularShiftLocus f n δ` under nonnegative integer $\delta$-shifts. -/
theorem mem_regularShiftLocus_add_nsmul {f : ℂ → ℂ} {n : ℕ} {δ : ℂ}
    {x : Fin n → ℂ} (hx : x ∈ RegularShiftLocus f n δ) (μ : Fin n → ℕ) :
    (fun i ↦ x i + (μ i : ℂ) * δ) ∈ RegularShiftLocus f n δ := by
  simpa using mem_regularShiftLocus_add_zsmul hx (fun i ↦ (μ i : ℤ))

private lemma isOpen_dense_ne_zero_diff_shift {n : ℕ} {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    (δ : ℂ) (i j : Fin n) (hij : i ≠ j) (k : ℤ) :
    IsOpen {x : Fin n → ℂ | f (x i - x j + (k : ℂ) * δ) ≠ 0} ∧
      Dense {x : Fin n → ℂ | f (x i - x j + (k : ℂ) * δ) ≠ 0} := by
  let L : (Fin n → ℂ) → ℂ := fun x ↦ x i - x j + (k : ℂ) * δ
  have hL_cont : Continuous L :=
    ((continuous_apply i).sub (continuous_apply j)).add continuous_const
  refine ⟨isOpen_compl_singleton.preimage (hf_diff.continuous.comp hL_cont), fun p ↦ ?_⟩
  have hf_an : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf_diff
  obtain ⟨z₀, hfz₀⟩ := hf_ne
  have hev : ∀ᶠ z in nhdsWithin (L p) {L p}ᶜ, f z ≠ 0 := Filter.not_frequently.mp fun h ↦
    hfz₀ (AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero hf_an isPreconnected_univ
      (Set.mem_univ (L p)) h (Set.mem_univ z₀))
  have htend_add : Filter.Tendsto (fun t : ℂ ↦ L p + t) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhdsWithin (L p) {L p}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℂ ↦ L p + t) := continuous_const.add continuous_id
      simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht
  let v : Fin n → ℂ := Function.update 0 i 1
  have hL_shift : ∀ t : ℂ, L (p + t • v) = L p + t := fun t ↦ by
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, Function.update_self,
      Function.update_of_ne hij.symm, Pi.zero_apply, mul_one, mul_zero, add_zero]; ring
  have hev_t : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, p + t • v ∈ {q : Fin n → ℂ | f (L q) ≠ 0} :=
    (htend_add.eventually hev).mono fun t ht ↦ by simpa [Set.mem_ofPred_eq, hL_shift t] using ht
  have htend_p : Filter.Tendsto (fun t : ℂ ↦ p + t • v) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds p) := by
    conv_rhs => rw [← show p + (0 : ℂ) • v = p by simp]
    exact ((continuous_const.add
      (continuous_id.smul continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto htend_p hev_t

/-- Density of `Complex.RegularShiftLocus f n δ` in $\mathbb{C}^n$ for any nonzero entire
function `f`. -/
theorem dense_regularShiftLocus {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (n : ℕ) (δ : ℂ) :
    Dense (RegularShiftLocus f n δ) := by
  let U : Fin n × Fin n × ℤ → Set (Fin n → ℂ) := fun p ↦
    if p.1 ≠ p.2.1 then {x | f (x p.1 - x p.2.1 + (p.2.2 : ℂ) * δ) ≠ 0} else Set.univ
  have hU_eq : RegularShiftLocus f n δ = ⋂ p, U p := by
    ext x
    simp only [mem_regularShiftLocus_iff, Set.mem_iInter, Prod.forall, U]
    exact ⟨fun hx i j k ↦ by by_cases hij : i ≠ j <;> simp [hij, hx],
      fun hx i j hij k ↦ by simpa [hij] using hx i j k⟩
  rw [hU_eq]
  refine dense_iInter_of_isOpen (fun p ↦ ?_) (fun p ↦ ?_)
  · dsimp only [U]; split_ifs with hij
    · exact (isOpen_dense_ne_zero_diff_shift hf_diff hf_ne δ p.1 p.2.1 hij p.2.2).1
    · exact isOpen_univ
  · dsimp only [U]; split_ifs with hij
    · exact (isOpen_dense_ne_zero_diff_shift hf_diff hf_ne δ p.1 p.2.1 hij p.2.2).2
    · exact dense_univ

/-- Nonemptiness of `Complex.RegularShiftLocus f n δ` for any nonzero entire function `f`. -/
theorem nonempty_regularShiftLocus {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (n : ℕ) (δ : ℂ) :
    (RegularShiftLocus f n δ).Nonempty :=
  (dense_regularShiftLocus hf_diff hf_ne n δ).nonempty

/-- The $\mathbb{C}$-algebra endomorphism action of `Multiplicative (Fin n → ℕ)` on functions
`RegularShiftLocus f n δ → ℂ` given by $\mu \cdot g(x) = g(x + \mu \delta)$. -/
def shiftAct (f : ℂ → ℂ) (n : ℕ) (δ : ℂ) :
    Multiplicative (Fin n → ℕ) →*
      ((RegularShiftLocus f n δ → ℂ) →ₐ[ℂ] (RegularShiftLocus f n δ → ℂ)) where
  toFun μ :=
    { toFun := fun g x ↦
        g ⟨fun i ↦ x.val i + ((Multiplicative.toAdd μ) i : ℂ) * δ,
          mem_regularShiftLocus_add_nsmul x.property (Multiplicative.toAdd μ)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  map_one' := by ext g x; simp
  map_mul' μ₁ μ₂ := by
    ext g x; rw [AlgHom.mul_apply]; change g _ = g _; congr 1; ext i; simp [add_mul, add_assoc]

/-- Definitional evaluation of `Complex.shiftAct` at `μ : Multiplicative (Fin n → ℕ)`. -/
@[simp, grind =]
theorem shiftAct_apply (f : ℂ → ℂ) (n : ℕ) (δ : ℂ) (μ : Multiplicative (Fin n → ℕ))
    (g : RegularShiftLocus f n δ → ℂ) (x : RegularShiftLocus f n δ) :
    shiftAct f n δ μ g x =
      g ⟨fun i ↦ x.val i + ((Multiplicative.toAdd μ) i : ℂ) * δ,
        mem_regularShiftLocus_add_nsmul x.property (Multiplicative.toAdd μ)⟩ := rfl

/-- Evaluation of `Complex.shiftAct` at `Multiplicative.ofAdd μ` for `μ : Fin n → ℕ`. -/
@[simp, grind =]
theorem shiftAct_ofAdd_apply (f : ℂ → ℂ) (n : ℕ) (δ : ℂ) (μ : Fin n → ℕ)
    (g : RegularShiftLocus f n δ → ℂ) (x : RegularShiftLocus f n δ) :
    shiftAct f n δ (Multiplicative.ofAdd μ) g x =
      g ⟨fun i ↦ x.val i + (μ i : ℂ) * δ, mem_regularShiftLocus_add_nsmul x.property μ⟩ := rfl

end RegularShiftLocus

end Complex

namespace RuijsenaarsMacdonald.ShiftDiffOp

/-- When $\delta \ne 0$, the canonical evaluation homomorphism on
`ShiftDiffOp (Complex.shiftAct f n δ)` into $\mathbb{C}$-linear endomorphisms of
`Complex.RegularShiftLocus f n δ → ℂ` is injective. -/
theorem evalHom_shiftAct_injective {f : ℂ → ℂ} {n : ℕ} {δ : ℂ} (hδ : δ ≠ 0) :
    Function.Injective (evalHom (act := Complex.shiftAct f n δ)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro D hD
  ext μ₀ x₀
  let target : Fin n → ℂ := fun i ↦ x₀.val i + (μ₀ i : ℂ) * δ
  let g : Complex.RegularShiftLocus f n δ → ℂ := fun y ↦ if y.val = target then 1 else 0
  have hev : evalHom D g x₀ = 0 := by simp [hD]
  rw [evalHom_apply] at hev
  change (D.toFinsupp.sum fun μ c ↦ c * Complex.shiftAct f n δ (Multiplicative.ofAdd μ) g) x₀ = 0
    at hev
  rw [Finsupp.sum, Finset.sum_apply] at hev
  have hterm : ∀ μ : Fin n → ℕ,
      (D.toFinsupp μ * Complex.shiftAct f n δ (Multiplicative.ofAdd μ) g) x₀ =
        if μ = μ₀ then D.toFinsupp μ₀ x₀ else 0 := fun μ ↦ by
    simp only [Pi.mul_apply, Complex.shiftAct_ofAdd_apply, g]
    have hiff : (fun i ↦ x₀.val i + (μ i : ℂ) * δ) = target ↔ μ = μ₀ :=
      ⟨fun h ↦ funext fun i ↦
        Nat.cast_injective (mul_right_cancel₀ hδ (add_left_cancel (congrFun h i))),
       fun h ↦ h ▸ rfl⟩
    by_cases hμ : μ = μ₀
    · subst hμ; simp [target]
    · have hne : (fun i ↦ x₀.val i + (μ i : ℂ) * δ) ≠ target := mt hiff.mp hμ
      simp [hμ, hne]
  simp only [hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq] at hev
  by_cases hzero : D.toFinsupp μ₀ = 0 <;> simp_all

end RuijsenaarsMacdonald.ShiftDiffOp

/-! ### 3. Abstract Wronski recurrence: membership, determinants, and composition -/

namespace RuijsenaarsMacdonald

section WronskiMem

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

private lemma wronski_succ_eq {D H : ℕ → R} {c : ℕ → ℕ → K}
    (hD0 : D 0 = 1)
    (hW : ∀ l : ℕ, 1 ≤ l →
      ∑ r ∈ Finset.range (l + 1), (-1 : K) ^ r • (c r (l - r) • (D r * H (l - r))) = 0)
    {m : ℕ} (hc : c 0 (m + 1) ≠ 0) :
    H (m + 1) =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : K) ^ r • ((c (r + 1) (m - r) / c 0 (m + 1)) • (D (r + 1) * H (m - r))) := by
  have hrec := hW (m + 1) (Nat.succ_pos m)
  rw [Finset.sum_range_succ'] at hrec
  simp only [Nat.sub_zero, pow_zero, one_smul, hD0, one_mul] at hrec
  have h2 : H (m + 1) = (c 0 (m + 1))⁻¹ • -(∑ r ∈ Finset.range (m + 1),
      (-1 : K) ^ (r + 1) •
        (c (r + 1) (m + 1 - (r + 1)) • (D (r + 1) * H (m + 1 - (r + 1))))) := by
    rw [← eq_neg_of_add_eq_zero_right hrec, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h2, ← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.succ_sub_succ_eq_sub, pow_succ', neg_one_mul, neg_smul, neg_neg, smul_smul, smul_smul,
    smul_smul]
  congr 1; ring

/-- **Algebra membership from an abstract Wronski recurrence**: if $D_0 = H_0 = 1$,
$D_r = 0$ for $r > n$, $\sum_{r=0}^l (-1)^r c_{r,l-r} D_r H_{l-r} = 0$ for $l \ge 1$, and
$c_{0,k} \ne 0$ for $1 \le k \le l$, then $H_l$ lies in the $K$-subalgebra generated by
$D_1, \ldots, D_n$. -/
theorem wronski_mem_adjoin {n : ℕ} {D H : ℕ → R} {c : ℕ → ℕ → K}
    (hD0 : D 0 = 1) (hH0 : H 0 = 1)
    (hD_vanish : ∀ r : ℕ, n < r → D r = 0)
    (hW : ∀ l : ℕ, 1 ≤ l →
      ∑ r ∈ Finset.range (l + 1), (-1 : K) ^ r • (c r (l - r) • (D r * H (l - r))) = 0)
    (l : ℕ) (hc : ∀ k : ℕ, 1 ≤ k → k ≤ l → c 0 k ≠ 0) :
    H l ∈ Algebra.adjoin K (Set.range fun r : Fin n ↦ D (r.val + 1)) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m
    · rw [hH0]; exact Subalgebra.one_mem _
    · set S := Algebra.adjoin K (Set.range fun r : Fin n ↦ D (r.val + 1))
      rw [wronski_succ_eq hD0 hW (hc (m + 1) (Nat.succ_pos m) le_rfl)]
      refine Subalgebra.sum_mem S fun r hr ↦ Subalgebra.smul_mem S (Subalgebra.smul_mem S ?_ _) _
      by_cases hrn : n < r + 1
      · rw [hD_vanish (r + 1) hrn, zero_mul]; exact Subalgebra.zero_mem S
      · have hDr : D (r + 1) ∈ S := Algebra.subset_adjoin ⟨⟨r, by omega⟩, rfl⟩
        have hm_lt : m - r < m + 1 := by omega
        exact Subalgebra.mul_mem S hDr (ih (m - r) hm_lt fun k hk1 hk2 ↦ hc k hk1 (by omega))

end WronskiMem

section WronskiDet

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

private def wronskiEntry (D : ℕ → R) (c : ℕ → ℕ → K) (i j : ℕ) : R :=
  if i + 1 < j then 0 else (c (i + 1 - j) j / c 0 (i + 1)) • D (i + 1 - j)

private def wronskiMat (D : ℕ → R) (c : ℕ → ℕ → K) (l : ℕ) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun i j ↦ wronskiEntry D c i.val j.val

private lemma wronskiMat_submatrix_last_succAbove_det {D : ℕ → R} {c : ℕ → ℕ → K}
    (hD0 : D 0 = 1) {l : ℕ} (hc : ∀ k : ℕ, 1 ≤ k → k ≤ l + 1 → c 0 k ≠ 0)
    (j : Fin (l + 1)) :
    ((wronskiMat D c (l + 1)).submatrix Fin.castSucc j.succAbove).det =
      (wronskiMat D c j.val).det := by
  classical
  let A : Matrix (Fin l) (Fin l) R := (wronskiMat D c (l + 1)).submatrix Fin.castSucc j.succAbove
  let p : Fin l → Prop := fun a ↦ a.val < j.val
  have htri : ∀ a : Fin l, p a → ∀ b : Fin l, ¬p b → A a b = 0 := fun a ha b hb ↦ by
    have hsucc : j.succAbove b = b.succ :=
      Fin.succAbove_of_le_castSucc j b (by change j.val ≤ b.val; exact Nat.le_of_not_lt hb)
    simp only [A, Matrix.submatrix_apply, wronskiMat, Matrix.of_apply, wronskiEntry,
      Fin.val_castSucc, hsucc, Fin.val_succ]
    simp [show a.val + 1 < b.val + 1 by omega]
  rw [Matrix.twoBlockTriangular_det' A p htri]
  have h1 : (A.toBlock p p).det = (wronskiMat D c j.val).det := by
    have hj_le : j.val ≤ l := Nat.le_of_lt_succ j.isLt
    let e : {a : Fin l // p a} ≃ Fin j.val :=
      ⟨fun a ↦ ⟨a.val.val, a.property⟩, fun b ↦ ⟨⟨b.val, lt_of_lt_of_le b.isLt hj_le⟩, b.isLt⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Matrix.det_reindex_self e]; congr 1; ext a b
    let b' : Fin l := ⟨b.val, lt_of_lt_of_le b.isLt hj_le⟩
    have hsucc : j.succAbove b' = b'.castSucc :=
      Fin.succAbove_of_castSucc_lt j b' (by change b.val < j.val; exact b.isLt)
    change wronskiEntry D c a.val (j.succAbove b').val = wronskiEntry D c a.val b.val
    rw [hsucc]; rfl
  have h2 : (A.toBlock (fun a ↦ ¬p a) (fun a ↦ ¬p a)).det = 1 := by
    let B := A.toBlock (fun a ↦ ¬p a) (fun a ↦ ¬p a)
    have hB_lower : B.IsLowerTriangular := fun a b hab ↦ by
      have hsucc : j.succAbove b.val = b.val.succ :=
        Fin.succAbove_of_le_castSucc j b.val <| by
          change j.val ≤ b.val.val; exact Nat.le_of_not_lt b.property
      have hlt_val : a.val.val < b.val.val := hab
      change wronskiEntry D c a.val.val (j.succAbove b.val).val = 0
      rw [hsucc, Fin.val_succ]; simp [wronskiEntry, show a.val.val + 1 < b.val.val + 1 by omega]
    rw [Matrix.det_of_isLowerTriangular B hB_lower]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    have hja : j.val ≤ a.val.val := Nat.le_of_not_lt a.property
    have hsucc : j.succAbove a.val = a.val.succ :=
      Fin.succAbove_of_le_castSucc j a.val (by change j.val ≤ a.val.val; exact hja)
    have hne : c 0 (a.val.val + 1) ≠ 0 := hc (a.val.val + 1) (Nat.succ_pos _) (by omega)
    change wronskiEntry D c a.val.val (j.succAbove a.val).val = 1
    rw [hsucc, Fin.val_succ]; simp [wronskiEntry, div_self hne, hD0]
  rw [h1, h2, mul_one]

/-- **Forward Wronski Hessenberg determinant formula**: from $D_0 = H_0 = 1$,
$\sum_{r=0}^l (-1)^r c_{r,l-r} D_r H_{l-r} = 0$, and $c_{0,k} \ne 0$ for $1 \le k \le l$, we have
$H_l = \det\bigl(\frac{c_{i-j+1, j-1}}{c_{0, i}} D_{i-j+1}\bigr)_{i,j=1}^l$. -/
theorem wronski_det_eq {D H : ℕ → R} {c : ℕ → ℕ → K}
    (hD0 : D 0 = 1) (hH0 : H 0 = 1)
    (hW : ∀ l : ℕ, 1 ≤ l →
      ∑ r ∈ Finset.range (l + 1), (-1 : K) ^ r • (c r (l - r) • (D r * H (l - r))) = 0)
    (l : ℕ) (hc : ∀ k : ℕ, 1 ≤ k → k ≤ l → c 0 k ≠ 0) :
    H l = (Matrix.of fun i j : Fin l ↦
      if i.val + 1 < j.val then 0 else
        (c (i.val + 1 - j.val) j.val / c 0 (i.val + 1)) • D (i.val + 1 - j.val)).det := by
  change H l = (wronskiMat D c l).det
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m
    · simpa [wronskiMat] using hH0
    · rw [wronski_succ_eq hD0 hW (hc (m + 1) (Nat.succ_pos m) le_rfl),
        Matrix.det_succ_row (wronskiMat D c (m + 1)) (Fin.last m)]
      have hsub : ∀ j : Fin (m + 1),
          ((wronskiMat D c (m + 1)).submatrix (Fin.last m).succAbove j.succAbove).det =
            H j.val := fun j ↦ by
        rw [show (Fin.last m).succAbove = Fin.castSucc from Fin.succAbove_last,
          wronskiMat_submatrix_last_succAbove_det hD0 hc j]
        exact (ih j.val j.isLt fun k hk1 hk2 ↦ hc k hk1 (by omega)).symm
      have hrow : ∀ j : Fin (m + 1),
          (-1 : R) ^ ((Fin.last m : ℕ) + (j : ℕ)) * wronskiMat D c (m + 1) (Fin.last m) j *
            ((wronskiMat D c (m + 1)).submatrix (Fin.last m).succAbove j.succAbove).det =
            (-1 : K) ^ (m - j.val) •
              ((c (m + 1 - j.val) j.val / c 0 (m + 1)) • (D (m + 1 - j.val) * H j.val)) :=
                fun j ↦ by
        rw [hsub j]
        have hj_le : j.val ≤ m := Nat.le_of_lt_succ j.isLt
        simp only [wronskiMat, Matrix.of_apply, wronskiEntry, Fin.val_last,
          show ¬(m + 1 < j.val) by omega, ↓reduceIte]
        have hsign : (-1 : R) ^ (m + j.val) = algebraMap K R ((-1 : K) ^ (m - j.val)) := by
          rw [show m + j.val = (m - j.val) + 2 * j.val by omega, pow_add, pow_mul, neg_one_sq,
            one_pow, mul_one]; simp
        rw [hsign, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
      simp_rw [hrow]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        (-1 : K) ^ (m - j) • ((c (m + 1 - j) j / c 0 (m + 1)) • (D (m + 1 - j) * H j))),
        ← Finset.sum_range_reflect
          (fun r ↦ (-1 : K) ^ r • ((c (r + 1) (m - r) / c 0 (m + 1)) • (D (r + 1) * H (m - r))))
          (m + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega,
        show m - j + 1 = m + 1 - j by omega]

/-- **Converse Wronski Hessenberg determinant formula**: under the same Wronski recurrence over
a commutative ring `R`, assuming $c_{k,0} \ne 0$ for $1 \le k \le l$,
$D_l = \det\bigl(\frac{c_{j-1, i-j+1}}{c_{i, 0}} H_{i-j+1}\bigr)_{i,j=1}^l$. -/
theorem wronski_det_eq_symm {D H : ℕ → R} {c : ℕ → ℕ → K}
    (hD0 : D 0 = 1) (hH0 : H 0 = 1)
    (hW : ∀ l : ℕ, 1 ≤ l →
      ∑ r ∈ Finset.range (l + 1), (-1 : K) ^ r • (c r (l - r) • (D r * H (l - r))) = 0)
    (l : ℕ) (hc : ∀ k : ℕ, 1 ≤ k → k ≤ l → c k 0 ≠ 0) :
    D l = (Matrix.of fun i j : Fin l ↦
      if i.val + 1 < j.val then 0 else
        (c j.val (i.val + 1 - j.val) / c (i.val + 1) 0) • H (i.val + 1 - j.val)).det := by
  refine wronski_det_eq (D := H) (H := D) (c := fun r s ↦ c s r) hH0 hD0 (fun l hl ↦ ?_) l hc
  rw [← Finset.sum_range_reflect
    (fun r ↦ (-1 : K) ^ r • (c (l - r) r • (H r * D (l - r)))) (l + 1)]
  have hneg : ∀ r ∈ Finset.range (l + 1),
      (-1 : K) ^ (l + 1 - 1 - r) • (c (l - (l + 1 - 1 - r)) (l + 1 - 1 - r) •
        (H (l + 1 - 1 - r) * D (l - (l + 1 - 1 - r)))) =
      (-1 : K) ^ l • ((-1 : K) ^ r • (c r (l - r) • (D r * H (l - r)))) := fun r hr ↦ by
    have hr_le : r ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [show l + 1 - 1 - r = l - r by omega, show l - (l - r) = r by omega, mul_comm (H (l - r)),
      smul_smul, smul_smul, smul_smul]
    congr 1
    have hpow : (-1 : K) ^ (l - r) = (-1 : K) ^ l * (-1 : K) ^ r := by
      have hsq : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc (-1 : K) ^ (l - r) = (-1 : K) ^ (l - r) * ((-1 : K) ^ r * (-1 : K) ^ r) := by
            rw [hsq, mul_one]
        _ = (-1 : K) ^ l * (-1 : K) ^ r := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hr_le]
    rw [hpow]
  rw [Finset.sum_congr rfl hneg, ← Finset.smul_sum, hW l hl, smul_zero]

end WronskiDet

section WronskiComposition

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

private def compFilter (d l : ℕ) : Finset (Fin d → Fin (l + 1)) :=
  (Finset.univ : Finset (Fin d → Fin (l + 1))).filter
    fun r ↦ (∀ i : Fin d, 1 ≤ (r i : ℕ)) ∧ ∑ i : Fin d, (r i : ℕ) = l

private def compTerm (D : ℕ → R) (c : ℕ → ℕ → K) {d l : ℕ} (r : Fin d → Fin (l + 1)) : R :=
  (∏ i : Fin d, c (r i : ℕ) (∑ j ∈ Finset.Iio i, (r j : ℕ)) /
      c 0 (∑ j ∈ Finset.Iic i, (r j : ℕ))) •
    (∏ i : Fin d, D (r i : ℕ))

private lemma sum_Iio_castSucc {d : ℕ} (f : Fin (d + 1) → ℕ) (i : Fin d) :
    (∑ j ∈ Finset.Iio i.castSucc, f j) = ∑ j ∈ Finset.Iio i, f j.castSucc :=
  (Finset.sum_bij (fun j _ ↦ j.castSucc)
    (fun j hj ↦ Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hj)))
    (fun _ _ _ _ h ↦ Fin.castSucc_injective d h) (fun j hj ↦ by
      have hj_lt : j.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
      exact ⟨⟨j.val, lt_trans hj_lt i.isLt⟩, Finset.mem_Iio.mpr hj_lt, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_Iic_castSucc {d : ℕ} (f : Fin (d + 1) → ℕ) (i : Fin d) :
    (∑ j ∈ Finset.Iic i.castSucc, f j) = ∑ j ∈ Finset.Iic i, f j.castSucc :=
  (Finset.sum_bij (fun j _ ↦ j.castSucc)
    (fun j hj ↦ Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hj)))
    (fun _ _ _ _ h ↦ Fin.castSucc_injective d h) (fun j hj ↦ by
      have hj_le : j.val ≤ i.val := Fin.le_def.mp (Finset.mem_Iic.mp hj)
      exact ⟨⟨j.val, lt_of_le_of_lt hj_le i.isLt⟩, Finset.mem_Iic.mpr hj_le, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_Iio_last {d : ℕ} (f : Fin (d + 1) → ℕ) :
    (∑ j ∈ Finset.Iio (Fin.last d), f j) = ∑ j : Fin d, f j.castSucc :=
  (Finset.sum_bij (fun j _ ↦ j.castSucc)
    (fun j _ ↦ Finset.mem_Iio.mpr (Fin.castSucc_lt_last j))
    (fun _ _ _ _ h ↦ Fin.castSucc_injective d h)
    (fun j hj ↦ ⟨⟨j.val, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_Iic_last {d : ℕ} (f : Fin (d + 1) → ℕ) :
    (∑ j ∈ Finset.Iic (Fin.last d), f j) = ∑ j : Fin (d + 1), f j := by
  congr 1; ext j; simp [Fin.le_last]

private lemma compFilter_succ_sum {D : ℕ → R} {c : ℕ → ℕ → K} {d' l : ℕ}
    (hd' : d' ∈ Finset.Ico 1 l) :
    ∑ k ∈ Finset.Icc 1 (l - d'), ∑ r' ∈ compFilter d' (l - k),
        ((c k (l - k) / c 0 l) • (D k * compTerm D c r')) =
      ∑ r ∈ compFilter (d' + 1) l, compTerm D c r := by
  classical
  have hd'_bounds := Finset.mem_Ico.mp hd'
  rw [Finset.sum_sigma']
  let S_dom := (Finset.Icc 1 (l - d')).sigma (fun k ↦ compFilter d' (l - k))
  let φ : (p : Σ k : ℕ, Fin d' → Fin (l - k + 1)) →
      (p ∈ S_dom) → (Fin (d' + 1) → Fin (l + 1)) := fun p hp ↦
    have hk_le : p.1 ≤ l := by
      have := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).2; omega
    Fin.snoc (fun i : Fin d' ↦ ⟨(p.2 i : ℕ), by have := (p.2 i).isLt; omega⟩)
      ⟨p.1, Nat.lt_succ_of_le hk_le⟩
  refine Finset.sum_bij φ (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
    (fun r hr ↦ ?_) (fun p hp ↦ ?_)
  · simp only [S_dom, Finset.mem_sigma, Finset.mem_Icc, compFilter, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨hk1, hk2⟩, hr1, hrsum⟩
    refine ⟨fun i ↦ i.lastCases (by simp [φ, hk1]) (fun j ↦ by simpa [φ] using hr1 j), ?_⟩
    simp only [φ]; rw [Fin.sum_univ_castSucc]; simp; omega
  · have hlast := congrArg (fun f : Fin (d' + 1) → Fin (l + 1) ↦ (f (Fin.last d') : ℕ)) heq
    simp only [φ, Fin.snoc_last, Fin.val_mk] at hlast
    rcases p₁ with ⟨k₁, r₁⟩; rcases p₂ with ⟨k₂, r₂⟩
    dsimp only at hlast; subst hlast; congr 1; ext i
    simpa [φ] using congrArg (fun f : Fin (d' + 1) → Fin (l + 1) ↦ (f i.castSucc : ℕ)) heq
  · simp only [compFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨hr1, hrsum⟩
    let k : ℕ := (r (Fin.last d') : ℕ)
    have hrsum' : (∑ i : Fin d', (r i.castSucc : ℕ)) + k = l := by
      rw [← Fin.sum_univ_castSucc (fun i ↦ (r i : ℕ))]; exact hrsum
    have hd'_le : d' ≤ ∑ i : Fin d', (r i.castSucc : ℕ) := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d'))) fun i _ ↦ hr1 i.castSucc
    have hk_le : k ≤ l - d' := by omega
    let r' : Fin d' → Fin (l - k + 1) := fun i ↦
      ⟨(r i.castSucc : ℕ), by
        have := Finset.single_le_sum (f := fun j : Fin d' ↦ (r j.castSucc : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega⟩
    refine ⟨(⟨k, r'⟩ : Σ k : ℕ, Fin d' → Fin (l - k + 1)), ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, compFilter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨hr1 _, by omega⟩, fun i ↦ hr1 i.castSucc, by simp [r']; omega⟩
    · ext i; exact i.lastCases (by simp [φ, k]) (fun j ↦ by simp [φ, r'])
  · rcases p with ⟨k, r'⟩
    have hp' := hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, compFilter, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨hk1, hk2⟩, hr1, hrsum⟩
    let snocR := φ ⟨k, r'⟩ hp'
    have hIio_c (i : Fin d') :
        (∑ j ∈ Finset.Iio i.castSucc, (snocR j : ℕ)) = ∑ j ∈ Finset.Iio i, (r' j : ℕ) := by
      rw [sum_Iio_castSucc]; exact Finset.sum_congr rfl fun j _ ↦ by simp [snocR, φ]
    have hIic_c (i : Fin d') :
        (∑ j ∈ Finset.Iic i.castSucc, (snocR j : ℕ)) = ∑ j ∈ Finset.Iic i, (r' j : ℕ) := by
      rw [sum_Iic_castSucc]; exact Finset.sum_congr rfl fun j _ ↦ by simp [snocR, φ]
    have hIio_l : (∑ j ∈ Finset.Iio (Fin.last d'), (snocR j : ℕ)) = l - k := by
      rw [sum_Iio_last]; simpa [snocR, φ] using hrsum
    have hIic_l : (∑ j ∈ Finset.Iic (Fin.last d'), (snocR j : ℕ)) = l := by
      rw [sum_Iic_last, Fin.sum_univ_castSucc]; simp [snocR, φ]; omega
    change _ = (∏ i : Fin (d' + 1), c (snocR i : ℕ) (∑ j ∈ Finset.Iio i, (snocR j : ℕ)) /
        c 0 (∑ j ∈ Finset.Iic i, (snocR j : ℕ))) • (∏ i : Fin (d' + 1), D (snocR i : ℕ))
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i ↦ D (snocR i : ℕ))]
    simp only [hIio_c, hIic_c, hIio_l, hIic_l, snocR, φ, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_mk]
    dsimp only [compTerm]
    rw [mul_smul_comm, smul_smul, mul_comm (c k (l - k) / c 0 l), mul_comm (D k)]

/-- **Explicit Wronski composition formula**: from $D_0 = H_0 = 1$,
$\sum_{r=0}^l (-1)^r c_{r,l-r} D_r H_{l-r} = 0$, and $c_{0,k} \ne 0$ for $1 \le k \le l$
($l \ge 1$),
$$H_l = \sum_{d=1}^l (-1)^{l - d} \sum_{r_1 + \cdots + r_d = l,\, r_i \ge 1}
\left(\prod_{i=1}^d \frac{c_{r_i, r_1 + \cdots + r_{i-1}}}{c_{0, r_1 + \cdots + r_i}}\right)
D_{r_1} \cdots D_{r_d}.$$ -/
theorem wronski_composition_eq {D H : ℕ → R} {c : ℕ → ℕ → K}
    (hD0 : D 0 = 1) (hH0 : H 0 = 1)
    (hW : ∀ l : ℕ, 1 ≤ l →
      ∑ r ∈ Finset.range (l + 1), (-1 : K) ^ r • (c r (l - r) • (D r * H (l - r))) = 0)
    (l : ℕ) (hl : 1 ≤ l) (hc : ∀ k : ℕ, 1 ≤ k → k ≤ l → c 0 k ≠ 0) :
    H l = ∑ d ∈ Finset.Icc 1 l, (-1 : K) ^ (l - d) •
      ∑ r ∈ (Finset.univ : Finset (Fin d → Fin (l + 1))).filter
        (fun r ↦ (∀ i, 1 ≤ (r i : ℕ)) ∧ ∑ i, (r i : ℕ) = l),
        (∏ i : Fin d, c (r i : ℕ) (∑ j ∈ Finset.Iio i, (r j : ℕ)) /
          c 0 (∑ j ∈ Finset.Iic i, (r j : ℕ))) •
          (∏ i : Fin d, D (r i : ℕ)) := by
  classical
  change H l = ∑ d ∈ Finset.Icc 1 l, (-1 : K) ^ (l - d) • ∑ r ∈ compFilter d l, compTerm D c r
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hHl : H (m + 1) = ∑ k ∈ Finset.Icc 1 (m + 1),
        (-1 : K) ^ (k - 1) • ((c k (m + 1 - k) / c 0 (m + 1)) • (D k * H (m + 1 - k))) := by
      rw [wronski_succ_eq hD0 hW (hc (m + 1) (Nat.succ_pos m) le_rfl)]
      exact Finset.sum_bij (fun r _ ↦ r + 1)
        (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos r, Finset.mem_range.mp hr⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun r _ ↦ by simp [Nat.succ_sub_succ_eq_sub])
    have hIcc_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hHl]; nth_rw 1 [hIcc_split]
    rw [Finset.sum_insert (fun h ↦ (Finset.mem_Ico.mp h).2.ne rfl)]
    have h_head :
        (-1 : K) ^ (m + 1 - 1) •
            ((c (m + 1) (m + 1 - (m + 1)) / c 0 (m + 1)) • (D (m + 1) * H (m + 1 - (m + 1)))) =
          (-1 : K) ^ (m + 1 - 1) • ∑ r ∈ compFilter 1 (m + 1), compTerm D c r := by
      have hset : compFilter 1 (m + 1) = {fun _ : Fin 1 ↦ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩} := by
        ext r; simp only [compFilter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.forall_fin_one, Fin.sum_univ_one]
        exact ⟨fun ⟨_, hs⟩ ↦ funext fun i ↦ by fin_cases i; exact Fin.ext hs,
          fun hr ↦ hr ▸ ⟨hl, rfl⟩⟩
      rw [hset, Finset.sum_singleton, Nat.sub_self, hH0, mul_one]; congr 1; simp [compTerm]
    let term : ℕ → ℕ → R := fun k d' ↦ (-1 : K) ^ (m + 1 - (d' + 1)) •
      ∑ r' ∈ compFilter d' (m + 1 - k), ((c k (m + 1 - k) / c 0 (m + 1)) • (D k * compTerm D c r'))
    have h_tail_lhs :
        (∑ k ∈ Finset.Ico 1 (m + 1), (-1 : K) ^ (k - 1) •
            ((c k (m + 1 - k) / c 0 (m + 1)) • (D k * H (m + 1 - k)))) =
          ∑ d' ∈ Finset.Ico 1 (m + 1), (-1 : K) ^ (m + 1 - (d' + 1)) •
            ∑ k ∈ Finset.Icc 1 (m + 1 - d'), ∑ r' ∈ compFilter d' (m + 1 - k),
              ((c k (m + 1 - k) / c 0 (m + 1)) • (D k * compTerm D c r')) := by
      have h_exp :
          (∑ k ∈ Finset.Ico 1 (m + 1), (-1 : K) ^ (k - 1) •
              ((c k (m + 1 - k) / c 0 (m + 1)) • (D k * H (m + 1 - k)))) =
            ∑ p ∈ (Finset.Ico 1 (m + 1)).sigma (fun k ↦ Finset.Icc 1 (m + 1 - k)),
              term p.1 p.2 := by
        rw [← Finset.sum_sigma' (Finset.Ico 1 (m + 1)) (fun k ↦ Finset.Icc 1 (m + 1 - k)) term]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_bounds := Finset.mem_Ico.mp hk
        rw [ih (m + 1 - k) (by omega) (by omega) (fun j hj1 hj2 ↦ hc j hj1 (by omega)),
          Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun d' hd' ↦ ?_
        have hd'_bounds := Finset.mem_Icc.mp hd'
        dsimp only [term]; rw [mul_smul_comm, Finset.mul_sum]; simp_rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [smul_smul, smul_smul, smul_smul]; congr 1
        rw [mul_right_comm _ (c k (m + 1 - k) / c 0 (m + 1)), ← pow_add,
          show (k - 1) + (m + 1 - k - d') = m + 1 - (d' + 1) by omega]
      rw [h_exp]; symm
      calc
        _ = ∑ d' ∈ Finset.Ico 1 (m + 1), ∑ k ∈ Finset.Icc 1 (m + 1 - d'), term k d' :=
          Finset.sum_congr rfl fun d' _ ↦ by rw [Finset.smul_sum]
        _ = ∑ p ∈ (Finset.Ico 1 (m + 1)).sigma (fun d' ↦ Finset.Icc 1 (m + 1 - d')),
              term p.2 p.1 := Finset.sum_sigma' _ _ _
        _ = _ := Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢; omega)
          (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
          (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
            simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega, rfl⟩)
          (fun _ _ ↦ rfl)
    have hIcc1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (fun h ↦ by have := (Finset.mem_Icc.mp h).1; omega),
      h_head, h_tail_lhs]
    congr 1; exact Finset.sum_bij (fun d' _ ↦ d' + 1)
      (fun d' hd' ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hd' ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun d hd ↦ ⟨d - 1, by simp only [Finset.mem_Icc, Finset.mem_Ico] at hd ⊢; omega,
        by simp only [Finset.mem_Icc] at hd; omega⟩)
      (fun d' hd' ↦ by rw [compFilter_succ_sum hd'])

end WronskiComposition
end RuijsenaarsMacdonald
