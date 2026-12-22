module

public import TauCeti.RingTheory.Polynomial.Binomial.Filtration

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Bezout

/-!
# Integer-Valued Polynomials and Pólya's Binomial Basis Theorem

Given a commutative semiring `R` and a commutative `R`-algebra `S`, this module defines the
`R`-subalgebra `Polynomial.intValued R S : Subalgebra R S[X]` consisting of all polynomials
`f : S[X]` sending the image of `R` in `S` back into `Set.range (algebraMap R S)`, together with
its classical specialization `Polynomial.intValuedInt := Polynomial.intValued ℤ ℚ`.

We establish closure under scalar polynomials, composition, and step-`a` forward differences;
construct surjective `R`-algebra point-evaluation homomorphisms when `algebraMap R S` is injective;
prove the binomial forward-difference lowering and biorthogonality identities over binomial
polynomial rings (including every commutative `ℚ`-algebra `K`); derive the Newton–Gregory expansion
and five-way Pólya–Ostrowski characterization identifying `Polynomial.intValued ℤ K` with the
integral binomial span `TauCeti.ringChooseSpan X` and equipping `Polynomial.intValued ℤ K` and its
bounded-degree stages with explicit free `ℤ`-bases; and establish the Skolem–Cahen–Chabert
ring-theoretic structure of `Polynomial.intValued ℤ ℚ` (strict containment over `ℤ[X]`,
irreducibility and non-primality of `2`, failure of the UFD and Bézout properties, and
non-Noetherianity via the evaluation-at-zero kernel).

## Main declarations

* `Polynomial.intValued`: the `R`-subalgebra of `R`-valued polynomials in `S[X]`.
* `Polynomial.intValuedInt`: specialization `Polynomial.intValued ℤ ℚ`.
* `Polynomial.toIntValuedAlgHom`: canonical `R`-algebra homomorphism `R[X] →ₐ[R] intValued R S`.
* `Polynomial.intValuedEvalAlgHom`: surjective `R`-algebra evaluation map `intValued R S →ₐ[R] R`
  under `Function.Injective (algebraMap R S)`.
* `Polynomial.stepFwdDiff`: step-`a` forward-difference `S`-linear map `f ↦ f.comp (X + C a) - f`.
* `Polynomial.binomialPolynomialBasis_repr_apply` and
  `Polynomial.eq_sum_range_natDegree_ringChoose_X`: Newton–Gregory binomial coordinates and finite
  expansion over a nontrivial commutative `ℚ`-algebra `K`.
* `Polynomial.mem_intValued_int_tfae` and `Polynomial.intValued_int_eq_adjoin`: five-way
  Pólya–Ostrowski characterization of `Polynomial.intValued ℤ K`.
* `Polynomial.intValuedIntBasis`, `Polynomial.intValuedDegreeLE`, and
  `Polynomial.intValuedDegreeLEBasis`: free `ℤ`-bases of `Polynomial.intValued ℤ K` and its
  bounded-degree stages of rank `d + 1`.
* `Polynomial.irreducible_two_intValued`, `Polynomial.not_prime_two_intValued`,
  `Polynomial.not_uniqueFactorizationMonoid_intValued`, `Polynomial.intValuedMaxIdealTwoZero`,
  `Polynomial.not_isBezout_intValued`, `Polynomial.intValuedKerEvalZero`, and
  `Polynomial.not_isNoetherianRing_intValued`: ring-theoretic counterexamples in `intValued ℤ ℚ`.

## References

* Jiahao Qiu, *Polynomial orbits in totally minimal systems*, arXiv:2202.08782 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

open Finset

/-! ### Subalgebra of integer-valued polynomials and point evaluation -/

section CommSemiring

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- The `R`-subalgebra of `S[X]` consisting of all polynomials sending `algebraMap R S r` into
`Set.range (algebraMap R S)` for every `r : R`. -/
def intValued : Subalgebra R S[X] where
  carrier := {f : S[X] | ∀ r : R, f.eval (algebraMap R S r) ∈ Set.range (algebraMap R S)}
  add_mem' {f g} hf hg r :=
    let ⟨a, ha⟩ := hf r; let ⟨b, hb⟩ := hg r
    ⟨a + b, by rw [eval_add, ← ha, ← hb, map_add]⟩
  mul_mem' {f g} hf hg r :=
    let ⟨a, ha⟩ := hf r; let ⟨b, hb⟩ := hg r
    ⟨a * b, by rw [eval_mul, ← ha, ← hb, map_mul]⟩
  algebraMap_mem' c r := ⟨c, by rw [algebraMap_apply, eval_C]⟩

variable {R S}

/-- Characterization of membership in `intValued R S`. -/
@[grind =] theorem mem_intValued_iff {f : S[X]} :
    f ∈ intValued R S ↔ ∀ r : R, f.eval (algebraMap R S r) ∈ Set.range (algebraMap R S) := Iff.rfl

/-- Carrier characterization of `intValued R S` as a set of polynomials in `S[X]`. -/
@[simp] theorem coe_intValued : (intValued R S : Set S[X]) =
    {f : S[X] | ∀ r : R, f.eval (algebraMap R S r) ∈ Set.range (algebraMap R S)} := rfl

/-- Evaluating `f ∈ intValued R S` at `algebraMap R S r` lands in `Set.range (algebraMap R S)`. -/
theorem eval_algebraMap_mem_range_of_mem_intValued {f : S[X]} (hf : f ∈ intValued R S) (r : R) :
    f.eval (algebraMap R S r) ∈ Set.range (algebraMap R S) := hf r

/-- Every polynomial pushed forward from `R[X]` along `algebraMap R S` is `R`-valued on `S`. -/
theorem map_algebraMap_mem_intValued (p : R[X]) : p.map (algebraMap R S) ∈ intValued R S :=
  fun r ↦ ⟨p.eval r, by rw [eval_map, eval₂_at_apply]⟩

variable (R S) in
/-- The canonical `R`-algebra homomorphism `R[X] →ₐ[R] intValued R S` factoring coefficientwise
scalar extension through `intValued R S`. -/
noncomputable def toIntValuedAlgHom : R[X] →ₐ[R] intValued R S :=
  (mapAlgHom (Algebra.ofId R S)).codRestrict (intValued R S) map_algebraMap_mem_intValued

/-- Definitional unfolding of `toIntValuedAlgHom`. -/
theorem toIntValuedAlgHom_def : toIntValuedAlgHom R S =
      (mapAlgHom (Algebra.ofId R S)).codRestrict (intValued R S) map_algebraMap_mem_intValued := rfl

/-- Coercion of `toIntValuedAlgHom R S p` to `S[X]` is `p.map (algebraMap R S)`. -/
@[simp, grind =] theorem coe_toIntValuedAlgHom (p : R[X]) :
    (toIntValuedAlgHom R S p : S[X]) = p.map (algebraMap R S) := rfl

/-- The canonical `R`-algebra map `R[X] →ₐ[R] S[X]` factors through `intValued R S` via
`toIntValuedAlgHom R S`. -/
@[simp] theorem val_comp_toIntValuedAlgHom :
    (intValued R S).val.comp (toIntValuedAlgHom R S) = mapAlgHom (Algebra.ofId R S) := by
  ext p; rfl

/-- The indeterminate `X` belongs to `intValued R S`. -/
theorem X_mem_intValued : (X : S[X]) ∈ intValued R S := fun r ↦ ⟨r, eval_X.symm⟩

/-- Every scalar constant `C (algebraMap R S a)` belongs to `intValued R S`. -/
theorem C_algebraMap_mem_intValued (a : R) : C (algebraMap R S a) ∈ intValued R S :=
  (intValued R S).algebraMap_mem a

/-- Every linear translate `X + C (algebraMap R S a)` belongs to `intValued R S`. -/
theorem X_add_C_algebraMap_mem_intValued (a : R) : X + C (algebraMap R S a) ∈ intValued R S :=
  (intValued R S).add_mem X_mem_intValued (C_algebraMap_mem_intValued a)

/-- The subalgebra `intValued R S` is closed under polynomial composition. -/
theorem comp_mem_intValued {f g : S[X]} (hf : f ∈ intValued R S) (hg : g ∈ intValued R S) :
    f.comp g ∈ intValued R S := by
  intro r
  obtain ⟨r', hr'⟩ := hg r
  rw [eval_comp, ← hr']
  exact hf r'

/-- Translating the variable by `C (algebraMap R S a)` preserves `intValued R S`. -/
theorem comp_X_add_C_algebraMap_mem_intValued {f : S[X]} (hf : f ∈ intValued R S) (a : R) :
    f.comp (X + C (algebraMap R S a)) ∈ intValued R S :=
  comp_mem_intValued hf (X_add_C_algebraMap_mem_intValued a)

/-- When `algebraMap R S` is injective, for each `r : R` and `f ∈ intValued R S` there is a unique
element `y : R` whose image under `algebraMap R S` equals `f.eval (algebraMap R S r)`. -/
theorem existsUnique_algebraMap_eq_eval_of_mem_intValued
    (hinj : Function.Injective (algebraMap R S)) (r : R) {f : S[X]} (hf : f ∈ intValued R S) :
    ∃! y : R, algebraMap R S y = f.eval (algebraMap R S r) := by
  obtain ⟨y, hy⟩ := hf r
  exact ⟨y, hy, fun z hz ↦ hinj (hz.trans hy.symm)⟩

/-- When `algebraMap R S` is injective, point evaluation at `r : R` defines an `R`-algebra
homomorphism `intValued R S →ₐ[R] R` uniquely characterized by
`algebraMap R S (intValuedEvalAlgHom hinj r f) = (f : S[X]).eval (algebraMap R S r)`. -/
noncomputable def intValuedEvalAlgHom (hinj : Function.Injective (algebraMap R S)) (r : R) :
    intValued R S →ₐ[R] R where
  toFun f := Classical.choose (f.property r)
  map_one' := hinj <| by
    rw [Classical.choose_spec ((1 : intValued R S).property r), map_one, Subalgebra.coe_one,
      eval_one]
  map_mul' f g := hinj <| by
    rw [Classical.choose_spec ((f * g).property r), map_mul, Classical.choose_spec (f.property r),
      Classical.choose_spec (g.property r), Subalgebra.coe_mul, eval_mul]
  map_zero' := hinj <| by
    rw [Classical.choose_spec ((0 : intValued R S).property r), map_zero, Subalgebra.coe_zero,
      eval_zero]
  map_add' f g := hinj <| by
    rw [Classical.choose_spec ((f + g).property r), map_add, Classical.choose_spec (f.property r),
      Classical.choose_spec (g.property r), Subalgebra.coe_add, eval_add]
  commutes' c := hinj <| by
    rw [Classical.choose_spec ((algebraMap R (intValued R S) c).property r)]
    change (C (algebraMap R S c)).eval (algebraMap R S r) = algebraMap R S c
    exact eval_C

/-- Definitional unfolding of `intValuedEvalAlgHom`. -/
theorem intValuedEvalAlgHom_def (hinj : Function.Injective (algebraMap R S)) (r : R)
    (f : intValued R S) :
    intValuedEvalAlgHom hinj r f = Classical.choose (f.property r) := rfl

/-- Evaluating `algebraMap R S` on `intValuedEvalAlgHom hinj r f` recovers
`f.eval (algebraMap R S r)`. -/
@[simp, grind =]
theorem algebraMap_intValuedEvalAlgHom (hinj : Function.Injective (algebraMap R S)) (r : R)
    (f : intValued R S) :
    algebraMap R S (intValuedEvalAlgHom hinj r f) = (f : S[X]).eval (algebraMap R S r) :=
  Classical.choose_spec (f.property r)

/-- Characterization of `intValuedEvalAlgHom hinj r f = y` via `algebraMap R S y`. -/
theorem intValuedEvalAlgHom_eq_iff (hinj : Function.Injective (algebraMap R S)) (r : R)
    (f : intValued R S) (y : R) :
    intValuedEvalAlgHom hinj r f = y ↔
      algebraMap R S y = (f : S[X]).eval (algebraMap R S r) :=
  ⟨fun h ↦ h ▸ algebraMap_intValuedEvalAlgHom hinj r f,
    fun h ↦ hinj ((algebraMap_intValuedEvalAlgHom hinj r f).trans h.symm)⟩

/-- On polynomials pushed forward from `R[X]`, `intValuedEvalAlgHom hinj r` computes `p.eval r`.
-/
@[simp, grind =]
theorem intValuedEvalAlgHom_toIntValuedAlgHom (hinj : Function.Injective (algebraMap R S))
    (r : R) (p : R[X]) :
    intValuedEvalAlgHom hinj r (toIntValuedAlgHom R S p) = p.eval r :=
  hinj <| by rw [algebraMap_intValuedEvalAlgHom, coe_toIntValuedAlgHom, eval_map, eval₂_at_apply]

/-- Point evaluation `intValuedEvalAlgHom hinj r : intValued R S →ₐ[R] R` is surjective. -/
theorem intValuedEvalAlgHom_surjective (hinj : Function.Injective (algebraMap R S)) (r : R) :
    Function.Surjective (intValuedEvalAlgHom hinj r) :=
  fun c ↦ ⟨algebraMap R (intValued R S) c, (intValuedEvalAlgHom hinj r).commutes c⟩

end CommSemiring

/-- The classical subalgebra `Int(ℤ) = Int(ℤ, ℚ)` of integer-valued polynomials in `ℚ[X]`. -/
abbrev intValuedInt : Subalgebra ℤ ℚ[X] := intValued ℤ ℚ

/-! ### Bounded-degree stages and forward-difference operators -/

section DegreeLE

variable (K : Type*) [CommRing K]

/-- The `ℤ`-submodule of `intValued ℤ K` consisting of integer-valued polynomials of degree at most
`d` (including `0`). -/
def intValuedDegreeLE (d : ℕ) : Submodule ℤ (intValued ℤ K) where
  carrier := {f : intValued ℤ K | (f : K[X]).degree ≤ d}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (degree_add_le (f : K[X]) (g : K[X])).trans (max_le hf hg)
  smul_mem' z f hf := by
    change (z • (f : K[X])).degree ≤ d
    rw [← Int.cast_smul_eq_zsmul K]
    exact degree_smul_le (z : K) (f : K[X]) |>.trans hf

/-- Carrier set equality for `intValuedDegreeLE K d`. -/
theorem intValuedDegreeLE_def (d : ℕ) :
    (intValuedDegreeLE K d : Set (intValued ℤ K)) = {f : intValued ℤ K | (f : K[X]).degree ≤ d} :=
  rfl

/-- Membership in `intValuedDegreeLE K d` means having polynomial degree at most `d`. -/
@[simp, grind =] theorem mem_intValuedDegreeLE_iff (d : ℕ) (f : intValued ℤ K) :
    f ∈ intValuedDegreeLE K d ↔ (f : K[X]).degree ≤ d := Iff.rfl

/-- Membership in `intValuedDegreeLE K d` is equivalently characterized by `natDegree ≤ d`
(which holds for `0` as well as nonzero polynomials of degree at most `d`). -/
theorem mem_intValuedDegreeLE_iff_natDegree_le (d : ℕ) (f : intValued ℤ K) :
    f ∈ intValuedDegreeLE K d ↔ (f : K[X]).natDegree ≤ d := by
  rw [mem_intValuedDegreeLE_iff, natDegree_le_iff_degree_le]

end DegreeLE

section ForwardDiff

variable (S : Type*) [CommRing S]

/-- The step-`a` forward-difference `S`-linear endomorphism on `S[X]`, sending `f` to
`f.comp (X + C a) - f`. -/
noncomputable def stepFwdDiff (a : S) : S[X] →ₗ[S] S[X] where
  toFun f := f.comp (X + C a) - f
  map_add' f g := by rw [add_comp]; abel
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, mul_comp, C_comp, mul_sub]

variable {S}

/-- Action of the step-`a` forward-difference operator `stepFwdDiff S a` on a polynomial. -/
@[grind =] theorem stepFwdDiff_apply (a : S) (f : S[X]) :
    stepFwdDiff S a f = f.comp (X + C a) - f := rfl

/-- At unit increment `1`, `stepFwdDiff S 1` sends `f` to `f.comp (X + 1) - f`. -/
theorem stepFwdDiff_one_apply (f : S[X]) :
    stepFwdDiff S 1 f = f.comp (X + 1) - f := by rw [stepFwdDiff_apply, map_one]

/-- The step-`a` forward difference of a constant polynomial `C c` vanishes. -/
@[simp] theorem stepFwdDiff_C (a c : S) : stepFwdDiff S a (C c) = 0 := by simp [stepFwdDiff_apply]

/-- The step-`a` forward difference of the constant polynomial `1` vanishes. -/
@[simp] theorem stepFwdDiff_one (a : S) : stepFwdDiff S a 1 = 0 := by simp [stepFwdDiff_apply]

/-- The step-`a` forward difference of `X` is the constant polynomial `C a`. -/
@[simp] theorem stepFwdDiff_X (a : S) : stepFwdDiff S a X = C a := by simp [stepFwdDiff_apply]

/-- The step-`0` forward-difference operator on `S[X]` is zero. -/
@[simp] theorem stepFwdDiff_zero : stepFwdDiff S (0 : S) = 0 := by
  ext f
  simp [stepFwdDiff_apply]

/-- Evaluating `stepFwdDiff S a f` at `x` agrees with the pointwise forward difference
`fwdDiff a (fun t ↦ f.eval t) x`. -/
@[simp] theorem eval_stepFwdDiff (a : S) (f : S[X]) (x : S) :
    (stepFwdDiff S a f).eval x = fwdDiff a (fun t ↦ f.eval t) x := by
  simp [stepFwdDiff_apply, fwdDiff]

/-- Iterating `stepFwdDiff S a` commutes with polynomial evaluation into `fwdDiff a`. -/
theorem eval_iterate_stepFwdDiff (a : S) (f : S[X]) (k : ℕ) (x : S) :
    ((stepFwdDiff S a)^[k] f).eval x = ((fwdDiff a)^[k] (fun t ↦ f.eval t)) x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have hfun : (fun t ↦ (stepFwdDiff S a f).eval t) = fwdDiff a (fun t ↦ f.eval t) :=
      funext (eval_stepFwdDiff a f)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hfun]

/-- Iterated unit forward differences of `f : S[X]` at `0` expand as an alternating binomial sum
over `0, …, n`. -/
theorem eval_zero_iterate_stepFwdDiff_one (f : S[X]) (n : ℕ) : ((stepFwdDiff S 1)^[n] f).eval 0 =
      ∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * n.choose j) • f.eval (j : S) := by
  rw [eval_iterate_stepFwdDiff, fwdDiff_iter_eq_sum_shift]; simp

/-- Over commutative rings, `intValued R S` is closed under every `R`-step forward-difference
operator `stepFwdDiff S (algebraMap R S a)`. -/
theorem stepFwdDiff_algebraMap_mem_intValued {R : Type*} [CommRing R] [Algebra R S] (a : R)
    {f : S[X]} (hf : f ∈ intValued R S) :
    stepFwdDiff S (algebraMap R S a) f ∈ intValued R S :=
  (intValued R S).sub_mem (comp_X_add_C_algebraMap_mem_intValued hf a) hf

/-- Over commutative rings, `intValued R S` is closed under the unit forward-difference operator
`stepFwdDiff S 1`. -/
theorem stepFwdDiff_one_mem_intValued {R : Type*} [CommRing R] [Algebra R S] {f : S[X]}
    (hf : f ∈ intValued R S) :
    stepFwdDiff S 1 f ∈ intValued R S := by
  simpa only [map_one] using stepFwdDiff_algebraMap_mem_intValued (1 : R) hf

/-- Over commutative rings, `intValued R S` is closed under arbitrary iterates of the unit
forward-difference operator `stepFwdDiff S 1`. -/
theorem iterate_stepFwdDiff_one_mem_intValued {R : Type*} [CommRing R] [Algebra R S] (k : ℕ)
    {f : S[X]} (hf : f ∈ intValued R S) :
    ((stepFwdDiff S 1)^[k] f) ∈ intValued R S := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (stepFwdDiff_one_mem_intValued hf)

end ForwardDiff

/-! ### Binomial lowering, Newton–Gregory expansion, and Pólya's basis theorem -/

section BinomialPoly

variable (K : Type*) [CommRing K] [BinomialRing K[X]]

/-- The unit forward difference annihilates the degree-zero binomial polynomial `(X choose 0)`. -/
theorem stepFwdDiff_one_ringChoose_X_zero : stepFwdDiff K 1 (Ring.choose (X : K[X]) 0) = 0 := by
  rw [Ring.choose_zero_right, stepFwdDiff_one_apply, one_comp, sub_self]

/-- The unit forward difference lowers the binomial polynomial `(X choose (n + 1))` to
`(X choose n)`. -/
@[simp] theorem stepFwdDiff_one_ringChoose_X_succ (n : ℕ) :
    stepFwdDiff K 1 (Ring.choose (X : K[X]) (n + 1)) = Ring.choose (X : K[X]) n := by
  have hcomp : (Ring.choose (X : K[X]) (n + 1)).comp (X + 1) =
      Ring.choose (X + 1 : K[X]) (n + 1) := by
    simpa only [coe_compRingHom_apply, X_comp, add_comp, one_comp] using
      Ring.map_choose (compRingHom (X + 1 : K[X])) (X : K[X]) (n + 1)
  rw [stepFwdDiff_one_apply, hcomp, Ring.choose_succ_succ, add_sub_cancel_right]

/-- Iterating the unit forward difference `k` times on `(X choose n)` yields `(X choose (n - k))`
for `k ≤ n` and `0` for `n < k`. -/
theorem iterate_stepFwdDiff_one_ringChoose_X (k n : ℕ) :
    ((stepFwdDiff K 1)^[k] (Ring.choose (X : K[X]) n)) =
      if k ≤ n then Ring.choose (X : K[X]) (n - k) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [Function.iterate_succ_apply]
    | succ n =>
      rw [Function.iterate_succ_apply, stepFwdDiff_one_ringChoose_X_succ, ih n,
        Nat.succ_sub_succ_eq_sub]
      simp only [Nat.add_le_add_iff_right]

variable [BinomialRing K]

/-- Evaluating the `m`-th binomial polynomial `Ring.choose X m` at `0` yields `1` for `m = 0` and
`0` for `m ≥ 1`. -/
theorem eval_zero_ringChoose_X (m : ℕ) :
    (Ring.choose (X : K[X]) m).eval 0 = if m = 0 then 1 else 0 := by
  have h := Ring.map_choose (evalRingHom (0 : K)) (X : K[X]) m
  simpa only [coe_evalRingHom, eval_X, Ring.choose_zero_ite] using h

/-- Biorthogonality of iterated forward differences at `0` and binomial polynomials:
`((Δ^k (X choose n)).eval 0)` equals `1` if `k = n` and `0` otherwise. -/
@[simp] theorem eval_zero_iterate_stepFwdDiff_one_ringChoose_X (k n : ℕ) :
    (((stepFwdDiff K 1)^[k] (Ring.choose (X : K[X]) n)).eval 0) =
      if k = n then 1 else 0 := by
  rw [iterate_stepFwdDiff_one_ringChoose_X]
  split_ifs with hkn hkeq
  · subst hkeq
    rw [Nat.sub_self, Ring.choose_zero_right, eval_one]
  · have hne : n - k ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hkn hkeq)
    simp [eval_zero_ringChoose_X, hne]
  · omega
  · simp

/-- Evaluating `Ring.choose (X : K[X]) n` at an integer cast `(z : K)` yields the integer cast of
`Ring.choose (R := ℤ) z n`. -/
theorem eval_intCast_ringChoose_X (n : ℕ) (z : ℤ) :
    (Ring.choose (X : K[X]) n).eval (z : K) = ((Ring.choose z n : ℤ) : K) := by
  have h := Ring.map_choose (evalRingHom (z : K)) (X : K[X]) n
  simpa only [coe_evalRingHom, eval_X, TauCeti.Ring.choose_intCast] using h

/-- Every binomial polynomial `Ring.choose (X : K[X]) n` belongs to `intValued ℤ K`. -/
theorem ringChoose_X_mem_intValued_int (n : ℕ) : Ring.choose (X : K[X]) n ∈ intValued ℤ K :=
  fun z ↦ ⟨Ring.choose z n, by simpa only [eq_intCast] using (eval_intCast_ringChoose_X K n z).symm⟩

end BinomialPoly

section RatAlgebra

attribute [local instance] TauCeti.moduleNNRat
attribute [local instance] BinomialRing.toHasUniqueDiv

variable (K : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K]

/-- In the binomial polynomial `K`-basis `TauCeti.binomialPolynomialBasis K` of `K[X]`, the `n`-th
coordinate of any `f : K[X]` is `((stepFwdDiff K 1)^[n] f).eval 0`. -/
@[simp] theorem binomialPolynomialBasis_repr_apply (f : K[X]) (n : ℕ) :
    (TauCeti.binomialPolynomialBasis K).repr f n = ((stepFwdDiff K 1)^[n] f).eval 0 := by
  classical
  let L : K[X] →ₗ[K] K := (Polynomial.leval (0 : K)).comp ((stepFwdDiff K 1) ^ n)
  have hL : ∀ p : K[X], L p = ((stepFwdDiff K 1)^[n] p).eval 0 := fun p ↦ by
    simp [L, pow_apply_eq_iterate]
  rw [← hL]
  conv_rhs => rw [← (TauCeti.binomialPolynomialBasis K).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  simp only [map_smul, TauCeti.binomialPolynomialBasis_apply]
  simp [hL]

/-- Iterated unit forward differences of `f : K[X]` vanish at `0` in orders strictly exceeding
`f.natDegree`. -/
theorem eval_zero_iterate_stepFwdDiff_one_eq_zero_of_natDegree_lt {f : K[X]} {n : ℕ}
    (hn : f.natDegree < n) :
    ((stepFwdDiff K 1)^[n] f).eval 0 = 0 := by
  rw [← binomialPolynomialBasis_repr_apply]
  have hfdeg : f ∈ degreeLE K f.natDegree := mem_degreeLE.mpr degree_le_natDegree
  rw [← TauCeti.span_binomialPolynomialBasis_image_Iic_eq_degreeLE K f.natDegree,
    (TauCeti.binomialPolynomialBasis K).mem_span_image] at hfdeg
  by_contra hne
  have hmem : n ∈ Set.Iic f.natDegree := hfdeg (Finsupp.mem_support_iff.mpr hne)
  exact not_le_of_gt hn hmem

/-- **Newton–Gregory binomial expansion**: every polynomial `f : K[X]` over a nontrivial
commutative `ℚ`-algebra `K` expands as
`∑ n ∈ range (f.natDegree + 1), (((stepFwdDiff K 1)^[n] f).eval 0) • Ring.choose X n`. -/
theorem eq_sum_range_natDegree_ringChoose_X (f : K[X]) : f = ∑ n ∈ range (f.natDegree + 1),
      (((stepFwdDiff K 1)^[n] f).eval 0) • Ring.choose (X : K[X]) n := by
  classical
  conv_lhs => rw [← (TauCeti.binomialPolynomialBasis K).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
    (s := range (f.natDegree + 1))]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [binomialPolynomialBasis_repr_apply, TauCeti.binomialPolynomialBasis_apply]
  · intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hlt
    exact Finsupp.mem_support_iff.mp hn (by
      rw [binomialPolynomialBasis_repr_apply]
      exact eval_zero_iterate_stepFwdDiff_one_eq_zero_of_natDegree_lt K hlt)
  · intro n _
    exact zero_smul K _

/-- **Five-way Pólya–Ostrowski characterization**: for any polynomial `f : K[X]` over a nontrivial
commutative `ℚ`-algebra `K`, membership in `intValued ℤ K`, integer values on `0, …, f.natDegree`,
integer iterated forward differences at `0`, membership in the additive binomial span
`TauCeti.ringChooseSpan X`, and membership in the `ℤ`-subalgebra generated by `{Ring.choose X n}`
are all equivalent. -/
theorem mem_intValued_int_tfae (f : K[X]) : List.TFAE
      [f ∈ intValued ℤ K,
       ∀ m : ℕ, m ≤ f.natDegree → f.eval (m : K) ∈ Set.range (algebraMap ℤ K),
       ∀ n : ℕ, ((stepFwdDiff K 1)^[n] f).eval 0 ∈ Set.range (algebraMap ℤ K),
       f ∈ TauCeti.ringChooseSpan (X : K[X]),
       f ∈ Algebra.adjoin ℤ (Set.range (Ring.choose (X : K[X])))] := by
  tfae_have 1 → 2
  | hf, m, _ => by simpa only [eq_intCast, Int.cast_natCast] using hf (m : ℤ)
  tfae_have 2 → 3
  | hm, n => by
    by_cases hn : n ≤ f.natDegree
    · rw [eval_zero_iterate_stepFwdDiff_one]
      change _ ∈ ((algebraMap ℤ K).range : Set K)
      refine Subring.sum_mem _ fun j hj ↦ ?_
      have hjle : j ≤ f.natDegree := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hn
      exact Subring.zsmul_mem _ (hm j hjle) _
    · rw [eval_zero_iterate_stepFwdDiff_one_eq_zero_of_natDegree_lt K (lt_of_not_ge hn)]
      exact ⟨0, map_zero _⟩
  tfae_have 3 → 4
  | hdiff => by
    rw [eq_sum_range_natDegree_ringChoose_X K f]
    refine AddSubgroup.sum_mem _ fun n _ ↦ ?_
    obtain ⟨z, hz⟩ := hdiff n
    rw [← hz, eq_intCast, Int.cast_smul_eq_zsmul]
    exact AddSubgroup.zsmul_mem _ (TauCeti.ringChoose_mem_ringChooseSpan _ n) z
  tfae_have 4 → 5
  | hspan => by
    have hle : TauCeti.ringChooseSpan (X : K[X]) ≤
        (Algebra.adjoin ℤ (Set.range (Ring.choose (X : K[X])))).toSubmodule.toAddSubgroup := by
      rw [TauCeti.ringChooseSpan_le_iff]
      intro n
      exact Algebra.subset_adjoin ⟨n, rfl⟩
    exact hle hspan
  tfae_have 5 → 1
  | hadj => by
    have hle : Algebra.adjoin ℤ (Set.range (Ring.choose (X : K[X]))) ≤ intValued ℤ K := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨n, rfl⟩
      exact ringChoose_X_mem_intValued_int K n
    exact hle hadj
  tfae_finish

/-- Membership in `intValued ℤ K` is equivalent to membership in `TauCeti.ringChooseSpan X`. -/
theorem mem_intValued_int_iff_mem_ringChooseSpan (f : K[X]) :
    f ∈ intValued ℤ K ↔ f ∈ TauCeti.ringChooseSpan (X : K[X]) :=
  (mem_intValued_int_tfae K f).out 1 4

/-- Over a nontrivial commutative `ℚ`-algebra `K`, `intValued ℤ K` coincides as a `ℤ`-subalgebra
of `K[X]` with the subalgebra generated by `{Ring.choose X n | n : ℕ}`. -/
theorem intValued_int_eq_adjoin :
    intValued ℤ K = Algebra.adjoin ℤ (Set.range (Ring.choose (X : K[X]))) := by
  ext f; exact (mem_intValued_int_tfae K f).out 1 5

/-- As a `ℤ`-submodule of `K[X]`, `intValued ℤ K` equals the integral binomial span
`(TauCeti.ringChooseSpan X).toIntSubmodule`. -/
theorem toSubmodule_intValued_int : Subalgebra.toSubmodule (intValued ℤ K) =
      (TauCeti.ringChooseSpan (X : K[X])).toIntSubmodule := by
  ext f; exact mem_intValued_int_iff_mem_ringChooseSpan K f

/-- **Pólya's binomial `ℤ`-basis**: the binomial polynomials `n ↦ Ring.choose X n` form a free
`ℤ`-module basis of `intValued ℤ K`. -/
noncomputable def intValuedIntBasis : Module.Basis ℕ ℤ (intValued ℤ K) :=
  (TauCeti.ringChooseSpanBasisX K).map
    (LinearEquiv.ofEq _ _ (toSubmodule_intValued_int K).symm)

/-- The `n`-th vector of `intValuedIntBasis K` has underlying polynomial `Ring.choose X n`. -/
@[simp] theorem coe_intValuedIntBasis_apply (n : ℕ) :
    (intValuedIntBasis K n : K[X]) = Ring.choose X n :=
  TauCeti.coe_ringChooseSpanBasisX_apply K n

/-- The `n`-th coordinate of `f : intValued ℤ K` in `intValuedIntBasis K` casts to
`((stepFwdDiff K 1)^[n] (f : K[X])).eval 0`. -/
@[simp] theorem intCast_intValuedIntBasis_repr_apply (f : intValued ℤ K) (n : ℕ) :
    ((intValuedIntBasis K).repr f n : K) = ((stepFwdDiff K 1)^[n] (f : K[X])).eval 0 := by
  rw [← binomialPolynomialBasis_repr_apply]
  conv_rhs =>
    rw [show (f : K[X]) = ((intValuedIntBasis K).repr f).sum
      (fun j z ↦ z • Ring.choose (X : K[X]) j) by
      have h := (intValuedIntBasis K).linearCombination_repr f
      have hval := congrArg (Subtype.val : intValued ℤ K → K[X]) h
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hval.symm]
  exact (TauCeti.binomialPolynomialBasis_repr_sum_zsmul K ((intValuedIntBasis K).repr f) n).symm

/-- `intValued ℤ K` is a free `ℤ`-module over any nontrivial commutative `ℚ`-algebra `K`. -/
instance instModuleFreeIntValuedInt : Module.Free ℤ (intValued ℤ K) :=
  Module.Free.of_basis (intValuedIntBasis K)

/-- Membership in `TauCeti.ringChooseDegreeLE K d` is equivalent to belonging to `intValued ℤ K`
with polynomial degree at most `d`. -/
theorem mem_ringChooseDegreeLE_iff_mem_intValued (p : K[X]) (d : ℕ) :
    p ∈ TauCeti.ringChooseDegreeLE K d ↔ p ∈ intValued ℤ K ∧ p.degree ≤ d := by
  rw [TauCeti.mem_ringChooseDegreeLE_iff, mem_intValued_int_iff_mem_ringChooseSpan]

/-- Pushing `intValuedDegreeLE K d` forward into `K[X]` recovers the integral binomial filtration
stage `TauCeti.ringChooseDegreeLE K d`. -/
theorem map_subtype_intValuedDegreeLE (d : ℕ) :
    (intValuedDegreeLE K d).map (Subalgebra.toSubmodule (intValued ℤ K)).subtype =
      TauCeti.ringChooseDegreeLE K d := by
  ext p
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (mem_ringChooseDegreeLE_iff_mem_intValued K (f : K[X]) d).mpr ⟨f.property, hf⟩
  · intro hp
    obtain ⟨hmem, hdeg⟩ := (mem_ringChooseDegreeLE_iff_mem_intValued K p d).mp hp
    exact ⟨⟨p, hmem⟩, hdeg, rfl⟩

/-- The bounded-degree stage `intValuedDegreeLE K d` is the `ℤ`-submodule spanned by the first
`d + 1` binomial basis elements `intValuedIntBasis K '' Set.Iic d`. -/
theorem intValuedDegreeLE_eq_span_Iic (d : ℕ) :
    intValuedDegreeLE K d = Submodule.span ℤ (intValuedIntBasis K '' Set.Iic d) := by
  apply Submodule.map_injective_of_injective
    (Subalgebra.toSubmodule (intValued ℤ K)).subtype_injective
  rw [map_subtype_intValuedDegreeLE, TauCeti.ringChooseDegreeLE_def, Submodule.map_span,
    Set.image_image]
  congr 1
  ext p
  simp only [Set.mem_image, Submodule.subtype_apply, coe_intValuedIntBasis_apply]

/-- Canonical `ℤ`-linear equivalence between `intValuedDegreeLE K d` and
`TauCeti.ringChooseDegreeLE K d`. -/
noncomputable def intValuedDegreeLEEquiv (d : ℕ) :
    intValuedDegreeLE K d ≃ₗ[ℤ] TauCeti.ringChooseDegreeLE K d where
  toFun f := ⟨(f.val : K[X]),
    (mem_ringChooseDegreeLE_iff_mem_intValued K (f.val : K[X]) d).mpr ⟨f.val.property, f.property⟩⟩
  invFun g := ⟨⟨(g : K[X]),
      ((mem_ringChooseDegreeLE_iff_mem_intValued K (g : K[X]) d).mp g.property).1⟩,
    ((mem_ringChooseDegreeLE_iff_mem_intValued K (g : K[X]) d).mp g.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying polynomial coercion for `intValuedDegreeLEEquiv K d`. -/
@[simp] theorem coe_intValuedDegreeLEEquiv_apply (d : ℕ) (f : intValuedDegreeLE K d) :
    ((intValuedDegreeLEEquiv K d f : TauCeti.ringChooseDegreeLE K d) : K[X]) = (f.val : K[X]) := rfl

/-- Underlying polynomial coercion for `(intValuedDegreeLEEquiv K d).symm`. -/
@[simp] theorem coe_intValuedDegreeLEEquiv_symm_apply (d : ℕ) (g : TauCeti.ringChooseDegreeLE K d) :
    (((intValuedDegreeLEEquiv K d).symm g : intValuedDegreeLE K d).val : K[X]) = (g : K[X]) := rfl

/-- Free `ℤ`-module basis of `intValuedDegreeLE K d` indexed by `Fin (d + 1)`, sending `i` to
`Ring.choose X i.val`. -/
noncomputable def intValuedDegreeLEBasis (d : ℕ) :
    Module.Basis (Fin (d + 1)) ℤ (intValuedDegreeLE K d) :=
  (TauCeti.ringChooseDegreeLEBasis K d).map (intValuedDegreeLEEquiv K d).symm

/-- The `i`-th vector of `intValuedDegreeLEBasis K d` has underlying polynomial
`Ring.choose X i.val`. -/
@[simp] theorem coe_intValuedDegreeLEBasis_apply (d : ℕ) (i : Fin (d + 1)) :
    (((intValuedDegreeLEBasis K d i : intValuedDegreeLE K d) : intValued ℤ K) : K[X]) =
      Ring.choose X i.val := TauCeti.coe_ringChooseDegreeLEBasis_apply K d i

/-- Every bounded-degree stage `intValuedDegreeLE K d` is a finite `ℤ`-module. -/
instance instModuleFiniteIntValuedDegreeLE (d : ℕ) :
    Module.Finite ℤ (intValuedDegreeLE K d) := Module.Finite.of_basis (intValuedDegreeLEBasis K d)

/-- Every bounded-degree stage `intValuedDegreeLE K d` is a free `ℤ`-module. -/
instance instModuleFreeIntValuedDegreeLE (d : ℕ) :
    Module.Free ℤ (intValuedDegreeLE K d) := Module.Free.of_basis (intValuedDegreeLEBasis K d)

/-- The bounded-degree stage `intValuedDegreeLE K d` is a free `ℤ`-module of rank `d + 1`. -/
@[simp] theorem finrank_intValuedDegreeLE (d : ℕ) :
    Module.finrank ℤ (intValuedDegreeLE K d) = d + 1 :=
  (intValuedDegreeLEEquiv K d).finrank_eq.trans (TauCeti.finrank_ringChooseDegreeLE K d)

end RatAlgebra

/-! ### Skolem–Cahen–Chabert ring-theoretic structure of `Int(ℤ)` -/

section IntStructure

/-- Negative membership witness: the constant polynomial `C (2⁻¹ : ℚ)` does not belong to
`intValued ℤ ℚ`. -/
theorem C_inv_two_notMem_intValued : C (2⁻¹ : ℚ) ∉ intValued ℤ ℚ := fun h ↦ by
  obtain ⟨z, hz⟩ := h 0
  rw [eval_C, eq_intCast] at hz
  have hzInt : 2 * z = 1 := by exact_mod_cast (show 2 * (z : ℚ) = 1 by rw [hz]; norm_num)
  omega

/-- The quadratic binomial polynomial `Ring.choose (X : ℚ[X]) 2` belongs to `intValued ℤ ℚ`. -/
theorem ringChoose_X_two_mem_intValued : Ring.choose (X : ℚ[X]) 2 ∈ intValued ℤ ℚ :=
  ringChoose_X_mem_intValued_int ℚ 2

private lemma two_mul_ringChoose_X_two :
    2 * Ring.choose (X : ℚ[X]) 2 = X * (X - 1) := by
  have h := TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℚ 2
  rw [show (TauCeti.moduleNNRat : Module NNRat ℚ[X]) = inferInstanceAs (Module NNRat ℚ[X]) from
    Subsingleton.elim _ _] at h
  simpa [descPochhammer_succ_right, smul_eq_C_mul, map_ofNat] using h

/-- Strict containment over `ℤ[X]`: `Ring.choose (X : ℚ[X]) 2` does not lie in the image of `ℤ[X]`
under coefficientwise casting into `ℚ[X]`. -/
theorem ringChoose_X_two_notMem_range_map_intCast :
    Ring.choose (X : ℚ[X]) 2 ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  rintro ⟨p, hp⟩
  have hcoeff := congrArg (fun q : ℚ[X] ↦ (2 * q).coeff 2) hp
  rw [two_mul_ringChoose_X_two] at hcoeff
  have hmul : (2 * p.map (Int.castRingHom ℚ)).coeff 2 = 2 * (p.coeff 2 : ℚ) := by
    rw [← map_ofNat C 2, coeff_C_mul, coeff_map, eq_intCast]
  have hrhs : (X * (X - 1) : ℚ[X]).coeff 2 = 1 := by
    rw [mul_sub, mul_one, ← sq, coeff_sub, coeff_X_pow_self, coeff_X_of_ne_one (by decide),
      sub_zero]
  rw [hmul, hrhs] at hcoeff
  have hInt : 2 * p.coeff 2 = 1 := by exact_mod_cast hcoeff
  omega

private noncomputable def evalIntAt (r : ℤ) : intValued ℤ ℚ →+* ℤ :=
  (intValuedEvalAlgHom Int.cast_injective r).toRingHom

private lemma ratCast_evalIntAt (r : ℤ) (f : intValued ℤ ℚ) :
    ((evalIntAt r f : ℤ) : ℚ) = (f : ℚ[X]).eval (r : ℚ) := by
  change ((intValuedEvalAlgHom Int.cast_injective r f : ℤ) : ℚ) = (f : ℚ[X]).eval (r : ℚ)
  simpa only [eq_intCast] using algebraMap_intValuedEvalAlgHom Int.cast_injective r f

/-- The constant element `2` is not a unit in `intValued ℤ ℚ`. -/
theorem not_isUnit_two_intValued : ¬ IsUnit (2 : intValued ℤ ℚ) := fun hu ↦ by
  have huZ : IsUnit (evalIntAt 0 2) := hu.map (evalIntAt 0)
  rw [map_ofNat] at huZ
  rcases Int.isUnit_iff.mp huZ with h | h <;> omega

/-- The constant element `2` is irreducible in `intValued ℤ ℚ`. -/
theorem irreducible_two_intValued : Irreducible (2 : intValued ℤ ℚ) := by
  refine ⟨not_isUnit_two_intValued, fun f g hfg ↦ ?_⟩
  have hQ : (2 : ℚ[X]) = (f : ℚ[X]) * (g : ℚ[X]) := congrArg Subtype.val hfg
  have hf0 : (f : ℚ[X]) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hQ; exact two_ne_zero hQ
  have hg0 : (g : ℚ[X]) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hQ; exact two_ne_zero hQ
  have hdeg : (f : ℚ[X]).natDegree + (g : ℚ[X]).natDegree = 0 := by
    rw [← natDegree_mul hf0 hg0, ← hQ, natDegree_ofNat]
  have hfdeg : (f : ℚ[X]).natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hgdeg : (g : ℚ[X]).natDegree = 0 := Nat.eq_zero_of_add_eq_zero_left hdeg
  let a : ℤ := evalIntAt 0 f
  let b : ℤ := evalIntAt 0 g
  have hfC : (f : ℚ[X]) = C (a : ℚ) := by
    rw [ratCast_evalIntAt, Int.cast_zero, ← coeff_zero_eq_eval_zero]
    exact eq_C_of_natDegree_eq_zero hfdeg
  have hgC : (g : ℚ[X]) = C (b : ℚ) := by
    rw [ratCast_evalIntAt, Int.cast_zero, ← coeff_zero_eq_eval_zero]
    exact eq_C_of_natDegree_eq_zero hgdeg
  have hab : a * b = 2 := by simpa only [map_mul, map_ofNat] using (congrArg (evalIntAt 0) hfg).symm
  have habs : a.natAbs * b.natAbs = 2 := by rw [← Int.natAbs_mul, hab]; rfl
  have hunit : a.natAbs = 1 ∨ b.natAbs = 1 := by
    by_contra! hne
    have ha0 : a.natAbs ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at habs; norm_num at habs
    have hb0 : b.natAbs ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at habs; norm_num at habs
    have ha2 : 2 ≤ a.natAbs := by omega
    have hb2 : 2 ≤ b.natAbs := by omega
    nlinarith
  have hneg1 : IsUnit (-1 : intValued ℤ ℚ) := isUnit_iff_exists_inv.mpr ⟨-1, by ring⟩
  rcases hunit with ha1 | hb1
  · left
    rcases Int.natAbs_eq_iff.mp ha1 with ha | ha
    · exact (Subtype.ext (by rw [hfC, ha]; simp) : f = 1) ▸ isUnit_one
    · exact (Subtype.ext (by rw [hfC, ha]; simp) : f = -1) ▸ hneg1
  · right
    rcases Int.natAbs_eq_iff.mp hb1 with hb | hb
    · exact (Subtype.ext (by rw [hgC, hb]; simp) : g = 1) ▸ isUnit_one
    · exact (Subtype.ext (by rw [hgC, hb]; simp) : g = -1) ▸ hneg1

private lemma not_two_dvd_X_intValued :
    ¬ ((2 : intValued ℤ ℚ) ∣ ⟨X, X_mem_intValued⟩) := by
  rintro ⟨h, hh⟩
  have h1 := congrArg (evalIntAt 1) hh
  rw [map_mul, map_ofNat] at h1
  have hx1 : evalIntAt 1 ⟨X, X_mem_intValued⟩ = 1 :=
    Int.cast_injective (α := ℚ) (by rw [ratCast_evalIntAt]; simp)
  rw [hx1] at h1; omega

/-- The constant element `2` is not prime in `intValued ℤ ℚ`. -/
theorem not_prime_two_intValued : ¬ Prime (2 : intValued ℤ ℚ) := by
  intro hp
  let x : intValued ℤ ℚ := ⟨X, X_mem_intValued⟩
  let y : intValued ℤ ℚ := ⟨X - 1, (intValued ℤ ℚ).sub_mem X_mem_intValued (intValued ℤ ℚ).one_mem⟩
  let q : intValued ℤ ℚ := ⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩
  have hdvd : (2 : intValued ℤ ℚ) ∣ x * y :=
    ⟨q, Subtype.ext two_mul_ringChoose_X_two.symm⟩
  rcases hp.dvd_or_dvd hdvd with hx | hy
  · exact not_two_dvd_X_intValued hx
  · obtain ⟨h, hh⟩ := hy
    have h0 := congrArg (evalIntAt 0) hh
    rw [map_mul, map_ofNat] at h0
    have hy0 : evalIntAt 0 y = -1 :=
      Int.cast_injective (α := ℚ) (by rw [ratCast_evalIntAt]; simp [y])
    rw [hy0] at h0; omega

/-- `intValued ℤ ℚ` is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid_intValued : ¬ UniqueFactorizationMonoid (intValued ℤ ℚ) := by
  intro hufd
  exact not_prime_two_intValued
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_two_intValued)

/-- The maximal ideal `m_{2, 0} = {f ∈ Int(ℤ) | 2 ∣ f(0)}` of `intValued ℤ ℚ`, realized as the
kernel of evaluation at `0` followed by reduction modulo `2`. -/
noncomputable def intValuedMaxIdealTwoZero : Ideal (intValued ℤ ℚ) :=
  RingHom.ker ((Int.castRingHom (ZMod 2)).comp (intValuedEvalAlgHom Int.cast_injective 0).toRingHom)

/-- Definitional unfolding of `Polynomial.intValuedMaxIdealTwoZero`. -/
theorem intValuedMaxIdealTwoZero_def : intValuedMaxIdealTwoZero =
      RingHom.ker
        ((Int.castRingHom (ZMod 2)).comp (intValuedEvalAlgHom Int.cast_injective 0).toRingHom) :=
  rfl

/-- Membership in `intValuedMaxIdealTwoZero` holds iff `2` divides `f(0)` in `ℤ`. -/
@[simp, grind =] theorem mem_intValuedMaxIdealTwoZero_iff (f : intValued ℤ ℚ) :
    f ∈ intValuedMaxIdealTwoZero ↔ (2 : ℤ) ∣ intValuedEvalAlgHom Int.cast_injective 0 f := by
  rw [intValuedMaxIdealTwoZero_def, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

/-- The ideal `intValuedMaxIdealTwoZero` is maximal in `intValued ℤ ℚ`. -/
theorem isMaximal_intValuedMaxIdealTwoZero : intValuedMaxIdealTwoZero.IsMaximal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsurj : Function.Surjective
      ((Int.castRingHom (ZMod 2)).comp (intValuedEvalAlgHom Int.cast_injective 0).toRingHom) :=
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod 2))).comp
      (intValuedEvalAlgHom_surjective (S := ℚ) Int.cast_injective (0 : ℤ))
  rw [intValuedMaxIdealTwoZero_def, RingHom.ker_eq_comap_bot]
  exact Ideal.comap_isMaximal_of_surjective _ hsurj (H := Ideal.bot_isMaximal)

/-- The two-generator ideal `Ideal.span {2, X}` is strictly contained in the maximal ideal
`intValuedMaxIdealTwoZero`. -/
theorem span_two_X_lt_intValuedMaxIdealTwoZero :
    Ideal.span {(2 : intValued ℤ ℚ), ⟨X, X_mem_intValued⟩} < intValuedMaxIdealTwoZero := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [Ideal.span_le]
    rintro f (rfl | rfl)
    · rw [SetLike.mem_coe, mem_intValuedMaxIdealTwoZero_iff, map_ofNat]
    · rw [SetLike.mem_coe, mem_intValuedMaxIdealTwoZero_iff]
      have hx0 : intValuedEvalAlgHom (S := ℚ) Int.cast_injective (0 : ℤ) ⟨X, X_mem_intValued⟩ =
          0 := by
        apply Int.cast_injective (α := ℚ)
        simpa only [eq_intCast, eval_X] using
          algebraMap_intValuedEvalAlgHom (S := ℚ) Int.cast_injective (0 : ℤ) ⟨X, X_mem_intValued⟩
      rw [hx0]
      exact dvd_zero (2 : ℤ)
  · intro heq
    let q : intValued ℤ ℚ := ⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩
    have hqmem : q ∈ intValuedMaxIdealTwoZero := by
      rw [mem_intValuedMaxIdealTwoZero_iff]
      have hq0 : intValuedEvalAlgHom Int.cast_injective 0 q = 0 := by
        apply Int.cast_injective (α := ℚ)
        have hev := eval_intCast_ringChoose_X ℚ 2 0
        rw [show ((intValuedEvalAlgHom Int.cast_injective 0 q : ℤ) : ℚ) =
          (q : ℚ[X]).eval ((0 : ℤ) : ℚ) from ratCast_evalIntAt 0 q]
        simpa [q] using hev
      rw [hq0]
      exact dvd_zero (2 : ℤ)
    rw [← heq] at hqmem
    have hdvd2 : ∀ p ∈ Ideal.span {(2 : intValued ℤ ℚ), ⟨X, X_mem_intValued⟩},
        (2 : ℤ) ∣ evalIntAt 2 p := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        · rw [map_ofNat]
        · have hx2 : evalIntAt 2 ⟨X, X_mem_intValued⟩ = 2 :=
            Int.cast_injective (α := ℚ) (by rw [ratCast_evalIntAt]; simp)
          rw [hx2]
      | zero => simp
      | add a b _ _ iha ihb => rw [map_add]; exact dvd_add iha ihb
      | smul a b _ ihb =>
        rw [smul_eq_mul, map_mul]
        exact dvd_mul_of_dvd_right ihb _
    have hq2 : evalIntAt 2 q = 1 := by
      apply Int.cast_injective (α := ℚ)
      rw [ratCast_evalIntAt]
      have hch : Ring.choose (2 : ℤ) 2 = 1 := by
        simpa using Ring.choose_natCast (R := ℤ) 2 2
      simpa [q, hch] using eval_intCast_ringChoose_X ℚ 2 2
    have hbad := hdvd2 q hqmem
    rw [hq2] at hbad
    omega

/-- The finitely generated ideal `Ideal.span {2, X}` in `intValued ℤ ℚ` is not principal. -/
theorem not_isPrincipal_span_two_X_intValued :
    ¬ (Ideal.span {(2 : intValued ℤ ℚ), ⟨X, X_mem_intValued⟩}).IsPrincipal := by
  rintro ⟨g, hg⟩
  rw [Ideal.submodule_span_eq] at hg
  have h2mem : (2 : intValued ℤ ℚ) ∈ Ideal.span {g} := by
    rw [← hg]
    exact Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h2mem
  rcases irreducible_two_intValued.isUnit_or_isUnit hu with hug | huu
  · have htop : Ideal.span {(2 : intValued ℤ ℚ), ⟨X, X_mem_intValued⟩} = ⊤ := by
      rw [hg, Ideal.span_singleton_eq_top.mpr hug]
    exact isMaximal_intValuedMaxIdealTwoZero.ne_top
      (top_unique (htop ▸ span_two_X_lt_intValuedMaxIdealTwoZero.le))
  · obtain ⟨v, hv⟩ := huu.exists_right_inv
    have h2dvdg : (2 : intValued ℤ ℚ) ∣ g := ⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩
    have hxmem : (⟨X, X_mem_intValued⟩ : intValued ℤ ℚ) ∈ Ideal.span {g} := by
      rw [← hg]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact not_two_dvd_X_intValued (h2dvdg.trans (Ideal.mem_span_singleton.mp hxmem))

/-- `intValued ℤ ℚ` is not a Bézout ring. -/
theorem not_isBezout_intValued : ¬ IsBezout intValuedInt := fun hbez ↦
  not_isPrincipal_span_two_X_intValued (IsBezout.iff_span_pair_isPrincipal.mp hbez _ _)

/-- The ideal `I₀ = {f ∈ Int(ℤ) | f(0) = 0}` of integer-valued polynomials vanishing at `0`. -/
noncomputable def intValuedKerEvalZero : Ideal (intValued ℤ ℚ) :=
  RingHom.ker (intValuedEvalAlgHom Int.cast_injective 0).toRingHom

/-- Definitional unfolding of `Polynomial.intValuedKerEvalZero`. -/
theorem intValuedKerEvalZero_def :
    intValuedKerEvalZero = RingHom.ker (intValuedEvalAlgHom Int.cast_injective 0).toRingHom := rfl

/-- Membership in `intValuedKerEvalZero` holds iff `(f : ℚ[X]).eval 0 = 0`. -/
@[simp, grind =] theorem mem_intValuedKerEvalZero_iff (f : intValued ℤ ℚ) :
    f ∈ intValuedKerEvalZero ↔ (f : ℚ[X]).eval 0 = 0 := by
  rw [intValuedKerEvalZero_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← Int.cast_eq_zero (α := ℚ), ← eq_intCast (algebraMap ℤ ℚ),
    algebraMap_intValuedEvalAlgHom, map_zero]

private lemma coeff_one_descPochhammer_succ (m : ℕ) :
    (descPochhammer ℚ (m + 1)).coeff 1 = (-1 : ℚ) ^ m * (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right ℚ (m + 1), mul_coeff_one]
    have h0 : (descPochhammer ℚ (m + 1)).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero, descPochhammer_ne_zero_eval_zero ℚ (Nat.succ_ne_zero m)]
    have hc0 : (X - ((m + 1 : ℕ) : ℚ[X])).coeff 0 = -((m + 1 : ℕ) : ℚ) := by
      rw [coeff_sub, coeff_X_zero, coeff_natCast_ite, Nat.cast_add, Nat.cast_one]
      simp
    rw [h0, zero_mul, zero_add, ih, hc0, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring

private lemma coeff_one_ringChoose_X_succ (m : ℕ) :
    (Ring.choose (X : ℚ[X]) (m + 1)).coeff 1 = (-1 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ) := by
  have h := TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℚ (m + 1)
  rw [show (TauCeti.moduleNNRat : Module NNRat ℚ[X]) = inferInstanceAs (Module NNRat ℚ[X]) from
    Subsingleton.elim _ _] at h
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) h
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_one_descPochhammer_succ,
    Nat.factorial_succ, Nat.cast_mul] at hc
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [eq_div_iff hm1]
  exact mul_right_cancel₀ hm0 (by rw [← hc]; ring)

/-- The evaluation-at-zero kernel `intValuedKerEvalZero` is not a finitely generated ideal of
`intValued ℤ ℚ`. -/
theorem not_fg_intValuedKerEvalZero : ¬ intValuedKerEvalZero.FG := by
  rintro ⟨s, hs⟩
  let M : ℕ := ∏ g ∈ s, ((g : ℚ[X]).coeff 1).den
  have hMdef : M = ∏ g ∈ s, ((g : ℚ[X]).coeff 1).den := rfl
  have hMpos : 1 ≤ M := Finset.one_le_prod fun g _ ↦ Rat.den_pos _
  have hgen : ∀ g ∈ s, (g : ℚ[X]).coeff 0 = 0 ∧
      (M : ℚ) * (g : ℚ[X]).coeff 1 ∈ Set.range (Int.cast : ℤ → ℚ) := by
    intro g hg
    have hgker : g ∈ intValuedKerEvalZero := hs ▸ Ideal.subset_span hg
    have hg0 : (g : ℚ[X]).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]
      exact (mem_intValuedKerEvalZero_iff g).mp hgker
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun x : intValued ℤ ℚ ↦ ((x : ℚ[X]).coeff 1).den) hg
    refine ⟨hg0, k * ((g : ℚ[X]).coeff 1).num, ?_⟩
    have hrat := Rat.mul_den_eq_num ((g : ℚ[X]).coeff 1)
    rw [hMdef, hk, Nat.cast_mul]
    push_cast
    rw [← hrat]
    ring
  have hall : ∀ f ∈ Ideal.span (s : Set (intValued ℤ ℚ)),
      (f : ℚ[X]).coeff 0 = 0 ∧ (M : ℚ) * (f : ℚ[X]).coeff 1 ∈ Set.range (Int.cast : ℤ → ℚ) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact hgen g hg
    | zero => exact ⟨coeff_zero 0, 0, by simp⟩
    | add x y _ _ ihx ihy =>
      refine ⟨by simp [ihx.1, ihy.1], ?_⟩
      let ⟨zx, hzx⟩ := ihx.2; let ⟨zy, hzy⟩ := ihy.2
      exact ⟨zx + zy, by push_cast; rw [hzx, hzy]; simp [mul_add]⟩
    | smul h x _ ihx =>
      rw [smul_eq_mul]
      have hmul0 : ((h * x : intValued ℤ ℚ) : ℚ[X]).coeff 0 = 0 := by
        change ((h : ℚ[X]) * (x : ℚ[X])).coeff 0 = 0
        rw [mul_coeff_zero, ihx.1, mul_zero]
      have hmul1 : ((h * x : intValued ℤ ℚ) : ℚ[X]).coeff 1 =
          ((evalIntAt 0 h : ℤ) : ℚ) * (x : ℚ[X]).coeff 1 := by
        change ((h : ℚ[X]) * (x : ℚ[X])).coeff 1 = _
        rw [mul_coeff_one, ihx.1, mul_zero, add_zero, coeff_zero_eq_eval_zero, ratCast_evalIntAt,
          Int.cast_zero]
      obtain ⟨zx, hzx⟩ := ihx.2
      exact ⟨hmul0, evalIntAt 0 h * zx, by rw [hmul1]; push_cast; rw [hzx]; ring⟩
  let fM : intValued ℤ ℚ :=
    ⟨Ring.choose (X : ℚ[X]) (M + 1), ringChoose_X_mem_intValued_int ℚ (M + 1)⟩
  have hfM : fM ∈ Ideal.span (s : Set (intValued ℤ ℚ)) := by
    rw [hs, mem_intValuedKerEvalZero_iff]
    simpa [fM] using eval_zero_ringChoose_X ℚ (M + 1)
  obtain ⟨z, hz⟩ := (hall fM hfM).2
  rw [show (fM : ℚ[X]).coeff 1 = (-1 : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) from
    coeff_one_ringChoose_X_succ M] at hz
  have hm1 : ((M + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hzmul : (z : ℚ) * ((M + 1 : ℕ) : ℚ) = (M : ℚ) * (-1 : ℚ) ^ M := by
    rw [hz, mul_div_assoc', div_mul_cancel₀ _ hm1]
  have hzInt : z * (M + 1 : ℤ) = (M : ℤ) * (-1 : ℤ) ^ M := by exact_mod_cast hzmul
  have habs := congrArg Int.natAbs hzInt
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs (-1) = 1 from rfl,
    one_pow, mul_one, Int.natAbs_natCast,
    show Int.natAbs (M + 1 : ℤ) = M + 1 by omega] at habs
  rcases hza : z.natAbs with _ | k
  · rw [hza, zero_mul] at habs; omega
  · rw [hza, Nat.add_one_mul] at habs; omega

/-- **Skolem–Cahen–Chabert**: `intValued ℤ ℚ` is not a Noetherian ring. -/
theorem not_isNoetherianRing_intValued : ¬ IsNoetherianRing intValuedInt := fun _ ↦
  not_fg_intValuedKerEvalZero (IsNoetherian.noetherian intValuedKerEvalZero)

end IntStructure

end Polynomial
