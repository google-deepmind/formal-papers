module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multivariate Polynomial Shifts and Borel's Exponential-Polynomial Theorem

This module develops translation automorphisms, shift invariance, and shift-difference
decompositions for multivariate polynomials (`MvPolynomial`), together with Borel's linear
independence theorem for polynomial-exponential sums over $\mathbb{C}$ and its unit-sum splitting
corollaries.

## Main declarations

* `MvPolynomial.shiftAlgEquiv`: translation `R`-algebra automorphism `MvPolynomial ι R ≃ₐ[R]
  MvPolynomial ι R` sending `X i ↦ X i + C (c i)`, preserving `totalDegree` and `pderiv`.
* `MvPolynomial.partialDeriv_eval`: compatibility between `TauCeti.partialDeriv` and `pderiv`.
* `MvPolynomial.mvToLine`: affine-line restriction `MvPolynomial ι R →ₐ[R] Polynomial R`.
* `MvPolynomial.IsShiftInvariant`: $c$-shift-invariance (`shiftAlgEquiv c P = P`), with ring and
  derivation closure, pointwise and line-constancy characterizations, scalar-shift invariance,
  directional-derivative vanishing, linear-form sufficiency, and `Fin 1` / `Fin 2` classifications.
* `MvPolynomial.forall_eval_add_sub_eval_eq_iff`,
  `MvPolynomial.forall_eval_add_sub_eval_eq_iff_eval_zero_eq_zero`,
  `MvPolynomial.shiftAlgEquiv_sub_eq_C_iff`: shift-difference decomposition ($c \ne 0$).
* `Complex.eq_zero_of_sum_polynomial_eval_mul_exp_eq_zero`,
  `Complex.eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero`: univariate and multivariate Borel
  linear independence theorems for polynomial-exponential sums.
* `MvPolynomial.eq_C_of_eval_mul_exp_eq_eval`,
  `MvPolynomial.exists_eq_C_and_exp_smul_eq_of_eval_mul_exp_eq_eval`,
  `MvPolynomial.exists_eq_C_of_eval_mul_exp_add_eq_eval`: polynomial-exponential constancy.
* `Complex.sum_eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero_of_mem_iff`,
  `Complex.sum_filter_exists_eq_C_eval_mul_exp_eq_zero`, `Complex.borel_unit_sum_three_split`,
  `Complex.borel_unit_sum_two_split`: equivalence-class vanishing and unit-sum splitting.
* `Complex.eval_mul_exp_add_neg_exp_one_eq_zero`,
  `Complex.exists_ne_zero_mvPolynomial_eval_mul_exp_add_eq_zero`,
  `MvPolynomial.isShiftInvariant_X_one_sq_add_X_two`,
  `MvPolynomial.not_exists_linear_eval_X_one_sq_add_X_two`,
  `MvPolynomial.not_exists_linear_aeval_X_one_sq_add_X_two`: sharpness witnesses.

## References

* Molla Basir Ahamed, Sanju Mandal, *Characterization of solutions of refined Fermat-type
  functional equations in $ \mathbb{C}^n $*, arXiv:2307.05549 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### Translation automorphisms, partial derivatives, and shift invariance -/

section CommRing

variable {ι R : Type*} [CommRing R]

/-- The translation `R`-algebra automorphism `MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R` sending
each indeterminate `X i` to `X i + C (c i)`, with inverse sending `X i` to `X i - C (c i)`. -/
noncomputable def shiftAlgEquiv (c : ι → R) : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (c i)) (aeval fun i ↦ X i - C (c i))
    (algHom_ext fun i ↦ by simp) (algHom_ext fun i ↦ by simp)

theorem shiftAlgEquiv_def (c : ι → R) :
    shiftAlgEquiv c = AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (c i))
      (aeval fun i ↦ X i - C (c i)) (algHom_ext fun i ↦ by simp)
      (algHom_ext fun i ↦ by simp) := by rfl

theorem shiftAlgEquiv_apply_eq_aeval (c : ι → R) (P : MvPolynomial ι R) :
    shiftAlgEquiv c P = aeval (fun i ↦ X i + C (c i)) P := by rfl

@[simp, grind =] theorem shiftAlgEquiv_X (c : ι → R) (i : ι) :
    shiftAlgEquiv c (X i) = X i + C (c i) := by exact aeval_X _ i

@[simp, grind =] theorem shiftAlgEquiv_C (c : ι → R) (a : R) : shiftAlgEquiv c (C a) = C a := by
  rw [shiftAlgEquiv_apply_eq_aeval, aeval_C]; rfl

@[simp, grind =] theorem shiftAlgEquiv_zero_vec : shiftAlgEquiv (0 : ι → R) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext fun i ↦ by simp)

@[simp, grind =] theorem shiftAlgEquiv_symm (c : ι → R) :
    (shiftAlgEquiv c).symm = shiftAlgEquiv (-c) := by
  apply AlgEquiv.coe_toAlgHom_injective; refine algHom_ext fun i ↦ ?_
  change aeval (fun j ↦ X j - C (c j)) (X i) = shiftAlgEquiv (-c) (X i); simp [sub_eq_add_neg]

/-- Composition of polynomial translation automorphisms adds the translation vectors. -/
theorem shiftAlgEquiv_trans (c₁ c₂ : ι → R) :
    (shiftAlgEquiv c₁).trans (shiftAlgEquiv c₂) = shiftAlgEquiv (c₁ + c₂) :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext fun i ↦ by simp [add_assoc, add_comm (C (c₂ i))])

/-- Sequential application of two polynomial translation automorphisms adds their shift vectors. -/
theorem shiftAlgEquiv_apply_shiftAlgEquiv (c₁ c₂ : ι → R) (P : MvPolynomial ι R) :
    shiftAlgEquiv c₂ (shiftAlgEquiv c₁ P) = shiftAlgEquiv (c₁ + c₂) P := by
  rw [← shiftAlgEquiv_trans]; rfl

/-- Evaluating a translated polynomial `shiftAlgEquiv c P` at `z` evaluates `P` at `z + c`. -/
@[simp, grind =] theorem eval_shiftAlgEquiv (z c : ι → R) (P : MvPolynomial ι R) :
    eval z (shiftAlgEquiv c P) = eval (z + c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma totalDegree_shiftAlgEquiv_le (c : ι → R) (P : MvPolynomial ι R) :
    (shiftAlgEquiv c P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]; refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [shiftAlgEquiv_apply_eq_aeval, aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hX : ∀ i : ι, (X i : MvPolynomial ι R).totalDegree ≤ 1 := fun i ↦ by
    simpa [X] using totalDegree_monomial_le (Finsupp.single i 1) (1 : R)
  calc (C (P.coeff m) * ∏ i ∈ m.support, (X i + C (c i)) ^ m i).totalDegree
      ≤ (C (P.coeff m)).totalDegree +
          (∏ i ∈ m.support, (X i + C (c i)) ^ m i).totalDegree := totalDegree_mul _ _
    _ = (∏ i ∈ m.support, (X i + C (c i)) ^ m i).totalDegree := by rw [totalDegree_C, zero_add]
    _ ≤ ∑ i ∈ m.support, ((X i + C (c i)) ^ m i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ m.support, m i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlin : (X i + C (c i)).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le (hX i) (by simp))
        exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hlin).trans (Nat.mul_one _).le)
    _ ≤ P.totalDegree := le_totalDegree hm

/-- Translation automorphisms preserve total degree over any commutative ring. -/
@[simp, grind =] theorem totalDegree_shiftAlgEquiv (c : ι → R) (P : MvPolynomial ι R) :
    (shiftAlgEquiv c P).totalDegree = P.totalDegree :=
  le_antisymm (totalDegree_shiftAlgEquiv_le c P) (by
    simpa [shiftAlgEquiv_apply_shiftAlgEquiv] using
      totalDegree_shiftAlgEquiv_le (-c) (shiftAlgEquiv c P))

/-- Formal partial differentiation `MvPolynomial.pderiv` commutes with polynomial translation. -/
theorem pderiv_shiftAlgEquiv (c : ι → R) (i : ι) (P : MvPolynomial ι R) :
    pderiv i (shiftAlgEquiv c P) = shiftAlgEquiv c (pderiv i P) := by
  classical induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, shiftAlgEquiv_X, pderiv_mul, pderiv_mul, map_add, map_add, map_mul, map_mul,
      shiftAlgEquiv_X, hp, pderiv_C, add_zero]
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [pderiv_X_of_ne hji]

/-- Restriction of a multivariate polynomial to the affine line `t ↦ z₀ + t • v`, realized as the
`R`-algebra homomorphism `MvPolynomial ι R →ₐ[R] Polynomial R` sending
`X i ↦ C (z₀ i) + C (v i) * X`. -/
noncomputable def mvToLine (z₀ v : ι → R) : MvPolynomial ι R →ₐ[R] Polynomial R :=
  aeval fun i ↦ Polynomial.C (z₀ i) + Polynomial.C (v i) * Polynomial.X

theorem mvToLine_def (z₀ v : ι → R) :
    mvToLine z₀ v = aeval fun i ↦ Polynomial.C (z₀ i) + Polynomial.C (v i) * Polynomial.X := by rfl

@[simp, grind =] theorem mvToLine_X (z₀ v : ι → R) (i : ι) :
    mvToLine z₀ v (X i) = Polynomial.C (z₀ i) + Polynomial.C (v i) * Polynomial.X := by
  exact aeval_X _ i

@[grind =] theorem mvToLine_C (z₀ v : ι → R) (a : R) :
    mvToLine z₀ v (C a) = Polynomial.C a := by rw [mvToLine_def, aeval_C]; rfl

@[simp, grind =] theorem eval_mvToLine (z₀ v : ι → R) (P : MvPolynomial ι R) (t : R) :
    (mvToLine z₀ v P).eval t = eval (z₀ + t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, smul_eq_mul, mul_comm t (v i)]

/-- Algebraic chain rule for the formal derivative of `MvPolynomial.mvToLine z₀ v P`. -/
theorem derivative_mvToLine [Fintype ι] (z₀ v : ι → R) (P : MvPolynomial ι R) :
    (mvToLine z₀ v P).derivative = ∑ i : ι, Polynomial.C (v i) * mvToLine z₀ v (pderiv i P) := by
  classical induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hlin : (Polynomial.C (z₀ j) + Polynomial.C (v j) * Polynomial.X).derivative =
        Polynomial.C (v j) := by simp
    rw [map_mul, mvToLine_X, Polynomial.derivative_mul, hp, hlin]
    simp only [pderiv_mul, map_add, map_mul, mvToLine_X, mul_add, Finset.sum_add_distrib]; congr 1
    · simp only [Finset.sum_mul, mul_assoc]
    · have hsum : ∑ x : ι, Polynomial.C (v x) *
          (mvToLine z₀ v p * mvToLine z₀ v (pderiv x (X j))) =
          Polynomial.C (v j) * (mvToLine z₀ v p * mvToLine z₀ v (pderiv j (X j))) :=
        Finset.sum_eq_single j
          (fun i _ hij ↦ by rw [pderiv_X_of_ne hij.symm, map_zero, mul_zero, mul_zero])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)
      rw [hsum, pderiv_X_self, map_one, mul_one, mul_comm]

/-- A multivariate polynomial `P : MvPolynomial ι R` is `c`-shift-invariant (or `c`-periodic)
along `c : ι → R` if `MvPolynomial.shiftAlgEquiv c P = P`. -/
def IsShiftInvariant (c : ι → R) (P : MvPolynomial ι R) : Prop := shiftAlgEquiv c P = P

theorem isShiftInvariant_def (c : ι → R) (P : MvPolynomial ι R) :
    P.IsShiftInvariant c ↔ shiftAlgEquiv c P = P := by rfl

@[simp, grind =] theorem isShiftInvariant_iff {c : ι → R} {P : MvPolynomial ι R} :
    P.IsShiftInvariant c ↔ shiftAlgEquiv c P = P := by rfl

theorem isShiftInvariant_zero (c : ι → R) : (0 : MvPolynomial ι R).IsShiftInvariant c := by simp

theorem isShiftInvariant_one (c : ι → R) : (1 : MvPolynomial ι R).IsShiftInvariant c := by simp

theorem isShiftInvariant_C (c : ι → R) (a : R) :
    (C a : MvPolynomial ι R).IsShiftInvariant c := by simp

theorem isShiftInvariant_zero_vec (P : MvPolynomial ι R) :
    P.IsShiftInvariant (0 : ι → R) := by simp

theorem IsShiftInvariant.add {c : ι → R} {P Q : MvPolynomial ι R}
    (hP : P.IsShiftInvariant c) (hQ : Q.IsShiftInvariant c) : (P + Q).IsShiftInvariant c := by
  rw [isShiftInvariant_iff, map_add, isShiftInvariant_iff.mp hP, isShiftInvariant_iff.mp hQ]

theorem IsShiftInvariant.neg {c : ι → R} {P : MvPolynomial ι R} (hP : P.IsShiftInvariant c) :
    (-P).IsShiftInvariant c := by rw [isShiftInvariant_iff, map_neg, isShiftInvariant_iff.mp hP]

theorem IsShiftInvariant.sub {c : ι → R} {P Q : MvPolynomial ι R}
    (hP : P.IsShiftInvariant c) (hQ : Q.IsShiftInvariant c) : (P - Q).IsShiftInvariant c := by
  rw [isShiftInvariant_iff, map_sub, isShiftInvariant_iff.mp hP, isShiftInvariant_iff.mp hQ]

theorem IsShiftInvariant.mul {c : ι → R} {P Q : MvPolynomial ι R}
    (hP : P.IsShiftInvariant c) (hQ : Q.IsShiftInvariant c) : (P * Q).IsShiftInvariant c := by
  rw [isShiftInvariant_iff, map_mul, isShiftInvariant_iff.mp hP, isShiftInvariant_iff.mp hQ]

theorem IsShiftInvariant.pow {c : ι → R} {P : MvPolynomial ι R} (hP : P.IsShiftInvariant c)
    (k : ℕ) : (P ^ k).IsShiftInvariant c := by
  rw [isShiftInvariant_iff, map_pow, isShiftInvariant_iff.mp hP]

theorem IsShiftInvariant.smul {c : ι → R} {P : MvPolynomial ι R} (r : R)
    (hP : P.IsShiftInvariant c) : (r • P).IsShiftInvariant c := by
  rw [isShiftInvariant_iff, map_smul, isShiftInvariant_iff.mp hP]

theorem IsShiftInvariant.pderiv {c : ι → R} {P : MvPolynomial ι R} (hP : P.IsShiftInvariant c)
    (i : ι) : (MvPolynomial.pderiv i P).IsShiftInvariant c := by
  rw [isShiftInvariant_iff, ← pderiv_shiftAlgEquiv, isShiftInvariant_iff.mp hP]

theorem isShiftInvariant_neg_vec_iff {c : ι → R} {P : MvPolynomial ι R} :
    P.IsShiftInvariant (-c) ↔ P.IsShiftInvariant c := by
  rw [isShiftInvariant_iff, isShiftInvariant_iff, ← shiftAlgEquiv_symm,
    AlgEquiv.symm_apply_eq, eq_comm]

theorem IsShiftInvariant.aeval {c : ι → R} {Q : MvPolynomial ι R} (hQ : Q.IsShiftInvariant c)
    (H : Polynomial R) : (Polynomial.aeval Q H).IsShiftInvariant c := by
  rw [isShiftInvariant_iff]; induction H using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, shiftAlgEquiv_C, map_pow,
      isShiftInvariant_iff.mp hQ]

/-- **Single-linear-form sufficiency for shift invariance.**
If `d : ι → R` satisfies `∑ i, d i * c i = 0`, then `Polynomial.aeval (∑ i, C (d i) * X i) H` is
`c`-shift-invariant for every `H : Polynomial R`. -/
theorem isShiftInvariant_aeval_sum_C_mul_X [Fintype ι] {c d : ι → R}
    (hd : ∑ i : ι, d i * c i = 0) (H : Polynomial R) :
    (Polynomial.aeval (∑ i : ι, C (d i) * X i) H).IsShiftInvariant c := by
  refine IsShiftInvariant.aeval ?_ H; rw [isShiftInvariant_iff, map_sum]
  calc ∑ i : ι, shiftAlgEquiv c (C (d i) * X i)
      = ∑ i : ι, (C (d i) * X i + C (d i * c i)) := Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul, shiftAlgEquiv_C, shiftAlgEquiv_X, mul_add, ← C_mul]
    _ = (∑ i : ι, C (d i) * X i) + C (∑ i : ι, d i * c i) := by rw [Finset.sum_add_distrib, map_sum]
    _ = ∑ i : ι, C (d i) * X i := by rw [hd, C_0, add_zero]

private lemma eval_polynomial_aeval (z : ι → R) (Q : MvPolynomial ι R) (H : Polynomial R) :
    eval z (Polynomial.aeval Q H) = H.eval (eval z Q) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

end CommRing

section PartialDerivAndDomain

private lemma hasDerivAt_eval_update {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (i : ι)
    (P : MvPolynomial ι ℂ) (s : ℂ) :
    HasDerivAt (fun w ↦ eval (Function.update z i w) P)
      (eval (Function.update z i s) (pderiv i P)) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const s a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    rcases eq_or_ne j i with rfl | hji
    · simpa only [Function.update_self, pderiv_X_self, map_one, mul_one] using
        hp.fun_mul (hasDerivAt_id' s)
    · simpa only [Function.update_of_ne hji, pderiv_X_of_ne hji, map_zero, mul_zero, add_zero]
        using hp.mul_const (z j)

/-- Over $\mathbb{C}$ on any finite index set `ι`, the analytic partial derivative
`TauCeti.partialDeriv i` of polynomial evaluation agrees with evaluating `MvPolynomial.pderiv i`. -/
@[simp] theorem partialDeriv_eval {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    (P : MvPolynomial ι ℂ) :
    TauCeti.partialDeriv i (fun z ↦ eval z P) = fun z ↦ eval z (pderiv i P) := by
  ext z; rw [TauCeti.partialDeriv_eq_deriv_update (differentiable_eval P z) i]
  have h := hasDerivAt_eval_update z i P (z i); rw [Function.update_eq_self] at h; exact h.deriv

/-- Over any infinite integral domain `R` (such as $\mathbb{C}$), `P` is `c`-shift-invariant if
and only if `eval (z + c) P = eval z P` for every `z : ι → R`. -/
theorem isShiftInvariant_iff_forall_eval {ι R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {c : ι → R} {P : MvPolynomial ι R} :
    P.IsShiftInvariant c ↔ ∀ z : ι → R, eval (z + c) P = eval z P :=
  isShiftInvariant_iff.trans (MvPolynomial.funext_iff.trans
    (forall_congr' fun _ ↦ by rw [eval_shiftAlgEquiv]))

/-- **Line-constancy characterization of shift-invariant polynomials.**
Over a characteristic-zero integral domain `R` (such as $\mathbb{C}$), `P` is `c`-shift-invariant
if and only if `P` is constant along every affine line `t ↦ z + t • c`. -/
theorem isShiftInvariant_iff_forall_smul {ι R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {c : ι → R} {P : MvPolynomial ι R} :
    P.IsShiftInvariant c ↔ ∀ (z : ι → R) (t : R), eval (z + t • c) P = eval z P := by
  rw [isShiftInvariant_iff_forall_eval]; refine ⟨fun h z t ↦ ?_, fun h z ↦ by simpa using h z 1⟩
  have hnat : ∀ k : ℕ, eval (z + (k : R) • c) P = eval z P := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← add_assoc, h, ih]
  have hq : mvToLine z c P - Polynomial.C (eval z P) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := R))).mono ?_)
    rintro _ ⟨k, rfl⟩; simp [Polynomial.IsRoot, hnat k]
  simpa using congrArg (Polynomial.eval t) (sub_eq_zero.mp hq)

/-- **Nonzero scalar-multiple shift invariance.**
Over any characteristic-zero field `K` (such as $\mathbb{C}$), `P` is `(m • c)`-shift-invariant for
`m ≠ 0` if and only if `P` is `c`-shift-invariant. -/
theorem isShiftInvariant_smul_iff {ι K : Type*} [Field K] [CharZero K]
    {c : ι → K} {P : MvPolynomial ι K} {m : K} (hm : m ≠ 0) :
    P.IsShiftInvariant (m • c) ↔ P.IsShiftInvariant c := by
  rw [isShiftInvariant_iff_forall_smul, isShiftInvariant_iff_forall_smul]
  refine ⟨fun h z t ↦ ?_, fun h z t ↦ by simpa [smul_smul] using h z (t * m)⟩
  have h' := h z (t * m⁻¹); rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hm, mul_one] at h'

/-- Specialization of `MvPolynomial.isShiftInvariant_smul_iff` to `2 • c`. -/
theorem isShiftInvariant_two_smul_iff {ι K : Type*} [Field K] [CharZero K] {c : ι → K}
    {P : MvPolynomial ι K} : P.IsShiftInvariant ((2 : K) • c) ↔ P.IsShiftInvariant c :=
  isShiftInvariant_smul_iff two_ne_zero

/-- **Directional derivative vanishing for shift-invariant polynomials.**
If `P : MvPolynomial ι R` is `c`-shift-invariant over a characteristic-zero integral domain `R`,
then `∑ i, c i * eval z (pderiv i P) = 0` at every point `z : ι → R`. -/
theorem IsShiftInvariant.sum_mul_eval_pderiv_eq_zero {ι R : Type*} [Fintype ι]
    [CommRing R] [IsDomain R] [CharZero R] {c : ι → R} {P : MvPolynomial ι R}
    (hP : P.IsShiftInvariant c) (z : ι → R) :
    ∑ i : ι, c i * eval z (MvPolynomial.pderiv i P) = 0 := by
  have hline : mvToLine z c P = Polynomial.C (eval z P) :=
    Polynomial.funext fun t ↦ by simpa using isShiftInvariant_iff_forall_smul.mp hP z t
  have hderiv := congrArg (fun q : Polynomial R ↦ Polynomial.aeval (0 : R) q.derivative) hline
  rw [derivative_mvToLine, Polynomial.derivative_C, map_zero, map_sum] at hderiv
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hderiv

/-- Analytic counterpart of `MvPolynomial.IsShiftInvariant.sum_mul_eval_pderiv_eq_zero` phrased in
terms of `TauCeti.partialDeriv` over $\mathbb{C}$. -/
theorem IsShiftInvariant.sum_mul_partialDeriv_eval_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ι → ℂ} {P : MvPolynomial ι ℂ} (hP : P.IsShiftInvariant c) (z : ι → ℂ) :
    ∑ i : ι, c i * TauCeti.partialDeriv i (fun w ↦ eval w P) z = 0 := by
  simpa [partialDeriv_eval] using hP.sum_mul_eval_pderiv_eq_zero z

/-- **Dimension-1 characterization of shift-invariant polynomials.**
For a nonzero vector `c : Fin 1 → K` over a characteristic-zero field `K`, a polynomial
`P : MvPolynomial (Fin 1) K` is `c`-shift-invariant if and only if `P` is constant. -/
theorem isShiftInvariant_fin_one_iff {K : Type*} [Field K] [CharZero K] {c : Fin 1 → K}
    (hc : c ≠ 0) {P : MvPolynomial (Fin 1) K} : P.IsShiftInvariant c ↔ ∃ a : K, P = C a := by
  refine ⟨fun hP ↦ ⟨eval 0 P, MvPolynomial.funext fun z ↦ ?_⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ isShiftInvariant_C c a⟩
  have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (_root_.funext fun i ↦ by fin_cases i; exact h0)
  have hz : z = 0 + (z 0 / c 0) • c :=
    _root_.funext fun i ↦ by fin_cases i; simp [div_mul_cancel₀ _ hc0]
  rw [hz, isShiftInvariant_iff_forall_smul.mp hP 0 (z 0 / c 0), eval_C]

/-- **Dimension-2 characterization of shift-invariant polynomials.**
For a nonzero vector `c : Fin 2 → K` over a characteristic-zero field `K`, a polynomial
`P : MvPolynomial (Fin 2) K` is `c`-shift-invariant if and only if
`P = Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) H` for some `H : Polynomial K`. -/
theorem isShiftInvariant_fin_two_iff {K : Type*} [Field K] [CharZero K] {c : Fin 2 → K}
    (hc : c ≠ 0) {P : MvPolynomial (Fin 2) K} : P.IsShiftInvariant c ↔
      ∃ H : Polynomial K, P = Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) H := by
  let L : MvPolynomial (Fin 2) K := C (c 1) * X 0 - C (c 0) * X 1
  have hL : L.IsShiftInvariant c := by
    rw [isShiftInvariant_iff]; simp only [L, map_sub, map_mul, shiftAlgEquiv_C, shiftAlgEquiv_X]
    ring
  refine ⟨fun hP ↦ ?_, fun ⟨H, hH⟩ ↦ hH ▸ hL.aeval H⟩; by_cases hc0 : c 0 ≠ 0
  · refine ⟨mvToLine 0 ![0, -(c 0)⁻¹] P, MvPolynomial.funext fun z ↦ ?_⟩
    have hvec : z + (-(z 0 / c 0)) • c = 0 + (c 1 * z 0 - c 0 * z 1) • ![0, -(c 0)⁻¹] := by
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    rw [eval_polynomial_aeval, (by simp [L] : eval z L = c 1 * z 0 - c 0 * z 1), eval_mvToLine,
      ← hvec, isShiftInvariant_iff_forall_smul.mp hP z (-(z 0 / c 0))]
  · push Not at hc0
    have hc1 : c 1 ≠ 0 := fun h1 ↦ hc (_root_.funext fun i ↦ by fin_cases i; exacts [hc0, h1])
    refine ⟨mvToLine 0 ![(c 1)⁻¹, 0] P, MvPolynomial.funext fun z ↦ ?_⟩
    have hvec : z + (-(z 1 / c 1)) • c = 0 + (c 1 * z 0 - c 0 * z 1) • ![(c 1)⁻¹, 0] := by
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    rw [eval_polynomial_aeval, (by simp [L] : eval z L = c 1 * z 0 - c 0 * z 1), eval_mvToLine,
      ← hvec, isShiftInvariant_iff_forall_smul.mp hP z (-(z 1 / c 1))]

/-- Pointwise evaluation form of `MvPolynomial.isShiftInvariant_fin_two_iff`. -/
theorem isShiftInvariant_fin_two_iff_exists_eval {K : Type*} [Field K] [CharZero K]
    {c : Fin 2 → K} (hc : c ≠ 0) {P : MvPolynomial (Fin 2) K} : P.IsShiftInvariant c ↔
      ∃ H : Polynomial K, ∀ z : Fin 2 → K, eval z P = H.eval (c 1 * z 0 - c 0 * z 1) :=
  (isShiftInvariant_fin_two_iff hc).trans (exists_congr fun _ ↦
    MvPolynomial.funext_iff.trans (forall_congr' fun _ ↦ by simp [eval_polynomial_aeval]))

/-- **Shift-difference decomposition for multivariate polynomials.**
For a nonzero shift vector `c : ι → K` over a characteristic-zero field `K` on a finite index set
`ι`, a polynomial `P : MvPolynomial ι K` satisfies `P(z + c) - P(z) = η` for all `z : ι → K` if
and only if `P` decomposes as `∑ i, C (α i) * X i + H` for `α` with `∑ i, α i * c i = η` and a
`c`-shift-invariant polynomial `H`. -/
theorem forall_eval_add_sub_eval_eq_iff {ι K : Type*} [Fintype ι] [Field K] [CharZero K]
    {c : ι → K} (hc : c ≠ 0) {P : MvPolynomial ι K} {η : K} :
    (∀ z : ι → K, eval (z + c) P - eval z P = η) ↔ ∃ (α : ι → K) (H : MvPolynomial ι K),
        H.IsShiftInvariant c ∧ ∑ i : ι, α i * c i = η ∧ P = ∑ i : ι, C (α i) * X i + H := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨i₀, hci₀⟩ := Function.ne_iff.mp hc
    let α : ι → K := Pi.single i₀ (η / c i₀)
    have hα : ∑ i : ι, α i * c i = η := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [α, Pi.single_eq_of_ne hi])
        (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]; simp [α, div_mul_cancel₀ _ hci₀]
    let L : MvPolynomial ι K := ∑ i : ι, C (α i) * X i
    refine ⟨α, P - L, isShiftInvariant_iff_forall_eval.mpr fun z ↦ ?_, hα,
      (add_sub_cancel L P).symm⟩
    have hL : eval (z + c) L - eval z L = η := by
      simp only [L, map_sum, map_mul, eval_C, eval_X, Pi.add_apply, mul_add,
        Finset.sum_add_distrib, add_sub_cancel_left, hα]
    rw [map_sub, map_sub, sub_eq_iff_eq_add]; linear_combination h z - hL
  · rintro ⟨α, H, hH, hα, rfl⟩ z
    have hHz : eval (z + c) H = eval z H := isShiftInvariant_iff_forall_eval.mp hH z
    simp only [map_add, map_sum, map_mul, eval_C, eval_X, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, hHz, hα]; ring

/-- Algebraic form of `MvPolynomial.forall_eval_add_sub_eval_eq_iff` in terms of
`MvPolynomial.shiftAlgEquiv`. -/
theorem shiftAlgEquiv_sub_eq_C_iff {ι K : Type*} [Fintype ι] [Field K] [CharZero K]
    {c : ι → K} (hc : c ≠ 0) {P : MvPolynomial ι K} {η : K} : shiftAlgEquiv c P - P = C η ↔
      ∃ (α : ι → K) (H : MvPolynomial ι K),
        H.IsShiftInvariant c ∧ ∑ i : ι, α i * c i = η ∧ P = ∑ i : ι, C (α i) * X i + H :=
  (MvPolynomial.funext_iff.trans (forall_congr' fun _ ↦ by simp)).trans
    (forall_eval_add_sub_eval_eq_iff hc)

/-- Normalized shift-difference decomposition splitting the `c`-shift-invariant part into a
`c`-shift-invariant polynomial `H₀` vanishing at `0` plus a scalar constant `C B`. -/
theorem forall_eval_add_sub_eval_eq_iff_eval_zero_eq_zero {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] {c : ι → K} (hc : c ≠ 0) {P : MvPolynomial ι K} {η : K} :
    (∀ z : ι → K, eval (z + c) P - eval z P = η) ↔ ∃ (α : ι → K) (H₀ : MvPolynomial ι K) (B : K),
      H₀.IsShiftInvariant c ∧ eval 0 H₀ = 0 ∧ ∑ i : ι, α i * c i = η ∧
        P = ∑ i : ι, C (α i) * X i + H₀ + C B :=
  (forall_eval_add_sub_eval_eq_iff hc).trans
    ⟨fun ⟨α, H, hH, hα, hP⟩ ↦ ⟨α, H - C (eval 0 H), eval 0 H,
        hH.sub (isShiftInvariant_C c _), by simp, hα, by rw [hP]; abel⟩,
      fun ⟨α, H₀, B, hH₀, _, hα, hP⟩ ↦
        ⟨α, H₀ + C B, hH₀.add (isShiftInvariant_C c B), hα, by rw [hP]; abel⟩⟩

/-- On $\mathbb{C}^3$ with nonzero shift vector `c = ![1, 0, 0]`, the polynomial `X 1 ^ 2 + X 2`
is `c`-shift-invariant. -/
theorem isShiftInvariant_X_one_sq_add_X_two : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 ∧
      ((X 1 : MvPolynomial (Fin 3) ℂ) ^ 2 + X 2).IsShiftInvariant ![1, 0, 0] :=
  ⟨fun h0 ↦ by have h1 := congrFun h0 0; simp at h1, by rw [isShiftInvariant_iff]; simp⟩

/-- **Failure of single-linear-form representation for shift-invariant polynomials in
$\mathbb{C}^3$.**
Although `P = X 1 ^ 2 + X 2` is shift-invariant along `![1, 0, 0]`, there exist no `d : Fin 3 → ℂ`
and `H : Polynomial ℂ` such that `eval z P = H.eval (∑ i, d i * z i)` for all `z : Fin 3 → ℂ`. -/
theorem not_exists_linear_eval_X_one_sq_add_X_two : ¬ ∃ (d : Fin 3 → ℂ) (H : Polynomial ℂ),
    ∀ z : Fin 3 → ℂ,
      eval z ((X 1 : MvPolynomial (Fin 3) ℂ) ^ 2 + X 2) = H.eval (∑ i : Fin 3, d i * z i) := by
  rintro ⟨d, H, h⟩
  have h000 : H.eval 0 = 0 := by simpa [Fin.sum_univ_three] using (h ![0, 0, 0]).symm
  have hd1 : d 1 ≠ 0 := fun hd1_0 ↦ by
    have h1 := h ![0, 1, 0]; simp [Fin.sum_univ_three, hd1_0, h000] at h1
  have hd2 : d 2 ≠ 0 := fun hd2_0 ↦ by
    have h2 := h ![0, 0, 1]; simp [Fin.sum_univ_three, hd2_0, h000] at h2
  let r : ℂ := d 1 / d 2
  have hker := h ![0, 2 * r, -2 * r ^ 2]
  simp only [map_add, map_pow, eval_X, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    mul_zero, zero_add] at hker
  rw [show d 1 * (2 * r) + d 2 * (-2 * r ^ 2) = 0 by dsimp only [r]; field_simp; ring, h000] at hker
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero hd1 hd2)) (by linear_combination hker)

/-- Algebraic corollary of `MvPolynomial.not_exists_linear_eval_X_one_sq_add_X_two` phrased via
`Polynomial.aeval`. -/
theorem not_exists_linear_aeval_X_one_sq_add_X_two : ¬ ∃ (d : Fin 3 → ℂ) (H : Polynomial ℂ),
    ((X 1 : MvPolynomial (Fin 3) ℂ) ^ 2 + X 2) = Polynomial.aeval (∑ i : Fin 3, C (d i) * X i) H :=
  fun ⟨d, H, hP⟩ ↦ not_exists_linear_eval_X_one_sq_add_X_two
    ⟨d, H, fun z ↦ by rw [hP, eval_polynomial_aeval]; simp⟩

end PartialDerivAndDomain

end MvPolynomial

namespace Complex

/-! ### Borel's linear independence theorem for polynomial-exponential sums -/

private noncomputable def expDerivOp (B A : Polynomial ℂ) : Polynomial ℂ :=
  A.derivative + A * B.derivative

private lemma expDerivOp_ne_zero {A B : Polynomial ℂ} (hA : A ≠ 0)
    (hB : ∀ c : ℂ, B ≠ Polynomial.C c) : expDerivOp B A ≠ 0 := by
  have hB' : B.derivative ≠ 0 := fun h0 ↦
    hB (B.coeff 0) (Polynomial.eq_C_of_derivative_eq_zero h0)
  by_cases hA0 : A.natDegree = 0
  · rw [expDerivOp, Polynomial.derivative_eq_zero.mpr hA0, zero_add]; exact mul_ne_zero hA hB'
  · intro heq
    have hlt : A.derivative.natDegree < (A * B.derivative).natDegree :=
      lt_of_lt_of_le (Polynomial.natDegree_derivative_lt hA0)
        (by rw [Polynomial.natDegree_mul hA hB']; exact Nat.le_add_right _ _)
    rw [eq_neg_of_add_eq_zero_right heq, Polynomial.natDegree_neg] at hlt; exact lt_irrefl _ hlt

private lemma iterate_expDerivOp_ne_zero {A B : Polynomial ℂ} (hA : A ≠ 0)
    (hB : ∀ c : ℂ, B ≠ Polynomial.C c) (N : ℕ) : (expDerivOp B)^[N] A ≠ 0 := by
  induction N with
  | zero => exact hA
  | succ N ih => rw [Function.iterate_succ_apply']; exact expDerivOp_ne_zero ih hB

private lemma hasDerivAt_eval_mul_exp (A B : Polynomial ℂ) (t : ℂ) :
    HasDerivAt (fun w : ℂ ↦ A.eval w * exp (B.eval w))
      ((expDerivOp B A).eval t * exp (B.eval t)) t :=
  ((A.hasDerivAt t).mul ((B.hasDerivAt t).cexp)).congr_deriv
    (by simp only [expDerivOp, Polynomial.eval_add, Polynomial.eval_mul]; ring)

private lemma iterate_deriv_poly_add_sum_exp {ι : Type*} (s' : Finset ι)
    (p₀ : Polynomial ℂ) (p d : ι → Polynomial ℂ)
    (h : ∀ t : ℂ, p₀.eval t + ∑ i ∈ s', (p i).eval t * exp ((d i).eval t) = 0) (N : ℕ) :
    ∀ t : ℂ, (Polynomial.derivative^[N] p₀).eval t +
      ∑ i ∈ s', ((expDerivOp (d i))^[N] (p i)).eval t * exp ((d i).eval t) = 0 := by
  induction N with
  | zero => exact h
  | succ N ih =>
    intro t
    have hhd : HasDerivAt
        (fun w : ℂ ↦ (Polynomial.derivative^[N] p₀).eval w +
          ∑ i ∈ s', ((expDerivOp (d i))^[N] (p i)).eval w * exp ((d i).eval w))
        ((Polynomial.derivative^[N + 1] p₀).eval t +
          ∑ i ∈ s', ((expDerivOp (d i))^[N + 1] (p i)).eval t * exp ((d i).eval t)) t := by
      rw [Function.iterate_succ_apply']
      refine ((Polynomial.derivative^[N] p₀).hasDerivAt t).add (HasDerivAt.fun_sum fun i _ ↦ ?_)
      rw [Function.iterate_succ_apply']; exact hasDerivAt_eval_mul_exp _ _ t
    have hzero : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ)) 0 t := hasDerivAt_const t 0
    rw [← funext ih] at hzero; exact hhd.unique hzero

/-- **Univariate Borel linear independence theorem for polynomial-exponential sums.**
If `p, q : ι → Polynomial ℂ` on `s : Finset ι` have pairwise non-constant exponent differences
`q i - q j` (`i ≠ j` in `s`) and `∑ i ∈ s, (p i).eval t * Complex.exp ((q i).eval t) = 0` for all
`t : ℂ`, then `p i = 0` for every `i ∈ s`. -/
theorem eq_zero_of_sum_polynomial_eval_mul_exp_eq_zero {ι : Type*} (s : Finset ι)
    {p q : ι → Polynomial ℂ}
    (hdiff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ c : ℂ, q i - q j ≠ Polynomial.C c)
    (hsum : ∀ t : ℂ, ∑ i ∈ s, (p i).eval t * exp ((q i).eval t) = 0) : ∀ i ∈ s, p i = 0 := by
  classical
  have hmain : ∀ (m : ℕ) (t_set : Finset ι) (hp hq : ι → Polynomial ℂ), t_set.card = m →
      (∀ i ∈ t_set, ∀ j ∈ t_set, i ≠ j → ∀ c : ℂ, hq i - hq j ≠ Polynomial.C c) →
      (∀ t : ℂ, ∑ i ∈ t_set, (hp i).eval t * exp ((hq i).eval t) = 0) →
      ∀ i ∈ t_set, hp i = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t_set hp hq hcard hdiff' hsum'
      by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀, hpi₀⟩ := hnot
      let s' : Finset ι := t_set.erase i₀
      let d : ι → Polynomial ℂ := fun i ↦ hq i - hq i₀
      have hnorm : ∀ t : ℂ, (hp i₀).eval t +
          ∑ i ∈ s', (hp i).eval t * exp ((d i).eval t) = 0 := fun t ↦ by
        have hmul := congrArg (fun w ↦ w * exp (-(hq i₀).eval t)) (hsum' t)
        rw [← Finset.add_sum_erase t_set _ hi₀, add_mul, zero_mul, mul_assoc, ← exp_add,
          add_neg_cancel, exp_zero, mul_one, Finset.sum_mul] at hmul
        refine Eq.trans (congrArg ((hp i₀).eval t + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)) hmul
        rw [mul_assoc, ← exp_add]; simp [d, sub_eq_add_neg]
      let N : ℕ := (hp i₀).natDegree + 1
      have hiter := iterate_deriv_poly_add_sum_exp s' (hp i₀) hp d hnorm N
      have hp₀_zero : Polynomial.derivative^[N] (hp i₀) = 0 :=
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)
      have hmem_s' : ∀ i ∈ s', i ∈ t_set := fun _ hi ↦ Finset.mem_of_mem_erase hi
      have hall_s' := ih s'.card (hcard ▸ Finset.card_erase_lt_of_mem hi₀) s'
        (fun i ↦ (expDerivOp (d i))^[N] (hp i)) d rfl
        (fun i hi j hj hij c ↦ by simpa [d] using hdiff' i (hmem_s' i hi) j (hmem_s' j hj) hij c)
        (fun t ↦ by simpa [hp₀_zero] using hiter t)
      have hp_zero_s' : ∀ i ∈ s', hp i = 0 := fun i hi ↦ by
        by_contra hpi_ne; exact iterate_expDerivOp_ne_zero hpi_ne
          (hdiff' i (hmem_s' i hi) i₀ hi₀ (Finset.ne_of_mem_erase hi)) N (hall_s' i hi)
      refine hpi₀ (Polynomial.funext fun t ↦ ?_); have ht := hnorm t
      rw [Finset.sum_eq_zero fun i hi ↦ by simp [hp_zero_s' i hi], add_zero] at ht; simpa using ht
  exact hmain s.card s p q rfl hdiff hsum

/-- **Borel's linear independence theorem for multivariate polynomial-exponential sums.**
If `P, g : ι → MvPolynomial σ ℂ` on `s : Finset ι` satisfy `g i - g j ≠ MvPolynomial.C c` for all
`i, j ∈ s` with `i ≠ j` and all `c : ℂ`, and
`∑ i ∈ s, MvPolynomial.eval z (P i) * Complex.exp (MvPolynomial.eval z (g i)) = 0` for all
`z : σ → ℂ`, then `P i = 0` for every `i ∈ s`. -/
theorem eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero {ι σ : Type*} (s : Finset ι)
    {P g : ι → MvPolynomial σ ℂ}
    (hdiff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ c : ℂ, g i - g j ≠ MvPolynomial.C c)
    (hsum : ∀ z : σ → ℂ, ∑ i ∈ s, MvPolynomial.eval z (P i) * exp (MvPolynomial.eval z (g i)) = 0) :
    ∀ i ∈ s, P i = 0 := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀, hPi₀⟩ := hnot
  have hz₀ : ∃ z₀ : σ → ℂ, MvPolynomial.eval z₀ (P i₀) ≠ 0 := by
    by_contra hall; push Not at hall; exact hPi₀ (MvPolynomial.funext fun z ↦ by simpa using hall z)
  obtain ⟨z₀, hz₀⟩ := hz₀
  let pairs : Finset (ι × ι) := (s ×ˢ s).filter fun ij ↦ ij.1 ≠ ij.2
  let F : ι × ι → MvPolynomial σ ℂ := fun ij ↦ MvPolynomial.shiftAlgEquiv z₀ (g ij.1 - g ij.2) -
    MvPolynomial.C (MvPolynomial.eval z₀ (g ij.1 - g ij.2))
  have hF_ne : ∀ ij ∈ pairs, F ij ≠ 0 := fun ij hij hF0 ↦ by
    rcases Finset.mem_filter.mp hij with ⟨hmem, hij_ne⟩
    rcases Finset.mem_product.mp hmem with ⟨hi, hj⟩
    have heq := congrArg (MvPolynomial.shiftAlgEquiv z₀).symm (sub_eq_zero.mp hF0)
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.shiftAlgEquiv_symm,
      MvPolynomial.shiftAlgEquiv_C] at heq; exact hdiff ij.1 hi ij.2 hj hij_ne _ heq
  have hv : ∃ v : σ → ℂ, MvPolynomial.eval v (∏ ij ∈ pairs, F ij) ≠ 0 := by
    by_contra hall; push Not at hall
    exact Finset.prod_ne_zero_iff.mpr hF_ne (MvPolynomial.funext fun v ↦ by simpa using hall v)
  obtain ⟨v, hv⟩ := hv; rw [map_prod, Finset.prod_ne_zero_iff] at hv
  let p : ι → Polynomial ℂ := fun i ↦ MvPolynomial.mvToLine z₀ v (P i)
  let q : ι → Polynomial ℂ := fun i ↦ MvPolynomial.mvToLine z₀ v (g i)
  have hdiff_1d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ c : ℂ, q i - q j ≠ Polynomial.C c := by
    intro i hi j hj hij c hqc
    have h1 : MvPolynomial.eval (z₀ + v) (g i - g j) = c := by
      simpa [q, ← map_sub] using congrArg (Polynomial.eval 1) hqc
    have h0 : MvPolynomial.eval z₀ (g i - g j) = c := by
      simpa [q, ← map_sub] using congrArg (Polynomial.eval 0) hqc
    refine hv (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩) ?_
    simp only [F, map_sub, MvPolynomial.eval_shiftAlgEquiv, MvPolynomial.eval_C, add_comm v z₀]
    simp only [map_sub] at h1 h0; linear_combination h1 - h0
  have hsum_1d : ∀ t : ℂ, ∑ i ∈ s, (p i).eval t * exp ((q i).eval t) = 0 := fun t ↦ by
    simp only [p, q, MvPolynomial.eval_mvToLine]; exact hsum (z₀ + t • v)
  have hp_zero := eq_zero_of_sum_polynomial_eval_mul_exp_eq_zero s hdiff_1d hsum_1d i₀ hi₀
  exact hz₀ (by simpa [p] using congrArg (Polynomial.eval 0) hp_zero)

end Complex

namespace MvPolynomial

/-! ### Polynomial-exponential constancy corollaries -/

/-- **Polynomial-exponential constancy.**
If `Q₁, Q₂, D : MvPolynomial σ ℂ` satisfy `Q₁ ≠ 0` and
`eval z Q₁ * Complex.exp (eval z D) = eval z Q₂` for all `z : σ → ℂ`, then `D` is a constant
polynomial `C c₀`. -/
theorem eq_C_of_eval_mul_exp_eq_eval {σ : Type*} {Q₁ Q₂ D : MvPolynomial σ ℂ} (hQ₁ : Q₁ ≠ 0)
    (h : ∀ z : σ → ℂ, eval z Q₁ * Complex.exp (eval z D) = eval z Q₂) : ∃ c₀ : ℂ, D = C c₀ := by
  by_contra hnot; push Not at hnot
  let P : Fin 2 → MvPolynomial σ ℂ := ![Q₁, -Q₂]
  let g : Fin 2 → MvPolynomial σ ℂ := ![D, 0]
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      i ≠ j → ∀ c : ℂ, g i - g j ≠ C c := by
    intro i _ j _ hij c heq; fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hnot c (by simpa [g] using heq)
    · exact hnot (-c) (by rw [← neg_neg D, (by simpa [g] using heq : -D = C c), map_neg])
    · exact hij rfl
  have hsum : ∀ z : σ → ℂ,
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), eval z (P i) * Complex.exp (eval z (g i)) = 0 :=
    fun z ↦ by rw [Fin.sum_univ_two]; simp only [P, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_neg, map_zero, Complex.exp_zero, mul_one, h z]; ring
  exact hQ₁ (Complex.eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero Finset.univ hdiff hsum 0
    (Finset.mem_univ 0))

/-- Strengthened form of `MvPolynomial.eq_C_of_eval_mul_exp_eq_eval` additionally recording the
coefficient relation `Complex.exp c₀ • Q₁ = Q₂`. -/
theorem exists_eq_C_and_exp_smul_eq_of_eval_mul_exp_eq_eval {σ : Type*}
    {Q₁ Q₂ D : MvPolynomial σ ℂ} (hQ₁ : Q₁ ≠ 0)
    (h : ∀ z : σ → ℂ, eval z Q₁ * Complex.exp (eval z D) = eval z Q₂) :
    ∃ c₀ : ℂ, D = C c₀ ∧ Complex.exp c₀ • Q₁ = Q₂ := by
  obtain ⟨c₀, rfl⟩ := eq_C_of_eval_mul_exp_eq_eval hQ₁ h
  refine ⟨c₀, rfl, MvPolynomial.funext fun z ↦ ?_⟩
  rw [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, mul_comm, ← h z, eval_C]

/-- **Two-term constant-difference polynomial-exponential constancy.**
If `eval z N₁ * exp (eval z d₁) + eval z N₂ * exp (eval z d₂) = eval z R` for all `z : σ → ℂ`,
where `R ≠ 0` and `d₂ - d₁ = C c`, then both `d₁` and `d₂` are constant polynomials. -/
theorem exists_eq_C_of_eval_mul_exp_add_eq_eval {σ : Type*} {N₁ N₂ R d₁ d₂ : MvPolynomial σ ℂ}
    {c : ℂ} (hR : R ≠ 0) (hd : d₂ - d₁ = C c)
    (hsum : ∀ z : σ → ℂ,
      eval z N₁ * Complex.exp (eval z d₁) + eval z N₂ * Complex.exp (eval z d₂) = eval z R) :
    ∃ c₁ : ℂ, d₁ = C c₁ ∧ d₂ = C (c₁ + c) := by
  have hd₂ : d₂ = d₁ + C c := eq_add_of_sub_eq' hd
  have hcomb : ∀ z : σ → ℂ,
      eval z (N₁ + C (Complex.exp c) * N₂) * Complex.exp (eval z d₁) = eval z R := fun z ↦ by
    rw [← hsum z, hd₂, map_add, map_mul, eval_C, map_add, eval_C, Complex.exp_add]; ring
  have hQ_ne : N₁ + C (Complex.exp c) * N₂ ≠ 0 := fun h0 ↦
    hR (MvPolynomial.funext fun z ↦ by
      have hz := hcomb z; rw [h0, map_zero, zero_mul] at hz; simpa using hz.symm)
  obtain ⟨c₁, hc₁⟩ := eq_C_of_eval_mul_exp_eq_eval hQ_ne hcomb
  exact ⟨c₁, hc₁, by rw [hd₂, hc₁, ← map_add]⟩

end MvPolynomial

namespace Complex

/-! ### Equivalence-class partitioning, unit-sum splitting, and sharpness witness -/

/-- **Equivalence-class vanishing for multivariate polynomial-exponential sums.**
If `∑ i ∈ s, eval z (P i) * exp (eval z (g i)) = 0` for all `z : σ → ℂ`, then for any `i₀ : ι`
and any `t : Finset ι` consisting of those `i ∈ s` whose exponent `g i` differs from `g i₀` by a
constant polynomial, the partial sum over `t` vanishes identically. -/
theorem sum_eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero_of_mem_iff {ι σ : Type*}
    {s t : Finset ι} {P g : ι → MvPolynomial σ ℂ}
    (hsum : ∀ z : σ → ℂ,
      ∑ i ∈ s, MvPolynomial.eval z (P i) * exp (MvPolynomial.eval z (g i)) = 0)
    (i₀ : ι) (ht : ∀ i, i ∈ t ↔ i ∈ s ∧ ∃ c : ℂ, g i - g i₀ = MvPolynomial.C c) (z : σ → ℂ) :
    ∑ i ∈ t, MvPolynomial.eval z (P i) * exp (MvPolynomial.eval z (g i)) = 0 := by
  classical
  let rel : ι → ι → Prop := fun i j ↦ ∃ c : ℂ, g i - g j = MvPolynomial.C c
  have rel_refl : ∀ i, rel i i := fun i ↦ ⟨0, by simp⟩
  have rel_symm : ∀ {i j}, rel i j → rel j i := fun ⟨c, hc⟩ ↦ ⟨-c, by rw [← neg_sub, hc, map_neg]⟩
  have rel_trans : ∀ {i j k}, rel i j → rel j k → rel i k := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
    ⟨c₁ + c₂, by rw [map_add, ← hc₁, ← hc₂]; abel⟩
  let cls : ι → Finset ι := fun i ↦ s.filter fun j ↦ rel j i
  rw [show t = cls i₀ from Finset.ext fun i ↦ by simp [cls, rel, ht i]]
  have hcls_eq : ∀ {i j}, rel i j → cls i = cls j := fun hij ↦ Finset.ext fun k ↦ by
    simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨hk, hki⟩ ↦ ⟨hk, rel_trans hki hij⟩,
      fun ⟨hk, hkj⟩ ↦ ⟨hk, rel_trans hkj (rel_symm hij)⟩⟩
  let classes : Finset (Finset ι) := s.image cls
  have hcls_ne : ∀ {C}, C ∈ classes → C.Nonempty := fun hC ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC; exact ⟨r, Finset.mem_filter.mpr ⟨hr, rel_refl r⟩⟩
  let rep : Finset ι → ι := fun C ↦ if h : C.Nonempty then h.choose else i₀
  have hcls_rep : ∀ {C}, C ∈ classes → cls (rep C) = C := fun {C} hC ↦ by
    have hmem : rep C ∈ C := by
      simp only [rep, hcls_ne hC, ↓reduceDIte]; exact (hcls_ne hC).choose_spec
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hC; exact hcls_eq (Finset.mem_filter.mp hmem).2
  let cOf : Finset ι → ι → ℂ := fun C j ↦ if h : rel j (rep C) then h.choose else 0
  have hcOf_spec : ∀ {C}, C ∈ classes → ∀ {j}, j ∈ C →
      g j = g (rep C) + MvPolynomial.C (cOf C j) := fun {C} hC {j} hj ↦ by
    have hj_cls : j ∈ cls (rep C) := by rwa [hcls_rep hC]
    have hrel : rel j (rep C) := (Finset.mem_filter.mp hj_cls).2
    refine eq_add_of_sub_eq' ?_; simp only [cOf, hrel, ↓reduceDIte]; exact hrel.choose_spec
  let Q : Finset ι → MvPolynomial σ ℂ := fun C ↦ ∑ j ∈ C, MvPolynomial.C (exp (cOf C j)) * P j
  have hclass_sum : ∀ {C}, C ∈ classes → ∀ w : σ → ℂ,
      ∑ j ∈ C, MvPolynomial.eval w (P j) * exp (MvPolynomial.eval w (g j)) =
        MvPolynomial.eval w (Q C) * exp (MvPolynomial.eval w (g (rep C))) := fun {C} hC w ↦ by
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hcOf_spec hC hj, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, exp_add]; ring
  have hpart : ∀ w : σ → ℂ,
      ∑ C ∈ classes, MvPolynomial.eval w (Q C) * exp (MvPolynomial.eval w (g (rep C))) = 0 := by
    intro w
    have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (t := classes)
      (fun j hj ↦ Finset.mem_image_of_mem cls hj)
      (fun j ↦ MvPolynomial.eval w (P j) * exp (MvPolynomial.eval w (g j)))
    rw [hsum w] at hfib; rw [← hfib]; refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hfilt : s.filter (fun j ↦ cls j = C) = C := by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hC
      refine Finset.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · rcases Finset.mem_filter.mp hj with ⟨hjs, hjr⟩; rw [← hjr]
        exact Finset.mem_filter.mpr ⟨hjs, rel_refl j⟩
      · rcases Finset.mem_filter.mp hj with ⟨hjs, hjrel⟩
        exact Finset.mem_filter.mpr ⟨hjs, hcls_eq hjrel⟩
    rw [hfilt, hclass_sum hC w]
  have hdiff_cls : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ →
      ∀ c : ℂ, g (rep C₁) - g (rep C₂) ≠ MvPolynomial.C c := fun C₁ hC₁ C₂ hC₂ hne c hc ↦
    hne (by rw [← hcls_rep hC₁, ← hcls_rep hC₂]; exact hcls_eq ⟨c, hc⟩)
  have hQ_zero := eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero classes hdiff_cls hpart
  by_cases hne : (cls i₀).Nonempty
  · obtain ⟨r, hr⟩ := hne; rcases Finset.mem_filter.mp hr with ⟨hrs, hr_rel⟩
    have hmem_cls : cls i₀ ∈ classes := hcls_eq hr_rel ▸ Finset.mem_image_of_mem cls hrs
    rw [hclass_sum hmem_cls z, hQ_zero (cls i₀) hmem_cls, map_zero, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

/-- Filtered-finset formulation of
`Complex.sum_eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero_of_mem_iff`. -/
theorem sum_filter_exists_eq_C_eval_mul_exp_eq_zero {ι σ : Type*} {s : Finset ι}
    {P g : ι → MvPolynomial σ ℂ}
    (hsum : ∀ z : σ → ℂ, ∑ i ∈ s, MvPolynomial.eval z (P i) * exp (MvPolynomial.eval z (g i)) = 0)
    (i₀ : ι) [DecidablePred fun i ↦ ∃ c : ℂ, g i - g i₀ = MvPolynomial.C c] (z : σ → ℂ) :
    ∑ i ∈ s.filter (fun i ↦ ∃ c : ℂ, g i - g i₀ = MvPolynomial.C c),
      MvPolynomial.eval z (P i) * exp (MvPolynomial.eval z (g i)) = 0 :=
  sum_eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero_of_mem_iff hsum i₀
    (fun _ ↦ Finset.mem_filter) z

private lemma exists_eq_C_of_sum_eval_mul_exp_eq_eval {n : ℕ} {σ : Type*}
    {N g : Fin n → MvPolynomial σ ℂ} {D : MvPolynomial σ ℂ} (hD : D ≠ 0)
    (hsum : ∀ z : σ → ℂ,
      ∑ i : Fin n, MvPolynomial.eval z (N i) * exp (MvPolynomial.eval z (g i)) =
        MvPolynomial.eval z D) : ∃ i : Fin n, ∃ c : ℂ, g i = MvPolynomial.C c := by
  by_contra hnone; push Not at hnone; apply hD
  let M : Option (Fin n) → MvPolynomial σ ℂ := fun o ↦ o.casesOn (-D) N
  let e : Option (Fin n) → MvPolynomial σ ℂ := fun o ↦ o.casesOn 0 g
  have hsum_opt : ∀ z : σ → ℂ, ∑ o ∈ (Finset.univ : Finset (Option (Fin n))),
      MvPolynomial.eval z (M o) * exp (MvPolynomial.eval z (e o)) = 0 := fun z ↦ by
    rw [Fintype.sum_option]
    simp only [M, e, map_neg, map_zero, exp_zero, mul_one]; linear_combination hsum z
  refine MvPolynomial.funext fun z ↦ ?_
  have hz := sum_eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero_of_mem_iff hsum_opt none
    (t := {none}) (fun o ↦ by
      cases o with
      | none => exact ⟨fun _ ↦ ⟨Finset.mem_univ _, 0, by simp [e]⟩,
          fun _ ↦ Finset.mem_singleton_self _⟩
      | some i => exact ⟨fun h ↦ by simp at h,
          fun ⟨_, c, hc⟩ ↦ False.elim (hnone i c (by simpa [e] using hc))⟩) z
  simpa [M, e] using hz

private lemma eq_zero_of_nonconst_two_sum {σ : Type*} {N₁ N₂ D d₂ : MvPolynomial σ ℂ} {c₁ : ℂ}
    (hd₂ : ¬ ∃ c₂ : ℂ, d₂ = MvPolynomial.C c₂)
    (hsum : ∀ z : σ → ℂ, MvPolynomial.eval z N₁ * exp c₁ +
      MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) = MvPolynomial.eval z D) : N₂ = 0 := by
  by_contra hN₂_ne
  refine hd₂ (MvPolynomial.eq_C_of_eval_mul_exp_eq_eval hN₂_ne
    (Q₂ := D - MvPolynomial.C (exp c₁) * N₁) fun z ↦ ?_)
  simp only [map_sub, map_mul, MvPolynomial.eval_C]; linear_combination hsum z

/-- **Two-term polynomial-exponential unit-sum splitting.**
If `N₁(z) exp(d₁(z)) + N₂(z) exp(d₂(z)) = D(z)` for all `z : σ → ℂ` with `D ≠ 0`, then either
both `d₁` and `d₂` are constant polynomials, or `d₁` is constant and `N₂ = 0`, or `d₂` is
constant and `N₁ = 0`. -/
theorem borel_unit_sum_two_split {σ : Type*} {N₁ N₂ D d₁ d₂ : MvPolynomial σ ℂ} (hD : D ≠ 0)
    (hsum : ∀ z : σ → ℂ,
      MvPolynomial.eval z N₁ * exp (MvPolynomial.eval z d₁) +
        MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) = MvPolynomial.eval z D) :
    (∃ c₁ c₂ : ℂ, d₁ = MvPolynomial.C c₁ ∧ d₂ = MvPolynomial.C c₂) ∨
      ((∃ c₁ : ℂ, d₁ = MvPolynomial.C c₁) ∧ N₂ = 0 ∧
        ∀ z : σ → ℂ, MvPolynomial.eval z N₁ * exp (MvPolynomial.eval z d₁) =
          MvPolynomial.eval z D) ∨
      ((∃ c₂ : ℂ, d₂ = MvPolynomial.C c₂) ∧ N₁ = 0 ∧
        ∀ z : σ → ℂ, MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) =
          MvPolynomial.eval z D) := by
  by_cases hd₁ : ∃ c₁ : ℂ, d₁ = MvPolynomial.C c₁
  · obtain ⟨c₁, hc₁⟩ := hd₁
    by_cases hd₂ : ∃ c₂ : ℂ, d₂ = MvPolynomial.C c₂
    · obtain ⟨c₂, hc₂⟩ := hd₂; exact Or.inl ⟨c₁, c₂, hc₁, hc₂⟩
    · have hN₂ := eq_zero_of_nonconst_two_sum hd₂ (D := D) fun z ↦ by simpa [hc₁] using hsum z
      exact Or.inr (Or.inl ⟨⟨c₁, hc₁⟩, hN₂, fun z ↦ by simpa [hN₂] using hsum z⟩)
  · obtain ⟨i, c₂, hc₂⟩ := exists_eq_C_of_sum_eval_mul_exp_eq_eval (N := ![N₁, N₂])
      (g := ![d₁, d₂]) hD fun z ↦ by simpa [Fin.sum_univ_two] using hsum z
    fin_cases i
    · exact False.elim (hd₁ ⟨c₂, by simpa using hc₂⟩)
    · have hc₂' : d₂ = MvPolynomial.C c₂ := by simpa using hc₂
      have hN₁ := eq_zero_of_nonconst_two_sum hd₁ (N₁ := N₂) (N₂ := N₁) (D := D) (c₁ := c₂)
        fun z ↦ by have hz := hsum z; rw [hc₂', MvPolynomial.eval_C, add_comm] at hz; exact hz
      exact Or.inr (Or.inr ⟨⟨c₂, hc₂'⟩, hN₁, fun z ↦ by simpa [hN₁] using hsum z⟩)

private lemma borel_unit_sum_three_left {σ : Type*} {N₁ N₂ N₃ D d₁ d₂ d₃ : MvPolynomial σ ℂ}
    (hN₃ : N₃ ≠ 0) (hd₃ : ∀ c : ℂ, d₃ ≠ MvPolynomial.C c) (hd₁ : ∃ c₁ : ℂ, d₁ = MvPolynomial.C c₁)
    (hsum : ∀ z : σ → ℂ,
      MvPolynomial.eval z N₁ * exp (MvPolynomial.eval z d₁) +
        MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) +
        MvPolynomial.eval z N₃ * exp (MvPolynomial.eval z d₃) = MvPolynomial.eval z D) :
    (∃ c₁ : ℂ, d₁ = MvPolynomial.C c₁) ∧ (∃ c₂ : ℂ, d₂ - d₃ = MvPolynomial.C c₂) ∧
      (∀ z : σ → ℂ, MvPolynomial.eval z N₁ * exp (MvPolynomial.eval z d₁) =
        MvPolynomial.eval z D) ∧
      (∀ z : σ → ℂ, MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) +
        MvPolynomial.eval z N₃ * exp (MvPolynomial.eval z d₃) = 0) := by
  obtain ⟨c₁, hc₁⟩ := hd₁
  let R : MvPolynomial σ ℂ := D - MvPolynomial.C (exp c₁) * N₁
  have hsum2 : ∀ z : σ → ℂ, MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) +
      MvPolynomial.eval z N₃ * exp (MvPolynomial.eval z d₃) = MvPolynomial.eval z R := fun z ↦ by
    simp only [R, map_sub, map_mul, MvPolynomial.eval_C]
    have hz := hsum z; rw [hc₁, MvPolynomial.eval_C] at hz; linear_combination hz
  have hR_zero : R = 0 := by
    by_contra hR_ne
    rcases borel_unit_sum_two_split hR_ne hsum2 with
        ⟨_, c₃, _, hc₃⟩ | ⟨_, hN₃_zero, _⟩ | ⟨⟨c₃, hc₃⟩, _, _⟩ <;>
      first | exact hd₃ c₃ hc₃ | exact hN₃ hN₃_zero
  have h23_zero : ∀ z : σ → ℂ, MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) +
      MvPolynomial.eval z N₃ * exp (MvPolynomial.eval z d₃) = 0 := fun z ↦ by
    simpa [hR_zero] using hsum2 z
  have hd₂₃ : ∃ c₂ : ℂ, d₂ - d₃ = MvPolynomial.C c₂ := by
    have hquot : ∀ z : σ → ℂ, MvPolynomial.eval z N₃ * exp (MvPolynomial.eval z (d₃ - d₂)) =
        MvPolynomial.eval z (-N₂) := fun z ↦ by
      have hmul := congrArg (fun w ↦ w * exp (-MvPolynomial.eval z d₂)) (h23_zero z)
      rw [add_mul, zero_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one,
        mul_assoc, ← exp_add, ← sub_eq_add_neg, ← map_sub] at hmul
      rw [map_neg]; linear_combination hmul
    obtain ⟨c, hc⟩ := MvPolynomial.eq_C_of_eval_mul_exp_eq_eval hN₃ hquot
    exact ⟨-c, by rw [← neg_sub, hc, map_neg]⟩
  exact ⟨⟨c₁, hc₁⟩, hd₂₃, fun z ↦ by linear_combination hsum z - h23_zero z, h23_zero⟩

/-- **Three-term polynomial-exponential unit-sum splitting.**
If `N₁(z) exp(d₁(z)) + N₂(z) exp(d₂(z)) + N₃(z) exp(d₃(z)) = D(z)` for all `z : σ → ℂ`, where
`D ≠ 0`, `N₃ ≠ 0`, and `d₃` is non-constant, then either `d₁` and `d₂ - d₃` are constant with
`N₁ exp(d₁) = D` and `N₂ exp(d₂) + N₃ exp(d₃) = 0`, or `d₂` and `d₁ - d₃` are constant with
`N₂ exp(d₂) = D` and `N₁ exp(d₁) + N₃ exp(d₃) = 0`. -/
theorem borel_unit_sum_three_split {σ : Type*} {N₁ N₂ N₃ D d₁ d₂ d₃ : MvPolynomial σ ℂ}
    (hD : D ≠ 0) (hN₃ : N₃ ≠ 0) (hd₃ : ∀ c : ℂ, d₃ ≠ MvPolynomial.C c)
    (hsum : ∀ z : σ → ℂ, MvPolynomial.eval z N₁ * exp (MvPolynomial.eval z d₁) +
      MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) +
      MvPolynomial.eval z N₃ * exp (MvPolynomial.eval z d₃) = MvPolynomial.eval z D) :
    ((∃ c₁ : ℂ, d₁ = MvPolynomial.C c₁) ∧ (∃ c₂ : ℂ, d₂ - d₃ = MvPolynomial.C c₂) ∧
      (∀ z : σ → ℂ, MvPolynomial.eval z N₁ * exp (MvPolynomial.eval z d₁) =
        MvPolynomial.eval z D) ∧
      (∀ z : σ → ℂ, MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) +
        MvPolynomial.eval z N₃ * exp (MvPolynomial.eval z d₃) = 0)) ∨
    ((∃ c₂ : ℂ, d₂ = MvPolynomial.C c₂) ∧ (∃ c₁ : ℂ, d₁ - d₃ = MvPolynomial.C c₁) ∧
      (∀ z : σ → ℂ, MvPolynomial.eval z N₂ * exp (MvPolynomial.eval z d₂) =
        MvPolynomial.eval z D) ∧
      (∀ z : σ → ℂ, MvPolynomial.eval z N₁ * exp (MvPolynomial.eval z d₁) +
        MvPolynomial.eval z N₃ * exp (MvPolynomial.eval z d₃) = 0)) := by
  obtain ⟨i, c, hc⟩ := exists_eq_C_of_sum_eval_mul_exp_eq_eval (N := ![N₁, N₂, N₃])
    (g := ![d₁, d₂, d₃]) hD fun z ↦ by
      rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hsum z
  fin_cases i
  · exact Or.inl (borel_unit_sum_three_left hN₃ hd₃ ⟨c, by simpa using hc⟩ hsum)
  · exact Or.inr (borel_unit_sum_three_left hN₃ hd₃ ⟨c, by simpa using hc⟩ fun z ↦ by
      linear_combination hsum z)
  · exact False.elim (hd₃ c (by simpa using hc))

/-- **Constant-difference sharpness for Borel's theorem on $\mathbb{C}^2$.**
The distinct multivariate polynomials `g₁ = X 0 + 1` and `g₂ = X 0` in `MvPolynomial (Fin 2) ℂ`
satisfy `1 * exp(g₁(z)) + (-exp 1) * exp(g₂(z)) = 0` for all `z : Fin 2 → ℂ` with nonzero
polynomial coefficients `1` and `-C (exp 1)`. -/
theorem eval_mul_exp_add_neg_exp_one_eq_zero :
    ((MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℂ) ≠ MvPolynomial.X 0) ∧
      ((1 : MvPolynomial (Fin 2) ℂ) ≠ 0) ∧ (-MvPolynomial.C (exp 1) : MvPolynomial (Fin 2) ℂ) ≠ 0 ∧
      ∀ z : Fin 2 → ℂ,
        MvPolynomial.eval z (1 : MvPolynomial (Fin 2) ℂ) *
            exp (MvPolynomial.eval z (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℂ)) +
          MvPolynomial.eval z (-MvPolynomial.C (exp 1) : MvPolynomial (Fin 2) ℂ) *
            exp (MvPolynomial.eval z (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) = 0 := by
  refine ⟨fun heq ↦ ?_, one_ne_zero, fun heq ↦ ?_, fun z ↦ ?_⟩
  · have h0 := congrArg (MvPolynomial.eval (0 : Fin 2 → ℂ)) heq; simp at h0
  · have h0 := congrArg (MvPolynomial.eval (0 : Fin 2 → ℂ)) heq; simp [exp_ne_zero] at h0
  · simp only [map_one, map_add, MvPolynomial.eval_X, one_mul, map_neg, MvPolynomial.eval_C,
      exp_add]; ring

/-- Existential formulation of constant-difference sharpness for Borel's theorem on
$\mathbb{C}^2$: pairwise inequality `g₁ ≠ g₂` without non-constancy of `g₁ - g₂` does not force
vanishing of `P₁` and `P₂`. -/
theorem exists_ne_zero_mvPolynomial_eval_mul_exp_add_eq_zero :
    ∃ P₁ P₂ g₁ g₂ : MvPolynomial (Fin 2) ℂ, P₁ ≠ 0 ∧ P₂ ≠ 0 ∧ g₁ ≠ g₂ ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P₁ * exp (MvPolynomial.eval z g₁) +
        MvPolynomial.eval z P₂ * exp (MvPolynomial.eval z g₂) = 0 := by
  rcases eval_mul_exp_add_neg_exp_one_eq_zero with ⟨hg, hP₁, hP₂, hsum⟩
  exact ⟨1, -MvPolynomial.C (exp 1), MvPolynomial.X 0 + 1, MvPolynomial.X 0, hP₁, hP₂, hg, hsum⟩

end Complex
