/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Borel Exponential-Polynomial Linear Independence and Difference-PDE Rigidity

This module develops multivariate Borel linear independence corollaries (transcendence criteria)
and difference/partial-differential rigidity for complex polynomials, building on
`PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum`:

1. **Borel exponential-polynomial linear independence and transcendence**:
   `Polynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub`,
   `MvPolynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub`,
   `MvPolynomial.sum_mul_cexp_const_diff_eq_zero`,
   `MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated`, and transcendence criteria
   (`MvPolynomial.isTranscendentalEntireOn_sum_cexp`,
   `MvPolynomial.isTranscendentalEntireOn_const_mul_cexp`,
   `MvPolynomial.isTranscendentalEntireOn_two_cexp`).
2. **Periodic and difference polynomial rigidity**:
   decomposition of polynomials satisfying `P(z + m • c) - P(z) = const` into a linear form plus
   a `c`-periodic polynomial, constancy under `P(z + m • c) + P(z) = const`, and affine-plus-
   periodic rigidity for bivariate exponential-polynomial eigenfunctions of `(partialDeriv 0)^[k]`.
3. **Witnesses and sharpness counterexamples**:
   double-exponential growth failure (`Complex.not_isFiniteOrderOn_cexp_cexp`), zero-free
   sharpness (`Complex.not_exists_eq_cexp_mvPolynomial_without_ne_zero`), and non-constant
   `c`-periodic bivariate polynomials (`MvPolynomial.exists_nonconst_periodic_mvPolynomial_finTwo`).

## Main declarations

* `Polynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub`,
  `MvPolynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub`,
  `MvPolynomial.sum_mul_cexp_const_diff_eq_zero`,
  `MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated`,
  `MvPolynomial.isTranscendentalEntireOn_sum_cexp`,
  `MvPolynomial.isTranscendentalEntireOn_const_mul_cexp`,
  `MvPolynomial.isTranscendentalEntireOn_two_cexp`:
  Borel linear independence for exponential-polynomial sums and transcendence criteria.
* `Polynomial.eq_linear_of_shift_sub_eq_const`, `Polynomial.eq_C_of_shift_eq_self`,
  `MvPolynomial.exists_linear_add_periodic_of_shift_sub_eq_const`,
  `MvPolynomial.eq_C_of_shift_add_eq_const`,
  `MvPolynomial.eq_affine_finTwo_of_iterate_partialDeriv_cexp`,
  `MvPolynomial.eq_affine_add_periodic_finTwo_of_iterate_partialDeriv_cexp_and_shift`:
  difference-equation and partial-differential rigidity for multivariate polynomials.
* `Complex.not_isFiniteOrderOn_cexp_cexp`,
  `Complex.not_exists_eq_cexp_mvPolynomial_without_ne_zero`,
  `MvPolynomial.exists_nonconst_periodic_mvPolynomial_finTwo`:
  witnesses and sharpness counterexamples.

## References

* Goutam Haldar, *Characterization of entire solutions of systems of quadratic trinomial
  difference and partial differential difference equations in $\mathbb{C}^n$*, arXiv:2311.00011
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Bornology Filter Function Metric Polynomial Set Topology
open scoped TauCeti

/-! ### Section 1: Borel Exponential-Polynomial Linear Independence -/

namespace Polynomial

/-- **One-variable Borel linear independence for exponential-polynomial sums**: if `P i - P j` is
non-constant for all distinct `i, j ∈ s` and `∑ i ∈ s, (c i).eval z * exp ((P i).eval z) = 0`
for all `z : ℂ`, then `c i = 0` for every `i ∈ s`. -/
theorem sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub {ι : Type*}
    (s : Finset ι) (c P : ι → Polynomial ℂ)
    (hnonconst : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℂ, P i - P j ≠ Polynomial.C a)
    (hsum : ∀ z : ℂ, ∑ i ∈ s, (c i).eval z * Complex.exp ((P i).eval z) = 0) :
    ∀ i ∈ s, c i = 0 :=
  Complex.eq_zero_of_sum_polynomial_eval_mul_exp_eq_zero s hnonconst hsum

/-- A polynomial `P : ℂ[X]` satisfying `P(z + c) - P(z) = η` for a nonzero `c : ℂ` is affine
(`P = C a * X + C b`). -/
theorem eq_linear_of_shift_sub_eq_const (P : Polynomial ℂ) {c η : ℂ} (hc : c ≠ 0)
    (hshift : ∀ z : ℂ, P.eval (z + c) - P.eval z = η) :
    ∃ a b : ℂ, P = Polynomial.C a * Polynomial.X + Polynomial.C b := by
  let P₁ : MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X 0) P
  let c₁ : Fin 1 → ℂ := fun _ ↦ c
  have hc₁ : c₁ ≠ 0 := fun h ↦ hc (congrFun h 0)
  have heval : ∀ (Q : Polynomial ℂ) (z : Fin 1 → ℂ),
      MvPolynomial.eval z (Polynomial.aeval (MvPolynomial.X 0) Q) = Q.eval (z 0) := by
    intro Q z
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
    | monomial k r => simp [Polynomial.aeval_monomial]
  have hshift₁ : ∀ z : Fin 1 → ℂ,
      MvPolynomial.eval (z + c₁) P₁ - MvPolynomial.eval z P₁ = η := fun z ↦ by
    simpa [P₁, heval, c₁] using hshift (z 0)
  obtain ⟨α, H, hH, _, hP₁⟩ := (MvPolynomial.forall_eval_add_sub_eval_eq_iff hc₁).mp hshift₁
  obtain ⟨b, rfl⟩ := (MvPolynomial.isShiftInvariant_fin_one_iff hc₁).mp hH
  have hback : ∀ Q : Polynomial ℂ,
      MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) Q) = Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial k r =>
      simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Polynomial.C_mul_X_pow_eq_monomial]
  refine ⟨α 0, b, ?_⟩
  have hres := congrArg
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ))) hP₁
  simpa [P₁, hback P] using hres

/-- A polynomial `P : ℂ[X]` satisfying `P(z + c) = P(z)` for a nonzero `c : ℂ` is constant. -/
theorem eq_C_of_shift_eq_self (P : Polynomial ℂ) {c : ℂ} (hc : c ≠ 0)
    (hshift : ∀ z : ℂ, P.eval (z + c) = P.eval z) :
    ∃ b : ℂ, P = Polynomial.C b := by
  obtain ⟨a, b, hP⟩ := eq_linear_of_shift_sub_eq_const P hc (fun z ↦ by rw [hshift z, sub_self])
  have hac : a * c = 0 := by
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval c - p.eval 0) hP
    have h0' := hshift 0
    rw [zero_add] at h0'
    rw [h0', sub_self] at h0
    simpa using h0.symm
  have ha : a = 0 := (mul_eq_zero.mp hac).resolve_right hc
  exact ⟨b, by simpa [ha] using hP⟩

end Polynomial

namespace MvPolynomial

/-- **Multivariate Borel linear independence for exponential-polynomial sums**: if `P i - P j` is
non-constant for all distinct `i, j ∈ s` and `∑ i ∈ s, (eval z (c i)) * exp (eval z (P i)) = 0`
for all `z : Fin n → ℂ`, then `c i = 0` for every `i ∈ s`. -/
theorem sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub {n : ℕ} {ι : Type*}
    (s : Finset ι) (c P : ι → MvPolynomial (Fin n) ℂ)
    (hnonconst : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℂ, P i - P j ≠ MvPolynomial.C a)
    (hsum : ∀ z : Fin n → ℂ,
      ∑ i ∈ s, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i)) = 0) :
    ∀ i ∈ s, c i = 0 :=
  Complex.eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero s hnonconst hsum

/-- **Equivalence-class grouping for multivariate exponential-polynomial sums**:
if `∑ i ∈ s, eval z (c i) * exp (eval z (P i)) = 0` everywhere, then for any `i₀ ∈ s` the partial
sum over the class `{i ∈ s | ∃ a : ℂ, P i - P i₀ = C a}` vanishes identically. -/
theorem sum_mul_cexp_const_diff_eq_zero {n : ℕ} {ι : Type*}
    (s : Finset ι) (c P : ι → MvPolynomial (Fin n) ℂ)
    (hsum : ∀ z : Fin n → ℂ,
      ∑ i ∈ s, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i)) = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∀ z : Fin n → ℂ,
      ∑ i ∈ (by classical exact s.filter fun i ↦ ∃ a : ℂ, P i - P i₀ = MvPolynomial.C a),
        MvPolynomial.eval z (c i) *
          Complex.exp (MvPolynomial.eval z (P i) - MvPolynomial.eval z (P i₀)) = 0 := by
  classical
  let _ := hi₀
  intro z
  have h := congrArg (· * Complex.exp (-MvPolynomial.eval z (P i₀)))
    (Complex.sum_eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero_of_mem_iff hsum i₀
      (fun _ ↦ Finset.mem_filter) z)
  rw [zero_mul, Finset.sum_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add, ← sub_eq_add_neg]

/-- If an exponential-polynomial sum vanishes identically and `P i₀` differs by a non-constant
polynomial from every `P j` (`j ∈ s \ {i₀}`), then `c i₀ = 0`. -/
theorem coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated {n : ℕ} {ι : Type*}
    (s : Finset ι) (c P : ι → MvPolynomial (Fin n) ℂ)
    (hsum : ∀ z : Fin n → ℂ,
      ∑ i ∈ s, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i)) = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hiso : ∀ j ∈ s, j ≠ i₀ → ∀ a : ℂ, P j - P i₀ ≠ MvPolynomial.C a) :
    c i₀ = 0 := by
  classical
  have hfilt : s.filter (fun i ↦ ∃ a : ℂ, P i - P i₀ = MvPolynomial.C a) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, a, ha⟩
      by_contra hne
      exact hiso i hi hne a ha
    · rintro rfl
      exact ⟨hi₀, 0, by simp⟩
  have hgrp := sum_mul_cexp_const_diff_eq_zero s c P hsum hi₀
  simp_rw [hfilt, Finset.sum_singleton, sub_self, Complex.exp_zero, mul_one] at hgrp
  exact MvPolynomial.funext hgrp

/-- An exponential-polynomial sum with pairwise non-constant exponent differences and at least one
nonzero coefficient on a non-constant exponent is transcendental entire. -/
theorem isTranscendentalEntireOn_sum_cexp {n : ℕ} {ι : Type*}
    (s : Finset ι) (c P : ι → MvPolynomial (Fin n) ℂ)
    (hnonconst : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℂ, P i - P j ≠ MvPolynomial.C a)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hc₀ : c i₀ ≠ 0) (hP₀ : ∀ a : ℂ, P i₀ ≠ MvPolynomial.C a) :
    Complex.IsTranscendentalEntireOn
      (fun z : Fin n → ℂ ↦
        ∑ i ∈ s, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i))) := by
  classical
  refine ⟨fun z ↦ DifferentiableAt.fun_sum fun i _ ↦ ?_, fun Q hQ ↦ ?_⟩
  · exact ((MvPolynomial.differentiable_eval (c i)) z).mul
      ((MvPolynomial.differentiable_eval (P i) z).cexp)
  · let c' : Option ι → MvPolynomial (Fin n) ℂ := fun o ↦ Option.elim o (-Q) c
    let P' : Option ι → MvPolynomial (Fin n) ℂ := fun o ↦ Option.elim o 0 P
    let s' : Finset (Option ι) := insert none (s.image some)
    have hsum' : ∀ z : Fin n → ℂ,
        ∑ o ∈ s', MvPolynomial.eval z (c' o) * Complex.exp (MvPolynomial.eval z (P' o)) = 0 := by
      intro z
      have hnone : none ∉ s.image some := by simp
      rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      have hz := congrFun hQ z
      simp only [c', P', Option.elim_none, Option.elim_some, map_neg, map_zero,
        Complex.exp_zero, mul_one]
      rw [hz, neg_add_cancel]
    have hc_zero := coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated s' c' P' hsum'
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi₀)) ?_
    · exact hc₀ hc_zero
    · intro o ho hne a ha
      rcases o with _ | j
      · simp only [P', Option.elim_none, Option.elim_some, zero_sub] at ha
        exact hP₀ (-a) (by rw [← neg_neg (P i₀), ha, map_neg])
      · have hj : j ∈ s := by
          rcases Finset.mem_insert.mp ho with h | h
          · cases h
          · obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp h
            exact Option.some.inj hkj ▸ hk
        exact hnonconst j hj i₀ hi₀ (fun h ↦ hne (congrArg some h)) a ha

/-- A nonzero constant multiple of `exp (eval · P)` with non-constant `P` is transcendental
entire. -/
theorem isTranscendentalEntireOn_const_mul_cexp {n : ℕ} {a : ℂ} (ha : a ≠ 0)
    {P : MvPolynomial (Fin n) ℂ} (hP : ∀ c : ℂ, P ≠ MvPolynomial.C c) :
    Complex.IsTranscendentalEntireOn
      (fun z : Fin n → ℂ ↦ a * Complex.exp (MvPolynomial.eval z P)) := by
  have h := isTranscendentalEntireOn_sum_cexp ({()} : Finset Unit)
    (fun _ ↦ MvPolynomial.C a) (fun _ ↦ P) (by simp) (Finset.mem_singleton_self ())
    (by simpa using ha) hP
  simpa using h

/-- A sum `a₁ * exp (eval · P₁) + a₂ * exp (eval · P₂)` with `a₁ ≠ 0`, `a₂ ≠ 0`, `P₁`
non-constant, and `P₁ - P₂` non-constant is transcendental entire. -/
theorem isTranscendentalEntireOn_two_cexp {n : ℕ} {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0)
    {P₁ P₂ : MvPolynomial (Fin n) ℂ} (hP₁ : ∀ c : ℂ, P₁ ≠ MvPolynomial.C c)
    (hdiff : ∀ c : ℂ, P₁ - P₂ ≠ MvPolynomial.C c) :
    Complex.IsTranscendentalEntireOn
      (fun z : Fin n → ℂ ↦ a₁ * Complex.exp (MvPolynomial.eval z P₁) +
        a₂ * Complex.exp (MvPolynomial.eval z P₂)) := by
  let c : Bool → MvPolynomial (Fin n) ℂ :=
    fun b ↦ if b then MvPolynomial.C a₁ else MvPolynomial.C a₂
  let P : Bool → MvPolynomial (Fin n) ℂ := fun b ↦ if b then P₁ else P₂
  have hnc : ∀ i ∈ (Finset.univ : Finset Bool), ∀ j ∈ (Finset.univ : Finset Bool),
      i ≠ j → ∀ a : ℂ, P i - P j ≠ MvPolynomial.C a := by
    intro i _ j _ hij a ha
    cases i <;> cases j
    · exact hij rfl
    · exact hdiff (-a) (by simpa [P, neg_sub] using congrArg Neg.neg ha)
    · exact hdiff a (by simpa [P] using ha)
    · exact hij rfl
  have h := isTranscendentalEntireOn_sum_cexp (Finset.univ : Finset Bool) c P hnc
    (Finset.mem_univ true) (by simpa [c] using ha₁) (by simpa [P] using hP₁)
  simpa [c, P, Fintype.sum_bool] using h

/-! ### Section 2: Periodic and Difference Polynomial Rigidity -/

/-- If a multivariate polynomial `P` satisfies `P(z + m • c) - P(z) = η` (`c ≠ 0`, `1 ≤ m`), then
`P(z) = (∑ i, a i * z i) + Φ(z)` for some `a : Fin n → ℂ` and `c`-periodic polynomial `Φ`. -/
theorem exists_linear_add_periodic_of_shift_sub_eq_const {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    {c : Fin n → ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) {η : ℂ}
    (hshift : ∀ z : Fin n → ℂ,
      MvPolynomial.eval (z + (m : ℂ) • c) P - MvPolynomial.eval z P = η) :
    ∃ (a : Fin n → ℂ) (Φ : MvPolynomial (Fin n) ℂ),
      (∀ z : Fin n → ℂ, MvPolynomial.eval (z + c) Φ = MvPolynomial.eval z Φ) ∧
      ∀ z : Fin n → ℂ,
        MvPolynomial.eval z P = (∑ i : Fin n, a i * z i) + MvPolynomial.eval z Φ := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  obtain ⟨a, Φ, hΦ, _, hP⟩ :=
    (MvPolynomial.forall_eval_add_sub_eval_eq_iff (smul_ne_zero hm0 hc)).mp hshift
  refine ⟨a, Φ, MvPolynomial.isShiftInvariant_iff_forall_eval.mp
    ((MvPolynomial.isShiftInvariant_smul_iff hm0).mp hΦ), fun z ↦ ?_⟩
  simp [hP]

/-- A multivariate polynomial `P` satisfying `P(z + m • c) + P(z) = η` (`1 ≤ m`) is constant. -/
theorem eq_C_of_shift_add_eq_const {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (c : Fin n → ℂ) {m : ℕ} (hm : 1 ≤ m) {η : ℂ}
    (hshift : ∀ z : Fin n → ℂ,
      MvPolynomial.eval (z + (m : ℂ) • c) P + MvPolynomial.eval z P = η) :
    ∃ a : ℂ, P = MvPolynomial.C a := by
  let _ := hm
  have h2m : P.IsShiftInvariant (((2 * m : ℕ) : ℂ) • c) :=
    MvPolynomial.isShiftInvariant_iff_forall_eval.mpr fun z ↦ by
      have hadd : z + ((2 * m : ℕ) : ℂ) • c = (z + (m : ℂ) • c) + (m : ℂ) • c := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hadd]; linear_combination hshift (z + (m : ℂ) • c) - hshift z
  have hm_per : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + (m : ℂ) • c) P = MvPolynomial.eval z P :=
    fun z ↦ by
      have hsmul := MvPolynomial.isShiftInvariant_iff_forall_smul.mp h2m z (2 : ℂ)⁻¹
      have hvec : (2 : ℂ)⁻¹ • (((2 * m : ℕ) : ℂ) • c) = (m : ℂ) • c := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
      rwa [hvec] at hsmul
  refine ⟨η / 2, MvPolynomial.funext fun z ↦ ?_⟩
  rw [MvPolynomial.eval_C]; linear_combination (hshift z - hm_per z) / 2

private noncomputable def expPolyDerivStep (q c : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.derivative c + c * Polynomial.derivative q

private lemma iteratedDeriv_mul_cexp_eval (q c : Polynomial ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w ↦ c.eval w * Complex.exp (q.eval w)) z =
      ((expPolyDerivStep q)^[k] c).eval z * Complex.exp (q.eval z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iterate_succ_apply']
    have hfun : (iteratedDeriv k (fun w ↦ c.eval w * Complex.exp (q.eval w))) =
        fun w ↦ Polynomial.eval w ((expPolyDerivStep q)^[k] c) * Complex.exp (q.eval w) := by
      ext w; exact ih w
    rw [hfun]
    have hdc : HasDerivAt (fun w ↦ ((expPolyDerivStep q)^[k] c).eval w)
        ((Polynomial.derivative ((expPolyDerivStep q)^[k] c)).eval z) z :=
      ((expPolyDerivStep q)^[k] c).hasDerivAt z
    have hdq : HasDerivAt (fun w ↦ Complex.exp (q.eval w))
        (Complex.exp (q.eval z) * (Polynomial.derivative q).eval z) z :=
      (Complex.hasDerivAt_exp (q.eval z)).comp z (q.hasDerivAt z)
    rw [(hdc.fun_mul hdq).deriv, expPolyDerivStep]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]; ring

private lemma expPolyDerivStep_ne_zero_and_natDegree {q c : Polynomial ℂ}
    (hq : 1 ≤ q.natDegree) (hc : c ≠ 0) :
    expPolyDerivStep q c ≠ 0 ∧
      (expPolyDerivStep q c).natDegree = c.natDegree + (q.natDegree - 1) := by
  have hq'_ne : Polynomial.derivative q ≠ 0 := by
    intro h0
    have hC := Polynomial.eq_C_of_derivative_eq_zero h0
    have hdeg : q.natDegree = 0 := by rw [hC, Polynomial.natDegree_C]
    omega
  have hq'_deg : (Polynomial.derivative q).natDegree = q.natDegree - 1 := by
    rw [Polynomial.natDegree_derivative]
  have hmul_ne : c * Polynomial.derivative q ≠ 0 := mul_ne_zero hc hq'_ne
  have hmul_deg : (c * Polynomial.derivative q).natDegree = c.natDegree + (q.natDegree - 1) := by
    rw [Polynomial.natDegree_mul hc hq'_ne, hq'_deg]
  by_cases hc'_zero : Polynomial.derivative c = 0
  · refine ⟨by simpa [expPolyDerivStep, hc'_zero] using hmul_ne, ?_⟩
    simpa [expPolyDerivStep, hc'_zero] using hmul_deg
  · have hc_pos : 1 ≤ c.natDegree := by
      by_contra hlt; push Not at hlt
      have h0 : c.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hc'_zero
      exact hc'_zero rfl
    have hlt_deg :
        (Polynomial.derivative c).natDegree < (c * Polynomial.derivative q).natDegree := by
      rw [Polynomial.natDegree_derivative, hmul_deg]; omega
    refine ⟨?_, ?_⟩
    · intro h0
      have hdeg := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_deg
      change (expPolyDerivStep q c).natDegree = (c * Polynomial.derivative q).natDegree at hdeg
      rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    · exact (Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_deg).trans hmul_deg

private lemma iterate_expPolyDerivStep_ne_zero_and_natDegree {q c : Polynomial ℂ}
    (hq : 1 ≤ q.natDegree) (hc : c ≠ 0) (k : ℕ) :
    (expPolyDerivStep q)^[k] c ≠ 0 ∧
      ((expPolyDerivStep q)^[k] c).natDegree = c.natDegree + k * (q.natDegree - 1) := by
  induction k with
  | zero => simp [hc]
  | succ k ih =>
    rw [iterate_succ_apply']
    obtain ⟨hne, hdeg⟩ := expPolyDerivStep_ne_zero_and_natDegree hq ih.1
    refine ⟨hne, ?_⟩
    rw [hdeg, ih.2, Nat.succ_mul]; omega


/-- **Partial differential rigidity for bivariate exponential polynomials**: if `1 ≤ k` and
`(partialDeriv 0)^[k] (exp ∘ eval · P) = C • (exp ∘ eval · P)`, then `P` is affine in `z 0`:
`P(z) = a₀ * z 0 + Q(z 1)` with `a₀ ^ k = C`. -/
theorem eq_affine_finTwo_of_iterate_partialDeriv_cexp {k : ℕ} (hk : 1 ≤ k)
    (P : MvPolynomial (Fin 2) ℂ) (C : ℂ)
    (hpd : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[k] (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z =
        C * Complex.exp (MvPolynomial.eval z P)) :
    ∃ (a₀ : ℂ) (Q : Polynomial ℂ), a₀ ^ k = C ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = a₀ * z 0 + Q.eval (z 1) := by
  let R : MvPolynomial (Fin 2) ℂ := MvPolynomial.pderiv 0 P
  have hiter_cexp : ∀ z₁ : ℂ, ∀ w : ℂ,
      iteratedDeriv k (fun s : ℂ ↦ Complex.exp (MvPolynomial.eval ![s, z₁] P)) w =
        ((TauCeti.partialDeriv 0)^[k] (fun u ↦ Complex.exp (MvPolynomial.eval u P))) ![w, z₁] := by
    intro z₁
    have hgen : ∀ j : ℕ, ∀ w : ℂ,
        iteratedDeriv j (fun s : ℂ ↦ Complex.exp (MvPolynomial.eval ![s, z₁] P)) w =
          ((TauCeti.partialDeriv 0)^[j]
            (fun u ↦ Complex.exp (MvPolynomial.eval u P))) ![w, z₁] := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro w
        have hdiff_exp : Differentiable ℂ
            (fun u : Fin 2 → ℂ ↦ Complex.exp (MvPolynomial.eval u P)) :=
          (MvPolynomial.differentiable_eval P).cexp
        rw [iteratedDeriv_succ, iterate_succ_apply',
          TauCeti.partialDeriv_eq_deriv_update
            (TauCeti.differentiable_iterate_partialDeriv hdiff_exp 0 j _) 0]
        simp only [Matrix.cons_val_zero]
        congr 1
        ext s
        have hupd : Function.update ![w, z₁] 0 s = ![s, z₁] := by
          ext i; fin_cases i <;> simp
        rw [hupd, ih s]
    exact hgen k
  have hR_pow : ∀ z : Fin 2 → ℂ, (MvPolynomial.eval z R) ^ k = C := by
    intro z
    let q : Polynomial ℂ := MvPolynomial.mvToLine ![0, z 1] ![1, 0] P
    have hq_eval : ∀ s : ℂ, q.eval s = MvPolynomial.eval ![s, z 1] P := fun s ↦ by
      rw [MvPolynomial.eval_mvToLine]
      exact congrArg (fun v ↦ MvPolynomial.eval v P) (by ext i; fin_cases i <;> simp)
    have hstep_C : (expPolyDerivStep q)^[k] 1 = Polynomial.C C := by
      apply Polynomial.funext
      intro w
      have h1 := iteratedDeriv_mul_cexp_eval q 1 k w
      simp only [Polynomial.eval_one, one_mul] at h1
      have h2 := hiter_cexp (z 1) w
      have hfn : (fun s : ℂ ↦ Complex.exp (Polynomial.eval s q)) =
          fun s : ℂ ↦ Complex.exp (MvPolynomial.eval ![s, z 1] P) := by
        ext s
        exact congrArg Complex.exp (hq_eval s)
      rw [hfn, h2, hpd ![w, z 1], ← hq_eval w] at h1
      have hmul := mul_right_cancel₀ (Complex.exp_ne_zero (q.eval w)) h1.symm
      simpa using hmul
    have hq_deg : q.natDegree ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : 1 ≤ q.natDegree := by omega
      have hnd := (iterate_expPolyDerivStep_ne_zero_and_natDegree h1 one_ne_zero k).2
      rw [hstep_C, Polynomial.natDegree_C, Polynomial.natDegree_one, zero_add] at hnd
      have : k * (q.natDegree - 1) = 0 := hnd.symm
      rcases mul_eq_zero.mp this with hk0 | hq0
      · omega
      · omega
    have hq_aff : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq_deg]
      ring
    have hq_deriv : Polynomial.derivative q = Polynomial.C (q.coeff 1) := by
      rw [hq_aff]
      simp
    have hstep_eval :
        ∀ j : ℕ, (expPolyDerivStep q)^[j] 1 = Polynomial.C ((q.coeff 1) ^ j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iterate_succ_apply', ih, expPolyDerivStep, Polynomial.derivative_C,
          zero_add, hq_deriv, ← map_mul, pow_succ]
    have hcoeff_pow : (q.coeff 1) ^ k = C := by
      have := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) (hstep_eval k)
      rw [hstep_C, Polynomial.eval_C, Polynomial.eval_C] at this
      exact this.symm
    have hderiv_R : deriv (fun w : ℂ ↦ MvPolynomial.eval (Function.update z 0 w) P) (z 0) =
        MvPolynomial.eval z R := by
      have h := (MvPolynomial.hasDerivAt_eval_update P z 0 (z 0)).deriv
      rw [Function.update_eq_self] at h
      exact h
    have hline_eq : (fun w : ℂ ↦ MvPolynomial.eval (Function.update z 0 w) P) = q.eval := by
      ext w
      rw [hq_eval w]
      have hvec : Function.update z 0 w = ![w, z 1] := by
        ext i
        fin_cases i <;> simp
      rw [hvec]
    have hq_d : deriv q.eval (z 0) = q.coeff 1 := by
      rw [hq_aff]
      simp
    rw [← hderiv_R, hline_eq, hq_d]
    exact hcoeff_pow
  have hR_const : ∃ a₀ : ℂ, R = MvPolynomial.C a₀ := by
    refine ⟨MvPolynomial.eval 0 R, MvPolynomial.funext fun z ↦ ?_⟩
    let r0 : Polynomial ℂ := MvPolynomial.mvToLine 0 z R
    have hr0_eval : ∀ t : ℂ, r0.eval t = MvPolynomial.eval (t • z) R := fun t ↦ by
      simp [r0]
    have hr0_pow : r0 ^ k = Polynomial.C C := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_pow, hr0_eval t, Polynomial.eval_C]
      exact hR_pow (t • z)
    have hr0_deg : r0.natDegree = 0 := by
      by_cases hC0 : C = 0
      · have hr0_0 : r0 ^ k = 0 := by simpa [hC0] using hr0_pow
        have := eq_zero_of_pow_eq_zero hr0_0
        simp [this]
      · have hr0_ne : r0 ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by omega)] at hr0_pow
          have h00 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hr0_pow
          simp at h00
          exact hC0 h00.symm
        have hdeg_pow : ∀ m : ℕ, (r0 ^ m).natDegree = m * r0.natDegree := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rcases eq_or_ne m 0 with rfl | hm0
            · simp
            · rw [pow_succ', Polynomial.natDegree_mul hr0_ne (pow_ne_zero m hr0_ne), ih]
              ring
        have hk_deg := hdeg_pow k
        rw [hr0_pow, Polynomial.natDegree_C] at hk_deg
        rcases mul_eq_zero.mp hk_deg.symm with hk0 | hd0
        · omega
        · exact hd0
    have heq := Polynomial.eq_C_of_natDegree_eq_zero hr0_deg
    have h1 := congrArg (fun p : Polynomial ℂ ↦ p.eval 1) heq
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) heq
    rw [hr0_eval 1, one_smul] at h1
    rw [hr0_eval 0, zero_smul] at h0
    rw [h1, h0, MvPolynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C]
  obtain ⟨a₀, ha₀⟩ := hR_const
  let Q : Polynomial ℂ := MvPolynomial.mvToLine 0 ![0, 1] P
  have hQ_eval : ∀ w : ℂ, Q.eval w = MvPolynomial.eval ![0, w] P := fun w ↦ by
    rw [MvPolynomial.eval_mvToLine]
    exact congrArg (fun v ↦ MvPolynomial.eval v P) (by ext i; fin_cases i <;> simp)
  refine ⟨a₀, Q, ?_, fun z ↦ ?_⟩
  · have h := hR_pow 0
    rw [ha₀, MvPolynomial.eval_C] at h
    exact h
  · let g : ℂ → ℂ := fun x ↦ MvPolynomial.eval ![x, z 1] P - a₀ * x
    have hg_diff : Differentiable ℂ g := by
      have harg : Differentiable ℂ (fun x : ℂ ↦ ![x, z 1]) :=
        differentiable_pi.2 fun i ↦ by fin_cases i <;> simp
      exact ((MvPolynomial.differentiable_eval P).comp harg).sub (differentiable_id.const_mul a₀)
    have hg_deriv : ∀ x : ℂ, deriv g x = 0 := fun x ↦ by
      have h1 := MvPolynomial.hasDerivAt_eval_update P ![x, z 1] 0 x
      have hupd_eq : (fun w : ℂ ↦ MvPolynomial.eval (Function.update ![x, z 1] 0 w) P) =
          fun w : ℂ ↦ MvPolynomial.eval ![w, z 1] P := by
        ext w
        have hvec : Function.update ![x, z 1] 0 w = ![w, z 1] := by
          ext i
          fin_cases i <;> simp
        rw [hvec]
      rw [hupd_eq] at h1
      have h2 : HasDerivAt (fun w : ℂ ↦ a₀ * w) a₀ x := by
        simpa using (hasDerivAt_id x).const_mul a₀
      have hsub := h1.sub h2
      have hR_x : MvPolynomial.eval (Function.update ![x, z 1] 0 x) R = a₀ := by
        rw [ha₀, MvPolynomial.eval_C]
      rw [hR_x, sub_self] at hsub
      exact hsub.deriv
    have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv (z 0) 0
    have h0_eq : g 0 = Q.eval (z 1) := by simp [g, hQ_eval]
    have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    have hgz : g (z 0) = MvPolynomial.eval z P - a₀ * z 0 := by simp [g, hz_eq]
    rw [hgz, h0_eq] at hconst
    linear_combination hconst

/-- Combined partial-differential and difference rigidity on `Fin 2 → ℂ`: if `1 ≤ k`, `1 ≤ m`,
`(partialDeriv 0)^[k] (exp ∘ eval · P) = C • (exp ∘ eval · P)`, and `P(z + m • c) - P(z) = η`,
then `P(z) = a₀ * z 0 + a₁ * z 1 + Φ₁(z 1)` where `a₀ ^ k = C`, `Φ₁(w + c 1) = Φ₁(w)`, and
`Φ₁` is constant whenever `c 1 ≠ 0`. -/
theorem eq_affine_add_periodic_finTwo_of_iterate_partialDeriv_cexp_and_shift {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (P : MvPolynomial (Fin 2) ℂ) (C : ℂ) (c : Fin 2 → ℂ) (η : ℂ)
    (hpd : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[k] (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z =
        C * Complex.exp (MvPolynomial.eval z P))
    (hshift : ∀ z : Fin 2 → ℂ, MvPolynomial.eval (z + (m : ℂ) • c) P - MvPolynomial.eval z P = η) :
    ∃ (a₀ a₁ : ℂ) (Φ₁ : Polynomial ℂ), a₀ ^ k = C ∧
      (∀ w : ℂ, Φ₁.eval (w + c 1) = Φ₁.eval w) ∧
      (c 1 ≠ 0 → ∀ w : ℂ, Φ₁.eval w = Φ₁.eval 0) ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = a₀ * z 0 + a₁ * z 1 + Φ₁.eval (z 1) := by
  obtain ⟨a₀, Q, ha₀, hPQ⟩ := eq_affine_finTwo_of_iterate_partialDeriv_cexp hk P C hpd
  have hQ_shift : ∀ w : ℂ, Q.eval (w + (m : ℂ) * c 1) - Q.eval w = η - a₀ * ((m : ℂ) * c 0) := by
    intro w
    have hadd : ![0, w] + (m : ℂ) • c = ![0 + (m : ℂ) * c 0, w + (m : ℂ) * c 1] := by
      ext i; fin_cases i <;> simp [smul_eq_mul]
    have h0 := hshift ![0, w]
    rw [hadd, hPQ, hPQ] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at h0
    linear_combination h0
  by_cases hc1 : c 1 = 0
  · refine ⟨a₀, 0, Q, ha₀, fun w ↦ by simp [hc1], fun hne ↦ absurd hc1 hne, fun z ↦ ?_⟩
    rw [hPQ z]
    ring
  · have hmc1 : (m : ℂ) * c 1 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc1
    obtain ⟨a₁, b, hQ_lin⟩ := Polynomial.eq_linear_of_shift_sub_eq_const Q hmc1 hQ_shift
    refine ⟨a₀, a₁, Polynomial.C b, ha₀, fun _ ↦ by simp, fun _ _ ↦ by simp, fun z ↦ ?_⟩
    rw [hPQ z, hQ_lin]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

end MvPolynomial

/-! ### Section 3: Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- The iterated exponential `z ↦ exp (exp (z 0))` does not have finite growth order on
`Fin 1 → ℂ`, showing that finite order is not preserved by arbitrary composition. -/
theorem Complex.not_isFiniteOrderOn_cexp_cexp :
    ¬ Complex.IsFiniteOrderOn (fun z : Fin 1 → ℂ ↦ Complex.exp (Complex.exp (z 0))) := by
  intro h
  have hslice := h.line_slice 0 (fun _ ↦ 1)
  have heq : (fun t : ℂ ↦ Complex.exp (Complex.exp ((0 + t • fun _ : Fin 1 ↦ (1 : ℂ)) 0))) =
      fun t : ℂ ↦ Complex.exp (Complex.exp t) := by
    ext t; simp
  rw [heq] at hslice
  exact TauCeti.not_isFiniteOrder_cexp_cexp hslice

/-- The zero-freeness hypothesis is sharp in
`Differentiable.exists_eq_cexp_mvPolynomial_of_ne_zero`: the coordinate projection `z ↦ z 0` is
entire of finite order on `Fin 2 → ℂ` without being the exponential of a polynomial. -/
theorem Complex.not_exists_eq_cexp_mvPolynomial_without_ne_zero :
    ¬ ∃ P : MvPolynomial (Fin 2) ℂ,
      ∀ z : Fin 2 → ℂ, z 0 = Complex.exp (MvPolynomial.eval z P) := by
  rintro ⟨P, hP⟩
  exact Complex.exp_ne_zero (MvPolynomial.eval 0 P) (hP 0).symm

/-- Non-constancy of `c`-periodic polynomials in dimension `n ≥ 2`: for `c = ![1, 1]`, the
polynomial `(X 0 - X 1) ^ 2` is non-constant and invariant under translation by `c`. -/
theorem MvPolynomial.exists_nonconst_periodic_mvPolynomial_finTwo :
    ∃ Φ : MvPolynomial (Fin 2) ℂ, (∀ a : ℂ, Φ ≠ MvPolynomial.C a) ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval (z + ![1, 1]) Φ = MvPolynomial.eval z Φ := by
  refine ⟨(MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2, fun a ha ↦ ?_, fun z ↦ ?_⟩
  · have h0 := congrArg (MvPolynomial.eval ![0, 0]) ha
    have h1 := congrArg (MvPolynomial.eval ![1, 0]) ha
    simp only [map_pow, map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, MvPolynomial.eval_C,
      sub_zero, one_pow] at h0 h1
    rw [← h0] at h1
    norm_num at h1
  · simp only [map_pow, map_sub, MvPolynomial.eval_X, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

end Witnesses
