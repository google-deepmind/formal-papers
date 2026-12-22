module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Differential Algebraicity and Differential Transcendence over `ℂ(z)`

This module formulates differential algebraicity and differential transcendence over `ℂ(z)` for
complex functions `f : ℂ → ℂ` on subsets `U ⊆ ℂ`, establishes subset monotonicity, local
congruence on open sets, and equivalent characterizations over `Polynomial ℂ` and `RatFunc ℂ`, and
proves that rational multiples of polynomial exponentials `(P(z) / H(z)) exp(Q(z))` (and in
particular polynomials and `Complex.exp`) are differentially algebraic.

## Main declarations

* `Complex.IsDiffAlgOn`, `Complex.IsDiffTransOn`: differential algebraicity and transcendence over
  `ℂ(z)` on `U : Set ℂ`, with `Complex.isDiffAlgOn_def`, `Complex.isDiffTransOn_def`,
  `Complex.isDiffTransOn_iff_not_isDiffAlgOn`, `Complex.isDiffAlgOn_iff_not_isDiffTransOn`,
  `Complex.isDiffTransOn_iff_totalDegree_ne_zero`, `Complex.IsDiffAlgOn.mono`,
  `Complex.IsDiffTransOn.mono`, `Complex.IsDiffAlgOn.congr_of_eqOn`, and
  `Complex.IsDiffTransOn.congr_of_eqOn`.
* `Complex.isDiffAlgOn_iff_exists_mvPolynomial_polynomial`,
  `Complex.isDiffAlgOn_iff_exists_mvPolynomial_ratFunc`: equivalences with differential polynomial
  identities over `Polynomial ℂ` and `RatFunc ℂ`.
* `Complex.isDiffAlgOn_of_eq_rat_mul_cexp`, `Complex.isDiffAlgOn_rat_mul_cexp`,
  `Complex.isDiffAlgOn_eval_polynomial`, `Complex.isDiffAlgOn_cexp`,
  `Complex.not_isDiffTransOn_cexp`: rational multiples of polynomial exponentials are
  differentially algebraic.

## References

* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Polynomial

namespace Complex

/-! ### Differential algebraicity and differential transcendence over `ℂ(z)` -/

/-- A function `f : ℂ → ℂ` is *differentially algebraic* on `U : Set ℂ` over `ℂ(z)` if there exist
`n : ℕ` and a nonzero polynomial `P ∈ ℂ[X, Y_0, …, Y_n]` such that `P(z, f(z), …, f^{(n)}(z)) = 0`
for all `z ∈ U`. -/
def IsDiffAlgOn (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ), P ≠ 0 ∧
    ∀ z ∈ U, MvPolynomial.eval (Option.elim' z fun k : Fin (n + 1) ↦ iteratedDeriv k.val f z) P = 0

/-- A function `f : ℂ → ℂ` is *differentially transcendental* on `U : Set ℂ` over `ℂ(z)` if no
nonzero polynomial `P ∈ ℂ[X, Y_0, …, Y_n]` vanishes identically on `(z, f(z), …, f^{(n)}(z))` for
`z ∈ U`. -/
def IsDiffTransOn (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ), P ≠ 0 →
    ∃ z ∈ U, MvPolynomial.eval (Option.elim' z fun k : Fin (n + 1) ↦ iteratedDeriv k.val f z) P ≠ 0

/-- Definitional unfolding of `Complex.IsDiffAlgOn`. -/
theorem isDiffAlgOn_def (U : Set ℂ) (f : ℂ → ℂ) :
    IsDiffAlgOn U f ↔ ∃ (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ), P ≠ 0 ∧
      ∀ z ∈ U,
        MvPolynomial.eval (Option.elim' z fun k : Fin (n + 1) ↦ iteratedDeriv k.val f z) P = 0 :=
  Iff.rfl

/-- Definitional unfolding of `Complex.IsDiffTransOn`. -/
theorem isDiffTransOn_def (U : Set ℂ) (f : ℂ → ℂ) :
    IsDiffTransOn U f ↔ ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ), P ≠ 0 →
      ∃ z ∈ U,
        MvPolynomial.eval (Option.elim' z fun k : Fin (n + 1) ↦ iteratedDeriv k.val f z) P ≠ 0 :=
  Iff.rfl

/-- `Complex.IsDiffTransOn` is the negation of `Complex.IsDiffAlgOn`. -/
@[simp, grind =]
theorem isDiffTransOn_iff_not_isDiffAlgOn {U : Set ℂ} {f : ℂ → ℂ} :
    IsDiffTransOn U f ↔ ¬ IsDiffAlgOn U f := by simp [isDiffTransOn_def, isDiffAlgOn_def]

/-- `Complex.IsDiffAlgOn` is the negation of `Complex.IsDiffTransOn`. -/
theorem isDiffAlgOn_iff_not_isDiffTransOn {U : Set ℂ} {f : ℂ → ℂ} :
    IsDiffAlgOn U f ↔ ¬ IsDiffTransOn U f := by rw [isDiffTransOn_iff_not_isDiffAlgOn, not_not]

/-- On a nonempty set `U`, differential transcendence against all nonzero polynomials is equivalent
to differential transcendence against all nonconstant polynomials. -/
theorem isDiffTransOn_iff_totalDegree_ne_zero {U : Set ℂ} (hU : U.Nonempty) {f : ℂ → ℂ} :
    IsDiffTransOn U f ↔
      ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ), P.totalDegree ≠ 0 →
        ∃ z ∈ U,
          MvPolynomial.eval (Option.elim' z fun k : Fin (n + 1) ↦ iteratedDeriv k.val f z) P ≠
            0 := by
  refine ⟨fun h n P hd ↦ h n P fun h0 ↦ hd (h0 ▸ MvPolynomial.totalDegree_zero), fun h n P hP ↦ ?_⟩
  by_cases hd : P.totalDegree = 0
  · obtain ⟨z₀, hz₀⟩ := hU; refine ⟨z₀, hz₀, fun hc ↦ hP ?_⟩
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
    rw [hC, MvPolynomial.eval_C] at hc; rw [hC, hc, map_zero]
  · exact h n P hd

/-- Differential algebraicity restricts to subsets. -/
theorem IsDiffAlgOn.mono {U V : Set ℂ} {f : ℂ → ℂ} (hf : IsDiffAlgOn U f) (hVU : V ⊆ U) :
    IsDiffAlgOn V f := let ⟨n, P, hP, hvan⟩ := hf; ⟨n, P, hP, fun z hz ↦ hvan z (hVU hz)⟩

/-- Differential transcendence extends to supersets. -/
theorem IsDiffTransOn.mono {U V : Set ℂ} {f : ℂ → ℂ} (hf : IsDiffTransOn V f) (hVU : V ⊆ U) :
    IsDiffTransOn U f := by
  rw [isDiffTransOn_iff_not_isDiffAlgOn] at hf ⊢; exact fun h ↦ hf (h.mono hVU)

/-- Differential algebraicity on an open set depends only on the values on that set. -/
theorem IsDiffAlgOn.congr_of_eqOn {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hfg : Set.EqOn f g U) (hf : IsDiffAlgOn U f) : IsDiffAlgOn U g := by
  obtain ⟨n, P, hP, hvan⟩ := hf; refine ⟨n, P, hP, fun z hz ↦ ?_⟩
  have hev : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, hfg⟩
  have hiter : ∀ k : Fin (n + 1), iteratedDeriv k.val g z = iteratedDeriv k.val f z := fun k ↦
    (hev.symm.iteratedDeriv k.val).eq_of_nhds
  simpa [hiter] using hvan z hz

/-- Differential transcendence on an open set depends only on the values on that set. -/
theorem IsDiffTransOn.congr_of_eqOn {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hfg : Set.EqOn f g U) (hf : IsDiffTransOn U f) : IsDiffTransOn U g := by
  rw [isDiffTransOn_iff_not_isDiffAlgOn] at hf ⊢; exact fun hg ↦ hf (hg.congr_of_eqOn hU hfg.symm)

/-! ### Equivalences over `Polynomial ℂ` and `RatFunc ℂ` -/

private theorem eval_optionEquivRight_symm {n : ℕ} (z : ℂ) (v : Fin (n + 1) → ℂ)
    (Q : MvPolynomial (Fin (n + 1)) (Polynomial ℂ)) :
    MvPolynomial.eval (Option.elim' z v)
      ((MvPolynomial.optionEquivRight ℂ (Fin (n + 1))).symm Q) =
      MvPolynomial.eval₂ (Polynomial.evalRingHom z) v Q := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.optionEquivRight_symm_apply, MvPolynomial.aevalTower_C, MvPolynomial.eval₂_C,
      Polynomial.coe_evalRingHom]
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
    | monomial k a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
  | add a b ha hb => rw [map_add, map_add, MvPolynomial.eval₂_add, ha, hb]
  | mul_X Q k hQ =>
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hQ]
    congr 1; simp [MvPolynomial.optionEquivRight]

/-- Differential algebraicity on `U` is equivalent to vanishing of a nonzero polynomial in
`MvPolynomial (Fin (n + 1)) (Polynomial ℂ)`. -/
theorem isDiffAlgOn_iff_exists_mvPolynomial_polynomial {U : Set ℂ} {f : ℂ → ℂ} :
    IsDiffAlgOn U f ↔
      ∃ (n : ℕ) (Q : MvPolynomial (Fin (n + 1)) (Polynomial ℂ)), Q ≠ 0 ∧
        ∀ z ∈ U,
          MvPolynomial.eval₂ (Polynomial.evalRingHom z)
            (fun k : Fin (n + 1) ↦ iteratedDeriv k.val f z) Q = 0 := by
  constructor
  · rintro ⟨n, P, hP, hvan⟩
    refine ⟨n, MvPolynomial.optionEquivRight ℂ (Fin (n + 1)) P,
      fun h0 ↦ hP ((MvPolynomial.optionEquivRight ℂ (Fin (n + 1))).injective (by simp [h0])),
      fun z hz ↦ ?_⟩
    rw [← eval_optionEquivRight_symm, AlgEquiv.symm_apply_apply]; exact hvan z hz
  · rintro ⟨n, Q, hQ, hvan⟩
    refine ⟨n, (MvPolynomial.optionEquivRight ℂ (Fin (n + 1))).symm Q,
      fun h0 ↦ hQ ((MvPolynomial.optionEquivRight ℂ (Fin (n + 1))).symm.injective (by simp [h0])),
      fun z hz ↦ ?_⟩
    rw [eval_optionEquivRight_symm]; exact hvan z hz

private theorem ratFunc_algebraMap_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p ≠ 0 := by
  rw [← map_zero (algebraMap (Polynomial ℂ) (RatFunc ℂ))]
  exact (RatFunc.algebraMap_injective ℂ).ne hp

private theorem clear_ratFunc_denoms {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) (RatFunc ℂ)) :
    ∃ (D : Polynomial ℂ) (P : MvPolynomial (Fin (n + 1)) (Polynomial ℂ)),
      D ≠ 0 ∧ (∀ z : ℂ, D.eval z ≠ 0 → ∀ d ∈ Q.support, (Q.coeff d).denom.eval z ≠ 0) ∧
      MvPolynomial.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P =
        MvPolynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) * Q ∧
      ∀ (z : ℂ) (v : Fin (n + 1) → ℂ), D.eval z ≠ 0 →
        MvPolynomial.eval₂ (Polynomial.evalRingHom z) v P =
          D.eval z * ∑ d ∈ Q.support,
            RatFunc.eval (RingHom.id ℂ) z (Q.coeff d) * d.prod fun k e ↦ v k ^ e := by
  classical
  let D : Polynomial ℂ := ∏ d ∈ Q.support, (Q.coeff d).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ RatFunc.denom_ne_zero _
  have hdvd : ∀ d ∈ Q.support, (Q.coeff d).denom ∣ D := fun _ hd ↦ Finset.dvd_prod_of_mem _ hd
  let q : (Fin (n + 1) →₀ ℕ) → Polynomial ℂ := fun d ↦
    if hd : d ∈ Q.support then (hdvd d hd).choose else 0
  have hq : ∀ d ∈ Q.support, D = (Q.coeff d).denom * q d := fun d hd ↦ by
    simp only [q, dite_eq_left hd]; exact (hdvd d hd).choose_spec
  let P : MvPolynomial (Fin (n + 1)) (Polynomial ℂ) :=
    ∑ d ∈ Q.support, MvPolynomial.monomial d ((Q.coeff d).num * q d)
  refine ⟨D, P, hD, fun z hz d hd h0 ↦ hz (by rw [hq d hd, Polynomial.eval_mul, h0, zero_mul]),
    ?_, ?_⟩
  · ext d; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases hd : d ∈ Q.support
    · have hc : P.coeff d = (Q.coeff d).num * q d := by
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single d (fun _ _ h ↦ ite_eq_right h.symm) (fun h ↦ False.elim (h hd)),
          ite_eq_left rfl]
      rw [hc, map_mul, hq d hd, map_mul]
      have hne := ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero (Q.coeff d))
      calc algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).num *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (q d)
          = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).denom *
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).num /
                algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).denom) *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (q d) := by rw [mul_div_cancel₀ _ hne]
        _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).denom *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (q d) * Q.coeff d := by
              rw [RatFunc.num_div_denom]; ring
    · have hc : P.coeff d = 0 := by
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h : d = b ↦ hd (h ▸ hb)
      rw [hc, MvPolynomial.notMem_support_iff.mp hd, map_zero, mul_zero]
  · intro z v hz; rw [MvPolynomial.eval₂_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.eval₂_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_mul]
    have hden : (Q.coeff d).denom.eval z ≠ 0 := fun h0 ↦
      hz (by rw [hq d hd, Polynomial.eval_mul, h0, zero_mul])
    have hev : RatFunc.eval (RingHom.id ℂ) z (Q.coeff d) =
        (Q.coeff d).num.eval z / (Q.coeff d).denom.eval z := rfl
    rw [hev, hq d hd, Polynomial.eval_mul]; field_simp [hden]

/-- Differential algebraicity on `U` is equivalent to vanishing of a nonzero polynomial in
`MvPolynomial (Fin (n + 1)) (RatFunc ℂ)` away from the poles of its coefficients. -/
theorem isDiffAlgOn_iff_exists_mvPolynomial_ratFunc {U : Set ℂ} {f : ℂ → ℂ} :
    IsDiffAlgOn U f ↔
      ∃ (n : ℕ) (Q : MvPolynomial (Fin (n + 1)) (RatFunc ℂ)), Q ≠ 0 ∧
        ∀ z ∈ U, (∀ d ∈ Q.support, (Q.coeff d).denom.eval z ≠ 0) →
          ∑ d ∈ Q.support, RatFunc.eval (RingHom.id ℂ) z (Q.coeff d) *
            d.prod (fun k e ↦ iteratedDeriv k.val f z ^ e) = 0 := by
  rw [isDiffAlgOn_iff_exists_mvPolynomial_polynomial]; constructor
  · rintro ⟨n, P, hP, hvan⟩
    let Q := MvPolynomial.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P
    refine ⟨n, Q, fun hQ ↦ hP (MvPolynomial.map_injective _ (RatFunc.algebraMap_injective ℂ)
      (by simpa [Q] using hQ)), fun z hz _ ↦ ?_⟩
    have hsupp : Q.support = P.support := by
      ext d; simp only [Q, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq]
      rw [← map_zero (algebraMap (Polynomial ℂ) (RatFunc ℂ)),
        (RatFunc.algebraMap_injective ℂ).eq_iff]
    rw [hsupp, ← hvan z hz, MvPolynomial.eval₂_eq']
    exact Finset.sum_congr rfl fun d _ ↦ by simp [Q, MvPolynomial.coeff_map, Polynomial.eval₂_id]
  · rintro ⟨n, Q, hQ, hvan⟩
    obtain ⟨D, P, hD, hD_den, hmap, heval⟩ := clear_ratFunc_denoms Q
    have hP : P ≠ 0 := fun h0 ↦ (mul_eq_zero.mp (by rw [← hmap, h0, map_zero])).elim
      (fun hc ↦ ratFunc_algebraMap_ne_zero hD (by simpa using congrArg (fun r ↦ r.coeff 0) hc)) hQ
    refine ⟨n, MvPolynomial.C D * P, mul_ne_zero (by simpa using hD) hP, fun z hz ↦ ?_⟩
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Polynomial.coe_evalRingHom]
    by_cases hDz : D.eval z = 0
    · rw [hDz, zero_mul]
    · rw [heval z _ hDz, hvan z hz (hD_den z hDz), mul_zero, mul_zero]

/-! ### Rational multiples of polynomial exponentials are differentially algebraic -/

/-- Any function on an open set `U` agreeing away from the roots of a nonzero polynomial `H` with
`(P(z) / H(z)) * exp (Q(z))` is differentially algebraic on `U`. -/
theorem isDiffAlgOn_of_eq_rat_mul_cexp {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    {P H Q : Polynomial ℂ} (hH : H ≠ 0)
    (hf : ∀ z ∈ U, H.eval z ≠ 0 → f z = (P.eval z / H.eval z) * Complex.exp (Q.eval z)) :
    IsDiffAlgOn U f := by
  rw [isDiffAlgOn_iff_exists_mvPolynomial_polynomial]
  by_cases hP : P = 0
  · refine ⟨0, MvPolynomial.C H * MvPolynomial.X 0,
      mul_ne_zero (by simpa using hH) (MvPolynomial.X_ne_zero 0), fun z hz ↦ ?_⟩
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      Polynomial.coe_evalRingHom, Fin.val_zero, iteratedDeriv_zero]
    by_cases hHz : H.eval z = 0
    · rw [hHz, zero_mul]
    · rw [hf z hz hHz, hP, Polynomial.eval_zero, zero_div, zero_mul, mul_zero]
  · let A : Polynomial ℂ := H * P * H
    let B : Polynomial ℂ := H * (Polynomial.derivative P * H - P * Polynomial.derivative H +
      P * H * Polynomial.derivative Q)
    let R : MvPolynomial (Fin 2) (Polynomial ℂ) :=
      MvPolynomial.C A * MvPolynomial.X 1 - MvPolynomial.C B * MvPolynomial.X 0
    have hR : R ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun r : MvPolynomial (Fin 2) (Polynomial ℂ) ↦
        r.coeff (Finsupp.single (1 : Fin 2) 1)) h0
      have hne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h; simp at this
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X, ite_eq_left rfl,
        ite_eq_right hne.symm, mul_one, mul_zero, sub_zero, AddMonoidAlgebra.coeff_zero] at hc
      exact mul_ne_zero (mul_ne_zero hH hP) hH hc
    refine ⟨1, R, hR, fun z hz ↦ ?_⟩
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X,
      Polynomial.coe_evalRingHom, Fin.val_one, iteratedDeriv_one, Fin.val_zero, iteratedDeriv_zero]
    by_cases hHz : H.eval z = 0
    · simp [A, B, hHz]
    · have hev : f =ᶠ[𝓝 z] fun w ↦ (P.eval w / H.eval w) * Complex.exp (Q.eval w) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,
          (hU.inter (isOpen_ne.preimage H.differentiable.continuous)).mem_nhds ⟨hz, hHz⟩,
          fun w hw ↦ hf w hw.1 hw.2⟩
      have hd : HasDerivAt (fun w ↦ (P.eval w / H.eval w) * Complex.exp (Q.eval w))
          (((Polynomial.derivative P).eval z * H.eval z -
              P.eval z * (Polynomial.derivative H).eval z) /
            (H.eval z) ^ 2 * Complex.exp (Q.eval z) +
            (P.eval z / H.eval z) * (Complex.exp (Q.eval z) * (Polynomial.derivative Q).eval z))
          z := ((P.hasDerivAt z).div (H.hasDerivAt z) hHz).mul (Q.hasDerivAt z).cexp
      rw [hev.deriv_eq, hd.deriv, hf z hz hHz]
      simp only [A, B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add]
      field_simp [hHz]; ring

/-- Every function of the form `z ↦ (P(z) / H(z)) * exp (Q(z))` (`H ≠ 0`) is differentially
algebraic on every subset `U ⊆ ℂ`. -/
theorem isDiffAlgOn_rat_mul_cexp (U : Set ℂ) (P H Q : Polynomial ℂ) (hH : H ≠ 0) :
    IsDiffAlgOn U fun z ↦ (P.eval z / H.eval z) * Complex.exp (Q.eval z) :=
  (isDiffAlgOn_of_eq_rat_mul_cexp isOpen_univ hH fun _ _ _ ↦ rfl).mono (Set.subset_univ U)

/-- Every complex polynomial function `z ↦ P.eval z` is differentially algebraic on every subset
`U ⊆ ℂ`. -/
theorem isDiffAlgOn_eval_polynomial (U : Set ℂ) (P : Polynomial ℂ) :
    IsDiffAlgOn U fun z ↦ P.eval z := by
  simpa using isDiffAlgOn_rat_mul_cexp U P 1 0 one_ne_zero

/-- `Complex.exp` is differentially algebraic on every subset of `ℂ`. -/
theorem isDiffAlgOn_cexp (U : Set ℂ) : IsDiffAlgOn U Complex.exp := by
  simpa using isDiffAlgOn_rat_mul_cexp U 1 1 Polynomial.X one_ne_zero

/-- `Complex.exp` is never differentially transcendental on any subset of `ℂ`. -/
theorem not_isDiffTransOn_cexp (U : Set ℂ) : ¬ IsDiffTransOn U Complex.exp := by
  simp [isDiffAlgOn_cexp]

end Complex
