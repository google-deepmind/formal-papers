/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.Polynomial.TruncatedPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import TauCeti.Analysis.Calculus.Taylor.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Analytic Taylor Jets in `TruncatedPolynomial ℝ n` and Smooth Jet-Invariance

This module realizes finite-order Taylor jets of real-valued and vector-valued functions in the
canonical truncated polynomial algebra `TruncatedPolynomial ℝ n := ℝ[ε]/(ε^(n+1))`, bridging
automatic-differentiation algebra with Mathlib's `iteratedDeriv` and `taylorWithinEval` and
`TauCeti`'s Lagrange remainder bounds:

1. **Univariate and vector Taylor jets**: `TaylorJet.taylorJet` and `TaylorJet.vecTaylorJet`,
   with `@[simp, grind =]` coefficient extraction, congruence under local equality, algebraic jet
   homomorphisms for constants, identity, sums, differences, negations, scalar multiples, products,
   powers, reciprocals and quotients (via `TruncatedPolynomial.invOfUnit` / `divOfUnit`),
   univariate and multivariate polynomials (`Polynomial.aeval`, `MvPolynomial.aeval`), truncation
   compatibility (`TruncatedPolynomial.truncMap`), polynomial evaluation bridges to
   `taylorWithinEval`, and quantitative remainder bounds via `TauCeti.abs_sub_taylorWithinEval_le`.
2. **Smooth composition and jet invariance**: vanishing of Taylor polynomials from little-$o$
   decay (`TaylorJet.taylorWithinEval_eq_zero_of_isLittleO`), invariance of `iteratedDeriv` up to
   order `n` under jet-equivalent compositions `F ∘ y`
   (`TaylorJet.iteratedDeriv_comp_eq_of_eq_jet`), smooth jet lifting `TaylorJet.smoothJetLift` and
   `TaylorJet.vecSmoothJetLift`, agreement with `MvPolynomial.aeval`, and truncation congruence
   (`TaylorJet.smoothJetLift_congr_truncMap`, `TaylorJet.vecSmoothJetLift_congr_truncMap`).

## Main declarations

* `TaylorJet.taylorJet`, `TaylorJet.vecTaylorJet`, `TaylorJet.taylorJet_def`,
  `TaylorJet.vecTaylorJet_def`, `TaylorJet.coeff_taylorJet`, `TaylorJet.coeff_taylorJet_of_le`,
  `TaylorJet.coeff_vecTaylorJet`, `TaylorJet.coeff_vecTaylorJet_of_le`.
* `TaylorJet.taylorJet_const`, `TaylorJet.taylorJet_id`, `TaylorJet.taylorJet_id_zero`,
  `TaylorJet.taylorJet_id_at_zero`, `TaylorJet.taylorJet_add`, `TaylorJet.taylorJet_neg`,
  `TaylorJet.taylorJet_sub`, `TaylorJet.taylorJet_smul`, `TaylorJet.taylorJet_mul`,
  `TaylorJet.taylorJet_pow`, `TaylorJet.taylorJet_inv`, `TaylorJet.taylorJet_div`,
  `TaylorJet.taylorJet_aeval_polynomial`, `TaylorJet.taylorJet_aeval_mvPolynomial`,
  `TaylorJet.truncMap_taylorJet`, `TaylorJet.truncMap_vecTaylorJet`.
* `TaylorJet.eval_taylorJet_sub_eq_taylorWithinEval`,
  `TaylorJet.eval_taylorJet_eq_taylorWithinEval`, `TaylorJet.taylorJet_eval`,
  `TaylorJet.abs_sub_eval_taylorJet_le`.
* `TaylorJet.contDiffAt_taylor_isLittleO_univ`, `TaylorJet.taylorWithinEval_eq_zero_of_isLittleO`,
  `TaylorJet.iteratedDeriv_comp_eq_of_eq_jet`, `TaylorJet.smoothJetLift`,
  `TaylorJet.vecSmoothJetLift`, `TaylorJet.smoothJetLift_mvPolynomial`,
  `TaylorJet.smoothJetLift_congr_truncMap`, `TaylorJet.vecSmoothJetLift_congr_truncMap`.

## References

* Marat S. Mukhametzhanov, *High Precision Differentiation Techniques for Data-Driven Solution
  of Nonlinear PDEs by Physics-Informed Neural Networks*, arXiv:2210.00518 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter PaperLib Set
open scoped ContDiff Nat Polynomial Topology

namespace TaylorJet

/-! ### 1. Univariate and Vector Taylor Jets in `TruncatedPolynomial ℝ n` -/

section TaylorJetCore

/-- The order-`n` Taylor jet of `f : ℝ → ℝ` at `t₀` in `TruncatedPolynomial ℝ n`, with
`k`-th coefficient `iteratedDeriv k f t₀ / k!` for `k ≤ n`. -/
noncomputable def taylorJet (n : ℕ) (f : ℝ → ℝ) (t₀ : ℝ) : TruncatedPolynomial ℝ n :=
  TruncatedPolynomial.ofCoeff (fun i ↦ iteratedDeriv (i : ℕ) f t₀ / ((i : ℕ)! : ℝ))

/-- Definitional characterization of `TaylorJet.taylorJet`. -/
theorem taylorJet_def (n : ℕ) (f : ℝ → ℝ) (t₀ : ℝ) :
    taylorJet n f t₀ =
      TruncatedPolynomial.ofCoeff (fun i ↦ iteratedDeriv (i : ℕ) f t₀ / ((i : ℕ)! : ℝ)) :=
  rfl

/-- Componentwise order-`n` Taylor jet of a vector-valued curve `f : ℝ → Fin m → ℝ` at `t₀`. -/
noncomputable def vecTaylorJet (n : ℕ) {m : ℕ} (f : ℝ → Fin m → ℝ) (t₀ : ℝ) (j : Fin m) :
    TruncatedPolynomial ℝ n :=
  taylorJet n (fun t ↦ f t j) t₀

/-- Definitional characterization of `TaylorJet.vecTaylorJet`. -/
theorem vecTaylorJet_def (n : ℕ) {m : ℕ} (f : ℝ → Fin m → ℝ) (t₀ : ℝ) (j : Fin m) :
    vecTaylorJet n f t₀ j = taylorJet n (fun t ↦ f t j) t₀ :=
  rfl

/-- Extracting the `k`-th coefficient of `taylorJet n f t₀` yields
`iteratedDeriv k f t₀ / k!` for `k ≤ n` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_taylorJet (k n : ℕ) (f : ℝ → ℝ) (t₀ : ℝ) :
    TruncatedPolynomial.coeff k (taylorJet n f t₀) =
      if k ≤ n then iteratedDeriv k f t₀ / (k ! : ℝ) else 0 := by
  rw [taylorJet_def, TruncatedPolynomial.coeff_ofCoeff]
  split_ifs with hk <;> rfl

/-- For `k ≤ n`, extracting the `k`-th coefficient of `taylorJet n f t₀` yields
`iteratedDeriv k f t₀ / k!`. -/
theorem coeff_taylorJet_of_le {k n : ℕ} (hk : k ≤ n) (f : ℝ → ℝ) (t₀ : ℝ) :
    TruncatedPolynomial.coeff k (taylorJet n f t₀) = iteratedDeriv k f t₀ / (k ! : ℝ) := by
  rw [coeff_taylorJet, ite_eq_left hk]

/-- Extracting the `k`-th coefficient of `vecTaylorJet n f t₀ j` yields
`iteratedDeriv k (fun t ↦ f t j) t₀ / k!` for `k ≤ n` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_vecTaylorJet (k n : ℕ) {m : ℕ} (f : ℝ → Fin m → ℝ) (t₀ : ℝ) (j : Fin m) :
    TruncatedPolynomial.coeff k (vecTaylorJet n f t₀ j) =
      if k ≤ n then iteratedDeriv k (fun t ↦ f t j) t₀ / (k ! : ℝ) else 0 := by
  rw [vecTaylorJet_def, coeff_taylorJet]

/-- For `k ≤ n`, extracting the `k`-th coefficient of `vecTaylorJet n f t₀ j` yields
`iteratedDeriv k (fun t ↦ f t j) t₀ / k!`. -/
theorem coeff_vecTaylorJet_of_le {k n : ℕ} (hk : k ≤ n) {m : ℕ} (f : ℝ → Fin m → ℝ) (t₀ : ℝ)
    (j : Fin m) :
    TruncatedPolynomial.coeff k (vecTaylorJet n f t₀ j) =
      iteratedDeriv k (fun t ↦ f t j) t₀ / (k ! : ℝ) := by
  rw [coeff_vecTaylorJet, ite_eq_left hk]

/-- Congruence of `taylorJet n f t₀` under equality on a neighborhood of `t₀`. -/
theorem taylorJet_congr_of_eventuallyEq {n : ℕ} {f g : ℝ → ℝ} {t₀ : ℝ} (h : f =ᶠ[𝓝 t₀] g) :
    taylorJet n f t₀ = taylorJet n g t₀ := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_taylorJet_of_le hk, coeff_taylorJet_of_le hk, h.iteratedDeriv_eq k]

end TaylorJetCore

/-! ### 2. Algebraic Jet Homomorphisms and Truncation Compatibility -/

section JetAlgebra

/-- The Taylor jet of a constant function `t ↦ c` is `algebraMap ℝ (TruncatedPolynomial ℝ n) c`. -/
@[simp]
theorem taylorJet_const (n : ℕ) (c t₀ : ℝ) :
    taylorJet n (fun _ ↦ c) t₀ = algebraMap ℝ (TruncatedPolynomial ℝ n) c := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_taylorJet_of_le hk, TruncatedPolynomial.coeff_algebraMap, iteratedDeriv_const]
  split_ifs with hk0
  · subst hk0
    simp
  · simp

/-- For `0 < n`, the Taylor jet of `id` at `t₀` is `algebraMap ℝ _ t₀ + eps ℝ n`. -/
theorem taylorJet_id {n : ℕ} (hn : 0 < n) (t₀ : ℝ) :
    taylorJet n id t₀ =
      algebraMap ℝ (TruncatedPolynomial ℝ n) t₀ + TruncatedPolynomial.eps ℝ n := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_taylorJet_of_le hk, TruncatedPolynomial.coeff_add,
    TruncatedPolynomial.coeff_algebraMap, TruncatedPolynomial.coeff_eps, iteratedDeriv_id]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · by_cases hk1 : k = 1
    · subst hk1
      simp [Nat.ne_of_gt hn]
    · simp [hk0, hk1]

/-- At truncation order `0`, the Taylor jet of `id` at `t₀` is `algebraMap ℝ _ t₀`. -/
theorem taylorJet_id_zero (t₀ : ℝ) :
    taylorJet 0 id t₀ = algebraMap ℝ (TruncatedPolynomial ℝ 0) t₀ := by
  apply TruncatedPolynomial.ext
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp

/-- At basepoint `0`, the Taylor jet of `id` equals `TruncatedPolynomial.eps ℝ n` for all `n`. -/
@[simp]
theorem taylorJet_id_at_zero (n : ℕ) :
    taylorJet n id 0 = TruncatedPolynomial.eps ℝ n := by
  cases n with
  | zero =>
    rw [taylorJet_id_zero, map_zero]
    apply TruncatedPolynomial.ext
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ m =>
    rw [taylorJet_id (Nat.succ_pos m) 0, map_zero, zero_add]

/-- Taylor jet of a sum of two `C^n` functions at `t₀`. -/
theorem taylorJet_add {n : ℕ} {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ n f t₀) (hg : ContDiffAt ℝ n g t₀) :
    taylorJet n (fun t ↦ f t + g t) t₀ = taylorJet n f t₀ + taylorJet n g t₀ := by
  apply TruncatedPolynomial.ext
  intro k hk
  have hk' : (k : WithTop ℕ∞) ≤ n := mod_cast hk
  rw [coeff_taylorJet_of_le hk, TruncatedPolynomial.coeff_add, coeff_taylorJet_of_le hk,
    coeff_taylorJet_of_le hk, iteratedDeriv_fun_add (hf.of_le hk') (hg.of_le hk'), add_div]

/-- Taylor jet of the negation of a function. -/
@[simp]
theorem taylorJet_neg (n : ℕ) (f : ℝ → ℝ) (t₀ : ℝ) :
    taylorJet n (fun t ↦ -f t) t₀ = -taylorJet n f t₀ := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_taylorJet_of_le hk, TruncatedPolynomial.coeff_neg, coeff_taylorJet_of_le hk,
    iteratedDeriv_fun_neg, neg_div]

/-- Taylor jet of a difference of two `C^n` functions at `t₀`. -/
theorem taylorJet_sub {n : ℕ} {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ n f t₀) (hg : ContDiffAt ℝ n g t₀) :
    taylorJet n (fun t ↦ f t - g t) t₀ = taylorJet n f t₀ - taylorJet n g t₀ := by
  apply TruncatedPolynomial.ext
  intro k hk
  have hk' : (k : WithTop ℕ∞) ≤ n := mod_cast hk
  rw [coeff_taylorJet_of_le hk, TruncatedPolynomial.coeff_sub, coeff_taylorJet_of_le hk,
    coeff_taylorJet_of_le hk, iteratedDeriv_fun_sub (hf.of_le hk') (hg.of_le hk'), sub_div]

/-- Taylor jet of a scalar multiple `t ↦ c * f t`. -/
theorem taylorJet_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (t₀ : ℝ) :
    taylorJet n (fun t ↦ c * f t) t₀ = c • taylorJet n f t₀ := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_taylorJet_of_le hk, TruncatedPolynomial.coeff_smul, coeff_taylorJet_of_le hk,
    iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Taylor jet of a product of two `C^n` functions at `t₀` (Leibniz product rule). -/
theorem taylorJet_mul {n : ℕ} {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ n f t₀) (hg : ContDiffAt ℝ n g t₀) :
    taylorJet n (fun t ↦ f t * g t) t₀ = taylorJet n f t₀ * taylorJet n g t₀ := by
  apply TruncatedPolynomial.ext
  intro k hk
  have hk' : (k : WithTop ℕ∞) ≤ n := mod_cast hk
  rw [coeff_taylorJet_of_le hk, TruncatedPolynomial.coeff_mul_eq_sum_range hk,
    iteratedDeriv_fun_mul (hf.of_le hk') (hg.of_le hk'), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [coeff_taylorJet_of_le (hik.trans hk), coeff_taylorJet_of_le ((Nat.sub_le k i).trans hk)]
  have hchoose : (k.choose i : ℝ) * (i ! : ℝ) * ((k - i)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hci : (k.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
  have hfi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfki : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hchoose]
  field_simp

/-- Taylor jet of a natural power `t ↦ f t ^ m` of a `C^n` function at `t₀`. -/
theorem taylorJet_pow {n : ℕ} {f : ℝ → ℝ} {t₀ : ℝ} (hf : ContDiffAt ℝ n f t₀) (m : ℕ) :
    taylorJet n (fun t ↦ f t ^ m) t₀ = taylorJet n f t₀ ^ m := by
  induction m with
  | zero =>
    simpa only [pow_zero, map_one] using taylorJet_const n 1 t₀
  | succ m ih =>
    simp only [pow_succ]
    rw [← ih]
    exact taylorJet_mul (hf.pow m) hf

/-- If `g t₀ ≠ 0`, the constant coefficient of `taylorJet n g t₀` is a unit in `ℝ`. -/
theorem isUnit_coeff_zero_taylorJet (n : ℕ) (g : ℝ → ℝ) {t₀ : ℝ} (h0 : g t₀ ≠ 0) :
    IsUnit (TruncatedPolynomial.coeff 0 (taylorJet n g t₀)) := by
  rw [coeff_taylorJet_of_le (Nat.zero_le n), iteratedDeriv_zero, Nat.factorial_zero,
    Nat.cast_one, div_one]
  exact isUnit_iff_ne_zero.mpr h0

/-- Taylor jet of the reciprocal `t ↦ (g t)⁻¹` of a `C^n` function nonvanishing at `t₀`. -/
theorem taylorJet_inv {n : ℕ} {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContDiffAt ℝ n g t₀) (h0 : g t₀ ≠ 0) :
    taylorJet n (fun t ↦ (g t)⁻¹) t₀ =
      TruncatedPolynomial.invOfUnit (taylorJet n g t₀) (isUnit_coeff_zero_taylorJet n g h0) := by
  refine TruncatedPolynomial.invOfUnit_unique (z := taylorJet n (fun t ↦ (g t)⁻¹) t₀)
    (isUnit_coeff_zero_taylorJet n g h0) ?_
  rw [← taylorJet_mul hg (hg.fun_inv h0)]
  have hne : ∀ᶠ t in 𝓝 t₀, g t ≠ 0 := hg.continuousAt.eventually_ne h0
  have heq : (fun t ↦ g t * (g t)⁻¹) =ᶠ[𝓝 t₀] fun _ ↦ (1 : ℝ) :=
    hne.mono fun t ht ↦ mul_inv_cancel₀ ht
  rw [taylorJet_congr_of_eventuallyEq heq, taylorJet_const, map_one]

/-- Taylor jet of the quotient `t ↦ f t / g t` of two `C^n` functions with `g t₀ ≠ 0`. -/
theorem taylorJet_div {n : ℕ} {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ n f t₀) (hg : ContDiffAt ℝ n g t₀) (h0 : g t₀ ≠ 0) :
    taylorJet n (fun t ↦ f t / g t) t₀ =
      TruncatedPolynomial.divOfUnit (taylorJet n f t₀) (taylorJet n g t₀)
        (isUnit_coeff_zero_taylorJet n g h0) := by
  have hfun : (fun t ↦ f t / g t) = fun t ↦ f t * (g t)⁻¹ :=
    funext fun t ↦ div_eq_mul_inv (f t) (g t)
  rw [hfun, taylorJet_mul hf (hg.fun_inv h0), taylorJet_inv hg h0,
    TruncatedPolynomial.divOfUnit_def]

/-- Taylor jet commutes with univariate polynomial evaluation `Polynomial.aeval`. -/
theorem taylorJet_aeval_polynomial {n : ℕ} (p : ℝ[X]) {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ n f t₀) :
    taylorJet n (fun t ↦ Polynomial.aeval (f t) p) t₀ =
      Polynomial.aeval (taylorJet n f t₀) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    have hcp : ContDiffAt ℝ n (fun t ↦ Polynomial.aeval (f t) p) t₀ :=
      (Polynomial.contDiff_aeval p _).contDiffAt.comp t₀ hf
    have hcq : ContDiffAt ℝ n (fun t ↦ Polynomial.aeval (f t) q) t₀ :=
      (Polynomial.contDiff_aeval q _).contDiffAt.comp t₀ hf
    rw [taylorJet_add hcp hcq, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    rw [taylorJet_smul, taylorJet_pow hf k, Algebra.smul_def]

/-- Evaluating a multivariate polynomial `P : MvPolynomial σ ℝ` on `C^n` functions yields a
`C^n` function. -/
private lemma contDiffAt_aeval_mvPolynomial {σ : Type*} {n : ℕ} (P : MvPolynomial σ ℝ)
    {f : ℝ → σ → ℝ} {t₀ : ℝ} (hf : ∀ i, ContDiffAt ℝ n (fun t ↦ f t i) t₀) :
    ContDiffAt ℝ n (fun t ↦ MvPolynomial.aeval (f t) P) t₀ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] using
      contDiffAt_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hf i)

/-- Taylor jet commutes with multivariate polynomial evaluation `MvPolynomial.aeval` over any
variable index type `σ`. -/
theorem taylorJet_aeval_mvPolynomial {σ : Type*} {n : ℕ} (P : MvPolynomial σ ℝ)
    {f : ℝ → σ → ℝ} {t₀ : ℝ} (hf : ∀ i, ContDiffAt ℝ n (fun t ↦ f t i) t₀) :
    taylorJet n (fun t ↦ MvPolynomial.aeval (f t) P) t₀ =
      MvPolynomial.aeval (fun i ↦ taylorJet n (fun t ↦ f t i) t₀) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact taylorJet_const n a t₀
  | add p q hp hq =>
    simp only [map_add]
    rw [taylorJet_add (contDiffAt_aeval_mvPolynomial p hf) (contDiffAt_aeval_mvPolynomial q hf),
      hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [taylorJet_mul (contDiffAt_aeval_mvPolynomial p hf) (hf i), hp]

/-- Truncating `taylorJet n f t₀` from order `n` down to `m ≤ n` gives `taylorJet m f t₀`. -/
@[simp]
theorem truncMap_taylorJet {m n : ℕ} (hmn : m ≤ n) (f : ℝ → ℝ) (t₀ : ℝ) :
    TruncatedPolynomial.truncMap hmn (taylorJet n f t₀) = taylorJet m f t₀ := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [TruncatedPolynomial.coeff_truncMap_of_le hmn hk, coeff_taylorJet_of_le (hk.trans hmn),
    coeff_taylorJet_of_le hk]

/-- Truncating `vecTaylorJet n f t₀ j` from order `n` down to `m ≤ n` gives
`vecTaylorJet m f t₀ j`. -/
@[simp]
theorem truncMap_vecTaylorJet {m n d : ℕ} (hmn : m ≤ n) (f : ℝ → Fin d → ℝ) (t₀ : ℝ)
    (j : Fin d) :
    TruncatedPolynomial.truncMap hmn (vecTaylorJet n f t₀ j) = vecTaylorJet m f t₀ j :=
  truncMap_taylorJet hmn (fun t ↦ f t j) t₀

end JetAlgebra

/-! ### 3. Polynomial Evaluation Bridge and Quantitative Remainder Bound -/

section EvaluationBridge

/-- Evaluating `taylorJet n f t₀` at `t - t₀` agrees with
`taylorWithinEval f n univ t₀ t`. -/
theorem eval_taylorJet_sub_eq_taylorWithinEval (n : ℕ) (f : ℝ → ℝ) (t₀ t : ℝ) :
    (taylorJet n f t₀).eval (t - t₀) = taylorWithinEval f n univ t₀ t := by
  rw [TruncatedPolynomial.eval_def, taylor_within_apply,
    Fin.sum_univ_eq_sum_range
      (fun k ↦ TruncatedPolynomial.coeff k (taylorJet n f t₀) * (t - t₀) ^ k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [coeff_taylorJet_of_le hkn, iteratedDerivWithin_univ, smul_eq_mul, div_eq_inv_mul]
  ring

/-- Evaluating `taylorJet n f t₀` at increment `h` agrees with
`taylorWithinEval f n univ t₀ (t₀ + h)`. -/
theorem eval_taylorJet_eq_taylorWithinEval (n : ℕ) (f : ℝ → ℝ) (t₀ h : ℝ) :
    (taylorJet n f t₀).eval h = taylorWithinEval f n univ t₀ (t₀ + h) := by
  simpa only [add_sub_cancel_left] using eval_taylorJet_sub_eq_taylorWithinEval n f t₀ (t₀ + h)

/-- Taking the order-`n` Taylor jet at `0` of the polynomial evaluation `t ↦ x.eval t`
recovers `x`. -/
@[simp]
theorem taylorJet_eval (n : ℕ) (x : TruncatedPolynomial ℝ n) :
    taylorJet n (fun t ↦ x.eval t) 0 = x := by
  apply TruncatedPolynomial.ext
  intro k hk
  rw [coeff_taylorJet_of_le hk]
  simp_rw [TruncatedPolynomial.eval_def]
  have hcont : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      ContDiffAt ℝ k (fun t : ℝ ↦ TruncatedPolynomial.coeff (i : ℕ) x * t ^ (i : ℕ)) 0 :=
    fun i _ ↦ (contDiff_const.mul (contDiff_id.pow (i : ℕ))).contDiffAt
  rw [iteratedDeriv_fun_sum hcont]
  have hterm : ∀ i : Fin (n + 1),
      iteratedDeriv k (fun t : ℝ ↦ TruncatedPolynomial.coeff (i : ℕ) x * t ^ (i : ℕ)) 0 =
        TruncatedPolynomial.coeff (i : ℕ) x *
          (if k = (i : ℕ) then ((i : ℕ)! : ℝ) else 0) := by
    intro i
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
  · simp [Nat.factorial_ne_zero k]
  · intro i _ hi
    have hne : k ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
    rw [ite_eq_right hne, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Quantitative remainder bound for `taylorJet`: if `f` is `C^(n+1)` on `uIcc t₀ t` and
`|iteratedDeriv (n + 1) f| ≤ M` on `uIoo t₀ t`, then
`|f t - (taylorJet n f t₀).eval (t - t₀)| ≤ M * |t - t₀| ^ (n + 1) / (n + 1)!`. -/
theorem abs_sub_eval_taylorJet_le {f : ℝ → ℝ} {n : ℕ} {M t₀ t : ℝ}
    (hf : ∀ s ∈ uIcc t₀ t, ContDiffAt ℝ (n + 1) f s)
    (hM : ∀ s ∈ uIoo t₀ t, |iteratedDeriv (n + 1) f s| ≤ M) :
    |f t - (taylorJet n f t₀).eval (t - t₀)| ≤ M * |t - t₀| ^ (n + 1) / (n + 1)! := by
  rw [eval_taylorJet_sub_eq_taylorWithinEval]
  exact TauCeti.abs_sub_taylorWithinEval_le hf hM

end EvaluationBridge

/-! ### 4. Smooth Composition and Jet-Invariance Theorem -/

section SmoothComposition

/-- Local `ContDiffAt ℝ n` Taylor expansion in little-$o$ form over `𝓝 t₀`. -/
theorem contDiffAt_taylor_isLittleO_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t₀ : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f t₀) :
    (fun t ↦ f t - taylorWithinEval f n univ t₀ t) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ n := by
  obtain ⟨u, huo, ht₀u, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfu
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp huo t₀ ht₀u
  have hfb : ContDiffOn ℝ n f (Metric.ball t₀ δ) := hfu.mono hball
  have hlo := taylor_isLittleO (convex_ball t₀ δ) (Metric.mem_ball_self hδ) hfb
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds t₀ hδ)] at hlo
  have hpoly : taylorWithinEval f n (Metric.ball t₀ δ) t₀ = taylorWithinEval f n univ t₀ := by
    ext t
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
      (hf.of_le (mod_cast hkn)) (Metric.mem_ball_self hδ)]
  simpa only [hpoly] using hlo

/-- If a Taylor polynomial `taylorWithinEval f n univ t₀` is $o((t - t₀)^n)$ as `t → t₀`, then
every Taylor coefficient `iteratedDeriv k f t₀` vanishes for `k ≤ n`. -/
theorem taylorWithinEval_eq_zero_of_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {n : ℕ} {t₀ : ℝ}
    (ho : (fun t ↦ taylorWithinEval f n univ t₀ t) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ n) :
    ∀ k ≤ n, iteratedDeriv k f t₀ = 0 := by
  intro k hkn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hpow_O : (fun t ↦ (t - t₀) ^ n) =O[𝓝 t₀] fun t ↦ (t - t₀) ^ k := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
      have hdist : |t - t₀| ≤ 1 := by
        simpa [Metric.mem_ball, Real.dist_eq] using ht.le
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [pow_add, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) k) (pow_le_one₀ (abs_nonneg _) hdist)
    have hok : (fun t ↦ taylorWithinEval f n univ t₀ t) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ k :=
      ho.trans_isBigO hpow_O
    have hsum_tail :
        (fun t ↦ ∑ j ∈ Finset.Ico (k + 1) (n + 1),
          ((j ! : ℝ)⁻¹ * (t - t₀) ^ j) • iteratedDeriv j f t₀) =o[𝓝 t₀]
          fun t ↦ (t - t₀) ^ k := by
      refine Asymptotics.IsLittleO.fun_sum fun j hj ↦ ?_
      have hkj : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkj
      have hpow_eq : ∀ t : ℝ, (t - t₀) ^ j = (t - t₀) ^ k * (t - t₀) ^ (r + 1) := by
        intro t
        rw [← pow_add, show k + (r + 1) = j by omega]
      have hfac_zero :
          Tendsto (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * (t - t₀) ^ (r + 1)) • iteratedDeriv j f t₀)
            (𝓝 t₀) (𝓝 (0 : E)) := by
        have htend :
            Tendsto (fun t : ℝ ↦ (j ! : ℝ)⁻¹ * (t - t₀) ^ (r + 1)) (𝓝 t₀) (𝓝 (0 : ℝ)) := by
          have hc : Continuous fun t : ℝ ↦ (j ! : ℝ)⁻¹ * (t - t₀) ^ (r + 1) :=
            continuous_const.mul ((continuous_id.sub continuous_const).pow (r + 1))
          simpa using (hc.continuousAt (x := t₀)).tendsto
        have hsmul := htend.smul_const (iteratedDeriv j f t₀)
        rwa [zero_smul] at hsmul
      have hprod :
          (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * (t - t₀) ^ j) • iteratedDeriv j f t₀) =
            fun t : ℝ ↦
              (t - t₀) ^ k • (((j ! : ℝ)⁻¹ * (t - t₀) ^ (r + 1)) • iteratedDeriv j f t₀) := by
        ext t
        rw [hpow_eq t, smul_smul]
        congr 1
        ring
      rw [hprod]
      have hzero : (fun t : ℝ ↦
          ‖(((j ! : ℝ)⁻¹ * (t - t₀) ^ (r + 1)) • iteratedDeriv j f t₀)‖) =o[𝓝 t₀]
            fun _ ↦ (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        simpa using hfac_zero.norm
      rw [Asymptotics.isLittleO_iff] at hzero ⊢
      intro c hc
      filter_upwards [hzero hc] with t ht
      rw [norm_norm, norm_one, mul_one] at ht
      have hmul := mul_le_mul_of_nonneg_left ht (abs_nonneg ((t - t₀) ^ k))
      rw [norm_smul, Real.norm_eq_abs, mul_comm c]
      exact hmul
    have hpoly_split : ∀ t : ℝ, taylorWithinEval f n univ t₀ t =
        ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDeriv k f t₀ +
          ∑ j ∈ Finset.Ico (k + 1) (n + 1),
            ((j ! : ℝ)⁻¹ * (t - t₀) ^ j) • iteratedDeriv j f t₀ := by
      intro t
      rw [taylor_within_apply, ← Finset.sum_range_add_sum_Ico
        (fun j ↦ ((j ! : ℝ)⁻¹ * (t - t₀) ^ j) • iteratedDerivWithin j f univ t₀)
        (Nat.succ_le_succ hkn)]
      have hlow :
          ∑ j ∈ Finset.range (k + 1),
              ((j ! : ℝ)⁻¹ * (t - t₀) ^ j) • iteratedDerivWithin j f univ t₀ =
            ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDeriv k f t₀ := by
        rw [Finset.sum_range_succ, iteratedDerivWithin_univ]
        have hzero_prev :
            ∑ j ∈ Finset.range k, ((j ! : ℝ)⁻¹ * (t - t₀) ^ j) • iteratedDerivWithin j f univ t₀ =
              0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          rw [iteratedDerivWithin_univ, ih j hjk (hjk.le.trans hkn), smul_zero]
        rw [hzero_prev, zero_add]
      rw [hlow]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDerivWithin_univ]
    have hsingle :
        (fun t : ℝ ↦ ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDeriv k f t₀) =o[𝓝 t₀]
          fun t ↦ (t - t₀) ^ k := by
      have hdiff := hok.sub hsum_tail
      have heq : (fun t : ℝ ↦ taylorWithinEval f n univ t₀ t -
          ∑ j ∈ Finset.Ico (k + 1) (n + 1),
            ((j ! : ℝ)⁻¹ * (t - t₀) ^ j) • iteratedDeriv j f t₀) =
          fun t : ℝ ↦ ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDeriv k f t₀ := by
        ext t
        rw [hpoly_split t, add_sub_cancel_right]
      rwa [heq] at hdiff
    have hnorm_zero : ‖(k ! : ℝ)⁻¹ • iteratedDeriv k f t₀‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      rw [Asymptotics.isLittleO_iff] at hsingle
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hsingle hε)
      set t : ℝ := t₀ + δ / 2
      have ht_mem : t ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        simp only [t, add_sub_cancel_left]
        rw [abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have hne : t - t₀ ≠ 0 := by
        simp [t, ne_of_gt (half_pos hδ)]
      have hpow_pos : 0 < |(t - t₀) ^ k| := abs_pos.mpr (pow_ne_zero k hne)
      have hle : ‖((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDeriv k f t₀‖ ≤ ε * ‖(t - t₀) ^ k‖ :=
        hball ht_mem
      rw [show ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDeriv k f t₀ =
          (t - t₀) ^ k • ((k ! : ℝ)⁻¹ • iteratedDeriv k f t₀) by
            rw [smul_smul, mul_comm],
        norm_smul, Real.norm_eq_abs, mul_comm ε] at hle
      exact le_of_mul_le_mul_left hle hpow_pos
    have hsmul_zero : (k ! : ℝ)⁻¹ • iteratedDeriv k f t₀ = 0 := norm_eq_zero.mp hnorm_zero
    have hinv_ne : (k ! : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    exact (smul_eq_zero.mp hsmul_zero).resolve_left hinv_ne

/-- **Jet-invariance of smooth composition**: if `y₁, y₂ : ℝ → E` are `C^n` at `t₀` and share the
same Taylor jet up to order `n` (`∀ k ≤ n, iteratedDeriv k y₁ t₀ = iteratedDeriv k y₂ t₀`), and
`F : E → G` is `C^n` at `y₁ t₀`, then `F ∘ y₁` and `F ∘ y₂` share the same Taylor jet up to
order `n` at `t₀`. -/
theorem iteratedDeriv_comp_eq_of_eq_jet {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {y₁ y₂ : ℝ → E} {F : E → G} {t₀ : ℝ}
    (hy₁ : ContDiffAt ℝ n y₁ t₀) (hy₂ : ContDiffAt ℝ n y₂ t₀)
    (hjet : ∀ k ≤ n, iteratedDeriv k y₁ t₀ = iteratedDeriv k y₂ t₀)
    (hF : ContDiffAt ℝ n F (y₁ t₀)) :
    ∀ k ≤ n, iteratedDeriv k (F ∘ y₁) t₀ = iteratedDeriv k (F ∘ y₂) t₀ := by
  intro k hkn
  cases n with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hkn
    subst hk0
    have hy0 := hjet 0 (le_refl 0)
    simp only [iteratedDeriv_zero, Function.comp_apply] at hy0 ⊢
    rw [hy0]
  | succ m =>
    have hy0 : y₁ t₀ = y₂ t₀ := by
      simpa only [iteratedDeriv_zero] using hjet 0 (Nat.zero_le (m + 1))
    have hF₁ : ContDiffAt ℝ (m + 1) (F ∘ y₁) t₀ := hF.comp t₀ hy₁
    have hF₂ : ContDiffAt ℝ (m + 1) (F ∘ y₂) t₀ := (hy0 ▸ hF).comp t₀ hy₂
    have hF_one : ContDiffAt ℝ 1 F (y₁ t₀) :=
      hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    obtain ⟨L, U, hU, hLip⟩ := hF_one.exists_lipschitzOnWith
    have hU₁ : ∀ᶠ t in 𝓝 t₀, y₁ t ∈ U := hy₁.continuousAt.preimage_mem_nhds hU
    have hU₂ : ∀ᶠ t in 𝓝 t₀, y₂ t ∈ U := hy₂.continuousAt.preimage_mem_nhds (hy0 ▸ hU)
    have hpoly_eq : taylorWithinEval y₁ (m + 1) univ t₀ = taylorWithinEval y₂ (m + 1) univ t₀ := by
      ext t
      simp only [taylor_within_apply, iteratedDerivWithin_univ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [hjet j hjm]
    have hy_diff : (fun t ↦ y₁ t - y₂ t) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ (m + 1) := by
      have hsub := (contDiffAt_taylor_isLittleO_univ hy₁).sub (contDiffAt_taylor_isLittleO_univ hy₂)
      have heq : (fun t ↦ (y₁ t - taylorWithinEval y₁ (m + 1) univ t₀ t) -
          (y₂ t - taylorWithinEval y₂ (m + 1) univ t₀ t)) = fun t ↦ y₁ t - y₂ t := by
        ext t
        rw [hpoly_eq]
        abel
      rwa [heq] at hsub
    have hF_O : (fun t ↦ F (y₁ t) - F (y₂ t)) =O[𝓝 t₀] fun t ↦ y₁ t - y₂ t := by
      refine Asymptotics.IsBigO.of_bound (L : ℝ) ?_
      filter_upwards [hU₁, hU₂] with t ht₁ ht₂
      simpa only [dist_eq_norm] using hLip.dist_le_mul (y₁ t) ht₁ (y₂ t) ht₂
    have hF_lo : (fun t ↦ F (y₁ t) - F (y₂ t)) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ (m + 1) :=
      hF_O.trans_isLittleO hy_diff
    set g : ℝ → G := fun t ↦ F (y₁ t) - F (y₂ t)
    have hg_cd : ContDiffAt ℝ (m + 1) g t₀ := hF₁.sub hF₂
    have hg_lo : (fun t ↦ taylorWithinEval g (m + 1) univ t₀ t) =o[𝓝 t₀]
        fun t ↦ (t - t₀) ^ (m + 1) := by
      have hdiff := hF_lo.sub (contDiffAt_taylor_isLittleO_univ hg_cd)
      have heq : (fun t ↦ g t - (g t - taylorWithinEval g (m + 1) univ t₀ t)) =
          fun t ↦ taylorWithinEval g (m + 1) univ t₀ t := by
        ext t
        abel
      rwa [heq] at hdiff
    have hg_zero := taylorWithinEval_eq_zero_of_isLittleO hg_lo k hkn
    have hkm : (k : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := mod_cast hkn
    have hsub_deriv :
        iteratedDeriv k g t₀ = iteratedDeriv k (F ∘ y₁) t₀ - iteratedDeriv k (F ∘ y₂) t₀ := by
      simpa [g, Function.comp_def] using iteratedDeriv_fun_sub (hF₁.of_le hkm) (hF₂.of_le hkm)
    rw [hsub_deriv, sub_eq_zero] at hg_zero
    exact hg_zero

/-- Lift a scalar map `F : (Fin m → ℝ) → ℝ` to an endomorphism on `m`-tuples of Taylor jets
`Fin m → TruncatedPolynomial ℝ n` via polynomial evaluation and re-expansion at `0`. -/
noncomputable def smoothJetLift (n : ℕ) {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (u : Fin m → TruncatedPolynomial ℝ n) : TruncatedPolynomial ℝ n :=
  taylorJet n (fun t ↦ F (fun j ↦ (u j).eval t)) 0

/-- Definitional characterization of `TaylorJet.smoothJetLift`. -/
theorem smoothJetLift_def (n : ℕ) {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (u : Fin m → TruncatedPolynomial ℝ n) :
    smoothJetLift n F u = taylorJet n (fun t ↦ F (fun j ↦ (u j).eval t)) 0 :=
  rfl

/-- Lift a vector-valued map `F : (Fin m → ℝ) → (Fin d → ℝ)` componentwise to `m`-tuples of
Taylor jets in `TruncatedPolynomial ℝ n`. -/
noncomputable def vecSmoothJetLift (n : ℕ) {m d : ℕ} (F : (Fin m → ℝ) → (Fin d → ℝ))
    (u : Fin m → TruncatedPolynomial ℝ n) (i : Fin d) : TruncatedPolynomial ℝ n :=
  smoothJetLift n (fun v ↦ F v i) u

/-- Definitional characterization of `TaylorJet.vecSmoothJetLift`. -/
theorem vecSmoothJetLift_def (n : ℕ) {m d : ℕ} (F : (Fin m → ℝ) → (Fin d → ℝ))
    (u : Fin m → TruncatedPolynomial ℝ n) (i : Fin d) :
    vecSmoothJetLift n F u i = smoothJetLift n (fun v ↦ F v i) u :=
  rfl

/-- The constant coefficient of `smoothJetLift n F u` evaluates `F` at the constant coefficients
of `u`. -/
@[simp, grind =]
theorem coeff_zero_smoothJetLift (n : ℕ) {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (u : Fin m → TruncatedPolynomial ℝ n) :
    TruncatedPolynomial.coeff 0 (smoothJetLift n F u) =
      F (fun j ↦ TruncatedPolynomial.coeff 0 (u j)) := by
  rw [smoothJetLift_def, coeff_taylorJet_of_le (Nat.zero_le n), iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  simp only [TruncatedPolynomial.eval_at_zero]

/-- The constant coefficient of `vecSmoothJetLift n F u i` evaluates `F · i` at the constant
coefficients of `u`. -/
@[simp, grind =]
theorem coeff_zero_vecSmoothJetLift (n : ℕ) {m d : ℕ} (F : (Fin m → ℝ) → (Fin d → ℝ))
    (u : Fin m → TruncatedPolynomial ℝ n) (i : Fin d) :
    TruncatedPolynomial.coeff 0 (vecSmoothJetLift n F u i) =
      F (fun j ↦ TruncatedPolynomial.coeff 0 (u j)) i := by
  rw [vecSmoothJetLift_def, coeff_zero_smoothJetLift]

/-- On `P : MvPolynomial (Fin m) ℝ`, `smoothJetLift n (MvPolynomial.eval · P) u` agrees
identically with algebraic evaluation `MvPolynomial.aeval u P` in `TruncatedPolynomial ℝ n`. -/
@[simp]
theorem smoothJetLift_mvPolynomial (n : ℕ) {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (u : Fin m → TruncatedPolynomial ℝ n) :
    smoothJetLift n (fun v ↦ MvPolynomial.eval v P) u = MvPolynomial.aeval u P := by
  rw [smoothJetLift_def]
  have hcont : ∀ j : Fin m, ContDiffAt ℝ n (fun t ↦ (u j).eval t) 0 := by
    intro j
    rw [funext (TruncatedPolynomial.eval_def (u j))]
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)).contDiffAt
  have hev : (fun t ↦ MvPolynomial.eval (fun j ↦ (u j).eval t) P) =
      fun t ↦ MvPolynomial.aeval (fun j ↦ (u j).eval t) P := rfl
  rw [hev, taylorJet_aeval_mvPolynomial P hcont]
  simp_rw [taylorJet_eval]

/-- Componentwise iterated derivative of a `C^n` map `f : ℝ → ι → ℝ` commutes with coordinate
evaluation when `k ≤ n`. -/
theorem iteratedDeriv_pi_apply {ι : Type*} [Fintype ι] {f : ℝ → ι → ℝ} {k n : ℕ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ n f t₀) (hkn : k ≤ n) (j : ι) :
    iteratedDeriv k f t₀ j = iteratedDeriv k (fun t ↦ f t j) t₀ := by
  let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hcomp := pr.iteratedFDeriv_comp_left hf (mod_cast hkn)
  have hpt := congrArg (fun M : ℝ [×k]→L[ℝ] ℝ ↦ M fun _ : Fin k ↦ (1 : ℝ)) hcomp
  have hfn : pr ∘ f = fun t ↦ f t j := rfl
  rw [hfn] at hpt
  simpa only [pr, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, ContinuousLinearMap.proj_apply] using hpt.symm

/-- Truncation congruence for `smoothJetLift`: if `u` matches the order-`k` Taylor jet of a `C^k`
curve `y : ℝ → Fin m → ℝ` at `0` (`k ≤ n`) and `F` is `C^k` at `y(0)`, then `smoothJetLift n F u`
matches the order-`k` Taylor jet of `t ↦ F (y t)` at `0`. -/
theorem smoothJetLift_congr_truncMap {k n m : ℕ} (hkn : k ≤ n) (F : (Fin m → ℝ) → ℝ)
    (u : Fin m → TruncatedPolynomial ℝ n) (y : ℝ → Fin m → ℝ)
    (hF : ContDiffAt ℝ k F (fun j ↦ TruncatedPolynomial.coeff 0 (u j)))
    (hy : ContDiffAt ℝ k y 0)
    (hu : ∀ j, TruncatedPolynomial.truncMap hkn (u j) =
      TruncatedPolynomial.truncMap hkn (vecTaylorJet n y 0 j)) :
    TruncatedPolynomial.truncMap hkn (smoothJetLift n F u) =
      TruncatedPolynomial.truncMap hkn (taylorJet n (fun t ↦ F (y t)) 0) := by
  let y₁ : ℝ → Fin m → ℝ := fun t j ↦ (u j).eval t
  have hy₁_eval : ∀ j, ContDiffAt ℝ k (fun t ↦ (u j).eval t) 0 := by
    intro j
    rw [funext (TruncatedPolynomial.eval_def (u j))]
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)).contDiffAt
  have hy₁ : ContDiffAt ℝ k y₁ 0 := contDiffAt_pi.mpr hy₁_eval
  have hy₁0 : y₁ 0 = fun j ↦ TruncatedPolynomial.coeff 0 (u j) := by
    ext j
    simp [y₁]
  have hjet : ∀ r ≤ k, iteratedDeriv r y₁ 0 = iteratedDeriv r y 0 := by
    intro r hrk
    ext j
    rw [iteratedDeriv_pi_apply hy₁ hrk j, iteratedDeriv_pi_apply hy hrk j]
    have hcoeff : TruncatedPolynomial.coeff r (u j) =
        TruncatedPolynomial.coeff r (vecTaylorJet n y 0 j) := by
      have htj := congrArg (TruncatedPolynomial.coeff r) (hu j)
      simpa only [TruncatedPolynomial.coeff_truncMap_of_le hkn hrk] using htj
    have hrn : r ≤ n := hrk.trans hkn
    rw [← taylorJet_eval n (u j), coeff_taylorJet_of_le hrn,
      coeff_vecTaylorJet_of_le hrn] at hcoeff
    have hfac : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    exact (div_left_inj₀ hfac).mp hcoeff
  have hcomp := iteratedDeriv_comp_eq_of_eq_jet hy₁ hy hjet (hy₁0 ▸ hF)
  apply TruncatedPolynomial.ext
  intro r hrk
  have heq_r := hcomp r hrk
  rw [TruncatedPolynomial.coeff_truncMap_of_le hkn hrk,
    TruncatedPolynomial.coeff_truncMap_of_le hkn hrk,
    smoothJetLift_def, coeff_taylorJet_of_le (hrk.trans hkn),
    coeff_taylorJet_of_le (hrk.trans hkn)]
  simpa only [Function.comp_def] using congrArg (fun z ↦ z / (r ! : ℝ)) heq_r

/-- Vector counterpart of `smoothJetLift_congr_truncMap`. -/
theorem vecSmoothJetLift_congr_truncMap {k n m d : ℕ} (hkn : k ≤ n)
    (F : (Fin m → ℝ) → (Fin d → ℝ)) (u : Fin m → TruncatedPolynomial ℝ n) (y : ℝ → Fin m → ℝ)
    (hF : ContDiffAt ℝ k F (fun j ↦ TruncatedPolynomial.coeff 0 (u j)))
    (hy : ContDiffAt ℝ k y 0)
    (hu : ∀ j, TruncatedPolynomial.truncMap hkn (u j) =
      TruncatedPolynomial.truncMap hkn (vecTaylorJet n y 0 j)) (i : Fin d) :
    TruncatedPolynomial.truncMap hkn (vecSmoothJetLift n F u i) =
      TruncatedPolynomial.truncMap hkn (vecTaylorJet n (fun t ↦ F (y t)) 0 i) := by
  have hFi : ContDiffAt ℝ k (fun v ↦ F v i) (fun j ↦ TruncatedPolynomial.coeff 0 (u j)) :=
    (contDiffAt_pi.mp hF) i
  rw [vecSmoothJetLift_def, vecTaylorJet_def]
  exact smoothJetLift_congr_truncMap hkn (fun v ↦ F v i) u y hFi hy hu

end SmoothComposition

end TaylorJet
