/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Repeated-Root Damped Differential Hierarchies and Exponential Decay

Under standard Lean axioms, operator identities, polynomial-exponential solution classification,
initial-jet formulas, and quantitative exponential decay theorems for the repeated-root linear
damped differential hierarchy `(d/dt + lam)^m e = 0` in an arbitrary real normed vector space `E`:

1. **Recursive damped error hierarchy and binomial operator (`DampedOperators`)**:
   - recursive damped error tower `ODE.dampedError` (`e_0 = e`, `e_{m+1} = e_m' + lam • e_m`),
     tower addition law `ODE.dampedError_add_order`, undamped specialization
     `ODE.dampedError_zero_lam`, and `C^k` regularity propagation `ODE.contDiffAt_dampedError`,
     `ODE.contDiff_dampedError`, `ODE.contDiff_infty_dampedError`;
   - binomial differential operator `ODE.dampedBinomialOp` for `(d/dt + lam)^m` and explicit
     expansions for orders `m = 0, 1, 2, 3`.
2. **Exponential shift conjugation and binomial equivalence (`BinomialEquivalence`)**:
   - first-order integrating-factor derivative `ODE.hasDerivAt_exp_mul_smul` and higher-order
     shift conjugation `ODE.iteratedDeriv_exp_mul_smul` and `ODE.dampedError_exp_neg_mul_smul`;
   - pointwise and global operator identity `ODE.dampedError_eq_dampedBinomialOp_of_contDiffAt`
     and `ODE.dampedError_eq_dampedBinomialOp`, low-order `ODE.dampedError_two` and
     `ODE.dampedError_three` formulas, and linearity (`ODE.dampedError_zero_fun`,
     `ODE.dampedError_smul`, `ODE.dampedError_add`, `ODE.dampedError_sub`, `ODE.dampedError_sum`).
3. **Polynomial-exponential classification and initial-value formulas (`SolutionClassification`)**:
   - normed-space Taylor kernel characterization `ODE.eq_taylor_sum_of_iteratedDeriv_eq_zero`,
     `ODE.iteratedDeriv_eq_zero_iff_eq_taylor_sum`, and `ODE.iteratedDeriv_eq_zero_iff_exists_poly`;
   - complete repeated-root classification `ODE.eq_exp_smul_sum_dampedError_zero`,
     `ODE.eq_exp_smul_sum_dampedError_sub`, `ODE.dampedError_eq_zero_iff_exists_poly_exp`, and
     `ODE.dampedBinomialOp_eq_zero_iff_exists_poly_exp`, together with explicit formulas for
     `m = 1, 2, 3` (`ODE.eq_exp_smul_of_hasDerivAt_add_smul_eq_zero`,
     `ODE.eq_exp_smul_of_dampedError_one_eq_zero`, `ODE.eq_exp_smul_of_dampedError_two_eq_zero`,
     `ODE.eq_exp_smul_of_dampedError_three_eq_zero`).
4. **Quantitative exponential decay (`ExponentialDecay`)**:
   - asymptotic vanishing `ODE.tendsto_exp_neg_mul_smul_poly_atTop`,
     `ODE.tendsto_zero_of_dampedError_eq_zero`, and
     `ODE.tendsto_exp_mul_smul_of_dampedError_eq_zero` for `lam > 0`;
   - explicit sub-critical exponential norm bound `ODE.norm_le_sum_dampedError_zero_mul_exp` and
     `ODE.exists_norm_le_exp_of_dampedError_eq_zero` for every `r < lam`.
5. **Hierarchy separation and threshold sharpness witnesses (`Witnesses`)**:
   - general order-`(m + 1)` vs order-`m` separation `ODE.dampedError_succ_separation_witness` and
     `ODE.dampedError_two_separation_witness` on any nontrivial real normed space;
   - concrete nontrivial `m = 2` and `m = 3` decay modes on `EuclideanSpace ℝ (Fin 2)`
     (`ODE.dampedError_two_euclidean_witness`, `ODE.dampedError_three_euclidean_witness`);
   - sharpness of `lam > 0` at `lam = 0` (`ODE.dampedError_sharpness_lam_zero_euclidean`) and
     `lam = -1` (`ODE.dampedError_sharpness_lam_neg`).

## Main declarations

* `ODE.dampedError`, `ODE.dampedError_def`, `ODE.dampedError_add_order`, `ODE.dampedError_zero_lam`,
  `ODE.contDiffAt_dampedError`, `ODE.contDiff_dampedError`, `ODE.contDiff_infty_dampedError`.
* `ODE.dampedBinomialOp`, `ODE.dampedBinomialOp_def`, `ODE.dampedBinomialOp_zero`,
  `ODE.dampedBinomialOp_one`, `ODE.dampedBinomialOp_two`, `ODE.dampedBinomialOp_three`.
* `ODE.hasDerivAt_exp_mul_smul`, `ODE.hasDerivAt_exp_mul_smul_dampedError_one`,
  `ODE.iteratedDeriv_exp_mul_smul_of_contDiffAt`, `ODE.iteratedDeriv_exp_mul_smul`,
  `ODE.dampedError_exp_neg_mul_smul_of_contDiffAt`, `ODE.dampedError_exp_neg_mul_smul`.
* `ODE.dampedError_eq_dampedBinomialOp_of_contDiffAt`, `ODE.dampedError_eq_dampedBinomialOp`,
  `ODE.dampedError_eq_zero_iff_dampedBinomialOp_eq_zero`, `ODE.dampedError_one`,
  `ODE.dampedError_two`, `ODE.dampedError_three`, `ODE.dampedError_zero_fun`,
  `ODE.dampedError_smul`, `ODE.dampedError_add`, `ODE.dampedError_sub`, `ODE.dampedError_sum`.
* `ODE.iteratedDeriv_sum_pow_smul_eq_zero`, `ODE.iteratedDeriv_taylor_sum_eq_zero`,
  `ODE.iteratedDeriv_taylor_sum_zero_apply`, `ODE.eq_taylor_sum_of_iteratedDeriv_eq_zero`,
  `ODE.eq_taylor_sum_sub_of_iteratedDeriv_eq_zero`, `ODE.iteratedDeriv_eq_zero_iff_eq_taylor_sum`,
  `ODE.iteratedDeriv_eq_zero_iff_exists_poly`.
* `ODE.contDiff_exp_neg_mul_smul_poly`, `ODE.dampedError_exp_neg_mul_smul_poly_eq_zero`,
  `ODE.dampedBinomialOp_exp_neg_mul_smul_poly_eq_zero`,
  `ODE.dampedError_exp_neg_mul_smul_taylor_zero`, `ODE.eq_exp_smul_sum_dampedError_zero`,
  `ODE.eq_exp_smul_sum_dampedError_sub`,
  `ODE.dampedError_eq_zero_iff_eq_exp_smul_sum_dampedError_zero`,
  `ODE.dampedError_eq_zero_iff_exists_poly_exp`, `ODE.dampedBinomialOp_eq_zero_iff_exists_poly_exp`.
* `ODE.eq_exp_smul_of_hasDerivAt_add_smul_eq_zero`, `ODE.eq_exp_smul_of_dampedError_one_eq_zero`,
  `ODE.eq_exp_smul_of_dampedError_two_eq_zero`, `ODE.eq_exp_smul_of_dampedError_three_eq_zero`.
* `ODE.tendsto_pow_mul_exp_neg_mul_atTop`, `ODE.tendsto_exp_neg_mul_smul_poly_atTop`,
  `ODE.tendsto_zero_of_dampedError_eq_zero`, `ODE.tendsto_exp_mul_smul_of_dampedError_eq_zero`,
  `ODE.norm_le_sum_dampedError_zero_mul_exp`, `ODE.exists_norm_le_exp_of_dampedError_eq_zero`.
* `ODE.dampedError_succ_separation_witness`, `ODE.dampedError_two_separation_witness`,
  `ODE.dampedError_two_euclidean_witness`, `ODE.dampedError_three_euclidean_witness`,
  `ODE.dampedError_sharpness_lam_zero_euclidean`, `ODE.dampedError_sharpness_lam_neg`.

## References

* Angela Monti, Fasma Diele, *Exponential Consensus through Z-Control in High-Order Multi-Agent
  Systems*, arXiv:2511.19252 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace ODE

/-! ### 1. Recursive Damped Error Hierarchy and Binomial Differential Operator -/

section DampedOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive **damped error hierarchy** `(d/dt + lam)^m e` of a curve `e : ℝ → E` in a real
normed space: `dampedError lam e 0 t = e t` and
`dampedError lam e (m + 1) t = deriv (dampedError lam e m) t + lam • dampedError lam e m t`. -/
noncomputable def dampedError (lam : ℝ) (e : ℝ → E) : ℕ → ℝ → E
  | 0 => e
  | m + 1 => fun t ↦ deriv (dampedError lam e m) t + lam • dampedError lam e m t

/-- Explicit recursive characterization of `ODE.dampedError`. -/
theorem dampedError_def (lam : ℝ) (e : ℝ → E) (m : ℕ) (t : ℝ) :
    dampedError lam e m t =
      match m with
      | 0 => e t
      | k + 1 => deriv (dampedError lam e k) t + lam • dampedError lam e k t := by
  cases m <;> rfl

@[simp, grind =]
theorem dampedError_zero (lam : ℝ) (e : ℝ → E) (t : ℝ) : dampedError lam e 0 t = e t := rfl

theorem dampedError_zero_eq (lam : ℝ) (e : ℝ → E) : dampedError lam e 0 = e := rfl

@[simp, grind =]
theorem dampedError_succ (lam : ℝ) (e : ℝ → E) (m : ℕ) (t : ℝ) :
    dampedError lam e (m + 1) t =
      deriv (dampedError lam e m) t + lam • dampedError lam e m t := rfl

theorem dampedError_succ_eq (lam : ℝ) (e : ℝ → E) (m : ℕ) :
    dampedError lam e (m + 1) =
      fun t ↦ deriv (dampedError lam e m) t + lam • dampedError lam e m t := rfl

/-- First-order specialization of `ODE.dampedError`: `e_1(t) = e'(t) + lam • e(t)`. -/
theorem dampedError_one (lam : ℝ) (e : ℝ → E) (t : ℝ) :
    dampedError lam e 1 t = deriv e t + lam • e t := rfl

/-- Semigroup / tower composition law for `ODE.dampedError`: applying `m + k` steps equals
applying `k` steps to the `m`-th damped error `dampedError lam e m`. -/
theorem dampedError_add_order (lam : ℝ) (e : ℝ → E) (m k : ℕ) (t : ℝ) :
    dampedError lam e (m + k) t = dampedError lam (dampedError lam e m) k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hfun : dampedError lam e (m + k) = dampedError lam (dampedError lam e m) k := funext ih
    rw [Nat.add_succ, dampedError_succ, dampedError_succ, hfun]

/-- At zero damping (`lam = 0`), `ODE.dampedError` coincides with the `m`-th iterated derivative
`iteratedDeriv m e`. -/
theorem dampedError_zero_lam (e : ℝ → E) (m : ℕ) (t : ℝ) :
    dampedError 0 e m t = iteratedDeriv m e t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hfun : dampedError 0 e m = iteratedDeriv m e := funext ih
    rw [dampedError_succ, zero_smul, add_zero, hfun, iteratedDeriv_succ]

/-- Pointwise `C^k` regularity propagation through `ODE.dampedError`: if `e` is `C^{k + m}` at `t`,
then `dampedError lam e m` is `C^k` at `t`. -/
theorem contDiffAt_dampedError {lam : ℝ} {e : ℝ → E} {k m : ℕ} {t : ℝ}
    (he : ContDiffAt ℝ (k + m : ℕ) e t) :
    ContDiffAt ℝ k (dampedError lam e m) t := by
  induction m generalizing k t with
  | zero => exact he
  | succ m ih =>
    have he' : ContDiffAt ℝ ((k + 1) + m : ℕ) e t := by
      convert he using 2
      omega
    have hm : ContDiffAt ℝ (k + 1 : ℕ) (dampedError lam e m) t := ih he'
    have hd : ContDiffAt ℝ k (deriv (dampedError lam e m)) t := hm.derivWithin (by norm_cast)
    have h0 : ContDiffAt ℝ k (dampedError lam e m) t := hm.of_le (by norm_cast; omega)
    exact hd.add (h0.const_smul lam)

/-- Global `C^k` regularity propagation through `ODE.dampedError`: if `e` is `C^{k + m}`, then
`dampedError lam e m` is `C^k`. -/
theorem contDiff_dampedError {lam : ℝ} {e : ℝ → E} {k m : ℕ}
    (he : ContDiff ℝ (k + m : ℕ) e) :
    ContDiff ℝ k (dampedError lam e m) :=
  contDiff_iff_contDiffAt.mpr fun t ↦ contDiffAt_dampedError (he.contDiffAt (x := t))

/-- Smooth (`C^∞`) regularity propagation through `ODE.dampedError`. -/
theorem contDiff_infty_dampedError {lam : ℝ} {e : ℝ → E} (m : ℕ) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (dampedError lam e m) := by
  induction m with
  | zero => exact he
  | succ m ih =>
    exact (contDiff_infty_iff_deriv.mp ih).2.add (ih.const_smul lam)

/-- Binomial **repeated-root differential operator**
`∑ j ∈ Finset.range (m + 1), (m.choose j * lam ^ j) • iteratedDeriv (m - j) e t`
associated with the characteristic polynomial `(X + lam)^m`. -/
noncomputable def dampedBinomialOp (lam : ℝ) (m : ℕ) (e : ℝ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℝ) * lam ^ j) • iteratedDeriv (m - j) e t

/-- Explicit function-level definition of `ODE.dampedBinomialOp`. -/
theorem dampedBinomialOp_def (lam : ℝ) (m : ℕ) (e : ℝ → E) :
    dampedBinomialOp lam m e =
      fun t ↦ ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * lam ^ j) • iteratedDeriv (m - j) e t := rfl

@[simp, grind =]
theorem dampedBinomialOp_apply (lam : ℝ) (m : ℕ) (e : ℝ → E) (t : ℝ) :
    dampedBinomialOp lam m e t =
      ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * lam ^ j) • iteratedDeriv (m - j) e t := rfl

/-- Zeroth-order specialization of `ODE.dampedBinomialOp`. -/
theorem dampedBinomialOp_zero (lam : ℝ) (e : ℝ → E) (t : ℝ) :
    dampedBinomialOp lam 0 e t = e t := by
  simp

/-- First-order specialization of `ODE.dampedBinomialOp`: `e'(t) + lam • e(t)`. -/
theorem dampedBinomialOp_one (lam : ℝ) (e : ℝ → E) (t : ℝ) :
    dampedBinomialOp lam 1 e t = deriv e t + lam • e t := by
  simp [Finset.sum_range_succ]

/-- Second-order specialization of `ODE.dampedBinomialOp`:
`e''(t) + (2 * lam) • e'(t) + lam ^ 2 • e(t)`. -/
theorem dampedBinomialOp_two (lam : ℝ) (e : ℝ → E) (t : ℝ) :
    dampedBinomialOp lam 2 e t =
      iteratedDeriv 2 e t + (2 * lam) • deriv e t + lam ^ 2 • e t := by
  rw [dampedBinomialOp_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose, Nat.sub_zero, Nat.reduceSub, Nat.cast_one, Nat.cast_add,
    add_zero, one_mul, pow_zero, pow_one, one_smul, iteratedDeriv_zero, iteratedDeriv_one]
  rw [show (1 + 1 : ℝ) = 2 by norm_num]

/-- Third-order specialization of `ODE.dampedBinomialOp`:
`e'''(t) + (3 * lam) • e''(t) + (3 * lam ^ 2) • deriv e t + lam ^ 3 • e(t)`. -/
theorem dampedBinomialOp_three (lam : ℝ) (e : ℝ → E) (t : ℝ) :
    dampedBinomialOp lam 3 e t =
      iteratedDeriv 3 e t + (3 * lam) • iteratedDeriv 2 e t +
        (3 * lam ^ 2) • deriv e t + lam ^ 3 • e t := by
  rw [dampedBinomialOp_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose, Nat.sub_zero, Nat.reduceSub, Nat.cast_one, Nat.cast_add,
    add_zero, one_mul, pow_zero, pow_one, one_smul, iteratedDeriv_zero, iteratedDeriv_one]
  rw [show (1 + (1 + 1) : ℝ) = 3 by norm_num, show ((1 + 1) + 1 : ℝ) = 3 by norm_num]

end DampedOperators

/-! ### 2. Exponential Shift Conjugation and Binomial Operator Equivalence -/

section BinomialEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating-factor product rule for `s ↦ exp (lam * s) • e s`: if `HasDerivAt e e' t`, then
`s ↦ exp (lam * s) • e s` has derivative `exp (lam * t) • (e' + lam • e t)` at `t`. -/
theorem hasDerivAt_exp_mul_smul {lam : ℝ} {e : ℝ → E} {e' : E} {t : ℝ}
    (he : HasDerivAt e e' t) :
    HasDerivAt (fun s ↦ Real.exp (lam * s) • e s)
      (Real.exp (lam * t) • (e' + lam • e t)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul lam).exp
  convert hexp.smul he using 1
  rw [smul_add, mul_smul, add_comm]

/-- First-order integrating-factor derivative in terms of `ODE.dampedError`: if `e` is
differentiable at `t`, then `s ↦ exp (lam * s) • e s` has derivative
`exp (lam * t) • dampedError lam e 1 t` at `t`. -/
theorem hasDerivAt_exp_mul_smul_dampedError_one {lam : ℝ} {e : ℝ → E} {t : ℝ}
    (he : DifferentiableAt ℝ e t) :
    HasDerivAt (fun s ↦ Real.exp (lam * s) • e s)
      (Real.exp (lam * t) • dampedError lam e 1 t) t :=
  hasDerivAt_exp_mul_smul he.hasDerivAt

/-- Pointwise exponential shift conjugation: if `e` is `C^m` at `t`, then
`iteratedDeriv m (fun s ↦ exp (lam * s) • e s) t = exp (lam * t) • dampedError lam e m t`. -/
theorem iteratedDeriv_exp_mul_smul_of_contDiffAt {lam : ℝ} {e : ℝ → E} {m : ℕ} {t : ℝ}
    (he : ContDiffAt ℝ m e t) :
    iteratedDeriv m (fun s ↦ Real.exp (lam * s) • e s) t =
      Real.exp (lam * t) • dampedError lam e m t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ m e s := by
      filter_upwards [he.eventually (by simp)] with s hs
      exact hs.of_le (by norm_cast; omega)
    have hcongr : iteratedDeriv m (fun r ↦ Real.exp (lam * r) • e r) =ᶠ[𝓝 t]
        fun s ↦ Real.exp (lam * s) • dampedError lam e m s := by
      filter_upwards [hev] with s hs using ih hs
    have hdm : ContDiffAt ℝ (1 : ℕ) (dampedError lam e m) t := by
      apply contDiffAt_dampedError
      simpa [Nat.add_comm] using he
    have hdiff : DifferentiableAt ℝ (dampedError lam e m) t :=
      hdm.differentiableAt (by simp)
    rw [iteratedDeriv_succ, hcongr.deriv_eq, (hasDerivAt_exp_mul_smul hdiff.hasDerivAt).deriv,
      dampedError_succ]

/-- Global exponential shift conjugation: for any `C^m` curve `e : ℝ → E`,
`iteratedDeriv m (fun s ↦ exp (lam * s) • e s) t = exp (lam * t) • dampedError lam e m t`. -/
theorem iteratedDeriv_exp_mul_smul {lam : ℝ} {e : ℝ → E} {m : ℕ}
    (he : ContDiff ℝ m e) (t : ℝ) :
    iteratedDeriv m (fun s ↦ Real.exp (lam * s) • e s) t =
      Real.exp (lam * t) • dampedError lam e m t :=
  iteratedDeriv_exp_mul_smul_of_contDiffAt he.contDiffAt

/-- Pointwise inverse exponential shift conjugation: if `g` is `C^m` at `t`, then
`dampedError lam (fun s ↦ exp (-lam * s) • g s) m t = exp (-lam * t) • iteratedDeriv m g t`. -/
theorem dampedError_exp_neg_mul_smul_of_contDiffAt {lam : ℝ} {g : ℝ → E} {m : ℕ} {t : ℝ}
    (hg : ContDiffAt ℝ m g t) :
    dampedError lam (fun s ↦ Real.exp (-lam * s) • g s) m t =
      Real.exp (-lam * t) • iteratedDeriv m g t := by
  let e : ℝ → E := fun s ↦ Real.exp (-lam * s) • g s
  have hexp : ContDiffAt ℝ m (fun s ↦ Real.exp (-lam * s)) t :=
    (((contDiff_const.mul contDiff_id).exp).contDiffAt (x := t))
  have he : ContDiffAt ℝ m e t := hexp.smul hg
  have hcancel : (fun s ↦ Real.exp (lam * s) • e s) = g := by
    funext s
    simp only [e, smul_smul, ← Real.exp_add]
    ring_nf
    simp
  have hshift := iteratedDeriv_exp_mul_smul_of_contDiffAt (lam := lam) he
  rw [hcancel] at hshift
  calc dampedError lam e m t
      = (Real.exp (-lam * t) * Real.exp (lam * t)) • dampedError lam e m t := by
          rw [← Real.exp_add]; ring_nf; simp
    _ = Real.exp (-lam * t) • (Real.exp (lam * t) • dampedError lam e m t) :=
          mul_smul _ _ _
    _ = Real.exp (-lam * t) • iteratedDeriv m g t := by rw [← hshift]

/-- Global inverse exponential shift conjugation: for any `C^m` curve `g : ℝ → E`,
`dampedError lam (fun s ↦ exp (-lam * s) • g s) m t = exp (-lam * t) • iteratedDeriv m g t`. -/
theorem dampedError_exp_neg_mul_smul {lam : ℝ} {g : ℝ → E} {m : ℕ}
    (hg : ContDiff ℝ m g) (t : ℝ) :
    dampedError lam (fun s ↦ Real.exp (-lam * s) • g s) m t =
      Real.exp (-lam * t) • iteratedDeriv m g t :=
  dampedError_exp_neg_mul_smul_of_contDiffAt hg.contDiffAt

private lemma iteratedDeriv_exp_const_mul_apply (lam : ℝ) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ ↦ Real.exp (lam * s)) t = lam ^ j * Real.exp (lam * t) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have hfun : iteratedDeriv j (fun s : ℝ ↦ Real.exp (lam * s)) =
        fun s ↦ lam ^ j * Real.exp (lam * s) := funext ih
    have hd : HasDerivAt (fun s : ℝ ↦ lam ^ j * Real.exp (lam * s))
        (lam ^ (j + 1) * Real.exp (lam * t)) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul lam).exp
      convert hexp.const_mul (lam ^ j) using 1
      ring
    rw [iteratedDeriv_succ, hfun, hd.deriv]

/-- Pointwise **binomial operator equivalence**: if `e : ℝ → E` is `C^m` at `t`, then the recursive
damped error `ODE.dampedError lam e m t` equals `ODE.dampedBinomialOp lam m e t`. -/
theorem dampedError_eq_dampedBinomialOp_of_contDiffAt {lam : ℝ} {e : ℝ → E} {m : ℕ} {t : ℝ}
    (he : ContDiffAt ℝ m e t) :
    dampedError lam e m t = dampedBinomialOp lam m e t := by
  have hexp : ContDiffWithinAt ℝ m (fun s : ℝ ↦ Real.exp (lam * s)) univ t :=
    contDiffWithinAt_univ.mpr (((contDiff_const.mul contDiff_id).exp).contDiffAt (x := t))
  have he_univ : ContDiffWithinAt ℝ m e univ t := contDiffWithinAt_univ.mpr he
  have hleib := iteratedDerivWithin_smul (mem_univ t) uniqueDiffOn_univ hexp he_univ
  simp only [iteratedDerivWithin_univ] at hleib
  have hshift := iteratedDeriv_exp_mul_smul_of_contDiffAt (lam := lam) he
  have hprod : Real.exp (lam * t) • dampedError lam e m t =
      Real.exp (lam * t) • dampedBinomialOp lam m e t := by
    rw [← hshift]
    refine hleib.trans ?_
    rw [dampedBinomialOp_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_exp_const_mul_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    ring
  calc dampedError lam e m t
      = (Real.exp (-lam * t) * Real.exp (lam * t)) • dampedError lam e m t := by
          rw [← Real.exp_add]; ring_nf; simp
    _ = Real.exp (-lam * t) • (Real.exp (lam * t) • dampedError lam e m t) :=
          mul_smul _ _ _
    _ = Real.exp (-lam * t) • (Real.exp (lam * t) • dampedBinomialOp lam m e t) := by
          rw [hprod]
    _ = (Real.exp (-lam * t) * Real.exp (lam * t)) • dampedBinomialOp lam m e t :=
          (mul_smul _ _ _).symm
    _ = dampedBinomialOp lam m e t := by
          rw [← Real.exp_add]; ring_nf; simp

/-- Global **binomial operator equivalence**: for any `C^m` curve `e : ℝ → E`,
`dampedError lam e m t = dampedBinomialOp lam m e t` for all `t : ℝ`. -/
theorem dampedError_eq_dampedBinomialOp {lam : ℝ} {e : ℝ → E} {m : ℕ}
    (he : ContDiff ℝ m e) (t : ℝ) :
    dampedError lam e m t = dampedBinomialOp lam m e t :=
  dampedError_eq_dampedBinomialOp_of_contDiffAt he.contDiffAt

/-- Equivalence between vanishing of the recursive damped error `ODE.dampedError` and vanishing of
the binomial differential operator `ODE.dampedBinomialOp` on `C^m` curves. -/
theorem dampedError_eq_zero_iff_dampedBinomialOp_eq_zero {lam : ℝ} {e : ℝ → E} {m : ℕ}
    (he : ContDiff ℝ m e) :
    (∀ t, dampedError lam e m t = 0) ↔ (∀ t, dampedBinomialOp lam m e t = 0) := by
  simp_rw [dampedError_eq_dampedBinomialOp he]

/-- Explicit second-order expansion of `ODE.dampedError` for `C²` curves:
`dampedError lam e 2 t = iteratedDeriv 2 e t + (2 * lam) • deriv e t + lam ^ 2 • e t`. -/
theorem dampedError_two {lam : ℝ} {e : ℝ → E} (he : ContDiff ℝ 2 e) (t : ℝ) :
    dampedError lam e 2 t =
      iteratedDeriv 2 e t + (2 * lam) • deriv e t + lam ^ 2 • e t := by
  rw [dampedError_eq_dampedBinomialOp he, dampedBinomialOp_two]

/-- Explicit third-order expansion of `ODE.dampedError` for `C³` curves:
`dampedError lam e 3 t = iteratedDeriv 3 e t + (3 * lam) • iteratedDeriv 2 e t +
  (3 * lam ^ 2) • deriv e t + lam ^ 3 • e t`. -/
theorem dampedError_three {lam : ℝ} {e : ℝ → E} (he : ContDiff ℝ 3 e) (t : ℝ) :
    dampedError lam e 3 t =
      iteratedDeriv 3 e t + (3 * lam) • iteratedDeriv 2 e t +
        (3 * lam ^ 2) • deriv e t + lam ^ 3 • e t := by
  rw [dampedError_eq_dampedBinomialOp he, dampedBinomialOp_three]

/-- `ODE.dampedError` maps the zero curve to `0` at every order `m`. -/
@[simp]
theorem dampedError_zero_fun (lam : ℝ) (m : ℕ) (t : ℝ) :
    dampedError lam (0 : ℝ → E) m t = 0 := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hfun : dampedError lam (0 : ℝ → E) m = 0 := funext ih
    rw [dampedError_succ, hfun]
    simp

/-- Real-scalar homogeneity of `ODE.dampedError` at arbitrary order `m` (requiring no regularity
hypotheses). -/
theorem dampedError_smul (lam c : ℝ) (e : ℝ → E) (m : ℕ) (t : ℝ) :
    dampedError lam (c • e) m t = c • dampedError lam e m t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hfun : dampedError lam (c • e) m = c • dampedError lam e m := funext ih
    rw [dampedError_succ, hfun, deriv_const_smul_field, dampedError_succ, Pi.smul_apply,
      smul_add, smul_comm lam c]

/-- Additivity of `ODE.dampedError` of order `m` on `C^m` curves. -/
theorem dampedError_add {lam : ℝ} {e₁ e₂ : ℝ → E} {m : ℕ}
    (he₁ : ContDiff ℝ m e₁) (he₂ : ContDiff ℝ m e₂) (t : ℝ) :
    dampedError lam (e₁ + e₂) m t = dampedError lam e₁ m t + dampedError lam e₂ m t := by
  have hadd : ContDiff ℝ m (e₁ + e₂) := he₁.add he₂
  rw [dampedError_eq_dampedBinomialOp hadd, dampedError_eq_dampedBinomialOp he₁,
    dampedError_eq_dampedBinomialOp he₂, dampedBinomialOp_apply, dampedBinomialOp_apply,
    dampedBinomialOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((m - j : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_le m j
  rw [iteratedDeriv_add (he₁.contDiffAt.of_le hj) (he₂.contDiffAt.of_le hj), smul_add]

/-- Subtractivity of `ODE.dampedError` of order `m` on `C^m` curves. -/
theorem dampedError_sub {lam : ℝ} {e₁ e₂ : ℝ → E} {m : ℕ}
    (he₁ : ContDiff ℝ m e₁) (he₂ : ContDiff ℝ m e₂) (t : ℝ) :
    dampedError lam (e₁ - e₂) m t = dampedError lam e₁ m t - dampedError lam e₂ m t := by
  have hneg_cont : ContDiff ℝ m (-e₂) := he₂.neg
  have hneg : dampedError lam (-e₂) m t = -dampedError lam e₂ m t := by
    simpa only [neg_one_smul] using dampedError_smul lam (-1) e₂ m t
  rw [sub_eq_add_neg, dampedError_add he₁ hneg_cont, hneg, sub_eq_add_neg]

/-- Finite-sum linearity of `ODE.dampedError` of order `m` on `C^m` curves. -/
theorem dampedError_sum {ι : Type*} (lam : ℝ) (s : Finset ι) {e : ι → ℝ → E} {m : ℕ}
    (he : ∀ i ∈ s, ContDiff ℝ m (e i)) (t : ℝ) :
    dampedError lam (∑ i ∈ s, e i) m t = ∑ i ∈ s, dampedError lam (e i) m t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hes : ∀ j ∈ s, ContDiff ℝ m (e j) := fun j hj ↦ he j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiff ℝ m (∑ j ∈ s, e j) := by
      rw [show (∑ j ∈ s, e j) = fun τ ↦ ∑ j ∈ s, e j τ from funext fun τ ↦ Finset.sum_apply τ s e]
      exact ContDiff.sum fun j hj ↦ hes j hj
    rw [Finset.sum_insert hi, dampedError_add (he i (Finset.mem_insert_self i s)) hsum,
      ih hes, Finset.sum_insert hi]

end BinomialEquivalence

/-! ### 3. Polynomial-Exponential Solution Classification and Initial-Value Formulas -/

section SolutionClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any normed-space polynomial `t ↦ ∑ k : Fin m, (t ^ k) • c k` of degree strictly below `m` lies
in the kernel of `iteratedDeriv m`. -/
theorem iteratedDeriv_sum_pow_smul_eq_zero (m : ℕ) (c : Fin m → E) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ ∑ k : Fin m, (s ^ (k : ℕ)) • c k) t = 0 := by
  rw [iteratedDeriv_fun_sum
    fun (k : Fin m) _ ↦ ((contDiff_id.pow (k : ℕ)).smul contDiff_const).contDiffAt]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [iteratedDeriv_smul_const ((contDiff_id.pow (k : ℕ)).contDiffAt) (c k), iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr k.isLt]
  simp

/-- Factorial-normalized normed-space Taylor polynomials of degree `< m` lie in the kernel of
`iteratedDeriv m`. -/
theorem iteratedDeriv_taylor_sum_eq_zero (m : ℕ) (c : Fin m → E) (t : ℝ) :
    iteratedDeriv m
      (fun s : ℝ ↦ ∑ k : Fin m, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k) t = 0 := by
  have hrew : (fun s : ℝ ↦ ∑ k : Fin m, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k) =
      fun s : ℝ ↦ ∑ k : Fin m, (s ^ (k : ℕ)) • (((k : ℕ).factorial : ℝ)⁻¹ • c k) := by
    funext s
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]
  rw [hrew]
  exact iteratedDeriv_sum_pow_smul_eq_zero m _ t

/-- Evaluating the `j`-th iterated derivative (`j : Fin m`) at `0` recovers the `j`-th coefficient
of a factorial-normalized normed-space Taylor polynomial. -/
theorem iteratedDeriv_taylor_sum_zero_apply {m : ℕ} (c : Fin m → E) (j : Fin m) :
    iteratedDeriv (j : ℕ)
      (fun s : ℝ ↦ ∑ k : Fin m, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k) 0 = c j := by
  rw [iteratedDeriv_fun_sum fun (k : Fin m) _ ↦
    (((contDiff_id.pow (k : ℕ)).div_const _).smul contDiff_const).contDiffAt]
  have hterm : ∀ k : Fin m,
      iteratedDeriv (j : ℕ) (fun s : ℝ ↦ (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k) 0 =
        if k = j then c j else 0 := by
    intro k
    rw [iteratedDeriv_smul_const (((contDiff_id.pow (k : ℕ)).div_const _).contDiffAt) (c k),
      iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    by_cases hjk : (j : ℕ) = (k : ℕ)
    · have hkj : k = j := Fin.ext hjk.symm
      subst hkj
      have hfac : (((k : ℕ).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [hfac]
    · have hkj : k ≠ j := fun h ↦ hjk (congrArg Fin.val h).symm
      simp [hjk, hkj]
  simp_rw [hterm]
  simp

/-- Exact normed-space Taylor representation of the kernel of `iteratedDeriv m`: if `g : ℝ → E` is
`C^m` and `iteratedDeriv m g t = 0` for all `t`, then `g` equals its degree-`< m` Taylor polynomial
at `0`. -/
theorem eq_taylor_sum_of_iteratedDeriv_eq_zero {g : ℝ → E} {m : ℕ}
    (hg : ContDiff ℝ m g) (h0 : ∀ t, iteratedDeriv m g t = 0) (t : ℝ) :
    g t = ∑ k : Fin m, (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • iteratedDeriv (k : ℕ) g 0 := by
  induction m generalizing g t with
  | zero => simpa using h0 t
  | succ m ih =>
    have hg_succ : ContDiff ℝ ((m : WithTop ℕ∞) + 1) g := by exact_mod_cast hg
    have hdg_cont : ContDiff ℝ m (deriv g) := hg_succ.deriv'
    have hg_diff : Differentiable ℝ g := (contDiff_succ_iff_deriv.mp hg_succ).1
    have hdg_zero : ∀ s, iteratedDeriv m (deriv g) s = 0 := fun s ↦ by
      rw [← iteratedDeriv_succ', h0 s]
    have hdg_eq : ∀ s, deriv g s =
        ∑ k : Fin m, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
          iteratedDeriv ((k : ℕ) + 1) g 0 := by
      intro s
      rw [ih hdg_cont hdg_zero s]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_succ']
    let P : ℝ → E := fun s ↦
      ∑ k : Fin (m + 1), (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • iteratedDeriv (k : ℕ) g 0
    have hP_deriv : ∀ s, HasDerivAt P (deriv g s) s := by
      intro s
      have hP_split : P = fun r ↦ g 0 + ∑ k : Fin m,
          (r ^ ((k : ℕ) + 1) / (((k : ℕ) + 1).factorial : ℝ)) •
            iteratedDeriv ((k : ℕ) + 1) g 0 := by
        funext r
        simp [P, Fin.sum_univ_succ]
      rw [hP_split, hdg_eq s]
      have hsum_deriv : HasDerivAt
          (fun r : ℝ ↦ ∑ k : Fin m,
            (r ^ ((k : ℕ) + 1) / (((k : ℕ) + 1).factorial : ℝ)) •
              iteratedDeriv ((k : ℕ) + 1) g 0)
          (∑ k : Fin m, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
            iteratedDeriv ((k : ℕ) + 1) g 0) s := by
        refine HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ ?_
        have hpow : HasDerivAt (fun r : ℝ ↦ r ^ ((k : ℕ) + 1))
            ((((k : ℕ) + 1 : ℕ) : ℝ) * s ^ (k : ℕ)) s := by
          simpa using hasDerivAt_pow ((k : ℕ) + 1) s
        have hdiv : HasDerivAt
            (fun r : ℝ ↦ r ^ ((k : ℕ) + 1) / (((k : ℕ) + 1).factorial : ℝ))
            (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) s := by
          convert hpow.div_const (((k : ℕ) + 1).factorial : ℝ) using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hk1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp [hk1]
        exact hdiv.smul_const (iteratedDeriv ((k : ℕ) + 1) g 0)
      simpa only [zero_add] using (hasDerivAt_const s (g 0)).fun_add hsum_deriv
    have hsub_deriv : ∀ s, HasDerivAt (fun r ↦ g r - P r) 0 s := fun s ↦ by
      simpa only [sub_self] using (hg_diff s).hasDerivAt.fun_sub (hP_deriv s)
    have hconst : g t - P t = g 0 - P 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hsub_deriv s).differentiableAt)
        (fun s ↦ (hsub_deriv s).deriv) t 0
    have hP0 : P 0 = g 0 := by
      simp [P, Fin.sum_univ_succ]
    rw [hP0, sub_self, sub_eq_zero] at hconst
    exact hconst

/-- Arbitrary-basepoint normed-space Taylor representation of the kernel of `iteratedDeriv m`
centered at `t₀ : ℝ`. -/
theorem eq_taylor_sum_sub_of_iteratedDeriv_eq_zero {g : ℝ → E} {m : ℕ}
    (hg : ContDiff ℝ m g) (h0 : ∀ t, iteratedDeriv m g t = 0) (t₀ t : ℝ) :
    g t = ∑ k : Fin m,
      ((t - t₀) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • iteratedDeriv (k : ℕ) g t₀ := by
  let h : ℝ → E := fun s ↦ g (t₀ + s)
  have hh : ContDiff ℝ m h := hg.comp (contDiff_const.add contDiff_id)
  have hh0 : ∀ s, iteratedDeriv m h s = 0 := fun s ↦ by
    simp only [h, iteratedDeriv_comp_const_add, h0]
  have heq := eq_taylor_sum_of_iteratedDeriv_eq_zero hh hh0 (t - t₀)
  have harg : h (t - t₀) = g t := by simp [h]
  rw [← harg, heq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [h, iteratedDeriv_comp_const_add, add_zero]

/-- Characterization of `∀ t, iteratedDeriv m g t = 0` for `C^m` normed-space curves by equality
with their Taylor polynomial at `0`. -/
theorem iteratedDeriv_eq_zero_iff_eq_taylor_sum {g : ℝ → E} {m : ℕ} (hg : ContDiff ℝ m g) :
    (∀ t, iteratedDeriv m g t = 0) ↔
      ∀ t, g t = ∑ k : Fin m,
        (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • iteratedDeriv (k : ℕ) g 0 := by
  refine ⟨fun h0 t ↦ eq_taylor_sum_of_iteratedDeriv_eq_zero hg h0 t, fun h t ↦ ?_⟩
  rw [show g = fun s ↦ ∑ k : Fin m,
    (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • iteratedDeriv (k : ℕ) g 0 from funext h]
  exact iteratedDeriv_taylor_sum_eq_zero m _ t

/-- Characterization of `∀ t, iteratedDeriv m g t = 0` for `C^m` normed-space curves by existence
of polynomial coefficients `c : Fin m → E`. -/
theorem iteratedDeriv_eq_zero_iff_exists_poly {g : ℝ → E} {m : ℕ} (hg : ContDiff ℝ m g) :
    (∀ t, iteratedDeriv m g t = 0) ↔
      ∃ c : Fin m → E, ∀ t, g t = ∑ k : Fin m, (t ^ (k : ℕ)) • c k := by
  refine ⟨fun h0 ↦ ⟨fun k ↦ (((k : ℕ).factorial : ℝ)⁻¹) • iteratedDeriv (k : ℕ) g 0, fun t ↦ ?_⟩,
    fun ⟨c, hc⟩ t ↦ ?_⟩
  · rw [eq_taylor_sum_of_iteratedDeriv_eq_zero hg h0 t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]
  · rw [show g = fun s ↦ ∑ k : Fin m, (s ^ (k : ℕ)) • c k from funext hc]
    exact iteratedDeriv_sum_pow_smul_eq_zero m c t

/-- Every polynomial-exponential mode `t ↦ exp (-lam * t) • ∑ k : Fin m, (t ^ k) • c k` is `C^n`
for every `n : WithTop ℕ∞` (including `C^∞` and real-analytic `C^ω`, i.e., `n = ⊤`). -/
theorem contDiff_exp_neg_mul_smul_poly {n : WithTop ℕ∞} (lam : ℝ) (m : ℕ) (c : Fin m → E) :
    ContDiff ℝ n (fun t : ℝ ↦ Real.exp (-lam * t) • ∑ k : Fin m, (t ^ (k : ℕ)) • c k) :=
  ((contDiff_const.mul contDiff_id).exp).smul
    (ContDiff.sum fun k _ ↦ (contDiff_id.pow (k : ℕ)).smul contDiff_const)

/-- Every polynomial-exponential mode `t ↦ exp (-lam * t) • ∑ k : Fin m, (t ^ k) • c k` satisfies
`dampedError lam e m t = 0` everywhere. -/
theorem dampedError_exp_neg_mul_smul_poly_eq_zero (lam : ℝ) (m : ℕ) (c : Fin m → E) (t : ℝ) :
    dampedError lam
      (fun s : ℝ ↦ Real.exp (-lam * s) • ∑ k : Fin m, (s ^ (k : ℕ)) • c k) m t = 0 := by
  have hp : ContDiff ℝ m (fun s : ℝ ↦ ∑ k : Fin m, (s ^ (k : ℕ)) • c k) :=
    ContDiff.sum fun k _ ↦ (contDiff_id.pow (k : ℕ)).smul contDiff_const
  rw [dampedError_exp_neg_mul_smul hp t, iteratedDeriv_sum_pow_smul_eq_zero, smul_zero]

/-- Every polynomial-exponential mode `t ↦ exp (-lam * t) • ∑ k : Fin m, (t ^ k) • c k` lies in
the kernel of `ODE.dampedBinomialOp lam m`. -/
theorem dampedBinomialOp_exp_neg_mul_smul_poly_eq_zero
    (lam : ℝ) (m : ℕ) (c : Fin m → E) (t : ℝ) :
    dampedBinomialOp lam m
      (fun s : ℝ ↦ Real.exp (-lam * s) • ∑ k : Fin m, (s ^ (k : ℕ)) • c k) t = 0 := by
  rw [← dampedError_eq_dampedBinomialOp (contDiff_exp_neg_mul_smul_poly lam m c) t,
    dampedError_exp_neg_mul_smul_poly_eq_zero]

/-- Evaluating the `j`-th damped error (`j : Fin m`) at `t = 0` on the factorial-normalized
polynomial-exponential mode recovers `c j` directly. -/
theorem dampedError_exp_neg_mul_smul_taylor_zero (lam : ℝ) {m : ℕ} (c : Fin m → E) (j : Fin m) :
    dampedError lam
      (fun s : ℝ ↦ Real.exp (-lam * s) •
        ∑ k : Fin m, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k) (j : ℕ) 0 = c j := by
  have hp : ContDiff ℝ (j : ℕ)
      (fun s : ℝ ↦ ∑ k : Fin m, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k) :=
    ContDiff.sum fun k _ ↦ ((contDiff_id.pow (k : ℕ)).div_const _).smul contDiff_const
  rw [dampedError_exp_neg_mul_smul hp 0, mul_zero, Real.exp_zero, one_smul,
    iteratedDeriv_taylor_sum_zero_apply]

/-- **Unique initial-jet representation** for the repeated-root damped hierarchy: if `e : ℝ → E` is
`C^m` and satisfies `dampedError lam e m t = 0` for all `t`, then
`e t = exp (-lam * t) • ∑ k : Fin m, (t ^ k / k!) • dampedError lam e k 0`. -/
theorem eq_exp_smul_sum_dampedError_zero {lam : ℝ} {e : ℝ → E} {m : ℕ}
    (he : ContDiff ℝ m e) (h0 : ∀ t, dampedError lam e m t = 0) (t : ℝ) :
    e t = Real.exp (-lam * t) •
      ∑ k : Fin m, (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • dampedError lam e (k : ℕ) 0 := by
  let g : ℝ → E := fun s ↦ Real.exp (lam * s) • e s
  have hg : ContDiff ℝ m g := ((contDiff_const.mul contDiff_id).exp).smul he
  have hg0 : ∀ s, iteratedDeriv m g s = 0 := fun s ↦ by
    rw [iteratedDeriv_exp_mul_smul he s, h0 s, smul_zero]
  have hgt := eq_taylor_sum_of_iteratedDeriv_eq_zero hg hg0 t
  have hg_jet : ∀ k : Fin m, iteratedDeriv (k : ℕ) g 0 = dampedError lam e (k : ℕ) 0 := by
    intro k
    have hk : ContDiff ℝ (k : ℕ) e := he.of_le (by exact_mod_cast k.isLt.le)
    simpa using iteratedDeriv_exp_mul_smul (lam := lam) hk 0
  calc e t
      = (Real.exp (-lam * t) * Real.exp (lam * t)) • e t := by
          rw [← Real.exp_add]; ring_nf; simp
    _ = Real.exp (-lam * t) • g t := mul_smul _ _ _
    _ = Real.exp (-lam * t) •
          ∑ k : Fin m, (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
            dampedError lam e (k : ℕ) 0 := by
          rw [hgt]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hg_jet k]

/-- Arbitrary-initial-time representation for the repeated-root damped hierarchy centered at
`t₀ : ℝ`. -/
theorem eq_exp_smul_sum_dampedError_sub {lam : ℝ} {e : ℝ → E} {m : ℕ}
    (he : ContDiff ℝ m e) (h0 : ∀ t, dampedError lam e m t = 0) (t₀ t : ℝ) :
    e t = Real.exp (-lam * (t - t₀)) •
      ∑ k : Fin m, ((t - t₀) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
        dampedError lam e (k : ℕ) t₀ := by
  let g : ℝ → E := fun s ↦ Real.exp (lam * s) • e s
  have hg : ContDiff ℝ m g := ((contDiff_const.mul contDiff_id).exp).smul he
  have hg0 : ∀ s, iteratedDeriv m g s = 0 := fun s ↦ by
    rw [iteratedDeriv_exp_mul_smul he s, h0 s, smul_zero]
  have hgt := eq_taylor_sum_sub_of_iteratedDeriv_eq_zero hg hg0 t₀ t
  have hg_jet : ∀ k : Fin m,
      iteratedDeriv (k : ℕ) g t₀ = Real.exp (lam * t₀) • dampedError lam e (k : ℕ) t₀ := by
    intro k
    have hk : ContDiff ℝ (k : ℕ) e := he.of_le (by exact_mod_cast k.isLt.le)
    exact iteratedDeriv_exp_mul_smul hk t₀
  calc e t
      = (Real.exp (-lam * t) * Real.exp (lam * t)) • e t := by
          rw [← Real.exp_add]; ring_nf; simp
    _ = Real.exp (-lam * t) • g t := mul_smul _ _ _
    _ = Real.exp (-lam * t) • ∑ k : Fin m,
          ((t - t₀) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
            (Real.exp (lam * t₀) • dampedError lam e (k : ℕ) t₀) := by
          rw [hgt]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hg_jet k]
    _ = Real.exp (-lam * (t - t₀)) • ∑ k : Fin m,
          ((t - t₀) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • dampedError lam e (k : ℕ) t₀ := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul, smul_smul, smul_smul]
          congr 1
          have hexp : Real.exp (-lam * t) * Real.exp (lam * t₀) = Real.exp (-lam * (t - t₀)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination ((t - t₀) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) * hexp

/-- Exact equivalence between `∀ t, dampedError lam e m t = 0` and the initial-jet
Taylor-exponential representation on `C^m` curves. -/
theorem dampedError_eq_zero_iff_eq_exp_smul_sum_dampedError_zero
    {lam : ℝ} {e : ℝ → E} {m : ℕ} (he : ContDiff ℝ m e) :
    (∀ t, dampedError lam e m t = 0) ↔
      ∀ t, e t = Real.exp (-lam * t) •
        ∑ k : Fin m, (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • dampedError lam e (k : ℕ) 0 := by
  refine ⟨fun h0 t ↦ eq_exp_smul_sum_dampedError_zero he h0 t, fun h t ↦ ?_⟩
  have hrew : e = fun s ↦ Real.exp (-lam * s) •
      ∑ k : Fin m, (s ^ (k : ℕ)) •
        ((((k : ℕ).factorial : ℝ)⁻¹) • dampedError lam e (k : ℕ) 0) := by
    funext s
    rw [h s]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]
  rw [hrew]
  exact dampedError_exp_neg_mul_smul_poly_eq_zero lam m _ t

/-- **Complete repeated-root classification** (`ODE.dampedError` version): a `C^m` curve `e : ℝ → E`
satisfies `∀ t, dampedError lam e m t = 0` if and only if there exist coefficients `c : Fin m → E`
such that `e t = exp (-lam * t) • ∑ k : Fin m, (t ^ k) • c k` for all `t`. -/
theorem dampedError_eq_zero_iff_exists_poly_exp
    {lam : ℝ} {e : ℝ → E} {m : ℕ} (he : ContDiff ℝ m e) :
    (∀ t, dampedError lam e m t = 0) ↔
      ∃ c : Fin m → E, ∀ t, e t = Real.exp (-lam * t) • ∑ k : Fin m, (t ^ (k : ℕ)) • c k := by
  refine ⟨fun h0 ↦ ⟨fun k ↦ (((k : ℕ).factorial : ℝ)⁻¹) • dampedError lam e (k : ℕ) 0, fun t ↦ ?_⟩,
    fun ⟨c, hc⟩ t ↦ ?_⟩
  · rw [eq_exp_smul_sum_dampedError_zero he h0 t]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]
  · rw [show e = fun s ↦ Real.exp (-lam * s) • ∑ k : Fin m, (s ^ (k : ℕ)) • c k from funext hc]
    exact dampedError_exp_neg_mul_smul_poly_eq_zero lam m c t

/-- **Complete repeated-root classification** (`ODE.dampedBinomialOp` version): a `C^m` curve
`e : ℝ → E` lies in the kernel of `ODE.dampedBinomialOp lam m` if and only if it is a degree-`< m`
polynomial-exponential mode with exponent `-lam`. -/
theorem dampedBinomialOp_eq_zero_iff_exists_poly_exp
    {lam : ℝ} {e : ℝ → E} {m : ℕ} (he : ContDiff ℝ m e) :
    (∀ t, dampedBinomialOp lam m e t = 0) ↔
      ∃ c : Fin m → E, ∀ t, e t = Real.exp (-lam * t) • ∑ k : Fin m, (t ^ (k : ℕ)) • c k := by
  rw [← dampedError_eq_zero_iff_dampedBinomialOp_eq_zero he,
    dampedError_eq_zero_iff_exists_poly_exp he]

/-- First-order initial-value formula (`HasDerivAt` version, requiring only differentiability
rather than `C¹` smoothness): if `HasDerivAt e (e' t) t` and `e' t + lam • e t = 0` for all `t`,
then `e t = exp (-lam * t) • e 0`. -/
theorem eq_exp_smul_of_hasDerivAt_add_smul_eq_zero {lam : ℝ} {e e' : ℝ → E}
    (hdiff : ∀ t, HasDerivAt e (e' t) t) (h0 : ∀ t, e' t + lam • e t = 0) (t : ℝ) :
    e t = Real.exp (-lam * t) • e 0 := by
  let g : ℝ → E := fun s ↦ Real.exp (lam * s) • e s
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    simpa [h0 s] using hasDerivAt_exp_mul_smul (lam := lam) (hdiff s)
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = e 0 := by simp [g]
  calc e t
      = (Real.exp (-lam * t) * Real.exp (lam * t)) • e t := by
          rw [← Real.exp_add]; ring_nf; simp
    _ = Real.exp (-lam * t) • g t := mul_smul _ _ _
    _ = Real.exp (-lam * t) • e 0 := by rw [hg_const, hg0]

/-- First-order initial-value formula (`ODE.dampedError` version, requiring only
`Differentiable ℝ e`): if `dampedError lam e 1 t = 0` for all `t`, then
`e t = exp (-lam * t) • e 0`. -/
theorem eq_exp_smul_of_dampedError_one_eq_zero {lam : ℝ} {e : ℝ → E}
    (he : Differentiable ℝ e) (h0 : ∀ t, dampedError lam e 1 t = 0) (t : ℝ) :
    e t = Real.exp (-lam * t) • e 0 :=
  eq_exp_smul_of_hasDerivAt_add_smul_eq_zero (fun s ↦ (he s).hasDerivAt) h0 t

/-- Second-order initial-value formula (`m = 2`): if `e : ℝ → E` is `C²` and satisfies
`dampedError lam e 2 t = 0` for all `t`, then
`e t = exp (-lam * t) • (e 0 + t • (deriv e 0 + lam • e 0))`. -/
theorem eq_exp_smul_of_dampedError_two_eq_zero {lam : ℝ} {e : ℝ → E}
    (he : ContDiff ℝ 2 e) (h0 : ∀ t, dampedError lam e 2 t = 0) (t : ℝ) :
    e t = Real.exp (-lam * t) • (e 0 + t • (deriv e 0 + lam • e 0)) := by
  rw [eq_exp_smul_sum_dampedError_zero he h0 t, Fin.sum_univ_two]
  simp [dampedError_zero_eq]

/-- Third-order initial-value formula (`m = 3`): if `e : ℝ → E` is `C³` and satisfies
`dampedError lam e 3 t = 0` for all `t`, then
`e t = exp (-lam * t) • (e 0 + t • (deriv e 0 + lam • e 0) +
  (t ^ 2 / 2) • (iteratedDeriv 2 e 0 + (2 * lam) • deriv e 0 + lam ^ 2 • e 0))`. -/
theorem eq_exp_smul_of_dampedError_three_eq_zero {lam : ℝ} {e : ℝ → E}
    (he : ContDiff ℝ 3 e) (h0 : ∀ t, dampedError lam e 3 t = 0) (t : ℝ) :
    e t = Real.exp (-lam * t) •
      (e 0 + t • (deriv e 0 + lam • e 0) +
        (t ^ 2 / 2) • (iteratedDeriv 2 e 0 + (2 * lam) • deriv e 0 + lam ^ 2 • e 0)) := by
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  rw [eq_exp_smul_sum_dampedError_zero he h0 t, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Nat.factorial, Nat.cast_zero, Nat.cast_succ, zero_add, mul_one, div_one,
    one_smul, dampedError_zero, dampedError_one, dampedError_two he2, add_assoc]
  rw [show (1 + 1 : ℝ) = 2 by norm_num]

end SolutionClassification

/-! ### 4. Quantitative Exponential Decay and Asymptotic Vanishing -/

section ExponentialDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every `lam > 0` and `k : ℕ`, `t ^ k * exp (-lam * t) → 0` as `t → +∞`. -/
theorem tendsto_pow_mul_exp_neg_mul_atTop {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-lam * t)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun t : ℝ ↦ (lam * t) ^ k * Real.exp (-(lam * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hlam)
  have hmul := hcomp.const_mul (lam ^ k)⁻¹
  rw [mul_zero] at hmul
  refine hmul.congr fun t ↦ ?_
  have hlk : lam ^ k ≠ 0 := pow_ne_zero k hlam.ne'
  rw [mul_pow, neg_mul]
  field_simp [hlk]

/-- Every polynomial-exponential mode `t ↦ exp (-lam * t) • ∑ k : Fin m, (t ^ k) • c k` with
strictly positive damping rate `lam > 0` converges to `0` as `t → +∞`. -/
theorem tendsto_exp_neg_mul_smul_poly_atTop {lam : ℝ} (hlam : 0 < lam)
    (m : ℕ) (c : Fin m → E) :
    Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) • ∑ k : Fin m, (t ^ (k : ℕ)) • c k) atTop (𝓝 0) := by
  have hrew : (fun t : ℝ ↦ Real.exp (-lam * t) • ∑ k : Fin m, (t ^ (k : ℕ)) • c k) =
      fun t : ℝ ↦ ∑ k : Fin m, (t ^ (k : ℕ) * Real.exp (-lam * t)) • c k := by
    funext t
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_comm]
  rw [hrew]
  suffices ∀ s : Finset (Fin m),
      Tendsto (fun t : ℝ ↦ ∑ k ∈ s, (t ^ (k : ℕ) * Real.exp (-lam * t)) • c k) atTop (𝓝 0) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    simpa only [zero_smul, add_zero] using
      ((tendsto_pow_mul_exp_neg_mul_atTop hlam (k : ℕ)).smul_const (c k)).add ih

/-- Asymptotic vanishing for the repeated-root damped hierarchy: if `lam > 0`, `e : ℝ → E` is `C^m`,
and `dampedError lam e m t = 0` for all `t`, then `e t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_dampedError_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {e : ℝ → E} {m : ℕ} (he : ContDiff ℝ m e) (h0 : ∀ t, dampedError lam e m t = 0) :
    Tendsto e atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := (dampedError_eq_zero_iff_exists_poly_exp he).mp h0
  rw [show e = fun t ↦ Real.exp (-lam * t) • ∑ k : Fin m, (t ^ (k : ℕ)) • c k from funext hc]
  exact tendsto_exp_neg_mul_smul_poly_atTop hlam m c

/-- Sub-critical weighted asymptotic vanishing: if `e : ℝ → E` is `C^m` with
`dampedError lam e m = 0` and `r < lam`, then `exp (r * t) • e t → 0` as `t → +∞`. -/
theorem tendsto_exp_mul_smul_of_dampedError_eq_zero {lam r : ℝ} (hr : r < lam)
    {e : ℝ → E} {m : ℕ} (he : ContDiff ℝ m e) (h0 : ∀ t, dampedError lam e m t = 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (r * t) • e t) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := (dampedError_eq_zero_iff_exists_poly_exp he).mp h0
  have hrew : (fun t : ℝ ↦ Real.exp (r * t) • e t) =
      fun t : ℝ ↦ Real.exp (-(lam - r) * t) • ∑ k : Fin m, (t ^ (k : ℕ)) • c k := by
    funext t
    rw [hc t, smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [hrew]
  exact tendsto_exp_neg_mul_smul_poly_atTop (sub_pos.mpr hr) m c

/-- Explicit quantitative sub-critical exponential bound: if `e : ℝ → E` is `C^m` with
`dampedError lam e m = 0`, then for every `r < lam` and every `t ≥ 0`,
`‖e t‖ ≤ (∑ k : Fin m, ‖dampedError lam e k 0‖ / (lam - r) ^ k) * exp (-r * t)`. -/
theorem norm_le_sum_dampedError_zero_mul_exp {lam r : ℝ} (hr : r < lam)
    {e : ℝ → E} {m : ℕ} (he : ContDiff ℝ m e) (h0 : ∀ t, dampedError lam e m t = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖e t‖ ≤
      (∑ k : Fin m, ‖dampedError lam e (k : ℕ) 0‖ / (lam - r) ^ (k : ℕ)) *
        Real.exp (-r * t) := by
  have hδ : 0 < lam - r := sub_pos.mpr hr
  rw [eq_exp_smul_sum_dampedError_zero he h0 t, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-lam * t) *
        ‖∑ k : Fin m, (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • dampedError lam e (k : ℕ) 0‖
      ≤ Real.exp (-lam * t) *
          ∑ k : Fin m, ‖(t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • dampedError lam e (k : ℕ) 0‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ k : Fin m,
          (Real.exp (-lam * t) * (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ))) *
            ‖dampedError lam e (k : ℕ) 0‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have htk : 0 ≤ t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) := by positivity
        rw [norm_smul, Real.norm_of_nonneg htk, mul_assoc]
    _ ≤ ∑ k : Fin m,
          (Real.exp (-r * t) / (lam - r) ^ (k : ℕ)) * ‖dampedError lam e (k : ℕ) 0‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hpow_exp :=
          Real.pow_div_factorial_le_exp ((lam - r) * t) (mul_nonneg hδ.le ht) (k : ℕ)
        have hδk : 0 < (lam - r) ^ (k : ℕ) := pow_pos hδ _
        rw [le_div_iff₀ hδk]
        calc Real.exp (-lam * t) * (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) * (lam - r) ^ (k : ℕ)
            = Real.exp (-lam * t) * (((lam - r) * t) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) := by
                rw [mul_pow]; ring
          _ ≤ Real.exp (-lam * t) * Real.exp ((lam - r) * t) :=
                mul_le_mul_of_nonneg_left hpow_exp (Real.exp_pos _).le
          _ = Real.exp (-r * t) := by
                rw [← Real.exp_add]; congr 1; ring
    _ = (∑ k : Fin m, ‖dampedError lam e (k : ℕ) 0‖ / (lam - r) ^ (k : ℕ)) *
          Real.exp (-r * t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring

/-- Existence of a nonnegative constant governing sub-critical exponential decay `O(exp (-r * t))`
on `[0, +∞)` for every `r < lam` whenever `e` is `C^m` and `dampedError lam e m = 0`. -/
theorem exists_norm_le_exp_of_dampedError_eq_zero {lam r : ℝ} (hr : r < lam)
    {e : ℝ → E} {m : ℕ} (he : ContDiff ℝ m e) (h0 : ∀ t, dampedError lam e m t = 0) :
    ∃ C ≥ 0, ∀ t ≥ 0, ‖e t‖ ≤ C * Real.exp (-r * t) := by
  have hδ : 0 < lam - r := sub_pos.mpr hr
  refine ⟨∑ k : Fin m, ‖dampedError lam e (k : ℕ) 0‖ / (lam - r) ^ (k : ℕ),
    Finset.sum_nonneg fun k _ ↦ by positivity,
    fun t ht ↦ norm_le_sum_dampedError_zero_mul_exp hr he h0 ht⟩

end ExponentialDecay

/-! ### 5. Hierarchy Separation and Threshold Sharpness Witnesses -/

section Witnesses

/-- General order-hierarchy separation on any real normed space: for any `m : ℕ`, `lam > 0`, and
`v₀ ≠ 0`, the mode `e(t) = exp (-lam * t) • ((t ^ m / m!) • v₀)` is real-analytic (`ContDiff ℝ ⊤`),
satisfies `dampedError lam e (m + 1) t = 0` everywhere and `e(t) → 0`, yet
`dampedError lam e m 0 = v₀ ≠ 0`. -/
theorem dampedError_succ_separation_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {lam : ℝ} (hlam : 0 < lam) {v₀ : E} (hv₀ : v₀ ≠ 0) :
    let e : ℝ → E := fun t ↦ Real.exp (-lam * t) • ((t ^ m / (m.factorial : ℝ)) • v₀)
    ContDiff ℝ ⊤ e ∧
      dampedError lam e m 0 = v₀ ∧
      dampedError lam e m 0 ≠ 0 ∧
      (∀ t, dampedError lam e (m + 1) t = 0) ∧
      Tendsto e atTop (𝓝 0) := by
  intro e
  let c : Fin (m + 1) → E := fun k ↦ if (k : ℕ) = m then v₀ else 0
  have he_eq : e = fun t ↦ Real.exp (-lam * t) •
      ∑ k : Fin (m + 1), (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k := by
    funext t
    simp only [e, c]
    congr 1
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro k _ hk
      have hne : (k : ℕ) ≠ m := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · simp
  have hjet : dampedError lam e m 0 = v₀ := by
    rw [he_eq]
    simpa [c] using dampedError_exp_neg_mul_smul_taylor_zero lam c (Fin.last m)
  have he_poly : e = fun t ↦ Real.exp (-lam * t) •
      ∑ k : Fin (m + 1), (t ^ (k : ℕ)) • ((((k : ℕ).factorial : ℝ)⁻¹) • c k) := by
    funext t
    rw [he_eq]
    refine congrArg (Real.exp (-lam * t) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [smul_smul, div_eq_mul_inv]
  refine ⟨?_, hjet, hjet.symm ▸ hv₀, ?_, ?_⟩
  · rw [he_poly]
    exact contDiff_exp_neg_mul_smul_poly lam (m + 1) _
  · intro t
    rw [he_poly]
    exact dampedError_exp_neg_mul_smul_poly_eq_zero lam (m + 1) _ t
  · rw [he_poly]
    exact tendsto_exp_neg_mul_smul_poly_atTop hlam (m + 1) _

/-- Second-order vs first-order hierarchy separation witness: for `lam > 0` and `v₀ ≠ 0`,
`e(t) = t • (exp (-lam * t) • v₀)` satisfies `∀ t, dampedError lam e 2 t = 0` and `e(t) → 0`,
while `dampedError lam e 1 0 = v₀ ≠ 0`. -/
theorem dampedError_two_separation_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : 0 < lam) {v₀ : E} (hv₀ : v₀ ≠ 0) :
    let e : ℝ → E := fun t ↦ t • (Real.exp (-lam * t) • v₀)
    ContDiff ℝ ⊤ e ∧
      dampedError lam e 1 0 = v₀ ∧
      dampedError lam e 1 0 ≠ 0 ∧
      (∀ t, dampedError lam e 2 t = 0) ∧
      Tendsto e atTop (𝓝 0) := by
  intro e
  have hrew : e = fun t ↦ Real.exp (-lam * t) • ((t ^ 1 / ((1 : ℕ).factorial : ℝ)) • v₀) := by
    funext t
    simp [e, smul_smul, mul_comm]
  rw [hrew]
  exact dampedError_succ_separation_witness 1 hlam hv₀

/-- Concrete nontrivial `m = 2` witness on `EuclideanSpace ℝ (Fin 2)` with `lam = 1`:
`e(t) = exp (-t) • (!₂[1, 0] + t • !₂[0, 1])` has nonzero initial error and nonzero first-order
damped error (`dampedError 1 e 1 ≠ 0`), while `dampedError 1 e 2 = 0` everywhere and `e(t) → 0`. -/
theorem dampedError_two_euclidean_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let e : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • (e₀ + t • e₁)
    ContDiff ℝ ⊤ e ∧
      dampedError 1 e 0 0 = e₀ ∧ e₀ ≠ 0 ∧
      dampedError 1 e 1 0 = e₁ ∧ dampedError 1 e 1 ≠ 0 ∧
      (∀ t, dampedError 1 e 2 t = 0) ∧
      Tendsto e atTop (𝓝 0) := by
  intro e₀ e₁ e
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 : (e₀ : Fin 2 → ℝ) 0 = 0 := by rw [h]; rfl
    norm_num [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 : (e₁ : Fin 2 → ℝ) 1 = 0 := by rw [h]; rfl
    norm_num [e₁] at h1
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
  have he_taylor : e = fun t ↦ Real.exp (-(1 : ℝ) * t) •
      ∑ k : Fin 2, (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k := by
    funext t
    simp [e, c, Fin.sum_univ_two]
  have he_poly : e = fun t ↦ Real.exp (-(1 : ℝ) * t) •
      ∑ k : Fin 2, (t ^ (k : ℕ)) • c k := by
    funext t
    simp [e, c, Fin.sum_univ_two]
  have hd0 : dampedError 1 e 0 0 = e₀ := by simp [e]
  have hd1 : dampedError 1 e 1 0 = e₁ := by
    rw [he_taylor]
    simpa [c] using dampedError_exp_neg_mul_smul_taylor_zero 1 c 1
  have hd1_ne : dampedError 1 e 1 ≠ 0 := by
    intro h
    exact he₁_ne (hd1 ▸ congrFun h 0)
  refine ⟨?_, hd0, he₀_ne, hd1, hd1_ne, ?_, ?_⟩
  · rw [he_poly]
    exact contDiff_exp_neg_mul_smul_poly 1 2 c
  · intro t
    rw [he_poly]
    exact dampedError_exp_neg_mul_smul_poly_eq_zero 1 2 c t
  · rw [he_poly]
    exact tendsto_exp_neg_mul_smul_poly_atTop zero_lt_one 2 c

/-- Concrete nontrivial `m = 3` witness on `EuclideanSpace ℝ (Fin 2)` with `lam = 1`:
`e(t) = exp (-t) • (!₂[1, 0] + t • !₂[0, 1] + (t ^ 2 / 2) • !₂[1, 0])` has `dampedError 1 e 1 ≠ 0`
and `dampedError 1 e 2 ≠ 0`, while `dampedError 1 e 3 = 0` everywhere and `e(t) → 0`. -/
theorem dampedError_three_euclidean_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let e : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ Real.exp (-t) • (e₀ + t • e₁ + (t ^ 2 / 2) • e₀)
    ContDiff ℝ ⊤ e ∧
      dampedError 1 e 1 0 = e₁ ∧ dampedError 1 e 1 ≠ 0 ∧
      dampedError 1 e 2 0 = e₀ ∧ dampedError 1 e 2 ≠ 0 ∧
      (∀ t, dampedError 1 e 3 t = 0) ∧
      Tendsto e atTop (𝓝 0) := by
  intro e₀ e₁ e
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 : (e₀ : Fin 2 → ℝ) 0 = 0 := by rw [h]; rfl
    norm_num [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 : (e₁ : Fin 2 → ℝ) 1 = 0 := by rw [h]; rfl
    norm_num [e₁] at h1
  let c : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, e₀]
  have he_taylor : e = fun t ↦ Real.exp (-(1 : ℝ) * t) •
      ∑ k : Fin 3, (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k := by
    funext t
    simp [e, c, Fin.sum_univ_three, Nat.factorial, add_assoc]
  have he_poly : e = fun t ↦ Real.exp (-(1 : ℝ) * t) •
      ∑ k : Fin 3, (t ^ (k : ℕ)) • ((((k : ℕ).factorial : ℝ)⁻¹) • c k) := by
    funext t
    rw [he_taylor]
    refine congrArg (Real.exp (-(1 : ℝ) * t) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [smul_smul, div_eq_mul_inv]
  have hd1 : dampedError 1 e 1 0 = e₁ := by
    rw [he_taylor]
    simpa [c] using dampedError_exp_neg_mul_smul_taylor_zero 1 c 1
  have hd2 : dampedError 1 e 2 0 = e₀ := by
    rw [he_taylor]
    simpa [c] using dampedError_exp_neg_mul_smul_taylor_zero 1 c 2
  have hd1_ne : dampedError 1 e 1 ≠ 0 := fun h ↦ he₁_ne (hd1 ▸ congrFun h 0)
  have hd2_ne : dampedError 1 e 2 ≠ 0 := fun h ↦ he₀_ne (hd2 ▸ congrFun h 0)
  refine ⟨?_, hd1, hd1_ne, hd2, hd2_ne, ?_, ?_⟩
  · rw [he_poly]
    exact contDiff_exp_neg_mul_smul_poly 1 3 _
  · intro t
    rw [he_poly]
    exact dampedError_exp_neg_mul_smul_poly_eq_zero 1 3 _ t
  · rw [he_poly]
    exact tendsto_exp_neg_mul_smul_poly_atTop zero_lt_one 3 _

/-- Sharpness of `0 < lam` at `lam = 0` on `EuclideanSpace ℝ (Fin 2)`: the affine trajectory
`e(t) = (1, t)` satisfies `dampedError 0 e 2 = 0` everywhere, yet `‖e(t)‖ → +∞` and `e` does not
converge to `0` as `t → +∞`. -/
theorem dampedError_sharpness_lam_zero_euclidean :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let e : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e₀ + t • e₁
    ContDiff ℝ ⊤ e ∧
      (∀ t, dampedError 0 e 2 t = 0) ∧
      Tendsto (fun t ↦ ‖e t‖) atTop atTop ∧
      ¬ Tendsto e atTop (𝓝 0) := by
  intro e₀ e₁ e
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
  have he_poly : e = fun t ↦ Real.exp (-(0 : ℝ) * t) • ∑ k : Fin 2, (t ^ (k : ℕ)) • c k := by
    funext t
    simp [e, c, Fin.sum_univ_two]
  have hnorm_ge : ∀ t ≥ (0 : ℝ), t ≤ ‖e t‖ := by
    intro t ht
    have hcoord : (e t : Fin 2 → ℝ) 1 = t := by simp [e, e₀, e₁]
    calc t = ‖(e t : Fin 2 → ℝ) 1‖ := by rw [hcoord, Real.norm_of_nonneg ht]
      _ ≤ ‖e t‖ := PiLp.norm_apply_le (e t) 1
  have hnorm_top : Tendsto (fun t ↦ ‖e t‖) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, hnorm_ge⟩) tendsto_id
  refine ⟨?_, ?_, hnorm_top, ?_⟩
  · rw [he_poly]
    exact contDiff_exp_neg_mul_smul_poly 0 2 c
  · intro t
    rw [he_poly]
    exact dampedError_exp_neg_mul_smul_poly_eq_zero 0 2 c t
  · intro hlim
    have h0 : Tendsto (fun t ↦ ‖e t‖) atTop (𝓝 0) := by
      simpa using hlim.norm
    exact not_tendsto_atTop_of_tendsto_nhds h0 hnorm_top

/-- Sharpness of `0 < lam` for negative damping (`lam = -1 < 0`): on any real normed space, for
`v₀ ≠ 0`, `e(t) = exp t • v₀` satisfies `dampedError (-1) e 1 = 0` everywhere, yet `‖e(t)‖ → +∞`
and `e` does not converge to `0` as `t → +∞`. -/
theorem dampedError_sharpness_lam_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₀ : E} (hv₀ : v₀ ≠ 0) :
    let e : ℝ → E := fun t ↦ Real.exp t • v₀
    ContDiff ℝ ⊤ e ∧
      (∀ t, dampedError (-1) e 1 t = 0) ∧
      Tendsto (fun t ↦ ‖e t‖) atTop atTop ∧
      ¬ Tendsto e atTop (𝓝 0) := by
  intro e
  let c : Fin 1 → E := ![v₀]
  have he_poly : e = fun t ↦ Real.exp (-(-1 : ℝ) * t) • ∑ k : Fin 1, (t ^ (k : ℕ)) • c k := by
    funext t
    simp [e, c]
  have hnorm_eq : (fun t : ℝ ↦ ‖e t‖) = fun t : ℝ ↦ Real.exp t * ‖v₀‖ := by
    funext t
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
  have hnorm_top : Tendsto (fun t ↦ ‖e t‖) atTop atTop := by
    rw [hnorm_eq]
    exact Real.tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.mpr hv₀)
  refine ⟨?_, ?_, hnorm_top, ?_⟩
  · rw [he_poly]
    exact contDiff_exp_neg_mul_smul_poly (-1) 1 c
  · intro t
    rw [he_poly]
    exact dampedError_exp_neg_mul_smul_poly_eq_zero (-1) 1 c t
  · intro hlim
    have h0 : Tendsto (fun t ↦ ‖e t‖) atTop (𝓝 0) := by
      simpa using hlim.norm
    exact not_tendsto_atTop_of_tendsto_nhds h0 hnorm_top

end Witnesses

end ODE
