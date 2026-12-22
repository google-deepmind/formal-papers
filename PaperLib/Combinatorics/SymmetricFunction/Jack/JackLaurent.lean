/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Laurent
public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackPoly

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability, Stable Jack Symmetric Functions, Jack Laurent Polynomials, and Positivity

This module develops the stability properties, infinite-variable limit, Laurent extension, and
multiplicative structure constants of the monic symmetric Jack polynomials `TauCeti.jackPoly`:

- **Index stability**: $\xi_i((\prod_k X_k) g) = (\prod_k X_k)(\xi_i g + g)$ and
  $P_{\lambda + (1^N)}(x; \theta) = (\prod_k X_k) P_\lambda(x; \theta)$.
- **Variable-truncation stability and stable Jack symmetric functions**:
  $P_{(\lambda, 0)}(x_0, \dots, x_{N-1}, 0; \theta) = P_\lambda(x_0, \dots, x_{N-1}; \theta)$,
  partition-indexed `TauCeti.jackPolyPart`, `TauCeti.stableJackP`,
  `TauCeti.SymmetricFunction.stableJackP`, dominance triangularity against `TauCeti.stableMsymm`,
  finite-alphabet basis `TauCeti.jackPolyBasis`, and stable basis `TauCeti.stableJackPBasis`.
- **Jack Laurent polynomials**: `TauCeti.jackLaurent` in `AddMonoidAlgebra ℝ (Fin N →₀ ℤ)` via
  index shifting, shift independence, compatibility with `TauCeti.toLaurentAlgHom`, symmetry,
  coefficient nonnegativity, monomial exponent bounds, positivity at $(1, \dots, 1)$, and the
  shifted symmetric Cherednik eigenfunction property.
- **Jack Littlewood–Richardson coefficients and Stanley's positivity conjecture**: normalized Jack
  polynomials `TauCeti.normJackPoly`, structure constants `TauCeti.jackLRCoeff`, normalization
  $\sum_\lambda c^\lambda_{\mu,\nu} = 1$, degree/leading-part support bounds, and the canonical
  conjecture predicate `TauCeti.StanleyJackPositivityConjecture` with unconditional base
  cases and non-vacuity witnesses.

## Main declarations

- `TauCeti.cherednikOp_prod_X_mul`, `TauCeti.jackPoly_add_one`: index stability.
- `TauCeti.aeval_snoc_zero_jackPoly`, `TauCeti.partTuple`, `TauCeti.jackPolyPart`,
  `TauCeti.jackPolyBasis`, `TauCeti.stableJackP`, `TauCeti.SymmetricFunction.stableJackP`,
  `TauCeti.stableJackPBasis`: variable stability and stable Jack basis.
- `TauCeti.jackLaurent`, `TauCeti.jackLaurent_eq_shift`, `TauCeti.jackLaurent_of_nonneg`,
  `TauCeti.jackLaurent_add_const`, `TauCeti.renameLaurent_jackLaurent`,
  `TauCeti.coeff_jackLaurent_nonneg`, `TauCeti.mem_support_jackLaurent_bounds`,
  `TauCeti.evalLaurentField_one_jackLaurent_pos`, `TauCeti.evalCherednik_jackLaurent_shift`.
- `TauCeti.normJackPoly`, `TauCeti.jackLRCoeff`, `TauCeti.normJackPoly_mul_eq_sum`,
  `TauCeti.sum_jackLRCoeff_eq_one`, `TauCeti.jackLRCoeff_eq_zero_of_sum_ne`,
  `TauCeti.jackLRCoeff_eq_zero_of_zero_lt`, `TauCeti.StanleyJackPositivityConjecture`.

## References

* Cesar Cuenca, Maciej Dołęga, *Discrete $N$-particle systems at high temperature through Jack
  generating functions*, arXiv:2502.13098 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-! ### Index Stability of Symmetric Jack Polynomials -/

section IndexStability

private lemma pderiv_prod_X_of_notMem {N : ℕ} (i : Fin N) (s : Finset (Fin N)) (hi : i ∉ s) :
    pderiv i (∏ k ∈ s, (X k : MvPolynomial (Fin N) ℝ)) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hia : i ≠ a := fun h ↦ hi (h ▸ mem_cons_self a s)
    have his : i ∉ s := fun h ↦ hi (mem_cons_of_mem h)
    rw [Finset.prod_cons, Derivation.leibniz, pderiv_X_of_ne hia.symm, ih his]
    simp

private lemma X_mul_pderiv_prod_X (N : ℕ) (i : Fin N) :
    (X i : MvPolynomial (Fin N) ℝ) * pderiv i (∏ k : Fin N, X k) = ∏ k : Fin N, X k := by
  have hsplit : (∏ k : Fin N, (X k : MvPolynomial (Fin N) ℝ)) =
      X i * ∏ k ∈ univ.erase i, X k :=
    (Finset.mul_prod_erase univ (fun k ↦ (X k : MvPolynomial (Fin N) ℝ)) (mem_univ i)).symm
  rw [hsplit, Derivation.leibniz, pderiv_X_self,
    pderiv_prod_X_of_notMem i (univ.erase i) (notMem_erase i univ)]
  simp

private lemma swapVar_prod_X {N : ℕ} (i j : Fin N) :
    swapVar i j (∏ k : Fin N, (X k : MvPolynomial (Fin N) ℝ)) = ∏ k : Fin N, X k := by
  rw [map_prod]
  refine Finset.prod_bij (fun k _ ↦ Equiv.swap i j k) (fun _ _ ↦ mem_univ _)
    (fun a _ b _ h ↦ (Equiv.swap i j).injective h)
    (fun k _ ↦ ⟨Equiv.swap i j k, mem_univ _, by simp⟩) (fun k _ ↦ swapVar_X i j k)

/-- Conjugation of Cherednik operators by the full variable product $\prod_k X_k$:
$\xi_i\bigl((\prod_k X_k) g\bigr) = (\prod_k X_k)\,(\xi_i g + g)$. -/
theorem cherednikOp_prod_X_mul {N : ℕ} (θ : ℝ) (i : Fin N) (g : MvPolynomial (Fin N) ℝ) :
    cherednikOp N θ i ((∏ k : Fin N, X k) * g) =
      (∏ k : Fin N, X k) * (cherednikOp N θ i g + g) := by
  set P : MvPolynomial (Fin N) ℝ := ∏ k : Fin N, X k
  have hswapP : ∀ a b : Fin N, swapVar a b P = P := swapVar_prod_X
  rw [cherednikOp_apply, cherednikOp_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hp1 : X i * (P * pderiv i g + g * pderiv i P) = P * (X i * pderiv i g + g) := by
    have hP : X i * pderiv i P = P := X_mul_pderiv_prod_X N i
    linear_combination g * hP
  have hdiv1 : ∑ j < i, X i * divDiff i j (P * g) =
      P * ∑ j < i, X i * divDiff i j g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [divDiff_mul_of_swapVar_eq (hswapP i j)]; ring
  have hdiv2 : ∑ j > i, X j * divDiff i j (P * g) =
      P * ∑ j > i, X j * divDiff i j g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [divDiff_mul_of_swapVar_eq (hswapP i j)]; ring
  rw [hp1, hdiv1, hdiv2]
  ring

private lemma evalCherednik_prod_X_mul {N : ℕ} (θ : ℝ) (f : MvPolynomial (Fin N) ℝ)
    (g : MvPolynomial (Fin N) ℝ) :
    evalCherednik N θ f ((∏ k : Fin N, X k) * g) =
      (∏ k : Fin N, X k) *
        evalCherednik N θ (aeval (fun i : Fin N ↦ X i + (1 : MvPolynomial (Fin N) ℝ)) f) g := by
  set P : MvPolynomial (Fin N) ℝ := ∏ k : Fin N, X k
  induction f using MvPolynomial.induction_on generalizing g with
  | C r =>
    simp only [aeval_C, evalCherednik_C,
      show algebraMap ℝ (MvPolynomial (Fin N) ℝ) r = C r from rfl]
    change r • (P * g) = P * (r • g)
    rw [mul_smul_comm]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq, mul_add]
  | mul_X p i ih =>
    simp only [map_mul, evalCherednik_X, mul_apply_eq_comp, aeval_X, map_add, map_one,
      LinearMap.add_apply]
    rw [cherednikOp_prod_X_mul, ih (cherednikOp N θ i g + g), map_add]
    rfl

/-- **Index stability of symmetric Jack polynomials**: shifting every part of an antitone
$\lambda$ by $+1$ multiplies $P_\lambda$ by $\prod_k X_k$. -/
theorem jackPoly_add_one {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) :
    jackPoly N θ (fun i ↦ lam i + 1) = (∏ k : Fin N, X k) * jackPoly N θ lam := by
  have hanti1 : Antitone (fun i : Fin N ↦ lam i + 1) :=
    fun a b hab ↦ Nat.add_le_add_right (hlam hab) 1
  set P : MvPolynomial (Fin N) ℝ := ∏ k : Fin N, X k
  have hPsym : P.IsSymmetric := fun σ ↦ by
    rw [map_prod]
    exact Finset.prod_bij (fun k _ ↦ σ k) (fun _ _ ↦ mem_univ _)
      (fun a _ b _ h ↦ σ.injective h) (fun k _ ↦ ⟨σ.symm k, mem_univ _, by simp⟩)
      (fun k _ ↦ rename_X σ k)
  refine (eq_jackPoly_of_evalCherednik hθ hanti1
    (hPsym.mul (isSymmetric_jackPoly hθ lam)) ?_ ?_).symm
  · intro f hf
    let shift : MvPolynomial (Fin N) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
      aeval fun i : Fin N ↦ X i + (1 : MvPolynomial (Fin N) ℝ)
    have hshift_sym : (shift f).IsSymmetric := fun σ ↦ by
      have hcomm : (rename (⇑σ)).comp shift = shift.comp (rename (⇑σ)) := by
        ext i; simp [shift]
      calc rename (⇑σ) (shift f) = ((rename (⇑σ)).comp shift) f := rfl
        _ = shift (rename (⇑σ) f) := congrArg (fun φ ↦ φ f) hcomm
        _ = shift f := by rw [hf σ]
    rw [evalCherednik_prod_X_mul, evalCherednik_jackPoly hθ hlam hshift_sym, mul_smul_comm]
    congr 1
    have hcomp : (MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ))).comp
        shift.toRingHom =
        MvPolynomial.eval (fun i : Fin N ↦ ((lam i + 1 : ℕ) : ℝ) - θ * (i.val : ℝ)) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp [shift]) (fun i ↦ ?_)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, shift, aeval_X,
        map_add, eval_X, map_one, Nat.cast_add, Nat.cast_one]
      ring
    exact RingHom.congr_fun hcomp f
  · have hP_mon : P = monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin N ↦ 1) (1 : ℝ) := by
      have h1 : (Finsupp.equivFunOnFinite.symm fun _ : Fin N ↦ (1 : ℕ)) =
          ∑ k : Fin N, Finsupp.single k 1 := by ext j; simp [Finsupp.single_apply]
      rw [h1]
      change (∏ k ∈ (univ : Finset (Fin N)), (X k : MvPolynomial (Fin N) ℝ)) = _
      induction (univ : Finset (Fin N)) using Finset.cons_induction with
      | empty => simp [monomial_zero']
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, X, monomial_mul_monomial, one_mul]
    have hadd : Finsupp.equivFunOnFinite.symm (fun i : Fin N ↦ lam i + 1) =
        Finsupp.equivFunOnFinite.symm (fun _ : Fin N ↦ 1) + Finsupp.equivFunOnFinite.symm lam := by
      ext i; simp [add_comm]
    rw [hP_mon, hadd, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left, one_mul,
      coeff_jackPoly_self hθ hlam]

/-- Shifting every part of an antitone $\lambda$ by $+k$ ($k : \mathbb{N}$) multiplies
$P_\lambda$ by $\prod_i X_i^k$. -/
theorem jackPoly_add_nat {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) (k : ℕ) :
    jackPoly N θ (fun i ↦ lam i + k) =
      (∏ i : Fin N, (X i : MvPolynomial (Fin N) ℝ) ^ k) * jackPoly N θ lam := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hanti : Antitone (fun i : Fin N ↦ lam i + k) :=
      fun a b hab ↦ Nat.add_le_add_right (hlam hab) k
    have hstep := jackPoly_add_one hθ hanti
    have hfun : (fun i : Fin N ↦ lam i + (k + 1)) = fun i ↦ (lam i + k) + 1 := by
      ext i; omega
    rw [hfun, hstep, ih, ← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']

end IndexStability

/-! ### Variable Stability and Stable Jack Symmetric Functions -/

section VariableStability

private lemma snoc_zero_pderiv {N : ℕ} (i : Fin N) (f : MvPolynomial (Fin (N + 1)) ℝ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0) (pderiv i.castSucc f) =
      pderiv i (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0) f) := by
  let φ : MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
  change φ (pderiv i.castSucc f) = pderiv i (φ f)
  induction f using MvPolynomial.induction_on with
  | C r => simp [φ]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j ih =>
    rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, ih]
    induction j using Fin.lastCases with
    | last => simp [φ]
    | cast k =>
      by_cases hik : k = i
      · subst hik; simp [φ]
      · have hne : k.castSucc ≠ i.castSucc := fun h ↦ hik (Fin.castSucc_injective N h)
        simp [φ, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hik]

private lemma snoc_zero_divDiff {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin (N + 1)) ℝ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0) (divDiff i.castSucc j.castSucc f) =
      divDiff i j (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0) f) := by
  let φ : MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
  by_cases hij : i = j
  · subst hij; simp [divDiff_self]
  · refine eq_divDiff_of_mul_eq hij ?_
    have hmul := congrArg φ (mul_divDiff i.castSucc j.castSucc f)
    have hswap : φ (swapVar i.castSucc j.castSucc f) = swapVar i j (φ f) := by
      have hcomp : φ.comp (swapVar i.castSucc j.castSucc).toAlgHom =
          (swapVar i j).toAlgHom.comp φ := by
        refine MvPolynomial.algHom_ext fun k ↦ ?_
        induction k using Fin.lastCases with
        | last =>
          have h1 : Fin.last N ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
          have h2 : Fin.last N ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
          simp [φ, swapVar_X_of_ne h1 h2]
        | cast k =>
          change φ (swapVar i.castSucc j.castSucc (X k.castSucc)) = swapVar i j (φ (X k.castSucc))
          rw [swapVar_X]
          simp only [φ, aeval_X, Fin.snoc_castSucc, swapVar_X]
          by_cases hki : k = i
          · subst hki; simp [Equiv.swap_apply_left]
          · by_cases hkj : k = j
            · subst hkj; simp [Equiv.swap_apply_right]
            · have h1 : k.castSucc ≠ i.castSucc := fun h ↦ hki (Fin.castSucc_injective N h)
              have h2 : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective N h)
              simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hki hkj]
      exact AlgHom.congr_fun hcomp f
    simpa only [map_mul, map_sub, φ, aeval_X, Fin.snoc_castSucc, hswap] using hmul

private lemma snoc_zero_cherednikOp {N : ℕ} (θ : ℝ) (i : Fin N)
    (f : MvPolynomial (Fin (N + 1)) ℝ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
        (cherednikOp (N + 1) θ i.castSucc f) =
      cherednikOp N θ i (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0) f) := by
  let φ : MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
  have h1 : ∑ j < i.castSucc, X i * φ (divDiff i.castSucc j f) =
      ∑ j < i, X i * divDiff i j (φ f) := by
    symm
    refine Finset.sum_bij (fun (j : Fin N) _ ↦ j.castSucc)
      (fun j hj ↦ mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr (mem_Iio.mp hj)))
      (fun a _ b _ h ↦ Fin.castSucc_injective N h)
      (fun j hj ↦ ⟨⟨j.val, lt_trans (Fin.lt_def.mp (mem_Iio.mp hj)) i.isLt⟩,
        mem_Iio.mpr (Fin.lt_def.mpr (show j.val < i.val from Fin.lt_def.mp (mem_Iio.mp hj))), rfl⟩)
      (fun j _ ↦ by rw [snoc_zero_divDiff])
  have h2 : ∑ j > i.castSucc, φ (X j) * φ (divDiff i.castSucc j f) =
      ∑ j > i, X j * divDiff i j (φ f) := by
    have hlast_in : Fin.last N ∈ Ioi i.castSucc := mem_Ioi.mpr (Fin.castSucc_lt_last i)
    rw [← Finset.add_sum_erase _ _ hlast_in]
    have hlast_zero : φ (X (Fin.last N)) * φ (divDiff i.castSucc (Fin.last N) f) = 0 := by
      simp [φ]
    rw [hlast_zero, zero_add]
    symm
    refine Finset.sum_bij (fun (j : Fin N) _ ↦ j.castSucc)
      (fun j hj ↦ mem_erase.mpr ⟨(Fin.castSucc_lt_last j).ne,
        mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (mem_Ioi.mp hj))⟩)
      (fun a _ b _ h ↦ Fin.castSucc_injective N h)
      (fun j hj ↦ ⟨⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
          fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)⟩,
        mem_Ioi.mpr (Fin.lt_def.mpr
          (show i.val < j.val from Fin.lt_def.mp (mem_Ioi.mp (mem_erase.mp hj).2))), rfl⟩)
      (fun j _ ↦ by rw [show φ (X j.castSucc) = X j from by simp [φ], snoc_zero_divDiff])
  change φ (cherednikOp (N + 1) θ i.castSucc f) = cherednikOp N θ i (φ f)
  rw [cherednikOp_apply, cherednikOp_apply]
  have hφC : ∀ r : ℝ, φ (C r) = C r := fun r ↦ by simp [φ]
  have hφp : φ (pderiv i.castSucc f) = pderiv i (φ f) := snoc_zero_pderiv i f
  simp only [map_add, map_sub, map_mul, map_sum, hφC, show φ (X i.castSucc) = X i from by simp [φ],
    hφp, Fin.val_castSucc, h1, h2]

private lemma snoc_zero_cherednikOp_last {N : ℕ} (θ : ℝ)
    (f : MvPolynomial (Fin (N + 1)) ℝ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
        (cherednikOp (N + 1) θ (Fin.last N) f) =
      (-θ * (N : ℝ)) • aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0) f := by
  let φ : MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
  have h2 : Ioi (Fin.last N) = ∅ := by
    ext j; simp only [mem_Ioi, notMem_empty, iff_false, not_lt]; exact Fin.le_last j
  change φ (cherednikOp (N + 1) θ (Fin.last N) f) = (-θ * (N : ℝ)) • φ f
  rw [cherednikOp_apply]
  have hφC : ∀ r : ℝ, φ (C r) = C r := fun r ↦ by simp [φ]
  simp only [map_add, map_sub, map_mul, map_sum, hφC, show φ (X (Fin.last N)) = 0 from by simp [φ],
    zero_mul, zero_sub, h2, Finset.sum_empty, Finset.sum_const_zero, add_zero, mul_zero,
    Fin.val_last]
  rw [← map_mul, ← smul_eq_C_mul, ← neg_smul, neg_mul]

private lemma snoc_zero_evalCherednik {N : ℕ} (θ : ℝ) (p : MvPolynomial (Fin (N + 1)) ℝ)
    (f : MvPolynomial (Fin (N + 1)) ℝ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
        (evalCherednik (N + 1) θ p f) =
      evalCherednik N θ
        (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) (C (-θ * (N : ℝ)))) p)
        (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0) f) := by
  let φ : MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
  let ψ : MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) (C (-θ * (N : ℝ))))
  change φ (evalCherednik (N + 1) θ p f) = evalCherednik N θ (ψ p) (φ f)
  induction p using MvPolynomial.induction_on generalizing f with
  | C r =>
    simp only [evalCherednik_C, ψ, aeval_C,
      show algebraMap ℝ (MvPolynomial (Fin N) ℝ) r = C r from rfl]
    change φ (r • f) = r • φ f
    rw [map_smul]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, evalCherednik_X, mul_apply_eq_comp]
    rw [ih (cherednikOp (N + 1) θ j f)]
    induction j using Fin.lastCases with
    | last =>
      rw [snoc_zero_cherednikOp_last, show ψ (X (Fin.last N)) = C (-θ * (N : ℝ)) from by simp [ψ],
        evalCherednik_C]
      change evalCherednik N θ (ψ p) ((-θ * (N : ℝ)) • φ f) =
        evalCherednik N θ (ψ p) ((-θ * (N : ℝ)) • φ f)
      rfl
    | cast i =>
      rw [snoc_zero_cherednikOp, show ψ (X i.castSucc) = X i from by simp [ψ], evalCherednik_X]

private lemma aeval_snoc_C_esymm {N : ℕ} (c : ℝ) (k : ℕ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) (C c)) (esymm (Fin (N + 1)) ℝ k) =
      esymm (Fin N) ℝ k + (match k with | 0 => 0 | k' + 1 => C c * esymm (Fin N) ℝ k') := by
  have hesymm_zero_of_lt : ∀ (M m : ℕ), M < m → esymm (Fin M) ℝ m = 0 := fun M m hm ↦ by
    rw [esymm_eq_sum_subtype]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hcard : t.val.card ≤ M := by simpa using Finset.card_le_univ t.val
    omega
  have hpoly : (Polynomial.X + Polynomial.C (C c : MvPolynomial (Fin N) ℝ)) *
      (∑ j ∈ Finset.range (N + 1),
        Polynomial.C (esymm (Fin N) ℝ j) * Polynomial.X ^ (N - j)) =
      ∑ j ∈ Finset.range (N + 2),
        Polynomial.C (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) (C c))
          (esymm (Fin (N + 1)) ℝ j)) * Polynomial.X ^ (N + 1 - j) := by
    have h1 := MvPolynomial.prod_C_add_X_eq_sum_esymm (σ := Fin N) (R := ℝ)
    have h2 := MvPolynomial.prod_C_add_X_eq_sum_esymm (σ := Fin (N + 1)) (R := ℝ)
    have hmap2 := congrArg (Polynomial.map
      (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) (C c))).toRingHom) h2
    simp only [Fintype.card_fin, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last] at hmap2
    simp only [Fintype.card_fin] at h1
    rw [h1, mul_comm] at hmap2
    exact hmap2
  have hcoeff_finset : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (MvPolynomial (Fin N) ℝ))
      (m : ℕ), (∑ j ∈ s, f j).coeff m = ∑ j ∈ s, (f j).coeff m := fun s f m ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
  by_cases hk : k ≤ N + 1
  · have hcoeff := congrArg (fun p : Polynomial (MvPolynomial (Fin N) ℝ) ↦
        p.coeff (N + 1 - k)) hpoly
    have hrhs : (∑ j ∈ Finset.range (N + 2),
        Polynomial.C (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) (C c))
          (esymm (Fin (N + 1)) ℝ j)) * Polynomial.X ^ (N + 1 - j)).coeff (N + 1 - k) =
        aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) (C c))
          (esymm (Fin (N + 1)) ℝ k) := by
      rw [hcoeff_finset, Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro j hj hjk
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
        intro heq; have hj' := Finset.mem_range.mp hj; omega
      · intro hk_not
        exact absurd (Finset.mem_range.mpr (by omega)) hk_not
    rw [hrhs] at hcoeff
    rw [← hcoeff, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      simp only [Nat.sub_zero, Polynomial.coeff_X_mul]
      have hterm1 : (∑ j ∈ Finset.range (N + 1),
          Polynomial.C (esymm (Fin N) ℝ j) * Polynomial.X ^ (N - j)).coeff N =
          esymm (Fin N) ℝ 0 := by
        rw [hcoeff_finset, Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
          intro heq; have := Finset.mem_range.mp hj; omega
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
      have hterm2 : (∑ j ∈ Finset.range (N + 1),
          Polynomial.C (esymm (Fin N) ℝ j) * Polynomial.X ^ (N - j)).coeff (N + 1) = 0 := by
        rw [hcoeff_finset]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
        intro heq; omega
      rw [hterm1, hterm2, mul_zero, add_zero]
    | succ k' =>
      have hsub : N + 1 - (k' + 1) = N - k' := by omega
      rw [hsub]
      have h1 : (Polynomial.X * ∑ j ∈ Finset.range (N + 1),
          Polynomial.C (esymm (Fin N) ℝ j) * Polynomial.X ^ (N - j)).coeff (N - k') =
          esymm (Fin N) ℝ (k' + 1) := by
        by_cases hkN : k' + 1 ≤ N
        · have hpos : N - k' = (N - (k' + 1)) + 1 := by omega
          rw [hpos, Polynomial.coeff_X_mul, hcoeff_finset, Finset.sum_eq_single (k' + 1)]
          · simp
          · intro j hj hjk
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
            intro heq; have := Finset.mem_range.mp hj; omega
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · have hk'N : k' = N := by omega
          rw [hk'N, Nat.sub_self, Polynomial.coeff_X_mul_zero]
          exact (hesymm_zero_of_lt N (N + 1) (Nat.lt_succ_self N)).symm
      have h2 : (∑ j ∈ Finset.range (N + 1),
          Polynomial.C (esymm (Fin N) ℝ j) * Polynomial.X ^ (N - j)).coeff (N - k') =
          esymm (Fin N) ℝ k' := by
        rw [hcoeff_finset, Finset.sum_eq_single k']
        · simp
        · intro j hj hjk
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
          intro heq; have := Finset.mem_range.mp hj; omega
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [h1, h2]
  · rw [hesymm_zero_of_lt (N + 1) k (by omega), map_zero, hesymm_zero_of_lt N k (by omega),
      zero_add]
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only
      rw [hesymm_zero_of_lt N k' (by omega), mul_zero]

/-- **Variable-truncation stability of symmetric Jack polynomials**: setting $x_N = 0$ in
$P_{(\lambda, 0)}(x_0, \dots, x_N; \theta)$ recovers $P_\lambda(x_0, \dots, x_{N-1}; \theta)$. -/
theorem aeval_snoc_zero_jackPoly {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
        (jackPoly (N + 1) θ (Fin.snoc lam 0)) =
      jackPoly N θ lam := by
  let φ : MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0)
  let lam0 : Fin (N + 1) → ℕ := Fin.snoc lam (0 : ℕ)
  have hanti_snoc : Antitone lam0 := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      have hb : b = Fin.last N := le_antisymm (Fin.le_last b) hab
      subst hb; exact le_rfl
    | cast a' =>
      induction b using Fin.lastCases with
      | last => simp [lam0]
      | cast b' => simpa [lam0] using hlam (Fin.castSucc_le_castSucc_iff.mp hab)
  have hsym : (φ (jackPoly (N + 1) θ lam0)).IsSymmetric := by
    intro σ
    let σ' : Equiv.Perm (Fin (N + 1)) :=
      { toFun := Fin.lastCases (Fin.last N) fun i ↦ (σ i).castSucc
        invFun := Fin.lastCases (Fin.last N) fun i ↦ (σ.symm i).castSucc
        left_inv := fun k ↦ by induction k using Fin.lastCases <;> simp
        right_inv := fun k ↦ by induction k using Fin.lastCases <;> simp }
    have hcomm : (rename (⇑σ) : MvPolynomial (Fin N) ℝ →ₐ[ℝ] _).comp φ =
        φ.comp (rename (⇑σ')) := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      induction k using Fin.lastCases <;> simp [φ, σ']
    calc rename (⇑σ) (φ (jackPoly (N + 1) θ lam0))
        = ((rename (⇑σ) : MvPolynomial (Fin N) ℝ →ₐ[ℝ] _).comp φ) (jackPoly (N + 1) θ lam0) := rfl
      _ = φ (rename (⇑σ') (jackPoly (N + 1) θ lam0)) := AlgHom.congr_fun hcomm _
      _ = φ (jackPoly (N + 1) θ lam0) := by rw [isSymmetric_jackPoly hθ _ σ']
  have heig : ∀ k : ℕ,
      evalCherednik N θ (esymm (Fin N) ℝ k) (φ (jackPoly (N + 1) θ lam0)) =
        MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ)) (esymm (Fin N) ℝ k) •
          φ (jackPoly (N + 1) θ lam0) := by
    intro k
    induction k with
    | zero =>
      simp only [esymm_zero, map_one, one_smul]
      rfl
    | succ k' ih =>
      have h1 := congrArg φ (evalCherednik_jackPoly hθ hanti_snoc
        (esymm_isSymmetric (Fin (N + 1)) ℝ (k' + 1)))
      rw [snoc_zero_evalCherednik, aeval_snoc_C_esymm, map_add, map_mul, evalCherednik_C,
        LinearMap.add_apply, mul_apply_eq_comp, map_smul] at h1
      have h2 : evalCherednik N θ (esymm (Fin N) ℝ (k' + 1)) (φ (jackPoly (N + 1) θ lam0)) +
          (-θ * (N : ℝ)) • evalCherednik N θ (esymm (Fin N) ℝ k') (φ (jackPoly (N + 1) θ lam0)) =
          MvPolynomial.eval (fun i : Fin (N + 1) ↦ (lam0 i : ℝ) - θ * (i.val : ℝ))
            (esymm (Fin (N + 1)) ℝ (k' + 1)) • φ (jackPoly (N + 1) θ lam0) := by
        simpa only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
          using h1
      have hev_split :
          MvPolynomial.eval (fun i : Fin (N + 1) ↦ (lam0 i : ℝ) - θ * (i.val : ℝ))
            (esymm (Fin (N + 1)) ℝ (k' + 1)) =
          MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ))
            (esymm (Fin N) ℝ (k' + 1)) +
          (-θ * (N : ℝ)) * MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ))
            (esymm (Fin N) ℝ k') := by
        have hv := congrArg (MvPolynomial.eval fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ))
          (aeval_snoc_C_esymm (-θ * (N : ℝ)) (k' + 1))
        simp only [eval_add, eval_mul, eval_C] at hv
        rw [← hv]
        have hcomp : (MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ))).comp
            (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) (C (-θ * (N : ℝ))))).toRingHom =
            MvPolynomial.eval (fun i : Fin (N + 1) ↦ (lam0 i : ℝ) - θ * (i.val : ℝ)) := by
          refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun j ↦ ?_)
          induction j using Fin.lastCases with
          | last =>
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
              Fin.snoc_last, eval_C, eval_X, lam0, Nat.cast_zero, Fin.val_last]; ring
          | cast i =>
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
              Fin.snoc_castSucc, eval_X, lam0, Fin.val_castSucc]
        exact (RingHom.congr_fun hcomp _).symm
      rw [ih, smul_smul, hev_split, add_smul] at h2
      exact add_right_cancel h2
  have hlead : (φ (jackPoly (N + 1) θ lam0)).coeff (Finsupp.equivFunOnFinite.symm lam) = 1 := by
    have hcoeff : ∀ p : MvPolynomial (Fin (N + 1)) ℝ,
        (φ p).coeff (Finsupp.equivFunOnFinite.symm lam) =
          p.coeff (Finsupp.equivFunOnFinite.symm lam0) := fun p ↦ by
      have hmap : Finsupp.mapDomain Fin.castSucc (Finsupp.equivFunOnFinite.symm lam) =
          Finsupp.equivFunOnFinite.symm lam0 := by
        ext j
        induction j using Fin.lastCases with
        | last =>
          rw [Finsupp.mapDomain_of_notMem_range]
          · simp [lam0]
          · rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
        | cast i =>
          rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective N)]
          simp [lam0]
      rw [← hmap]
      induction p using MvPolynomial.induction_on' with
      | monomial v r =>
        by_cases hv : v (Fin.last N) = 0
        · have hv_eq : v = Finsupp.mapDomain Fin.castSucc
              (v.comapDomain Fin.castSucc (Fin.castSucc_injective N).injOn) := by
            ext j
            induction j using Fin.lastCases with
            | last =>
              rw [hv, Finsupp.mapDomain_of_notMem_range]
              rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
            | cast i =>
              rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective N)]; rfl
          rw [hv_eq, ← rename_monomial, show φ (rename Fin.castSucc _) =
              monomial (v.comapDomain Fin.castSucc (Fin.castSucc_injective N).injOn) r from by
            simp only [φ, aeval_rename,
              show Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0 ∘ Fin.castSucc = X from
                funext fun i ↦ Fin.snoc_castSucc _ _ i, aeval_X_left_apply],
            coeff_rename_mapDomain _ (Fin.castSucc_injective N)]
        · rw [show φ (monomial v r) = 0 from by
            rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Finset.prod_eq_zero (mem_univ (Fin.last N)) (by rw [Fin.snoc_last, zero_pow hv]),
              mul_zero],
            AddMonoidAlgebra.coeff_zero, zero_apply, coeff_monomial, eq_comm,
            ite_eq_right_iff]
          intro heq
          have hlast := DFunLike.congr_fun heq (Fin.last N)
          rw [Finsupp.mapDomain_of_notMem_range _ _
            (by rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi)] at hlast
          exact absurd hlast.symm hv
      | add p q hp hq =>
        rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
          add_apply, hp, hq]
    rw [hcoeff, coeff_jackPoly_self hθ hanti_snoc]
  exact eq_jackPoly_of_evalCherednik_esymm hθ hlam hsym heig hlead

end VariableStability

/-! ### Partition-Indexed and Stable Jack Symmetric Functions -/

section PartitionAndStable

/-- The length-$N$ decreasing part tuple of a partition $\lambda \vdash n$, padded with zeros. -/
@[expose] def partTuple (N : ℕ) {n : ℕ} (lam : n.Partition) : Fin N → ℕ :=
  fun i ↦ (lam.parts.sort (· ≥ ·)).getD i.val 0

/-- Definitional expansion of `TauCeti.partTuple`. -/
theorem partTuple_def (N : ℕ) {n : ℕ} (lam : n.Partition) (i : Fin N) :
    partTuple N lam i = (lam.parts.sort (· ≥ ·)).getD i.val 0 :=
  rfl

/-- `TauCeti.partTuple N lam` is antitone. -/
theorem antitone_partTuple (N : ℕ) {n : ℕ} (lam : n.Partition) : Antitone (partTuple N lam) := by
  intro a b hab
  let l := lam.parts.sort (· ≥ ·)
  have hpair : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort lam.parts (· ≥ ·)
  change l.getD b.val 0 ≤ l.getD a.val 0
  by_cases hb : b.val < l.length
  · have ha : a.val < l.length := lt_of_le_of_lt (Fin.le_def.mp hab) hb
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    rcases eq_or_lt_of_le (Fin.le_def.mp hab) with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hpair a.val b.val ha hb hlt
  · rw [List.getD_eq_default _ _ (not_lt.mp hb)]; exact Nat.zero_le _

private lemma partTuple_snoc_zero (N : ℕ) {n : ℕ} (lam : n.Partition)
    (hcard : lam.parts.card ≤ N) :
    partTuple (N + 1) lam = Fin.snoc (partTuple N lam) 0 := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [partTuple_def, Fin.snoc_last, Fin.val_last, List.getD_eq_default]
    simpa [Multiset.length_sort] using hcard
  | cast j => rw [partTuple_def, Fin.snoc_castSucc, partTuple_def, Fin.val_castSucc]

private lemma sum_take_eq_sum_Iic {N : ℕ} {n : ℕ} (lam : n.Partition) (k : Fin N) :
    ((lam.parts.sort (· ≥ ·)).take (k.val + 1)).sum = ∑ t ∈ Iic k, partTuple N lam t := by
  let l := lam.parts.sort (· ≥ ·)
  have htake : ∀ m : ℕ, (l.take m).sum = ∑ j : Fin m, l.getD j.val 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [← ih]
      by_cases hm : m < l.length
      · rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, List.sum_append,
          List.sum_singleton, List.getD_eq_getElem _ _ hm]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (not_lt.mp hm),
          List.getD_eq_default _ _ (not_lt.mp hm), add_zero]
  rw [htake (k.val + 1)]
  refine Finset.sum_bij (fun (j : Fin (k.val +
      1)) _ ↦ (⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩ : Fin N))
    (fun j _ ↦ mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.isLt)))
    (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun t ht ↦ ⟨⟨t.val, Nat.lt_succ_of_le (Fin.le_def.mp (mem_Iic.mp ht))⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma perm_partWeight_eq_partTuple (N : ℕ) {n : ℕ} (ν : n.Partition) :
    let e : Equiv.Perm (Fin N) :=
      (Fintype.equivFin (Fin N)).trans (Fin.castOrderIso (Fintype.card_fin N)).toEquiv
    Finsupp.mapDomain e (partWeight (Fin N) ν) =
      Finsupp.equivFunOnFinite.symm (partTuple N ν) := by
  intro e; ext k
  rw [Finsupp.mapDomain_equiv_apply, partWeight_apply, YoungDiagram.rowLen_ofPartition]
  change (ν.parts.sort (· ≥ ·)).getD (Fintype.equivFin (Fin N) (e.symm k)).val 0 = partTuple N ν k
  have he : (Fintype.equivFin (Fin N) (e.symm k)).val = k.val := by
    simp [e]
  rw [he, partTuple_def]

private lemma sum_partTuple_eq (N : ℕ) {n : ℕ} (lam : n.Partition) (hcard : lam.parts.card ≤ N) :
    ∑ i : Fin N, partTuple N lam i = n := by
  let e : Equiv.Perm (Fin N) :=
    (Fintype.equivFin (Fin N)).trans (Fin.castOrderIso (Fintype.card_fin N)).toEquiv
  have hmap : Finsupp.mapDomain e (partWeight (Fin N) lam) =
      Finsupp.equivFunOnFinite.symm (partTuple N lam) := perm_partWeight_eq_partTuple N lam
  have hdeg : (partWeight (Fin N) lam).degree = n := degree_partWeight lam (by simpa using hcard)
  calc ∑ i : Fin N, partTuple N lam i
      = ∑ i : Fin N, (Finsupp.mapDomain e (partWeight (Fin N) lam)) i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hmap]; rfl
    _ = ∑ i : Fin N, partWeight (Fin N) lam (e.symm i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.mapDomain_equiv_apply]
    _ = ∑ i : Fin N, partWeight (Fin N) lam i :=
        Equiv.sum_comp e.symm (fun i ↦ partWeight (Fin N) lam i)
    _ = (partWeight (Fin N) lam).degree := (Finsupp.degree_eq_sum _).symm
    _ = n := hdeg

/-- Partition-indexed symmetric Jack polynomial $P_\lambda(x_0, \dots, x_{N-1}; \theta)$, defined
to be `0` when $\ell(\lambda) > N$ and `jackPoly N θ (partTuple N lam)` otherwise. -/
@[expose] noncomputable def jackPolyPart (N : ℕ) (θ : ℝ) {n : ℕ} (lam : n.Partition) :
    MvPolynomial (Fin N) ℝ :=
  if lam.parts.card ≤ N then jackPoly N θ (partTuple N lam) else 0

/-- Definitional expansion of `TauCeti.jackPolyPart`. -/
theorem jackPolyPart_def (N : ℕ) (θ : ℝ) {n : ℕ} (lam : n.Partition) :
    jackPolyPart N θ lam =
      if lam.parts.card ≤ N then jackPoly N θ (partTuple N lam) else 0 :=
  rfl

@[simp, grind =]
theorem jackPolyPart_of_le {N : ℕ} (θ : ℝ) {n : ℕ} {lam : n.Partition}
    (hcard : lam.parts.card ≤ N) :
    jackPolyPart N θ lam = jackPoly N θ (partTuple N lam) :=
  ite_eq_left hcard

@[simp, grind =]
theorem jackPolyPart_of_lt {N : ℕ} (θ : ℝ) {n : ℕ} {lam : n.Partition}
    (hcard : N < lam.parts.card) :
    jackPolyPart N θ lam = 0 :=
  ite_eq_right (not_le.mpr hcard)

/-- `TauCeti.jackPolyPart N θ lam` lies in `symmetricHomogeneousSubmodule (Fin N) ℝ n`. -/
theorem jackPolyPart_mem_symmetricHomogeneousSubmodule {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} (lam : n.Partition) :
    jackPolyPart N θ lam ∈ symmetricHomogeneousSubmodule (Fin N) ℝ n := by
  by_cases hcard : lam.parts.card ≤ N
  · rw [jackPolyPart_of_le θ hcard, mem_symmetricHomogeneousSubmodule]
    refine ⟨isSymmetric_jackPoly hθ _, ?_⟩
    have hhom := isHomogeneous_jackPoly N θ (partTuple N lam)
    rwa [sum_partTuple_eq N lam hcard] at hhom
  · rw [jackPolyPart_of_lt θ (not_le.mp hcard)]; exact zero_mem _

/-- Zero-specialization stability of `TauCeti.jackPolyPart`. -/
theorem aeval_snoc_zero_jackPolyPart {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) ℝ) 0) (jackPolyPart (N + 1) θ lam) =
      jackPolyPart N θ lam := by
  by_cases hcard : lam.parts.card ≤ N
  · rw [jackPolyPart_of_le θ (hcard.trans N.le_succ), jackPolyPart_of_le θ hcard,
      partTuple_snoc_zero N lam hcard]
    exact aeval_snoc_zero_jackPoly hθ (antitone_partTuple N lam)
  · by_cases hcard1 : lam.parts.card ≤ N + 1
    · rw [jackPolyPart_of_le θ hcard1, jackPolyPart_of_lt θ (not_le.mp hcard)]
      have hpos_last : 0 < partTuple (N + 1) lam (Fin.last N) := by
        rw [partTuple_def, Fin.val_last]
        have hlen : N < (lam.parts.sort (· ≥ ·)).length := by rw [Multiset.length_sort]; omega
        rw [List.getD_eq_getElem _ _ hlen]
        exact lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen))
      have hdiv_all : ∀ m ∈ (jackPoly (N + 1) θ (partTuple (N + 1) lam)).support,
          0 < m (Fin.last N) := fun m hm ↦
        lt_of_lt_of_le hpos_last
          (mem_support_jackPoly_bounds hθ (antitone_partTuple (N + 1) lam) hm (Fin.last N)).1
      rw [(jackPoly (N + 1) θ (partTuple (N + 1) lam)).as_sum, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finset.prod_eq_zero (mem_univ (Fin.last N))
          (by rw [Fin.snoc_last, zero_pow (hdiv_all m hm).ne']), mul_zero]
    · rw [jackPolyPart_of_lt θ (not_le.mp hcard1), jackPolyPart_of_lt θ (by omega), map_zero]

private lemma coeff_jackPolyPart_partWeight_self {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) (hcard : lam.parts.card ≤ N) :
    (jackPolyPart N θ lam).coeff (partWeight (Fin N) lam) = 1 := by
  rw [jackPolyPart_of_le θ hcard]
  let e : Equiv.Perm (Fin N) :=
    (Fintype.equivFin (Fin N)).trans (Fin.castOrderIso (Fintype.card_fin N)).toEquiv
  have hmap : Finsupp.mapDomain e (partWeight (Fin N) lam) =
      Finsupp.equivFunOnFinite.symm (partTuple N lam) := perm_partWeight_eq_partTuple N lam
  rw [← coeff_rename_mapDomain e e.injective _ (partWeight (Fin N) lam),
    isSymmetric_jackPoly hθ _ e, hmap]
  exact coeff_jackPoly_self hθ (antitone_partTuple N lam)

private lemma dominates_of_compDomLe_partTuple {N n : ℕ} {lam ν : n.Partition}
    (hlam : lam.parts.card ≤ N) (hν : ν.parts.card ≤ N)
    (hdom : compDomLe (partTuple N ν) (partTuple N lam)) :
    lam.Dominates ν := by
  refine Nat.Partition.dominates_iff.mpr fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k' =>
    by_cases hk : k' < N
    · have h1 := hdom ⟨k', hk⟩
      rw [compSortDesc_of_antitone (antitone_partTuple N ν),
        compSortDesc_of_antitone (antitone_partTuple N lam)] at h1
      rwa [sum_take_eq_sum_Iic ν ⟨k', hk⟩, sum_take_eq_sum_Iic lam ⟨k', hk⟩]
    · have hlen_ν : (ν.parts.sort (· ≥ ·)).length ≤ k' + 1 := by rw [Multiset.length_sort]; omega
      have hlen_lam : (lam.parts.sort (· ≥ ·)).length ≤ k' + 1 := by
        rw [Multiset.length_sort]; omega
      rw [List.take_of_length_le hlen_ν, List.take_of_length_le hlen_lam,
        Nat.Partition.sum_sort_parts, Nat.Partition.sum_sort_parts]

private lemma dominates_of_coeff_jackPolyPart_partWeight_ne_zero {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} {lam ν : n.Partition} (hlam : lam.parts.card ≤ N) (hν : ν.parts.card ≤ N)
    (hne : (jackPolyPart N θ lam).coeff (partWeight (Fin N) ν) ≠ 0) :
    lam.Dominates ν := by
  rw [jackPolyPart_of_le θ hlam] at hne
  let e : Equiv.Perm (Fin N) :=
    (Fintype.equivFin (Fin N)).trans (Fin.castOrderIso (Fintype.card_fin N)).toEquiv
  have hmap : Finsupp.mapDomain e (partWeight (Fin N) ν) =
      Finsupp.equivFunOnFinite.symm (partTuple N ν) := perm_partWeight_eq_partTuple N ν
  rw [← coeff_rename_mapDomain e e.injective _ (partWeight (Fin N) ν),
    isSymmetric_jackPoly hθ _ e, hmap] at hne
  exact dominates_of_compDomLe_partTuple hlam hν
    (mem_support_jackPoly_compDomLe hθ (partTuple N lam) (mem_support_iff.mpr hne))

private noncomputable def jackPolyElem (N : ℕ) {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    (μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)}) :
    symmetricHomogeneousSubmodule (Fin N) ℝ n :=
  ⟨jackPolyPart N θ μ.val, jackPolyPart_mem_symmetricHomogeneousSubmodule hθ μ.val⟩

open scoped PartitionLex in
private theorem isUnit_det_jackPolyElem (N : ℕ) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    IsUnit ((msymmBasis (Fin N) ℝ n).det (jackPolyElem N hθ n)) := by
  have htri : ((msymmBasis (Fin N) ℝ n).toMatrix (jackPolyElem N hθ n)).IsUpperTriangular := by
    intro ν μ hμν
    rw [Module.Basis.toMatrix_apply, msymmBasis_repr_apply]
    by_contra hne
    have hdom := dominates_of_coeff_jackPolyPart_partWeight_ne_zero hθ
      (by simpa using μ.property) (by simpa using ν.property) hne
    exact absurd (Nat.Partition.lex_le_of_dominates hdom)
      (not_le.mpr (Subtype.coe_lt_coe.mpr hμν))
  have hdiag : ∏ ν, (msymmBasis (Fin N) ℝ n).toMatrix (jackPolyElem N hθ n) ν ν = 1 :=
    Finset.prod_eq_one fun ν _ ↦ by
      rw [Module.Basis.toMatrix_apply, msymmBasis_repr_apply]
      exact coeff_jackPolyPart_partWeight_self hθ ν.val (by simpa using ν.property)
  rw [Module.Basis.det_apply, Matrix.det_of_isUpperTriangular htri, hdiag]
  exact isUnit_one

/-- **Finite-alphabet Jack polynomial basis**: for $\theta > 0$, the symmetric Jack polynomials
$P_\lambda(x_0, \dots, x_{N-1}; \theta)$ with $\ell(\lambda) \le N$ form an $\mathbb{R}$-basis of
`symmetricHomogeneousSubmodule (Fin N) ℝ n`. -/
noncomputable def jackPolyBasis (N : ℕ) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    Module.Basis {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} ℝ
      (symmetricHomogeneousSubmodule (Fin N) ℝ n) :=
  .mk ((Module.Basis.is_basis_iff_det _).mpr (isUnit_det_jackPolyElem N hθ n)).1
    ((Module.Basis.is_basis_iff_det _).mpr (isUnit_det_jackPolyElem N hθ n)).2.ge

@[simp, grind =]
theorem coe_jackPolyBasis (N : ℕ) {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    (μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)}) :
    ((jackPolyBasis N hθ n μ : symmetricHomogeneousSubmodule (Fin N) ℝ n) :
      MvPolynomial (Fin N) ℝ) = jackPolyPart N θ μ.val := by
  have h : jackPolyBasis N hθ n μ = jackPolyElem N hθ n μ := Module.Basis.mk_apply _ _ μ
  rw [h]; rfl

/-- The **stable Jack symmetric function** $P_\lambda(\cdot; \theta) \in \Lambda_{\mathbb{R}}^n$
for $\theta > 0$ and $\lambda \vdash n$. -/
noncomputable def stableJackP {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableSymmetricSubmodule ℝ n :=
  ⟨fun d ↦ ⟨jackPolyPart d θ lam, jackPolyPart_mem_symmetricHomogeneousSubmodule hθ lam⟩,
    mem_stableSymmetricSubmodule.mpr fun _ ↦ aeval_snoc_zero_jackPolyPart hθ lam⟩

@[simp, grind =]
theorem coe_stableSymmetricProj_stableJackP {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (d : ℕ)
    (lam : n.Partition) :
    (stableSymmetricProj ℝ n d (stableJackP hθ lam) : MvPolynomial (Fin d) ℝ) =
      jackPolyPart d θ lam := by
  rw [stableJackP, stableSymmetricProj_mk]

/-- The **stable Jack symmetric function** in `TauCeti.SymmetricFunction ℝ`. -/
@[expose] noncomputable def SymmetricFunction.stableJackP {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) : SymmetricFunction ℝ :=
  DirectSum.of _ n (TauCeti.stableJackP hθ lam)

/-- Definitional expansion of `TauCeti.SymmetricFunction.stableJackP`. -/
theorem SymmetricFunction.stableJackP_def {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    SymmetricFunction.stableJackP hθ lam = DirectSum.of _ n (TauCeti.stableJackP hθ lam) :=
  rfl

private lemma rowLenWeight_ofPartition_eq_partTuple (n : ℕ) (μ : n.Partition) :
    rowLenWeight n (YoungDiagram.ofPartition μ) = Finsupp.equivFunOnFinite.symm (partTuple n μ) :=
  Finsupp.ext fun i ↦ by simp [rowLenWeight_apply, YoungDiagram.rowLen_ofPartition, partTuple_def]

/-- Leading monomial coefficient of `TauCeti.stableJackP`: $[m_\lambda] P_\lambda = 1$. -/
theorem stableMsymmBasis_repr_stableJackP_self {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    (stableMsymmBasis ℝ n).repr (stableJackP hθ lam) lam = 1 := by
  rw [stableMsymmBasis_repr_apply (d := n) _ lam lam.card_parts_le,
    coe_stableSymmetricProj_stableJackP, jackPolyPart_of_le θ lam.card_parts_le,
    rowLenWeight_ofPartition_eq_partTuple]
  exact coeff_jackPoly_self hθ (antitone_partTuple n lam)

/-- Dominance triangularity of `TauCeti.stableJackP`: $[m_\nu] P_\lambda = 0$ unless
$\lambda \trianglerighteq \nu$. -/
theorem stableMsymmBasis_repr_stableJackP_eq_zero_of_not_dominates {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    {lam ν : n.Partition} (hdom : ¬ lam.Dominates ν) :
    (stableMsymmBasis ℝ n).repr (stableJackP hθ lam) ν = 0 := by
  rw [stableMsymmBasis_repr_apply (d := n) _ ν ν.card_parts_le,
    coe_stableSymmetricProj_stableJackP, jackPolyPart_of_le θ lam.card_parts_le,
    rowLenWeight_ofPartition_eq_partTuple]
  by_contra hne
  exact hdom (dominates_of_compDomLe_partTuple lam.card_parts_le ν.card_parts_le
    (mem_support_jackPoly_compDomLe hθ (partTuple n lam) (mem_support_iff.mpr hne)))

/-- **Stable Jack basis of degree $n$**: for $\theta > 0$, $(P_\lambda)_{\lambda \vdash n}$
forms an $\mathbb{R}$-basis of `TauCeti.stableSymmetricSubmodule ℝ n`. -/
noncomputable def stableJackPBasis {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    Module.Basis n.Partition ℝ (stableSymmetricSubmodule ℝ n) :=
  ((jackPolyBasis n hθ n).reindex
      (partitionEquivSchurIndex (Fin n) n (by simp)).symm).map
    (stableSymmetricProjSemiringEquiv ℝ (le_rfl : n ≤ n)).symm

@[simp, grind =]
theorem stableJackPBasis_apply {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableJackPBasis hθ n lam = stableJackP hθ lam :=
  (stableSymmetricProjSemiringEquiv ℝ (le_rfl : n ≤ n)).injective <| Subtype.ext <| by
    simp [stableJackPBasis]

end PartitionAndStable

/-! ### Jack Laurent Polynomials -/

section JackLaurentPoly

/-- Minimal nonnegative integer shift making every entry of
$\lambda : \mathrm{Fin}\, N \to \mathbb{Z}$ nonnegative. -/
@[expose] def jackLaurentShift {N : ℕ} (lam : Fin N → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin N ↦ (-lam i).toNat

private lemma nonneg_add_jackLaurentShift {N : ℕ} (lam : Fin N → ℤ) (i : Fin N) :
    0 ≤ lam i + (jackLaurentShift lam : ℤ) := by
  have hle : ((-lam i).toNat : ℤ) ≤ (jackLaurentShift lam : ℤ) :=
    Int.ofNat_le.mpr (Finset.le_sup (f := fun j : Fin N ↦ (-lam j).toNat) (mem_univ i))
  have hmax : -lam i ≤ ((-lam i).toNat : ℤ) := Int.self_le_toNat (-lam i)
  linarith

/-- The **Jack Laurent polynomial** $P_\lambda(x_0, \dots, x_{N-1}; \theta) \in
\mathbb{R}[x_0^{\pm 1}, \dots, x_{N-1}^{\pm 1}]$ for $\lambda : \mathrm{Fin}\, N \to \mathbb{Z}$,
defined by shifting $\lambda$ into $\mathbb{N}^N$ via `jackLaurentShift` and multiplying by
$\prod_i x_i^{-M}$. -/
@[expose] noncomputable def jackLaurent (N : ℕ) (θ : ℝ) (lam : Fin N → ℤ) :
    AddMonoidAlgebra ℝ (Fin N →₀ ℤ) :=
  (∏ i : Fin N, laurentVar (R := ℝ) i (-(jackLaurentShift lam : ℤ))) *
    toLaurentAlgHom (jackPoly N θ fun i ↦ (lam i + (jackLaurentShift lam : ℤ)).toNat)

/-- Definitional expansion of `TauCeti.jackLaurent`. -/
theorem jackLaurent_def (N : ℕ) (θ : ℝ) (lam : Fin N → ℤ) :
    jackLaurent N θ lam =
      (∏ i : Fin N, laurentVar (R := ℝ) i (-(jackLaurentShift lam : ℤ))) *
        toLaurentAlgHom (jackPoly N θ fun i ↦ (lam i + (jackLaurentShift lam : ℤ)).toNat) :=
  rfl

/-- **Shift independence of `TauCeti.jackLaurent`**: for any antitone $\lambda$, $\theta > 0$,
and integer $k$ with $0 \le \lambda_i + k$ for all $i$,
$P_\lambda = (\prod_i x_i^{-k}) \cdot \mathrm{toLaurentAlgHom}(P_{\lambda + k})$. -/
theorem jackLaurent_eq_shift {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℤ} (hlam : Antitone lam)
    {k : ℤ} (hk : ∀ i : Fin N, 0 ≤ lam i + k) :
    jackLaurent N θ lam =
      (∏ i : Fin N, laurentVar (R := ℝ) i (-k)) *
        toLaurentAlgHom (jackPoly N θ fun i ↦ (lam i + k).toNat) := by
  let M : ℤ := jackLaurentShift lam
  have hM : ∀ i : Fin N, 0 ≤ lam i + M := nonneg_add_jackLaurentShift lam
  have hshift_le : ∀ {a b : ℤ}, (∀ i, 0 ≤ lam i + a) → a ≤ b →
      (∏ i : Fin N, laurentVar (R := ℝ) i (-b)) *
          toLaurentAlgHom (jackPoly N θ fun i ↦ (lam i + b).toNat) =
        (∏ i : Fin N, laurentVar (R := ℝ) i (-a)) *
          toLaurentAlgHom (jackPoly N θ fun i ↦ (lam i + a).toNat) := by
    intro a b ha hab
    let d : ℕ := (b - a).toNat
    have hd : (d : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    have hanti : Antitone (fun i : Fin N ↦ (lam i + a).toNat) := fun i j hij ↦
      Int.toNat_le_toNat (by linarith [hlam hij])
    have hfun : (fun i : Fin N ↦ (lam i + b).toNat) = fun i ↦ (lam i + a).toNat + d := by
      ext i
      have h1 : ((lam i + b).toNat : ℤ) = lam i + b := Int.toNat_of_nonneg (by linarith [ha i])
      have h2 : ((lam i + a).toNat : ℤ) = lam i + a := Int.toNat_of_nonneg (ha i)
      omega
    rw [hfun, jackPoly_add_nat hθ hanti d, map_mul, map_prod, ← mul_assoc]
    congr 1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [toLaurentAlgHom_X_pow, ← laurentVar_add]; congr 1; linarith
  rcases le_total M k with hMk | hkM
  · exact (hshift_le hM hMk).symm
  · exact hshift_le hk hkM

/-- When $\lambda_i \ge 0$ for all $i$, `TauCeti.jackLaurent` agrees with
`toLaurentAlgHom (jackPoly ...)`. -/
theorem jackLaurent_of_nonneg {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℤ}
    (hlam : Antitone lam) (hnn : ∀ i : Fin N, 0 ≤ lam i) :
    jackLaurent N θ lam = toLaurentAlgHom (jackPoly N θ fun i ↦ (lam i).toNat) := by
  simpa using jackLaurent_eq_shift hθ hlam (k := 0) (fun i ↦ by simpa using hnn i)

/-- **Index stability for Jack Laurent polynomials**: shifting $\lambda$ by $c \in \mathbb{Z}$
multiplies $P_\lambda$ by $\prod_i x_i^c$. -/
theorem jackLaurent_add_const {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℤ}
    (hlam : Antitone lam) (c : ℤ) :
    jackLaurent N θ (fun i ↦ lam i + c) =
      (∏ i : Fin N, laurentVar (R := ℝ) i c) * jackLaurent N θ lam := by
  have hanti : Antitone (fun i : Fin N ↦ lam i + c) := fun a b hab ↦ by linarith [hlam hab]
  let M : ℤ := jackLaurentShift lam
  have hM : ∀ i : Fin N, 0 ≤ lam i + M := nonneg_add_jackLaurentShift lam
  have hshift := jackLaurent_eq_shift hθ hanti (k := M - c) (fun i ↦ by linarith [hM i])
  rw [hshift, jackLaurent_def, ← mul_assoc]
  have hfun : (fun i : Fin N ↦ (lam i + c + (M - c)).toNat) = fun i ↦ (lam i + M).toNat := by
    ext i; congr 1; ring
  rw [hfun]; congr 1; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← laurentVar_add]; congr 1; ring

/-- Symmetry of `TauCeti.jackLaurent` under `TauCeti.renameLaurent`. -/
theorem renameLaurent_jackLaurent {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (lam : Fin N → ℤ)
    (σ : Equiv.Perm (Fin N)) :
    renameLaurent σ (jackLaurent N θ lam) = jackLaurent N θ lam := by
  rw [jackLaurent_def, map_mul, map_prod, renameLaurent_toLaurentAlgHom,
    isSymmetric_jackPoly hθ _ σ]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ σ i) (fun _ _ ↦ mem_univ _)
    (fun a _ b _ h ↦ σ.injective h) (fun i _ ↦ ⟨σ.symm i, mem_univ _, by simp⟩)
    (fun i _ ↦ renameLaurent_laurentVar σ i _)

private lemma coeff_toLaurentAlgHom {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (m : Fin N →₀ ℤ) :
    (toLaurentAlgHom p).coeff m =
      if ∀ i, 0 ≤ m i then p.coeff (m.mapRange Int.toNat rfl) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial v r =>
    have hmon : toLaurentAlgHom (monomial v r) =
        AddMonoidAlgebra.single (v.mapRange Nat.cast rfl) r := by
      rw [MvPolynomial.monomial_eq, map_mul, toLaurentAlgHom_C, Finsupp.prod_fintype _ _
        (fun _ ↦ pow_zero _), map_prod]
      have hprod : ∏ i : Fin N, toLaurentAlgHom ((X i : MvPolynomial (Fin N) ℝ) ^ v i) =
          AddMonoidAlgebra.single (v.mapRange Nat.cast rfl) (1 : ℝ) := by
        have h1 : ∏ i : Fin N, toLaurentAlgHom ((X i : MvPolynomial (Fin N) ℝ) ^ v i) =
            ∏ i : Fin N, laurentVar (R := ℝ) i (v i : ℤ) :=
          Finset.prod_congr rfl fun i _ ↦ toLaurentAlgHom_X_pow i (v i)
        rw [h1, prod_laurentVar]; congr 1; ext i; simp
      rw [hprod, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hmon, AddMonoidAlgebra.coeff_single, coeff_monomial]
    by_cases hnn : ∀ i, 0 ≤ m i
    · rw [ite_eq_left hnn]
      have hiff : m = v.mapRange Nat.cast rfl ↔ m.mapRange Int.toNat rfl = v := by
        constructor
        · intro heq; ext i
          have hi := DFunLike.congr_fun heq i
          simp only [Finsupp.mapRange_apply] at hi ⊢; rw [hi]; exact Int.toNat_natCast (v i)
        · intro heq; ext i
          have hi := DFunLike.congr_fun heq i
          simp only [Finsupp.mapRange_apply] at hi ⊢; rw [← hi, Int.toNat_of_nonneg (hnn i)]
      rw [Finsupp.single_apply]
      exact if_congr hiff rfl rfl
    · rw [ite_eq_right hnn, Finsupp.single_apply, ite_eq_right]
      intro heq; apply hnn; intro i
      have hi := DFunLike.congr_fun heq i
      simp only [Finsupp.mapRange_apply] at hi; rw [hi]; exact Int.natCast_nonneg _
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, hp, hq]
    split_ifs <;> simp

private lemma coeff_prod_laurentVar_mul {N : ℕ} (e : Fin N → ℤ)
    (g : AddMonoidAlgebra ℝ (Fin N →₀ ℤ)) (m : Fin N →₀ ℤ) :
    ((∏ i : Fin N, laurentVar (R := ℝ) i (e i)) * g).coeff m =
      g.coeff (m - Finsupp.equivFunOnFinite.symm e) := by
  rw [prod_laurentVar]
  set v := Finsupp.equivFunOnFinite.symm e
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, h₁, h₂]
  | single d r =>
    rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : m = v + d ↔ m - v = d := ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩
    exact if_congr hiff rfl rfl

/-- Coefficient nonnegativity of `TauCeti.jackLaurent` for $\theta > 0$. -/
theorem coeff_jackLaurent_nonneg {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (lam : Fin N → ℤ)
    (m : Fin N →₀ ℤ) :
    0 ≤ (jackLaurent N θ lam).coeff m := by
  rw [jackLaurent_def, coeff_prod_laurentVar_mul, coeff_toLaurentAlgHom]
  split_ifs
  · exact coeff_jackPoly_nonneg hθ _ _
  · exact le_rfl

/-- Monomial exponent bounds for `TauCeti.jackLaurent`: for antitone $\lambda$ and $\theta > 0$,
every Laurent monomial $x^m$ with nonzero coefficient in $P_\lambda$ satisfies
$\lambda_{N-1} \le m_i \le \lambda_0$. -/
theorem mem_support_jackLaurent_bounds {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℤ}
    (hlam : Antitone lam) {m : Fin N →₀ ℤ} (hm : (jackLaurent N θ lam).coeff m ≠ 0) (i : Fin N) :
    lam ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0) zero_lt_one⟩ ≤
      m i ∧
      m i ≤ lam ⟨0, Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0⟩ := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0
  rw [jackLaurent_def, coeff_prod_laurentVar_mul, coeff_toLaurentAlgHom] at hm
  let M : ℤ := jackLaurentShift lam
  let m' : Fin N →₀ ℤ := m - Finsupp.equivFunOnFinite.symm fun _ : Fin N ↦ -M
  have hnn : ∀ j, 0 ≤ m' j := by
    by_contra hnot; rw [ite_eq_right hnot] at hm; exact hm rfl
  rw [ite_eq_left hnn] at hm
  have hanti : Antitone (fun j : Fin N ↦ (lam j + M).toNat) := fun a b hab ↦
    Int.toNat_le_toNat (by linarith [hlam hab])
  have hbd := mem_support_jackPoly_bounds hθ hanti (mem_support_iff.mpr hm) i
  have hm'_i : ((m'.mapRange Int.toNat rfl) i : ℤ) = m i + M := by
    rw [Finsupp.mapRange_apply, Int.toNat_of_nonneg (hnn i)]; simp [m', sub_neg_eq_add]
  have hlo : ((lam ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ + M).toNat : ℤ) =
      lam ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ + M :=
    Int.toNat_of_nonneg (nonneg_add_jackLaurentShift lam _)
  have hhi : ((lam ⟨0, hN⟩ + M).toNat : ℤ) = lam ⟨0, hN⟩ + M :=
    Int.toNat_of_nonneg (nonneg_add_jackLaurentShift lam _)
  have h1 : ((lam ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ + M).toNat : ℤ) ≤
      ((m'.mapRange Int.toNat rfl) i : ℤ) := Int.ofNat_le.mpr hbd.1
  have h2 : ((m'.mapRange Int.toNat rfl) i : ℤ) ≤ ((lam ⟨0, hN⟩ + M).toNat : ℤ) :=
    Int.ofNat_le.mpr hbd.2
  rw [hlo, hm'_i] at h1; rw [hm'_i, hhi] at h2
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `TauCeti.jackLaurent` at $(1, \dots, 1)$ for antitone $\lambda$ and
$\theta > 0$. -/
theorem evalLaurentField_one_jackLaurent_pos {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℤ}
    (hlam : Antitone lam) :
    0 < evalLaurentField (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
      (jackLaurent N θ lam) := by
  rw [jackLaurent_def, map_mul, map_prod, evalLaurentField_toLaurentAlgHom]
  have hprod : ∏ i : Fin N, evalLaurentField (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
      (laurentVar (R := ℝ) i (-(jackLaurentShift lam : ℤ))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [evalLaurentField_laurentVar, one_zpow]
  rw [hprod, one_mul]
  have hanti : Antitone (fun i : Fin N ↦ (lam i + (jackLaurentShift lam : ℤ)).toNat) :=
    fun a b hab ↦ Int.toNat_le_toNat (by linarith [hlam hab])
  simpa using eval_one_jackPoly_pos hθ hanti

/-- **Shifted symmetric Cherednik eigenfunction theorem for `TauCeti.jackLaurent`**: for any
symmetric $f$, $\theta > 0$, antitone $\lambda : \mathrm{Fin}\, N \to \mathbb{Z}$, and shift
$k \in \mathbb{Z}$ with $0 \le \lambda_i + k$, the polynomial factor $P_{\lambda + k}$ of
$(\prod_i x_i^k) P_\lambda$ is an eigenfunction of `evalCherednik N θ f` with eigenvalue
$f(\lambda_0 + k, \lambda_1 + k - \theta, \dots, \lambda_{N-1} + k - (N-1)\theta)$. -/
theorem evalCherednik_jackLaurent_shift {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℤ}
    (hlam : Antitone lam) {k : ℤ} (hk : ∀ i : Fin N, 0 ≤ lam i + k)
    {f : MvPolynomial (Fin N) ℝ} (hf : f.IsSymmetric) :
    evalCherednik N θ f (jackPoly N θ fun i ↦ (lam i + k).toNat) =
      MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) + (k : ℝ) - θ * (i.val : ℝ)) f •
        jackPoly N θ (fun i ↦ (lam i + k).toNat) := by
  have hanti : Antitone (fun i : Fin N ↦ (lam i + k).toNat) :=
    fun a b hab ↦ Int.toNat_le_toNat (by linarith [hlam hab])
  rw [evalCherednik_jackPoly hθ hanti hf]
  have hvec : (fun i : Fin N ↦ (((lam i + k).toNat : ℕ) : ℝ) - θ * (i.val : ℝ)) =
      fun i : Fin N ↦ (lam i : ℝ) + (k : ℝ) - θ * (i.val : ℝ) := by
    ext i
    have hi : ((lam i + k).toNat : ℤ) = lam i + k := Int.toNat_of_nonneg (hk i)
    have hiR : (((lam i + k).toNat : ℕ) : ℝ) = (lam i : ℝ) + (k : ℝ) := by exact_mod_cast hi
    rw [hiR]
  rw [hvec]

end JackLaurentPoly

/-! ### Jack Littlewood–Richardson Coefficients and Stanley's Positivity Conjecture -/

section JackLittlewoodRichardson

/-- Normalized symmetric Jack polynomial
$\widetilde{P}_\lambda(x; \theta) = P_\lambda(x; \theta) / P_\lambda(1, \dots, 1; \theta)$,
which evaluates to $1$ at $(1, \dots, 1)$ whenever $\theta > 0$ and $\lambda$ is antitone. -/
@[expose] noncomputable def normJackPoly (N : ℕ) (θ : ℝ) (lam : Fin N → ℕ) :
    MvPolynomial (Fin N) ℝ :=
  C (MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam))⁻¹ * jackPoly N θ lam

/-- Definitional expansion of `TauCeti.normJackPoly`. -/
theorem normJackPoly_def (N : ℕ) (θ : ℝ) (lam : Fin N → ℕ) :
    normJackPoly N θ lam =
      C (MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam))⁻¹ * jackPoly N θ lam :=
  rfl

@[simp, grind =]
theorem eval_one_normJackPoly {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (normJackPoly N θ lam) = 1 := by
  rw [normJackPoly_def, eval_mul, eval_C]
  exact inv_mul_cancel₀ (eval_one_jackPoly_pos hθ hlam).ne'

private lemma normJackPoly_mul_mem {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (μ ν : Fin N → ℕ) :
    normJackPoly N θ μ * normJackPoly N θ ν ∈
      symmetricHomogeneousSubmodule (Fin N) ℝ (∑ i : Fin N, μ i + ∑ i : Fin N, ν i) := by
  have hsym : ∀ lam : Fin N → ℕ, (normJackPoly N θ lam).IsSymmetric := fun lam σ ↦ by
    rw [normJackPoly_def, map_mul, rename_C, isSymmetric_jackPoly hθ lam σ]
  have hhom : ∀ lam : Fin N → ℕ, (normJackPoly N θ lam).IsHomogeneous (∑ i : Fin N, lam i) :=
    fun lam ↦ by
      rw [normJackPoly_def, ← zero_add (∑ i : Fin N, lam i)]
      exact (isHomogeneous_C _ _).mul (isHomogeneous_jackPoly N θ lam)
  exact mem_symmetricHomogeneousSubmodule.mpr ⟨(hsym μ).mul (hsym ν), (hhom μ).mul (hhom ν)⟩

/-- Convert a length-$N$ tuple $\lambda$ with $\sum_i \lambda_i = n$ to a partition of $n$ with at
most $N$ parts. -/
noncomputable def tupleToPartition {N n : ℕ} (lam : Fin N → ℕ) (hsum : ∑ i : Fin N, lam i = n) :
    {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} :=
  let s : Finset (Fin N) := univ.filter fun i : Fin N ↦ 0 < lam i
  ⟨{ parts := s.val.map lam
     parts_pos := fun {a} ha ↦ by
       obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
       exact (mem_filter.mp (Finset.mem_def.mpr hi)).2
     parts_sum := by
       rw [← Finset.sum_eq_multiset_sum, Finset.sum_filter]
       refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
       by_cases h : 0 < lam i
       · rw [ite_eq_left h]
       · rw [ite_eq_right h]; omega },
   by
     simp only [Multiset.card_map, Finset.card_val, Fintype.card_fin]
     exact (Finset.card_le_univ _).trans (by simp)⟩

private lemma filter_fin_map_eq_ofFn_filter {N : ℕ} (f : Fin N → ℕ) :
    (univ.filter fun i : Fin N ↦ 0 < f i).val.map f = ↑((List.ofFn f).filter (0 < ·)) := by
  rw [List.ofFn_eq_map, List.filter_map, ← Multiset.map_coe]
  congr 1

private lemma tupleToPartition_partTuple {N n : ℕ}
    (ξ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)})
    (hsum : ∑ i : Fin N, partTuple N ξ.val i = n) :
    tupleToPartition (partTuple N ξ.val) hsum = ξ := by
  refine Subtype.ext (Nat.Partition.ext ?_)
  have hcard : ξ.val.parts.card ≤ N := by simpa using ξ.property
  have hlen : (ξ.val.parts.sort (· ≥ ·)).length ≤ N := by rw [Multiset.length_sort]; exact hcard
  have hlist_eq : List.ofFn (partTuple N ξ.val) =
      ξ.val.parts.sort (· ≥ ·) ++ List.replicate (N - (ξ.val.parts.sort (· ≥ ·)).length) 0 := by
    refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
    rw [List.getElem_ofFn, partTuple_def]
    by_cases hk : k < (ξ.val.parts.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ _ hk, List.getElem_append_left hk]
    · rw [List.getD_eq_default _ _ (not_lt.mp hk), List.getElem_append_right (not_lt.mp hk),
        List.getElem_replicate]
  have hfilt : (List.ofFn (partTuple N ξ.val)).filter (0 < ·) = ξ.val.parts.sort (· ≥ ·) := by
    rw [hlist_eq, List.filter_append, List.filter_replicate,
      List.filter_eq_self.mpr fun x hx ↦
        decide_eq_true (ξ.val.parts_pos ((Multiset.mem_sort _).mp hx))]
    simp
  change (univ.filter fun i : Fin N ↦ 0 < partTuple N ξ.val i).val.map (partTuple N ξ.val) =
      ξ.val.parts
  rw [filter_fin_map_eq_ofFn_filter, hfilt, Multiset.sort_eq]

private lemma partTuple_tupleToPartition {N n : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam)
    (hsum : ∑ i : Fin N, lam i = n) :
    partTuple N (tupleToPartition lam hsum).val = lam := by
  have hms : (tupleToPartition lam hsum).val.parts = ↑((List.ofFn lam).filter (0 < ·)) :=
    filter_fin_map_eq_ofFn_filter lam
  have hlist : (tupleToPartition lam hsum).val.parts.sort (· ≥ ·) =
      (List.ofFn lam).filter (0 < ·) := by
    have hperm : List.Perm ((tupleToPartition lam hsum).val.parts.sort (· ≥ ·))
        ((List.ofFn lam).filter (0 < ·)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hms]
    have hsort2 : ((List.ofFn lam).filter (0 < ·)).Pairwise (· ≥ ·) :=
      List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
        simp only [List.getElem_ofFn]; exact hlam (Fin.le_def.mpr hij.le))
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hsort2
  have hfilt_take : (List.ofFn lam).filter (0 < ·) =
      (List.ofFn lam).take ((List.ofFn lam).filter (0 < ·)).length := by
    have hsub : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) →
        l.filter (0 < ·) = l.take (l.filter (0 < ·)).length := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.pairwise_cons] at hl
        by_cases ha : 0 < a
        · rw [List.filter_cons_of_pos (p := fun x ↦ decide (0 < x)) (decide_eq_true ha),
            List.length_cons, List.take_succ_cons]
          exact congrArg (a :: ·) (ih hl.2)
        · have htl : tl.filter (0 < ·) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
            have := hl.1 x hx; simp; omega
          rw [List.filter_cons_of_neg (p := fun x ↦ decide (0 < x)) (by simp [ha]), htl,
            List.length_nil, List.take_zero]
    exact hsub (List.ofFn lam) (List.pairwise_iff_getElem.mpr fun a b _ _ hab ↦ by
      simp only [List.getElem_ofFn]; exact hlam (Fin.le_def.mpr hab.le))
  have hcount : ((List.ofFn lam).filter (0 < ·)).length =
      (univ.filter fun j : Fin N ↦ 0 < lam j).card := by
    have h1 := congrArg Multiset.card hms
    rw [Multiset.coe_card] at h1; rw [← h1]
    change ((univ.filter fun j : Fin N ↦ 0 < lam j).val.map lam).card = _
    rw [Multiset.card_map]; rfl
  ext i
  rw [partTuple_def, hlist, List.getD_eq_getElem?_getD]
  by_cases hi : 0 < lam i
  · have hlt : i.val < ((List.ofFn lam).filter (0 < ·)).length := by
      rw [hcount]
      have hsub : Iic i ⊆ univ.filter fun j : Fin N ↦ 0 < lam j := fun j hj ↦
        mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hi (hlam (mem_Iic.mp hj))⟩
      have hcard_Iic : (Iic i).card = i.val + 1 := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective,
          show (Iic i).image Fin.val = Finset.range (i.val + 1) from by
            ext a; simp only [mem_image, mem_Iic, mem_range, Fin.le_def]
            exact ⟨fun ⟨b, hb, hab⟩ ↦ by omega,
              fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha i.isLt⟩, by change a ≤ i.val; omega, rfl⟩⟩,
          Finset.card_range]
      have := Finset.card_le_card hsub; omega
    rw [hfilt_take, List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem (by simp [i.isLt]),
      List.getElem_ofFn]; rfl
  · have hlen : ((List.ofFn lam).filter (0 < ·)).length ≤ i.val := by
      rw [hcount]
      have hsub : (univ.filter fun j : Fin N ↦ 0 < lam j) ⊆ Iio i := fun j hj ↦ by
        rw [mem_Iio]; by_contra hge
        have hle := hlam (not_lt.mp hge); have hjpos := (mem_filter.mp hj).2; omega
      have hcard_Iio : (Iio i).card = i.val := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective,
          show (Iio i).image Fin.val = Finset.range i.val from by
            ext a; simp only [mem_image, mem_Iio, mem_range, Fin.lt_def]
            exact ⟨fun ⟨b, hb, hab⟩ ↦ by omega, fun ha ↦ ⟨⟨a, lt_trans ha i.isLt⟩, ha, rfl⟩⟩,
          Finset.card_range]
      exact (Finset.card_le_card hsub).trans hcard_Iio.le
    rw [List.getElem?_eq_none hlen]; dsimp [Option.getD]; omega

/-- The **Jack Littlewood–Richardson coefficient** $c^\lambda_{\mu,\nu}(\theta)$ in the normalized
expansion $\widetilde{P}_\mu \widetilde{P}_\nu =
\sum_\lambda c^\lambda_{\mu,\nu} \widetilde{P}_\lambda$. Set to `0` when $\theta \le 0$,
$\mu,\nu,\lambda$ are not antitone, or $|\lambda| \ne |\mu| + |\nu|$. -/
noncomputable def jackLRCoeff (N : ℕ) (θ : ℝ) (μ ν lam : Fin N → ℕ) : ℝ :=
  if h : 0 < θ ∧ Antitone μ ∧ Antitone ν ∧ Antitone lam ∧
      ∑ i : Fin N, lam i = ∑ i : Fin N, μ i + ∑ i : Fin N, ν i then
    (jackPolyBasis N h.1 (∑ i, μ i + ∑ i, ν i)).repr
        ⟨normJackPoly N θ μ * normJackPoly N θ ν, normJackPoly_mul_mem h.1 μ ν⟩
        (tupleToPartition lam h.2.2.2.2) *
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam)
  else 0

/-- Degree selection rule: `jackLRCoeff N θ μ ν lam = 0` when $|\lambda| \ne |\mu| + |\nu|$. -/
theorem jackLRCoeff_eq_zero_of_sum_ne {N : ℕ} {θ : ℝ} {μ ν lam : Fin N → ℕ}
    (hne : ∑ i : Fin N, lam i ≠ ∑ i : Fin N, μ i + ∑ i : Fin N, ν i) :
    jackLRCoeff N θ μ ν lam = 0 := by
  rw [jackLRCoeff, dite_eq_right (fun h ↦ hne h.2.2.2.2)]

/-- **Normalized product expansion** of symmetric Jack polynomials in terms of
`TauCeti.jackLRCoeff`. -/
theorem normJackPoly_mul_eq_sum {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {μ ν : Fin N → ℕ}
    (hμ : Antitone μ) (hν : Antitone ν) :
    normJackPoly N θ μ * normJackPoly N θ ν =
      ∑ ξ : {ξ : (∑ i, μ i + ∑ i, ν i).Partition // ξ.parts.card ≤ Fintype.card (Fin N)},
        jackLRCoeff N θ μ ν (partTuple N ξ.val) • normJackPoly N θ (partTuple N ξ.val) := by
  set n := ∑ i : Fin N, μ i + ∑ i : Fin N, ν i
  let prodElem : symmetricHomogeneousSubmodule (Fin N) ℝ n :=
    ⟨normJackPoly N θ μ * normJackPoly N θ ν, normJackPoly_mul_mem hθ μ ν⟩
  have hsum := congrArg Subtype.val ((jackPolyBasis N hθ n).sum_repr prodElem).symm
  rw [Submodule.coe_sum] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun ξ _ ↦ ?_)
  have hcard : ξ.val.parts.card ≤ N := by simpa using ξ.property
  have hsum_ξ : ∑ i : Fin N, partTuple N ξ.val i = n := sum_partTuple_eq N ξ.val hcard
  have hanti_ξ : Antitone (partTuple N ξ.val) := antitone_partTuple N ξ.val
  have hcond : 0 < θ ∧ Antitone μ ∧ Antitone ν ∧ Antitone (partTuple N ξ.val) ∧
      ∑ i : Fin N, partTuple N ξ.val i = n := ⟨hθ, hμ, hν, hanti_ξ, hsum_ξ⟩
  have hlr : jackLRCoeff N θ μ ν (partTuple N ξ.val) =
      (jackPolyBasis N hθ n).repr prodElem ξ *
        MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ (partTuple N ξ.val)) := by
    rw [jackLRCoeff, dite_eq_left hcond, tupleToPartition_partTuple ξ hsum_ξ]
  rw [Submodule.coe_smul, coe_jackPolyBasis, jackPolyPart_of_le θ hcard, hlr,
    normJackPoly_def, ← smul_eq_C_mul, smul_smul, mul_assoc,
    mul_inv_cancel₀ (eval_one_jackPoly_pos hθ hanti_ξ).ne', mul_one]

/-- Normalization of Jack Littlewood–Richardson coefficients:
$\sum_\lambda c^\lambda_{\mu,\nu}(\theta) = 1$. -/
theorem sum_jackLRCoeff_eq_one {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {μ ν : Fin N → ℕ}
    (hμ : Antitone μ) (hν : Antitone ν) :
    ∑ ξ : {ξ : (∑ i, μ i + ∑ i, ν i).Partition // ξ.parts.card ≤ Fintype.card (Fin N)},
      jackLRCoeff N θ μ ν (partTuple N ξ.val) = 1 := by
  have h := congrArg (MvPolynomial.eval fun _ : Fin N ↦ (1 : ℝ))
    (normJackPoly_mul_eq_sum hθ hμ hν)
  rw [eval_mul, eval_one_normJackPoly hθ hμ, eval_one_normJackPoly hθ hν, mul_one, map_sum] at h
  refine (Finset.sum_congr rfl fun ξ _ ↦ ?_).symm.trans h.symm
  rw [smul_eq_C_mul, eval_mul, eval_C, eval_one_normJackPoly hθ
      (antitone_partTuple N ξ.val), mul_one]

open scoped PartitionLex in
/-- Leading-part support bound: if $c^\lambda_{\mu,\nu}(\theta) \ne 0$, then
$\lambda_0 \le \mu_0 + \nu_0$. -/
theorem jackLRCoeff_eq_zero_of_zero_lt {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {μ ν lam : Fin N → ℕ} (hμ : Antitone μ) (hν : Antitone ν) (hlam : Antitone lam)
    (hlt : μ ⟨0, hN⟩ + ν ⟨0, hN⟩ < lam ⟨0, hN⟩) :
    jackLRCoeff N θ μ ν lam = 0 := by
  by_cases hsum : ∑ i : Fin N, lam i = ∑ i : Fin N, μ i + ∑ i : Fin N, ν i
  · set n := ∑ i : Fin N, μ i + ∑ i : Fin N, ν i
    let S := Finset.univ.filter fun ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card (Fin N)} ↦
      jackLRCoeff N θ μ ν (partTuple N ξ.val) ≠ 0 ∧
          μ ⟨0, hN⟩ + ν ⟨0, hN⟩ < partTuple N ξ.val ⟨0, hN⟩
    suffices hS : S = ∅ by
      by_contra hne
      let lamIdx := tupleToPartition lam hsum
      have hpt : partTuple N lamIdx.val = lam := partTuple_tupleToPartition hlam hsum
      have hmem : lamIdx ∈ S := mem_filter.mpr ⟨mem_univ _, hpt.symm ▸ hne, hpt.symm ▸ hlt⟩
      rw [hS] at hmem; exact notMem_empty _ hmem
    by_contra hSne
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_max⟩ :=
      S.exists_max_image (fun ξ ↦ ξ.val) (Finset.ne_empty_iff_nonempty.mp hSne)
    let m₀ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (partTuple N ξ₀.val)
    have hcoeff_lhs : (normJackPoly N θ μ * normJackPoly N θ ν).coeff m₀ = 0 := by
      by_contra hnz; rw [MvPolynomial.coeff_mul] at hnz
      have hex : ∃ p ∈ Finset.antidiagonal m₀,
          (normJackPoly N θ μ).coeff p.1 * (normJackPoly N θ ν).coeff p.2 ≠ 0 := by
        by_contra hno; push Not at hno; exact hnz (Finset.sum_eq_zero hno)
      obtain ⟨⟨a, b⟩, hab, hmul_ne⟩ := hex
      have ha : a ∈ (jackPoly N θ μ).support := by
        have h1 := left_ne_zero_of_mul hmul_ne
        rw [normJackPoly_def, coeff_C_mul] at h1
        exact mem_support_iff.mpr (right_ne_zero_of_mul h1)
      have hb : b ∈ (jackPoly N θ ν).support := by
        have h2 := right_ne_zero_of_mul hmul_ne
        rw [normJackPoly_def, coeff_C_mul] at h2
        exact mem_support_iff.mpr (right_ne_zero_of_mul h2)
      have hba := (mem_support_jackPoly_bounds hθ hμ ha ⟨0, hN⟩).2
      have hbb := (mem_support_jackPoly_bounds hθ hν hb ⟨0, hN⟩).2
      have hsum_ab : a ⟨0, hN⟩ + b ⟨0, hN⟩ = partTuple N ξ₀.val ⟨0, hN⟩ := by
        simpa [m₀] using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hab) ⟨0, hN⟩
      have hlt₀ := (mem_filter.mp hξ₀_mem).2.2; omega
    have hcoeff_rhs := congrArg (fun p : MvPolynomial (Fin N) ℝ ↦ p.coeff m₀)
      (normJackPoly_mul_eq_sum hθ hμ hν)
    rw [hcoeff_lhs, coeff_sum] at hcoeff_rhs
    have hsingle : ∑ ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card (Fin N)},
          (jackLRCoeff N θ μ ν (partTuple N ξ.val) • normJackPoly N θ
              (partTuple N ξ.val)).coeff m₀ =
        jackLRCoeff N θ μ ν (partTuple N ξ₀.val) *
          (MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ (partTuple N ξ₀.val)))⁻¹ := by
      rw [Finset.sum_eq_single ξ₀]
      · rw [smul_eq_C_mul, coeff_C_mul, normJackPoly_def, coeff_C_mul,
          coeff_jackPoly_self hθ (antitone_partTuple N ξ₀.val), mul_one]
      · intro ξ _ hne_ξ
        rw [smul_eq_C_mul, coeff_C_mul, normJackPoly_def, coeff_C_mul]
        by_cases hc : jackLRCoeff N θ μ ν (partTuple N ξ.val) = 0
        · rw [hc, zero_mul]
        · suffices h0 : (jackPoly N θ (partTuple N ξ.val)).coeff m₀ = 0 by
            rw [h0, mul_zero, mul_zero]
          by_contra hm₀_nz
          have hdom_comp := mem_support_jackPoly_compDomLe hθ (partTuple N ξ.val)
            (mem_support_iff.mpr hm₀_nz)
          have h0le : partTuple N ξ₀.val ⟨0, hN⟩ ≤ partTuple N ξ.val ⟨0, hN⟩ := by
            have hIic0 : Iic (⟨0, hN⟩ : Fin N) = {⟨0, hN⟩} := by
              ext j; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def]; omega
            simpa [hIic0, m₀, compSortDesc_of_antitone (antitone_partTuple N ξ₀.val),
              compSortDesc_of_antitone (antitone_partTuple N ξ.val)] using hdom_comp ⟨0, hN⟩
          have hξ_in_S : ξ ∈ S :=
            mem_filter.mpr ⟨mem_univ _, hc, lt_of_lt_of_le (mem_filter.mp hξ₀_mem).2.2 h0le⟩
          have hdom_part : ξ.val.Dominates ξ₀.val :=
            dominates_of_compDomLe_partTuple
              (by simpa using ξ.property) (by simpa using ξ₀.property) hdom_comp
          exact hne_ξ (Subtype.ext (le_antisymm (hξ₀_max ξ hξ_in_S)
            (Nat.Partition.lex_le_of_dominates hdom_part)))
      · intro hnot; exact absurd (mem_univ ξ₀) hnot
    rw [hsingle] at hcoeff_rhs
    have hinv_ne : (MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ))
        (jackPoly N θ (partTuple N ξ₀.val)))⁻¹ ≠ 0 :=
      inv_ne_zero (eval_one_jackPoly_pos hθ (antitone_partTuple N ξ₀.val)).ne'
    exact (mem_filter.mp hξ₀_mem).2.1 ((mul_eq_zero.mp hcoeff_rhs.symm).resolve_right hinv_ne)
  · exact jackLRCoeff_eq_zero_of_sum_ne hsum

/-- **Stanley's Positivity Conjecture** (open conjecture, stated as a `Prop` predicate):
for all $N \in \mathbb{N}$, $\theta > 0$, and antitone $\mu, \nu, \lambda : \mathrm{Fin}\, N \to
\mathbb{N}$, the normalized Jack Littlewood–Richardson coefficient $c^\lambda_{\mu,\nu}(\theta)$ is
nonnegative. -/
@[expose] def StanleyJackPositivityConjecture : Prop :=
  ∀ (N : ℕ) (θ : ℝ), 0 < θ → ∀ (μ ν lam : Fin N → ℕ),
    Antitone μ → Antitone ν → Antitone lam → 0 ≤ jackLRCoeff N θ μ ν lam

/-- Definitional unfolding of `TauCeti.StanleyJackPositivityConjecture`. -/
theorem stanleyJackPositivityConjecture_def :
    StanleyJackPositivityConjecture =
      (∀ (N : ℕ) (θ : ℝ), 0 < θ → ∀ (μ ν lam : Fin N → ℕ),
        Antitone μ → Antitone ν → Antitone lam → 0 ≤ jackLRCoeff N θ μ ν lam) :=
  rfl

/-- Characterization of `TauCeti.StanleyJackPositivityConjecture`. -/
theorem stanleyJackPositivityConjecture_iff :
    StanleyJackPositivityConjecture ↔
      ∀ (N : ℕ) (θ : ℝ), 0 < θ → ∀ (μ ν lam : Fin N → ℕ),
        Antitone μ → Antitone ν → Antitone lam → 0 ≤ jackLRCoeff N θ μ ν lam :=
  Iff.rfl

/-- Unconditional base case of Stanley's positivity conjecture: when $\mu = 0$,
$c^\lambda_{0,\nu}(\theta) = \delta_{\lambda,\nu} \ge 0$ for all $\theta > 0$. -/
theorem jackLRCoeff_zero_left {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {ν lam : Fin N → ℕ}
    (hν : Antitone ν) (hlam : Antitone lam) :
    jackLRCoeff N θ 0 ν lam = if lam = ν then 1 else 0 := by
  have hanti0 : Antitone (0 : Fin N → ℕ) := fun _ _ _ ↦ le_rfl
  by_cases hsum : ∑ i : Fin N, lam i = ∑ i : Fin N, (0 : Fin N → ℕ) i + ∑ i : Fin N, ν i
  · have hmul : normJackPoly N θ 0 * normJackPoly N θ ν = normJackPoly N θ ν := by
      have h0 : normJackPoly N θ 0 = 1 := by
        rw [normJackPoly_def, jackPoly_zero, map_one, inv_one, map_one, one_mul]
      rw [h0, one_mul]
    set n := ∑ i : Fin N, (0 : Fin N → ℕ) i + ∑ i : Fin N, ν i
    have hsum_ν : ∑ i : Fin N, ν i = n := by simp [n]
    let νIdx := tupleToPartition ν hsum_ν
    let lamIdx := tupleToPartition lam hsum
    have hprod_eq : (⟨normJackPoly N θ 0 * normJackPoly N θ ν,
        normJackPoly_mul_mem hθ 0 ν⟩ : symmetricHomogeneousSubmodule (Fin N) ℝ n) =
        (MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ ν))⁻¹ •
          jackPolyBasis N hθ n νIdx := by
      refine Subtype.ext ?_
      change normJackPoly N θ 0 * normJackPoly N θ ν = _
      rw [hmul, Submodule.coe_smul, coe_jackPolyBasis, jackPolyPart_of_le θ
          (by simpa using νIdx.property),
        partTuple_tupleToPartition hν hsum_ν, normJackPoly_def, smul_eq_C_mul]
    have hcond : 0 < θ ∧ Antitone (0 : Fin N → ℕ) ∧ Antitone ν ∧ Antitone lam ∧
        ∑ i : Fin N, lam i = n := ⟨hθ, hanti0, hν, hlam, hsum⟩
    rw [jackLRCoeff, dite_eq_left hcond]
    change (jackPolyBasis N hθ n).repr _ lamIdx *
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam) = _
    rw [hprod_eq, map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    have hidx_iff : lamIdx = νIdx ↔ lam = ν := by
      constructor
      · intro h
        have hpt := congrArg (fun ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card (Fin N)} ↦
          partTuple N ξ.val) h
        rw [partTuple_tupleToPartition hlam hsum, partTuple_tupleToPartition hν hsum_ν] at hpt
        exact hpt
      · rintro rfl; rfl
    by_cases heq : lam = ν
    · rw [ite_eq_left (hidx_iff.mpr heq), ite_eq_left heq, heq, mul_one,
        inv_mul_cancel₀ (eval_one_jackPoly_pos hθ hν).ne']
    · rw [ite_eq_right (fun h ↦ heq (hidx_iff.mp h)), ite_eq_right heq, mul_zero, zero_mul]
  · rw [jackLRCoeff_eq_zero_of_sum_ne hsum, ite_eq_right]
    rintro rfl; exact hsum (by simp)

/-- Unconditional nonnegativity witness for $\mu = 0$ and any $\theta > 0$, $\nu, \lambda$. -/
theorem jackLRCoeff_zero_left_nonneg {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {ν lam : Fin N → ℕ}
    (hν : Antitone ν) (hlam : Antitone lam) :
    0 ≤ jackLRCoeff N θ 0 ν lam := by
  rw [jackLRCoeff_zero_left hθ hν hlam]
  split_ifs <;> norm_num

/-- Non-vacuity witness: `jackLRCoeff 1 1 0 0 0 = 1`. -/
theorem jackLRCoeff_witness : jackLRCoeff 1 1 0 0 0 = 1 := by
  have h0 : Antitone (0 : Fin 1 → ℕ) := fun _ _ _ ↦ le_rfl
  rw [jackLRCoeff_zero_left zero_lt_one h0 h0, ite_eq_left rfl]
end JackLittlewoodRichardson
end TauCeti
