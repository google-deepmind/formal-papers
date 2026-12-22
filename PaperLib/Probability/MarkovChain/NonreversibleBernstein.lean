/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.PseudoSpectralGap

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Paulin's Non-Reversible Markov Chain Bernstein Inequality

Residue-class $k$-subchain marginal laws with multi-function Hölder splitting and Paulin's
Bernstein concentration inequalities for additive functionals of finite-state stationary
non-reversible Markov chains (Paulin 2015, Theorem 3.10).

## Main declarations

- `ProbabilityTheory.integral_markovChainLaw_subchain`: residue-class $k$-subchain marginal
  expectation identity for stationary `TauCeti.Probability.markovChainLaw`.
- `ProbabilityTheory.nonreversible_markov_bernstein_upper`,
  `ProbabilityTheory.nonreversible_markov_bernstein_lower`,
  `ProbabilityTheory.nonreversible_markov_bernstein`: Paulin's upper-tail, lower-tail, and
  two-sided Bernstein inequalities for stationary non-reversible finite-state Markov chains.
- `ProbabilityTheory.biasedThreeCycle_bernstein_lower_witness`: concrete non-reversible
  Bernstein lower-tail witness on `Fin 3`.

## References

* Feng Zhu, Robert W. Heath Jr., Aritra Mitra, *A Short and Unified Convergence Analysis of the
  SAG, SAGA, and IAG Algorithms*, arXiv:2602.05304 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Residue-Class Subchain Marginal Law and Multi-Function Hölder Bound -/

section SubchainHolder

variable {V : Type*} [Fintype V]

private lemma burn_in_path_sum {π : V → ℝ} {A : Matrix V V ℝ}
    (hstat : ∀ v, ∑ u : V, π u * A u v = π v) :
    ∀ (r M : ℕ) (H : (Fin (M + 1) → V) → ℝ),
      (∑ p : Fin (r + M + 1) → V,
        (π (p 0) * ∏ t : Fin (r + M), A (p t.castSucc) (p t.succ)) *
          H (fun i : Fin (M + 1) ↦ p ⟨r + i.val, by omega⟩)) =
      ∑ p' : Fin (M + 1) → V,
        (π (p' 0) * ∏ t : Fin M, A (p' t.castSucc) (p' t.succ)) * H p'
  | 0, M, H => by
      let eqv : (Fin (0 + M + 1) → V) ≃ (Fin (M + 1) → V) :=
        { toFun := fun p i ↦ p ⟨0 + i.val, by omega⟩
          invFun := fun p' j ↦ p' ⟨j.val, by omega⟩
          left_inv := fun p ↦ funext fun j ↦ by dsimp only; congr 1; ext; simp
          right_inv := fun p' ↦ funext fun i ↦ by dsimp only; congr 1; ext; simp }
      refine Fintype.sum_equiv eqv _ _ fun p ↦ ?_
      have h0 : p 0 = eqv p 0 := rfl
      have hprod : (∏ t : Fin (0 + M), A (p t.castSucc) (p t.succ)) =
          ∏ t : Fin M, A ((eqv p) t.castSucc) ((eqv p) t.succ) := by
        refine Finset.prod_bij (fun t _ ↦ (⟨t.val, by omega⟩ : Fin M)) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) fun t _ ↦ ?_
        dsimp only [eqv]; congr 1 <;> congr 1 <;> ext <;> simp
      rw [h0, hprod]
      rfl
  | r + 1, M, H => by
      classical
      let eqv : (Fin (r + 1 + M + 1) → V) ≃ V × (Fin (r + M + 1) → V) :=
        { toFun := fun p ↦ (p 0, fun j : Fin (r + M + 1) ↦ p ⟨j.val + 1, by omega⟩)
          invFun := fun x k ↦ if hk : k.val = 0 then x.1 else x.2 ⟨k.val - 1, by omega⟩
          left_inv := fun p ↦ funext fun k ↦ by
            by_cases hk : k.val = 0
            · simp [show k = 0 from Fin.ext hk]
            · simp only [hk, ↓reduceDIte]; congr 1; ext; simp; omega
          right_inv := fun x ↦ by ext <;> simp }
      rw [Fintype.sum_equiv eqv _ (fun x : V × (Fin (r + M + 1) → V) ↦
          (π x.1 * A x.1 (x.2 0)) *
            ((∏ t : Fin (r + M), A (x.2 t.castSucc) (x.2 t.succ)) *
              H (fun i : Fin (M + 1) ↦ x.2 ⟨r + i.val, by omega⟩))) fun p ↦ ?_,
        Fintype.sum_prod_type, Finset.sum_comm]
      · simp_rw [← Finset.sum_mul, hstat, ← mul_assoc]
        exact burn_in_path_sum hstat r M H
      · have hprod : (∏ t : Fin (r + 1 + M), A (p t.castSucc) (p t.succ)) =
            A (p 0) (p ⟨1, by omega⟩) *
              ∏ t : Fin (r + M), A (p ⟨t.val + 1, by omega⟩) (p ⟨t.val + 2, by omega⟩) := by
          let eqf : Fin (r + 1 + M) ≃ Fin (r + M + 1) :=
            finCongr (by omega)
          rw [Fintype.prod_equiv eqf _ (fun t : Fin (r + M + 1) ↦
              A (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)) (fun t ↦ by congr 1),
            Fin.prod_univ_succ]
          refine congrArg₂ (· * ·) (by congr 1) ?_
          exact Finset.prod_congr rfl fun t _ ↦ by congr 1
        have hH : H (fun i : Fin (M + 1) ↦ p ⟨r + 1 + i.val, by omega⟩) =
            H (fun i : Fin (M + 1) ↦ (eqv p).2 ⟨r + i.val, by omega⟩) := by
          congr 1; funext i; dsimp only [eqv]; congr 1; ext; simp; omega
        change (π (p 0) * ∏ t : Fin (r + 1 + M), A (p t.castSucc) (p t.succ)) *
            H (fun i : Fin (M + 1) ↦ p ⟨r + 1 + i.val, by omega⟩) =
          (π (p 0) * A (p 0) (p ⟨1, by omega⟩)) *
            ((∏ t : Fin (r + M), A (p ⟨t.val + 1, by omega⟩) (p ⟨t.val + 2, by omega⟩)) *
              H (fun i : Fin (M + 1) ↦ (eqv p).2 ⟨r + i.val, by omega⟩))
        rw [hprod, hH]; ring

private lemma step_path_sum_eq_pow [DecidableEq V] (A : Matrix V V ℝ) :
    ∀ (m : ℕ) (x y : V),
      (∑ u : Fin (m + 1) → V,
        if u 0 = x then
          (∏ i : Fin m, A (u i.castSucc) (u i.succ)) * A (u (Fin.last m)) y
        else 0) = (A ^ (m + 1)) x y
  | 0, x, y => by
      let eq1 := Equiv.funUnique (Fin 1) V
      rw [Fintype.sum_equiv eq1
            (fun u : Fin 1 → V ↦ if u 0 = x then
              (∏ i : Fin 0, A (u i.castSucc) (u i.succ)) * A (u (Fin.last 0)) y else 0)
            (fun v : V ↦ if v = x then A v y else 0) (fun u ↦ by
              change (if u 0 = x then (∏ i : Fin 0, A (u i.castSucc) (u i.succ)) *
                  A (u 0) y else 0) = if u 0 = x then A (u 0) y else 0
              by_cases hu : u 0 = x <;> simp [hu])]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [pow_one]
  | m + 1, x, y => by
      rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) ↦ V)).symm
            (fun u : Fin (m + 2) → V ↦ if u 0 = x then
              (∏ i : Fin (m + 1), A (u i.castSucc) (u i.succ)) * A (u (Fin.last (m + 1))) y
            else 0)
            (fun pr : V × (Fin (m + 1) → V) ↦
              if pr.1 = x then
                A pr.1 (pr.2 0) * ((∏ i : Fin m, A (pr.2 i.castSucc) (pr.2 i.succ)) *
                  A (pr.2 (Fin.last m)) y)
              else 0) (fun u ↦ by
              simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
                Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail, Fin.succ_last]
              split_ifs <;> ring),
          Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsplit_u : (∑ u' : Fin (m + 1) → V,
            A x (u' 0) * ((∏ i : Fin m, A (u' i.castSucc) (u' i.succ)) *
              A (u' (Fin.last m)) y)) =
          ∑ z : V, A x z * ∑ u' : Fin (m + 1) → V,
            if u' 0 = z then
              (∏ i : Fin m, A (u' i.castSucc) (u' i.succ)) * A (u' (Fin.last m)) y
            else 0 := by
        rw [show (∑ u' : Fin (m + 1) → V,
              A x (u' 0) * ((∏ i : Fin m, A (u' i.castSucc) (u' i.succ)) *
                A (u' (Fin.last m)) y)) =
            ∑ u' : Fin (m + 1) → V, ∑ z : V,
              if u' 0 = z then
                A x z * ((∏ i : Fin m, A (u' i.castSucc) (u' i.succ)) *
                  A (u' (Fin.last m)) y)
              else 0 by
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ ↦ by split_ifs <;> ring
      rw [hsplit_u]
      simp_rw [step_path_sum_eq_pow A m _ y]
      rw [pow_succ' A (m + 1), Matrix.mul_apply]

private lemma subchain_zero_path_sum [DecidableEq V] (A : Matrix V V ℝ) {k : ℕ} (hk : 0 < k) :
    ∀ (L : ℕ) (x : V) (H : (Fin (L + 1) → V) → ℝ),
      (∑ p : Fin (L * k + 1) → V,
        if p 0 = x then
          (∏ t : Fin (L * k), A (p t.castSucc) (p t.succ)) *
            H (fun j : Fin (L + 1) ↦ p ⟨j.val * k, by nlinarith [j.isLt]⟩)
        else 0) =
      ∑ q : Fin (L + 1) → V,
        if q 0 = x then
          (∏ j : Fin L, (A ^ k) (q j.castSucc) (q j.succ)) * H q
        else 0
  | 0, x, H => by
      let eq1 : (Fin (0 * k + 1) → V) ≃ V :=
        { toFun := fun p ↦ p 0, invFun := fun v _ ↦ v,
          left_inv := fun p ↦ funext fun i ↦ by dsimp only; congr 1; ext; omega,
          right_inv := fun _ ↦ rfl }
      let eq2 : (Fin 1 → V) ≃ V := Equiv.funUnique (Fin 1) V
      rw [Fintype.sum_equiv eq1
            (fun p : Fin (0 * k + 1) → V ↦ if p 0 = x then
              (∏ t : Fin (0 * k), A (p t.castSucc) (p t.succ)) *
                H (fun j : Fin 1 ↦ p ⟨j.val * k, by nlinarith [j.isLt]⟩) else 0)
            (fun v : V ↦ if v = x then H (fun _ ↦ v) else 0) (fun p ↦ ?_)]
      · rw [Fintype.sum_equiv eq2
              (fun q : Fin 1 → V ↦ if q 0 = x then
                (∏ j : Fin 0, (A ^ k) (q j.castSucc) (q j.succ)) * H q else 0)
              (fun v : V ↦ if v = x then H (fun _ ↦ v) else 0) (fun q ↦ ?_)]
        · change (if q 0 = x then (∏ j : Fin 0, (A ^ k) (q j.castSucc) (q j.succ)) * H q else 0) =
              if q 0 = x then H (fun _ ↦ q 0) else 0
          by_cases hq : q 0 = x
          · simp only [hq, ↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
            congr 1; funext j; rw [Fin.fin_one_eq_zero j]; exact hq
          · simp [hq]
      · change (if p 0 = x then (∏ t : Fin (0 * k), A (p t.castSucc) (p t.succ)) *
            H (fun j : Fin 1 ↦ p ⟨j.val * k, by nlinarith [j.isLt]⟩) else 0) =
          if p 0 = x then H (fun _ ↦ p 0) else 0
        by_cases hp : p 0 = x
        · simp only [hp, ↓reduceIte]
          have hprod1 : (∏ t : Fin (0 * k), A (p t.castSucc) (p t.succ)) = 1 :=
            Finset.prod_eq_one fun t _ ↦ Fin.elim0 (t.cast (zero_mul k))
          rw [hprod1, one_mul]
          congr 1; funext j; rw [Fin.fin_one_eq_zero j]
          have hidx : (⟨(0 : Fin 1).val * k, by nlinarith [(0 : Fin 1).isLt]⟩ : Fin (0 * k +
              1)) = 0 :=
            Fin.ext (Nat.zero_mul k)
          rw [hidx]; exact hp
        · simp [hp]
  | L + 1, x, H => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hmul : (L + 1) * (k' + 1) = (k' + 1) + L * (k' + 1) := by ring
      let eqp : (Fin ((L + 1) * (k' + 1) + 1) → V) ≃
          (Fin (k' + 1) → V) × (Fin (L * (k' + 1) + 1) → V) :=
        { toFun := fun p ↦
            (fun i : Fin (k' + 1) ↦ p ⟨i.val, by nlinarith [i.isLt]⟩,
             fun j : Fin (L * (k' + 1) + 1) ↦ p ⟨(k' + 1) + j.val, by nlinarith [j.isLt]⟩)
          invFun := fun pr idx ↦
            if h : idx.val < k' + 1 then pr.1 ⟨idx.val, h⟩
            else pr.2 ⟨idx.val - (k' + 1), by have := idx.isLt; omega⟩
          left_inv := fun p ↦ funext fun idx ↦ by
            by_cases h : idx.val < k' + 1
            · simp [h]
            · simp only [h, ↓reduceDIte]; congr 1; ext; simp; omega
          right_inv := fun pr ↦ by
            ext i
            · simp [i.isLt]
            · simp [show ¬ ((k' + 1) + i.val < k' + 1) by omega] }
      have hsplit : ∀ p : Fin ((L + 1) * (k' + 1) + 1) → V,
          (if p 0 = x then
            (∏ t : Fin ((L + 1) * (k' + 1)), A (p t.castSucc) (p t.succ)) *
              H (fun j : Fin (L + 2) ↦ p ⟨j.val * (k' + 1), by nlinarith [j.isLt]⟩)
          else 0) =
          (if (eqp p).1 0 = x then
            ((∏ i : Fin k', A ((eqp p).1 i.castSucc) ((eqp p).1 i.succ)) *
              A ((eqp p).1 (Fin.last k')) ((eqp p).2 0)) *
            ((∏ t : Fin (L * (k' + 1)), A ((eqp p).2 t.castSucc) ((eqp p).2 t.succ)) *
              H (Fin.cons ((eqp p).1 0)
                (fun j : Fin (L + 1) ↦ (eqp p).2 ⟨j.val * (k' + 1), by nlinarith [j.isLt]⟩)))
          else 0) := fun p ↦ by
        have h0 : p 0 = (eqp p).1 0 := rfl
        rw [h0]; by_cases hp : (eqp p).1 0 = x
        · simp only [hp, ↓reduceIte]
          have hH : (fun j : Fin (L + 2) ↦ p ⟨j.val * (k' + 1), by nlinarith [j.isLt]⟩) =
              Fin.cons ((eqp p).1 0)
                (fun j : Fin (L + 1) ↦ (eqp p).2 ⟨j.val * (k' + 1), by nlinarith [j.isLt]⟩) := by
            funext j; refine Fin.cases ?_ ?_ j
            · simp [eqp]
            · intro j'; simp only [Fin.cons_succ, Fin.val_succ, eqp]; congr 1; ext; dsimp only; ring
          have hprod : (∏ t : Fin ((L + 1) * (k' + 1)), A (p t.castSucc) (p t.succ)) =
              ((∏ i : Fin k', A ((eqp p).1 i.castSucc) ((eqp p).1 i.succ)) *
                A ((eqp p).1 (Fin.last k')) ((eqp p).2 0)) *
              (∏ t : Fin (L * (k' + 1)), A ((eqp p).2 t.castSucc) ((eqp p).2 t.succ)) := by
            let eqf : Fin ((L + 1) * (k' + 1)) ≃ Fin ((k' + 1) + L * (k' + 1)) :=
              finCongr hmul
            rw [Fintype.prod_equiv eqf _ (fun t : Fin ((k' + 1) + L * (k' + 1)) ↦
                  A (p ⟨t.val, by have := t.isLt; omega⟩) (p ⟨t.val + 1, by have := t.isLt; omega⟩))
                  (fun t ↦ by congr 1),
              Fin.prod_univ_add, Fin.prod_univ_castSucc]
            refine congrArg₂ (· * ·) ?_ ?_
            · refine congrArg₂ (· * ·) ?_ (by congr 1)
              exact Finset.prod_congr rfl fun i _ ↦ by congr 1
            · exact Finset.prod_congr rfl fun t _ ↦ by congr 1
          rw [hH, hprod, hp, mul_assoc]
        · simp [hp]
      rw [Fintype.sum_equiv eqp
            (fun p : Fin ((L + 1) * (k' + 1) + 1) → V ↦
              if p 0 = x then
                (∏ t : Fin ((L + 1) * (k' + 1)), A (p t.castSucc) (p t.succ)) *
                  H (fun j : Fin (L + 2) ↦ p ⟨j.val * (k' + 1), by nlinarith [j.isLt]⟩)
              else 0)
            (fun pr : (Fin (k' + 1) → V) × (Fin (L * (k' + 1) + 1) → V) ↦
              if pr.1 0 = x then
                ((∏ i : Fin k', A (pr.1 i.castSucc) (pr.1 i.succ)) *
                  A (pr.1 (Fin.last k')) (pr.2 0)) *
                ((∏ t : Fin (L * (k' + 1)), A (pr.2 t.castSucc) (pr.2 t.succ)) *
                  H (Fin.cons (pr.1 0)
                    (fun j : Fin (L + 1) ↦ pr.2 ⟨j.val * (k' + 1), by nlinarith [j.isLt]⟩)))
              else 0) hsplit,
          Fintype.sum_prod_type]
      have hgroup : ∀ u : Fin (k' + 1) → V,
          (∑ p' : Fin (L * (k' + 1) + 1) → V,
            if u 0 = x then
              ((∏ i : Fin k', A (u i.castSucc) (u i.succ)) * A (u (Fin.last k')) (p' 0)) *
              ((∏ t : Fin (L * (k' + 1)), A (p' t.castSucc) (p' t.succ)) *
                H (Fin.cons (u 0)
                  (fun j : Fin (L + 1) ↦ p' ⟨j.val * (k' + 1), by nlinarith [j.isLt]⟩)))
            else 0) =
          ∑ y : V,
            (if u 0 = x then (∏ i : Fin k', A (u i.castSucc) (u i.succ)) * A (u (Fin.last k')) y
             else 0) *
            (∑ p' : Fin (L * (k' + 1) + 1) → V,
              if p' 0 = y then
                (∏ t : Fin (L * (k' + 1)), A (p' t.castSucc) (p' t.succ)) *
                  H (Fin.cons x (fun j : Fin (L + 1) ↦ p' ⟨j.val * (k' +
                      1), by nlinarith [j.isLt]⟩))
              else 0) := fun u ↦ by
        by_cases hu : u 0 = x
        · simp only [hu, ↓reduceIte]
          rw [show (∑ p' : Fin (L * (k' + 1) + 1) → V,
                ((∏ i : Fin k', A (u i.castSucc) (u i.succ)) * A (u (Fin.last k')) (p' 0)) *
                ((∏ t : Fin (L * (k' + 1)), A (p' t.castSucc) (p' t.succ)) *
                  H (Fin.cons x (fun j : Fin (L + 1) ↦ p' ⟨j.val * (k' +
                      1), by nlinarith [j.isLt]⟩)))) =
              ∑ y : V, ∑ p' : Fin (L * (k' + 1) + 1) → V,
                if p' 0 = y then
                  ((∏ i : Fin k', A (u i.castSucc) (u i.succ)) * A (u (Fin.last k')) y) *
                  ((∏ t : Fin (L * (k' + 1)), A (p' t.castSucc) (p' t.succ)) *
                    H (Fin.cons x (fun j : Fin (L + 1) ↦ p' ⟨j.val * (k' +
                        1), by nlinarith [j.isLt]⟩)))
                else 0 by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p' _ ↦ ?_
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ ↦ by split_ifs <;> ring
        · simp [hu]
      simp_rw [hgroup]
      rw [Finset.sum_comm]
      have hpow_step : ∀ y : V,
          (∑ u : Fin (k' + 1) → V,
            if u 0 = x then
              (∏ i : Fin k', A (u i.castSucc) (u i.succ)) * A (u (Fin.last k')) y
            else 0) = (A ^ (k' + 1)) x y := fun y ↦ step_path_sum_eq_pow A k' x y
      simp_rw [← Finset.sum_mul, hpow_step]
      have hrec : (∑ y : V, (A ^ (k' + 1)) x y *
            ∑ p' : Fin (L * (k' + 1) + 1) → V,
              if p' 0 = y then
                (∏ t : Fin (L * (k' + 1)), A (p' t.castSucc) (p' t.succ)) *
                  H (Fin.cons x (fun j : Fin (L + 1) ↦ p' ⟨j.val * (k' +
                      1), by nlinarith [j.isLt]⟩))
              else 0) =
          ∑ y : V, (A ^ (k' + 1)) x y *
            ∑ q' : Fin (L + 1) → V,
              if q' 0 = y then
                (∏ j : Fin L, (A ^ (k' + 1)) (q' j.castSucc) (q' j.succ)) * H (Fin.cons x q')
              else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [subchain_zero_path_sum A hk L y (fun q' ↦ H (Fin.cons x q'))]
      rw [hrec]
      symm
      rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (L + 2) ↦ V)).symm
            (fun q : Fin (L + 2) → V ↦ if q 0 = x then
              (∏ j : Fin (L + 1), (A ^ (k' + 1)) (q j.castSucc) (q j.succ)) * H q else 0)
            (fun pr : V × (Fin (L + 1) → V) ↦
              if pr.1 = x then
                (A ^ (k' + 1)) x (pr.2 0) *
                  ((∏ j : Fin L, (A ^ (k' + 1)) (pr.2 j.castSucc) (pr.2 j.succ)) *
                    H (Fin.cons x pr.2))
              else 0) (fun q ↦ by
              by_cases hq : q 0 = x
              · simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
                  Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail, hq, ↓reduceIte]
                rw [← hq, Fin.cons_self_tail]; ring
              · simp [Fin.consEquiv_symm_apply, hq]),
          Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show (∑ q' : Fin (L + 1) → V,
            (A ^ (k' + 1)) x (q' 0) *
              ((∏ j : Fin L, (A ^ (k' + 1)) (q' j.castSucc) (q' j.succ)) * H (Fin.cons x q'))) =
          ∑ q' : Fin (L + 1) → V, ∑ y : V,
            if q' 0 = y then
              (A ^ (k' + 1)) x y *
                ((∏ j : Fin L, (A ^ (k' + 1)) (q' j.castSucc) (q' j.succ)) * H (Fin.cons x q'))
            else 0 by
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ ↦ by split_ifs <;> ring

/-- **Residue-class $k$-subchain marginal law**: for a stationary Markov chain with transition
matrix `A` and stationary distribution `π`, any `k ≥ 1`, any offset `r : ℕ`, and any horizon
`L : ℕ`, the sub-chain `(ω (r + j * k))_{j : Fin (L + 1)}` has the same finite-path expectations
as `markovChainLaw` driven by `A ^ k`. -/
theorem integral_markovChainLaw_subchain [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {π : V → ℝ} (hπ_nonneg : ∀ v, 0 ≤ π v) (hπ_sum : ∑ v : V, π v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hstat : ∀ v, ∑ u : V, π u * A u v = π v)
    {k : ℕ} (hk : 0 < k) (r L : ℕ) (G : (Fin (L + 1) → V) → ℝ) :
    ∫ ω, G (fun j : Fin (L + 1) ↦ ω (r + j.val * k))
      ∂(TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
        (stochasticMatrixKernel A hA_nonneg hA_row)) =
      ∫ ω, G (fun j : Fin (L + 1) ↦ ω j.val)
        ∂(TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
          (stochasticMatrixKernel (A ^ k)
            ((IsStochasticMatrix.pow ⟨hA_nonneg, hA_row⟩ k).1)
            ((IsStochasticMatrix.pow ⟨hA_nonneg, hA_row⟩ k).2))) := by
  let N := r + L * k
  rw [integral_markovChainLaw_prefix hπ_nonneg hπ_sum hA_nonneg hA_row N
      (fun p : Fin (N + 1) → V ↦ G (fun j : Fin (L + 1) ↦
        p ⟨r + j.val * k, by
          have := Nat.mul_le_mul_right k (Nat.lt_succ_iff.mp j.isLt); dsimp only [N]; omega⟩)),
    integral_markovChainLaw_prefix hπ_nonneg hπ_sum _ _ L G]
  rw [burn_in_path_sum hstat r (L * k)
      (fun p' : Fin (L * k + 1) → V ↦
        G (fun j : Fin (L + 1) ↦
          p' ⟨j.val * k, by have := Nat.mul_le_mul_right k (Nat.lt_succ_iff.mp j.isLt); omega⟩))]
  have hgroup : ∀ (M : ℕ) (F : (Fin (M + 1) → V) → ℝ),
      (∑ p : Fin (M + 1) → V, F p) =
      ∑ x : V, ∑ p : Fin (M + 1) → V, if p 0 = x then F p else 0 := fun M F ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hgroup (L * k), hgroup L]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hfac : ∀ (M : ℕ) (B : Matrix V V ℝ) (H : (Fin (M + 1) → V) → ℝ),
      (∑ p : Fin (M + 1) → V,
        if p 0 = x then (π (p 0) * ∏ t : Fin M, B (p t.castSucc) (p t.succ)) * H p else 0) =
      π x * ∑ p : Fin (M + 1) → V,
        if p 0 = x then (∏ t : Fin M, B (p t.castSucc) (p t.succ)) * H p else 0 := fun M B H ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p 0 = x <;> [simp [hp, mul_assoc]; simp [hp]]
  rw [hfac (L * k) A, hfac L (A ^ k), subchain_zero_path_sum A hk L x G]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a S)).trans (hfg a (Finset.mem_insert_self a S)))

private lemma integral_finset_prod_le_prod_rpow {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty)
    {g : ι → Ω → ℝ} (hg_nonneg : ∀ r ∈ s, ∀ ω, 0 ≤ g r ω)
    (hg_meas : ∀ r ∈ s, Measurable (g r))
    (hg_bdd : ∀ r ∈ s, ∃ C : ℝ, ∀ ω, g r ω ≤ C) :
    ∫ ω, ∏ r ∈ s, g r ω ∂P ≤
      ∏ r ∈ s, (∫ ω, (g r ω) ^ (s.card : ℝ) ∂P) ^ (1 / (s.card : ℝ)) := by
  classical
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  let q : ℝ := 1 / (s.card : ℝ)
  have hq_nonneg : 0 ≤ q := by positivity
  let f : ι → Ω → ℝ≥0∞ := fun r ω ↦ ENNReal.ofReal ((g r ω) ^ (s.card : ℝ))
  have hf_meas : ∀ r ∈ s, AEMeasurable (f r) P := fun r hr ↦
    ((hg_meas r hr).pow_const _).ennreal_ofReal.aemeasurable
  have hp_sum : ∑ _ ∈ s, q = 1 := by simp [q, mul_inv_cancel₀ hcard_ne]
  have hholder := ENNReal.lintegral_prod_norm_pow_le s (μ := P) hf_meas hp_sum (fun _ _ ↦ hq_nonneg)
  have hlhs_eq : ∫⁻ ω, ∏ r ∈ s, (f r ω) ^ q ∂P = ENNReal.ofReal (∫ ω, ∏ r ∈ s, g r ω ∂P) := by
    have hpt : ∀ ω, ∏ r ∈ s, (f r ω) ^ q = ENNReal.ofReal (∏ r ∈ s, g r ω) := fun ω ↦ by
      rw [ENNReal.ofReal_prod_of_nonneg (fun r hr ↦ hg_nonneg r hr ω)]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      dsimp only [f]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hg_nonneg r hr ω) _) hq_nonneg,
        ← Real.rpow_mul (hg_nonneg r hr ω), mul_one_div_cancel hcard_ne, Real.rpow_one]
    simp_rw [hpt]
    have hprod_bdd : ∃ C : ℝ, ∀ ω, ‖∏ r ∈ s, g r ω‖ ≤ C := by
      choose C hC using hg_bdd
      refine ⟨∏ r ∈ s.attach, max (C r.val r.property) 0, fun ω ↦ ?_⟩
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun r hr ↦ hg_nonneg r hr ω),
        ← Finset.prod_attach s (fun r ↦ g r ω)]
      exact finset_prod_le_prod_of_nonneg s.attach
        (fun r _ ↦ hg_nonneg r.val r.property ω)
        (fun r _ ↦ (hC r.val r.property ω).trans (le_max_left _ _))
    obtain ⟨C, hC⟩ := hprod_bdd
    have hint : Integrable (fun ω ↦ ∏ r ∈ s, g r ω) P :=
      Integrable.of_bound (s.measurable_fun_prod fun r hr ↦ hg_meas r hr).aestronglyMeasurable C
        (Filter.Eventually.of_forall hC)
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun r hr ↦ hg_nonneg r hr ω)).symm
  have hrhs_eq : ∏ r ∈ s, (∫⁻ ω, f r ω ∂P) ^ q =
      ENNReal.ofReal (∏ r ∈ s, (∫ ω, (g r ω) ^ (s.card : ℝ) ∂P) ^ q) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun r hr ↦ Real.rpow_nonneg
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (hg_nonneg r hr ω) _) _)]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    obtain ⟨C, hC⟩ := hg_bdd r hr
    have hint : Integrable (fun ω ↦ (g r ω) ^ (s.card : ℝ)) P :=
      Integrable.of_bound ((hg_meas r hr).pow_const _).aestronglyMeasurable
        ((max C 0) ^ (s.card : ℝ)) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nonneg r hr ω) _)]
          exact Real.rpow_le_rpow (hg_nonneg r hr ω) ((hC ω).trans (le_max_left _ _))
            hcard_pos.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hg_nonneg r hr ω) _),
      ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun ω ↦ Real.rpow_nonneg (hg_nonneg r hr ω) _) hq_nonneg]
  rw [hlhs_eq, hrhs_eq] at hholder
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun r hr ↦ Real.rpow_nonneg
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hg_nonneg r hr ω) _) _)).mp hholder

private def residueEmb {n k L r : ℕ} (hk : 0 < k) (hL : r + L * k < n) :
    Fin (L + 1) ↪ Fin n where
  toFun j := ⟨r + j.val * k, by nlinarith [j.isLt, hL]⟩
  inj' j₁ j₂ h := Fin.ext (by
    have hv : r + j₁.val * k = r + j₂.val * k := Fin.mk.inj h
    exact Nat.eq_of_mul_eq_mul_right hk (by omega))

private lemma residueEmb_val {n k L r : ℕ} (hk : 0 < k) (hL : r + L * k < n) (j : Fin (L + 1)) :
    (residueEmb hk hL j).val = r + j.val * k := rfl

private def residueSigmaEmb {n k m₀ : ℕ} (hk : 0 < k) (hm₀ : m₀ ≤ k)
    (L : Fin m₀ → ℕ) (hL : ∀ r : Fin m₀, r.val + L r * k < n) :
    (Σ r : Fin m₀, Fin (L r + 1)) ↪ Fin n where
  toFun p := ⟨p.1.val + p.2.val * k, by nlinarith [p.2.isLt, hL p.1]⟩
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨r₁, j₁⟩
    rcases p₂ with ⟨r₂, j₂⟩
    have hv : r₁.val + j₁.val * k = r₂.val + j₂.val * k := Fin.mk.inj h
    have hr₁ : r₁.val < k := lt_of_lt_of_le r₁.isLt hm₀
    have hr₂ : r₂.val < k := lt_of_lt_of_le r₂.isLt hm₀
    have hmod : r₁.val = r₂.val := by
      have := congrArg (· % k) hv
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] using this
    have hr_eq : r₁ = r₂ := Fin.ext hmod
    subst hr_eq
    have hj_eq : j₁ = j₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hk (by omega))
    subst hj_eq; rfl

private lemma residueSigmaEmb_val {n k m₀ : ℕ} (hk : 0 < k) (hm₀ : m₀ ≤ k)
    (L : Fin m₀ → ℕ) (hL : ∀ r : Fin m₀, r.val + L r * k < n)
    (p : Σ r : Fin m₀, Fin (L r + 1)) :
    (residueSigmaEmb hk hm₀ L hL p).val = p.1.val + p.2.val * k := rfl

private lemma nonrev_markov_mgf_bound_of_k [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {π : V → ℝ} (hπ_nonneg : ∀ v, 0 ≤ π v) (hπ_sum : ∑ v : V, π v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hstat : ∀ v, ∑ u : V, π u * A u v = π v)
    {k : ℕ} (hk : 0 < k) (hlam_lt : meanZeroL2OpNorm (A ^ k) π < 1)
    {n : ℕ} (hn : 0 < n) {g : V → ℝ} (hg_mean : ∑ v : V, π v * g v = 0)
    {M : ℝ} (hM : 0 ≤ M) (hg_bound : ∀ v, |g v| ≤ M)
    {θ : ℝ} (hθ : 0 ≤ θ) (ht : 5 * ((k : ℝ) * θ * M) < 1 - meanZeroL2OpNorm (A ^ k) π ^ 2) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let V_g := ∑ v : V, π v * (g v) ^ 2
    ∫ ω, Real.exp (θ * ∑ i : Fin n, g (ω i)) ∂P ≤
      Real.exp (2 * (n : ℝ) * (k : ℝ) * V_g * θ ^ 2 /
        (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * ((k : ℝ) * θ * M))) := by
  intro P V_g
  have hA : IsStochasticMatrix A := ⟨hA_nonneg, hA_row⟩
  have hstat' : IsStationaryMeasure A π :=
    (isStationaryMeasure_iff A π).mpr (funext fun v ↦ hstat v)
  have hAk : IsStochasticMatrix (A ^ k) := hA.pow k
  have hstat_k : IsStationaryMeasure (A ^ k) π := hstat'.pow k
  have hstat_k' : ∀ v, ∑ u : V, π u * (A ^ k) u v = π v := fun v ↦ by
    have hy := congrFun ((isStationaryMeasure_iff (A ^ k) π).mp hstat_k) v
    simpa [Matrix.vecMul, dotProduct] using hy
  let m₀ : ℕ := min n k
  have hm₀_pos : 0 < m₀ := lt_min hn hk
  have hm₀_le_k : (m₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.min_le_right n k
  have hm₀_ne : (m₀ : ℝ) ≠ 0 := by positivity
  let L : Fin m₀ → ℕ := fun r ↦ (n - 1 - r.val) / k
  have hL_bound : ∀ r : Fin m₀, r.val + L r * k < n := fun r ↦ by
    have hrn : r.val < n := lt_of_lt_of_le r.isLt (Nat.min_le_left n k)
    have hdiv := Nat.div_mul_le_self (n - 1 - r.val) k
    dsimp only [L] at hdiv ⊢
    omega
  have hL_sum : (∑ r : Fin m₀, (L r + 1 : ℝ)) = (n : ℝ) := by
    have hnat : ∑ r : Fin m₀, (L r + 1) = n := by
      have hcard : ∀ r : Fin m₀,
          (Finset.univ.filter fun i : Fin n ↦ i.val % k = r.val).card = L r + 1 := fun r ↦ by
        let emb := residueEmb hk (hL_bound r)
        have heq : (Finset.univ.filter fun i : Fin n ↦ i.val % k = r.val) =
            Finset.univ.map emb := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hmod
            have hrk : r.val < k := lt_of_lt_of_le r.isLt (Nat.min_le_right n k)
            refine ⟨⟨(i.val - r.val) / k, ?_⟩, Fin.ext ?_⟩
            · have hle : i.val - r.val ≤ n - 1 - r.val := by omega
              exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
            · rw [residueEmb_val]
              dsimp only
              have hq : k * (i.val / k) + r.val = i.val := by
                have := Nat.div_add_mod i.val k; rwa [hmod] at this
              have hsub : i.val - r.val = (i.val / k) * k := by
                have : (i.val / k) * k + r.val = i.val := by simpa [mul_comm] using hq
                omega
              rw [hsub, Nat.mul_div_cancel _ hk]
              have : (i.val / k) * k + r.val = i.val := by simpa [mul_comm] using hq
              omega
          · rintro ⟨j, rfl⟩
            have hrk : r.val < k := lt_of_lt_of_le r.isLt (Nat.min_le_right n k)
            rw [residueEmb_val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrk]
        rw [heq, Finset.card_map, Finset.card_fin]
      have hpart : ∑ r : Fin m₀, (Finset.univ.filter fun i : Fin n ↦ i.val % k = r.val).card =
          (Finset.univ : Finset (Fin n)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter,
            true_and, iff_true]
          refine ⟨⟨i.val % k, lt_min (lt_of_le_of_lt (Nat.mod_le _ _) i.isLt)
              (Nat.mod_lt _ hk)⟩, rfl⟩
        · intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact hne (Fin.ext (hi₁.symm.trans hi₂))
      simp_rw [hcard] at hpart
      simpa using hpart
    exact_mod_cast hnat
  have hsum_split : ∀ ω : ℕ → V,
      (∑ i : Fin n, g (ω i)) = ∑ r : Fin m₀, ∑ j : Fin (L r + 1), g (ω (r.val + j.val * k)) := by
    intro ω
    let emb := residueSigmaEmb hk (Nat.min_le_right n k) L hL_bound
    have hsurj : Finset.univ.map emb = Finset.univ := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
      have hmod_lt : i.val % k < m₀ :=
          lt_min (lt_of_le_of_lt (Nat.mod_le _ _) i.isLt) (Nat.mod_lt _ hk)
      let r : Fin m₀ := ⟨i.val % k, hmod_lt⟩
      refine ⟨⟨r, ⟨(i.val - r.val) / k, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩⟩,
        Fin.ext ?_⟩
      rw [residueSigmaEmb_val]
      dsimp only [r]
      have hq : k * (i.val / k) + i.val % k = i.val := Nat.div_add_mod i.val k
      have hsub : i.val - i.val % k = (i.val / k) * k := by
        have : (i.val / k) * k + i.val % k = i.val := by simpa [mul_comm] using hq
        omega
      rw [hsub, Nat.mul_div_cancel _ hk]
      have : (i.val / k) * k + i.val % k = i.val := by simpa [mul_comm] using hq
      omega
    rw [← hsurj, Finset.sum_map, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rfl
  let f_sub : Fin m₀ → (ℕ → V) → ℝ := fun r ω ↦
    Real.exp (θ * ∑ j : Fin (L r + 1), g (ω (r.val + j.val * k)))
  have hprod_eq : ∀ ω : ℕ → V, Real.exp (θ * ∑ i : Fin n, g (ω i)) = ∏ r : Fin m₀, f_sub r ω :=
    fun ω ↦ by simp only [f_sub, hsum_split ω, Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod_eq]
  have : Nonempty (Fin m₀) := ⟨⟨0, hm₀_pos⟩⟩
  have : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw
      (probVecMeasure π hπ_nonneg hπ_sum) (stochasticMatrixKernel A hA_nonneg hA_row)))
  have hholder := integral_finset_prod_le_prod_rpow P Finset.univ Finset.univ_nonempty
    (g := f_sub) (fun r _ ω ↦ (Real.exp_pos _).le)
    (fun r _ ↦ Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (Measurable.of_discrete (f := g)).comp (measurable_pi_apply _))))
    (fun r _ ↦ ⟨Real.exp (θ * ((L r + 1 : ℝ) * M)), fun ω ↦ by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (le_trans
        (Finset.sum_le_sum fun j _ ↦ le_trans (le_abs_self _) (hg_bound _))
        (by simp)) hθ⟩)
  simp only [Finset.card_fin] at hholder
  let s : ℝ := (m₀ : ℝ) * θ
  have hs_nonneg : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hθ
  have hs_t : 5 * (s * M) < 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 := by
    have : 5 * (s * M) ≤ 5 * ((k : ℝ) * θ * M) := by
      simp only [s]; nlinarith [mul_nonneg hθ hM]
    exact lt_of_le_of_lt this ht
  have hsub_bound : ∀ r : Fin m₀,
      ∫ ω, (f_sub r ω) ^ (m₀ : ℝ) ∂P ≤
        Real.exp (2 * (L r + 1 : ℝ) * V_g * s ^ 2 /
          (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * (s * M))) := by
    intro r
    have heq_exp : (fun ω ↦ (f_sub r ω) ^ (m₀ : ℝ)) =
        fun ω ↦ Real.exp (s * ∑ j : Fin (L r + 1), g (ω (r.val + j.val * k))) := funext fun ω ↦ by
      simp only [f_sub, ← Real.exp_mul, s]; congr 1; ring
    rw [heq_exp, integral_markovChainLaw_subchain hπ_nonneg hπ_sum hA_nonneg hA_row hstat hk r.val
      (L r) (fun q ↦ Real.exp (s * ∑ j : Fin (L r + 1), g (q j)))]
    rw [integral_markovChainLaw_prefix hπ_nonneg hπ_sum _ _ (L r)
      (fun q ↦ Real.exp (s * ∑ j : Fin (L r + 1), g (q j)))]
    let S_sub := {v : V // 0 < π v}
    let w : S_sub → ℝ := fun u ↦ Real.sqrt (π u.val)
    have hw_pos : ∀ u : S_sub, 0 < w u := fun u ↦ Real.sqrt_pos.mpr u.property
    have hw_sq : ∀ u : S_sub, (w u) ^ 2 = π u.val := fun u ↦ Real.sq_sqrt u.property.le
    have hsum_S : ∀ h : V → ℝ, (∀ v, π v = 0 → h v = 0) → (∑ v : V, h v) = ∑ u : S_sub, h u.val :=
      fun h hh ↦ by
        rw [← Finset.sum_subtype (Finset.univ.filter fun v : V ↦ 0 < π v) (by simp) h]; symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
        exact hh v (le_antisymm hv (hπ_nonneg v))
    have hw_norm : ∑ u : S_sub, (w u) ^ 2 = 1 := by
      simp_rw [hw_sq]; rw [← hsum_S π (fun _ h ↦ h)]; exact hπ_sum
    have hnull_k : ∀ u v : V, 0 < π u → π v = 0 → (A ^ k) u v = 0 := fun u v hu hv ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg (hπ_nonneg x) (hAk.nonneg x v)).mp ((hstat_k' v).trans hv) u (Finset.mem_univ u)
      exact (mul_eq_zero.mp h0).resolve_left hu.ne'
    let B : Matrix S_sub S_sub ℝ := Matrix.of fun u v ↦ w u * (A ^ k) u.val v.val * (w v)⁻¹
    have hB_w : B *ᵥ w = w := by
      ext u; simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_congr rfl fun v _ ↦ by rw [mul_assoc, inv_mul_cancel₀ (hw_pos v).ne', mul_one],
        ← Finset.mul_sum, ← hsum_S (fun v ↦ (A ^ k) u.val v)
            (fun v hv ↦ hnull_k u.val v u.property hv),
        hAk.row_sum, mul_one]
    have hBt_w : Bᵀ *ᵥ w = w := by
      ext v; simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_congr rfl fun u _ ↦ by
          have : w u * (A ^ k) u.val v.val * (w v)⁻¹ * w u =
              (w v)⁻¹ * (π u.val * (A ^ k) u.val v.val) := by
            rw [← hw_sq u]; ring
          exact this,
        ← Finset.mul_sum, ← hsum_S (fun u ↦ π u * (A ^ k) u v.val) (fun u hu ↦ by simp [hu]),
        hstat_k' v.val, ← hw_sq v, sq, ← mul_assoc, inv_mul_cancel₀ (hw_pos v).ne', one_mul]
    have hB_gap : ∀ x : S_sub → ℝ, dotProduct w x = 0 →
        dotProduct (B *ᵥ x) (B *ᵥ x) ≤
          meanZeroL2OpNorm (A ^ k) π ^ 2 * dotProduct x x := fun x hwx ↦ by
      let φ : V → ℝ := fun v ↦ if h : 0 < π v then x ⟨v, h⟩ / w ⟨v, h⟩ else 0
      have hφ_norm : (weightedL2Norm π φ) ^ 2 = dotProduct x x := by
        rw [weightedL2Norm_sq hπ_nonneg, hsum_S _ (fun v hv ↦ by simp [hv])]
        exact Finset.sum_congr rfl fun ⟨sv, hs⟩ _ ↦ by
          simp only [φ, hs, ↓reduceDIte, div_pow, hw_sq]; field_simp [hs.ne']
      have hφ_mean : l2Inner π φ (fun _ ↦ 1) = 0 := by
        have hpt : ∀ u : S_sub, π u.val * (φ u.val * 1) = w u * x u := fun ⟨sv, hs⟩ ↦ by
          simp only [φ, hs, ↓reduceDIte, mul_one]
          exact (congrArg (· * (x ⟨sv, hs⟩ / w ⟨sv, hs⟩)) (hw_sq ⟨sv, hs⟩).symm).trans
            (by field_simp [(hw_pos ⟨sv, hs⟩).ne'])
        rw [l2Inner_def, hsum_S _ (fun v hv ↦ by simp [hv])]
        simp_rw [hpt]
        exact hwx
      have hAφ : ∀ u : S_sub, ((A ^ k) *ᵥ φ) u.val = (B *ᵥ x) u / w u := fun u ↦ by
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
        rw [hsum_S _ (fun v hv ↦ by rw [hnull_k u.val v u.property hv, zero_mul]), Finset.sum_div]
        exact Finset.sum_congr rfl fun ⟨tv, ht⟩ _ ↦ by
          simp only [φ, ht, ↓reduceDIte]; field_simp [(hw_pos u).ne', (hw_pos ⟨tv, ht⟩).ne']
      have hAφ_norm : (weightedL2Norm π ((A ^ k) *ᵥ φ)) ^ 2 =
          dotProduct (B *ᵥ x) (B *ᵥ x) := by
        rw [weightedL2Norm_sq hπ_nonneg, hsum_S _ (fun v hv ↦ by simp [hv])]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [hAφ u, div_pow, hw_sq]; field_simp
            [u.property.ne']
      have hsq := pow_le_pow_left₀ (weightedL2Norm_nonneg _ _)
        (weightedL2Norm_mulVec_le_meanZeroL2OpNorm hAk hstat_k hπ_nonneg hφ_mean) 2
      rwa [mul_pow, hAφ_norm, hφ_norm] at hsq
    let g_sub : Fin (L r + 1) → S_sub → ℝ := fun _ u ↦ g u.val
    have hg_sub_mean : ∀ i, ∑ u : S_sub, (w u) ^ 2 * g_sub i u = 0 := fun _ ↦ by
      simp_rw [hw_sq, g_sub]
      rw [← hsum_S (fun v ↦ π v * g v) (fun v hv ↦ by simp [hv])]
      exact hg_mean
    have hσ_eq : (∑ _ : Fin (L r + 1), ∑ u : S_sub, (w u) ^ 2 * (g_sub 0 u) ^ 2) =
        (L r + 1 : ℝ) * V_g := by
      have h1 : (∑ u : S_sub, (w u) ^ 2 * (g u.val) ^ 2) = V_g := by
        simp_rw [hw_sq]; rw [← hsum_S (fun v ↦ π v * (g v) ^ 2) (fun v hv ↦ by simp [hv])]
      simp [g_sub, h1]
    have hdot : dotProduct w (nonrevChainMatrix B (fun i u ↦ Real.exp (s * g_sub i u)) *ᵥ w) =
        ∑ q : Fin (L r + 1) → V,
          (π (q 0) * ∏ j : Fin (L r), (A ^ k) (q j.castSucc) (q j.succ)) *
            Real.exp (s * ∑ j : Fin (L r + 1), g (q j)) := by
      have hdot1 : dotProduct w (nonrevChainMatrix B (fun i u ↦ Real.exp (s * g_sub i u)) *ᵥ w) =
          ∑ q : Fin (L r + 1) → S_sub, w (q 0) * (∏ j : Fin (L r), B (q j.castSucc) (q j.succ)) *
            w (q (Fin.last (L r))) * ∏ j : Fin (L r + 1), Real.exp (s * g_sub j (q j)) := by
        simp only [dotProduct, nonrevChainMatrix_mulVec_eq_sum B w, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hdot1]
      let emb : (Fin (L r + 1) → S_sub) ↪ (Fin (L r + 1) → V) :=
        ⟨fun q j ↦ (q j).val, fun _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)⟩
      let F : (Fin (L r + 1) → V) → ℝ := fun q ↦
        (π (q 0) * ∏ j : Fin (L r), (A ^ k) (q j.castSucc) (q j.succ)) *
          Real.exp (s * ∑ j : Fin (L r + 1), g (q j))
      have hsub : ∑ q : Fin (L r + 1) → V, F q = ∑ q : Fin (L r + 1) → S_sub, F (emb q) := by
        symm; rw [← Finset.sum_map Finset.univ emb]
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
        have hnot : ¬ ∀ j : Fin (L r + 1), 0 < π (q j) := fun hall ↦
          hq (Finset.mem_map.mpr ⟨fun j ↦ ⟨q j, hall j⟩, Finset.mem_univ _, rfl⟩)
        push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
        have hex : ∃ idx : ℕ, ∃ hidx : idx < L r + 1, π (q ⟨idx, hidx⟩) = 0 :=
          ⟨j₀.val, j₀.isLt, le_antisymm hj₀ (hπ_nonneg _)⟩
        obtain ⟨hidx_lt, hidx_zero⟩ := Nat.find_spec hex
        generalize hidx_eq : Nat.find hex = idx at hidx_lt hidx_zero
        cases idx with
        | zero => simp only [F, Fin.mk_zero'] at hidx_zero ⊢; rw [hidx_zero, zero_mul, zero_mul]
        | succ j =>
          have hj_lt : j < L r := Nat.lt_of_succ_lt_succ hidx_lt
          have hj_pos : 0 < π (q ⟨j, Nat.lt_succ_of_lt hj_lt⟩) :=
            lt_of_le_of_ne (hπ_nonneg _) (Ne.symm fun h0 ↦
              Nat.find_min hex (by rw [hidx_eq]; exact Nat.lt_succ_self j)
                ⟨Nat.lt_succ_of_lt hj_lt, h0⟩)
          have hAk0 := hnull_k _ _ hj_pos hidx_zero
          simp only [F]
          rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj_lt⟩ : Fin (L r))) hAk0,
            mul_zero, zero_mul]
      have hprod_B : ∀ (l : ℕ) (q : Fin (l + 1) → S_sub),
          (∏ j : Fin l, B (q j.castSucc) (q j.succ)) =
          (∏ j : Fin l, (A ^ k) (q j.castSucc).val (q j.succ).val) *
            (w (q 0) * (w (q (Fin.last l)))⁻¹) := fun l ↦ by
        induction l with
        | zero => intro q; simp [mul_inv_cancel₀ (hw_pos (q 0)).ne']
        | succ l ihl =>
          intro q; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have hih := ihl (fun j ↦ q j.castSucc); simp only [Fin.succ_castSucc] at hih ⊢; rw [hih]
          simp only [B, Matrix.of_apply, Fin.castSucc_zero, Fin.succ_last]
          field_simp [(hw_pos (q (Fin.last l).castSucc)).ne']
      change _ = ∑ q : Fin (L r + 1) → V, F q
      rw [hsub]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      change _ = (π (q 0).val * ∏ j : Fin (L r), (A ^ k) (q j.castSucc).val (q j.succ).val) *
        Real.exp (s * ∑ j : Fin (L r + 1), g (q j).val)
      dsimp only [g_sub]
      rw [hprod_B (L r) q, Finset.mul_sum, Real.exp_sum, ← hw_sq (q 0)]
      field_simp [(hw_pos (q (Fin.last (L r)))).ne']
    rw [← hdot]
    have habs := abstract_nonrev_mgf_bound hB_w hBt_w hw_norm
      (meanZeroL2OpNorm_nonneg (A ^ k) π) hlam_lt hB_gap g_sub hg_sub_mean
      (fun _ u ↦ hg_bound u.val) hs_nonneg hM hs_t
    rw [hσ_eq, ← mul_assoc (2 : ℝ)] at habs
    exact habs
  have hV_nonneg : 0 ≤ V_g := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hπ_nonneg v) (sq_nonneg _)
  have hden_pos : 0 < 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * (s * M) := sub_pos.mpr hs_t
  have hden_k_pos : 0 < 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * ((k : ℝ) * θ * M) := sub_pos.mpr ht
  have hprod_rpow : (∏ r : Fin m₀, (∫ ω, (f_sub r ω) ^ (m₀ : ℝ) ∂P) ^ (1 / (m₀ : ℝ))) ≤
      ∏ r : Fin m₀, (Real.exp (2 * (L r + 1 : ℝ) * V_g * s ^ 2 /
        (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * (s * M)))) ^ (1 / (m₀ : ℝ)) := by
    induction (Finset.univ : Finset (Fin m₀)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul
        (Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
          (hsub_bound a) (one_div_nonneg.mpr (Nat.cast_nonneg _)))
        ih
        (Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg
          (integral_nonneg fun ω ↦ Real.rpow_nonneg (Real.exp_pos _).le _) _)
        (Real.rpow_nonneg (Real.exp_pos _).le _)
  refine hholder.trans (hprod_rpow.trans ?_)
  simp_rw [← Real.exp_mul]
  rw [← Real.exp_sum, Real.exp_le_exp]
  have hsum_alg : (∑ r : Fin m₀,
      (2 * (L r + 1 : ℝ) * V_g * s ^ 2 /
        (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * (s * M))) * (1 / (m₀ : ℝ))) =
      2 * (n : ℝ) * (m₀ : ℝ) * V_g * θ ^ 2 /
        (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * (s * M)) := by
    simp_rw [show ∀ r : Fin m₀,
        (2 * (L r + 1 : ℝ) * V_g * s ^ 2 /
          (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * (s * M))) * (1 / (m₀ : ℝ)) =
        (L r + 1 : ℝ) * (2 * (m₀ : ℝ) * V_g * θ ^ 2 /
          (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * (s * M))) from fun r ↦ by
      simp only [s]; field_simp [hm₀_ne]]
    rw [← Finset.sum_mul, hL_sum]; ring
  rw [hsum_alg]
  refine div_le_div₀ (by positivity) ?_ hden_k_pos ?_
  · gcongr
  · have : 5 * (s * M) ≤ 5 * ((k : ℝ) * θ * M) := by
      simp only [s]; nlinarith [mul_nonneg hθ hM]
    exact sub_le_sub_left this _

end SubchainHolder

/-! ### Paulin's Non-Reversible Markov Chain Bernstein Inequality -/

section NonrevBernstein

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma nonrev_bernstein_upper_of_lt
    {π : V → ℝ} (hπ_nonneg : ∀ v, 0 ≤ π v) (hπ_sum : ∑ v : V, π v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hstat : ∀ v, ∑ u : V, π u * A u v = π v)
    {γ' : ℝ} (hγ'_pos : 0 < γ') (hγ'_lt : γ' < pseudoSpectralGap A π)
    (f : V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v, |f v - ∑ u : V, π u * f u| ≤ M)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let μ_f := ∑ v : V, π v * f v
    let V_f := ∑ v : V, π v * (f v - μ_f) ^ 2
    P.real {ω | t ≤ ∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f} ≤
      Real.exp (- t ^ 2 * γ' / (8 * ((n : ℝ) + 1 / γ') * V_f + 20 * t * M)) := by
  intro P μ_f V_f
  have hP_le1 : ∀ s : Set (ℕ → V), P.real s ≤ 1 := fun s ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := s))
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_pow two_ne_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
    exact hP_le1 _
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  cases n with
  | zero =>
    rw [show {ω : ℕ → V | t ≤ ∑ i : Fin 0, f (ω i) - ((0 : ℕ) : ℝ) * μ_f} = ∅ from by
      ext ω; simp [not_le.mpr ht_pos], measureReal_empty]
    positivity
  | succ m =>
    let g : V → ℝ := fun v ↦ f v - μ_f
    have hg_mean : ∑ v : V, π v * g v = 0 := by
      simp_rw [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
      exact sub_self μ_f
    have hV_nonneg : 0 ≤ V_f := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hπ_nonneg v) (sq_nonneg _)
    by_cases hV0 : V_f = 0
    · have hg_zero : ∀ v : V, 0 < π v → g v = 0 := fun v hv ↦ by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
          mul_nonneg (hπ_nonneg w) (sq_nonneg _)).mp hV0 v (Finset.mem_univ v)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hv.ne')
      let E : Set (Fin (m + 1) → V) := {p | t ≤ ∑ i : Fin (m + 1), g (p i)}
      have hsub_eq : {ω : ℕ → V | t ≤ ∑ i : Fin (m + 1), f (ω i) - ((m + 1 : ℕ) : ℝ) * μ_f} =
          {ω | (fun i : Fin (m + 1) ↦ ω i) ∈ E} := by
        ext ω; simp only [Set.mem_ofPred_eq, E, g, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
      have hprob0 : P.real {ω | (fun i : Fin (m + 1) ↦ ω i) ∈ E} = 0 := by
        rw [measureReal_markovChainLaw_prefix hπ_nonneg hπ_sum hA_nonneg hA_row m E]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp : p ∈ E
        · rw [Set.indicator_of_mem hp]
          by_cases hall : ∀ i : Fin (m + 1), 0 < π (p i)
          · exfalso; have hp' : t ≤ ∑ i : Fin (m + 1), g (p i) := hp
            rw [Finset.sum_eq_zero fun i _ ↦ hg_zero (p i) (hall i)] at hp'
            linarith
          · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
            have hex : ∃ idx : ℕ, ∃ hidx : idx < m + 1, π (p ⟨idx, hidx⟩) = 0 :=
              ⟨i₀.val, i₀.isLt, le_antisymm hi₀ (hπ_nonneg _)⟩
            obtain ⟨hidx_lt, hidx_zero⟩ := Nat.find_spec hex
            generalize hidx_eq : Nat.find hex = idx at hidx_lt hidx_zero
            cases idx with
            | zero => simp only [Fin.mk_zero'] at hidx_zero; rw [hidx_zero, zero_mul]
            | succ j =>
              have hj_lt : j < m := Nat.lt_of_succ_lt_succ hidx_lt
              have hj_pos : 0 < π (p ⟨j, Nat.lt_succ_of_lt hj_lt⟩) :=
                lt_of_le_of_ne (hπ_nonneg _) (Ne.symm fun h0 ↦
                  Nat.find_min hex (by rw [hidx_eq]; exact Nat.lt_succ_self j)
                    ⟨Nat.lt_succ_of_lt hj_lt, h0⟩)
              have hA0 : A (p (⟨j, hj_lt⟩ : Fin m).castSucc) (p (⟨j, hj_lt⟩ : Fin m).succ) = 0 := by
                have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
                  mul_nonneg (hπ_nonneg u) (hA_nonneg u _)).mp
                  ((hstat (p ⟨j + 1, hidx_lt⟩)).trans hidx_zero)
                  (p ⟨j, Nat.lt_succ_of_lt hj_lt⟩) (Finset.mem_univ _)
                exact (mul_eq_zero.mp h0).resolve_left hj_pos.ne'
              rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj_lt⟩ : Fin m)) hA0, mul_zero]
        · exact Set.indicator_of_notMem hp _
      rw [hsub_eq, hprob0]; positivity
    have hV_pos : 0 < V_f := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
    obtain ⟨k, hk, hγ'k⟩ := exists_lt_pseudoSpectralGap hγ'_pos.le hγ'_lt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlam_lt : meanZeroL2OpNorm (A ^ k) π < 1 := by
      have h1 : 0 < (1 - meanZeroL2OpNorm (A ^ k) π ^ 2) / (k : ℝ) := lt_trans hγ'_pos hγ'k
      have h2 : 0 < 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 := (div_pos_iff_of_pos_right hk_pos).mp h1
      nlinarith [meanZeroL2OpNorm_nonneg (A ^ k) π]
    let σ_sq : ℝ := ((m + 1 : ℕ) + 1 / γ') * V_f
    have hσ_pos : 0 < σ_sq := by positivity
    have hden_pos : 0 < 4 * σ_sq + 5 * t * M := by positivity
    let θ : ℝ := t * γ' / (4 * σ_sq + 5 * t * M)
    have hθ_pos : 0 < θ := div_pos (mul_pos ht_pos hγ'_pos) hden_pos
    have h5θM_lt : 5 * (θ * M) < γ' := by
      rw [show 5 * (θ * M) = γ' * (5 * t * M / (4 * σ_sq + 5 * t * M)) by simp only [θ]; ring]
      nlinarith [(div_lt_one hden_pos).mpr (show 5 * t * M < 4 * σ_sq + 5 * t * M by linarith)]
    have h5kθM_lt : 5 * ((k : ℝ) * θ * M) < 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 := by
      have h1 : (k : ℝ) * γ' < 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 := by
        rw [mul_comm]; exact (lt_div_iff₀ hk_pos).mp hγ'k
      have h2 : 5 * ((k : ℝ) * θ * M) = (k : ℝ) * (5 * (θ * M)) := by ring
      rw [h2]
      exact lt_trans (mul_lt_mul_of_pos_left h5θM_lt hk_pos) h1
    let S_g : (ℕ → V) → ℝ := fun ω ↦ ∑ i : Fin (m + 1), g (ω i)
    have hS_meas : Measurable S_g := Finset.measurable_sum Finset.univ fun i _ ↦
      (Measurable.of_discrete (f := g)).comp (measurable_pi_apply i.val)
    have hint_exp : Integrable (fun ω ↦ Real.exp (θ * S_g ω)) P := Integrable.of_bound
      (Real.measurable_exp.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
      (Real.exp (θ * ((m + 1 : ℝ) * M))) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (le_trans
          (Finset.sum_le_sum fun i _ ↦ le_trans (le_abs_self _) (hbound (ω i)))
          (by simp)) hθ_pos.le)
    have hsub : {ω : ℕ → V | t ≤ ∑ i : Fin (m + 1), f (ω i) - ((m + 1 : ℕ) : ℝ) * μ_f} =
        {ω | Real.exp (θ * t) ≤ Real.exp (θ * S_g ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.exp_le_exp, S_g, g, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hθ_pos.le,
        fun h ↦ le_of_mul_le_mul_left h hθ_pos⟩
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_exp (Real.exp (θ * t))
    have hmgf := nonrev_markov_mgf_bound_of_k hπ_nonneg hπ_sum hA_nonneg hA_row hstat hk hlam_lt
      (Nat.succ_pos m) hg_mean hM hbound hθ_pos.le h5kθM_lt
    have hden_k_pos : 0 < 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * ((k : ℝ) * θ * M) :=
      sub_pos.mpr h5kθM_lt
    have hden_γ'_pos : 0 < γ' - 5 * (θ * M) := sub_pos.mpr h5θM_lt
    have hexp_le : 2 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) * V_f * θ ^ 2 /
        (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * ((k : ℝ) * θ * M)) ≤
        2 * σ_sq * θ ^ 2 / (γ' - 5 * (θ * M)) := by
      have h1 : 2 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) * V_f * θ ^ 2 /
          (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * ((k : ℝ) * θ * M)) ≤
          2 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) * V_f * θ ^ 2 / ((k : ℝ) * (γ' - 5 * (θ * M))) := by
        refine div_le_div_of_nonneg_left (by positivity) (mul_pos hk_pos hden_γ'_pos) ?_
        have h1' : (k : ℝ) * γ' ≤ 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 := by
          rw [mul_comm]; exact ((lt_div_iff₀ hk_pos).mp hγ'k).le
        linarith [show (k : ℝ) * (γ' - 5 * (θ * M)) = (k : ℝ) * γ' - 5 * ((k : ℝ) * θ * M) by ring]
      rw [show 2 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) * V_f * θ ^ 2 / ((k : ℝ) * (γ' - 5 * (θ * M))) =
          2 * ((m + 1 : ℕ) : ℝ) * V_f * θ ^ 2 / (γ' - 5 * (θ * M)) by
        field_simp [hk_pos.ne', hden_γ'_pos.ne']] at h1
      refine h1.trans (div_le_div_of_nonneg_right ?_ hden_γ'_pos.le)
      have hle_σ : ((m + 1 : ℕ) : ℝ) * V_f ≤ σ_sq := by
        simp only [σ_sq]; nlinarith [div_nonneg zero_le_one hγ'_pos.le]
      nlinarith [sq_nonneg θ]
    have hexp_alg : 2 * σ_sq * θ ^ 2 / (γ' - 5 * (θ * M)) - θ * t ≤
        - t ^ 2 * γ' / (8 * σ_sq + 20 * t * M) := by
      have hden_eq : γ' - 5 * (θ * M) = γ' * (4 * σ_sq) / (4 * σ_sq + 5 * t * M) := by
        simp only [θ]; field_simp [hden_pos.ne']; ring
      rw [hden_eq, show 2 * σ_sq * θ ^ 2 / (γ' * (4 * σ_sq) / (4 * σ_sq + 5 * t * M)) - θ * t =
          - t ^ 2 * γ' / (8 * σ_sq + 10 * t * M) by
        simp only [θ]; field_simp [hden_pos.ne', hγ'_pos.ne', hσ_pos.ne']; ring]
      have hdiv := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg t) hγ'_pos.le)
        (by positivity : 0 < 8 * σ_sq + 10 * t * M)
        (show 8 * σ_sq + 10 * t * M ≤ 8 * σ_sq + 20 * t * M by nlinarith [mul_nonneg ht_pos.le hM])
      simp_rw [neg_mul, neg_div]; exact neg_le_neg hdiv
    calc P.real {ω | t ≤ ∑ i : Fin (m + 1), f (ω i) - ((m + 1 : ℕ) : ℝ) * μ_f}
        = Real.exp (-θ * t) * (Real.exp (θ * t) *
            P.real {ω | Real.exp (θ * t) ≤ Real.exp (θ * S_g ω)}) := by
          rw [hsub, ← mul_assoc, ← Real.exp_add, show -θ * t + θ * t = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (-θ * t) *
            Real.exp (2 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) * V_f * θ ^ 2 /
              (1 - meanZeroL2OpNorm (A ^ k) π ^ 2 - 5 * ((k : ℝ) * θ * M))) :=
          mul_le_mul_of_nonneg_left (le_trans hm hmgf) (Real.exp_pos _).le
      _ ≤ Real.exp (-θ * t) * Real.exp (2 * σ_sq * θ ^ 2 / (γ' - 5 * (θ * M))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le
      _ ≤ Real.exp (- t ^ 2 * γ' / (8 * σ_sq + 20 * t * M)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [hexp_alg])
      _ = Real.exp (- t ^ 2 * γ' / (8 * ((m + 1 : ℕ) + 1 / γ') * V_f + 20 * t * M)) := by
          dsimp only [σ_sq]; congr 2; ring

/-- **Paulin's Non-Reversible Markov Chain Bernstein Inequality (Upper Tail)**: for a finite-state
stationary Markov chain with transition matrix `A`, stationary distribution `π`, pseudo-spectral
gap lower bound `0 < γ ≤ pseudoSpectralGap A π`, observable `f` with stationary mean `μ_f`,
range bound `|f v - μ_f| ≤ M`, and stationary variance `V_f`, for every `t ≥ 0`:
$$\mathbb{P}\!\left(\sum_{i=0}^{n-1} f(\omega_i) - n \mu_f \ge t\right)
  \le \exp\!\left(-\frac{t^2 \gamma}{8(n + 1/\gamma) V_f + 20 t M}\right).$$ -/
theorem nonreversible_markov_bernstein_upper
    {π : V → ℝ} (hπ_nonneg : ∀ v, 0 ≤ π v) (hπ_sum : ∑ v : V, π v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hstat : ∀ v, ∑ u : V, π u * A u v = π v)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : γ ≤ pseudoSpectralGap A π)
    (f : V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v, |f v - ∑ u : V, π u * f u| ≤ M)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let μ_f := ∑ v : V, π v * f v
    let V_f := ∑ v : V, π v * (f v - μ_f) ^ 2
    P.real {ω | t ≤ ∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f} ≤
      Real.exp (- t ^ 2 * γ / (8 * ((n : ℝ) + 1 / γ) * V_f + 20 * t * M)) := by
  intro P μ_f V_f
  have hP_le1 : ∀ s : Set (ℕ → V), P.real s ≤ 1 := fun s ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := s))
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_pow two_ne_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
    exact hP_le1 _
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hV_nonneg : 0 ≤ V_f := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hπ_nonneg v) (sq_nonneg _)
  by_cases hMV0 : M = 0 ∧ V_f = 0
  · obtain ⟨hM0, hV0⟩ := hMV0
    have hzero_bound : ∀ v : V, |f v - μ_f| ≤ 0 := fun v ↦ by simpa [hM0] using hbound v
    have hall_eq : ∀ v : V, f v = μ_f := fun v ↦
      sub_eq_zero.mp (abs_nonpos_iff.mp (hzero_bound v))
    have hemp : {ω : ℕ → V | t ≤ ∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f} = ∅ := by
      ext ω; simp [hall_eq, not_le.mpr ht_pos]
    rw [hemp, measureReal_empty]
    positivity
  have hden_pos : 0 < 8 * ((n : ℝ) + 1 / γ) * V_f + 20 * t * M := by
    by_cases hM0 : M = 0
    · have hV0 : V_f ≠ 0 := fun h ↦ hMV0 ⟨hM0, h⟩
      have hV_pos : 0 < V_f := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
      positivity
    · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      positivity
  have hcont : ContinuousWithinAt
      (fun x : ℝ ↦ Real.exp (- t ^ 2 * x / (8 * ((n : ℝ) + 1 / x) * V_f + 20 * t * M)))
      (Set.Ioo 0 γ) γ := by
    refine Real.continuous_exp.continuousAt.comp_continuousWithinAt ?_
    fun_prop (disch := first | exact hγ_pos.ne' | exact hden_pos.ne')
  have : Filter.NeBot (nhdsWithin γ (Set.Ioo 0 γ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hγ_pos.ne]; exact Set.right_mem_Icc.mpr hγ_pos.le)
  exact ge_of_tendsto hcont
    (Filter.eventually_of_mem self_mem_nhdsWithin fun γ' hγ' ↦
      nonrev_bernstein_upper_of_lt hπ_nonneg hπ_sum hA_nonneg hA_row hstat hγ'.1
        (lt_of_lt_of_le hγ'.2 hγ) f hM hbound n ht)

/-- **Paulin's Non-Reversible Markov Chain Bernstein Inequality (Lower Tail)**: for a finite-state
stationary Markov chain with transition matrix `A`, stationary distribution `π`, pseudo-spectral
gap lower bound `0 < γ ≤ pseudoSpectralGap A π`, observable `f` with stationary mean `μ_f`,
range bound `|f v - μ_f| ≤ M`, and stationary variance `V_f`, for every `t ≥ 0`:
$$\mathbb{P}\!\left(\sum_{i=0}^{n-1} f(\omega_i) - n \mu_f \le -t\right)
  \le \exp\!\left(-\frac{t^2 \gamma}{8(n + 1/\gamma) V_f + 20 t M}\right).$$ -/
theorem nonreversible_markov_bernstein_lower
    {π : V → ℝ} (hπ_nonneg : ∀ v, 0 ≤ π v) (hπ_sum : ∑ v : V, π v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hstat : ∀ v, ∑ u : V, π u * A u v = π v)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : γ ≤ pseudoSpectralGap A π)
    (f : V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v, |f v - ∑ u : V, π u * f u| ≤ M)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let μ_f := ∑ v : V, π v * f v
    let V_f := ∑ v : V, π v * (f v - μ_f) ^ 2
    P.real {ω | ∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f ≤ -t} ≤
      Real.exp (- t ^ 2 * γ / (8 * ((n : ℝ) + 1 / γ) * V_f + 20 * t * M)) := by
  intro P μ_f V_f
  have hneg_mean : (∑ v : V, π v * (-f v)) = -μ_f := by
    simp only [mul_neg, Finset.sum_neg_distrib, μ_f]
  have hneg_bound : ∀ v, |-f v - ∑ u : V, π u * (-f u)| ≤ M := fun v ↦ by
    rw [hneg_mean, show -f v - -μ_f = -(f v - μ_f) by ring, abs_neg]
    exact hbound v
  have hneg_var : (∑ v : V, π v * (-f v - -μ_f) ^ 2) = V_f := by
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hup := nonreversible_markov_bernstein_upper hπ_nonneg hπ_sum hA_nonneg hA_row hstat
    hγ_pos hγ (-f) hM hneg_bound n ht
  dsimp only [Pi.neg_apply] at hup
  rw [hneg_mean, hneg_var] at hup
  have hset : {ω : ℕ → V | ∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f ≤ -t} =
      {ω : ℕ → V | t ≤ ∑ i : Fin n, (-f) (ω i) - (n : ℝ) * (-μ_f)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib]; constructor <;>
      intro h <;> linarith
  rwa [hset]

/-- **Paulin's Non-Reversible Markov Chain Bernstein Inequality (Two-Sided)**: for a finite-state
stationary Markov chain with transition matrix `A`, stationary distribution `π`, pseudo-spectral
gap lower bound `0 < γ ≤ pseudoSpectralGap A π`, observable `f` with stationary mean `μ_f`,
range bound `|f v - μ_f| ≤ M`, and stationary variance `V_f`, for every `t ≥ 0`:
$$\mathbb{P}\!\left(\left|\sum_{i=0}^{n-1} f(\omega_i) - n \mu_f\right| \ge t\right)
  \le 2 \exp\!\left(-\frac{t^2 \gamma}{8(n + 1/\gamma) V_f + 20 t M}\right).$$ -/
theorem nonreversible_markov_bernstein
    {π : V → ℝ} (hπ_nonneg : ∀ v, 0 ≤ π v) (hπ_sum : ∑ v : V, π v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hstat : ∀ v, ∑ u : V, π u * A u v = π v)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : γ ≤ pseudoSpectralGap A π)
    (f : V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v, |f v - ∑ u : V, π u * f u| ≤ M)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let μ_f := ∑ v : V, π v * f v
    let V_f := ∑ v : V, π v * (f v - μ_f) ^ 2
    P.real {ω | t ≤ |∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f|} ≤
      2 * Real.exp (- t ^ 2 * γ / (8 * ((n : ℝ) + 1 / γ) * V_f + 20 * t * M)) := by
  intro P μ_f V_f
  have hup := nonreversible_markov_bernstein_upper hπ_nonneg hπ_sum hA_nonneg hA_row hstat
    hγ_pos hγ f hM hbound n ht
  have hlo := nonreversible_markov_bernstein_lower hπ_nonneg hπ_sum hA_nonneg hA_row hstat
    hγ_pos hγ f hM hbound n ht
  have hsub : {ω : ℕ → V | t ≤ |∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f|} ⊆
      {ω : ℕ → V | t ≤ ∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f} ∪
        {ω : ℕ → V | ∑ i : Fin n, f (ω i) - (n : ℝ) * μ_f ≤ -t} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  exact (le_trans (measureReal_mono hsub)
    (le_trans (measureReal_union_le _ _) (add_le_add hup hlo))).trans_eq (by ring)

end NonrevBernstein


/-! ### 3. Non-Vacuity Witness on `Fin 3` -/

section Witness

/-- Non-vacuity witness instantiating `ProbabilityTheory.nonreversible_markov_bernstein_lower`
on the non-reversible `biasedThreeCycleMatrix` with $\gamma = 3/4$. -/
theorem biasedThreeCycle_bernstein_lower_witness (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let hπ_nn : ∀ v, 0 ≤ π v := fun _ ↦ by norm_num
    let hπ_sum : ∑ v : Fin 3, π v = 1 := by norm_num [Fin.sum_univ_three, π]
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nn hπ_sum)
      (stochasticMatrixKernel biasedThreeCycleMatrix
        isStochasticMatrix_biasedThreeCycleMatrix.nonneg
        isStochasticMatrix_biasedThreeCycleMatrix.row_sum)
    let f : Fin 3 → ℝ := fun v ↦ if v = 0 then 1 else if v = 1 then -1 else 0
    P.real {ω | ∑ i : Fin n, f (ω i) ≤ -t} ≤
      Real.exp (- t ^ 2 * (3 / 4) / (8 * ((n : ℝ) + 4 / 3) * (2 / 3) + 20 * t)) := by
  intro π hπ_nn hπ_sum P f
  have hstat : ∀ v : Fin 3, ∑ u : Fin 3, π u * biasedThreeCycleMatrix u v = π v := fun v ↦ by
    have hv := congrFun
      ((isStationaryMeasure_iff biasedThreeCycleMatrix π).mp
        isStationaryMeasure_biasedThreeCycleMatrix) v
    simpa [Matrix.vecMul, dotProduct] using hv
  have hmean : ∑ v : Fin 3, π v * f v = 0 := by norm_num [Fin.sum_univ_three, π, f]
  have hbound : ∀ v : Fin 3, |f v - ∑ u : Fin 3, π u * f u| ≤ 1 := fun v ↦ by
    rw [hmean, sub_zero]; fin_cases v <;> norm_num [f]
  have hvar : ∑ v : Fin 3, π v * (f v - 0) ^ 2 = 2 / 3 := by
    norm_num [Fin.sum_univ_three, π, f]
  have hbern := nonreversible_markov_bernstein_lower hπ_nn hπ_sum
    isStochasticMatrix_biasedThreeCycleMatrix.nonneg
    isStochasticMatrix_biasedThreeCycleMatrix.row_sum hstat
    (by norm_num : (0 : ℝ) < 3 / 4) pseudoSpectralGap_biasedThreeCycleMatrix_ge
    f zero_le_one hbound n ht
  dsimp only at hbern
  rw [hmean, hvar, show (1 : ℝ) / (3 / 4 : ℝ) = 4 / 3 by norm_num] at hbern
  simpa using hbern

end Witness

end ProbabilityTheory
end
end
