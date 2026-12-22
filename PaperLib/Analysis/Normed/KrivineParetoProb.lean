/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import PaperLib.Analysis.Normed.LpSpreadingVariance
public import PaperLib.Probability.Concentration.ProductEfronStein

import Mathlib.Algebra.BigOperators.Field

/-!
# Truncated-Pareto Distribution and Spreading Factorization

This module defines the discrete truncated-Pareto distribution (`paretoW`, `paretoVal`) and its
conditioned interior law (`intW`, `intVal`), establishes their exact normalization and $p$-th moment
identities, and deduces the exact truncated-Pareto spreading factorization and active-dimension
stability estimates for `ℓ_p`-equivalent `1`-unconditional spreading norms under standard Lean
axioms.

## Main definitions

* `PaperLib.KrivinePareto.paretoW`, `PaperLib.KrivinePareto.paretoVal`: truncated-Pareto probability
  weights and coordinate values on `Fin (L + 1)`.
* `PaperLib.KrivinePareto.intW`, `PaperLib.KrivinePareto.intVal`: conditioned interior probability
  weights and coordinate values on `Fin H`.
* `PaperLib.KrivinePareto.goodVal`, `PaperLib.KrivinePareto.badVal`: interior and boundary
  shift-truncated coordinate observables on `Fin (L + 1)` for an optional shift `Option ℕ`.

## Main results

* `PaperLib.KrivinePareto.paretoW_succ`,
  `PaperLib.KrivinePareto.sum_pareto_shells`, `PaperLib.KrivinePareto.paretoW_nonneg`,
  `PaperLib.KrivinePareto.sum_paretoW`, `PaperLib.KrivinePareto.intW_nonneg`,
  `PaperLib.KrivinePareto.sum_intW`, `PaperLib.KrivinePareto.sum_intW_mul_intVal_rpow`:
  nonnegativity, geometric shell normalization, and exact interior $p$-th moment formula.
* `PaperLib.KrivinePareto.goodVal_none`, `PaperLib.KrivinePareto.goodVal_some_zero`,
  `PaperLib.KrivinePareto.goodVal_some_succ`, `PaperLib.KrivinePareto.goodVal_nonneg`,
  `PaperLib.KrivinePareto.badVal_nonneg`, `PaperLib.KrivinePareto.goodVal_le`,
  `PaperLib.KrivinePareto.goodVal_add_badVal`,
  `PaperLib.KrivinePareto.sum_paretoW_mul_badVal_rpow`: bounds, decomposition, and boundary
  $p$-th moment identity for shift-truncated coordinates.
* `PaperLib.KrivinePareto.finExpect_good_eq_fInt_card`: exact truncated-Pareto spreading
  factorization via `PaperLib.NormedSpace.finExpect_cond_factorization`.
* `PaperLib.KrivinePareto.abs_fInt_sub_le`: active-dimension Lipschitz stability of `fInt` via
  `PaperLib.NormedSpace.abs_finExpect_iid_sub_le`.

## References

* J.-L. Krivine, *Sous-espaces de dimension finie des espaces de Banach réticulés*, Ann. of Math.
  (2) **104**(1) (1976), 1--29, DOI `10.2307/1971054`.
* H. P. Rosenthal, *On a theorem of J. L. Krivine concerning block finite representability of `ℓ^p`
  in general Banach spaces*, J. Funct. Anal. **28**(2) (1978), 197--225,
  DOI `10.1016/0022-1236(78)90086-1`.
* H. Lemberg, *Nouvelle démonstration d'un théorème de J.-L. Krivine sur la finie représentation
  de `ℓ_p` dans un espace de Banach*, Israel J. Math. **39**(4) (1981), 341--348,
  DOI `10.1007/BF02761677`.
-/

public section

noncomputable section

open PaperLib.Probability.Concentration PaperLib.NormedSpace Finset Real
open scoped BigOperators

namespace PaperLib.KrivinePareto

section ParetoDist

/-- Truncated-Pareto probability weights on `Fin (L + 1)`: `0` has mass `q ^ (-(p * L))`
and `r.succ` (`r : Fin L`) has mass `(1 - q ^ (-p)) * q ^ (-(p * r))`. -/
@[expose]
def paretoW (q p : ℝ) (L : ℕ) : Fin (L + 1) → ℝ :=
  Fin.cases (q ^ (-(p * (L : ℝ))))
    (fun r : Fin L ↦ (1 - q ^ (-p)) * q ^ (-(p * (r : ℝ))))

/-- Evaluation of `paretoW` at successor index `r.succ`. -/
@[simp]
lemma paretoW_succ (q p : ℝ) (L : ℕ) (r : Fin L) :
    paretoW q p L r.succ = (1 - q ^ (-p)) * q ^ (-(p * (r : ℝ))) := rfl

/-- Truncated-Pareto values on `Fin (L + 1)`: `0 ↦ 0` and `r.succ ↦ q ^ (r : ℕ)`. -/
@[expose]
def paretoVal (q : ℝ) (L : ℕ) : Fin (L + 1) → ℝ :=
  Fin.cases 0 (fun r : Fin L ↦ q ^ (r : ℕ))

/-- Interior conditional weights on `Fin H` (`H ≥ 1`). -/
@[expose]
def intW (q p : ℝ) (H : ℕ) : Fin H → ℝ :=
  fun k ↦ ((1 - q ^ (-p)) * q ^ (-(p * (k : ℝ)))) / (1 - q ^ (-(p * (H : ℝ))))

/-- Interior values `k ↦ q ^ (k : ℕ)` on `Fin H`. -/
@[expose]
def intVal (q : ℝ) (H : ℕ) : Fin H → ℝ :=
  fun k ↦ q ^ (k : ℕ)

/-- Geometric shell sum identity for the truncated-Pareto weights. -/
lemma sum_pareto_shells {q p : ℝ} (hq : 1 < q) (K : ℕ) :
    ∑ r : Fin K, (1 - q ^ (-p)) * q ^ (-(p * (r : ℝ))) = 1 - q ^ (-(p * (K : ℝ))) := by
  have hq_pos : 0 < q := by linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hmul : q ^ (-p) * q ^ (-(p * (K : ℝ))) = q ^ (-(p * ((K + 1 : ℕ) : ℝ))) := by
      rw [← Real.rpow_add hq_pos]
      congr 1
      push_cast
      ring
    calc (1 - q ^ (-(p * (K : ℝ)))) + (1 - q ^ (-p)) * q ^ (-(p * (K : ℝ)))
        = 1 - q ^ (-p) * q ^ (-(p * (K : ℝ))) := by ring
      _ = 1 - q ^ (-(p * ((K + 1 : ℕ) : ℝ))) := by rw [hmul]

/-- Nonnegativity of `paretoW` for `q > 1` and `p > 0`. -/
lemma paretoW_nonneg {q p : ℝ} (hq : 1 < q) (hp : 0 < p) (L : ℕ) (x : Fin (L + 1)) :
    0 ≤ paretoW q p L x := by
  have hq_pos : 0 < q := by linarith
  refine Fin.cases ?_ ?_ x
  · dsimp [paretoW]; exact Real.rpow_nonneg hq_pos.le _
  · intro r
    dsimp [paretoW]
    have hle1 : q ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
    exact mul_nonneg (sub_nonneg.2 hle1) (Real.rpow_nonneg hq_pos.le _)

/-- Normalization `∑ x, paretoW q p L x = 1` for `q > 1`. -/
lemma sum_paretoW {q p : ℝ} (hq : 1 < q) (L : ℕ) :
    ∑ x : Fin (L + 1), paretoW q p L x = 1 := by
  rw [Fin.sum_univ_succ]
  dsimp [paretoW]
  rw [sum_pareto_shells hq L]
  ring

/-- Nonnegativity of `intW` for `q > 1`, `p > 0`, and `H ≥ 1`. -/
lemma intW_nonneg {q p : ℝ} (hq : 1 < q) (hp : 0 < p) {H : ℕ} (hH : 1 ≤ H) (k : Fin H) :
    0 ≤ intW q p H k := by
  have hq_pos : 0 < q := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 hH
  have hlt1 : q ^ (-(p * (H : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (by nlinarith)
  have hle1 : q ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
  exact div_nonneg (mul_nonneg (sub_nonneg.2 hle1) (Real.rpow_nonneg hq_pos.le _))
    (sub_pos.2 hlt1).le

/-- Normalization `∑ k, intW q p H k = 1` for `q > 1`, `p > 0`, and `H ≥ 1`. -/
lemma sum_intW {q p : ℝ} (hq : 1 < q) (hp : 0 < p) {H : ℕ} (hH : 1 ≤ H) :
    ∑ k : Fin H, intW q p H k = 1 := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 hH
  have hP0 : 0 < 1 - q ^ (-(p * (H : ℝ))) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hq (by nlinarith))
  dsimp [intW]
  rw [← Finset.sum_div, sum_pareto_shells hq H, div_self hP0.ne']

/-- Exact `p`-th moment identity for the interior conditional law (`q > 1`, `p > 0`, `H ≥ 1`). -/
lemma sum_intW_mul_intVal_rpow {q p : ℝ} (hq : 1 < q) (hp : 0 < p) {H : ℕ} (hH : 1 ≤ H) :
    ∑ k : Fin H, intW q p H k * (intVal q H k) ^ p =
      (H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ)))) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 hH
  have hP0 : 0 < 1 - q ^ (-(p * (H : ℝ))) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hq (by nlinarith))
  have hq_pos : 0 < q := by linarith
  have hterm : ∀ k : Fin H, intW q p H k * (intVal q H k) ^ p =
      (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ)))) := fun k ↦ by
    dsimp [intW, intVal]
    rw [← Real.rpow_natCast q (k : ℕ), ← Real.rpow_mul hq_pos.le]
    have hmul : q ^ (-(p * (k : ℝ))) * q ^ ((k : ℝ) * p) = 1 := by
      rw [← Real.rpow_add hq_pos, show -(p * (k : ℝ)) + (k : ℝ) * p = 0 by ring, Real.rpow_zero]
    calc (1 - q ^ (-p)) * q ^ (-(p * (k : ℝ))) / (1 - q ^ (-(p * (H : ℝ)))) *
          q ^ ((k : ℝ) * p)
        = (1 - q ^ (-p)) * (q ^ (-(p * (k : ℝ))) * q ^ ((k : ℝ) * p)) /
            (1 - q ^ (-(p * (H : ℝ)))) := by field_simp [hP0.ne']
      _ = (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ)))) := by rw [hmul, mul_one]
  simp_rw [hterm]
  simp [mul_div_assoc]

/-- Interior coordinate value for a shift `sh : Option ℕ` (`some s` keeps `s ≤ r < s + H`). -/
@[expose]
def goodVal (q : ℝ) (H L : ℕ) (sh : Option ℕ) (x : Fin (L + 1)) : ℝ :=
  match sh with
  | none => 0
  | some s =>
    Fin.cases 0
      (fun r : Fin L ↦ if s ≤ (r : ℕ) ∧ (r : ℕ) < s + H then q ^ ((r : ℕ) - s) else 0) x

/-- `goodVal` vanishes when `sh = none`. -/
@[simp]
lemma goodVal_none (q : ℝ) (H L : ℕ) (x : Fin (L + 1)) : goodVal q H L none x = 0 := rfl

/-- `goodVal` vanishes at index `0` when `sh = some s`. -/
@[simp]
lemma goodVal_some_zero (q : ℝ) (H L s : ℕ) : goodVal q H L (some s) 0 = 0 := rfl

/-- Evaluation of `goodVal` at successor index `r.succ` when `sh = some s`. -/
@[simp]
lemma goodVal_some_succ (q : ℝ) (H L s : ℕ) (r : Fin L) :
    goodVal q H L (some s) r.succ =
      if s ≤ (r : ℕ) ∧ (r : ℕ) < s + H then q ^ ((r : ℕ) - s) else 0 := rfl

/-- Boundary coordinate value complementing `goodVal` so `goodVal + badVal = coef * paretoVal`. -/
@[expose]
def badVal (q : ℝ) (H L : ℕ) (sh : Option ℕ) (x : Fin (L + 1)) : ℝ :=
  match sh with
  | none => 0
  | some s =>
    Fin.cases 0 (fun r : Fin L ↦
      if s ≤ (r : ℕ) ∧ (r : ℕ) < s + H then 0 else (q ^ s)⁻¹ * q ^ (r : ℕ)) x

/-- Nonnegativity of `goodVal` for `q ≥ 0`. -/
lemma goodVal_nonneg {q : ℝ} (hq : 0 ≤ q) (H L : ℕ) (sh : Option ℕ) (x : Fin (L + 1)) :
    0 ≤ goodVal q H L sh x := by
  cases sh with
  | none => simp [goodVal]
  | some s =>
    refine Fin.cases (by simp [goodVal]) (fun r ↦ ?_) x
    dsimp [goodVal]
    split_ifs <;> positivity

/-- Nonnegativity of `badVal` for `q > 0`. -/
lemma badVal_nonneg {q : ℝ} (hq : 0 < q) (H L : ℕ) (sh : Option ℕ) (x : Fin (L + 1)) :
    0 ≤ badVal q H L sh x := by
  have hq_nn : 0 ≤ q := hq.le
  cases sh with
  | none => simp [badVal]
  | some s =>
    refine Fin.cases (by simp [badVal]) (fun r ↦ ?_) x
    dsimp [badVal]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.2 (pow_nonneg hq_nn _)) (pow_nonneg hq_nn _)

/-- Uniform upper bound `goodVal q H L sh x ≤ q ^ L` for `q ≥ 1`. -/
lemma goodVal_le {q : ℝ} (hq : 1 ≤ q) (H L : ℕ) (sh : Option ℕ) (x : Fin (L + 1)) :
    goodVal q H L sh x ≤ q ^ L := by
  cases sh with
  | none =>
    simp only [goodVal]
    positivity
  | some s =>
    refine Fin.cases (by simp only [goodVal, Fin.cases_zero]; positivity) (fun r ↦ ?_) x
    dsimp [goodVal]
    split_ifs with h
    · exact pow_le_pow_right₀ hq (by omega)
    · positivity

/-- Decomposition `goodVal + badVal = coef * paretoVal`. -/
lemma goodVal_add_badVal {q : ℝ} (hq : 0 < q) (H L : ℕ) (sh : Option ℕ) (x : Fin (L + 1)) :
    goodVal q H L sh x + badVal q H L sh x =
      (match sh with | none => 0 | some s => (q ^ s)⁻¹) * paretoVal q L x := by
  cases sh with
  | none => simp [goodVal, badVal]
  | some s =>
    refine Fin.cases (by simp [goodVal, badVal, paretoVal]) (fun r ↦ ?_) x
    dsimp [goodVal, badVal, paretoVal]
    split_ifs with h
    · rw [add_zero]
      have hpow : q ^ (r : ℕ) = q ^ s * q ^ ((r : ℕ) - s) := by
        rw [← pow_add, Nat.add_sub_of_le h.1]
      rw [hpow, inv_mul_cancel_left₀ (pow_ne_zero s hq.ne')]
    · rw [zero_add]

/-- Boundary `p`-th moment identity for `badVal` under `paretoW`. -/
lemma sum_paretoW_mul_badVal_rpow {q p : ℝ} (hq : 1 < q) (hp : 0 < p) {S H : ℕ}
    (sh : Option ℕ) (hsh : ∀ s, sh = some s → s ≤ S) :
    ∑ x : Fin (S + H + 1), paretoW q p (S + H) x * (badVal q H (S + H) sh x) ^ p =
      (match sh with | none => 0 | some s => ((q ^ s)⁻¹) ^ p) *
        ((S : ℝ) * (1 - q ^ (-p))) := by
  have hq_pos : 0 < q := by linarith
  cases sh with
  | none => simp [badVal, Real.zero_rpow hp.ne']
  | some s =>
    have hsS : s ≤ S := hsh s rfl
    rw [Fin.sum_univ_succ]
    simp only [badVal, Fin.cases_zero, Real.zero_rpow hp.ne', mul_zero, zero_add, Fin.cases_succ]
    have hterm : ∀ r : Fin (S + H),
        paretoW q p (S + H) r.succ *
          (if s ≤ (r : ℕ) ∧ (r : ℕ) < s + H then (0 : ℝ) else (q ^ s)⁻¹ * q ^ (r : ℕ)) ^ p =
          if s ≤ (r : ℕ) ∧ (r : ℕ) < s + H then 0
          else ((q ^ s)⁻¹) ^ p * (1 - q ^ (-p)) := fun r ↦ by
      split_ifs with hr
      · rw [Real.zero_rpow hp.ne', mul_zero]
      · dsimp [paretoW]
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast q (r : ℕ), ← Real.rpow_mul hq_pos.le]
        have hmul : q ^ (-(p * (r : ℝ))) * q ^ ((r : ℝ) * p) = 1 := by
          rw [← Real.rpow_add hq_pos, show -(p * (r : ℝ)) + (r : ℝ) * p = 0 by ring,
            Real.rpow_zero]
        calc (1 - q ^ (-p)) * q ^ (-(p * (r : ℝ))) *
              (((q ^ s)⁻¹) ^ p * q ^ ((r : ℝ) * p))
            = ((q ^ s)⁻¹) ^ p * (1 - q ^ (-p)) *
                (q ^ (-(p * (r : ℝ))) * q ^ ((r : ℝ) * p)) := by ring
          _ = ((q ^ s)⁻¹) ^ p * (1 - q ^ (-p)) := by rw [hmul, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard :
        (Finset.univ.filter (fun r : Fin (S + H) ↦ ¬(s ≤ (r : ℕ) ∧ (r : ℕ) < s + H))).card =
          S := by
      have hcompl :
          (Finset.univ.filter (fun r : Fin (S + H) ↦ s ≤ (r : ℕ) ∧ (r : ℕ) < s + H)).card =
            H := by
        refine (Finset.card_bij
            (s := Finset.univ.filter (fun r : Fin (S + H) ↦ s ≤ (r : ℕ) ∧ (r : ℕ) < s + H))
            (t := Finset.range H) (fun r _ ↦ (r : ℕ) - s) ?_ ?_ ?_).trans (Finset.card_range H)
        · intro r hr
          rw [Finset.mem_filter] at hr
          rw [Finset.mem_range]; omega
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_filter] at hr₁ hr₂
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨s + k, by omega⟩, ?_, by simp⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simp, by simp only [add_lt_add_iff_left]; exact hk⟩
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (S + H))))
        (p := fun r : Fin (S + H) ↦ s ≤ (r : ℕ) ∧ (r : ℕ) < s + H)
      rw [hcompl, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [hcard]
    ring

/-- **Exact spreading factorization** of the expectation of `μ (finVec fun t ↦ goodVal ...)`
in terms of the i.i.d. interior expectation function `fInt k`. -/
theorem finExpect_good_eq_fInt_card {M S H : ℕ} {q p K : ℝ}
    (hq : 1 < q) (hp : 0 < p) (hH : 1 ≤ H) (μ : LpSpreadingNorm p K)
    (shM : Fin M → Option ℕ) (hshM : ∀ t s, shM t = some s → s ≤ S) :
    let L := S + H
    let fInt : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ intW q p H) (fun η ↦ μ (finVec fun u ↦ intVal q H (η u)))
    finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin M → Fin (L + 1) ↦
        μ (finVec fun t ↦ goodVal q H L (shM t) (ω t))) =
      finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin M → Fin (L + 1) ↦
        fInt (Finset.univ.filter (fun t : Fin M ↦ goodVal q H L (shM t) (ω t) ≠ 0)).card) := by
  intro L fInt
  have hq_pos : 0 < q := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 hH
  have hP0 : 0 < 1 - q ^ (-(p * (H : ℝ))) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hq (by nlinarith))
  have hint_sum : ∑ y : Fin H, intW q p H y = 1 := sum_intW hq hp hH
  have hint_ne : ∀ y : Fin H, intVal q H y ≠ 0 := by
    intro y
    dsimp [intVal]
    exact pow_ne_zero _ hq_pos.ne'
  have hcond : ∀ t : Fin M,
      (∀ x : Fin (L + 1), goodVal q H L (shM t) x = 0) ∨
      ∃ (c : ℝ) (φ : Fin H → Fin (L + 1)), Function.Injective φ ∧
        (∀ x : Fin (L + 1), goodVal q H L (shM t) x ≠ 0 ↔ x ∈ Set.range φ) ∧
        (∀ y : Fin H, goodVal q H L (shM t) (φ y) = intVal q H y) ∧
        (∀ y : Fin H, paretoW q p L (φ y) = c * intW q p H y) := by
    intro t
    cases hsh : shM t with
    | none =>
      exact Or.inl fun x ↦ goodVal_none q H L x
    | some s =>
      have hsS : s ≤ S := hshM t s hsh
      refine Or.inr ⟨q ^ (-(p * (s : ℝ))) * (1 - q ^ (-(p * (H : ℝ)))),
        fun y : Fin H ↦ Fin.succ ⟨s + (y : ℕ), by omega⟩, ?_, ?_, ?_, ?_⟩
      · intro y₁ y₂ hy
        have hval : (s + (y₁ : ℕ)) = (s + (y₂ : ℕ)) := by
          have := congrArg Fin.val hy
          simpa using this
        exact Fin.ext (by omega)
      · intro x
        refine Fin.cases ?_ ?_ x
        · simp only [goodVal_some_zero, ne_eq, not_true_eq_false, Set.mem_range,
            false_iff, not_exists]
          intro y
          exact Fin.succ_ne_zero _
        · intro r
          rw [goodVal_some_succ]
          constructor
          · intro hne
            have hr : s ≤ (r : ℕ) ∧ (r : ℕ) < s + H := by
              by_contra hnot
              simp only [hnot, ↓reduceIte] at hne
              exact hne rfl
            refine ⟨⟨(r : ℕ) - s, by omega⟩, Fin.ext ?_⟩
            simp only [Fin.val_succ]
            omega
          · rintro ⟨y, hy⟩
            have hr_eq : (r : ℕ) = s + (y : ℕ) := by
              have := congrArg Fin.val hy
              simp only [Fin.val_succ] at this
              omega
            have hr : s ≤ (r : ℕ) ∧ (r : ℕ) < s + H := by omega
            simp only [hr]
            exact pow_ne_zero _ hq_pos.ne'
      · intro y
        rw [goodVal_some_succ]
        have hy : s ≤ s + (y : ℕ) ∧ s + (y : ℕ) < s + H := by omega
        simp only [hy, add_tsub_cancel_left]
        rfl
      · intro y
        rw [paretoW_succ]
        dsimp [intW]
        have hmul : q ^ (-(p * (s : ℝ))) * q ^ (-(p * (y : ℝ))) =
            q ^ (-(p * (((s + (y : ℕ) : ℕ) : ℝ)))) := by
          rw [← Real.rpow_add hq_pos]
          congr 1
          push_cast
          ring
        calc (1 - q ^ (-p)) * q ^ (-(p * (((s + (y : ℕ) : ℕ) : ℝ))))
            = (1 - q ^ (-p)) * (q ^ (-(p * (s : ℝ))) * q ^ (-(p * (y : ℝ)))) := by rw [hmul]
          _ = q ^ (-(p * (s : ℝ))) * (1 - q ^ (-(p * (H : ℝ)))) *
                (((1 - q ^ (-p)) * q ^ (-(p * (y : ℝ)))) / (1 - q ^ (-(p * (H : ℝ))))) := by
              field_simp [hP0.ne']
  exact finExpect_cond_factorization (fun t ↦ goodVal q H L (shM t)) μ
    (intW q p H) hint_sum (intVal q H) hint_ne hcond

/-- Lipschitz-type stability of the i.i.d. interior expectation function `fInt` in the number of
active coordinates: `|fInt k₁ - fInt k₂| ≤ K * (|k₁ - k₂| * E_Yp) ^ (1 / p)`. -/
theorem abs_fInt_sub_le {q p K : ℝ} {H : ℕ}
    (hq : 1 < q) (hp : 1 < p) (hH : 1 ≤ H)
    (μ : LpSpreadingNorm p K) (k₁ k₂ : ℕ) :
    let fInt : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ intW q p H) (fun η ↦ μ (finVec fun u ↦ intVal q H (η u)))
    let E_Yp : ℝ := (H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ))))
    |fInt k₁ - fInt k₂| ≤ K * (|(k₁ : ℝ) - (k₂ : ℝ)| * E_Yp) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := by linarith
  have hint_nn : ∀ y : Fin H, 0 ≤ intW q p H y := intW_nonneg hq hp0 hH
  have hint_sum : ∑ y : Fin H, intW q p H y = 1 := sum_intW hq hp0 hH
  have hmom :
      ∑ y : Fin H, intW q p H y * |intVal q H y| ^ p =
        (H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ)))) := by
    have habs : ∀ y : Fin H, |intVal q H y| = intVal q H y := fun y ↦
      abs_of_nonneg (pow_nonneg hq_pos.le _)
    simp_rw [habs]
    exact sum_intW_mul_intVal_rpow hq hp0 hH
  simpa only [hmom] using abs_finExpect_iid_sub_le hp μ hint_nn hint_sum (intVal q H) k₁ k₂

end ParetoDist

section Witness

private lemma lpNorm_two_triangle (a b : ℕ →₀ ℝ) :
    lpNorm 2 (a + b) ≤ lpNorm 2 a + lpNorm 2 b := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  let S : Finset ℕ := a.support ∪ b.support
  have hA := lpNorm_eq_sum_of_subset (p := 2) h2 (S := S) Finset.subset_union_left
  have hB := lpNorm_eq_sum_of_subset (p := 2) h2 (S := S) Finset.subset_union_right
  have hAB := lpNorm_eq_sum_of_subset (p := 2) h2 (S := S) Finsupp.support_add
  rw [hAB, hA, hB]
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun k ↦ a k) (fun k ↦ b k)
  have hsA : 0 ≤ ∑ k ∈ S, a k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsB : 0 ≤ ∑ k ∈ S, b k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul :
      ∑ k ∈ S, a k * b k ≤ Real.sqrt (∑ k ∈ S, a k ^ 2) * Real.sqrt (∑ k ∈ S, b k ^ 2) := by
    rw [← Real.sqrt_mul hsA]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq :
      ∑ k ∈ S, (a + b) k ^ 2 ≤
        (Real.sqrt (∑ k ∈ S, a k ^ 2) + Real.sqrt (∑ k ∈ S, b k ^ 2)) ^ 2 := by
    calc ∑ k ∈ S, (a + b) k ^ 2
        = ∑ k ∈ S, (a k ^ 2 + 2 * (a k * b k) + b k ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [add_apply]; ring
      _ = ∑ k ∈ S, a k ^ 2 + 2 * ∑ k ∈ S, a k * b k + ∑ k ∈ S, b k ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ k ∈ S, a k ^ 2 +
            2 * (Real.sqrt (∑ k ∈ S, a k ^ 2) * Real.sqrt (∑ k ∈ S, b k ^ 2)) +
            ∑ k ∈ S, b k ^ 2 := by linarith
      _ = (Real.sqrt (∑ k ∈ S, a k ^ 2) + Real.sqrt (∑ k ∈ S, b k ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hsA, Real.sq_sqrt hsB]; ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩

private def l2SpreadingWitness : LpSpreadingNorm 2 1 := by
  refine LpSpreadingNorm.of (lpNorm 2) ?_ lpNorm_two_triangle ?_ ?_ ?_ ?_
  · intro c a
    by_cases hc : c = 0
    · subst hc; simp [lpNorm_zero (by norm_num : (0 : ℝ) < 2)]
    · rw [lpNorm_eq_sum_of_subset (p := 2) (by norm_num) (S := a.support)
        (Finsupp.support_smul_eq hc).subset,
        lpNorm_eq_sum_of_subset (p := 2) (by norm_num) (S := a.support) Finset.Subset.rfl]
      have hsum : ∑ k ∈ a.support, |(c • a) k| ^ (2 : ℝ) =
          |c| ^ (2 : ℝ) * ∑ k ∈ a.support, |a k| ^ (2 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [smul_apply, smul_eq_mul, abs_mul]
        exact Real.mul_rpow (abs_nonneg c) (abs_nonneg (a k))
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) 2)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) 2),
        ← Real.rpow_mul (abs_nonneg c)]
      norm_num
  · intro a b hab
    rw [lpNorm_eq_sum_of_subset (p := 2) (by norm_num) Finset.subset_union_left,
      lpNorm_eq_sum_of_subset (p := 2) (by norm_num) Finset.subset_union_right]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_le_sum fun k _ ↦
        Real.rpow_le_rpow (abs_nonneg _) (hab k) (by norm_num)) (by norm_num)
  · intro a φ hφ
    have hsupp : (a.mapDomain φ).support = a.support.image φ := by
      refine Finset.Subset.antisymm Finsupp.mapDomain_support fun m hm ↦ ?_
      rw [Finset.mem_image] at hm
      obtain ⟨k, hk, rfl⟩ := hm
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective hφ.injective]
      exact Finsupp.mem_support_iff.mp hk
    rw [lpNorm_eq_sum_of_subset (p := 2) (by norm_num) (S := a.support.image φ) hsupp.subset,
      Finset.sum_image (fun _ _ _ _ h ↦ hφ.injective h),
      lpNorm_eq_sum_of_subset (p := 2) (by norm_num) (S := a.support) Finset.Subset.rfl]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finsupp.mapDomain_apply_of_injective hφ.injective]
  · intro a; simp only [inv_one, one_mul, le_rfl]
  · intro a; simp only [one_mul, le_rfl]

example :
    let shM : Fin 2 → Option ℕ := ![none, some 0]
    let fInt : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ intW 2 2 2)
        (fun η ↦ l2SpreadingWitness (finVec fun u ↦ intVal 2 2 (η u)))
    let E_Yp : ℝ := ((2 : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-(2 : ℝ))) /
      (1 - (2 : ℝ) ^ (-((2 : ℝ) * ((2 : ℕ) : ℝ))))
    finExpect (fun _ ↦ paretoW 2 2 3) (fun ω : Fin 2 → Fin 4 ↦
        l2SpreadingWitness (finVec fun t ↦ goodVal 2 2 3 (shM t) (ω t))) =
      finExpect (fun _ ↦ paretoW 2 2 3) (fun ω : Fin 2 → Fin 4 ↦
        fInt (Finset.univ.filter (fun t : Fin 2 ↦ goodVal 2 2 3 (shM t) (ω t) ≠ 0)).card) ∧
      |fInt 1 - fInt 3| ≤ (1 : ℝ) * (|((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)| * E_Yp) ^ (1 / (2 : ℝ)) := by
  intro shM fInt E_Yp
  have hsh : ∀ t s, shM t = some s → s ≤ 1 := by
    intro t s hs
    fin_cases t <;> simp [shM] at hs
    omega
  exact ⟨finExpect_good_eq_fInt_card (M := 2) (S := 1) (H := 2) (q := 2) (p := 2) (K := 1)
    (by norm_num) (by norm_num) (by norm_num) l2SpreadingWitness shM hsh,
    abs_fInt_sub_le (q := 2) (p := 2) (K := 1) (H := 2)
      (by norm_num) (by norm_num) (by norm_num) l2SpreadingWitness 1 3⟩

end Witness

end PaperLib.KrivinePareto
