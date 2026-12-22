/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import PaperLib.Combinatorics.Hypergraph.WastefulColoring.StepConcentration
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Multi-Round Rödl Nibble Product Measures, Matching Dynamics, and Ball Locality

This module constructs the clamped Bernoulli coin mass function
`PaperLib.Combinatorics.Hypergraph.rodlNibbleCoinPMF`, the finite multi-round hyperedge-coin
product measure `PaperLib.Combinatorics.Hypergraph.rodlNibbleMeasure` on
`Fin T × ↥H.edges → Bool`, the recursive discrete expectation functionals `roundExpect` and
`nibbleExpect` over `NibbleSpace`, the multi-round Rödl nibble matching
`PaperLib.Combinatorics.Hypergraph.rodlNibbleMatching`, and its iterated vertex-ball locality
theorem `rodlNibbleMatching_mem_congr_of_vertBall`.

## Main definitions

* `PaperLib.Combinatorics.Hypergraph.rodlNibbleCoinPMF`: clamped Bernoulli coin PMF on `Bool`.
* `PaperLib.Combinatorics.Hypergraph.rodlNibbleMeasure`: finite multi-round hyperedge-coin product
  measure on `Fin T × ↥H.edges → Bool`.
* `PaperLib.Combinatorics.Hypergraph.NibbleSpace`,
  `PaperLib.Combinatorics.Hypergraph.roundExpect`,
  `PaperLib.Combinatorics.Hypergraph.nibbleExpect`: recursive discrete configuration spaces and
  round/multi-round Bernoulli expectation functionals.
* `PaperLib.Combinatorics.Hypergraph.rodlNibbleMatching`: deterministic multi-round Rödl nibble
  matching extracted from coin configurations.

## Main results

* `PaperLib.Combinatorics.Hypergraph.rodlNibbleMeasure_real_eq_nibbleExpect`: equivalence between
  product-measure probabilities and recursive `nibbleExpect` evaluation.
* `PaperLib.Combinatorics.Hypergraph.pairwiseDisjoint_rodlNibbleMatching`: every multi-round Rödl
  nibble output is a pairwise-disjoint hyperedge matching.
* `PaperLib.Combinatorics.Hypergraph.rodlNibbleMatching_mem_congr_of_vertBall`: `(T + 1)`-iterated
  vertex-ball locality of hyperedge membership in `rodlNibbleMatching`.
* `PaperLib.Combinatorics.Hypergraph.one_sub_pow_bounds`,
  `PaperLib.Combinatorics.Hypergraph.sum_eta_exp_neg_bounds`: exponential survival sandwich and
  telescoping Riemann-sum bounds across nibble rounds.

## References

* V. Rödl, *On a packing and covering problem*, European J. Combin. **6** (1985), 69–78.
* N. Pippenger and J. Spencer, *Asymptotic behavior of the chromatic index for hypergraphs*,
  J. Combin. Theory Ser. A **51** (1989), 24–42.
* Yeow Meng Chee, *A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal
  and Constant-Weight Codes*, arXiv:2610.10973 (2026) (source licensed under CC BY 4.0).

## Tags

hypergraph, Rödl nibble, edge coloring, matching, product measure, vertex-ball locality
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped ENNReal

namespace PaperLib.Combinatorics.Hypergraph

/-! ### 1. Classical Indicators, Exponential Estimates, and Drift Recurrences -/

section AnalyticHelpers

/-- Real `{0, 1}`-valued classical indicator of a proposition `P`. -/
noncomputable def nibbleInd (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

/-- `nibbleInd P = 1` when `P` holds. -/
theorem nibbleInd_pos {P : Prop} (h : P) : nibbleInd P = 1 := by
  dsimp only [nibbleInd]
  cases Classical.propDecidable P with
  | isFalse h' => exact (h' h).elim
  | isTrue _ => rfl

/-- `nibbleInd P = 0` when `¬ P` holds. -/
theorem nibbleInd_neg {P : Prop} (h : ¬ P) : nibbleInd P = 0 := by
  dsimp only [nibbleInd]
  cases Classical.propDecidable P with
  | isFalse _ => rfl
  | isTrue h' => exact (h h').elim

/-- `0 ≤ nibbleInd P` for every `P : Prop`. -/
theorem nibbleInd_nonneg (P : Prop) : 0 ≤ nibbleInd P := by
  by_cases h : P <;> simp [nibbleInd_pos, nibbleInd_neg, h]

/-- `nibbleInd P ≤ 1` for every `P : Prop`. -/
theorem nibbleInd_le_one (P : Prop) : nibbleInd P ≤ 1 := by
  by_cases h : P <;> simp [nibbleInd_pos, nibbleInd_neg, h]

/-- Monotonicity of `nibbleInd` under logical implication. -/
theorem nibbleInd_mono {P Q : Prop} (h : P → Q) : nibbleInd P ≤ nibbleInd Q := by
  by_cases hp : P
  · rw [nibbleInd_pos hp, nibbleInd_pos (h hp)]
  · rw [nibbleInd_neg hp]
    exact nibbleInd_nonneg Q

/-- Multiplicativity of `nibbleInd` on conjunctions. -/
theorem nibbleInd_and (P Q : Prop) : nibbleInd (P ∧ Q) = nibbleInd P * nibbleInd Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [nibbleInd_pos, nibbleInd_neg, hp, hq]

/-- Partition of unity `nibbleInd P + nibbleInd (¬ P) = 1`. -/
theorem nibbleInd_add_not (P : Prop) : nibbleInd P + nibbleInd (¬ P) = 1 := by
  by_cases hp : P <;> simp [nibbleInd_pos, nibbleInd_neg, hp]

/-- Real cardinality of `s.filter P` expressed as `∑ x ∈ s, nibbleInd (P x)`. -/
theorem card_filter_eq_sum_nibbleInd {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] : (#(s.filter P) : ℝ) = ∑ x ∈ s, nibbleInd (P x) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rw [Nat.cast_one, nibbleInd_pos hx]
  · rw [Nat.cast_zero, nibbleInd_neg hx]

/-- Bernoulli inequality `1 - n * q ≤ (1 - q) ^ n` for `q ≤ 1`. -/
theorem bernoulli_pow_ge {q : ℝ} (hq1 : q ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * q ≤ (1 - q) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - q by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg q)]

/-- Quadratic upper bound `exp u ≤ 1 + 2 * u` for `u ∈ [0, 1 / 2]`. -/
theorem exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 ≤ Real.exp (-u) * (1 + 2 * u) :=
    (show 1 ≤ (1 - u) * (1 + 2 * u) by nlinarith).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)]) (by linarith))
  calc Real.exp u
      ≤ Real.exp u * (Real.exp (-u) * (1 + 2 * u)) :=
        (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg u))
    _ = (Real.exp u * Real.exp (-u)) * (1 + 2 * u) := by ring
    _ = 1 + 2 * u := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Quadratic upper bound `exp (-u) ≤ 1 - u + u ^ 2` for `0 ≤ u`. -/
theorem exp_neg_le_one_sub_add_sq {u : ℝ} (hu0 : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 := by
  have hprod : 1 ≤ Real.exp u * (1 - u + u ^ 2) := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hnn : 0 ≤ 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have halg : 1 ≤ (1 + u) * (1 - u + u ^ 2) := by nlinarith [pow_nonneg hu0 3]
    exact halg.trans (mul_le_mul_of_nonneg_right h1 hnn)
  calc Real.exp (-u)
      ≤ Real.exp (-u) * (Real.exp u * (1 - u + u ^ 2)) :=
        (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _))
    _ = (Real.exp (-u) * Real.exp u) * (1 - u + u ^ 2) := by ring
    _ = 1 - u + u ^ 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Two-sided exponential sandwich for `(1 - q) ^ m` when `q ≤ 1 / 2`. -/
theorem one_sub_pow_bounds {q : ℝ} (hq_half : q ≤ 1 / 2) (m : ℕ) :
    Real.exp (-((m : ℝ) * q) - 2 * q * ((m : ℝ) * q)) ≤ (1 - q) ^ m ∧
      (1 - q) ^ m ≤ Real.exp (-((m : ℝ) * q)) := by
  have hexp_lo : Real.exp (-q - 2 * q ^ 2) ≤ 1 - q := by
    have h1 : 1 ≤ (1 - q) * Real.exp (q + 2 * q ^ 2) :=
      (show 1 ≤ (1 - q) * (1 + q + 2 * q ^ 2) by nlinarith).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (q + 2 * q ^ 2)])
          (by linarith))
    calc Real.exp (-q - 2 * q ^ 2)
        ≤ Real.exp (-q - 2 * q ^ 2) * ((1 - q) * Real.exp (q + 2 * q ^ 2)) :=
          (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))
      _ = (1 - q) * (Real.exp (-q - 2 * q ^ 2) * Real.exp (q + 2 * q ^ 2)) := by ring
      _ = 1 - q := by
          rw [← Real.exp_add, show (-q - 2 * q ^ 2) + (q + 2 * q ^ 2) = 0 by ring,
            Real.exp_zero, mul_one]
  refine ⟨?_, ?_⟩
  · calc Real.exp (-((m : ℝ) * q) - 2 * q * ((m : ℝ) * q))
        = Real.exp (-q - 2 * q ^ 2) ^ m := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ (1 - q) ^ m := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_lo m
  · calc (1 - q) ^ m ≤ Real.exp (-q) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) m
      _ = Real.exp (-((m : ℝ) * q)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Telescoping Riemann-sum bounds for `∑ r ∈ range T, η * exp (-r * η)` when `η ∈ (0, 1 / 2]`. -/
theorem sum_eta_exp_neg_bounds {η : ℝ} (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (T : ℕ) :
    1 - Real.exp (-(T : ℝ) * η) ≤ ∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η) ∧
      ∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η) ≤ 1 + 2 * η := by
  let f : ℕ → ℝ := fun r ↦ Real.exp (-(r : ℝ) * η)
  have htel : ∑ r ∈ Finset.range T, (f r - f (r + 1)) = 1 - Real.exp (-(T : ℝ) * η) := by
    rw [Finset.sum_range_sub' f T]
    simp [f]
  have hdiff : ∀ r : ℕ, f r - f (r + 1) = Real.exp (-(r : ℝ) * η) * (1 - Real.exp (-η)) := by
    intro r
    dsimp only [f]
    push_cast
    rw [show -((r : ℝ) + 1) * η = -(r : ℝ) * η + (-η) by ring, Real.exp_add]
    ring
  have h1_sub_hi : 1 - Real.exp (-η) ≤ η := by linarith [Real.add_one_le_exp (-η)]
  have h1_sub_lo : η - η ^ 2 ≤ 1 - Real.exp (-η) := by linarith [exp_neg_le_one_sub_add_sq hη0.le]
  refine ⟨?_, ?_⟩
  · rw [← htel]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [hdiff r]
    nlinarith [Real.exp_nonneg (-(r : ℝ) * η)]
  · obtain ⟨S, hS_eq⟩ : ∃ S : ℝ, S = ∑ r ∈ Finset.range T, η * Real.exp (-(r : ℝ) * η) := ⟨_, rfl⟩
    rw [← hS_eq]
    have hS0 : 0 ≤ S := by
      rw [hS_eq]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg hη0.le (Real.exp_nonneg _)
    have hmul_le : (1 - η) * S ≤ 1 := by
      have h1 : (1 - η) * S = ∑ r ∈ Finset.range T, (η - η ^ 2) * Real.exp (-(r : ℝ) * η) := by
        rw [hS_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have h2 : ∑ r ∈ Finset.range T, (η - η ^ 2) * Real.exp (-(r : ℝ) * η) ≤
          ∑ r ∈ Finset.range T, (f r - f (r + 1)) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [hdiff r]
        nlinarith [Real.exp_nonneg (-(r : ℝ) * η)]
      linarith [Real.exp_nonneg (-(T : ℝ) * η)]
    have hprod_ge : 1 ≤ (1 + 2 * η) * (1 - η) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hmul_le (show 0 ≤ 1 + 2 * η by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hprod_ge hS0]

/-- Bonferroni union lower-bound inequality on finite set families. -/
theorem sum_card_le_card_biUnion_add_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (A : α → Finset β) :
    ∑ y ∈ S, #(A y) ≤ #(S.biUnion A) + ∑ y₁ ∈ S, ∑ y₂ ∈ S.erase y₁, #(A y₁ ∩ A y₂) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hunion := Finset.card_union_add_card_inter (A a) (S.biUnion A)
    have hinter : #(A a ∩ S.biUnion A) ≤ ∑ y ∈ S, #(A a ∩ A y) := by
      rw [Finset.inter_biUnion]
      exact Finset.card_biUnion_le
    have hsub : ∑ y₁ ∈ S, ∑ y₂ ∈ S.erase y₁, #(A y₁ ∩ A y₂) ≤
        ∑ y₁ ∈ S, ∑ y₂ ∈ (insert a S).erase y₁, #(A y₁ ∩ A y₂) :=
      Finset.sum_le_sum fun y₁ _ ↦ Finset.sum_le_sum_of_subset
        (Finset.erase_subset_erase y₁ (Finset.subset_insert a S))
    omega

/-- Real error propagation bound for conditional surviving-degree mean drift in one nibble round. -/
theorem survMean_real_bounds {tr α η E_max D D_cur D_next K₁ ε_cur δ θ cC cB sC sB : ℝ}
    (ht2 : 2 ≤ tr) (hα0 : 0 ≤ α) (hα_le : α ≤ tr * η) (hη0 : 0 < η) (hηt : 10 * tr * η ≤ 1)
    (_hE1 : 1 ≤ E_max) (hD : 0 < D) (hDcur4 : 4 ≤ D_cur) (hD_le_cur : D ≤ E_max * D_cur)
    (hD_le_next : D ≤ E_max * D_next) (hexp_eq : D_next = D_cur * Real.exp (-α))
    (hK_eq : K₁ = 3 * tr ^ 2 * E_max) (hε0 : 0 < ε_cur) (hε_qtr : ε_cur ≤ 1 / 4)
    (_hδ0 : 0 < δ) (hθ0 : 0 < θ) (hcB0 : 0 ≤ cB) (hcB_hi : cB ≤ 2 * tr * D * θ)
    (hc_lo : (1 - ε_cur) * D_cur ≤ cC + cB) (hc_hi : cC + cB ≤ (1 + ε_cur) * D_cur)
    (hsB_lo : 0 ≤ sB) (hsB_hi : sB ≤ cB)
    (hsC_lo : cC * (Real.exp (-α) * (1 - (α * ε_cur + 2 * (η / D_cur)))) ≤ sC)
    (hsC_hi : sC ≤ cC * (Real.exp (-α) * (1 + 2 * (α * ε_cur + tr ^ 2 * η * E_max * δ)))) :
    |sC + sB - D_next| ≤ ((1 + 3 * tr * η) * ε_cur + K₁ * (δ + 1 / D + θ)) * D_next := by
  have hDcur_pos : 0 < D_cur := by linarith
  have hDnext_pos : 0 < D_next := hexp_eq ▸ mul_pos hDcur_pos (Real.exp_pos _)
  have hη1 : η ≤ 1 := by nlinarith only [ht2, hηt]
  have h2t_le_3t2 : 2 * tr ≤ 3 * tr ^ 2 := by nlinarith only [ht2]
  have hClean_hi : cC ≤ (1 + ε_cur) * D_cur := by linarith only [hc_hi, hcB0]
  have hClean_lo : (1 - ε_cur) * D_cur - 2 * tr * D * θ ≤ cC := by linarith only [hc_lo, hcB_hi]
  have hKE : 2 * tr * E_max ≤ K₁ := by
    rw [hK_eq]
    exact mul_le_mul_of_nonneg_right h2t_le_3t2 (by linarith [show 0 < E_max by nlinarith])
  have hE_pos : 0 < E_max := by nlinarith
  have hsB_next : sB ≤ 2 * tr * E_max * θ * D_next :=
    ((show sB ≤ (2 * tr * θ) * D by linarith only [hsB_hi, hcB_hi]).trans
      (mul_le_mul_of_nonneg_left hD_le_next (by positivity))).trans_eq (by ring)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · let u_lo := α * ε_cur + 2 * (η / D_cur)
    have hu_lo0 : 0 ≤ u_lo := by positivity
    have hq_small : η / D_cur ≤ 1 / 4 := by rw [div_le_iff₀ hDcur_pos]; linarith only [hη1, hDcur4]
    have hu_lo1 : u_lo ≤ 1 := by
      have := mul_le_mul hα_le hε_qtr hε0.le (mul_nonneg (by linarith) hη0.le)
      dsimp only [u_lo]
      linarith only [this, hηt, hq_small]
    have hhexp1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    have hq_invD : 2 * (η / D_cur) ≤ K₁ * (1 / D) := by
      have hq_le : η / D_cur ≤ E_max / D := (div_le_div_iff₀ hDcur_pos hD).mpr
        ((mul_le_mul hη1 hD_le_cur hD.le zero_le_one).trans_eq (one_mul _))
      have h2leK : 2 * E_max ≤ K₁ := by
        rw [hK_eq]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [ht2]) hE_pos.le
      exact (show 2 * (η / D_cur) ≤ (2 * E_max) * (1 / D) by
        linarith [show 2 * (E_max / D) = (2 * E_max) * (1 / D) by ring]).trans
        (mul_le_mul_of_nonneg_right h2leK (by positivity))
    have hsub : (1 - ε_cur) * D_cur * (1 - u_lo) - 2 * tr * D * θ ≤ cC * (1 - u_lo) := by
      nlinarith only [hClean_lo, hu_lo0, hu_lo1, show 0 ≤ 2 * tr * D * θ by positivity]
    have h1 : ((1 - ε_cur) * D_cur * (1 - u_lo) - 2 * tr * D * θ) * Real.exp (-α) ≤ sC :=
      ((mul_le_mul_of_nonneg_right hsub (Real.exp_nonneg _)).trans_eq (by ring)).trans hsC_lo
    have h2 : 2 * tr * D * θ * Real.exp (-α) ≤ K₁ * θ * D_next := by
      calc 2 * tr * D * θ * Real.exp (-α)
          ≤ 2 * tr * D * θ * 1 := mul_le_mul_of_nonneg_left hhexp1 (by positivity)
        _ ≤ (2 * tr * θ) * (E_max * D_next) := by
            rw [mul_one, show 2 * tr * D * θ = (2 * tr * θ) * D by ring]
            exact mul_le_mul_of_nonneg_left hD_le_next (by positivity)
        _ ≤ K₁ * θ * D_next := by
            rw [show (2 * tr * θ) * (E_max * D_next) = (2 * tr * E_max) * (θ * D_next) by ring,
              mul_assoc K₁]
            exact mul_le_mul_of_nonneg_right hKE (by positivity)
    have h3 : u_lo ≤ 3 * tr * η * ε_cur + K₁ * (1 / D) := by
      have ha1 := mul_le_mul_of_nonneg_right hα_le hε0.le
      have hnn : 0 ≤ tr * η * ε_cur := by positivity
      dsimp only [u_lo]
      linarith only [ha1, hnn, hq_invD]
    have hKδ0 : 0 ≤ K₁ * δ * D_next := by
      rw [hK_eq]
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) hDnext_pos.le
    have hp1 : 1 - ε_cur - u_lo ≤ (1 - ε_cur) * (1 - u_lo) := by nlinarith only [hε0, hu_lo0]
    have hmain : D_next - ((1 + 3 * tr * η) * ε_cur + K₁ * (δ + 1 / D + θ)) * D_next ≤
        ((1 - ε_cur) * D_cur * (1 - u_lo) - 2 * tr * D * θ) * Real.exp (-α) := by
      calc D_next - ((1 + 3 * tr * η) * ε_cur + K₁ * (δ + 1 / D + θ)) * D_next
          ≤ (1 - ε_cur) * (1 - u_lo) * D_next - 2 * tr * D * θ * Real.exp (-α) := by
            linarith only [mul_le_mul_of_nonneg_right hp1 hDnext_pos.le,
              mul_le_mul_of_nonneg_right h3 hDnext_pos.le, h2, hKδ0]
        _ = ((1 - ε_cur) * D_cur * (1 - u_lo) - 2 * tr * D * θ) * Real.exp (-α) := by
            rw [hexp_eq]
            ring
    linarith only [hmain, h1, hsB_lo]
  · have _hδ_nn : 0 ≤ δ := by linarith
    let u_hi := α * ε_cur + tr ^ 2 * η * E_max * δ
    have hu_hi0 : 0 ≤ u_hi := by positivity
    have hsC_next : sC ≤ ((1 + ε_cur) * (1 + 2 * u_hi)) * D_next := by
      calc sC ≤ ((1 + ε_cur) * D_cur) * (Real.exp (-α) * (1 + 2 * u_hi)) :=
            hsC_hi.trans (mul_le_mul_of_nonneg_right hClean_hi (by positivity))
        _ = ((1 + ε_cur) * (1 + 2 * u_hi)) * D_next := by rw [hexp_eq]; ring
    have h3uhi : 3 * u_hi ≤ 3 * tr * η * ε_cur + K₁ * δ := by
      have ha1 := mul_le_mul_of_nonneg_right hα_le hε0.le
      have ha2 : tr ^ 2 * η * E_max * δ ≤ tr ^ 2 * 1 * E_max * δ := by
        linarith only [mul_le_mul_of_nonneg_right hη1 (show 0 ≤ tr ^ 2 * E_max * δ by positivity)]
      dsimp only [u_hi]
      rw [hK_eq]
      linarith only [ha1, ha2]
    have hprod_hi : (1 + ε_cur) * (1 + 2 * u_hi) ≤ 1 + ε_cur + 3 * u_hi := by
      nlinarith only [hε_qtr, hu_hi0]
    have h2t_K : 2 * tr * E_max * θ ≤ K₁ * θ := mul_le_mul_of_nonneg_right hKE hθ0.le
    have hKD0 : 0 ≤ K₁ * (1 / D) * D_next := by rw [hK_eq]; positivity
    linarith only [hsC_next, hsB_next, mul_le_mul_of_nonneg_right hprod_hi hDnext_pos.le,
      mul_le_mul_of_nonneg_right h3uhi hDnext_pos.le,
      mul_le_mul_of_nonneg_right h2t_K hDnext_pos.le, hKD0]

/-- Relative active-degree error sequence across nibble rounds. -/
@[expose]
def nibbleEpsSeq (K₁ θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | r + 1 => 2 * nibbleEpsSeq K₁ θ r + (3 * K₁ + 1) * θ

/-- Initial value `nibbleEpsSeq K₁ θ 0 = θ`. -/
@[simp]
lemma nibbleEpsSeq_zero (K₁ θ : ℝ) : nibbleEpsSeq K₁ θ 0 = θ := rfl

/-- Step recurrence for `nibbleEpsSeq K₁ θ (r + 1)`. -/
lemma nibbleEpsSeq_succ (K₁ θ : ℝ) (r : ℕ) :
    nibbleEpsSeq K₁ θ (r + 1) = 2 * nibbleEpsSeq K₁ θ r + (3 * K₁ + 1) * θ := rfl

/-- Lower bound `θ ≤ nibbleEpsSeq K₁ θ r` for `0 ≤ K₁` and `0 < θ`. -/
theorem nibbleEpsSeq_pos {K₁ θ : ℝ} (hK : 0 ≤ K₁) (hθ : 0 < θ) :
    ∀ r : ℕ, θ ≤ nibbleEpsSeq K₁ θ r
  | 0 => le_rfl
  | r + 1 => by have ih := nibbleEpsSeq_pos hK hθ r; dsimp only [nibbleEpsSeq]; nlinarith

/-- Geometric upper bound on `nibbleEpsSeq K₁ θ r`. -/
theorem nibbleEpsSeq_upper {K₁ θ : ℝ} (hK : 0 ≤ K₁) (hθ : 0 ≤ θ) (r : ℕ) :
    nibbleEpsSeq K₁ θ r ≤ (2 : ℝ) ^ r * (3 * K₁ + 2) * θ := by
  have heq : ∀ n : ℕ, nibbleEpsSeq K₁ θ n + (3 * K₁ + 1) * θ =
      (2 : ℝ) ^ n * (3 * K₁ + 2) * θ := by
    intro n
    induction n with
    | zero => dsimp only [nibbleEpsSeq]; ring
    | succ n ih =>
      calc nibbleEpsSeq K₁ θ (n + 1) + (3 * K₁ + 1) * θ
          = 2 * (nibbleEpsSeq K₁ θ n + (3 * K₁ + 1) * θ) := by dsimp only [nibbleEpsSeq]; ring
        _ = (2 : ℝ) ^ (n + 1) * (3 * K₁ + 2) * θ := by rw [ih]; ring
  linarith [heq r, show 0 ≤ (3 * K₁ + 1) * θ by positivity]

/-- Per-vertex failure-probability sequence across nibble rounds. -/
@[expose]
def nibbleProbSeq (A B δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => A * nibbleProbSeq A B δ r + B * δ

/-- Initial value `nibbleProbSeq A B δ 0 = 0`. -/
@[simp]
lemma nibbleProbSeq_zero (A B δ : ℝ) : nibbleProbSeq A B δ 0 = 0 := rfl

/-- Step recurrence for `nibbleProbSeq A B δ (r + 1)`. -/
lemma nibbleProbSeq_succ (A B δ : ℝ) (r : ℕ) :
    nibbleProbSeq A B δ (r + 1) = A * nibbleProbSeq A B δ r + B * δ := rfl

/-- Nonnegativity of `nibbleProbSeq A B δ r` for nonnegative parameters. -/
theorem nibbleProbSeq_nonneg {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    ∀ r : ℕ, 0 ≤ nibbleProbSeq A B δ r
  | 0 => le_rfl
  | r + 1 => add_nonneg (mul_nonneg hA (nibbleProbSeq_nonneg hA hB hδ r)) (mul_nonneg hB hδ)

/-- Geometric upper bound `nibbleProbSeq A B δ r ≤ r * A ^ r * B * δ` for `1 ≤ A`. -/
theorem nibbleProbSeq_upper {A B δ : ℝ} (hA1 : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    ∀ r : ℕ, nibbleProbSeq A B δ r ≤ (r : ℝ) * A ^ r * B * δ
  | 0 => by simp [nibbleProbSeq]
  | r + 1 => by
      have ih := nibbleProbSeq_upper hA1 hB hδ r
      have hpow1 : 1 ≤ A ^ (r + 1) := one_le_pow₀ hA1
      calc nibbleProbSeq A B δ (r + 1)
          ≤ A * ((r : ℝ) * A ^ r * B * δ) + A ^ (r + 1) * (B * δ) := by
            dsimp only [nibbleProbSeq]
            linarith [mul_le_mul_of_nonneg_left ih (zero_le_one.trans hA1),
              mul_le_mul_of_nonneg_right hpow1 (mul_nonneg hB hδ)]
        _ = ((r + 1 : ℕ) : ℝ) * A ^ (r + 1) * B * δ := by push_cast; ring

end AnalyticHelpers

/-! ### 2. Finite Product Bernoulli Expectation and `Measure.pi` Equivalence -/

section BernoulliProduct

universe u

/-- Single-coin Bernoulli weight assigning `q` to `true` and `1 - q` to `false`. -/
def nibbleBernoulliVal (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

private lemma nibbleBernoulliVal_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    0 ≤ nibbleBernoulliVal q b := by
  cases b
  · change 0 ≤ 1 - q
    linarith
  · change 0 ≤ q
    exact hq0

private lemma sum_nibbleBernoulliVal (q : ℝ) : ∑ b : Bool, nibbleBernoulliVal q b = 1 := by
  simp [nibbleBernoulliVal]

/-- Product Bernoulli weight of a single-round configuration `σ : ι → Bool`. -/
def nibbleRoundWeight {ι : Type u} [Fintype ι] (q : ℝ) (σ : ι → Bool) : ℝ :=
  ∏ i : ι, nibbleBernoulliVal q (σ i)

private lemma nibbleRoundWeight_nonneg {ι : Type u} [Fintype ι] {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ : ι → Bool) : 0 ≤ nibbleRoundWeight q σ :=
  Finset.prod_nonneg fun i _ ↦ nibbleBernoulliVal_nonneg hq0 hq1 (σ i)

/-- Single-round Bernoulli expectation over `ι → Bool` with coin parameter `q`. -/
noncomputable def roundExpect {ι : Type u} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ σ : ι → Bool, nibbleRoundWeight q σ * f σ

private lemma roundExpect_fixed {ι : Type u} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (A : Finset ι) (target : ι → Bool) :
    roundExpect q (fun σ ↦ nibbleInd (∀ i ∈ A, σ i = target i)) =
      ∏ i ∈ A, nibbleBernoulliVal q (target i) := by
  dsimp only [roundExpect]
  let g (i : ι) (b : Bool) : ℝ :=
    if i ∈ A then (if b = target i then nibbleBernoulliVal q (target i) else 0)
    else nibbleBernoulliVal q b
  have hterm : ∀ σ : ι → Bool,
      nibbleRoundWeight q σ * nibbleInd (∀ i ∈ A, σ i = target i) = ∏ i : ι, g i (σ i) :=
    fun σ ↦ by
      by_cases hall : ∀ i ∈ A, σ i = target i
      · rw [nibbleInd_pos hall, mul_one]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [g]
        by_cases hiA : i ∈ A <;> simp [hiA, hall]
      · rw [nibbleInd_neg hall, mul_zero]
        push Not at hall
        rcases hall with ⟨i₀, hi₀, hne⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀, hne])).symm
  simp_rw [hterm]
  rw [(Fintype.prod_sum g).symm]
  have hval : ∀ i : ι,
      ∑ b : Bool, g i b = if i ∈ A then nibbleBernoulliVal q (target i) else 1 :=
    fun i ↦ by
      by_cases hiA : i ∈ A
      · cases ht : target i <;> simp [g, hiA, ht]
      · simpa [g, hiA] using sum_nibbleBernoulliVal q
  simp_rw [hval, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- `roundExpect` of the constant `1` observable equals `1`. -/
theorem roundExpect_one {ι : Type u} [Fintype ι] [DecidableEq ι] (q : ℝ) :
    roundExpect (ι := ι) q (fun _ ↦ 1) = 1 := by
  have h := roundExpect_fixed q (∅ : Finset ι) (fun _ ↦ false)
  have htr : ∀ σ : ι → Bool, nibbleInd (∀ i ∈ (∅ : Finset ι), σ i = false) = 1 :=
    fun _ ↦ nibbleInd_pos (by simp)
  simpa only [htr, Finset.prod_empty] using h

/-- `roundExpect` of a constant function equals that constant. -/
theorem roundExpect_const {ι : Type u} [Fintype ι] [DecidableEq ι] (q c : ℝ) :
    roundExpect (ι := ι) q (fun _ ↦ c) = c := by
  have h1 := roundExpect_one (ι := ι) q
  dsimp only [roundExpect] at h1 ⊢
  simp_rw [mul_one] at h1
  rw [← Finset.sum_mul, h1, one_mul]

/-- Additivity of `roundExpect`. -/
theorem roundExpect_add {ι : Type u} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (f g : (ι → Bool) → ℝ) :
    roundExpect q (fun σ ↦ f σ + g σ) = roundExpect q f + roundExpect q g := by
  dsimp only [roundExpect]
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Scalar linearity of `roundExpect`. -/
theorem roundExpect_const_mul {ι : Type u} [Fintype ι] [DecidableEq ι] (q c : ℝ)
    (f : (ι → Bool) → ℝ) :
    roundExpect q (fun σ ↦ c * f σ) = c * roundExpect q f := by
  dsimp only [roundExpect]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Finite-sum linearity of `roundExpect`. -/
theorem roundExpect_sum {ι : Type u} {α : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    roundExpect q (fun σ ↦ ∑ x ∈ s, f x σ) = ∑ x ∈ s, roundExpect q (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using roundExpect_const (ι := ι) q 0
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [roundExpect_add, ih]

/-- Monotonicity of `roundExpect` for `q ∈ [0, 1]`. -/
theorem roundExpect_mono {ι : Type u} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {f g : (ι → Bool) → ℝ} (hle : ∀ σ, f σ ≤ g σ) :
    roundExpect q f ≤ roundExpect q g := by
  dsimp only [roundExpect]
  exact Finset.sum_le_sum fun σ _ ↦
    mul_le_mul_of_nonneg_left (hle σ) (nibbleRoundWeight_nonneg hq0 hq1 σ)

/-- Probability under `roundExpect q` that all coordinates in `A` evaluate to `false`. -/
theorem roundExpect_all_false {ι : Type u} [Fintype ι] [DecidableEq ι] (q : ℝ) (A : Finset ι) :
    roundExpect q (fun σ ↦ nibbleInd (∀ i ∈ A, σ i = false)) = (1 - q) ^ #A := by
  rw [roundExpect_fixed q A (fun _ ↦ false)]
  simp [nibbleBernoulliVal]

/-- Probability under `roundExpect q` that `i₀ ∈ A` is `true` and all other `j ∈ A.erase i₀` are
`false`. -/
theorem roundExpect_single_true_rest_false {ι : Type u} [Fintype ι] [DecidableEq ι]
    (q : ℝ) {A : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ A) :
    roundExpect q (fun σ ↦ nibbleInd (σ i₀ = true ∧ ∀ j ∈ A.erase i₀, σ j = false)) =
      q * (1 - q) ^ #(A.erase i₀) := by
  let target : ι → Bool := fun j ↦ decide (j = i₀)
  have hiff : ∀ σ : ι → Bool,
      nibbleInd (σ i₀ = true ∧ ∀ j ∈ A.erase i₀, σ j = false) =
        nibbleInd (∀ j ∈ A, σ j = target j) := fun σ ↦ congrArg nibbleInd <| propext <| by
    constructor
    · rintro ⟨ht, hf⟩ j hj
      by_cases hji : j = i₀
      · subst hji
        simpa [target] using ht
      · simpa [target, hji] using hf j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    · intro hall
      refine ⟨by simpa [target] using hall i₀ hi₀, fun j hj ↦ ?_⟩
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simpa [target, hne] using hall j (Finset.mem_of_mem_erase hj)
  simp_rw [hiff]
  rw [roundExpect_fixed q A target, ← Finset.mul_prod_erase A _ hi₀]
  have hhead : nibbleBernoulliVal q (target i₀) = q := by simp [target, nibbleBernoulliVal]
  have hrest : ∀ j ∈ A.erase i₀, nibbleBernoulliVal q (target j) = 1 - q := fun j hj ↦ by
    have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    simp [target, hne, nibbleBernoulliVal]
  rw [hhead, Finset.prod_congr rfl hrest, Finset.prod_const]

/-- Iterated `r`-round Boolean coin configuration space `PUnit × (ι → Bool) × ⋯ × (ι → Bool)`. -/
@[expose]
def NibbleSpace (ι : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | r + 1 => NibbleSpace ι r × (ι → Bool)

/-- Finite-type instance on `NibbleSpace ι r`. -/
instance instFintypeNibbleSpace {ι : Type u} [Fintype ι] [DecidableEq ι] :
    ∀ r : ℕ, Fintype (NibbleSpace ι r)
  | 0 => inferInstanceAs (Fintype PUnit)
  | r + 1 => @instFintypeProd _ _ (instFintypeNibbleSpace r) inferInstance

/-- Iterated `r`-round Bernoulli expectation functional with round schedule `q_seq`. -/
@[expose]
noncomputable def nibbleExpect {ι : Type u} [Fintype ι] [DecidableEq ι] (q_seq : ℕ → ℝ) :
    (r : ℕ) → (NibbleSpace ι r → ℝ) → ℝ
  | 0, F => F PUnit.unit
  | r + 1, F => nibbleExpect q_seq r fun ω ↦ roundExpect (q_seq r) (fun σ ↦ F (ω, σ))

/-- Base evaluation `nibbleExpect q_seq 0 F = F PUnit.unit`. -/
@[simp]
lemma nibbleExpect_zero {ι : Type u} [Fintype ι] [DecidableEq ι] (q_seq : ℕ → ℝ)
    (F : NibbleSpace ι 0 → ℝ) : nibbleExpect q_seq 0 F = F PUnit.unit := rfl

/-- Recursive unfolding of `nibbleExpect q_seq (r + 1) F`. -/
lemma nibbleExpect_succ {ι : Type u} [Fintype ι] [DecidableEq ι] (q_seq : ℕ → ℝ) (r : ℕ)
    (F : NibbleSpace ι (r + 1) → ℝ) :
    nibbleExpect q_seq (r + 1) F =
      nibbleExpect q_seq r fun ω ↦ roundExpect (q_seq r) (fun σ ↦ F (ω, σ)) := rfl

/-- `nibbleExpect` of a constant function equals that constant. -/
theorem nibbleExpect_const {ι : Type u} [Fintype ι] [DecidableEq ι] (q_seq : ℕ → ℝ)
    (c : ℝ) : ∀ r : ℕ, nibbleExpect (ι := ι) q_seq r (fun _ ↦ c) = c
  | 0 => rfl
  | r + 1 => by
    dsimp only [nibbleExpect]
    simp_rw [roundExpect_const]
    exact nibbleExpect_const q_seq c r

/-- `nibbleExpect` of the constant `1` observable equals `1`. -/
theorem nibbleExpect_one {ι : Type u} [Fintype ι] [DecidableEq ι] (q_seq : ℕ → ℝ) (r : ℕ) :
    nibbleExpect (ι := ι) q_seq r (fun _ ↦ 1) = 1 :=
  nibbleExpect_const q_seq 1 r

/-- Additivity of `nibbleExpect`. -/
theorem nibbleExpect_add {ι : Type u} [Fintype ι] [DecidableEq ι] (q_seq : ℕ → ℝ) :
    ∀ (r : ℕ) (F G : NibbleSpace ι r → ℝ),
      nibbleExpect q_seq r (fun ω ↦ F ω + G ω) = nibbleExpect q_seq r F + nibbleExpect q_seq r G
  | 0, _, _ => rfl
  | r + 1, _, _ => by
    dsimp only [nibbleExpect]
    simp_rw [roundExpect_add]
    exact nibbleExpect_add q_seq r _ _

/-- Scalar linearity of `nibbleExpect`. -/
theorem nibbleExpect_const_mul {ι : Type u} [Fintype ι] [DecidableEq ι] (q_seq : ℕ → ℝ)
    (c : ℝ) : ∀ (r : ℕ) (F : NibbleSpace ι r → ℝ),
      nibbleExpect q_seq r (fun ω ↦ c * F ω) = c * nibbleExpect q_seq r F
  | 0, _ => rfl
  | r + 1, _ => by
    dsimp only [nibbleExpect]
    simp_rw [roundExpect_const_mul]
    exact nibbleExpect_const_mul q_seq c r _

/-- Subtraction linearity of `nibbleExpect`. -/
theorem nibbleExpect_sub {ι : Type u} [Fintype ι] [DecidableEq ι] (q_seq : ℕ → ℝ)
    (r : ℕ) (F G : NibbleSpace ι r → ℝ) :
    nibbleExpect q_seq r (fun ω ↦ F ω - G ω) = nibbleExpect q_seq r F - nibbleExpect q_seq r G := by
  have hsplit : (fun ω ↦ F ω - G ω) = fun ω ↦ F ω + (-1 : ℝ) * G ω := funext fun _ ↦ by ring
  rw [hsplit, nibbleExpect_add, nibbleExpect_const_mul]
  ring

/-- Finite-sum linearity of `nibbleExpect`. -/
theorem nibbleExpect_sum {ι : Type u} {α : Type*} [Fintype ι] [DecidableEq ι]
    (q_seq : ℕ → ℝ) (r : ℕ) (s : Finset α) (F : α → NibbleSpace ι r → ℝ) :
    nibbleExpect q_seq r (fun ω ↦ ∑ x ∈ s, F x ω) = ∑ x ∈ s, nibbleExpect q_seq r (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nibbleExpect_const (ι := ι) q_seq 0 r
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [nibbleExpect_add, ih]

/-- Monotonicity of `nibbleExpect` when `q_seq r ∈ [0, 1]` for all `r`. -/
theorem nibbleExpect_mono {ι : Type u} [Fintype ι] [DecidableEq ι] {q_seq : ℕ → ℝ}
    (hq0 : ∀ r, 0 ≤ q_seq r) (hq1 : ∀ r, q_seq r ≤ 1) :
    ∀ (r : ℕ) {F G : NibbleSpace ι r → ℝ}, (∀ ω, F ω ≤ G ω) →
      nibbleExpect q_seq r F ≤ nibbleExpect q_seq r G
  | 0, _, _, hle => hle PUnit.unit
  | r + 1, _, _, hle =>
    nibbleExpect_mono hq0 hq1 r fun ω ↦ roundExpect_mono (hq0 r) (hq1 r) (fun σ ↦ hle (ω, σ))

/-- Nonnegativity of `nibbleExpect` on nonnegative observables. -/
theorem nibbleExpect_nonneg {ι : Type u} [Fintype ι] [DecidableEq ι] {q_seq : ℕ → ℝ}
    (hq0 : ∀ r, 0 ≤ q_seq r) (hq1 : ∀ r, q_seq r ≤ 1) (r : ℕ)
    {F : NibbleSpace ι r → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) :
    0 ≤ nibbleExpect q_seq r F := by
  rw [← nibbleExpect_const (ι := ι) q_seq 0 r]
  exact nibbleExpect_mono hq0 hq1 r hF0

/-- Markov's inequality for `nibbleExpect` on nonnegative observables. -/
theorem nibbleExpect_markov {ι : Type u} [Fintype ι] [DecidableEq ι] {q_seq : ℕ → ℝ}
    (hq0 : ∀ r, 0 ≤ q_seq r) (hq1 : ∀ r, q_seq r ≤ 1) (r : ℕ)
    {F : NibbleSpace ι r → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) {a : ℝ} (ha : 0 < a) :
    nibbleExpect q_seq r (fun ω ↦ nibbleInd (a < F ω)) ≤ nibbleExpect q_seq r F / a := by
  rw [le_div_iff₀ ha, mul_comm, ← nibbleExpect_const_mul]
  refine nibbleExpect_mono hq0 hq1 r fun ω ↦ ?_
  by_cases hlt : a < F ω
  · rw [nibbleInd_pos hlt]
    linarith
  · rw [nibbleInd_neg hlt, mul_zero]
    exact hF0 ω

/-- Map from flat coin configurations `Fin r × ι → Bool` into `NibbleSpace ι r`. -/
@[expose]
def toNibbleSpace {ι : Type u} : (r : ℕ) → (Fin r × ι → Bool) → NibbleSpace ι r
  | 0, _ => PUnit.unit
  | r + 1, ω => (toNibbleSpace r (fun p ↦ ω (p.1.castSucc, p.2)), fun i ↦ ω (Fin.last r, i))

/-- Inverse map from `NibbleSpace ι r` to flat coin configurations `Fin r × ι → Bool`. -/
@[expose]
def ofNibbleSpace {ι : Type u} : (r : ℕ) → NibbleSpace ι r → (Fin r × ι → Bool)
  | 0, _, p => p.1.elim0
  | r + 1, (w, σ), p =>
      if h : p.1.val < r then ofNibbleSpace r w (⟨p.1.val, h⟩, p.2) else σ p.2

/-- `toNibbleSpace r` is a left inverse to `ofNibbleSpace r`. -/
theorem toNibbleSpace_ofNibbleSpace {ι : Type u} :
    ∀ (r : ℕ) (w : NibbleSpace ι r), toNibbleSpace r (ofNibbleSpace r w) = w
  | 0, PUnit.unit => rfl
  | r + 1, (w, σ) => by
      dsimp only [toNibbleSpace, ofNibbleSpace]
      have h1 : (fun p : Fin r × ι ↦
          if h : (p.1.castSucc).val < r then ofNibbleSpace r w (⟨(p.1.castSucc).val, h⟩, p.2)
          else σ p.2) = ofNibbleSpace r w := by
        funext ⟨j, i⟩
        simp [j.isLt]
      have h2 : (fun i : ι ↦
          if h : (Fin.last r).val < r then ofNibbleSpace r w (⟨(Fin.last r).val, h⟩, i)
          else σ i) = σ := by
        funext i
        simp
      rw [h1, h2, toNibbleSpace_ofNibbleSpace r w]

private lemma ofNibbleSpace_toNibbleSpace {ι : Type u} :
    ∀ (r : ℕ) (ω : Fin r × ι → Bool), ofNibbleSpace r (toNibbleSpace r ω) = ω
  | 0, _ => funext fun ⟨j, _⟩ ↦ j.elim0
  | r + 1, ω => by
      funext ⟨j, i⟩
      dsimp only [ofNibbleSpace, toNibbleSpace]
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte]
        have ih := congrFun (ofNibbleSpace_toNibbleSpace r (fun p ↦ ω (p.1.castSucc, p.2)))
          (⟨j.val, hj⟩, i)
        have hcast : (⟨j.val, hj⟩ : Fin r).castSucc = j := Fin.ext rfl
        simpa [hcast] using ih
      · simp only [hj, ↓reduceDIte]
        have hlast : Fin.last r = j := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
        rw [hlast]

private noncomputable def nibbleSpaceEquiv (r : ℕ) (ι : Type u) :
    (Fin r × ι → Bool) ≃ NibbleSpace ι r where
  toFun := toNibbleSpace r
  invFun := ofNibbleSpace r
  left_inv := ofNibbleSpace_toNibbleSpace r
  right_inv := toNibbleSpace_ofNibbleSpace r

private def nibbleWeight {ι : Type u} [Fintype ι] (q_seq : ℕ → ℝ) :
    (r : ℕ) → NibbleSpace ι r → ℝ
  | 0, _ => 1
  | r + 1, (w, σ) => nibbleWeight q_seq r w * nibbleRoundWeight (q_seq r) σ

private lemma nibbleExpect_eq_sum_nibbleWeight {ι : Type u} [Fintype ι] [DecidableEq ι]
    (q_seq : ℕ → ℝ) :
    ∀ (r : ℕ) (F : NibbleSpace ι r → ℝ),
      nibbleExpect q_seq r F = ∑ w : NibbleSpace ι r, nibbleWeight q_seq r w * F w
  | 0, F => by
      change F PUnit.unit = ∑ w : PUnit, 1 * F w
      rw [Finset.univ_unique, Finset.sum_singleton, one_mul]
  | r + 1, F => by
      change nibbleExpect q_seq r (fun w ↦ roundExpect (q_seq r) (fun σ ↦ F (w, σ))) =
        ∑ p : NibbleSpace ι r × (ι → Bool),
          (nibbleWeight q_seq r p.1 * nibbleRoundWeight (q_seq r) p.2) * F p
      rw [nibbleExpect_eq_sum_nibbleWeight q_seq r, Fintype.sum_prod_type]
      dsimp only [roundExpect]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      ring

private lemma nibbleWeight_toNibbleSpace {ι : Type u} [Fintype ι]
    (q_seq : ℕ → ℝ) :
    ∀ (r : ℕ) (ω : Fin r × ι → Bool),
      nibbleWeight q_seq r (toNibbleSpace r ω) =
        ∏ c : Fin r × ι, nibbleBernoulliVal (q_seq c.1.val) (ω c)
  | 0, _ => by simp [nibbleWeight]
  | r + 1, ω => by
      dsimp only [nibbleWeight, toNibbleSpace, nibbleRoundWeight]
      rw [nibbleWeight_toNibbleSpace q_seq r]
      have rhs_eq : (∏ c : Fin (r + 1) × ι, nibbleBernoulliVal (q_seq c.1.val) (ω c)) =
          (∏ c : Fin r × ι, nibbleBernoulliVal (q_seq c.1.val) (ω (c.1.castSucc, c.2))) *
            ∏ i : ι, nibbleBernoulliVal (q_seq r) (ω (Fin.last r, i)) := by
        rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        congr 1
        exact (Fintype.prod_prod_type (fun c : Fin r × ι ↦
          nibbleBernoulliVal (q_seq c.1.val) (ω (c.1.castSucc, c.2)))).symm
      exact rhs_eq.symm

/-- Clamps a real number `p` into `[0, 1]` via `min 1 (max 0 p)`. -/
def nibbleClampProb (p : ℝ) : ℝ := min 1 (max 0 p)

/-- Clamped Bernoulli coin probability mass function on `Bool` assigning probability
`min 1 (max 0 p)` to `true` and `1 - min 1 (max 0 p)` to `false`. -/
noncomputable def rodlNibbleCoinPMF (p : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦
      if b then ENNReal.ofReal (nibbleClampProb p) else ENNReal.ofReal (1 - nibbleClampProb p))
    (by
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      have h0 : 0 ≤ nibbleClampProb p := le_min zero_le_one (le_max_left 0 p)
      have h1 : nibbleClampProb p ≤ 1 := min_le_left 1 _
      rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- Mass assigned to `true` by `rodlNibbleCoinPMF p`. -/
@[simp]
theorem rodlNibbleCoinPMF_apply_true (p : ℝ) :
    rodlNibbleCoinPMF p true = ENNReal.ofReal (min 1 (max 0 p)) := by
  simp [rodlNibbleCoinPMF, nibbleClampProb]

/-- Mass assigned to `false` by `rodlNibbleCoinPMF p`. -/
@[simp]
theorem rodlNibbleCoinPMF_apply_false (p : ℝ) :
    rodlNibbleCoinPMF p false = ENNReal.ofReal (1 - min 1 (max 0 p)) := by
  simp [rodlNibbleCoinPMF, nibbleClampProb]

private lemma rodlNibbleCoinPMF_real_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    ((rodlNibbleCoinPMF p).toMeasure).real ({b} : Set Bool) = nibbleBernoulliVal p b := by
  have hclamp : min 1 (max 0 p) = p := by rw [max_eq_right hp0, min_eq_right hp1]
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases b
  · simp [rodlNibbleCoinPMF_apply_false, nibbleBernoulliVal, hclamp,
      ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]
  · simp [rodlNibbleCoinPMF_apply_true, nibbleBernoulliVal, hclamp, ENNReal.toReal_ofReal hp0]

/-- Product Bernoulli probability measure on `Fin T × ↥H.edges → Bool` in which round-`r`
hyperedge coins are independently `true` with probability `q_seq r.1`. -/
noncomputable def rodlNibbleMeasure {t : ℕ} {V : Type*} (H : UniformHypergraph t V) (T : ℕ)
    (q_seq : ℕ → ℝ) : Measure (Fin T × ↥H.edges → Bool) :=
  Measure.pi fun c : Fin T × ↥H.edges ↦ (rodlNibbleCoinPMF (q_seq c.1.val)).toMeasure

/-- Definitional unfolding of `rodlNibbleMeasure`. -/
lemma rodlNibbleMeasure_def {t : ℕ} {V : Type*} (H : UniformHypergraph t V) (T : ℕ)
    (q_seq : ℕ → ℝ) :
    rodlNibbleMeasure H T q_seq =
      Measure.pi fun c : Fin T × ↥H.edges ↦ (rodlNibbleCoinPMF (q_seq c.1.val)).toMeasure := by
  rfl

/-- `rodlNibbleMeasure H T q_seq` is a probability measure. -/
instance instIsProbabilityMeasureRodlNibbleMeasure {t : ℕ} {V : Type*}
    (H : UniformHypergraph t V) (T : ℕ) (q_seq : ℕ → ℝ) :
    IsProbabilityMeasure (rodlNibbleMeasure H T q_seq) := by
  rw [rodlNibbleMeasure_def]
  infer_instance

/-- Finite-sum decomposition of `P.real S` over singleton atoms on a finite probability space. -/
theorem measureReal_fintype_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Set Ω) :
    P.real S = ∑ ω : Ω, P.real ({ω} : Set Ω) * nibbleInd (ω ∈ S) := by
  classical
  have hS : S = ⋃ ω ∈ Finset.univ.filter (· ∈ S), ({ω} : Set Ω) := by
    ext ω
    simp
  have hdisj : ((Finset.univ.filter (· ∈ S) : Finset Ω) : Set Ω).PairwiseDisjoint
      (fun ω : Ω ↦ ({ω} : Set Ω)) :=
    fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne
  conv_lhs => rw [hS]
  rw [measureReal_biUnion_finset hdisj (fun ω _ ↦ measurableSet_singleton ω)
    (fun ω _ ↦ measure_ne_top P _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs with hω
  · rw [nibbleInd_pos hω, mul_one]
  · rw [nibbleInd_neg hω, mul_zero]

/-- Bridge expressing `(rodlNibbleMeasure H T q_seq).real S` via `nibbleExpect q_seq T`. -/
theorem rodlNibbleMeasure_real_eq_nibbleExpect {t : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph t V) (T : ℕ) {q_seq : ℕ → ℝ}
    (hq0 : ∀ r, 0 ≤ q_seq r) (hq1 : ∀ r, q_seq r ≤ 1)
    (S : Set (Fin T × ↥H.edges → Bool)) :
    (rodlNibbleMeasure H T q_seq).real S =
      nibbleExpect q_seq T (fun w ↦ nibbleInd (ofNibbleSpace T w ∈ S)) := by
  rw [measureReal_fintype_eq_sum, nibbleExpect_eq_sum_nibbleWeight]
  rw [← (nibbleSpaceEquiv T ↥H.edges).sum_comp]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hinv : ofNibbleSpace T (nibbleSpaceEquiv T ↥H.edges ω) = ω :=
    (nibbleSpaceEquiv T ↥H.edges).left_inv ω
  rw [hinv]
  congr 1
  have hsing : ({ω} : Set (Fin T × ↥H.edges → Bool)) =
      {ω' | ∀ c ∈ (Finset.univ : Finset (Fin T × ↥H.edges)), ω' c ∈ ({ω c} : Set Bool)} := by
    ext ω'
    simp [funext_iff]
  rw [rodlNibbleMeasure_def, hsing,
    measureReal_pi_biInter_eval _ _ _ (fun c _ ↦ measurableSet_singleton (ω c))]
  have hprod : (∏ c : Fin T × ↥H.edges,
      ((rodlNibbleCoinPMF (q_seq c.1.val)).toMeasure).real ({ω c} : Set Bool)) =
      ∏ c : Fin T × ↥H.edges, nibbleBernoulliVal (q_seq c.1.val) (ω c) :=
    Finset.prod_congr rfl fun c _ ↦
      rodlNibbleCoinPMF_real_singleton (hq0 c.1.val) (hq1 c.1.val) (ω c)
  rw [hprod]
  exact (nibbleWeight_toNibbleSpace q_seq T ω).symm

end BernoulliProduct

/-! ### 3. Edge-Indexed Rödl Nibble Process, Matching Invariants, and Ball Locality -/

section NibbleProcess

variable {t : ℕ} {V : Type*} [DecidableEq V]

/-- Active hyperedges of `H` contained in the active vertex set `X`. -/
@[expose]
def nibbleActEdges (H : UniformHypergraph t V) (X : Finset V) : Finset (Finset V) :=
  H.edges.filter (· ⊆ X)

/-- Definitional unfolding of `nibbleActEdges`. -/
lemma nibbleActEdges_def (H : UniformHypergraph t V) (X : Finset V) :
    nibbleActEdges H X = H.edges.filter (· ⊆ X) := rfl

/-- Active hyperedges of `H` contained in `X` and incident to `x`. -/
@[expose]
def nibbleIncAct (H : UniformHypergraph t V) (X : Finset V) (x : V) : Finset (Finset V) :=
  (nibbleActEdges H X).filter (x ∈ ·)

/-- Definitional unfolding of `nibbleIncAct`. -/
lemma nibbleIncAct_def (H : UniformHypergraph t V) (X : Finset V) (x : V) :
    nibbleIncAct H X x = (nibbleActEdges H X).filter (x ∈ ·) := rfl

/-- Active hyperedges in `X` intersecting `e.erase x` (blockers of `e` at `x`). -/
@[expose]
def nibbleBlockerSet (H : UniformHypergraph t V) (X : Finset V) (x : V) (e : Finset V) :
    Finset (Finset V) :=
  (nibbleActEdges H X).filter fun f ↦ ¬ Disjoint (e.erase x) f

/-- Definitional unfolding of `nibbleBlockerSet`. -/
lemma nibbleBlockerSet_def (H : UniformHypergraph t V) (X : Finset V) (x : V) (e : Finset V) :
    nibbleBlockerSet H X x e = (nibbleActEdges H X).filter fun f ↦ ¬ Disjoint (e.erase x) f :=
  rfl

/-- Active hyperedges in `X` intersecting `e`. -/
@[expose]
def nibbleEdgeNbrAct (H : UniformHypergraph t V) (X : Finset V) (e : Finset V) :
    Finset (Finset V) :=
  (nibbleActEdges H X).filter fun f ↦ ¬ Disjoint e f

/-- Definitional unfolding of `nibbleEdgeNbrAct`. -/
lemma nibbleEdgeNbrAct_def (H : UniformHypergraph t V) (X : Finset V) (e : Finset V) :
    nibbleEdgeNbrAct H X e = (nibbleActEdges H X).filter fun f ↦ ¬ Disjoint e f := rfl

/-- Extension of `σ : ↥H.edges → Bool` to arbitrary vertex sets (`false` outside `H.edges`). -/
@[expose]
def nibbleCoinAt (H : UniformHypergraph t V) (σ : ↥H.edges → Bool) (e : Finset V) : Bool :=
  if he : e ∈ H.edges then σ ⟨e, he⟩ else false

/-- Surviving incident edge count at `x` after sampling `σ` on `X` (when `x` survives). -/
@[expose]
noncomputable def nibbleSurvDeg (H : UniformHypergraph t V) (X : Finset V) (x : V)
    (σ : ↥H.edges → Bool) : ℝ :=
  ∑ e ∈ nibbleIncAct H X x, nibbleInd (∀ f ∈ nibbleBlockerSet H X x e, nibbleCoinAt H σ f = false)

/-- Definitional unfolding of `nibbleSurvDeg`. -/
lemma nibbleSurvDeg_def (H : UniformHypergraph t V) (X : Finset V) (x : V)
    (σ : ↥H.edges → Bool) :
    nibbleSurvDeg H X x σ = ∑ e ∈ nibbleIncAct H X x,
      nibbleInd (∀ f ∈ nibbleBlockerSet H X x e, nibbleCoinAt H σ f = false) := rfl

/-- Conditional expected value of `nibbleSurvDeg H X x` under coin probability `q`. -/
@[expose]
def nibbleSurvMean (H : UniformHypergraph t V) (X : Finset V) (x : V) (q : ℝ) : ℝ :=
  ∑ e ∈ nibbleIncAct H X x, (1 - q) ^ #(nibbleBlockerSet H X x e)

/-- Definitional unfolding of `nibbleSurvMean`. -/
lemma nibbleSurvMean_def (H : UniformHypergraph t V) (X : Finset V) (x : V) (q : ℝ) :
    nibbleSurvMean H X x q = ∑ e ∈ nibbleIncAct H X x, (1 - q) ^ #(nibbleBlockerSet H X x e) :=
  rfl

/-- Predicate asserting that for `v ∈ X`, active degree lies within `ε_cur * D_cur` of `D_cur`. -/
@[expose]
def nibbleDegGood (H : UniformHypergraph t V) (X : Finset V) (D_cur ε_cur : ℝ) (v : V) : Prop :=
  v ∈ X → |(#(nibbleIncAct H X v) : ℝ) - D_cur| ≤ ε_cur * D_cur

/-- Definitional characterization of `nibbleDegGood`. -/
lemma nibbleDegGood_iff (H : UniformHypergraph t V) (X : Finset V) (D_cur ε_cur : ℝ) (v : V) :
    nibbleDegGood H X D_cur ε_cur v ↔
      (v ∈ X → |(#(nibbleIncAct H X v) : ℝ) - D_cur| ≤ ε_cur * D_cur) := Iff.rfl

/-- Active hyperedges in `X` whose round coin evaluates to `true`. -/
@[expose]
def nibbleSampledEdges (H : UniformHypergraph t V) (X : Finset V) (σ : ↥H.edges → Bool) :
    Finset (Finset V) :=
  (nibbleActEdges H X).filter fun e ↦ nibbleCoinAt H σ e = true

/-- Definitional unfolding of `nibbleSampledEdges`. -/
lemma nibbleSampledEdges_def (H : UniformHypergraph t V) (X : Finset V) (σ : ↥H.edges → Bool) :
    nibbleSampledEdges H X σ =
      (nibbleActEdges H X).filter fun e ↦ nibbleCoinAt H σ e = true := rfl

/-- Isolated sampled hyperedges in `X` (forming the single-round nibble matching). -/
@[expose]
def nibbleRoundMatching (H : UniformHypergraph t V) (X : Finset V) (σ : ↥H.edges → Bool) :
    Finset (Finset V) :=
  (nibbleSampledEdges H X σ).filter fun e ↦
    ∀ f ∈ nibbleSampledEdges H X σ, f ≠ e → Disjoint e f

/-- Definitional unfolding of `nibbleRoundMatching`. -/
lemma nibbleRoundMatching_def (H : UniformHypergraph t V) (X : Finset V) (σ : ↥H.edges → Bool) :
    nibbleRoundMatching H X σ = (nibbleSampledEdges H X σ).filter fun e ↦
      ∀ f ∈ nibbleSampledEdges H X σ, f ≠ e → Disjoint e f := rfl

/-- Vertices of `X` untouched by all sampled active hyperedges in `nibbleSampledEdges H X σ`. -/
@[expose]
def nibbleNextVerts (H : UniformHypergraph t V) (X : Finset V) (σ : ↥H.edges → Bool) :
    Finset V :=
  X.filter fun v ↦ ∀ e ∈ nibbleSampledEdges H X σ, v ∉ e

/-- Definitional unfolding of `nibbleNextVerts`. -/
lemma nibbleNextVerts_def (H : UniformHypergraph t V) (X : Finset V) (σ : ↥H.edges → Bool) :
    nibbleNextVerts H X σ = X.filter fun v ↦ ∀ e ∈ nibbleSampledEdges H X σ, v ∉ e := rfl

/-- `nibbleNextVerts H X σ` is a subset of `X`. -/
theorem nibbleNextVerts_subset (H : UniformHypergraph t V) (X : Finset V) (σ : ↥H.edges → Bool) :
    nibbleNextVerts H X σ ⊆ X :=
  Finset.filter_subset _ _

/-- `nibbleActEdges H X` is a subset of `H.edges`. -/
theorem nibbleActEdges_subset_edges (H : UniformHypergraph t V) (X : Finset V) :
    nibbleActEdges H X ⊆ H.edges :=
  Finset.filter_subset _ _

/-- `nibbleBlockerSet H X x e` is a subset of `H.edges`. -/
theorem nibbleBlockerSet_subset_edges (H : UniformHypergraph t V) (X : Finset V) (x : V)
    (e : Finset V) : nibbleBlockerSet H X x e ⊆ H.edges :=
  (Finset.filter_subset _ _).trans (nibbleActEdges_subset_edges H X)

/-- `nibbleEdgeNbrAct H X e` is a subset of `H.edges`. -/
theorem nibbleEdgeNbrAct_subset_edges (H : UniformHypergraph t V) (X : Finset V) (e : Finset V) :
    nibbleEdgeNbrAct H X e ⊆ H.edges :=
  (Finset.filter_subset _ _).trans (nibbleActEdges_subset_edges H X)

private lemma nibbleRoundMatching_subset_edges (H : UniformHypergraph t V) (X : Finset V)
    (σ : ↥H.edges → Bool) : nibbleRoundMatching H X σ ⊆ H.edges :=
  ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans
    (nibbleActEdges_subset_edges H X)

/-- Every hyperedge in `nibbleRoundMatching H X σ` is contained in `X`. -/
theorem nibbleRoundMatching_subset_X {H : UniformHypergraph t V} {X : Finset V}
    {σ : ↥H.edges → Bool} {e : Finset V} (he : e ∈ nibbleRoundMatching H X σ) : e ⊆ X :=
  (Finset.mem_filter.mp (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) he)).2

/-- Probability under `roundExpect q` that `nibbleCoinAt H σ` is `false` on `A ⊆ H.edges`. -/
theorem roundExpect_nibbleCoinAt_all_false (H : UniformHypergraph t V) (q : ℝ)
    {A : Finset (Finset V)} (hA : A ⊆ H.edges) :
    roundExpect q (fun σ : ↥H.edges → Bool ↦ nibbleInd (∀ f ∈ A, nibbleCoinAt H σ f = false)) =
      (1 - q) ^ #A := by
  let A_sub : Finset ↥H.edges := H.edges.attach.filter (fun p ↦ p.val ∈ A)
  have hiff : ∀ σ : ↥H.edges → Bool,
      nibbleInd (∀ f ∈ A, nibbleCoinAt H σ f = false) =
        nibbleInd (∀ p ∈ A_sub, σ p = false) :=
    fun σ ↦ congrArg nibbleInd <| propext <| by
      constructor
      · intro h ⟨f, hfH⟩ hp
        have hfA : f ∈ A := (Finset.mem_filter.mp hp).2
        simpa [nibbleCoinAt, hfH] using h f hfA
      · intro h f hfA
        have hfH : f ∈ H.edges := hA hfA
        have hp : (⟨f, hfH⟩ : ↥H.edges) ∈ A_sub :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfA⟩
        simpa [nibbleCoinAt, hfH] using h ⟨f, hfH⟩ hp
  have hcard : #A_sub = #A := by
    refine Finset.card_bij (fun p _ ↦ p.val)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun f hfA ↦ ⟨⟨f, hA hfA⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfA⟩, rfl⟩)
  simp_rw [hiff]
  rw [roundExpect_all_false q A_sub, hcard]

/-- Probability under `roundExpect q` that `e ∈ A` is `true` and `A.erase e` is `false`. -/
theorem roundExpect_nibbleCoinAt_single_true (H : UniformHypergraph t V) (q : ℝ)
    {A : Finset (Finset V)} (hA : A ⊆ H.edges) {e : Finset V} (heA : e ∈ A) :
    roundExpect q (fun σ : ↥H.edges → Bool ↦
      nibbleInd (nibbleCoinAt H σ e = true ∧ ∀ f ∈ A.erase e, nibbleCoinAt H σ f = false)) =
      q * (1 - q) ^ #(A.erase e) := by
  let A_sub : Finset ↥H.edges := H.edges.attach.filter (fun p ↦ p.val ∈ A)
  let p₀ : ↥H.edges := ⟨e, hA heA⟩
  have hp₀ : p₀ ∈ A_sub := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heA⟩
  have hiff : ∀ σ : ↥H.edges → Bool,
      nibbleInd (nibbleCoinAt H σ e = true ∧ ∀ f ∈ A.erase e, nibbleCoinAt H σ f = false) =
        nibbleInd (σ p₀ = true ∧ ∀ p ∈ A_sub.erase p₀, σ p = false) :=
    fun σ ↦ congrArg nibbleInd <| propext <| by
      constructor
      · rintro ⟨ht, hf⟩
        refine ⟨by simpa [nibbleCoinAt, hA heA, p₀] using ht, fun ⟨f, hfH⟩ hp ↦ ?_⟩
        rcases Finset.mem_erase.mp hp with ⟨hne, hpA⟩
        have hfne : f ≠ e := fun hEq ↦ hne (Subtype.ext hEq)
        have hf_er : f ∈ A.erase e := Finset.mem_erase.mpr ⟨hfne, (Finset.mem_filter.mp hpA).2⟩
        simpa [nibbleCoinAt, hfH] using hf f hf_er
      · rintro ⟨ht, hf⟩
        refine ⟨by simpa [nibbleCoinAt, hA heA, p₀] using ht, fun f hf_er ↦ ?_⟩
        rcases Finset.mem_erase.mp hf_er with ⟨hfne, hfA⟩
        have hfH : f ∈ H.edges := hA hfA
        have hp : (⟨f, hfH⟩ : ↥H.edges) ∈ A_sub.erase p₀ :=
          Finset.mem_erase.mpr ⟨fun hEq ↦ hfne (congrArg Subtype.val hEq),
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfA⟩⟩
        simpa [nibbleCoinAt, hfH] using hf ⟨f, hfH⟩ hp
  have hcard : #(A_sub.erase p₀) = #(A.erase e) := by
    refine Finset.card_bij (fun p _ ↦ p.val)
      (fun p hp ↦ by
        rcases Finset.mem_erase.mp hp with ⟨hne, hpA⟩
        exact Finset.mem_erase.mpr ⟨fun hEq ↦ hne (Subtype.ext hEq),
          (Finset.mem_filter.mp hpA).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun f hf_er ↦ by
        rcases Finset.mem_erase.mp hf_er with ⟨hfne, hfA⟩
        exact ⟨⟨f, hA hfA⟩, Finset.mem_erase.mpr ⟨fun hEq ↦ hfne (congrArg Subtype.val hEq),
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfA⟩⟩, rfl⟩)
  simp_rw [hiff]
  rw [roundExpect_single_true_rest_false q hp₀, hcard]

/-- Active vertex set after `r` nibble rounds on `NibbleSpace ↥H.edges r`. -/
@[expose]
def nibbleActiveVerts [Fintype V] (H : UniformHypergraph t V) :
    (r : ℕ) → NibbleSpace ↥H.edges r → Finset V
  | 0, _ => Finset.univ
  | r + 1, (ω, σ) => nibbleNextVerts H (nibbleActiveVerts H r ω) σ

/-- Initial active vertex set `nibbleActiveVerts H 0 ω = Finset.univ`. -/
@[simp]
lemma nibbleActiveVerts_zero [Fintype V] (H : UniformHypergraph t V) (ω : NibbleSpace ↥H.edges 0) :
    nibbleActiveVerts H 0 ω = Finset.univ := rfl

/-- Step recurrence for `nibbleActiveVerts H (r + 1) (ω, σ)`. -/
lemma nibbleActiveVerts_succ [Fintype V] (H : UniformHypergraph t V) (r : ℕ)
    (ω : NibbleSpace ↥H.edges r) (σ : ↥H.edges → Bool) :
    nibbleActiveVerts H (r + 1) (ω, σ) = nibbleNextVerts H (nibbleActiveVerts H r ω) σ := rfl

/-- Accumulated matching after `r` nibble rounds on `NibbleSpace ↥H.edges r`. -/
@[expose]
def nibbleAccMatching [Fintype V] (H : UniformHypergraph t V) :
    (r : ℕ) → NibbleSpace ↥H.edges r → Finset (Finset V)
  | 0, _ => ∅
  | r + 1, (ω, σ) => nibbleAccMatching H r ω ∪ nibbleRoundMatching H (nibbleActiveVerts H r ω) σ

/-- Initial accumulated matching `nibbleAccMatching H 0 ω = ∅`. -/
@[simp]
lemma nibbleAccMatching_zero [Fintype V] (H : UniformHypergraph t V) (ω : NibbleSpace ↥H.edges 0) :
    nibbleAccMatching H 0 ω = ∅ := rfl

/-- Step recurrence for `nibbleAccMatching H (r + 1) (ω, σ)`. -/
lemma nibbleAccMatching_succ [Fintype V] (H : UniformHypergraph t V) (r : ℕ)
    (ω : NibbleSpace ↥H.edges r) (σ : ↥H.edges → Bool) :
    nibbleAccMatching H (r + 1) (ω, σ) =
      nibbleAccMatching H r ω ∪ nibbleRoundMatching H (nibbleActiveVerts H r ω) σ := rfl

/-- Multi-round Rödl nibble matching extracted from `ω : Fin T × ↥H.edges → Bool`. -/
@[expose]
def rodlNibbleMatching [Fintype V] (H : UniformHypergraph t V) (T : ℕ)
    (ω : Fin T × ↥H.edges → Bool) : Finset (Finset V) :=
  nibbleAccMatching H T (toNibbleSpace T ω)

/-- Definitional unfolding of `rodlNibbleMatching`. -/
lemma rodlNibbleMatching_def [Fintype V] (H : UniformHypergraph t V) (T : ℕ)
    (ω : Fin T × ↥H.edges → Bool) :
    rodlNibbleMatching H T ω = nibbleAccMatching H T (toNibbleSpace T ω) := rfl

/-- At `T = 0` rounds, `rodlNibbleMatching` is empty. -/
@[simp]
theorem rodlNibbleMatching_zero [Fintype V] (H : UniformHypergraph t V)
    (ω : Fin 0 × ↥H.edges → Bool) :
    rodlNibbleMatching H 0 ω = ∅ :=
  rfl

private lemma nibbleAccMatching_empty [Fintype V] :
    ∀ (r : ℕ) (w : NibbleSpace ↥(empty t V).edges r), nibbleAccMatching (empty t V) r w = ∅
  | 0, _ => rfl
  | r + 1, (w, σ) => by
      dsimp only [nibbleAccMatching]
      rw [nibbleAccMatching_empty r w, Finset.empty_union, Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hmem := nibbleRoundMatching_subset_edges (empty t V) _ σ he
      rw [edges_empty] at hmem
      exact Finset.notMem_empty e hmem

/-- On `empty t V`, `rodlNibbleMatching` is empty for every `T : ℕ`. -/
@[simp]
theorem rodlNibbleMatching_empty [Fintype V] (T : ℕ)
    (ω : Fin T × ↥(empty t V).edges → Bool) :
    rodlNibbleMatching (empty t V) T ω = ∅ := by
  exact nibbleAccMatching_empty T (toNibbleSpace T ω)

private lemma nibbleAccMatching_subset_edges [Fintype V] (H : UniformHypergraph t V) :
    ∀ (r : ℕ) (ω : NibbleSpace ↥H.edges r), nibbleAccMatching H r ω ⊆ H.edges
  | 0, _ => Finset.empty_subset _
  | r + 1, (ω, σ) => Finset.union_subset (nibbleAccMatching_subset_edges H r ω)
      (nibbleRoundMatching_subset_edges H (nibbleActiveVerts H r ω) σ)

/-- Every hyperedge in `rodlNibbleMatching H T ω` belongs to `H.edges`. -/
theorem rodlNibbleMatching_subset_edges [Fintype V] (H : UniformHypergraph t V) (T : ℕ)
    (ω : Fin T × ↥H.edges → Bool) :
    rodlNibbleMatching H T ω ⊆ H.edges := by
  exact nibbleAccMatching_subset_edges H T (toNibbleSpace T ω)

/-- Vertices covered by `nibbleAccMatching H r ω` are disjoint from `nibbleActiveVerts H r ω`. -/
theorem disjoint_nibbleAccMatching_nibbleActiveVerts [Fintype V] (H : UniformHypergraph t V) :
    ∀ (r : ℕ) (ω : NibbleSpace ↥H.edges r),
      Disjoint ((nibbleAccMatching H r ω).biUnion id) (nibbleActiveVerts H r ω)
  | 0, _ => by simp [nibbleAccMatching]
  | r + 1, (ω, σ) => by
      change Disjoint
        ((nibbleAccMatching H r ω ∪
          nibbleRoundMatching H (nibbleActiveVerts H r ω) σ).biUnion id)
        (nibbleNextVerts H (nibbleActiveVerts H r ω) σ)
      rw [Finset.union_biUnion, Finset.disjoint_union_left]
      refine ⟨Disjoint.mono_right (nibbleNextVerts_subset H _ σ)
        (disjoint_nibbleAccMatching_nibbleActiveVerts H r ω),
        Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
      rcases Finset.mem_biUnion.mp hv₁ with ⟨e, he, hve⟩
      simp only [nibbleNextVerts, Finset.mem_filter] at hv₂
      simp only [nibbleRoundMatching, Finset.mem_filter] at he
      exact hv₂.2 e he.1 hve

private lemma pairwiseDisjoint_nibbleAccMatching [Fintype V] (H : UniformHypergraph t V) :
    ∀ (r : ℕ) (ω : NibbleSpace ↥H.edges r),
      (nibbleAccMatching H r ω : Set (Finset V)).PairwiseDisjoint id
  | 0, _ => by simp [nibbleAccMatching]
  | r + 1, (ω, σ) => by
      intro e₁ he₁ e₂ he₂ hne
      have hdisj_prev := disjoint_nibbleAccMatching_nibbleActiveVerts H r ω
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h1 | h1 <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h2 | h2
      · exact pairwiseDisjoint_nibbleAccMatching H r ω h1 h2 hne
      · exact Disjoint.mono (fun _ hv ↦ Finset.mem_biUnion.mpr ⟨e₁, h1, hv⟩)
          (nibbleRoundMatching_subset_X h2) hdisj_prev
      · exact (Disjoint.mono (fun _ hv ↦ Finset.mem_biUnion.mpr ⟨e₂, h2, hv⟩)
          (nibbleRoundMatching_subset_X h1) hdisj_prev).symm
      · simp only [nibbleRoundMatching, Finset.mem_filter] at h1 h2
        exact h1.2 e₂ h2.1 hne.symm

/-- Every `rodlNibbleMatching H T ω` is a matching in `H` (its hyperedges are pairwise disjoint). -/
theorem pairwiseDisjoint_rodlNibbleMatching [Fintype V] (H : UniformHypergraph t V) (T : ℕ)
    (ω : Fin T × ↥H.edges → Bool) :
    (rodlNibbleMatching H T ω : Set (Finset V)).PairwiseDisjoint id := by
  exact pairwiseDisjoint_nibbleAccMatching H T (toNibbleSpace T ω)

private lemma subset_iterate_vertBall (H : UniformHypergraph t V) :
    ∀ (k : ℕ) (U : Finset V), U ⊆ (vertBall H)^[k] U
  | 0, _ => Finset.Subset.rfl
  | k + 1, U => (subset_vertBall H U).trans (subset_iterate_vertBall H k (vertBall H U))

private lemma vertBall_mono (H : UniformHypergraph t V) {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    vertBall H U₁ ⊆ vertBall H U₂ :=
  Finset.union_subset_union h (edgeVerts_mono (setIncEdges_mono h))

private lemma iterate_vertBall_mono (H : UniformHypergraph t V) :
    ∀ (k : ℕ) {U₁ U₂ : Finset V}, U₁ ⊆ U₂ → (vertBall H)^[k] U₁ ⊆ (vertBall H)^[k] U₂
  | 0, _, _, h => h
  | k + 1, _, _, h => iterate_vertBall_mono H k (vertBall_mono H h)

private lemma iterate_vertBall_mono_step (H : UniformHypergraph t V) {a b : ℕ} (hab : a ≤ b)
    (U : Finset V) : (vertBall H)^[a] U ⊆ (vertBall H)^[b] U := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Function.iterate_add_apply]
  exact iterate_vertBall_mono H a (subset_iterate_vertBall H d U)

private lemma nibbleActiveVerts_mem_congr [Fintype V] (H : UniformHypergraph t V) :
    ∀ (r : ℕ) {ω₁ ω₂ : Fin r × ↥H.edges → Bool} (U : Finset V),
      (∀ (s : Fin r) (f : ↥H.edges), ¬ Disjoint f.val ((vertBall H)^[r] U) →
        ω₁ (s, f) = ω₂ (s, f)) →
      ∀ x ∈ U, (x ∈ nibbleActiveVerts H r (toNibbleSpace r ω₁) ↔
        x ∈ nibbleActiveVerts H r (toNibbleSpace r ω₂))
  | 0, _, _, _, _, _, _ => Iff.rfl
  | r + 1, ω₁, ω₂, U, hEq, x, hxU => by
      dsimp only [nibbleActiveVerts, toNibbleSpace]
      let ω₁' : Fin r × ↥H.edges → Bool := fun p ↦ ω₁ (p.1.castSucc, p.2)
      let ω₂' : Fin r × ↥H.edges → Bool := fun p ↦ ω₂ (p.1.castSucc, p.2)
      let X₁ := nibbleActiveVerts H r (toNibbleSpace r ω₁')
      let X₂ := nibbleActiveVerts H r (toNibbleSpace r ω₂')
      have hU_sub : (vertBall H)^[r] U ⊆ (vertBall H)^[r + 1] U :=
        iterate_vertBall_mono_step H (Nat.le_succ r) U
      have ih_U : ∀ y ∈ U, (y ∈ X₁ ↔ y ∈ X₂) :=
        nibbleActiveVerts_mem_congr H r U (fun s f hnd ↦
          hEq s.castSucc f (fun hd ↦ hnd (Disjoint.mono_right hU_sub hd)))
      have ih_B : ∀ y ∈ vertBall H U, (y ∈ X₁ ↔ y ∈ X₂) :=
        nibbleActiveVerts_mem_congr H r (vertBall H U) (fun s f hnd ↦ hEq s.castSucc f hnd)
      have hiff_samp : ∀ f : Finset V, x ∈ f →
          (f ∈ nibbleSampledEdges H X₁ (fun g ↦ ω₁ (Fin.last r, g)) ↔
            f ∈ nibbleSampledEdges H X₂ (fun g ↦ ω₂ (Fin.last r, g))) := fun f hxf ↦ by
        simp only [nibbleSampledEdges, nibbleActEdges, Finset.mem_filter]
        by_cases hfH : f ∈ H.edges
        · have hfB : f ⊆ vertBall H U :=
            subset_vertBall_of_not_disjoint hfH (Finset.not_disjoint_iff.mpr ⟨x, hxU, hxf⟩)
          have hX_eq : f ⊆ X₁ ↔ f ⊆ X₂ :=
            ⟨fun h y hy ↦ (ih_B y (hfB hy)).mp (h hy),
              fun h y hy ↦ (ih_B y (hfB hy)).mpr (h hy)⟩
          have hnd_ball : ¬ Disjoint f ((vertBall H)^[r + 1] U) :=
            Finset.not_disjoint_iff.mpr
              ⟨x, hxf, subset_iterate_vertBall H (r + 1) U hxU⟩
          have hcoin : nibbleCoinAt H (fun g ↦ ω₁ (Fin.last r, g)) f =
              nibbleCoinAt H (fun g ↦ ω₂ (Fin.last r, g)) f := by
            simp only [nibbleCoinAt, hfH, ↓reduceDIte]
            exact hEq (Fin.last r) ⟨f, hfH⟩ hnd_ball
          rw [hX_eq, hcoin]
        · simp [hfH]
      simp only [nibbleNextVerts, Finset.mem_filter]
      refine and_congr (ih_U x hxU) ⟨fun h f hf₂ hxf ↦ h f ((hiff_samp f hxf).mpr hf₂) hxf,
        fun h f hf₁ hxf ↦ h f ((hiff_samp f hxf).mp hf₁) hxf⟩

private lemma nibbleAccMatching_mem_congr [Fintype V] (H : UniformHypergraph t V) {e : Finset V}
    (he : e ∈ H.edges) (hne : e.Nonempty) :
    ∀ (r : ℕ) {ω₁ ω₂ : Fin r × ↥H.edges → Bool},
      (∀ (s : Fin r) (f : ↥H.edges), ¬ Disjoint f.val ((vertBall H)^[r + 1] e) →
        ω₁ (s, f) = ω₂ (s, f)) →
      (e ∈ nibbleAccMatching H r (toNibbleSpace r ω₁) ↔
        e ∈ nibbleAccMatching H r (toNibbleSpace r ω₂))
  | 0, _, _, _ => Iff.rfl
  | r + 1, ω₁, ω₂, hEq => by
      dsimp only [nibbleAccMatching, toNibbleSpace]
      let ω₁' : Fin r × ↥H.edges → Bool := fun p ↦ ω₁ (p.1.castSucc, p.2)
      let ω₂' : Fin r × ↥H.edges → Bool := fun p ↦ ω₂ (p.1.castSucc, p.2)
      have hsub_prev : (vertBall H)^[r + 1] e ⊆ (vertBall H)^[r + 2] e :=
        iterate_vertBall_mono_step H (Nat.le_succ (r + 1)) e
      have ih := nibbleAccMatching_mem_congr H he hne r (ω₁ := ω₁') (ω₂ := ω₂') fun s f hnd ↦
        hEq s.castSucc f (fun hd ↦ hnd (Disjoint.mono_right hsub_prev hd))
      let X₁ := nibbleActiveVerts H r (toNibbleSpace r ω₁')
      let X₂ := nibbleActiveVerts H r (toNibbleSpace r ω₂')
      have hsub_B : (vertBall H)^[r] (vertBall H e) ⊆ (vertBall H)^[r + 2] e := by
        change (vertBall H)^[r + 1] e ⊆ (vertBall H)^[r + 2] e
        exact hsub_prev
      have hX_ball : ∀ y ∈ vertBall H e, (y ∈ X₁ ↔ y ∈ X₂) :=
        nibbleActiveVerts_mem_congr H r (vertBall H e) fun s f hnd ↦
          hEq s.castSucc f (fun hd ↦ hnd (Disjoint.mono_right hsub_B hd))
      have hsamp_nbr : ∀ f : Finset V, ¬ Disjoint e f →
          (f ∈ nibbleSampledEdges H X₁ (fun g ↦ ω₁ (Fin.last r, g)) ↔
            f ∈ nibbleSampledEdges H X₂ (fun g ↦ ω₂ (Fin.last r, g))) := fun f hnd ↦ by
        simp only [nibbleSampledEdges, nibbleActEdges, Finset.mem_filter]
        by_cases hfH : f ∈ H.edges
        · have hfB : f ⊆ vertBall H e := subset_vertBall_of_not_disjoint hfH hnd
          have hX_eq : f ⊆ X₁ ↔ f ⊆ X₂ :=
            ⟨fun h y hy ↦ (hX_ball y (hfB hy)).mp (h hy),
              fun h y hy ↦ (hX_ball y (hfB hy)).mpr (h hy)⟩
          have hnd_ball : ¬ Disjoint f ((vertBall H)^[r + 2] e) := by
            obtain ⟨x, hxe, hxf⟩ := Finset.not_disjoint_iff.mp hnd
            exact Finset.not_disjoint_iff.mpr
              ⟨x, hxf, subset_iterate_vertBall H (r + 2) e hxe⟩
          have hcoin : nibbleCoinAt H (fun g ↦ ω₁ (Fin.last r, g)) f =
              nibbleCoinAt H (fun g ↦ ω₂ (Fin.last r, g)) f := by
            simp only [nibbleCoinAt, hfH, ↓reduceDIte]
            exact hEq (Fin.last r) ⟨f, hfH⟩ hnd_ball
          rw [hX_eq, hcoin]
        · simp [hfH]
      have hnd_self : ¬ Disjoint e e := Finset.not_disjoint_iff.mpr
        ⟨hne.choose, hne.choose_spec, hne.choose_spec⟩
      have hround : e ∈ nibbleRoundMatching H X₁ (fun g ↦ ω₁ (Fin.last r, g)) ↔
          e ∈ nibbleRoundMatching H X₂ (fun g ↦ ω₂ (Fin.last r, g)) := by
        simp only [nibbleRoundMatching, Finset.mem_filter]
        refine and_congr (hsamp_nbr e hnd_self) ?_
        constructor
        · intro h f hf₂ hfe
          by_contra hnd_ef
          exact hnd_ef (h f ((hsamp_nbr f hnd_ef).mpr hf₂) hfe)
        · intro h f hf₁ hfe
          by_contra hnd_ef
          exact hnd_ef (h f ((hsamp_nbr f hnd_ef).mp hf₁) hfe)
      rw [Finset.mem_union, Finset.mem_union, ih, hround]

/-- **Vertex-ball locality of `rodlNibbleMatching`**: for `1 ≤ t`, `e ∈ H.edges`, and configurations
`ω₁, ω₂` agreeing on all coordinates `(r, f)` whose edge `f.1` intersects `(vertBall H)^[T + 1] e`,
`e ∈ rodlNibbleMatching H T ω₁ ↔ e ∈ rodlNibbleMatching H T ω₂`. -/
theorem rodlNibbleMatching_mem_congr_of_vertBall [Fintype V] {H : UniformHypergraph t V}
    (ht : 1 ≤ t) {T : ℕ} {e : Finset V} (he : e ∈ H.edges)
    {ω₁ ω₂ : Fin T × ↥H.edges → Bool}
    (hEq : ∀ (r : Fin T) (f : ↥H.edges), ¬ Disjoint f.val ((vertBall H)^[T + 1] e) →
      ω₁ (r, f) = ω₂ (r, f)) :
    e ∈ rodlNibbleMatching H T ω₁ ↔ e ∈ rodlNibbleMatching H T ω₂ := by
  exact nibbleAccMatching_mem_congr H he (Finset.card_pos.mp (by rw [H.edge_card e he]; omega)) T
    hEq

/-- Under `(1 ± δ) D` degree bounds with `δ ≤ 1`, every vertex has degree at most `2 * D`. -/
theorem degree_le_two_D {H : UniformHypergraph t V} {D δ : ℝ} (hD : 0 < D) (hδ1 : δ ≤ 1)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (v : V) : (H.degree v : ℝ) ≤ 2 * D :=
  (hdeg v).2.trans (by nlinarith)

/-- Union of incident hyperedges over `e ∈ H.edges` has cardinality at most `2 * t * D`. -/
theorem card_biUnion_incEdges_le {H : UniformHypergraph t V} {D δ : ℝ} (hD : 0 < D)
    (hδ1 : δ ≤ 1) (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    {e : Finset V} (he : e ∈ H.edges) : (#(e.biUnion H.incEdges) : ℝ) ≤ 2 * (t : ℝ) * D := by
  have hnat : #(e.biUnion H.incEdges) ≤ ∑ y ∈ e, H.degree y := by
    simpa only [← degree_def] using Finset.card_biUnion_le (s := e) (t := H.incEdges)
  have hle : (#(e.biUnion H.incEdges) : ℝ) ≤ ∑ y ∈ e, (H.degree y : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  exact (hle.trans (Finset.sum_le_sum fun y _ ↦ degree_le_two_D hD hδ1 hdeg y)).trans_eq
    (by simp [H.edge_card e he]; ring)

/-- `nibbleBlockerSet H X x e` equals the union of `nibbleIncAct H X y` over `y ∈ e.erase x`. -/
theorem nibbleBlockerSet_eq_biUnion_nibbleIncAct (H : UniformHypergraph t V) (X : Finset V)
    (x : V) (e : Finset V) :
    nibbleBlockerSet H X x e = (e.erase x).biUnion (nibbleIncAct H X) := by
  ext f
  simp only [nibbleBlockerSet, nibbleIncAct, Finset.mem_filter, Finset.mem_biUnion,
    Finset.not_disjoint_iff]
  exact ⟨fun ⟨hfX, y, hye, hyf⟩ ↦ ⟨y, hye, hfX, hyf⟩,
    fun ⟨y, hye, hfX, hyf⟩ ↦ ⟨hfX, y, hye, hyf⟩⟩

/-- `nibbleEdgeNbrAct H X e` equals the union of `nibbleIncAct H X y` over `y ∈ e`. -/
theorem nibbleEdgeNbrAct_eq_biUnion_nibbleIncAct (H : UniformHypergraph t V) (X : Finset V)
    (e : Finset V) : nibbleEdgeNbrAct H X e = e.biUnion (nibbleIncAct H X) := by
  ext f
  simp only [nibbleEdgeNbrAct, nibbleIncAct, Finset.mem_filter, Finset.mem_biUnion,
    Finset.not_disjoint_iff]
  exact ⟨fun ⟨hfX, y, hye, hyf⟩ ↦ ⟨y, hye, hfX, hyf⟩,
    fun ⟨y, hye, hfX, hyf⟩ ↦ ⟨hfX, y, hye, hyf⟩⟩

/-- When `x ∈ nibbleNextVerts H X σ`, active incident edges at `x` are unblocked active edges. -/
theorem nibbleIncAct_nibbleNextVerts_eq (H : UniformHypergraph t V) (X : Finset V)
    (σ : ↥H.edges → Bool) {x : V} (hx : x ∈ nibbleNextVerts H X σ) :
    nibbleIncAct H (nibbleNextVerts H X σ) x =
      (nibbleIncAct H X x).filter fun e ↦
        ∀ f ∈ nibbleBlockerSet H X x e, nibbleCoinAt H σ f = false := by
  ext e
  rw [Finset.mem_filter]
  simp only [nibbleIncAct, nibbleActEdges, nibbleBlockerSet, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨heH, heX'⟩, hxe⟩
    refine ⟨⟨⟨heH, heX'.trans (nibbleNextVerts_subset H X σ)⟩, hxe⟩, fun f ⟨hfX, hnd⟩ ↦ ?_⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hye, hyf⟩
    by_contra hsf
    have hy_nv := heX' (Finset.mem_of_mem_erase hye)
    simp only [nibbleNextVerts, Finset.mem_filter] at hy_nv
    exact hy_nv.2 f
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hfX, Bool.eq_true_of_not_eq_false hsf⟩) hyf
  · rintro ⟨⟨⟨heH, heX⟩, hxe⟩, hall⟩
    refine ⟨⟨heH, fun y hye ↦ ?_⟩, hxe⟩
    by_cases hyx : y = x
    · exact hyx ▸ hx
    · refine Finset.mem_filter.mpr ⟨heX hye, fun f hfS hyf ↦ ?_⟩
      have hnd := Finset.not_disjoint_iff.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hye⟩, hyf⟩
      simp only [nibbleSampledEdges, nibbleActEdges, Finset.mem_filter] at hfS
      have hfalse := hall f ⟨hfS.1, hnd⟩
      exact Bool.false_ne_true (hfalse.symm.trans hfS.2)

/-- Surviving active degree of `x ∈ nibbleNextVerts H X σ` equals `nibbleSurvDeg H X x σ`. -/
theorem card_nibbleIncAct_eq_nibbleSurvDeg (H : UniformHypergraph t V) (X : Finset V)
    (σ : ↥H.edges → Bool) {x : V} (hx : x ∈ nibbleNextVerts H X σ) :
    (#(nibbleIncAct H (nibbleNextVerts H X σ) x) : ℝ) = nibbleSurvDeg H X x σ := by
  rw [nibbleIncAct_nibbleNextVerts_eq H X σ hx, card_filter_eq_sum_nibbleInd]
  rfl

/-- Single-round expectation of `nibbleSurvDeg H X x` equals `nibbleSurvMean H X x q`. -/
theorem roundExpect_nibbleSurvDeg (H : UniformHypergraph t V) (X : Finset V) (x : V) (q : ℝ) :
    roundExpect q (fun σ ↦ nibbleSurvDeg H X x σ) = nibbleSurvMean H X x q := by
  dsimp only [nibbleSurvDeg, nibbleSurvMean]
  rw [roundExpect_sum]
  exact Finset.sum_congr rfl fun e _ ↦
    roundExpect_nibbleCoinAt_all_false H q (nibbleBlockerSet_subset_edges H X x e)

end NibbleProcess

end PaperLib.Combinatorics.Hypergraph
