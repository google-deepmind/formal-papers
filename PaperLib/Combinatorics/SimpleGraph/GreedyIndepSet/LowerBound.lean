module

public import PaperLib.Combinatorics.SimpleGraph.GreedyIndepSet.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.UniformOn

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Random-Order Greedy Independent Sets: Lower Bounds and Deletion Stability

Second-moment and Chebyshev/Cantelli concentration inequalities, existential independent-set lower
bounds, Censor-Hillel--Haramaty--Karnin vertex-deletion stability, induced-subgraph Lipschitz
continuity, and neighborhood-deletion bias estimates for `SimpleGraph.randomGreedyIndepSet` and
`SimpleGraph.greedyIndepMean`.

## Main declarations

- `SimpleGraph.greedyIndepMean_sq_eq_var_add_mean_sq`,
  `SimpleGraph.randomGreedyIndepSet_card_chebyshev_mul`,
  `SimpleGraph.randomGreedyIndepSet_card_chebyshev`,
  `SimpleGraph.randomGreedyIndepSet_card_measure_chebyshev`,
  `SimpleGraph.randomGreedyIndepSet_card_cantelli_mul`,
  `SimpleGraph.randomGreedyIndepSet_card_cantelli`,
  `SimpleGraph.greedyIndepMean_sq_add_var_le_mul_max`,
  `SimpleGraph.exists_ordering_card_ge_greedyIndepMean`,
  `SimpleGraph.exists_ordering_card_gt_greedyIndepMean`,
  `SimpleGraph.exists_indepSet_card_ge_greedyIndepMean`,
  `SimpleGraph.exists_maximal_indepSet_card_ge_greedyIndepMean`,
  `SimpleGraph.sum_card_symmDiff_randomGreedyIndepSet_le`,
  `SimpleGraph.abs_greedyIndepMean_sub_erase_le_one`,
  `SimpleGraph.abs_greedyIndepMean_induce_sub_le_card_symmDiff`,
  `SimpleGraph.greedyIndepMean_sub_neighborSet_eq`,
  `SimpleGraph.abs_greedyIndepMean_sub_one_sub_residual_le_degree`.

## References

* Mubin Shaikh, *Variance of random greedy independent sets in triangle-free graphs*,
  arXiv:2609.14826 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset
open scoped symmDiff

/-! ### Second-Moment, Chebyshev, and Existence Lower Bounds -/

section SecondMoment

/-- Second-moment identity for `(randomGreedyIndepSet G σ).card`: the average squared size equals
`greedyIndepVar G + greedyIndepMean G ^ 2`. -/
theorem greedyIndepMean_sq_eq_var_add_mean_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ((Fintype.card V).factorial : ℝ)⁻¹ *
        ∑ σ : V ≃ Fin (Fintype.card V), ((randomGreedyIndepSet G σ).card : ℝ) ^ 2 =
      greedyIndepVar G + greedyIndepMean G ^ 2 := by
  let μ := greedyIndepMean G
  let N : ℝ := ((Fintype.card V).factorial : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum1 : ∑ σ : V ≃ Fin (Fintype.card V), ((randomGreedyIndepSet G σ).card : ℝ) = N * μ := by
    dsimp only [μ, N]
    rw [greedyIndepMean_eq_sum, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [greedyIndepVar_eq_sum]
  have hexp : ∀ σ : V ≃ Fin (Fintype.card V),
      (((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G) ^ 2 =
        ((randomGreedyIndepSet G σ).card : ℝ) ^ 2 -
          2 * μ * ((randomGreedyIndepSet G σ).card : ℝ) + μ ^ 2 := fun _ ↦ by
    dsimp only [μ]
    ring
  rw [Finset.sum_congr rfl (fun σ _ ↦ hexp σ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V),
    nsmul_eq_mul, hsum1]
  dsimp only [N, μ]
  field_simp
  ring

/-- Cleared-denominator Chebyshev inequality for `(randomGreedyIndepSet G σ).card`. -/
theorem randomGreedyIndepSet_card_chebyshev_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * ((Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦
        t ≤ |((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G|)).card : ℝ) ≤
      ((Fintype.card V).factorial : ℝ) * greedyIndepVar G := by
  let s := Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦
    t ≤ |((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G|)
  have hle1 : t ^ 2 * (s.card : ℝ) ≤
      ∑ σ ∈ s, (((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G) ^ 2 := by
    rw [mul_comm (t ^ 2), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    have hσ' := (Finset.mem_filter.mp hσ).2
    rw [← sq_abs (((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G)]
    exact pow_le_pow_left₀ ht hσ' 2
  have hle2 : ∑ σ ∈ s, (((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G) ^ 2 ≤
      ∑ σ : V ≃ Fin (Fintype.card V),
        (((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hvar : ∑ σ : V ≃ Fin (Fintype.card V),
      (((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G) ^ 2 =
      ((Fintype.card V).factorial : ℝ) * greedyIndepVar G := by
    rw [greedyIndepVar_eq_sum, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  exact hle1.trans (hle2.trans_eq hvar)

/-- Chebyshev tail probability bound for `(randomGreedyIndepSet G σ).card`. -/
theorem randomGreedyIndepSet_card_chebyshev {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦
        t ≤ |((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G|)).card : ℝ) /
      ((Fintype.card V).factorial : ℝ) ≤ greedyIndepVar G / t ^ 2 := by
  have hN : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  rw [div_le_div_iff₀ hN ht2, mul_comm _ (t ^ 2), mul_comm (greedyIndepVar G) _]
  exact randomGreedyIndepSet_card_chebyshev_mul G ht.le

/-- Measure-theoretic Chebyshev inequality under `ProbabilityTheory.uniformOn Set.univ`. -/
theorem randomGreedyIndepSet_card_measure_chebyshev {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t : ℝ} (ht : 0 < t) :
    let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
    ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V)))
        {σ | t ≤ |((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G|} ≤
      ENNReal.ofReal (greedyIndepVar G / t ^ 2) := by
  let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
  exact ProbabilityTheory.meas_ge_le_variance_div_sq (MeasureTheory.MemLp.of_discrete) ht

/-- Cleared-denominator one-sided Chebyshev (Cantelli) inequality for lower-tail deviations. -/
theorem randomGreedyIndepSet_card_cantelli_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℝ} (ht : 0 ≤ t) :
    (greedyIndepVar G + t ^ 2) * ((Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦
        ((randomGreedyIndepSet G σ).card : ℝ) ≤ greedyIndepMean G - t)).card : ℝ) ≤
      ((Fintype.card V).factorial : ℝ) * greedyIndepVar G := by
  let μ := greedyIndepMean G
  let v := greedyIndepVar G
  let N : ℝ := ((Fintype.card V).factorial : ℝ)
  let s := Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦
    ((randomGreedyIndepSet G σ).card : ℝ) ≤ μ - t)
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum_dev : ∑ σ : V ≃ Fin (Fintype.card V),
      (μ - ((randomGreedyIndepSet G σ).card : ℝ)) = 0 := by
    dsimp only [μ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Fintype.equivFin V), nsmul_eq_mul, greedyIndepMean_eq_sum,
      ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, sub_self]
  have hsum_sq : ∑ σ : V ≃ Fin (Fintype.card V),
      (μ - ((randomGreedyIndepSet G σ).card : ℝ)) ^ 2 = N * v := by
    dsimp only [v, N, μ]
    rw [greedyIndepVar_eq_sum, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ sub_sq_comm _ _
  have hquad : ∑ σ : V ≃ Fin (Fintype.card V),
      (t * (μ - ((randomGreedyIndepSet G σ).card : ℝ)) + v) ^ 2 = N * v * (v + t ^ 2) := by
    have hexp : ∀ σ : V ≃ Fin (Fintype.card V),
        (t * (μ - ((randomGreedyIndepSet G σ).card : ℝ)) + v) ^ 2 =
          t ^ 2 * (μ - ((randomGreedyIndepSet G σ).card : ℝ)) ^ 2 +
            2 * t * v * (μ - ((randomGreedyIndepSet G σ).card : ℝ)) + v ^ 2 := fun _ ↦ by ring
    rw [Finset.sum_congr rfl (fun σ _ ↦ hexp σ), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_sq, hsum_dev, Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Fintype.equivFin V), nsmul_eq_mul]
    ring
  have hlower : (v + t ^ 2) ^ 2 * (s.card : ℝ) ≤
      ∑ σ : V ≃ Fin (Fintype.card V),
        (t * (μ - ((randomGreedyIndepSet G σ).card : ℝ)) + v) ^ 2 := by
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := s) (f := fun σ ↦
      (t * (μ - ((randomGreedyIndepSet G σ).card : ℝ)) + v) ^ 2) fun _ ↦ sq_nonneg _)
    rw [mul_comm ((v + t ^ 2) ^ 2), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    have hσ' : t ≤ μ - ((randomGreedyIndepSet G σ).card : ℝ) := by
      linarith [(Finset.mem_filter.mp hσ).2]
    refine pow_le_pow_left₀ (add_nonneg (greedyIndepVar_nonneg G) (sq_nonneg t)) ?_ 2
    nlinarith
  have htot : (v + t ^ 2) ^ 2 * (s.card : ℝ) ≤ N * v * (v + t ^ 2) := hlower.trans_eq hquad
  rcases eq_or_lt_of_le (add_nonneg (greedyIndepVar_nonneg G) (sq_nonneg t)) with h0 | hpos
  · rw [← h0, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (greedyIndepVar_nonneg G)
  · exact le_of_mul_le_mul_right (by linarith : ((v + t ^ 2) * (s.card : ℝ)) * (v + t ^ 2) ≤
      (N * v) * (v + t ^ 2)) hpos

/-- One-sided Chebyshev (Cantelli) tail probability bound for lower-tail deviations. -/
theorem randomGreedyIndepSet_card_cantelli {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦
        ((randomGreedyIndepSet G σ).card : ℝ) ≤ greedyIndepMean G - t)).card : ℝ) /
      ((Fintype.card V).factorial : ℝ) ≤ greedyIndepVar G / (greedyIndepVar G + t ^ 2) := by
  have hpos : 0 < greedyIndepVar G + t ^ 2 :=
    add_pos_of_nonneg_of_pos (greedyIndepVar_nonneg G) (sq_pos_of_pos ht)
  have hN : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ hN hpos, mul_comm _ (greedyIndepVar G + t ^ 2),
    mul_comm (greedyIndepVar G) _]
  exact randomGreedyIndepSet_card_cantelli_mul G ht.le

/-- Second-moment upper bound: if every greedy independent set has cardinality at most `M`,
then `greedyIndepMean G ^ 2 + greedyIndepVar G ≤ greedyIndepMean G * M`. -/
theorem greedyIndepMean_sq_add_var_le_mul_max {V : Type*} [Fintype V]
    (G : SimpleGraph V) {M : ℕ}
    (hM : ∀ σ : V ≃ Fin (Fintype.card V), (randomGreedyIndepSet G σ).card ≤ M) :
    greedyIndepMean G ^ 2 + greedyIndepVar G ≤ greedyIndepMean G * (M : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpt : ∀ σ : V ≃ Fin (Fintype.card V),
      ((randomGreedyIndepSet G σ).card : ℝ) ^ 2 ≤
        (M : ℝ) * ((randomGreedyIndepSet G σ).card : ℝ) := fun σ ↦ by
    have h1 : ((randomGreedyIndepSet G σ).card : ℝ) ≤ M := Nat.cast_le.mpr (hM σ)
    have h0 : (0 : ℝ) ≤ (randomGreedyIndepSet G σ).card := Nat.cast_nonneg _
    nlinarith
  have hsum : ∑ σ : V ≃ Fin (Fintype.card V), ((randomGreedyIndepSet G σ).card : ℝ) ^ 2 ≤
      (M : ℝ) * ∑ σ : V ≃ Fin (Fintype.card V), ((randomGreedyIndepSet G σ).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ ↦ hpt σ
  have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
  rw [greedyIndepMean_sq_eq_var_add_mean_sq, mul_left_comm, ← greedyIndepMean_eq_sum] at havg
  linarith

/-- For every finite simple graph `G`, there exists a linear ordering `σ` whose greedy independent
set has cardinality at least `greedyIndepMean G`. -/
theorem exists_ordering_card_ge_greedyIndepMean {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ σ : V ≃ Fin (Fintype.card V), greedyIndepMean G ≤ ((randomGreedyIndepSet G σ).card : ℝ) := by
  classical
  by_contra! h
  have hne : (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).Nonempty :=
    ⟨Fintype.equivFin V, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun σ _ ↦ h σ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V),
    nsmul_eq_mul] at hlt
  have hN : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlt' := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hN)
  rw [← greedyIndepMean_eq_sum, inv_mul_cancel_left₀ hN.ne'] at hlt'
  exact lt_irrefl _ hlt'

/-- Whenever `0 < greedyIndepVar G`, there exists a linear ordering `σ` whose greedy independent
set has cardinality strictly greater than `greedyIndepMean G`. -/
theorem exists_ordering_card_gt_greedyIndepMean {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hvar : 0 < greedyIndepVar G) :
    ∃ σ : V ≃ Fin (Fintype.card V), greedyIndepMean G < ((randomGreedyIndepSet G σ).card : ℝ) := by
  classical
  by_contra! h
  have hN_ne : ((Fintype.card V).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hzero : ∑ σ : V ≃ Fin (Fintype.card V),
      (greedyIndepMean G - ((randomGreedyIndepSet G σ).card : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Fintype.equivFin V), nsmul_eq_mul, greedyIndepMean_eq_sum,
      ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, sub_self]
  have hpt : ∀ σ : V ≃ Fin (Fintype.card V),
      ((randomGreedyIndepSet G σ).card : ℝ) = greedyIndepMean G := fun σ ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ sub_nonneg.mpr (h τ)).mp hzero
      σ (Finset.mem_univ σ)
    linarith
  have hv0 : greedyIndepVar G = 0 := by
    rw [greedyIndepVar_eq_sum]
    simp [hpt]
  linarith

/-- Every finite simple graph `G` admits an independent set of size at least
`greedyIndepMean G`. -/
theorem exists_indepSet_card_ge_greedyIndepMean {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ greedyIndepMean G ≤ (I.card : ℝ) := by
  obtain ⟨σ, hσ⟩ := exists_ordering_card_ge_greedyIndepMean G
  exact ⟨randomGreedyIndepSet G σ, randomGreedyIndepSet_isIndepSet G σ, hσ⟩

/-- Every finite simple graph `G` admits a maximal independent set of size at least
`greedyIndepMean G`. -/
theorem exists_maximal_indepSet_card_ge_greedyIndepMean {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ I : Finset V, Maximal G.IsIndepSet (I : Set V) ∧ greedyIndepMean G ≤ (I.card : ℝ) := by
  obtain ⟨σ, hσ⟩ := exists_ordering_card_ge_greedyIndepMean G
  exact ⟨randomGreedyIndepSet G σ, randomGreedyIndepSet_maximal G σ, hσ⟩

end SecondMoment

/-! ### Vertex-Deletion Stability and Induced-Subgraph Lipschitz Bound -/

section DeletionStability

private lemma fin_val_le_of_strictMono' {k : ℕ} (f : Fin k → Fin k)
    (hf : ∀ a b : Fin k, a < b → f a < f b) (i : Fin k) : i.val ≤ (f i).val := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    exact Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) (hf _ _ (Nat.lt_succ_self m)))

private lemma eq_of_lt_iff_lt' {α : Type*} {k : ℕ} (τ₁ τ₂ : α ≃ Fin k)
    (h : ∀ x y : α, τ₁ x < τ₁ y ↔ τ₂ x < τ₂ y) : τ₁ = τ₂ := by
  ext x
  let f : Fin k ≃ Fin k := τ₁.symm.trans τ₂
  have hf : ∀ a b : Fin k, a < b → f a < f b := fun a b hab ↦ (h _ _).mp (by simpa [f] using hab)
  have hfsymm : ∀ a b : Fin k, a < b → f.symm a < f.symm b :=
    fun a b hab ↦ (h _ _).mpr (by simpa [f] using hab)
  exact Nat.le_antisymm (by simpa [f] using fin_val_le_of_strictMono' f hf (τ₁ x))
    (by simpa [f] using fin_val_le_of_strictMono' f.symm hfsymm (τ₂ x))

private lemma card_ne_add_one' {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (u : V) : Fintype.card {v : V // v ≠ u} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ]
  exact Nat.sub_add_cancel NeZero.one_le

private def insertZeroOrdering' {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (u : V)
    (τ : {v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u})) : V ≃ Fin (Fintype.card V) where
  toFun v := if hv : v = u then ⟨0, NeZero.pos _⟩
    else ⟨(τ ⟨v, hv⟩).val + 1, by have := card_ne_add_one' u; omega⟩
  invFun i := if hi : i.val = 0 then u
    else (τ.symm ⟨i.val - 1, by have := card_ne_add_one' u; omega⟩).val
  left_inv v := by by_cases hv : v = u <;> simp [hv]
  right_inv i := by
    by_cases hi : i.val = 0
    · exact Fin.ext (by simp [hi])
    · let v := if hi : i.val = 0 then u
        else (τ.symm ⟨i.val - 1, by have := card_ne_add_one' u; omega⟩).val
      have hv : v = (τ.symm ⟨i.val - 1, by have := card_ne_add_one' u; omega⟩).val :=
          dite_eq_right hi
      have hne : v ≠ u := hv ▸ (τ.symm ⟨i.val - 1, by have := card_ne_add_one' u; omega⟩).property
      have htau : τ ⟨v, hne⟩ = ⟨i.val - 1, by have := card_ne_add_one' u; omega⟩ := by
        convert τ.apply_symm_apply ⟨i.val - 1, by have := card_ne_add_one' u; omega⟩
      refine Fin.ext ?_
      change (if h : v = u then (⟨0, NeZero.pos _⟩ : Fin (Fintype.card V))
        else ⟨(τ ⟨v, h⟩).val + 1, by have := card_ne_add_one' u; omega⟩).val = i.val
      rw [dite_eq_right hne]
      dsimp only
      rw [htau]
      simp only
      omega

private lemma insertZeroOrdering'_ne {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (u : V)
    (τ : {v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u})) {v : V} (hv : v ≠ u) :
    (insertZeroOrdering' u τ v).val = (τ ⟨v, hv⟩).val + 1 := by
  change (if h : v = u then (⟨0, NeZero.pos _⟩ : Fin (Fintype.card V))
    else ⟨(τ ⟨v, h⟩).val + 1, by have := card_ne_add_one' u; omega⟩).val = (τ ⟨v, hv⟩).val + 1
  rw [dite_eq_right hv]

private def firstVertEquiv' {V : Type*} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (u : V) :
    {σ : V ≃ Fin (Fintype.card V) // σ u = 0} ≃
      ({v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u})) where
  toFun σ := restrictOrdering (· ≠ u) σ.val
  invFun τ := ⟨insertZeroOrdering' u τ, by ext; simp [insertZeroOrdering']⟩
  left_inv σ := Subtype.ext (eq_of_lt_iff_lt' _ _ fun x y ↦ by
    have h0 : (insertZeroOrdering' u (restrictOrdering (· ≠ u) σ.val) u).val = 0 := by
      simp [insertZeroOrdering']
    rcases eq_or_ne x u with hx | hx <;> rcases eq_or_ne y u with hy | hy
    · rw [hx, hy]
      simp only [lt_self_iff_false]
    · rw [Fin.lt_def, Fin.lt_def, hx, h0, insertZeroOrdering'_ne u _ hy, σ.property, Fin.val_zero]
      exact iff_of_true (Nat.succ_pos _)
        (Fin.pos_iff_ne_zero.mpr fun h ↦ hy (σ.val.injective (h.trans σ.property.symm)))
    · rw [Fin.lt_def, Fin.lt_def, hy, h0, insertZeroOrdering'_ne u _ hx, σ.property, Fin.val_zero]
      exact iff_of_false (Nat.not_lt_zero _) (Fin.not_lt_zero _)
    · rw [Fin.lt_def, insertZeroOrdering'_ne u _ hx, insertZeroOrdering'_ne u _ hy,
        Nat.add_lt_add_iff_right]
      exact restrictOrdering_lt_iff)
  right_inv τ := eq_of_lt_iff_lt' _ _ fun x y ↦ by
    rw [restrictOrdering_lt_iff, Fin.lt_def, insertZeroOrdering'_ne u τ x.property,
      insertZeroOrdering'_ne u τ y.property]
    exact Nat.add_lt_add_iff_right

private lemma card_symmDiff_insert_insert {α : Type*} [DecidableEq α] {a : α} {A B : Finset α}
    (haA : a ∉ A) (haB : a ∉ B) :
    (insert a A ∆ insert a B).card = (A ∆ B).card := by
  congr 1
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  rcases eq_or_ne x a with rfl | hxa
  · simp [haA, haB]
  · simp only [hxa, false_or]

private lemma card_symmDiff_insert_left_le {α : Type*} [DecidableEq α] (a : α) (A B : Finset α) :
    (insert a A ∆ B).card ≤ 1 + (A ∆ B).card := by
  have hsub : insert a A ∆ B ⊆ insert a (A ∆ B) := fun x hx ↦ by
    rcases Finset.mem_symmDiff.mp hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hxA
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_symmDiff.mpr (Or.inl ⟨hxA, hx2⟩))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_symmDiff.mpr (Or.inr ⟨hx1, fun hxA ↦ hx2 (Finset.mem_insert_of_mem hxA)⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans_eq (Nat.add_comm _ _))

private lemma card_symmDiff_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := fun x hx ↦ by
    rcases Finset.mem_symmDiff.mp hx with ⟨hxA, hxC⟩ | ⟨hxC, hxA⟩
    · by_cases hxB : x ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hxB, hxC⟩))
      · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hxA, hxB⟩))
    · by_cases hxB : x ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hxB, hxA⟩))
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hxC, hxB⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma card_map_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (A B : Finset α) : (A.map f ∆ B.map f).card = (A ∆ B).card := by
  have heq : A.map f ∆ B.map f = (A ∆ B).map f := by
    ext y
    simp only [Finset.mem_symmDiff, Finset.mem_map]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨b, hb, rfl⟩, hnot⟩)
      · exact ⟨a, Or.inl ⟨ha, fun hb ↦ hnot ⟨a, hb, rfl⟩⟩, rfl⟩
      · exact ⟨b, Or.inr ⟨hb, fun ha ↦ hnot ⟨b, ha, rfl⟩⟩, rfl⟩
    · rintro ⟨a, (⟨ha, hb⟩ | ⟨hb, ha⟩), rfl⟩
      · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨x, hx, hfx⟩ ↦ hb (f.injective hfx ▸ hx)⟩
      · exact Or.inr ⟨⟨a, hb, rfl⟩, fun ⟨x, hx, hfx⟩ ↦ ha (f.injective hfx ▸ hx)⟩
  rw [heq, Finset.card_map]

private lemma abs_sub_card_le_card_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ ((A ∆ B).card : ℝ) := by
  have hAB : A.card ≤ (A ∆ B).card + B.card := by
    have hsub : A ⊆ (A ∆ B) ∪ B := fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_right _ hxB
      · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hx, hxB⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hBA : B.card ≤ (A ∆ B).card + A.card := by
    rw [symmDiff_comm]
    have hsub : B ⊆ (B ∆ A) ∪ A := fun x hx ↦ by
      by_cases hxA : x ∈ A
      · exact Finset.mem_union_right _ hxA
      · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hx, hxA⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hAB' : (A.card : ℝ) ≤ ((A ∆ B).card : ℝ) + (B.card : ℝ) := by exact_mod_cast hAB
  have hBA' : (B.card : ℝ) ≤ ((A ∆ B).card : ℝ) + (A.card : ℝ) := by exact_mod_cast hBA
  rw [abs_le]
  constructor <;> linarith

private noncomputable def mappedGreedyIndep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) [DecidablePred P] (σ : V ≃ Fin (Fintype.card V)) : Finset V :=
  (randomGreedyIndepSet (G.induce {v : V | P v}) (restrictOrdering P σ)).map
    ⟨Subtype.val, Subtype.val_injective⟩

private lemma mappedGreedyIndep_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    {P Q : V → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ v, P v ↔ Q v)
    (σ : V ≃ Fin (Fintype.card V)) : mappedGreedyIndep G P σ = mappedGreedyIndep G Q σ := by
  let e : G.induce {v : V | P v} ≃g G.induce {v : V | Q v} :=
    { toFun := fun v ↦ ⟨v.val, (hPQ v.val).mp v.property⟩
      invFun := fun v ↦ ⟨v.val, (hPQ v.val).mpr v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hiso := randomGreedyIndepSet_iso e (restrictOrdering P σ) (restrictOrdering Q σ) fun a b ↦ by
    rw [restrictOrdering_lt_iff, restrictOrdering_lt_iff]
    rfl
  dsimp only [mappedGreedyIndep]
  rw [← hiso, Finset.map_map]
  rfl

private lemma sum_restrictOrdering_nat_le {W : Type*} [Fintype W] [DecidableEq W]
    (P : W → Prop) [DecidablePred P]
    (f : ({w : W // P w} ≃ Fin (Fintype.card {w : W // P w})) → ℕ)
    (hf : ∑ ρ : {w : W // P w} ≃ Fin (Fintype.card {w : W // P w}), f ρ ≤
      (Fintype.card {w : W // P w}).factorial) :
    ∑ τ : W ≃ Fin (Fintype.card W), f (restrictOrdering P τ) ≤ (Fintype.card W).factorial := by
  have hS : (0 : ℝ) < ((Fintype.card {w : W // P w}).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hW : (0 : ℝ) < ((Fintype.card W).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfR : (∑ ρ, (f ρ : ℝ)) ≤ ((Fintype.card {w : W // P w}).factorial : ℝ) := by
    exact_mod_cast hf
  have h1 : ((Fintype.card W).factorial : ℝ)⁻¹ * ∑ τ, (f (restrictOrdering P τ) : ℝ) ≤ 1 := by
    rw [sum_restrictOrdering_eq P (fun ρ ↦ (f ρ : ℝ))]
    exact (mul_le_mul_of_nonneg_left hfR (inv_nonneg.mpr hS.le)).trans_eq (inv_mul_cancel₀ hS.ne')
  have h2 := mul_le_mul_of_nonneg_left h1 hW.le
  rw [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul, mul_one, ← Nat.cast_sum] at h2
  exact_mod_cast h2

private lemma card_symmDiff_erased_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (G : SimpleGraph V) {x u : V} (hadj : G.Adj u x)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : σ u = 0) :
    (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card = 0 := by
  classical
  have hux : u ≠ x := hadj.ne
  let G' := G.induce {v : V | v ≠ x}
  let τ := restrictOrdering (· ≠ x) σ
  let u' : {v : V // v ≠ x} := ⟨u, hux⟩
  have hne_V' : Nonempty {v : V // v ≠ x} := ⟨u'⟩
  have hnz : NeZero (Fintype.card {v : V // v ≠ x}) := ⟨Fintype.card_ne_zero⟩
  have hτ : τ u' = ⟨0, hnz.pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by
    by_contra! hpos
    obtain ⟨w, hw⟩ := τ.surjective ⟨0, Nat.lt_trans hpos (Fin.isLt _)⟩
    have hlt : τ w < τ u' := Fin.lt_def.mpr (by rw [hw]; exact hpos)
    rw [restrictOrdering_lt_iff, hσ] at hlt
    exact Fin.not_lt_zero _ hlt)))
  let e : residualGraph G u ≃g residualGraph G' u' :=
    { toFun := fun v ↦ ⟨⟨v.val, fun h ↦ v.property.2 (h ▸ hadj)⟩,
        fun h ↦ v.property.1 (congrArg Subtype.val h), v.property.2⟩
      invFun := fun v ↦ ⟨v.val.val, fun h ↦ v.property.1 (Subtype.ext h), v.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hiso := randomGreedyIndepSet_iso e (restrictOrdering (· ∈ residualVerts G u) σ)
    (restrictOrdering (· ∈ residualVerts G' u') τ) fun a b ↦ by
      rw [restrictOrdering_lt_iff, restrictOrdering_lt_iff, restrictOrdering_lt_iff]
      rfl
  have heq : randomGreedyIndepSet G σ = mappedGreedyIndep G (· ≠ x) σ := by
    rw [randomGreedyIndepSet_of_first G σ hσ]
    dsimp only [mappedGreedyIndep]
    rw [randomGreedyIndepSet_of_first G' τ hτ, Finset.map_insert, Finset.map_map, ← hiso,
      Finset.map_map]
    rfl
  simp [heq]

private lemma card_symmDiff_erased_of_res {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (G : SimpleGraph V) {x u : V} (hx : x ∈ residualVerts G u)
    [DecidablePred (· ∈ residualVerts G u)]
    (σ : V ≃ Fin (Fintype.card V)) (hσ : σ u = 0) :
    (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card =
      (randomGreedyIndepSet (residualGraph G u) (restrictOrdering (· ∈ residualVerts G u) σ) ∆
        mappedGreedyIndep (residualGraph G u) (· ≠ ⟨x, hx⟩)
          (restrictOrdering (· ∈ residualVerts G u) σ)).card := by
  classical
  let G' := G.induce {v : V | v ≠ x}
  let τ := restrictOrdering (· ≠ x) σ
  let u' : {v : V // v ≠ x} := ⟨u, hx.1.symm⟩
  have hne_V' : Nonempty {v : V // v ≠ x} := ⟨u'⟩
  have hnz : NeZero (Fintype.card {v : V // v ≠ x}) := ⟨Fintype.card_ne_zero⟩
  have hτ : τ u' = ⟨0, hnz.pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by
    by_contra! hpos
    obtain ⟨w, hw⟩ := τ.surjective ⟨0, Nat.lt_trans hpos (Fin.isLt _)⟩
    have hlt : τ w < τ u' := Fin.lt_def.mpr (by rw [hw]; exact hpos)
    rw [restrictOrdering_lt_iff, hσ] at hlt
    exact Fin.not_lt_zero _ hlt)))
  let e : (residualGraph G u).induce {w : residualVerts G u | w ≠ ⟨x, hx⟩} ≃g
      residualGraph G' u' :=
    { toFun := fun v ↦ ⟨⟨v.val.val, fun h ↦ v.property (Subtype.ext h)⟩,
        fun h ↦ v.val.property.1 (congrArg Subtype.val h), v.val.property.2⟩
      invFun := fun v ↦ ⟨⟨v.val.val, fun h ↦ v.property.1 (Subtype.ext h), v.property.2⟩,
        fun h ↦ v.val.property (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hiso := randomGreedyIndepSet_iso e
    (restrictOrdering (· ≠ (⟨x, hx⟩ : residualVerts G u))
      (restrictOrdering (· ∈ residualVerts G u) σ))
    (restrictOrdering (· ∈ residualVerts G' u') τ) fun a b ↦ by
      rw [restrictOrdering_lt_iff, restrictOrdering_lt_iff, restrictOrdering_lt_iff,
        restrictOrdering_lt_iff]
      rfl
  rw [randomGreedyIndepSet_of_first G σ hσ]
  have hR : mappedGreedyIndep G (· ≠ x) σ =
      insert u ((mappedGreedyIndep (residualGraph G u) (· ≠ ⟨x, hx⟩)
        (restrictOrdering (· ∈ residualVerts G u) σ)).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
    dsimp only [mappedGreedyIndep]
    rw [randomGreedyIndepSet_of_first G' τ hτ, Finset.map_insert, Finset.map_map, ← hiso,
      Finset.map_map, Finset.map_map]
    rfl
  have hu1 : u ∉ (randomGreedyIndepSet (residualGraph G u)
      (restrictOrdering (· ∈ residualVerts G u) σ)).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by
    rintro h
    obtain ⟨w, -, hwu⟩ := Finset.mem_map.mp h
    exact w.property.1 hwu
  have hu2 : u ∉ (mappedGreedyIndep (residualGraph G u) (· ≠ ⟨x, hx⟩)
      (restrictOrdering (· ∈ residualVerts G u) σ)).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by
    rintro h
    obtain ⟨w, -, hwu⟩ := Finset.mem_map.mp h
    exact w.property.1 hwu
  rw [hR, card_symmDiff_insert_insert hu1 hu2]
  exact card_map_symmDiff ⟨Subtype.val, Subtype.val_injective⟩ _ _

private def interPred {V : Type*} (P Q : V → Prop) (v : V) : Prop := P v ∧ Q v

private instance instDecidableInterPred {V : Type*} (P Q : V → Prop)
    [DecidablePred P] [DecidablePred Q] : DecidablePred (interPred P Q) :=
  fun v ↦ instDecidableAnd (p := P v) (q := Q v)

private lemma mappedGreedyIndep_comp {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) [DecidablePred P] (Q : {v : V // P v} → Prop) [DecidablePred Q]
    (R : V → Prop) [DecidablePred R] (hR : ∀ v, R v ↔ ∃ hv : P v, Q ⟨v, hv⟩)
    (σ : V ≃ Fin (Fintype.card V)) :
    mappedGreedyIndep G R σ =
      (mappedGreedyIndep (G.induce {v : V | P v}) Q (restrictOrdering P σ)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  let Q' : V → Prop := fun v ↦ ∃ hv : P v, Q ⟨v, hv⟩
  classical
  have hR' : ∀ v, R v ↔ interPred P Q' v := fun v ↦ by
    rw [hR]
    exact ⟨fun ⟨hv, hq⟩ ↦ ⟨hv, hv, hq⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [mappedGreedyIndep_congr G hR' σ]
  let e : (G.induce {v : V | P v}).induce {v : {v : V // P v} | Q v} ≃g
      G.induce {v : V | interPred P Q' v} :=
    { toFun := fun u ↦ ⟨u.val.val, ⟨u.val.property, u.val.property, u.property⟩⟩
      invFun := fun u ↦ ⟨⟨u.val, u.property.1⟩, by obtain ⟨_, hq⟩ := u.property.2; exact hq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hiso := randomGreedyIndepSet_iso e
    (restrictOrdering Q (restrictOrdering P σ))
    (restrictOrdering (interPred P Q') σ) fun a b ↦ by
      rw [restrictOrdering_lt_iff, restrictOrdering_lt_iff, restrictOrdering_lt_iff]
      rfl
  dsimp only [mappedGreedyIndep]
  rw [Finset.map_map, ← hiso, Finset.map_map]
  rfl

private lemma mappedGreedyIndep_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) [DecidablePred P] (hP : ∀ v, P v) (σ : V ≃ Fin (Fintype.card V)) :
    mappedGreedyIndep G P σ = randomGreedyIndepSet G σ := by
  let e : G.induce {v : V | P v} ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hP v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact randomGreedyIndepSet_iso e (restrictOrdering P σ) σ fun a b ↦ by
    rw [restrictOrdering_lt_iff]
    rfl

private lemma sum_filter_firstVert_eq {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (u : V) (g : (V ≃ Fin (Fintype.card V)) → ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0), g σ =
      ∑ τ : {v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u}),
        g ((firstVertEquiv' u).symm τ).val := by
  rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv
    (({ toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } :
      (Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0) : Type _) ≃
        {σ : V ≃ Fin (Fintype.card V) // σ u = 0}).trans (firstVertEquiv' u))
    _ _ fun ⟨σ, hσ⟩ ↦ ?_
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

private lemma sum_restrictOrdering_nat_iso_le {W U : Type*} [Fintype W] [Fintype U]
    [DecidableEq W] [DecidableEq U] (P : W → Prop) [DecidablePred P]
    (e : {w : W // P w} ≃ U) (f : (U ≃ Fin (Fintype.card U)) → ℕ)
    (hf : ∑ η : U ≃ Fin (Fintype.card U), f η ≤ (Fintype.card U).factorial) :
    ∑ τ : W ≃ Fin (Fintype.card W),
        f (e.symm.trans ((restrictOrdering P τ).trans (finCongr (Fintype.card_congr e)))) ≤
      (Fintype.card W).factorial := by
  have heq : (Fintype.card U).factorial = (Fintype.card {w : W // P w}).factorial := by
    rw [Fintype.card_congr e]
  refine sum_restrictOrdering_nat_le P (fun ρ ↦
    f (e.symm.trans (ρ.trans (finCongr (Fintype.card_congr e))))) ?_
  rw [← heq]
  refine le_trans (le_of_eq ?_) hf
  refine Fintype.sum_equiv (Equiv.equivCongr e (finCongr (Fintype.card_congr e))) _ _ fun ρ ↦ ?_
  exact congrArg f (Equiv.ext fun u ↦ by simp)

private lemma sum_card_symmDiff_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V),
      Fintype.card V = n →
      ∑ σ : V ≃ Fin (Fintype.card V),
          (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card ≤
        (Fintype.card V).factorial := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G x hn
    subst hn
    have : Nonempty V := ⟨x⟩
    have hstep_sub : ∀ {W : Type _} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
        (P Q : W → Prop) [DecidablePred P] [DecidablePred Q] (z : W) (hz : P z)
        (hPQ : ∀ w, Q w ↔ P w ∧ w ≠ z)
        (hlt : Fintype.card {w : W // P w} < Fintype.card V),
        ∑ τ : W ≃ Fin (Fintype.card W),
            (mappedGreedyIndep H P τ ∆ mappedGreedyIndep H Q τ).card ≤
          (Fintype.card W).factorial := by
      intro W _ _ H P Q _ _ z hz hPQ hlt
      let HP := H.induce {w : W | P w}
      let zP : {w : W // P w} := ⟨z, hz⟩
      have hih_P := ih (Fintype.card {w : W // P w}) hlt HP zP rfl
      have hpt : ∀ τ : W ≃ Fin (Fintype.card W),
          (mappedGreedyIndep H P τ ∆ mappedGreedyIndep H Q τ).card =
            (randomGreedyIndepSet HP (restrictOrdering P τ) ∆
              mappedGreedyIndep HP (· ≠ zP) (restrictOrdering P τ)).card := by
        intro τ
        have hcomp := mappedGreedyIndep_comp H P (· ≠ zP) Q
          (fun w ↦ by
            rw [hPQ w]
            exact ⟨fun ⟨hp, hne⟩ ↦ ⟨hp, fun h ↦ hne (congrArg Subtype.val h)⟩,
              fun ⟨hp, hne⟩ ↦ ⟨hp, fun h ↦ hne (Subtype.ext h)⟩⟩) τ
        rw [hcomp]
        exact card_map_symmDiff ⟨Subtype.val, Subtype.val_injective⟩ _ _
      rw [Finset.sum_congr rfl fun τ _ ↦ hpt τ]
      exact sum_restrictOrdering_nat_le P (fun ρ ↦
        (randomGreedyIndepSet HP ρ ∆ mappedGreedyIndep HP (· ≠ zP) ρ).card) hih_P
    classical
    have hpart : ∑ σ : V ≃ Fin (Fintype.card V),
        (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card =
        ∑ u : V, ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0),
          (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card := by
      refine (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun σ : V ≃ Fin (Fintype.card V) ↦ σ.symm 0)
        (fun _ _ ↦ Finset.mem_univ _) _).symm.trans ?_
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.symm_apply_eq]
      exact eq_comm
    have hfib_adj : ∀ u ∈ G.neighborFinset x,
        ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0),
          (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card = 0 := by
      intro u hu
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      exact card_symmDiff_erased_of_adj G ((G.mem_neighborFinset x u).mp hu).symm σ
        (Finset.mem_filter.mp hσ).2
    have hfib_res : ∀ u ∈ Finset.univ.filter (· ∈ residualVerts G x),
        ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0),
          (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card ≤
          (Fintype.card {v : V // v ≠ u}).factorial := by
      intro u hu
      have hures := (Finset.mem_filter.mp hu).2
      have hxres : x ∈ residualVerts G u := ⟨hures.1.symm, fun h ↦ hures.2 h.symm⟩
      rw [sum_filter_firstVert_eq u]
      let P_u : {v : V // v ≠ u} → Prop := fun v ↦ v.val ∈ residualVerts G u
      let eRes : {v : {v : V // v ≠ u} // P_u v} ≃ residualVerts G u :=
        { toFun := fun v ↦ ⟨v.val.val, v.property⟩
          invFun := fun v ↦ ⟨⟨v.val, v.property.1⟩, v.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hih_u := ih (Fintype.card (residualVerts G u)) (card_residualVerts_lt G u)
        (residualGraph G u) ⟨x, hxres⟩ rfl
      have hsum_eq : ∑ τ : {v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u}),
          (randomGreedyIndepSet G ((firstVertEquiv' u).symm τ).val ∆
            mappedGreedyIndep G (· ≠ x) ((firstVertEquiv' u).symm τ).val).card =
          ∑ τ : {v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u}),
            (randomGreedyIndepSet (residualGraph G u)
              (eRes.symm.trans ((restrictOrdering P_u τ).trans
                (finCongr (Fintype.card_congr eRes)))) ∆
              mappedGreedyIndep (residualGraph G u) (· ≠ ⟨x, hxres⟩)
                (eRes.symm.trans ((restrictOrdering P_u τ).trans
                  (finCongr (Fintype.card_congr eRes))))).card := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have h0 : ((firstVertEquiv' u).symm τ).val u = 0 := ((firstVertEquiv' u).symm τ).property
        rw [card_symmDiff_erased_of_res G hxres ((firstVertEquiv' u).symm τ).val h0]
        have hord_eq : restrictOrdering (· ∈ residualVerts G u) ((firstVertEquiv' u).symm τ).val =
            eRes.symm.trans
              ((restrictOrdering P_u τ).trans (finCongr (Fintype.card_congr eRes))) := by
          refine eq_of_lt_iff_lt' _ _ fun a b ↦ ?_
          simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]
          change restrictOrdering (· ∈ residualVerts G u) ((firstVertEquiv' u).symm τ).val a <
              restrictOrdering (· ∈ residualVerts G u) ((firstVertEquiv' u).symm τ).val b ↔
            restrictOrdering P_u τ (eRes.symm a) < restrictOrdering P_u τ (eRes.symm b)
          rw [restrictOrdering_lt_iff, restrictOrdering_lt_iff]
          have htau : τ = (firstVertEquiv' u) ((firstVertEquiv' u).symm τ) :=
            ((firstVertEquiv' u).apply_symm_apply τ).symm
          have hlt : τ ⟨a.val, a.property.1⟩ < τ ⟨b.val, b.property.1⟩ ↔
              ((firstVertEquiv' u).symm τ).val a.val < ((firstVertEquiv' u).symm τ).val b.val := by
            conv_lhs => rw [htau]
            exact restrictOrdering_lt_iff
          exact hlt.symm
        rw [hord_eq]
      exact hsum_eq.trans_le (sum_restrictOrdering_nat_iso_le P_u eRes (fun η ↦
        (randomGreedyIndepSet (residualGraph G u) η ∆
          mappedGreedyIndep (residualGraph G u) (· ≠ ⟨x, hxres⟩) η).card) hih_u)
    have hfib_x :
        ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ x = 0),
          (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card ≤
          (1 + G.degree x) * (Fintype.card {v : V // v ≠ x}).factorial := by
      let V' := {v : V // v ≠ x}
      let G' := G.induce {v : V | v ≠ x}
      let wList : List V := (G.neighborFinset x).toList
      let Q : ℕ → V' → Prop := fun k v ↦ ∀ j : Fin wList.length, j.val < k → v.val ≠ wList[j]
      have hchain : ∀ k : ℕ, k ≤ wList.length →
          ∑ τ : V' ≃ Fin (Fintype.card V'),
              (mappedGreedyIndep G' (Q 0) τ ∆ mappedGreedyIndep G' (Q k) τ).card ≤
            k * (Fintype.card V').factorial := by
        intro k
        induction k with
        | zero =>
          intro _
          simp
        | succ k ihk =>
          intro hk1
          have hk : k < wList.length := Nat.lt_of_succ_le hk1
          let z : V := wList[k]'hk
          have hzx_adj : G.Adj x z := (G.mem_neighborFinset x z).mp
            ((Finset.mem_toList (s := G.neighborFinset x)).mp (List.getElem_mem hk))
          have hz_ne : z ≠ x := (G.ne_of_adj hzx_adj).symm
          let z' : V' := ⟨z, hz_ne⟩
          have hzQ : Q k z' := fun j hj hEq ↦ by
            have hnodup : wList.Nodup := Finset.nodup_toList _
            have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨k, hk⟩) (a₂ := j) hEq
            have hval : k = j.val := congrArg Fin.val hinj
            omega
          have hQ_iff : ∀ v : V', Q (k + 1) v ↔ Q k v ∧ v ≠ z' := fun v ↦ by
            refine ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), fun hvz ↦
              h ⟨k, hk⟩ (Nat.lt_succ_self k) (congrArg Subtype.val hvz)⟩,
              fun ⟨h1, h2⟩ j hj ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
            · exact h1 j hj'
            · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hj'
              rw [hj_eq]
              exact fun h ↦ h2 (Subtype.ext h)
          have hlt_V : Fintype.card {v : V' // Q k v} < Fintype.card V := by
            have hle1 : Fintype.card {v : V' // Q k v} ≤ Fintype.card V' :=
              Fintype.card_subtype_le (Q k)
            have hne : Fintype.card V' + 1 = Fintype.card V := card_ne_add_one' x
            omega
          have hstep := hstep_sub G' (Q k) (Q (k + 1)) z' hzQ hQ_iff hlt_V
          have htri : ∑ τ : V' ≃ Fin (Fintype.card V'),
              (mappedGreedyIndep G' (Q 0) τ ∆ mappedGreedyIndep G' (Q (k + 1)) τ).card ≤
              ∑ τ : V' ≃ Fin (Fintype.card V'),
                (mappedGreedyIndep G' (Q 0) τ ∆ mappedGreedyIndep G' (Q k) τ).card +
              ∑ τ : V' ≃ Fin (Fintype.card V'),
                (mappedGreedyIndep G' (Q k) τ ∆ mappedGreedyIndep G' (Q (k + 1)) τ).card := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun τ _ ↦ card_symmDiff_triangle _ _ _
          have hprev := ihk (Nat.le_of_succ_le hk1)
          rw [Nat.succ_mul]
          exact htri.trans (Nat.add_le_add hprev hstep)
      have hd_eq : wList.length = G.degree x :=
        (Finset.length_toList _).trans (G.card_neighborFinset_eq_degree x)
      have hchain_d := hchain wList.length le_rfl
      rw [sum_filter_firstVert_eq x]
      have hpt_x : ∀ τ : V' ≃ Fin (Fintype.card V'),
          (randomGreedyIndepSet G ((firstVertEquiv' x).symm τ).val ∆
            mappedGreedyIndep G (· ≠ x) ((firstVertEquiv' x).symm τ).val).card ≤
          1 + (mappedGreedyIndep G' (Q 0) τ ∆ mappedGreedyIndep G' (Q wList.length) τ).card := by
        intro τ
        let σ := ((firstVertEquiv' x).symm τ).val
        have h0 : σ x = 0 := ((firstVertEquiv' x).symm τ).property
        have htau : restrictOrdering (· ≠ x) σ = τ := (firstVertEquiv' x).apply_symm_apply τ
        have hQ0 : mappedGreedyIndep G' (Q 0) τ = randomGreedyIndepSet G' τ :=
          mappedGreedyIndep_univ G' (Q 0) (fun _ j hj ↦ False.elim (Nat.not_lt_zero _ hj)) τ
        have hres_iff : ∀ v : V, v ∈ residualVerts G x ↔
            ∃ hv : v ≠ x, Q wList.length ⟨v, hv⟩ := by
          intro v
          refine ⟨fun hv ↦ ⟨hv.1, fun j _ hEq ↦ ?_⟩, fun ⟨hv1, hv2⟩ ↦ ⟨hv1, fun hadj ↦ ?_⟩⟩
          · have hmem : wList[j] ∈ wList := List.getElem_mem j.isLt
            rw [← hEq] at hmem
            exact hv.2 ((G.mem_neighborFinset x v).mp
              ((Finset.mem_toList (s := G.neighborFinset x)).mp hmem))
          · obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp
              ((Finset.mem_toList (s := G.neighborFinset x)).mpr
                ((G.mem_neighborFinset x v).mpr hadj))
            exact hv2 ⟨j, hj.1⟩ hj.1 hj.2.symm
        have hcomp_res : mappedGreedyIndep G (· ∈ residualVerts G x) σ =
            (mappedGreedyIndep G' (Q wList.length) τ).map
              ⟨Subtype.val, Subtype.val_injective⟩ := by
          have hc := mappedGreedyIndep_comp G (· ≠ x) (Q wList.length) (· ∈ residualVerts G x)
            hres_iff σ
          rw [htau] at hc
          exact hc
        have hcomp_ne : mappedGreedyIndep G (· ≠ x) σ =
            (randomGreedyIndepSet G' τ).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          dsimp only [mappedGreedyIndep]
          rw [htau]
        have hfirst : randomGreedyIndepSet G σ =
            insert x (mappedGreedyIndep G (· ∈ residualVerts G x) σ) := by
          have hf := randomGreedyIndepSet_of_first G σ h0
          dsimp only [mappedGreedyIndep]
          rw [residualGraph_def] at hf
          exact hf
        have h1 : (randomGreedyIndepSet G σ ∆
            mappedGreedyIndep G (· ∈ residualVerts G x) σ).card ≤ 1 := by
          rw [hfirst]
          have hle := card_symmDiff_insert_left_le x
            (mappedGreedyIndep G (· ∈ residualVerts G x) σ)
            (mappedGreedyIndep G (· ∈ residualVerts G x) σ)
          simpa using hle
        have h2 : (mappedGreedyIndep G (· ∈ residualVerts G x) σ ∆
            mappedGreedyIndep G (· ≠ x) σ).card =
            (mappedGreedyIndep G' (Q 0) τ ∆ mappedGreedyIndep G' (Q wList.length) τ).card := by
          rw [hcomp_res, hcomp_ne, hQ0, symmDiff_comm]
          exact card_map_symmDiff ⟨Subtype.val, Subtype.val_injective⟩ _ _
        exact (card_symmDiff_triangle _ _ _).trans (Nat.add_le_add h1 (le_of_eq h2))
      refine (Finset.sum_le_sum fun τ _ ↦ hpt_x τ).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_equiv (Fintype.equivFin V'), nsmul_eq_mul, mul_one]
      have htot := Nat.add_le_add_left hchain_d (Fintype.card V').factorial
      have hmul : (Fintype.card V').factorial + wList.length * (Fintype.card V').factorial =
          (1 + G.degree x) * (Fintype.card V').factorial := by
        rw [hd_eq, one_add_mul]
      exact htot.trans_eq hmul
    let s₁ : Finset V := G.neighborFinset x
    let s₂ : Finset V := Finset.univ.filter (· ∈ residualVerts G x)
    let s₃ : Finset V := {x}
    have hdisj12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (Finset.mem_filter.mp hu2).2.2 ((G.mem_neighborFinset x u).mp hu1)
    have hdisj123 : Disjoint (s₁ ∪ s₂) s₃ := Finset.disjoint_singleton_right.mpr fun hu ↦ by
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp hu1)
      · exact (Finset.mem_filter.mp hu2).2.1 rfl
    have hunion : (s₁ ∪ s₂) ∪ s₃ = Finset.univ := by
      ext u
      dsimp only [s₁, s₂, s₃]
      simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
        mem_residualVerts_iff, Finset.mem_singleton, true_and]
      tauto
    let g : V → ℕ := fun u ↦
      ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0),
        (randomGreedyIndepSet G σ ∆ mappedGreedyIndep G (· ≠ x) σ).card
    have hsum_V : ∑ u : V, g u = ∑ u ∈ s₁, g u + ∑ u ∈ s₂, g u + g x := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ x)]
      have hcompl : Finset.univ.erase x = s₁ ∪ s₂ := by
        ext u
        dsimp only [s₁, s₂]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          mem_neighborFinset, Finset.mem_filter, mem_residualVerts_iff]
        by_cases h : G.Adj x u
        · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ (G.ne_of_adj h).symm⟩
        · simp [h]
      rw [hcompl, Finset.sum_union hdisj12]
      ring
    have hs₁_zero : ∑ u ∈ s₁, g u = 0 := Finset.sum_eq_zero fun u hu ↦ hfib_adj u hu
    have hfact_eq : ∀ u : V, (Fintype.card {v : V // v ≠ u}).factorial =
        (Fintype.card {v : V // v ≠ x}).factorial := fun u ↦ by
      congr 1
      have h1 := card_ne_add_one' u
      have h2 := card_ne_add_one' x
      omega
    have hs₂_le : ∑ u ∈ s₂, g u ≤
        s₂.card * (Fintype.card {v : V // v ≠ x}).factorial := by
      have hle : ∑ u ∈ s₂, g u ≤ ∑ _u ∈ s₂, (Fintype.card {v : V // v ≠ x}).factorial :=
        Finset.sum_le_sum fun u hu ↦ (hfib_res u hu).trans_eq (hfact_eq u)
      simpa [nsmul_eq_mul] using hle
    have hcard_s2 : s₂.card = Fintype.card {v : V // v ≠ x} - G.degree x := by
      have h1 : s₁.card = G.degree x := G.card_neighborFinset_eq_degree x
      have h3 : s₃.card = 1 := Finset.card_singleton x
      have htot : (s₁ ∪ s₂).card + s₃.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj123, hunion, Finset.card_univ]
      rw [Finset.card_union_of_disjoint hdisj12, h1, h3] at htot
      have hne := card_ne_add_one' x
      omega
    have hdeg_le : G.degree x ≤ Fintype.card {v : V // v ≠ x} := by
      have h1 : s₁.card = G.degree x := G.card_neighborFinset_eq_degree x
      have hsub : s₁ ⊆ Finset.univ.filter (· ≠ x) := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          (G.ne_of_adj ((G.mem_neighborFinset x u).mp hu)).symm⟩
      have hle := Finset.card_le_card hsub
      rw [h1, ← Fintype.card_subtype] at hle
      exact hle
    rw [hpart, hsum_V, hs₁_zero, zero_add]
    refine (Nat.add_le_add hs₂_le hfib_x).trans ?_
    rw [hcard_s2, ← add_mul]
    have hadd_eq : (Fintype.card {v : V // v ≠ x} - G.degree x) + (1 + G.degree x) =
        Fintype.card V := by
      have hne := card_ne_add_one' x
      omega
    rw [hadd_eq]
    have hne := card_ne_add_one' x
    have hsucc : (Fintype.card V).factorial =
        Fintype.card V * (Fintype.card {v : V // v ≠ x}).factorial := by
      conv_lhs => rw [← hne, Nat.factorial_succ, hne]
    exact hsucc.symm.le

/-- Censor-Hillel--Haramaty--Karnin expected vertex-deletion stability: deleting a single vertex `x`
changes `randomGreedyIndepSet G σ` by at most `1` vertex in expectation over a uniformly random
linear ordering `σ`. -/
theorem sum_card_symmDiff_randomGreedyIndepSet_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    ((Fintype.card V).factorial : ℝ)⁻¹ *
        ∑ σ : V ≃ Fin (Fintype.card V),
          ((randomGreedyIndepSet G σ ∆
            (randomGreedyIndepSet (G.induce {v : V | v ≠ x})
              (restrictOrdering (· ≠ x) σ)).map
              ⟨Subtype.val, Subtype.val_injective⟩).card : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnat : ∑ σ : V ≃ Fin (Fintype.card V),
      (randomGreedyIndepSet G σ ∆
        (randomGreedyIndepSet (G.induce {v : V | v ≠ x})
          (restrictOrdering (· ≠ x) σ)).map
          ⟨Subtype.val, Subtype.val_injective⟩).card ≤
      (Fintype.card V).factorial :=
    sum_card_symmDiff_aux (Fintype.card V) G x rfl
  have hsum : (∑ σ : V ≃ Fin (Fintype.card V),
      ((randomGreedyIndepSet G σ ∆
        (randomGreedyIndepSet (G.induce {v : V | v ≠ x})
          (restrictOrdering (· ≠ x) σ)).map
          ⟨Subtype.val, Subtype.val_injective⟩).card : ℝ)) ≤
      ((Fintype.card V).factorial : ℝ) := by
    exact_mod_cast hnat
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel₀ hpos.ne')

/-- Vertex-deletion stability for the expected greedy independent set size:
`|greedyIndepMean G - greedyIndepMean (G.induce {v : V | v ≠ x})| ≤ 1`. -/
theorem abs_greedyIndepMean_sub_erase_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    |greedyIndepMean G - greedyIndepMean (G.induce {v : V | v ≠ x})| ≤ 1 := by
  let N : ℝ := ((Fintype.card V).factorial : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmean_erase : greedyIndepMean (G.induce {v : V | v ≠ x}) =
      N⁻¹ * ∑ σ : V ≃ Fin (Fintype.card V),
        (((randomGreedyIndepSet (G.induce {v : V | v ≠ x})
          (restrictOrdering (· ≠ x) σ)).map
          ⟨Subtype.val, Subtype.val_injective⟩).card : ℝ) := by
    let eRefl : G.induce {v : V | v ≠ x} ≃g G.induce {v : V | v ≠ x} :=
      { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
    have hiso : greedyIndepMean (G.induce {v : V | v ≠ x}) =
        @greedyIndepMean {v : V // v ≠ x} (Subtype.fintype (· ≠ x))
          (G.induce {v : V | v ≠ x}) := eRefl.greedyIndepMean_eq
    rw [hiso, @greedyIndepMean_eq_sum {v : V // v ≠ x} (Subtype.fintype (· ≠ x))
      Subtype.instDecidableEq (G.induce {v : V | v ≠ x})]
    have hsum := sum_restrictOrdering_eq (· ≠ x)
      (fun τ : {v : V // v ≠ x} ≃ Fin (Fintype.card {v : V // v ≠ x}) ↦
        ((randomGreedyIndepSet (G.induce {v : V | v ≠ x}) τ).card : ℝ))
    rw [← hsum]
    refine congrArg (N⁻¹ * ·) (Finset.sum_congr rfl fun σ _ ↦ ?_)
    rw [Finset.card_map]
  rw [greedyIndepMean_eq_sum, hmean_erase, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hN_pos)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr hN_pos.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
    abs_sub_card_le_card_symmDiff (randomGreedyIndepSet G σ) _)
    (inv_nonneg.mpr hN_pos.le)).trans ?_
  exact sum_card_symmDiff_randomGreedyIndepSet_le G x

private lemma abs_greedyIndepMean_induce_sub_of_subset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S T : Finset V} (hTS : T ⊆ S) :
    |greedyIndepMean (G.induce (S : Set V)) - greedyIndepMean (G.induce (T : Set V))| ≤
      ((S \ T).card : ℝ) := by
  have key : ∀ k : ℕ, ∀ S : Finset V, T ⊆ S → (S \ T).card = k →
      |greedyIndepMean (G.induce (S : Set V)) - greedyIndepMean (G.induce (T : Set V))| ≤
        (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro S hTS hk
      have hsdiff : S \ T = ∅ := Finset.card_eq_zero.mp hk
      have hST : S = T := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff) hTS
      subst hST
      simp
    | succ k ih =>
      intro S hTS hk
      have hne : (S \ T).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
      let S' := S.erase x
      have hTS' : T ⊆ S' := fun y hyT ↦
        Finset.mem_erase.mpr ⟨fun hyx ↦ hxT (hyx ▸ hyT), hTS hyT⟩
      have hk' : (S' \ T).card = k := by
        have h1 : S' \ T = (S \ T).erase x := by
          ext y
          simp only [S', Finset.mem_sdiff, Finset.mem_erase]
          tauto
        rw [h1, Finset.card_erase_of_mem hx, hk]
        omega
      let xS : (S : Set V) := ⟨x, hxS⟩
      have h1 : |greedyIndepMean (G.induce (S : Set V)) -
          greedyIndepMean ((G.induce (S : Set V)).induce {v : (S : Set V) | v ≠ xS})| ≤ 1 :=
        abs_greedyIndepMean_sub_erase_le_one (G.induce (S : Set V)) xS
      let e : (G.induce (S : Set V)).induce {v : (S : Set V) | v ≠ xS} ≃g
          G.induce (S' : Set V) :=
        { toFun := fun v ↦ ⟨v.val.val, Finset.mem_erase.mpr
            ⟨fun h ↦ v.property (Subtype.ext h), v.val.property⟩⟩
          invFun := fun v ↦ ⟨⟨v.val, (Finset.mem_erase.mp v.property).2⟩,
            fun h ↦ (Finset.mem_erase.mp v.property).1 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      rw [e.greedyIndepMean_eq] at h1
      have h2 := ih S' hTS' hk'
      have htri := abs_sub_le (greedyIndepMean (G.induce (S : Set V)))
        (greedyIndepMean (G.induce (S' : Set V))) (greedyIndepMean (G.induce (T : Set V)))
      have hadd := add_le_add h1 h2
      rw [Nat.cast_succ, add_comm (k : ℝ) 1]
      exact htri.trans hadd
  exact key (S \ T).card S hTS rfl

/-- Induced-subgraph Lipschitz bound for `greedyIndepMean`: for any two vertex subsets
`A, B : Finset V`,
`|greedyIndepMean (G.induce A) - greedyIndepMean (G.induce B)| ≤ (A ∆ B).card`. -/
theorem abs_greedyIndepMean_induce_sub_le_card_symmDiff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) :
    |greedyIndepMean (G.induce (A : Set V)) - greedyIndepMean (G.induce (B : Set V))| ≤
      ((A ∆ B).card : ℝ) := by
  have h1 := abs_greedyIndepMean_induce_sub_of_subset G
    (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have h2 := abs_greedyIndepMean_induce_sub_of_subset G
    (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  rw [abs_sub_comm] at h2
  have htri := abs_sub_le (greedyIndepMean (G.induce (A : Set V)))
    (greedyIndepMean (G.induce ((A ∩ B : Finset V) : Set V)))
    (greedyIndepMean (G.induce (B : Set V)))
  have hcard : ((A \ (A ∩ B)).card : ℝ) + ((B \ (A ∩ B)).card : ℝ) = ((A ∆ B).card : ℝ) := by
    have hA : A \ (A ∩ B) = A \ B := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hB : B \ (A ∩ B) = B \ A := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisj : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
      (Finset.mem_sdiff.mp hz2).2 (Finset.mem_sdiff.mp hz1).1
    rw [hA, hB, Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  exact (htri.trans (add_le_add h1 h2)).trans_eq hcard

/-- Deleting the open neighborhood of `x` leaves `x` isolated, so
`greedyIndepMean (G.induce {v : V | ¬G.Adj x v}) = 1 + greedyIndepMean (residualGraph G x)`. -/
theorem greedyIndepMean_sub_neighborSet_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    greedyIndepMean (G.induce {v : V | ¬G.Adj x v}) =
      1 + greedyIndepMean (residualGraph G x) := by
  classical
  let H := G.induce {v : V | ¬G.Adj x v}
  let eH : G.induce {v : V | ¬G.Adj x v} ≃g H :=
    { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
  have h1 : greedyIndepMean (G.induce {v : V | ¬G.Adj x v}) = greedyIndepMean H :=
    eH.greedyIndepMean_eq
  rw [h1]
  let x' : {v : V // ¬G.Adj x v} := ⟨x, G.loopless.irrefl x⟩
  have hiso_x : ∀ w : {v : V // ¬G.Adj x v}, ¬H.Adj x' w := fun w hadj ↦ w.property hadj
  rw [greedyIndepMean_of_isIsolated H hiso_x]
  let e : H.induce {v : {v : V // ¬G.Adj x v} | v ≠ x'} ≃g residualGraph G x :=
    { toFun := fun w ↦ ⟨w.val.val, fun h ↦ w.property (Subtype.ext h), w.val.property⟩
      invFun := fun w ↦ ⟨⟨w.val, w.property.2⟩, fun h ↦ w.property.1 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact congrArg (1 + ·) e.greedyIndepMean_eq

/-- Elementary neighborhood-deletion bias bound:
`|greedyIndepMean G - (1 + greedyIndepMean (residualGraph G x))| ≤ G.degree x`. -/
theorem abs_greedyIndepMean_sub_one_sub_residual_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    |greedyIndepMean G - (1 + greedyIndepMean (residualGraph G x))| ≤ (G.degree x : ℝ) := by
  classical
  rw [← greedyIndepMean_sub_neighborSet_eq G x]
  let A : Finset V := Finset.univ
  let B : Finset V := Finset.univ \ G.neighborFinset x
  let eA : G ≃g G.induce (A : Set V) :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let eB : G.induce {v : V | ¬G.Adj x v} ≃g G.induce (B : Set V) :=
    { toFun := fun v ↦ ⟨v.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.val,
        fun h ↦ v.property ((G.mem_neighborFinset x v.val).mp h)⟩⟩
      invFun := fun v ↦ ⟨v.val, fun h ↦ (Finset.mem_sdiff.mp v.property).2
        ((G.mem_neighborFinset x v.val).mpr h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [eA.greedyIndepMean_eq, eB.greedyIndepMean_eq]
  have hsymm : A ∆ B = G.neighborFinset x := by
    ext v
    simp only [A, B, Finset.mem_symmDiff, Finset.mem_univ, Finset.mem_sdiff, true_and, not_not]
    tauto
  have hle := abs_greedyIndepMean_induce_sub_le_card_symmDiff G A B
  rw [hsymm, G.card_neighborFinset_eq_degree x] at hle
  exact hle

end DeletionStability

end SimpleGraph

end
