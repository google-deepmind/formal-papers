module

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Walk-Power Inequalities for Finite Simple Graphs

This module develops normalized walk-count power inequalities for finite simple graphs
`G : SimpleGraph V`, relating the average walk counts `G.adjWalkCount m / Fintype.card V` across
different walk lengths `1 ≤ ℓ ≤ k`:

1. **Even-target theorem under standard Lean axioms (`SimpleGraph.walkCount_rpow_le_of_even`)**:
   complete spectral proof of the `Even k` case via the main-angle moment expansion
   `SimpleGraph.adjWalkCount_cast_eq_sum_mainAngleWeight` and the weighted power-mean inequality
   `Real.rpow_arith_mean_le_arith_mean_rpow` (Erdős and Simonovits 1982).
2. **Blakley–Roy theorem and `ℓ = 1` base case under standard Lean axioms
   (`SimpleGraph.dotProduct_adjMatrix_mulVec_pow_le`, `SimpleGraph.walkCount_rpow_le_of_one`)**:
   complete proof for all `k ≥ 1` (both even and odd) that `(xᵀ A x) ^ k ≤ xᵀ A^k x` for every
   entrywise nonnegative unit vector `x`, specializing on the normalized all-ones vector to
   `(G.adjWalkCount 1 / |V|) ≤ (G.adjWalkCount k / |V|) ^ (1 / k)`.
3. **General walk-power inequality under standard Lean axioms
   (`SimpleGraph.walkCount_rpow_le_of_even_or_odd`)**: complete unconditional proof for every finite
   nonempty simple graph `G` and integers `1 ≤ ℓ ≤ k` with `Even k ∨ Odd ℓ` that
   `((G.adjWalkCount ℓ : ℝ) / |V|) ^ (1 / ℓ) ≤ ((G.adjWalkCount k : ℝ) / |V|) ^ (1 / k)`
   (Erdős–Simonovits 1982 for even `k`; Sağlam 2018 for odd `ℓ` and odd `k`), proved via a
   telescoping Hölder walk-power step `ℓ ↦ ℓ + 2` together with its odd-`ℓ` specialization and
   radical-free natural-number power form.
4. **Complete bipartite walk formulas and parity-sharpness counterexample
   (`SimpleGraph.not_walkCount_rpow_le_star_one_ten`)**: exact walk-count formulas on
   `completeBipartiteGraph U W` and refutation of the walk-power inequality when `ℓ = 2` (even)
   and `k = 3` (odd) on the star `K_{1,10}` under standard Lean axioms.

## Main declarations

- `SimpleGraph.walkCount_rpow_le_of_even_or_odd`, `SimpleGraph.walkCount_rpow_le_of_odd`,
  `SimpleGraph.adjWalkCount_pow_le_mul_card_pow_of_even_or_odd`: general Erdős–Simonovits / Sağlam
  walk-power inequalities proved unconditionally under standard Lean axioms.
- `SimpleGraph.walkCount_rpow_le_of_even`,
  `SimpleGraph.adjWalkCount_pow_le_mul_card_pow_of_even`: theorems proved under standard Lean
  axioms for `Even k`.
- `SimpleGraph.dotProduct_adjMatrix_mulVec_pow_le`, `SimpleGraph.walkCount_rpow_le_of_one`,
  `SimpleGraph.adjWalkCount_pow_le_mul_card_pow_of_one`: Blakley–Roy and `ℓ = 1` theorems proved
  under standard Lean axioms for all `1 ≤ k`.
- `SimpleGraph.adjWalkCount_two_mul_succ_completeBipartiteGraph`,
  `SimpleGraph.adjWalkCount_two_mul_add_one_completeBipartiteGraph`,
  `SimpleGraph.not_walkCount_rpow_le_star_one_ten`: complete-bipartite walk formulas and
  parity-sharpness counterexample on `K_{1,10}` proved under standard Lean axioms.

## References

* Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko, *Phase Transition of Degenerate Turán Problems in
  \({p}\)-Norms*, arXiv:2411.15579 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Matrix

namespace SimpleGraph

private lemma nat_pow_le_mul_pow_of_rpow_div_le {a b n k ℓ : ℕ} (hn : 0 < n) (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k)
    (hle : ((a : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
      ((b : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) :
    a ^ k ≤ b ^ ℓ * n ^ (k - ℓ) := by
  have hk : 1 ≤ k := hℓ.trans hℓk
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / (n : ℝ) := by positivity
  have hb0 : (0 : ℝ) ≤ (b : ℝ) / (n : ℝ) := by positivity
  have hp := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) * (k : ℝ))
  have hlhs : (((a : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ((ℓ : ℝ) * (k : ℝ)) =
      ((a : ℝ) / (n : ℝ)) ^ k := by
    rw [← Real.rpow_mul ha0, show ((1 : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) * (k : ℝ)) = (k : ℝ) by
      field_simp [hℓR.ne'], Real.rpow_natCast]
  have hrhs : (((b : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ ((ℓ : ℝ) * (k : ℝ)) =
      ((b : ℝ) / (n : ℝ)) ^ ℓ := by
    rw [← Real.rpow_mul hb0, show ((1 : ℝ) / (k : ℝ)) * ((ℓ : ℝ) * (k : ℝ)) = (ℓ : ℝ) by
      field_simp [hkR.ne'], Real.rpow_natCast]
  rw [hlhs, hrhs, div_pow, div_pow, div_le_div_iff₀ (pow_pos hnR k) (pow_pos hnR ℓ)] at hp
  have hnk : (n : ℝ) ^ k = (n : ℝ) ^ ℓ * (n : ℝ) ^ (k - ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hℓk]
  have hmul : (a : ℝ) ^ k * (n : ℝ) ^ ℓ ≤ ((b : ℝ) ^ ℓ * (n : ℝ) ^ (k - ℓ)) * (n : ℝ) ^ ℓ := by
    calc (a : ℝ) ^ k * (n : ℝ) ^ ℓ ≤ (b : ℝ) ^ ℓ * (n : ℝ) ^ k := hp
      _ = ((b : ℝ) ^ ℓ * (n : ℝ) ^ (k - ℓ)) * (n : ℝ) ^ ℓ := by rw [hnk]; ring
  have hreal : (a : ℝ) ^ k ≤ (b : ℝ) ^ ℓ * (n : ℝ) ^ (k - ℓ) :=
    le_of_mul_le_mul_right hmul (pow_pos hnR ℓ)
  exact_mod_cast hreal

/-! ### 2. Erdős–Simonovits even-target theorem under standard Lean axioms -/

section EvenTarget

/-- **Erdős–Simonovits Even Walk-Power Inequality** (Erdős–Simonovits 1982, *Combinatorica* 2(3),
275–288): for every finite nonempty simple graph `G` and integers `1 ≤ ℓ ≤ k` with `Even k`,
`((G.adjWalkCount ℓ : ℝ) / |V|) ^ (1 / ℓ) ≤ ((G.adjWalkCount k : ℝ) / |V|) ^ (1 / k)`, proved
under standard Lean axioms via the spectral main-angle moment decomposition and Jensen's power-mean
inequality. -/
theorem walkCount_rpow_le_of_even {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (heven : Even k) :
    ((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
      ((G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk : 1 ≤ k := hℓ.trans hℓk
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let S : Finset ℝ := G.spectrumMultiset.toFinset
  let w : ℝ → ℝ := fun μ ↦ G.mainAngleWeight μ / (Fintype.card V : ℝ)
  let z : ℝ → ℝ := fun μ ↦ |μ| ^ ℓ
  have hw_nonneg : ∀ μ ∈ S, 0 ≤ w μ := fun μ _ ↦
    div_nonneg (G.mainAngleWeight_nonneg μ) hnR.le
  have hw_sum : ∑ μ ∈ S, w μ = 1 := by
    simp only [w, ← Finset.sum_div, S, G.sum_mainAngleWeight_eq_card, div_self hnR.ne']
  have hz_nonneg : ∀ μ ∈ S, 0 ≤ z μ := fun μ _ ↦ pow_nonneg (abs_nonneg μ) ℓ
  have hp_ge : (1 : ℝ) ≤ (k : ℝ) / (ℓ : ℝ) :=
    (one_le_div hℓR).mpr (by exact_mod_cast hℓk)
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow S w z hw_nonneg hw_sum hz_nonneg hp_ge
  have hlhs_le : (G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ) ≤ ∑ μ ∈ S, w μ * z μ := by
    rw [G.adjWalkCount_cast_eq_sum_mainAngleWeight ℓ, Finset.sum_div]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    dsimp only [w, z]
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (G.mainAngleWeight_nonneg μ) hnR.le)
    exact le_trans (le_abs_self (μ ^ ℓ)) (by rw [abs_pow])
  have hrhs_eq : ∑ μ ∈ S, w μ * z μ ^ ((k : ℝ) / (ℓ : ℝ)) =
      (G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ) := by
    rw [G.adjWalkCount_cast_eq_sum_mainAngleWeight k, Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    dsimp only [w, z]
    have hpow : (|μ| ^ ℓ) ^ ((k : ℝ) / (ℓ : ℝ)) = μ ^ k := by
      rw [← Real.rpow_natCast |μ| ℓ, ← Real.rpow_mul (abs_nonneg μ),
        mul_div_cancel₀ _ hℓR.ne', Real.rpow_natCast, heven.pow_abs]
    rw [hpow, mul_div_right_comm]
  have hstep : ((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((k : ℝ) / (ℓ : ℝ)) ≤
      (G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ) := by
    calc ((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((k : ℝ) / (ℓ : ℝ))
        ≤ (∑ μ ∈ S, w μ * z μ) ^ ((k : ℝ) / (ℓ : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hlhs_le (by positivity)
      _ ≤ ∑ μ ∈ S, w μ * z μ ^ ((k : ℝ) / (ℓ : ℝ)) := hmean
      _ = (G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ) := hrhs_eq
  have h1k : ((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) =
      (((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((k : ℝ) / (ℓ : ℝ))) ^
        ((1 : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_mul (by positivity),
      show ((k : ℝ) / (ℓ : ℝ)) * ((1 : ℝ) / (k : ℝ)) = (1 : ℝ) / (ℓ : ℝ) by
        field_simp [hkR.ne']]
  rw [h1k]
  exact Real.rpow_le_rpow (by positivity) hstep (by positivity)

/-- Radical-free natural-number form of the even-target walk-power inequality, proved under
standard Lean axioms: for `1 ≤ ℓ ≤ k` with `Even k`,
`G.adjWalkCount ℓ ^ k ≤ G.adjWalkCount k ^ ℓ * Fintype.card V ^ (k - ℓ)`. -/
theorem adjWalkCount_pow_le_mul_card_pow_of_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (heven : Even k) :
    G.adjWalkCount ℓ ^ k ≤ G.adjWalkCount k ^ ℓ * Fintype.card V ^ (k - ℓ) := by
  by_cases hn : 0 < Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp hn
    exact nat_pow_le_mul_pow_of_rpow_div_le hn hℓ hℓk (G.walkCount_rpow_le_of_even hℓ hℓk heven)
  · have hk : 1 ≤ k := hℓ.trans hℓk
    have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    have h0 : G.adjWalkCount ℓ = 0 := by rw [G.adjWalkCount_def]; simp
    rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _

end EvenTarget

/-! ### 3. Blakley–Roy inequality and `ℓ = 1` theorem under standard Lean axioms -/

section BlakleyRoyAndOne

private lemma young_poly_nonneg {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) * a ^ (k - 1) * u ≤ u ^ k + ((k : ℝ) - 1) * a ^ k
  | 1, _ => by simp
  | k + 1, _ => by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · have ih := young_poly_nonneg ha hu k hk
      have hprod : 0 ≤ (u ^ k - a ^ k) * (u - a) := by
        rcases le_total a u with hau | hua
        · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hau k)) (sub_nonneg.mpr hau)
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_left₀ hu hua k)) (sub_nonpos.mpr hua)
      have ha_ih : (k : ℝ) * a ^ k * u ≤ a * u ^ k + ((k : ℝ) - 1) * a ^ (k + 1) := by
        have hmul := mul_le_mul_of_nonneg_left ih ha
        have hk1 : a * a ^ (k - 1) = a ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        calc (k : ℝ) * a ^ k * u = a * ((k : ℝ) * a ^ (k - 1) * u) := by
              rw [← hk1]; ring
          _ ≤ a * (u ^ k + ((k : ℝ) - 1) * a ^ k) := hmul
          _ = a * u ^ k + ((k : ℝ) - 1) * a ^ (k + 1) := by rw [pow_succ]; ring
      have hstep : u ^ (k + 1) + a ^ (k + 1) ≥ u ^ k * a + a ^ k * u := by
        have hexp : (u ^ k - a ^ k) * (u - a) =
            u ^ (k + 1) + a ^ (k + 1) - (u ^ k * a + a ^ k * u) := by
          simp only [pow_succ]; ring
        linarith
      push_cast
      linarith

private lemma adjMatrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    0 ≤ ((G.adjMatrix ℝ) ^ k) u v := by
  induction k generalizing u v with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (ih u w) (by simp only [adjMatrix_apply]; split_ifs <;> norm_num)

private lemma induce_adjMatrix_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Set V) [DecidablePred (· ∈ U)]
    (k : ℕ) (u v : U) :
    (((G.induce U).adjMatrix ℝ) ^ k) u v ≤ ((G.adjMatrix ℝ) ^ k) u.val v.val := by
  induction k generalizing u v with
  | zero =>
    by_cases h : u = v
    · subst h; simp
    · have h1 : u.val ≠ v.val := fun heq ↦ h (Subtype.ext heq)
      simp [h, h1]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    calc ∑ w : U, (((G.induce U).adjMatrix ℝ) ^ k) u w * (G.induce U).adjMatrix ℝ w v
        ≤ ∑ w : U, ((G.adjMatrix ℝ) ^ k) u.val w.val * G.adjMatrix ℝ w.val v.val := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hadj_eq : (G.induce U).adjMatrix ℝ w v = G.adjMatrix ℝ w.val v.val := by
            simp [adjMatrix_apply]
          rw [hadj_eq]
          exact mul_le_mul_of_nonneg_right (ih u w)
            (by simp only [adjMatrix_apply]; split_ifs <;> norm_num)
      _ = ∑ w ∈ Finset.univ.map emb, ((G.adjMatrix ℝ) ^ k) u.val w * G.adjMatrix ℝ w v.val := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ w : V, ((G.adjMatrix ℝ) ^ k) u.val w * G.adjMatrix ℝ w v.val := by
          refine Finset.sum_le_univ_sum_of_nonneg fun w ↦
            mul_nonneg (adjMatrix_pow_nonneg G k u.val w)
              (by simp only [adjMatrix_apply]; split_ifs <;> norm_num)

private lemma hasDerivAt_quadForm {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (x w : V → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x + t • w) ⬝ᵥ (M *ᵥ (x + t • w)))
      (2 * ((M *ᵥ x) ⬝ᵥ w)) 0 := by
  have hexp : (fun t : ℝ ↦ (x + t • w) ⬝ᵥ (M *ᵥ (x + t • w))) =
      fun t : ℝ ↦ x ⬝ᵥ (M *ᵥ x) + t * (2 * ((M *ᵥ x) ⬝ᵥ w)) +
        t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    ext t
    have hsym : x ⬝ᵥ (M *ᵥ w) = (M *ᵥ x) ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, dotProduct_comm w (M *ᵥ x)]
    ring
  rw [hexp]
  have h1 : HasDerivAt (fun t : ℝ ↦ x ⬝ᵥ (M *ᵥ x)) 0 0 := hasDerivAt_const 0 _
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (2 * ((M *ᵥ x) ⬝ᵥ w))) (1 * (2 * ((M *ᵥ x) ⬝ᵥ w))) 0 :=
    (hasDerivAt_id 0).mul_const _
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (w ⬝ᵥ (M *ᵥ w)))
      ((2 * (0 : ℝ) ^ (2 - 1) * 1) * (w ⬝ᵥ (M *ᵥ w))) 0 :=
    ((hasDerivAt_id 0).pow 2).mul_const _
  convert (h1.add h2).add h3 using 1
  ring

private lemma spectralProj_mulVec_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (k : ℕ) (x : V → ℝ) :
    G.spectralProj θ *ᵥ ((G.adjMatrix ℝ ^ k) *ᵥ x) = θ ^ k • (G.spectralProj θ *ᵥ x) := by
  have hcomm : G.spectralProj θ * (G.adjMatrix ℝ ^ k) = θ ^ k • G.spectralProj θ := by
    have ht := congrArg Matrix.transpose (G.adjMatrix_pow_mul_spectralProj θ k)
    rw [Matrix.transpose_mul, G.spectralProj_transpose, Matrix.transpose_pow,
      (G.isSymm_adjMatrix (α := ℝ)).eq, Matrix.transpose_smul, G.spectralProj_transpose] at ht
    exact ht
  rw [Matrix.mulVec_mulVec, hcomm, Matrix.smul_mulVec]

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sum_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (f : V → ℝ) (hf₀ : f v₀ = 0) :
    (∑ u : ({v₀}ᶜ : Set V), f u.val) = ∑ v : V, f v := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v₀), hf₀, add_zero]
  exact Finset.sum_bij (fun (u : ({v₀}ᶜ : Set V)) _ ↦ u.val)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_singleton_set {V : Type*} (v₀ : V) [Fintype ({v₀} : Set V)] :
    Fintype.card ({v₀} : Set V) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨v₀, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩

/-- **Blakley–Roy Inequality for Graph Adjacency Matrices** (Blakley–Roy 1965, *Proc. Amer. Math.
Soc.* 16, 1244–1245): for every finite simple graph `G`, integer `k ≥ 1`, and entrywise nonnegative
unit vector `x : V → ℝ` (`x ⬝ᵥ x = 1`), `(x ⬝ᵥ (A *ᵥ x)) ^ k ≤ x ⬝ᵥ (A ^ k *ᵥ x)` where
`A = G.adjMatrix ℝ`. -/
theorem dotProduct_adjMatrix_mulVec_pow_le.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hnorm : x ⬝ᵥ x = 1) :
    (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) ^ k ≤ x ⬝ᵥ ((G.adjMatrix ℝ ^ k) *ᵥ x) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ (H : SimpleGraph W) [DecidableRel H.Adj]
      {y : W → ℝ}, (∀ v, 0 ≤ y v) → y ⬝ᵥ y = 1 →
      (y ⬝ᵥ (H.adjMatrix ℝ *ᵥ y)) ^ k ≤ y ⬝ᵥ ((H.adjMatrix ℝ ^ k) *ᵥ y) from
    hmain (Fintype.card V) rfl G hx hnorm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ hcard G _ x₀ hx₀ hnorm₀
    have hVne : Nonempty V := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp [dotProduct] at hnorm₀
    let A : Matrix V V ℝ := G.adjMatrix ℝ
    let Spos : Set (V → ℝ) := (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {y | y ⬝ᵥ y = 1}
    have hmemS : ∀ {y : V → ℝ}, (∀ v, 0 ≤ y v) → y ⬝ᵥ y = 1 → y ∈ Spos := by
      intro y hy hyn
      refine ⟨fun v _ ↦ ⟨hy v, ?_⟩, hyn⟩
      have hsq : y v * y v ≤ 1 := by
        rw [← hyn, dotProduct]
        exact Finset.single_le_sum (fun u _ ↦ mul_self_nonneg (y u)) (Finset.mem_univ v)
      nlinarith [hy v]
    have hScomp : IsCompact Spos := by
      refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
      exact isClosed_eq
        (continuous_finset_sum_real _ fun v _ ↦ (continuous_apply v).mul (continuous_apply v))
        continuous_const
    let D : (V → ℝ) → ℝ := fun y ↦ (y ⬝ᵥ (A *ᵥ y)) ^ k - y ⬝ᵥ ((A ^ k) *ᵥ y)
    have hDcont : Continuous D := by
      have hquad : ∀ M : Matrix V V ℝ, Continuous (fun y : V → ℝ ↦ y ⬝ᵥ (M *ᵥ y)) := fun M ↦ by
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finset_sum_real _ fun u _ ↦
          (continuous_apply u).mul <| continuous_finset_sum_real _ fun v _ ↦
            continuous_const.mul (continuous_apply v)
      exact ((hquad A).pow k).sub (hquad (A ^ k))
    obtain ⟨xs, hxsS, hxsMax⟩ :=
      hScomp.exists_isMaxOn ⟨x₀, hmemS hx₀ hnorm₀⟩ hDcont.continuousOn
    suffices hDle : D xs ≤ 0 by
      have hx₀le : D x₀ ≤ 0 := (hxsMax (hmemS hx₀ hnorm₀)).trans hDle
      dsimp only [D, A] at hx₀le
      linarith
    by_contra hDpos
    push Not at hDpos
    have hxs_nonneg : ∀ v, 0 ≤ xs v := fun v ↦ (hxsS.1 v trivial).1
    have hxs_norm : xs ⬝ᵥ xs = 1 := hxsS.2
    -- Case 1: `xs` vanishes at some vertex `v₀`.
    by_cases hzero : ∃ v₀ : V, xs v₀ = 0
    · obtain ⟨v₀, hv₀⟩ := hzero
      let U : Set V := ({v₀}ᶜ : Set V)
      let y : U → ℝ := fun u ↦ xs u.val
      have hy_nonneg : ∀ u : U, 0 ≤ y u := fun u ↦ hxs_nonneg u.val
      have hy_norm : y ⬝ᵥ y = 1 := by
        simp only [dotProduct, y]
        rw [sum_compl_singleton v₀ (fun v ↦ xs v * xs v) (by simp [hv₀])]
        exact hxs_norm
      have hUcard : Fintype.card U < n := by
        have hn_pos : 0 < n := hcard ▸ Fintype.card_pos
        rw [Fintype.card_compl_set, card_singleton_set, hcard]
        omega
      have hih := ih (Fintype.card U) hUcard rfl (G.induce U) hy_nonneg hy_norm
      have h1eq : y ⬝ᵥ ((G.induce U).adjMatrix ℝ *ᵥ y) = xs ⬝ᵥ (A *ᵥ xs) := by
        simp only [dotProduct, Matrix.mulVec, y]
        have hinner : ∀ u : U, (∑ w : U, (G.induce U).adjMatrix ℝ u w * xs w.val) =
            ∑ w : V, A u.val w * xs w := fun u ↦ by
          have heq : (fun w : U ↦ (G.induce U).adjMatrix ℝ u w * xs w.val) =
              fun w : U ↦ A u.val w.val * xs w.val := by
            ext w; simp [A, adjMatrix_apply]
          rw [heq, sum_compl_singleton v₀ (fun w ↦ A u.val w * xs w) (by simp [hv₀])]
        simp_rw [hinner]
        exact sum_compl_singleton v₀ (fun u ↦ xs u * ∑ w : V, A u w * xs w) (by simp [hv₀])
      have hkle : y ⬝ᵥ (((G.induce U).adjMatrix ℝ ^ k) *ᵥ y) ≤ xs ⬝ᵥ ((A ^ k) *ᵥ xs) := by
        simp only [dotProduct, Matrix.mulVec]
        let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        calc ∑ u : U, y u * ∑ w : U, (((G.induce U).adjMatrix ℝ) ^ k) u w * y w
            ≤ ∑ u : U, xs u.val * ∑ w : V, ((A ^ k) u.val w) * xs w := by
              refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hy_nonneg u)
              calc ∑ w : U, (((G.induce U).adjMatrix ℝ) ^ k) u w * y w
                  ≤ ∑ w : U, ((A ^ k) u.val w.val) * xs w.val :=
                    Finset.sum_le_sum fun w _ ↦
                      mul_le_mul_of_nonneg_right (induce_adjMatrix_pow_le G U k u w) (hy_nonneg w)
                _ = ∑ w ∈ Finset.univ.map emb, ((A ^ k) u.val w) * xs w := by
                    rw [Finset.sum_map]; rfl
                _ ≤ ∑ w : V, ((A ^ k) u.val w) * xs w :=
                    Finset.sum_le_univ_sum_of_nonneg fun w ↦
                      mul_nonneg (adjMatrix_pow_nonneg G k u.val w) (hxs_nonneg w)
          _ = ∑ u ∈ Finset.univ.map emb, xs u * ∑ w : V, ((A ^ k) u w) * xs w := by
              rw [Finset.sum_map]; rfl
          _ ≤ ∑ u : V, xs u * ∑ w : V, ((A ^ k) u w) * xs w :=
              Finset.sum_le_univ_sum_of_nonneg fun u ↦
                mul_nonneg (hxs_nonneg u) <| Finset.sum_nonneg fun w _ ↦
                  mul_nonneg (adjMatrix_pow_nonneg G k u w) (hxs_nonneg w)
      rw [h1eq] at hih
      have : D xs ≤ 0 := by dsimp only [D]; linarith
      linarith
    -- Case 2: `xs v > 0` for every `v : V`.
    push Not at hzero
    have hxs_pos : ∀ v : V, 0 < xs v := fun v ↦
      lt_of_le_of_ne (hxs_nonneg v) (Ne.symm (hzero v))
    let a : ℝ := xs ⬝ᵥ (A *ᵥ xs)
    let b : ℝ := xs ⬝ᵥ ((A ^ k) *ᵥ xs)
    have hb_nonneg : 0 ≤ b := by
      dsimp only [b, dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hxs_nonneg u) <|
        Finset.sum_nonneg fun w _ ↦ mul_nonneg (adjMatrix_pow_nonneg G k u w) (hxs_nonneg w)
    have ha_nonneg : 0 ≤ a := by
      dsimp only [a, dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hxs_nonneg u) <|
        Finset.sum_nonneg fun w _ ↦ mul_nonneg
          (by simp [A, adjMatrix_apply]; split_ifs <;> norm_num) (hxs_nonneg w)
    have hak_gt_b : b < a ^ k := by dsimp only [D] at hDpos; linarith
    have ha_pos : 0 < a := by
      by_contra ha0
      have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha_nonneg
      rw [ha_eq, zero_pow (by omega)] at hak_gt_b
      linarith
    have hAsym : A.IsSymm := G.isSymm_adjMatrix
    have hAksym : (A ^ k).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_pow, hAsym.eq]
    have horth : ∀ w : V → ℝ, xs ⬝ᵥ w = 0 →
        ((k : ℝ) * a ^ (k - 1)) * ((A *ᵥ xs) ⬝ᵥ w) - (((A ^ k) *ᵥ xs) ⬝ᵥ w) = 0 := by
      intro w hw
      let p : ℝ → ℝ := fun t ↦
        ((xs + t • w) ⬝ᵥ (xs + t • w)) ^ k * D xs -
          ((xs + t • w) ⬝ᵥ (A *ᵥ (xs + t • w))) ^ k +
          ((xs + t • w) ⬝ᵥ (xs + t • w)) ^ (k - 1) *
            ((xs + t • w) ⬝ᵥ ((A ^ k) *ᵥ (xs + t • w)))
      have hp0 : p 0 = 0 := by simp [p, D, hxs_norm]
      have hopen : IsOpen {t : ℝ | ∀ v : V, 0 < xs v + t * w v} := by
        rw [show {t : ℝ | ∀ v : V, 0 < xs v + t * w v} =
            ⋂ v : V, {t : ℝ | 0 < xs v + t * w v} by ext t; simp]
        exact isOpen_iInter_of_finite fun v ↦
          isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      have h0mem : (0 : ℝ) ∈ {t : ℝ | ∀ v : V, 0 < xs v + t * w v} := by
        simp [hxs_pos]
      have hmin : IsLocalMin p 0 := by
        refine Filter.eventually_of_mem (hopen.mem_nhds h0mem) fun t ht ↦ ?_
        rw [hp0]
        let y : V → ℝ := xs + t • w
        have hy_pos : ∀ v, 0 < y v := ht
        have hyy_pos : 0 < y ⬝ᵥ y := by
          obtain ⟨v₀⟩ := hVne
          rw [dotProduct]
          exact lt_of_lt_of_le (mul_pos (hy_pos v₀) (hy_pos v₀)) <|
            Finset.single_le_sum (fun u _ ↦ mul_self_nonneg (y u)) (Finset.mem_univ v₀)
        let r : ℝ := Real.sqrt (y ⬝ᵥ y)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hyy_pos
        have hr_sq : r ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hyy_pos.le
        let yn : V → ℝ := r⁻¹ • y
        have hyn_mem : yn ∈ Spos := by
          refine hmemS (fun v ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hy_pos v).le) ?_
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr_sq]
          field_simp [hr_pos.ne']
        have hDyn : D yn ≤ D xs := hxsMax hyn_mem
        have hqA : yn ⬝ᵥ (A *ᵥ yn) = (r ^ 2)⁻¹ * (y ⬝ᵥ (A *ᵥ y)) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
        have hqAk : yn ⬝ᵥ ((A ^ k) *ᵥ yn) = (r ^ 2)⁻¹ * (y ⬝ᵥ ((A ^ k) *ᵥ y)) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
        have h1 : (y ⬝ᵥ y) ^ k * (((y ⬝ᵥ y) ^ k)⁻¹ * (y ⬝ᵥ (A *ᵥ y)) ^ k) =
            (y ⬝ᵥ (A *ᵥ y)) ^ k := by field_simp [hyy_pos.ne']
        have h2 : (y ⬝ᵥ y) ^ k * ((y ⬝ᵥ y)⁻¹ * (y ⬝ᵥ ((A ^ k) *ᵥ y))) =
            (y ⬝ᵥ y) ^ (k - 1) * (y ⬝ᵥ ((A ^ k) *ᵥ y)) := by
          have hpow : (y ⬝ᵥ y) ^ k = (y ⬝ᵥ y) ^ (k - 1) * (y ⬝ᵥ y) := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [hpow]; field_simp [hyy_pos.ne']
        have hmul : (y ⬝ᵥ y) ^ k * D yn ≤ (y ⬝ᵥ y) ^ k * D xs :=
          mul_le_mul_of_nonneg_left hDyn (pow_nonneg hyy_pos.le k)
        dsimp only [D] at hmul
        rw [hqA, hqAk, hr_sq, mul_pow, inv_pow, mul_sub, h1, h2] at hmul
        dsimp only [p, y] at hmul ⊢
        linarith
      have hdI : HasDerivAt (fun t : ℝ ↦ (xs + t • w) ⬝ᵥ (xs + t • w)) 0 0 := by
        have h := hasDerivAt_quadForm (Matrix.isSymm_one (n := V) (α := ℝ)) xs w
        simpa [Matrix.one_mulVec, hw] using h
      have hdA : HasDerivAt (fun t : ℝ ↦ (xs + t • w) ⬝ᵥ (A *ᵥ (xs + t • w)))
          (2 * ((A *ᵥ xs) ⬝ᵥ w)) 0 := hasDerivAt_quadForm hAsym xs w
      have hdAk : HasDerivAt (fun t : ℝ ↦ (xs + t • w) ⬝ᵥ ((A ^ k) *ᵥ (xs + t • w)))
          (2 * (((A ^ k) *ᵥ xs) ⬝ᵥ w)) 0 := hasDerivAt_quadForm hAksym xs w
      have hd1 := (hdI.pow k).mul_const (D xs)
      have hd2 := hdA.pow k
      have hd3 := (hdI.pow (k - 1)).mul hdAk
      have hdp := (hd1.sub hd2).add hd3
      have hzero_deriv := hmin.hasDerivAt_eq_zero hdp
      simp only [Pi.pow_apply, zero_smul, add_zero, hxs_norm, one_pow, one_mul, mul_zero,
        zero_mul, zero_add, zero_sub] at hzero_deriv
      dsimp only [a] at *
      linarith
    have heq_vec : (A ^ k) *ᵥ xs =
        ((k : ℝ) * a ^ (k - 1)) • (A *ᵥ xs) - ((k : ℝ) * a ^ k - b) • xs := by
      let u_vec : V → ℝ :=
        ((k : ℝ) * a ^ (k - 1)) • (A *ᵥ xs) - (A ^ k) *ᵥ xs - ((k : ℝ) * a ^ k - b) • xs
      have hu_xs : xs ⬝ᵥ u_vec = 0 := by
        simp only [u_vec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxs_norm, mul_one]
        change (k : ℝ) * a ^ (k - 1) * a - b - ((k : ℝ) * a ^ k - b) = 0
        have hak : a ^ (k - 1) * a = a ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [mul_assoc, hak]; ring
      have hu_orth : u_vec ⬝ᵥ u_vec = 0 := by
        calc u_vec ⬝ᵥ u_vec
            = (((k : ℝ) * a ^ (k - 1)) • (A *ᵥ xs) - (A ^ k) *ᵥ xs -
                ((k : ℝ) * a ^ k - b) • xs) ⬝ᵥ u_vec := rfl
          _ = ((k : ℝ) * a ^ (k - 1)) * ((A *ᵥ xs) ⬝ᵥ u_vec) - ((A ^ k) *ᵥ xs) ⬝ᵥ u_vec -
                ((k : ℝ) * a ^ k - b) * (xs ⬝ᵥ u_vec) := by
                simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
          _ = 0 := by rw [hu_xs, mul_zero, sub_zero]; exact horth u_vec hu_xs
      have hu_zero : u_vec = 0 := by
        rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ mul_self_nonneg _)] at hu_orth
        ext v
        exact mul_self_eq_zero.mp (hu_orth v (Finset.mem_univ v))
      ext v
      have hv := congrFun hu_zero v
      simp only [u_vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
      linarith
    -- Apply every spectral projection `G.spectralProj θ` to `heq_vec`.
    let R : Finset ℝ := ((G.adjMatrix ℝ).charpoly).roots.toFinset
    have hneg_eig : ∀ θ ∈ R, G.spectralProj θ *ᵥ xs ≠ 0 → θ < 0 := by
      intro θ _ hne
      have hp := congrArg (G.spectralProj θ *ᵥ ·) heq_vec
      have hA1 : G.spectralProj θ *ᵥ (A *ᵥ xs) = θ • (G.spectralProj θ *ᵥ xs) := by
        simpa [A] using spectralProj_mulVec_adjMatrix_pow G θ 1 xs
      have hAk : G.spectralProj θ *ᵥ ((A ^ k) *ᵥ xs) = θ ^ k • (G.spectralProj θ *ᵥ xs) :=
        spectralProj_mulVec_adjMatrix_pow G θ k xs
      rw [hAk, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hA1, smul_smul] at hp
      by_contra hθ_nonneg
      push Not at hθ_nonneg
      have hyoung := young_poly_nonneg ha_pos.le hθ_nonneg k hk
      have hstrict : (k : ℝ) * a ^ (k - 1) * θ < θ ^ k + ((k : ℝ) * a ^ k - b) := by linarith
      have hdiff : (θ ^ k + ((k : ℝ) * a ^ k - b) - (k : ℝ) * a ^ (k - 1) * θ) •
          (G.spectralProj θ *ᵥ xs) = 0 := by
        ext v
        have hv := congrFun hp v
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
        linarith
      rcases smul_eq_zero.mp hdiff with hsc | hvec
      · linarith
      · exact hne hvec
    have ha_le_zero : a ≤ 0 := by
      have hexp : a = ∑ θ ∈ R,
          θ * ((G.spectralProj θ *ᵥ xs) ⬝ᵥ (G.spectralProj θ *ᵥ xs)) := by
        dsimp only [a, A]
        rw [← G.sum_smul_spectralProj_eq_adjMatrix, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1
        conv_lhs => rw [← G.spectralProj_mul_self θ, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.spectralProj_transpose]
      rw [hexp]
      refine Finset.sum_nonpos fun θ hθ ↦ ?_
      by_cases h0 : G.spectralProj θ *ᵥ xs = 0
      · simp [h0]
      · have hnorm_nonneg : 0 ≤ (G.spectralProj θ *ᵥ xs) ⬝ᵥ (G.spectralProj θ *ᵥ xs) := by
          rw [dotProduct]
          exact Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _
        exact mul_nonpos_of_nonpos_of_nonneg (hneg_eig θ hθ h0).le hnorm_nonneg
    linarith

/-- **Walk-Power Inequality at `ℓ = 1`** (Blakley–Roy 1965): for every finite nonempty simple graph
`G` and every integer `1 ≤ k`,
`(G.adjWalkCount 1 : ℝ) / |V| ≤ ((G.adjWalkCount k : ℝ) / |V|) ^ (1 / k)`, proved unconditionally
under standard Lean axioms. -/
theorem walkCount_rpow_le_of_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (G.adjWalkCount 1 : ℝ) / (Fintype.card V : ℝ) ≤
      ((G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹
  let x : V → ℝ := fun _ ↦ c
  have hx_nonneg : ∀ v : V, 0 ≤ x v := fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc_sq : c * c = (Fintype.card V : ℝ)⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, Real.mul_self_sqrt hnR.le]
  have hx_norm : x ⬝ᵥ x = 1 := by
    simp only [x, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc_sq,
      mul_inv_cancel₀ hnR.ne']
  have hquad : ∀ m : ℕ, x ⬝ᵥ ((G.adjMatrix ℝ ^ m) *ᵥ x) =
      (G.adjWalkCount m : ℝ) / (Fintype.card V : ℝ) := by
    intro m
    have hx_eq : x = c • (1 : V → ℝ) := by ext; simp [x]
    rw [hx_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← G.adjWalkCount_cast_eq_dotProduct ℝ m, ← mul_assoc, hc_sq, inv_mul_eq_div]
  have hbr := G.dotProduct_adjMatrix_mulVec_pow_le hk hx_nonneg hx_norm
  have h1 := hquad 1
  rw [pow_one] at h1
  rw [h1, hquad k] at hbr
  have hp := Real.rpow_le_rpow (by positivity) hbr (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hkR.ne',
    Real.rpow_one] at hp

/-- Radical-free natural-number form of the `ℓ = 1` walk-power inequality under standard Lean
axioms: for every finite simple graph `G` and `1 ≤ k`,
`G.adjWalkCount 1 ^ k ≤ G.adjWalkCount k * Fintype.card V ^ (k - 1)`. -/
theorem adjWalkCount_pow_le_mul_card_pow_of_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    G.adjWalkCount 1 ^ k ≤ G.adjWalkCount k * Fintype.card V ^ (k - 1) := by
  by_cases hn : 0 < Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp hn
    have h1 := G.walkCount_rpow_le_of_one hk
    have hle : ((G.adjWalkCount 1 : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) ≤
        ((G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
      simpa using h1
    simpa using nat_pow_le_mul_pow_of_rpow_div_le hn le_rfl hk hle
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    have h0 : G.adjWalkCount 1 = 0 := by rw [G.adjWalkCount_def]; simp
    rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _

end BlakleyRoyAndOne

/-! ### 3. Telescoping Hölder walk-power step `ℓ ↦ ℓ + 2` and general theorem -/

section StepTwoWalkPower

private def walkVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) : ℕ → V → ℝ
  | 0, v => u v
  | m + 1, v => ∑ w ∈ G.neighborFinset v, walkVec G u m w

private lemma walkVec_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) :
    ∀ m v, 0 ≤ walkVec G u m v
  | 0, v => hu v
  | m + 1, _ => Finset.sum_nonneg fun w _ ↦ walkVec_nonneg G hu m w

private lemma walkVec_le_succ_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∀ v, 0 ≤ u v)
    {x y : V} (hxy : G.Adj x y) (m : ℕ) :
    walkVec G u m y ≤ walkVec G u (m + 1) x := by
  rw [walkVec]
  exact Finset.single_le_sum (fun w _ ↦ walkVec_nonneg G hu m w)
    ((G.mem_neighborFinset x y).mpr hxy)

private lemma walkVec_eq_adjMatrix_pow_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    ∀ m : ℕ, walkVec G u m = ((G.adjMatrix ℝ) ^ m) *ᵥ u
  | 0 => by ext v; simp [walkVec]
  | m + 1 => by
    ext v
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← walkVec_eq_adjMatrix_pow_mulVec G u m]
    simp only [walkVec, Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    congr 1
    ext y
    simp [G.mem_neighborFinset]

private lemma sum_mul_walkVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℝ) (m : ℕ) :
    (∑ v : V, f v * walkVec G g m v) = ∑ v : V, walkVec G f m v * g v := by
  simp_rw [walkVec_eq_adjMatrix_pow_mulVec]
  change f ⬝ᵥ ((G.adjMatrix ℝ ^ m) *ᵥ g) = ((G.adjMatrix ℝ ^ m) *ᵥ f) ⬝ᵥ g
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_pow,
    (G.isSymm_adjMatrix (α := ℝ)).eq]

private lemma sum_walkVec_mul_walkVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) (a b : ℕ) :
    (∑ v : V, walkVec G u a v * walkVec G u b v) =
      ∑ v : V, u v * walkVec G u (a + b) v := by
  simp_rw [walkVec_eq_adjMatrix_pow_mulVec]
  change (((G.adjMatrix ℝ ^ a) *ᵥ u) ⬝ᵥ ((G.adjMatrix ℝ ^ b) *ᵥ u)) =
    u ⬝ᵥ ((G.adjMatrix ℝ ^ (a + b)) *ᵥ u)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_pow,
    (G.isSymm_adjMatrix (α := ℝ)).eq, Matrix.mulVec_mulVec, ← pow_add, dotProduct_comm _ u,
    add_comm b a]

private def adjInd {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ :=
  if G.Adj x y then 1 else 0

private lemma adjInd_symm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    adjInd G x y = adjInd G y x := by
  by_cases h : G.Adj x y
  · simp [adjInd, h, h.symm]
  · have h' : ¬G.Adj y x := fun hyx ↦ h hyx.symm
    simp [adjInd, h, h']

private lemma sum_adjInd_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (f : V → ℝ) :
    (∑ y : V, adjInd G x y * f y) = ∑ y ∈ G.neighborFinset x, f y := by
  simp only [adjInd, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext y
  simp [G.mem_neighborFinset]

private def finConsEquiv (V : Type*) (m : ℕ) :
    V × (Fin (m + 1) → V) ≃ (Fin (m + 2) → V) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by ext <;> simp
  right_inv w := by
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

private def walkInd {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (w : Fin (m + 1) → V) : ℝ :=
  ∏ i : Fin m, adjInd G (w i.castSucc) (w i.succ)

private lemma walkInd_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (w : Fin (m + 1) → V) : 0 ≤ walkInd G m w :=
  Finset.prod_nonneg fun _ _ ↦ by dsimp [adjInd]; split_ifs <;> norm_num

private lemma walkInd_cons {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (v₀ : V) (w : Fin (m + 1) → V) :
    walkInd G (m + 1) (Fin.cons v₀ w) =
      adjInd G v₀ (w 0) * walkInd G m w := by
  simp only [walkInd, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
    Fin.castSucc_succ, Fin.cons_succ]

private lemma adj_of_walkInd_ne_zero {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} {w : Fin (m + 1) → V} (hw : walkInd G m w ≠ 0) (i : Fin m) :
    G.Adj (w i.castSucc) (w i.succ) := by
  by_contra hadj
  apply hw
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [adjInd, hadj])

private lemma sum_walkInd_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (f g : V → ℝ),
      (∑ w : Fin (m + 1) → V, walkInd G m w * f (w 0) * g (w (Fin.last m))) =
        ∑ v : V, walkVec G f m v * g v
  | 0, f, g => by
    let e0 : (Fin 1 → V) ≃ V :=
      ⟨fun w ↦ w 0, fun v _ ↦ v, fun w ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
    refine Fintype.sum_equiv e0 _ (fun v ↦ walkVec G f 0 v * g v) fun w ↦ ?_
    simp [walkInd, walkVec, e0, Fin.last]
  | m + 1, f, g => by
    rw [← Fintype.sum_equiv (finConsEquiv V m)
      (fun p : V × (Fin (m + 1) → V) ↦
        walkInd G (m + 1) (Fin.cons p.1 p.2) * f p.1 * g (p.2 (Fin.last m)))
      (fun w : Fin (m + 2) → V ↦ walkInd G (m + 1) w * f (w 0) * g (w (Fin.last (m + 1))))
      (fun p ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ w : Fin (m + 1) → V,
        (∑ v₀ : V, walkInd G (m + 1) (Fin.cons v₀ w) * f v₀ * g (w (Fin.last m))) =
        walkInd G m w * walkVec G f 1 (w 0) * g (w (Fin.last m)) := by
      intro w
      simp only [walkInd_cons]
      have hadj : (∑ v₀ : V, (adjInd G v₀ (w 0) * walkInd G m w) * f v₀ * g (w (Fin.last m))) =
          walkInd G m w * (∑ v₀ : V, adjInd G (w 0) v₀ * f v₀) * g (w (Fin.last m)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        rw [adjInd_symm G v₀ (w 0)]
        ring
      rw [hadj, sum_adjInd_mul]
      rfl
    simp_rw [hinner, sum_walkInd_endpoints G m]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1m : walkVec G (walkVec G f 1) m v = walkVec G f (m + 1) v := by
      rw [walkVec_eq_adjMatrix_pow_mulVec, walkVec_eq_adjMatrix_pow_mulVec,
        walkVec_eq_adjMatrix_pow_mulVec, Matrix.mulVec_mulVec, ← pow_add, add_comm]
    rw [h1m]

private lemma sum_walkInd_mid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (j : Fin (m + 1)) (f h g : V → ℝ),
      (∑ w : Fin (m + 1) → V,
        walkInd G m w * f (w 0) * h (w j) * g (w (Fin.last m))) =
        ∑ v : V, (walkVec G f j.val v * h v) * walkVec G g (m - j.val) v
  | 0, j, f, h, g => by
    fin_cases j
    let e0 : (Fin 1 → V) ≃ V :=
      ⟨fun w ↦ w 0, fun v _ ↦ v, fun w ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
    refine Fintype.sum_equiv e0 _ (fun v ↦ (walkVec G f 0 v * h v) * walkVec G g 0 v) fun w ↦ ?_
    simp [walkInd, walkVec, e0, Fin.last]
  | m + 1, j, f, h, g => by
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, tsub_zero]
      have hrew : (∑ w : Fin (m + 2) → V,
          walkInd G (m + 1) w * f (w 0) * h (w 0) * g (w (Fin.last (m + 1)))) =
          ∑ w : Fin (m + 2) → V,
            walkInd G (m + 1) w * (fun x ↦ f x * h x) (w 0) * g (w (Fin.last (m + 1))) :=
        Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hrew, sum_walkInd_endpoints G (m + 1) (fun x ↦ f x * h x) g, sum_mul_walkVec_eq]
      simp only [walkVec]
    · intro j'
      rw [← Fintype.sum_equiv (finConsEquiv V m)
        (fun p : V × (Fin (m + 1) → V) ↦
          walkInd G (m + 1) (Fin.cons p.1 p.2) * f p.1 * h (p.2 j') * g (p.2 (Fin.last m)))
        (fun w : Fin (m + 2) → V ↦
          walkInd G (m + 1) w * f (w 0) * h (w j'.succ) * g (w (Fin.last (m + 1))))
        (fun p ↦ rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ w : Fin (m + 1) → V,
          (∑ v₀ : V, walkInd G (m + 1) (Fin.cons v₀ w) *
            f v₀ * h (w j') * g (w (Fin.last m))) =
          walkInd G m w * walkVec G f 1 (w 0) * h (w j') * g (w (Fin.last m)) := by
        intro w
        simp only [walkInd_cons]
        have hadj : (∑ v₀ : V, (adjInd G v₀ (w 0) * walkInd G m w) *
            f v₀ * h (w j') * g (w (Fin.last m))) =
            walkInd G m w * (∑ v₀ : V, adjInd G (w 0) v₀ * f v₀) *
            h (w j') * g (w (Fin.last m)) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
          rw [adjInd_symm G v₀ (w 0)]
          ring
        rw [hadj, sum_adjInd_mul]
        rfl
      simp_rw [hinner, sum_walkInd_mid G m j']
      simp only [Fin.val_succ, Nat.succ_sub_succ]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h1j : walkVec G (walkVec G f 1) j'.val v = walkVec G f (j'.val + 1) v := by
        rw [walkVec_eq_adjMatrix_pow_mulVec, walkVec_eq_adjMatrix_pow_mulVec,
          walkVec_eq_adjMatrix_pow_mulVec, Matrix.mulVec_mulVec, ← pow_add, add_comm]
      rw [h1j]

private noncomputable def chainFactor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ)
    (m : ℕ) (w : Fin (m + 1) → V) : ℝ :=
  ∏ j : Fin m,
    walkVec G u (m - j.val) (w j.castSucc) / walkVec G u (m + 1 - j.val) (w j.succ)

private lemma chainFactor_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∀ v, 0 ≤ u v)
    (m : ℕ) (w : Fin (m + 1) → V) : 0 ≤ chainFactor G u m w :=
  Finset.prod_nonneg fun _ _ ↦
    div_nonneg (walkVec_nonneg G hu _ _) (walkVec_nonneg G hu _ _)

private lemma chainFactor_cons {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) (m : ℕ)
    (v₀ : V) (w : Fin (m + 1) → V) :
    chainFactor G u (m + 1) (Fin.cons v₀ w) =
      (walkVec G u (m + 1) v₀ / walkVec G u (m + 2) (w 0)) * chainFactor G u m w := by
  simp only [chainFactor, Fin.prod_univ_succ, Fin.val_zero, tsub_zero,
    Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
    Nat.succ_sub_succ, Fin.castSucc_succ]

private lemma sum_walkInd_chain_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) :
    ∀ (m : ℕ) (h : V → ℝ), (∀ v, 0 ≤ h v) →
      (∑ w : Fin (m + 1) → V,
        walkInd G m w * chainFactor G u m w * h (w (Fin.last m))) ≤
        ∑ v : V, h v
  | 0, h, _ => by
    let e0 : (Fin 1 → V) ≃ V :=
      ⟨fun w ↦ w 0, fun v _ ↦ v, fun w ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv e0 _ h fun w ↦ by simp [walkInd, chainFactor, e0, Fin.last]]
  | m + 1, h, hh => by
    rw [← Fintype.sum_equiv (finConsEquiv V m)
      (fun p : V × (Fin (m + 1) → V) ↦
        walkInd G (m + 1) (Fin.cons p.1 p.2) *
          chainFactor G u (m + 1) (Fin.cons p.1 p.2) * h (p.2 (Fin.last m)))
      (fun w : Fin (m + 2) → V ↦
        walkInd G (m + 1) w * chainFactor G u (m + 1) w * h (w (Fin.last (m + 1))))
      (fun p ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ w : Fin (m + 1) → V,
        (∑ v₀ : V, walkInd G (m + 1) (Fin.cons v₀ w) *
          chainFactor G u (m + 1) (Fin.cons v₀ w) * h (w (Fin.last m))) ≤
        walkInd G m w * chainFactor G u m w * h (w (Fin.last m)) := by
      intro w
      simp only [walkInd_cons, chainFactor_cons]
      have hfac : (∑ v₀ : V, (adjInd G v₀ (w 0) * walkInd G m w) *
          ((walkVec G u (m + 1) v₀ / walkVec G u (m + 2) (w 0)) * chainFactor G u m w) *
          h (w (Fin.last m))) =
          ((∑ v₀ : V, adjInd G (w 0) v₀ * walkVec G u (m + 1) v₀) /
            walkVec G u (m + 2) (w 0)) *
          (walkInd G m w * chainFactor G u m w * h (w (Fin.last m))) := by
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        rw [adjInd_symm G v₀ (w 0)]
        ring
      rw [hfac, sum_adjInd_mul]
      have hnum : (∑ v₀ ∈ G.neighborFinset (w 0), walkVec G u (m + 1) v₀) =
          walkVec G u (m + 2) (w 0) := rfl
      have hdiv : (walkVec G u (m + 2) (w 0) / walkVec G u (m + 2) (w 0)) ≤ 1 := by
        by_cases hz : walkVec G u (m + 2) (w 0) = 0
        · simp [hz]
        · rw [div_self hz]
      rw [hnum]
      have hnonneg : 0 ≤ walkInd G m w * chainFactor G u m w * h (w (Fin.last m)) :=
        mul_nonneg (mul_nonneg (walkInd_nonneg G m w) (chainFactor_nonneg G hu m w))
          (hh (w (Fin.last m)))
      simpa using mul_le_mul_of_nonneg_right hdiv hnonneg
    exact (Finset.sum_le_sum fun w _ ↦ hstep w).trans
      (sum_walkInd_chain_le G hu m h hh)

private lemma walkVec_le_walkVec_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∀ v, 0 ≤ u v)
    {ℓ : ℕ} {w : Fin (ℓ + 1) → V} (hw : ∀ i : Fin ℓ, G.Adj (w i.castSucc) (w i.succ)) :
    ∀ (d a : ℕ) (ha : a + d ≤ ℓ),
      walkVec G u 0 (w ⟨a + d, by omega⟩) ≤ walkVec G u d (w ⟨a, by omega⟩)
  | 0, a, ha => by simp
  | d + 1, a, ha => by
    have ih := walkVec_le_walkVec_of_walk G hu hw d (a + 1) (by omega)
    have hadj : G.Adj (w ⟨a, by omega⟩) (w ⟨a + 1, by omega⟩) := hw ⟨a, by omega⟩
    have hstep := walkVec_le_succ_of_adj G hu hadj d
    have heq : (⟨a + 1 + d, by omega⟩ : Fin (ℓ + 1)) = ⟨a + (d + 1), by omega⟩ :=
      Fin.ext (Nat.add_right_comm a 1 d)
    rw [heq] at ih
    exact ih.trans hstep

private lemma walkVec_le_add_two_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∀ v, 0 ≤ u v)
    {x y : V} (hxy : G.Adj x y) (p : ℕ) :
    walkVec G u p x ≤ walkVec G u (p + 2) x :=
  (walkVec_le_succ_of_adj G hu hxy.symm p).trans (walkVec_le_succ_of_adj G hu hxy (p + 1))

private lemma fin_prod_univ_div_eq {m : ℕ} (g : Fin (m + 1) → ℝ)
    (hg : ∀ i, g i ≠ 0) :
    (∏ j : Fin m, g j.castSucc / g j.succ) = g 0 / g (Fin.last m) := by
  induction m with
  | zero => simp [Fin.last, div_self (hg 0)]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp_rw [Fin.castSucc_succ]
    rw [ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ)]
    have h0 : (0 : Fin (m + 1)).succ = Fin.succ (0 : Fin (m + 1)) := rfl
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [Fin.castSucc_zero, h0, hlast, div_mul_div_cancel₀ (hg (Fin.succ 0))]

private lemma walkCount_rpow_le_add_two {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
      ((G.adjWalkCount (ℓ + 2) : ℝ) / (Fintype.card V : ℝ)) ^
        ((1 : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) := by
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkR : (0 : ℝ) < ((ℓ + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹
  let u : V → ℝ := fun _ ↦ c
  have hu_pos : ∀ v : V, 0 < u v := fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr hnR)
  have hu_nonneg : ∀ v : V, 0 ≤ u v := fun v ↦ (hu_pos v).le
  have hc_sq : c * c = (Fintype.card V : ℝ)⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, Real.mul_self_sqrt hnR.le]
  have hu_sq : ∑ v : V, u v ^ 2 = 1 := by
    simp only [u, sq, hc_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hnR.ne']
  have hquad : ∀ m : ℕ, (G.adjWalkCount m : ℝ) / (Fintype.card V : ℝ) =
      ∑ v : V, u v * walkVec G u m v := by
    intro m
    rw [walkVec_eq_adjMatrix_pow_mulVec]
    have hu_eq : u = c • (1 : V → ℝ) := by ext v; simp [u]
    change _ = u ⬝ᵥ ((G.adjMatrix ℝ ^ m) *ᵥ u)
    rw [hu_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← G.adjWalkCount_cast_eq_dotProduct ℝ m, ← mul_assoc, hc_sq, inv_mul_eq_div]
  let L : ℝ := (G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)
  let R : ℝ := (G.adjWalkCount (ℓ + 2) : ℝ) / (Fintype.card V : ℝ)
  have hL0 : 0 ≤ L := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hL_walk : L = ∑ w : Fin (ℓ + 1) → V,
      walkInd G ℓ w * (u (w 0) * u (w (Fin.last ℓ))) := by
    dsimp only [L]
    rw [hquad ℓ, Finset.sum_congr rfl fun v _ ↦ mul_comm (u v) (walkVec G u ℓ v),
      ← sum_walkInd_endpoints G ℓ u u]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  by_cases hRz : R = 0
  · have hLz : L = 0 := by
      by_contra hLne
      have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLne)
      rw [hL_walk] at hLpos
      have hex : ∃ w : Fin (ℓ + 1) → V,
          0 < walkInd G ℓ w * (u (w 0) * u (w (Fin.last ℓ))) := by
        by_contra hnone
        push Not at hnone
        have hsum0 : (∑ w : Fin (ℓ + 1) → V,
            walkInd G ℓ w * (u (w 0) * u (w (Fin.last ℓ)))) ≤ 0 :=
          Finset.sum_nonpos fun w _ ↦ hnone w
        linarith
      obtain ⟨w, hwpos⟩ := hex
      have hwind : walkInd G ℓ w ≠ 0 := by
        intro hz
        simp [hz] at hwpos
      have hadj := adj_of_walkInd_ne_zero G hwind
      have h01 : G.Adj (w 0) (w ⟨1, by omega⟩) := hadj ⟨0, by omega⟩
      have hle1 : u (w (Fin.last ℓ)) ≤ walkVec G u ℓ (w 0) := by
        have h1 := walkVec_le_walkVec_of_walk G hu_nonneg hadj ℓ 0 (by omega)
        have heq : (⟨0 + ℓ, by omega⟩ : Fin (ℓ + 1)) = Fin.last ℓ :=
          Fin.ext (Nat.zero_add ℓ)
        rw [heq, walkVec] at h1
        exact h1
      have hle2 : walkVec G u ℓ (w 0) ≤ walkVec G u (ℓ + 2) (w 0) :=
        walkVec_le_add_two_of_adj G hu_nonneg h01 ℓ
      have hRpos : 0 < R := by
        dsimp only [R]
        rw [hquad (ℓ + 2)]
        refine lt_of_lt_of_le
          (mul_pos (hu_pos (w 0)) ((hu_pos (w (Fin.last ℓ))).trans_le (hle1.trans hle2))) ?_
        exact Finset.single_le_sum
          (fun v _ ↦ mul_nonneg (hu_nonneg v) (walkVec_nonneg G hu_nonneg (ℓ + 2) v))
          (Finset.mem_univ (w 0))
      linarith
    change L ^ ((1 : ℝ) / (ℓ : ℝ)) ≤ R ^ ((1 : ℝ) / ((ℓ + 2 : ℕ) : ℝ))
    rw [hLz, hRz, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
  · have hRpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hRz)
    let F : (Fin (ℓ + 1) → V) → Fin (ℓ + 2) → ℝ := fun w ↦
      Fin.cases ((u (w (Fin.last ℓ)) / walkVec G u ℓ (w 0)) * u (w 0) ^ 2)
        (Fin.cases (chainFactor G u ℓ w * u (w (Fin.last ℓ)) ^ 2)
          (fun j : Fin ℓ ↦
            u (w 0) *
              (walkVec G u (ℓ + 1 - j.val) (w j.succ) /
                walkVec G u (ℓ - 1 - j.val) (w j.succ)) *
              u (w (Fin.last ℓ))))
    let S : Fin (ℓ + 2) → ℝ :=
      Fin.cases 1 (Fin.cases 1 (fun _ : Fin ℓ ↦ R))
    have hSpos : ∀ i : Fin (ℓ + 2), 0 < S i := by
      intro i
      dsimp only [S]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cases_zero]; norm_num
      · simp only [Fin.cases_succ]
        refine Fin.cases ?_ (fun _ ↦ ?_) j
        · simp only [Fin.cases_zero]; norm_num
        · simp only [Fin.cases_succ]; exact hRpos
    have hFnonneg : ∀ w i, 0 ≤ F w i := by
      intro w i
      dsimp only [F]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cases_zero]
        exact mul_nonneg (div_nonneg (hu_nonneg (w (Fin.last ℓ)))
          (walkVec_nonneg G hu_nonneg ℓ (w 0))) (sq_nonneg (u (w 0)))
      · simp only [Fin.cases_succ]
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp only [Fin.cases_zero]
          exact mul_nonneg (chainFactor_nonneg G hu_nonneg ℓ w)
            (sq_nonneg (u (w (Fin.last ℓ))))
        · simp only [Fin.cases_succ]
          exact mul_nonneg (mul_nonneg (hu_nonneg (w 0))
            (div_nonneg (walkVec_nonneg G hu_nonneg (ℓ + 1 - k.val) (w k.succ))
              (walkVec_nonneg G hu_nonneg (ℓ - 1 - k.val) (w k.succ))))
            (hu_nonneg (w (Fin.last ℓ)))
    have hFsum : ∀ i : Fin (ℓ + 2),
        (∑ w : Fin (ℓ + 1) → V, walkInd G ℓ w * F w i) ≤ S i := by
      intro i
      dsimp only [F, S]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cases_zero]
        have hrew : (∑ w : Fin (ℓ + 1) → V,
            walkInd G ℓ w * ((u (w (Fin.last ℓ)) / walkVec G u ℓ (w 0)) * u (w 0) ^ 2)) =
            ∑ w : Fin (ℓ + 1) → V,
              walkInd G ℓ w * (u (w 0) ^ 2 / walkVec G u ℓ (w 0)) * u (w (Fin.last ℓ)) :=
          Finset.sum_congr rfl fun w _ ↦ by ring
        rw [hrew, sum_walkInd_endpoints G ℓ (fun v ↦ u v ^ 2 / walkVec G u ℓ v) u]
        simp_rw [mul_comm (walkVec G _ ℓ _) (u _)]
        rw [sum_mul_walkVec_eq, ← hu_sq]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        by_cases hz : walkVec G u ℓ v = 0
        · simp [hz, sq_nonneg]
        · rw [mul_div_cancel₀ _ hz]
      · simp only [Fin.cases_succ]
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp only [Fin.cases_zero, ← mul_assoc]
          rw [← hu_sq]
          exact sum_walkInd_chain_le G hu_nonneg ℓ (fun v ↦ u v ^ 2) (fun v ↦ sq_nonneg _)
        · simp only [Fin.cases_succ]
          have hrew : (∑ w : Fin (ℓ + 1) → V,
              walkInd G ℓ w * (u (w 0) *
                (walkVec G u (ℓ + 1 - k.val) (w k.succ) /
                  walkVec G u (ℓ - 1 - k.val) (w k.succ)) *
                u (w (Fin.last ℓ)))) =
              ∑ w : Fin (ℓ + 1) → V,
                walkInd G ℓ w * u (w 0) *
                  (walkVec G u (ℓ + 1 - k.val) (w k.succ) /
                    walkVec G u (ℓ - 1 - k.val) (w k.succ)) *
                  u (w (Fin.last ℓ)) :=
            Finset.sum_congr rfl fun w _ ↦ by ring
          have hR_eq : R =
              ∑ v : V, walkVec G u (k.val + 1) v * walkVec G u (ℓ + 1 - k.val) v := by
            dsimp only [R]
            have hexp : ℓ + 2 = (k.val + 1) + (ℓ + 1 - k.val) := by omega
            rw [hquad (ℓ + 2), hexp, sum_walkVec_mul_walkVec]
          rw [hrew,
            sum_walkInd_mid G ℓ k.succ u
              (fun v ↦ walkVec G u (ℓ + 1 - k.val) v / walkVec G u (ℓ - 1 - k.val) v) u,
            hR_eq]
          simp only [Fin.val_succ]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hsub : ℓ - (k.val + 1) = ℓ - 1 - k.val := by omega
          rw [hsub, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (walkVec_nonneg G hu_nonneg _ _)
          by_cases hz : walkVec G u (ℓ - 1 - k.val) v = 0
          · simp [hz, walkVec_nonneg G hu_nonneg]
          · rw [div_mul_cancel₀ _ hz]
    have hprod_walk : ∀ w : Fin (ℓ + 1) → V, walkInd G ℓ w ≠ 0 →
        (∏ i : Fin (ℓ + 2), F w i) = (u (w 0) * u (w (Fin.last ℓ))) ^ (ℓ + 2) := by
      intro w hwind
      have hadj := adj_of_walkInd_ne_zero G hwind
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [F, Fin.cases_zero, Fin.cases_succ]
      let g : Fin (ℓ + 1) → ℝ := fun p ↦ walkVec G u (ℓ - p.val) (w p)
      have hgpos : ∀ p : Fin (ℓ + 1), 0 < g p := by
        intro p
        have hle := walkVec_le_walkVec_of_walk G hu_nonneg hadj (ℓ - p.val) p.val (by omega)
        have heq : (⟨p.val + (ℓ - p.val), by omega⟩ : Fin (ℓ + 1)) = Fin.last ℓ := by
          ext; simp [Fin.last]; omega
        rw [heq] at hle
        exact (hu_pos (w (Fin.last ℓ))).trans_le hle
      have hgne : ∀ p : Fin (ℓ + 1), g p ≠ 0 := fun p ↦ (hgpos p).ne'
      have hhne : ∀ j : Fin ℓ, walkVec G u (ℓ + 1 - j.val) (w j.succ) ≠ 0 := by
        intro j
        have hstep := walkVec_le_add_two_of_adj G hu_nonneg (hadj j).symm (ℓ - 1 - j.val)
        have hsub : ℓ - 1 - j.val + 2 = ℓ + 1 - j.val := by omega
        rw [hsub] at hstep
        have hgp : 0 < g j.succ := hgpos j.succ
        simp only [g, Fin.val_succ] at hgp
        have hsub2 : ℓ - (j.val + 1) = ℓ - 1 - j.val := by omega
        rw [hsub2] at hgp
        exact (hgp.trans_le hstep).ne'
      have hmid_prod : (∏ j : Fin ℓ,
          u (w 0) *
            (walkVec G u (ℓ + 1 - j.val) (w j.succ) /
              walkVec G u (ℓ - 1 - j.val) (w j.succ)) *
            u (w (Fin.last ℓ))) =
          (u (w 0) * u (w (Fin.last ℓ))) ^ ℓ *
            ∏ j : Fin ℓ,
              walkVec G u (ℓ + 1 - j.val) (w j.succ) /
                walkVec G u (ℓ - 1 - j.val) (w j.succ) := by
        have hrew : (∏ j : Fin ℓ,
            u (w 0) *
              (walkVec G u (ℓ + 1 - j.val) (w j.succ) /
                walkVec G u (ℓ - 1 - j.val) (w j.succ)) *
              u (w (Fin.last ℓ))) =
            ∏ j : Fin ℓ,
              (u (w 0) * u (w (Fin.last ℓ))) *
                (walkVec G u (ℓ + 1 - j.val) (w j.succ) /
                  walkVec G u (ℓ - 1 - j.val) (w j.succ)) :=
          Finset.prod_congr rfl fun j _ ↦ by ring
        rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [hmid_prod]
      have hchain_cancel : chainFactor G u ℓ w *
          (∏ j : Fin ℓ,
            walkVec G u (ℓ + 1 - j.val) (w j.succ) /
              walkVec G u (ℓ - 1 - j.val) (w j.succ)) =
          walkVec G u ℓ (w 0) / u (w (Fin.last ℓ)) := by
        dsimp only [chainFactor]
        rw [← Finset.prod_mul_distrib]
        have hterm : (∏ j : Fin ℓ,
            (walkVec G u (ℓ - j.val) (w j.castSucc) /
              walkVec G u (ℓ + 1 - j.val) (w j.succ)) *
            (walkVec G u (ℓ + 1 - j.val) (w j.succ) /
              walkVec G u (ℓ - 1 - j.val) (w j.succ))) =
            ∏ j : Fin ℓ, g j.castSucc / g j.succ := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [div_mul_div_cancel₀ (hhne j)]
          simp only [g, Fin.val_castSucc, Fin.val_succ]
          have hsub : ℓ - (j.val + 1) = ℓ - 1 - j.val := by omega
          rw [hsub]
        rw [hterm, fin_prod_univ_div_eq g hgne]
        simp [g, Fin.last, walkVec]
      have h0ne : walkVec G u ℓ (w 0) ≠ 0 := by simpa [g] using hgne 0
      have hlne : u (w (Fin.last ℓ)) ≠ 0 := (hu_pos (w (Fin.last ℓ))).ne'
      calc ((u (w (Fin.last ℓ)) / walkVec G u ℓ (w 0)) * u (w 0) ^ 2) *
            ((chainFactor G u ℓ w * u (w (Fin.last ℓ)) ^ 2) *
              ((u (w 0) * u (w (Fin.last ℓ))) ^ ℓ *
                ∏ j : Fin ℓ,
                  walkVec G u (ℓ + 1 - j.val) (w j.succ) /
                    walkVec G u (ℓ - 1 - j.val) (w j.succ)))
          = ((u (w (Fin.last ℓ)) / walkVec G u ℓ (w 0)) *
              (chainFactor G u ℓ w *
                ∏ j : Fin ℓ,
                  walkVec G u (ℓ + 1 - j.val) (w j.succ) /
                    walkVec G u (ℓ - 1 - j.val) (w j.succ))) *
            (u (w 0) ^ 2 * u (w (Fin.last ℓ)) ^ 2 * (u (w 0) * u (w (Fin.last ℓ))) ^ ℓ) := by
            ring
        _ = ((u (w (Fin.last ℓ)) / walkVec G u ℓ (w 0)) *
              (walkVec G u ℓ (w 0) / u (w (Fin.last ℓ)))) *
            (u (w 0) ^ 2 * u (w (Fin.last ℓ)) ^ 2 * (u (w 0) * u (w (Fin.last ℓ))) ^ ℓ) := by
            rw [hchain_cancel]
        _ = (u (w 0) * u (w (Fin.last ℓ))) ^ (ℓ + 2) := by
            field_simp [h0ne, hlne]
            ring
    let wt : Fin (ℓ + 2) → ℝ := fun _ ↦ (1 : ℝ) / ((ℓ + 2 : ℕ) : ℝ)
    have hwt_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (ℓ + 2))), 0 ≤ wt i :=
      fun _ _ ↦ by positivity
    have hwt_sum : ∑ i ∈ (Finset.univ : Finset (Fin (ℓ + 2))), wt i = 1 := by
      simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ hkR.ne'
    have hSprod : (∏ i : Fin (ℓ + 2), S i ^ wt i) = R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [S, Fin.cases_zero, Fin.cases_succ, Real.one_rpow, one_mul]
      dsimp only [wt]
      rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hR0]
      congr 1
      ring
    have hpt : ∀ w : Fin (ℓ + 1) → V,
        walkInd G ℓ w * (u (w 0) * u (w (Fin.last ℓ))) ≤
          R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) *
            ∑ i : Fin (ℓ + 2), wt i * (walkInd G ℓ w * F w i / S i) := by
      intro w
      by_cases hwind : walkInd G ℓ w = 0
      · simp only [hwind, zero_mul, zero_div, mul_zero, Finset.sum_const_zero]
        exact le_rfl
      · have hwind_pos : 0 < walkInd G ℓ w :=
          lt_of_le_of_ne (walkInd_nonneg G ℓ w) (Ne.symm hwind)
        have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ wt
          (fun i ↦ F w i / S i) hwt_nonneg hwt_sum
          (fun i _ ↦ div_nonneg (hFnonneg w i) (hSpos i).le)
        have hgm : (∏ i ∈ (Finset.univ : Finset (Fin (ℓ + 2))), (F w i / S i) ^ wt i) =
            (u (w 0) * u (w (Fin.last ℓ))) / R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) := by
          have hdiv_rpow : (∏ i : Fin (ℓ + 2), (F w i / S i) ^ wt i) =
              (∏ i : Fin (ℓ + 2), F w i ^ wt i) / (∏ i : Fin (ℓ + 2), S i ^ wt i) := by
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            exact Real.div_rpow (hFnonneg w i) (hSpos i).le (wt i)
          have hnum_rpow : (∏ i : Fin (ℓ + 2), F w i ^ wt i) = u (w 0) * u (w (Fin.last ℓ)) := by
            have hpow : (∏ i : Fin (ℓ + 2), F w i ^ wt i) ^ (ℓ + 2) =
                (u (w 0) * u (w (Fin.last ℓ))) ^ (ℓ + 2) := by
              rw [← Finset.prod_pow, ← hprod_walk w hwind]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              dsimp only [wt]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hFnonneg w i),
                one_div_mul_cancel hkR.ne', Real.rpow_one]
            exact (pow_left_inj₀
              (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hFnonneg w i) (wt i))
              (mul_nonneg (hu_nonneg (w 0)) (hu_nonneg (w (Fin.last ℓ))))
              (Nat.succ_ne_zero (ℓ + 1))).mp hpow
          rw [hdiv_rpow, hnum_rpow, hSprod]
        rw [hgm, div_le_iff₀ (Real.rpow_pos_of_pos hRpos _)] at ham
        have hmul := mul_le_mul_of_nonneg_left ham hwind_pos.le
        have hsum_rew : walkInd G ℓ w *
            ((∑ i : Fin (ℓ + 2), wt i * (F w i / S i)) * R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ))) =
            R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) *
              ∑ i : Fin (ℓ + 2), wt i * (walkInd G ℓ w * F w i / S i) := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rwa [hsum_rew] at hmul
    have hL_le : L ≤ R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) := by
      rw [hL_walk]
      calc (∑ w : Fin (ℓ + 1) → V, walkInd G ℓ w * (u (w 0) * u (w (Fin.last ℓ))))
          ≤ ∑ w : Fin (ℓ + 1) → V, R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) *
              ∑ i : Fin (ℓ + 2), wt i * (walkInd G ℓ w * F w i / S i) :=
            Finset.sum_le_sum fun w _ ↦ hpt w
        _ = R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) *
              ∑ i : Fin (ℓ + 2), wt i *
                ((∑ w : Fin (ℓ + 1) → V, walkInd G ℓ w * F w i) / S i) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_div]
        _ ≤ R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) * ∑ i : Fin (ℓ + 2), wt i * 1 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (Real.rpow_nonneg hR0 _)
            exact mul_le_mul_of_nonneg_left
              ((div_le_one (hSpos i)).mpr (hFsum i)) (hwt_nonneg i (Finset.mem_univ i))
        _ = R ^ ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) := by
            simp only [mul_one, hwt_sum]
    have hp := Real.rpow_le_rpow hL0 hL_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (ℓ : ℝ))
    rw [← Real.rpow_mul hR0] at hp
    have hexp : ((ℓ : ℝ) / ((ℓ + 2 : ℕ) : ℝ)) * ((1 : ℝ) / (ℓ : ℝ)) =
        (1 : ℝ) / ((ℓ + 2 : ℕ) : ℝ) := by
      field_simp [hℓR.ne']
    rwa [hexp] at hp

end StepTwoWalkPower

/-! ### 4. General Erdős–Simonovits / Sağlam walk-power inequality and corollaries -/

section GeneralWalkPower

/-- **Erdős–Simonovits and Sağlam Walk-Power Inequality** (Erdős–Simonovits 1982, *Combinatorica*
2(3), 275–288; Sağlam 2018, *FOCS 2018*, 967–978): for every finite nonempty simple graph `G` and
every pair of positive walk lengths `1 ≤ ℓ ≤ k` such that `k` is even or `ℓ` is odd, the normalized
walk-count mean `(G.adjWalkCount m / |V|) ^ (1 / m)` is nondecreasing from `ℓ` to `k`, proved
unconditionally under standard Lean axioms. -/
theorem walkCount_rpow_le_of_even_or_odd {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hpar : Even k ∨ Odd ℓ) :
    ((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
      ((G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  by_cases hk_even : Even k
  · exact G.walkCount_rpow_le_of_even hℓ hℓk hk_even
  · have hℓ_odd : Odd ℓ := hpar.resolve_left hk_even
    rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · simpa using G.walkCount_rpow_le_of_one (le_trans (by decide : 1 ≤ 1) hℓk)
    · obtain ⟨a, ha⟩ := hℓ_odd
      obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hk_even
      have hab : a ≤ b := by omega
      obtain ⟨r, hr⟩ := Nat.le.dest hab
      have hk_eq : k = ℓ + 2 * r := by omega
      clear hℓk hpar hk_even hb hab hr
      subst hk_eq
      induction r with
      | zero => simp
      | succ r ih =>
        have h2 : 2 ≤ ℓ + 2 * r := by omega
        have hstep := G.walkCount_rpow_le_add_two h2
        have hadd : ℓ + 2 * (r + 1) = (ℓ + 2 * r) + 2 := by omega
        rw [hadd]
        exact ih.trans hstep

/-- Odd-source specialization of the walk-power inequality: when `ℓ` is odd and `1 ≤ ℓ ≤ k`,
`((G.adjWalkCount ℓ : ℝ) / |V|) ^ (1 / ℓ) ≤ ((G.adjWalkCount k : ℝ) / |V|) ^ (1 / k)`. -/
theorem walkCount_rpow_le_of_odd {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hodd : Odd ℓ) :
    ((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
      ((G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
  G.walkCount_rpow_le_of_even_or_odd hℓ hℓk (Or.inr hodd)

/-- Radical-free natural-number formulation of the walk-power inequality: for every finite simple
graph `G` (including on an empty vertex type) and integers `1 ≤ ℓ ≤ k` with `Even k ∨ Odd ℓ`,
`G.adjWalkCount ℓ ^ k ≤ G.adjWalkCount k ^ ℓ * Fintype.card V ^ (k - ℓ)`. -/
theorem adjWalkCount_pow_le_mul_card_pow_of_even_or_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hpar : Even k ∨ Odd ℓ) :
    G.adjWalkCount ℓ ^ k ≤ G.adjWalkCount k ^ ℓ * Fintype.card V ^ (k - ℓ) := by
  by_cases hn : 0 < Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp hn
    exact nat_pow_le_mul_pow_of_rpow_div_le hn hℓ hℓk
      (G.walkCount_rpow_le_of_even_or_odd hℓ hℓk hpar)
  · have hk : 1 ≤ k := hℓ.trans hℓk
    have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    have h0 : G.adjWalkCount ℓ = 0 := by
      rw [G.adjWalkCount_def]; simp
    rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _

end GeneralWalkPower

/-! ### 4. Complete bipartite walk counts and parity-sharpness counterexample `K_{1,10}` -/

section CompleteBipartiteAndSharpness

private lemma mulVec_adjMatrix_completeBipartiteGraph {U W : Type*} [Fintype U]
    [Fintype W] (a b : ℕ) :
    ((completeBipartiteGraph U W).adjMatrix ℕ) *ᵥ
      (Sum.elim (fun _ : U ↦ a) (fun _ : W ↦ b)) =
      Sum.elim (fun _ : U ↦ b * Fintype.card W) (fun _ : W ↦ a * Fintype.card U) := by
  ext (u | w) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, mul_comm]

private lemma pow_two_mulVec_adjMatrix_completeBipartiteGraph {U W : Type*} [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] :
    ∀ r : ℕ, (((completeBipartiteGraph U W).adjMatrix ℕ) ^ (2 * (r + 1))) *ᵥ
        (1 : U ⊕ W → ℕ) =
      Sum.elim
        (fun _ : U ↦ Fintype.card W * (Fintype.card U * Fintype.card W) ^ r * Fintype.card U)
        (fun _ : W ↦ Fintype.card U * (Fintype.card U * Fintype.card W) ^ r * Fintype.card W)
  | 0 => by
    have h1 : (1 : U ⊕ W → ℕ) = Sum.elim (fun _ : U ↦ 1) (fun _ : W ↦ 1) := by
      ext (_ | _) <;> rfl
    rw [show 2 * (0 + 1) = 2 by rfl, sq, ← Matrix.mulVec_mulVec, h1,
      mulVec_adjMatrix_completeBipartiteGraph, mulVec_adjMatrix_completeBipartiteGraph]
    simp [mul_comm]
  | r + 1 => by
    rw [show 2 * (r + 1 + 1) = 2 + 2 * (r + 1) by omega, pow_add, ← Matrix.mulVec_mulVec,
      pow_two_mulVec_adjMatrix_completeBipartiteGraph r, sq, ← Matrix.mulVec_mulVec,
      mulVec_adjMatrix_completeBipartiteGraph, mulVec_adjMatrix_completeBipartiteGraph]
    ext (u | w) <;> simp [pow_succ] <;> ring

/-- Exact walk count of positive even length `2 * (r + 1)` in `completeBipartiteGraph U W`. -/
theorem adjWalkCount_two_mul_succ_completeBipartiteGraph (U W : Type*) [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (r : ℕ) :
    (completeBipartiteGraph U W).adjWalkCount (2 * (r + 1)) =
      (Fintype.card U + Fintype.card W) * (Fintype.card U * Fintype.card W) ^ (r + 1) := by
  have hcast := (completeBipartiteGraph U W).adjWalkCount_cast_eq_dotProduct ℕ (2 * (r + 1))
  norm_cast at hcast
  rw [hcast, pow_two_mulVec_adjMatrix_completeBipartiteGraph, dotProduct, Fintype.sum_sum_type]
  simp only [Pi.one_apply, Sum.elim_inl, Sum.elim_inr, one_mul, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, pow_succ]
  ring

/-- Exact walk count of odd length `2 * r + 1` in `completeBipartiteGraph U W`. -/
theorem adjWalkCount_two_mul_add_one_completeBipartiteGraph (U W : Type*) [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] (r : ℕ) :
    (completeBipartiteGraph U W).adjWalkCount (2 * r + 1) =
      2 * (Fintype.card U * Fintype.card W) ^ (r + 1) := by
  have hcast := (completeBipartiteGraph U W).adjWalkCount_cast_eq_dotProduct ℕ (2 * r + 1)
  norm_cast at hcast
  rcases r with _ | r
  · have h1 : (1 : U ⊕ W → ℕ) = Sum.elim (fun _ : U ↦ 1) (fun _ : W ↦ 1) := by
      ext (_ | _) <;> rfl
    rw [hcast, show 2 * 0 + 1 = 1 by rfl, pow_one, h1,
      mulVec_adjMatrix_completeBipartiteGraph, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, pow_one]
    ring
  · rw [hcast, show 2 * (r + 1) + 1 = 1 + 2 * (r + 1) by omega, pow_add, pow_one,
      ← Matrix.mulVec_mulVec, pow_two_mulVec_adjMatrix_completeBipartiteGraph,
      mulVec_adjMatrix_completeBipartiteGraph, dotProduct, Fintype.sum_sum_type]
    simp only [Pi.one_apply, Sum.elim_inl, Sum.elim_inr, one_mul, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, pow_succ]
    ring

/-- **Parity-Sharpness Counterexample (`K_{1,10}`, `ℓ = 2`, `k = 3`)**: the parity hypothesis
`Even k ∨ Odd ℓ` in `SimpleGraph.walkCount_rpow_le_of_even_or_odd` cannot be omitted when `ℓ = 2`
(even) and `k = 3` (odd). On `G = completeBipartiteGraph (Fin 1) (Fin 10)` (`|V| = 11`),
`G.adjWalkCount 2 = 110` and `G.adjWalkCount 3 = 200`, so
`((G.adjWalkCount 2 : ℝ) / 11) ^ (1 / 2) = √10 > (200 / 11) ^ (1 / 3)`. -/
theorem not_walkCount_rpow_le_star_one_ten :
    ¬ (((((completeBipartiteGraph (Fin 1) (Fin 10)).adjWalkCount 2 : ℝ) /
          (Fintype.card (Fin 1 ⊕ Fin 10) : ℝ)) ^ ((1 : ℝ) / (2 : ℝ))) ≤
        ((((completeBipartiteGraph (Fin 1) (Fin 10)).adjWalkCount 3 : ℝ) /
          (Fintype.card (Fin 1 ⊕ Fin 10) : ℝ)) ^ ((1 : ℝ) / (3 : ℝ)))) := by
  have hw2 : (completeBipartiteGraph (Fin 1) (Fin 10)).adjWalkCount 2 = 110 := by
    simpa using adjWalkCount_two_mul_succ_completeBipartiteGraph (Fin 1) (Fin 10) 0
  have hw3 : (completeBipartiteGraph (Fin 1) (Fin 10)).adjWalkCount 3 = 200 := by
    simpa using adjWalkCount_two_mul_add_one_completeBipartiteGraph (Fin 1) (Fin 10) 1
  have hcard : Fintype.card (Fin 1 ⊕ Fin 10) = 11 := by simp
  rw [hw2, hw3, hcard]
  intro hle
  have hp := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ (6 : ℝ))
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show ((1 : ℝ) / (2 : ℝ)) * 6 = ((3 : ℕ) : ℝ) by norm_num,
    show ((1 : ℝ) / (3 : ℝ)) * 6 = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast] at hp
  norm_num at hp

end CompleteBipartiteAndSharpness

end SimpleGraph
