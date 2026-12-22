module

public import PaperLib.Probability.RandomWalk.CyclicExcursion.PoissonExcursion

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Nonnegative Poisson(1) Bridges, Last-Zero Decomposition, and Excursion Tail Bounds

Point-mass, tail, and asymptotic estimates for centered unit-rate Poisson random walks
`S_k = ∑_{i < k} (X_i - 1)` conditioned on `Combinatorics.excursionEvent X` (`τ_{-1} = n + 1`):

1. **Point-mass and tail bounds via the excursion split formula**:
   `ProbabilityTheory.exists_const_prob_cond_excursion_centeredPoissonWalk_eq_le` and
   `ProbabilityTheory.exists_const_prob_cond_excursion_centeredPoissonWalk_ge_le`.
2. **Last-zero decomposition and nonnegative Poisson bridge bounds**:
   `ProbabilityTheory.strictPosBridgeProb`,
   `ProbabilityTheory.nonnegPoissonBridgeProb_eq_sum_strictPos`,
   `ProbabilityTheory.exists_const_nonnegPoissonBridgeProb_le`,
   `ProbabilityTheory.exists_const_sum_mul_nonnegPoissonBridgeProb_le`, and
   `ProbabilityTheory.exists_const_sum_mul_nonnegPoissonBridgeProb_le_sq`.
3. **One-step bridge recursion and suffix-marginal asymptotics**:
   `ProbabilityTheory.nonnegPoissonBridgeProb_succ_eq_sum`,
   `ProbabilityTheory.bridgeLimitCoeff`,
   `ProbabilityTheory.tendsto_nonnegPoissonBridgeProb_div_borelWeight`, and
   `ProbabilityTheory.tendsto_prob_cond_excursion_centeredPoissonWalk_sub`.

## Main declarations

- `ProbabilityTheory.cond_excursion_real_preimage`
- `ProbabilityTheory.exists_const_prob_cond_excursion_centeredPoissonWalk_eq_le`,
  `ProbabilityTheory.exists_const_prob_cond_excursion_centeredPoissonWalk_ge_le`
- `ProbabilityTheory.strictPosBridgeProb`, `ProbabilityTheory.strictPosBridgeProb_nonneg`,
  `ProbabilityTheory.nonnegPoissonBridgeProb_eq_sum_strictPos`,
  `ProbabilityTheory.strictPosBridgeProb_le_mul_prob_sum`,
  `ProbabilityTheory.strictPosBridgeProb_le_mul_rpow`,
  `ProbabilityTheory.exists_const_nonnegPoissonBridgeProb_le`,
  `ProbabilityTheory.exists_const_sum_mul_nonnegPoissonBridgeProb_le`,
  `ProbabilityTheory.exists_const_sum_mul_nonnegPoissonBridgeProb_le_sq`
- `ProbabilityTheory.nonnegPoissonBridgeProb_succ_eq_sum`,
  `ProbabilityTheory.bridgeLimitCoeff`,
  `ProbabilityTheory.bridgeLimitCoeff_nonneg`,
  `ProbabilityTheory.tendsto_nonnegPoissonBridgeProb_div_borelWeight`,
  `ProbabilityTheory.tendsto_prob_cond_excursion_centeredPoissonWalk_sub`

## References

* Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking functions*,
  arXiv:2108.08661 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Shared helpers for Poisson product measures and walk prefix sums -/

section Helpers

private lemma walkPrefixSum_sub_one_eq {m : ℕ} (c : Fin m → ℕ) {k : ℕ} (hk : k ≤ m) :
    walkPrefixSum (fun r : Fin m ↦ (c r : ℤ) - 1) k =
      ((∑ r : Fin m with r.val < k, c r : ℕ) : ℤ) - (k : ℤ) := by
  rw [walkPrefixSum_def]
  have h1 : (∑ r : Fin m, if r.val < k then ((c r : ℤ) - 1) else 0) =
      (∑ r : Fin m, if r.val < k then (c r : ℤ) else 0) -
        (∑ r : Fin m, if r.val < k then (1 : ℤ) else 0) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  have h2 : (∑ r : Fin m, if r.val < k then (c r : ℤ) else 0) =
      ((∑ r : Fin m with r.val < k, c r : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_filter]
  have h3 : (∑ r : Fin m, if r.val < k then (1 : ℤ) else 0) = (k : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun r : Fin m ↦ r.val < k) =
        (Finset.range k).attachFin fun j hj ↦ lt_of_lt_of_le (Finset.mem_range.mp hj) hk := by
      ext r; simp [Finset.mem_range]
    rw [hfilt, Finset.card_attachFin, Finset.card_range]
  rw [h1, h2, h3]

/-- Law equivalence under `excursionEvent` between any i.i.d. `Poisson(1)` family `X` and the
canonical coordinate projections on `poissonPiMeasure (n + 1)`. -/
theorem cond_excursion_real_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) (S : Set (Fin (n + 1) → ℕ)) :
    (P[| Combinatorics.excursionEvent X]).real ((fun ω i ↦ X i ω) ⁻¹' S) =
      ((poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent fun i c ↦ c i]).real S := by
  let _ := hindep.isProbabilityMeasure
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i
  have hXae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hnull_s : NullMeasurableSet ((fun ω i ↦ X i ω) ⁻¹' S)
      (P.restrict (Combinatorics.excursionEvent X)) :=
    (hXae.mono_measure Measure.restrict_le_self).nullMeasurableSet_preimage
      MeasurableSet.of_discrete
  have hpre : ((fun ω i ↦ X i ω) ⁻¹' S ∩ Combinatorics.excursionEvent X) =
      (fun ω i ↦ X i ω) ⁻¹' (Combinatorics.excursionEvent canonX ∩ S) := by
    ext ω; simp [Combinatorics.mem_excursionEvent, canonX, and_comm]
  dsimp only [canonX] at hpre ⊢
  have hcanon :
      (poissonPiMeasure (n + 1)).real (Combinatorics.excursionEvent fun i c ↦ c i) =
        Combinatorics.borelWeight (n + 1) :=
    Combinatorics.prob_poisson_excursion_eq_borelWeight
      (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin (n + 1) ↦ poissonMeasure 1) i).map_eq⟩)
  rw [measureReal_def, measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀ hnull_s, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def,
    Combinatorics.prob_poisson_excursion_eq_borelWeight hindep hlaw,
    hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hXae MeasurableSet.of_discrete,
    map_pi_eq_poissonPiMeasure hindep hlaw, ← measureReal_def,
    ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hcanon, Set.inter_comm]

private lemma poissonPiMeasure_map_split_finCongr {a b k : ℕ} (hab : a + b = k) :
    (poissonPiMeasure k).map
        (fun c : Fin k → ℕ ↦
          (fun r : Fin a ↦ c (finCongr hab (finSumFinEquiv (Sum.inl r))),
           fun t : Fin b ↦ c (finCongr hab (finSumFinEquiv (Sum.inr t))))) =
      (poissonPiMeasure a).prod (poissonPiMeasure b) := by
  let e : Fin (a + b) ≃ Fin k := finCongr hab
  let reidx : (Fin k → ℕ) → (Fin (a + b) → ℕ) := fun c t ↦ c (e t)
  have hmap_re : (poissonPiMeasure k).map reidx = poissonPiMeasure (a + b) := by
    let reEquiv : (Fin k → ℕ) ≃ (Fin (a + b) → ℕ) :=
      { toFun := reidx, invFun := fun c' r ↦ c' (e.symm r),
        left_inv := fun c ↦ by ext r; simp [reidx],
        right_inv := fun c' ↦ by ext t; simp [reidx] }
    have hprob : IsProbabilityMeasure ((poissonPiMeasure k).map reidx) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    refine Measure.ext_of_measureReal_singleton fun c' ↦ ?_
    have hpre : reidx ⁻¹' ({c'} : Set (Fin (a + b) → ℕ)) = {reEquiv.symm c'} := by
      ext c; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h]; exact (reEquiv.symm_apply_apply c).symm,
        fun h ↦ by rw [h]; exact reEquiv.apply_symm_apply c'⟩
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton c'),
      hpre, ← measureReal_def, poissonPiMeasure_real_singleton, poissonPiMeasure_real_singleton]
    have hfac : (∏ r : Fin k, (((reEquiv.symm c' r).factorial : ℝ))) =
        ∏ t : Fin (a + b), ((c' t).factorial : ℝ) :=
      (Fintype.prod_equiv e (fun t ↦ (((reEquiv.symm c' (e t)).factorial : ℝ)))
        (fun r ↦ (((reEquiv.symm c' r).factorial : ℝ))) (fun _ ↦ rfl)).symm.trans
        (Finset.prod_congr rfl fun t _ ↦ by simp [reEquiv])
    rw [hfac, show (k : ℝ) = ((a + b : ℕ) : ℝ) by exact_mod_cast hab.symm]
  rw [show (fun c : Fin k → ℕ ↦
        (fun r : Fin a ↦ c (e (finSumFinEquiv (Sum.inl r))),
         fun t : Fin b ↦ c (e (finSumFinEquiv (Sum.inr t))))) =
      (fun c' : Fin (a + b) → ℕ ↦
        (fun r : Fin a ↦ c' (finSumFinEquiv (Sum.inl r)),
         fun t : Fin b ↦ c' (finSumFinEquiv (Sum.inr t)))) ∘ reidx from rfl,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap_re,
    poissonPiMeasure_map_finSumFinEquiv a b]

private lemma walkPrefixSum_split_finCongr_left {a b k : ℕ} (hab : a + b = k)
    (c : Fin k → ℕ) {j : ℕ} (hj : j ≤ a) :
    walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) j =
      walkPrefixSum (fun r : Fin a ↦
        (c (finCongr hab (finSumFinEquiv (Sum.inl r))) : ℤ) - 1) j := by
  let e : Fin (a + b) ≃ Fin k := finCongr hab
  rw [walkPrefixSum_sub_one_eq c (by omega), walkPrefixSum_sub_one_eq _ hj]
  congr 2
  exact_mod_cast (Finset.sum_bij (fun r _ ↦ (e (finSumFinEquiv (Sum.inl r)) : Fin k))
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hv : (e (finSumFinEquiv (Sum.inl r)) : Fin k).val = r.val := by simp [e]
      rw [hv]; exact (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective (e.injective h)))
    (fun r hr ↦ ⟨⟨r.val, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, by ext; simp [e]⟩)
    (fun _ _ ↦ rfl)).symm

private lemma walkPrefixSum_split_finCongr_add {a b k : ℕ} (hab : a + b = k)
    (c : Fin k → ℕ) {t : ℕ} (ht : t ≤ b) :
    walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) (a + t) =
      walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) a +
        walkPrefixSum (fun r : Fin b ↦
          (c (finCongr hab (finSumFinEquiv (Sum.inr r))) : ℤ) - 1) t := by
  let e : Fin (a + b) ≃ Fin k := finCongr hab
  rw [walkPrefixSum_sub_one_eq c (by omega), walkPrefixSum_sub_one_eq c (by omega),
    walkPrefixSum_sub_one_eq _ ht]
  have hsum : (∑ r : Fin k with r.val < a + t, c r) =
      (∑ r : Fin k with r.val < a, c r) +
        ∑ j : Fin b with j.val < t, c (e (finSumFinEquiv (Sum.inr j))) := by
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin k ↦ r.val < a)
        (Finset.univ.filter fun r : Fin k ↦ a ≤ r.val ∧ r.val < a + t) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : (Finset.univ.filter fun r : Fin k ↦ r.val < a + t) =
        (Finset.univ.filter fun r : Fin k ↦ r.val < a) ∪
          (Finset.univ.filter fun r : Fin k ↦ a ≤ r.val ∧ r.val < a + t) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1; symm
    refine Finset.sum_bij (fun j _ ↦ (e (finSumFinEquiv (Sum.inr j)) : Fin k))
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hv : (e (finSumFinEquiv (Sum.inr j)) : Fin k).val = a + j.val := by simp [e]
        have hjt : j.val < t := (Finset.mem_filter.mp hj).2
        omega⟩)
      (fun _ _ _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective (e.injective h)))
      (fun r hr ↦ by
        have hb := (Finset.mem_filter.mp hr).2
        refine ⟨⟨r.val - a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by ext; simp [e]; omega⟩)
      (fun _ _ ↦ rfl)
  have hsumZ : ((∑ r : Fin k with r.val < a + t, c r : ℕ) : ℤ) =
      ((∑ r : Fin k with r.val < a, c r : ℕ) : ℤ) +
        ((∑ j : Fin b with j.val < t, c (e (finSumFinEquiv (Sum.inr j))) : ℕ) : ℤ) := by
    exact_mod_cast hsum
  push_cast [hsumZ]; ring

end Helpers

/-! ### 1. Point-mass and tail bounds for `centeredPoissonWalk` under `excursionEvent` -/

section PointMassAndTail

private lemma div_eight_le_succ_sq_div_four {a d : ℕ} (ha : 1 ≤ a) :
    (d : ℝ) ^ 2 / (8 * (a : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((a + 1 : ℕ) : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos a)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
  have hd_sq : (d : ℝ) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have ha_le : (a + 1 : ℝ) ≤ 2 * (a : ℝ) := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have h1 : (d : ℝ) ^ 2 * (4 * ((a + 1 : ℕ) : ℝ)) ≤ (d : ℝ) ^ 2 * (8 * (a : ℝ)) := by
    push_cast; nlinarith [sq_nonneg (d : ℝ)]
  have h2 : (d : ℝ) ^ 2 * (8 * (a : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * (8 * (a : ℝ)) :=
    mul_le_mul_of_nonneg_right hd_sq (by positivity)
  linarith

/-- **Point-mass bound for `centeredPoissonWalk` under `excursionEvent`**:
there exists `C > 0` such that for all `1 ≤ k ≤ n - 1` and `1 ≤ d`,
`P_n(S_k = d) ≤ C * (n / (n - k))^(3/2) * d * exp(-d^2 / (8(n - k))) * nonnegPoissonBridgeProb k d`.
-/
theorem exists_const_prob_cond_excursion_centeredPoissonWalk_eq_le :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {n k : ℕ}, 1 ≤ k → k ≤ n - 1 → ∀ {d : ℕ}, 1 ≤ d →
      ∀ {X : Fin (n + 1) → Ω → ℕ},
      iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
      (P[| Combinatorics.excursionEvent X]).real
          {ω | centeredPoissonWalk X k ω = (d : ℤ)} ≤
        C * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (d : ℝ) *
          Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) *
          nonnegPoissonBridgeProb k d := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := Combinatorics.borelWeight_ge_const_mul
  refine ⟨8 / c₀, by positivity, ?_⟩
  intro Ω _ P n k hk1 hkn d hd1 X hindep hlaw
  have hkn' : k ≤ n := hkn.trans (Nat.sub_le n 1)
  have hnk_pos : 1 ≤ n - k := by omega
  have hnkR_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk_pos
  have hn1R_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [prob_cond_excursion_centeredPoissonWalk_eq hk1 hkn' d hindep hlaw]
  have hbw_ge : c₀ * (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      Combinatorics.borelWeight (n + 1) := hc₀ (n + 1) (Nat.succ_pos n)
  have hbw_pos : 0 < Combinatorics.borelWeight (n + 1) :=
    Combinatorics.borelWeight_pos (Nat.succ_pos n)
  have hden_pos : 0 < c₀ * (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by positivity
  have hjanson := excursionSuffixHitProb_le_janson (n - k) d
  have hexp_le : Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((n - k + 1 : ℕ) : ℝ))) ≤
      Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_eight_le_succ_sq_div_four (d := d) hnk_pos
  have hd_ratio : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    push_cast; linarith
  have hnk_rpow : ((n - k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hnkR_pos _)
      (Real.rpow_le_rpow hnkR_pos.le (by push_cast; linarith) (by positivity))
  have hsuff_le : excursionSuffixHitProb (n - k) d ≤
      2 * (d : ℝ) * (((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
        Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) := by
    calc excursionSuffixHitProb (n - k) d
        ≤ ((d + 1 : ℕ) : ℝ) * (((n - k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
            Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((n - k + 1 : ℕ) : ℝ))) := hjanson
      _ ≤ (2 * (d : ℝ)) * (((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
            Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) := by
            refine mul_le_mul (mul_le_mul hd_ratio hnk_rpow (by positivity) (by positivity))
              hexp_le (Real.exp_nonneg _) (by positivity)
  have hratio_clean : (((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) /
      (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      (2 : ℝ) ^ (3 / 2 : ℝ) * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
    have hinv_eq : (((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) / (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
        (((n + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_neg hnkR_pos.le, Real.rpow_neg hn1R_pos.le, inv_div_inv,
        Real.div_rpow hn1R_pos.le hnkR_pos.le]
    rw [hinv_eq, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hnkR_pos.le
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    push_cast; linarith
  have h2rpow4 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  calc (nonnegPoissonBridgeProb k d * excursionSuffixHitProb (n - k) d) /
          Combinatorics.borelWeight (n + 1)
      ≤ (nonnegPoissonBridgeProb k d *
          (2 * (d : ℝ) * (((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
            Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))))) /
          (c₀ * (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :=
          div_le_div₀ (mul_nonneg (nonnegPoissonBridgeProb_nonneg k d) (by positivity))
            (mul_le_mul_of_nonneg_left hsuff_le (nonnegPoissonBridgeProb_nonneg k d))
            hden_pos hbw_ge
    _ = (2 / c₀) * ((((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) /
          (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) * (d : ℝ) *
          Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) *
          nonnegPoissonBridgeProb k d := by ring
    _ ≤ (2 / c₀) * ((2 : ℝ) ^ (3 / 2 : ℝ) * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) *
          (d : ℝ) * Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) *
          nonnegPoissonBridgeProb k d := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio_clean (by positivity)) (by positivity))
            (Real.exp_nonneg _)) (nonnegPoissonBridgeProb_nonneg k d)
    _ ≤ (2 / c₀) * (4 * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) *
          (d : ℝ) * Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) *
          nonnegPoissonBridgeProb k d := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2rpow4 (by positivity)) (by positivity))
            (by positivity)) (Real.exp_nonneg _)) (nonnegPoissonBridgeProb_nonneg k d)
    _ = (8 / c₀) * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (d : ℝ) *
          Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) *
          nonnegPoissonBridgeProb k d := by ring

private lemma prob_cond_excursion_centeredPoissonWalk_ge_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} (hkn : k ≤ n) {x : ℕ} (_hx1 : 1 ≤ x)
    {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    (P[| Combinatorics.excursionEvent X]).real
        {ω | (x : ℤ) ≤ centeredPoissonWalk X k ω} =
      ∑ d ∈ Finset.Icc x n,
        (P[| Combinatorics.excursionEvent X]).real
          {ω | centeredPoissonWalk X k ω = (d : ℤ)} := by
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i
  have hpush : ∀ S : Set (Fin (n + 1) → ℕ),
      (P[| Combinatorics.excursionEvent X]).real ((fun ω i ↦ X i ω) ⁻¹' S) =
      ((poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent canonX]).real S :=
    cond_excursion_real_preimage hindep hlaw
  have hpre_ge : {ω | (x : ℤ) ≤ centeredPoissonWalk X k ω} =
      (fun ω i ↦ X i ω) ⁻¹' {c | (x : ℤ) ≤ centeredPoissonWalk canonX k c} := by
    ext ω; simp [centeredPoissonWalk_def, canonX]
  have hpre_eq : ∀ d : ℕ, {ω | centeredPoissonWalk X k ω = (d : ℤ)} =
      (fun ω i ↦ X i ω) ⁻¹' {c | centeredPoissonWalk canonX k c = (d : ℤ)} := fun d ↦ by
    ext ω; simp [centeredPoissonWalk_def, canonX]
  rw [hpre_ge, hpush]; simp_rw [hpre_eq, hpush]
  let μ := (poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent canonX]
  have hrestrict : ∀ S : Set (Fin (n + 1) → ℕ),
      μ.real S = μ.real (Combinatorics.excursionEvent canonX ∩ S) := fun S ↦ by
    simp only [μ, measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm, Set.inter_left_comm,
      Set.inter_self]
  rw [hrestrict]
  conv_rhs => enter [2, d]; rw [hrestrict]
  have hunion : (Combinatorics.excursionEvent canonX ∩
        {c | (x : ℤ) ≤ centeredPoissonWalk canonX k c}) =
      ⋃ d ∈ Finset.Icc x n,
        (Combinatorics.excursionEvent canonX ∩ {c | centeredPoissonWalk canonX k c = (d : ℤ)}) := by
    ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨fun ⟨hexc, hge⟩ ↦ ?_, fun ⟨d, ⟨hxd, _⟩, hexc, heq⟩ ↦ ⟨hexc, by omega⟩⟩
    have hle := centeredPoissonWalk_add_le_of_mem_excursionEvent hexc hkn
    have hnn := centeredPoissonWalk_nonneg_of_mem_excursionEvent hexc hkn
    let d := (centeredPoissonWalk canonX k c).toNat
    have hdZ : (d : ℤ) = centeredPoissonWalk canonX k c := Int.toNat_of_nonneg hnn
    rw [← hdZ] at hge hle
    refine ⟨d, ⟨?_, ?_⟩, hexc, hdZ.symm⟩ <;> omega
  rw [hunion]
  exact measureReal_biUnion_finset
    (fun d₁ _ d₂ _ hne ↦ Set.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne (by
      have h1 : centeredPoissonWalk canonX k c = (d₁ : ℤ) := hc₁.2
      have h2 : centeredPoissonWalk canonX k c = (d₂ : ℤ) := hc₂.2
      omega))
    (fun _ _ ↦ MeasurableSet.of_discrete)

/-- **Upper-tail bound for `centeredPoissonWalk` under `excursionEvent`**:
there exists `C > 0` such that for all `1 ≤ k ≤ n - 1` and `1 ≤ x`,
`P_n(S_k ≥ x) ≤
  C * (n / (n - k))^(3/2) * ∑ d ∈ Finset.Icc x n, d * nonnegPoissonBridgeProb k d`. -/
theorem exists_const_prob_cond_excursion_centeredPoissonWalk_ge_le :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {n k : ℕ}, 1 ≤ k → k ≤ n - 1 → ∀ {x : ℕ}, 1 ≤ x →
      ∀ {X : Fin (n + 1) → Ω → ℕ},
      iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
      (P[| Combinatorics.excursionEvent X]).real
          {ω | (x : ℤ) ≤ centeredPoissonWalk X k ω} ≤
        C * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          ∑ d ∈ Finset.Icc x n, (d : ℝ) * nonnegPoissonBridgeProb k d := by
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_const_prob_cond_excursion_centeredPoissonWalk_eq_le
  refine ⟨C, hC_pos, fun {Ω} _ {P n k} hk1 hkn {x} hx1 {X} hindep hlaw ↦ ?_⟩
  rw [prob_cond_excursion_centeredPoissonWalk_ge_eq_sum
    (hkn.trans (Nat.sub_le n 1)) hx1 hindep hlaw, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd1 : 1 ≤ d := hx1.trans (Finset.mem_Icc.mp hd).1
  have hexp_le : Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ)) := by positivity
      rw [neg_div]; linarith)
  calc (P[| Combinatorics.excursionEvent X]).real
          {ω | centeredPoissonWalk X k ω = (d : ℤ)}
      ≤ C * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (d : ℝ) *
          Real.exp (-(d : ℝ) ^ 2 / (8 * ((n - k : ℕ) : ℝ))) *
          nonnegPoissonBridgeProb k d := hC_bound hk1 hkn hd1 hindep hlaw
    _ ≤ C * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          ((d : ℝ) * nonnegPoissonBridgeProb k d) := by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le
              (by positivity : 0 ≤ C * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (d : ℝ)))
            (nonnegPoissonBridgeProb_nonneg k d)
          linarith [show C * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (d : ℝ) * 1 *
            nonnegPoissonBridgeProb k d = C * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
              ((d : ℝ) * nonnegPoissonBridgeProb k d) by ring]

end PointMassAndTail

/-! ### 2. Last-zero decomposition and bridge bounds -/

section BridgeBounds

/-- Probability under `poissonPiMeasure m` that the centered Poisson walk stays strictly positive
on `1 ≤ j ≤ m` and ends at level `s : ℕ`. -/
noncomputable def strictPosBridgeProb (m s : ℕ) : ℝ :=
  (poissonPiMeasure m).real
    {c : Fin m → ℕ |
      IsStrictPosPrefix (fun r : Fin m ↦ (c r : ℤ) - 1) ∧
        walkPrefixSum (fun r : Fin m ↦ (c r : ℤ) - 1) m = (s : ℤ)}

/-- Nonnegativity of `ProbabilityTheory.strictPosBridgeProb`. -/
theorem strictPosBridgeProb_nonneg (m s : ℕ) : 0 ≤ strictPosBridgeProb m s :=
  measureReal_nonneg

/-- **Last-zero decomposition of `nonnegPoissonBridgeProb`**: for `1 ≤ k` and `1 ≤ s`,
splitting at the last time `i ∈ {0, ..., k - 1}` where `S_i = 0` gives
`nonnegPoissonBridgeProb k s =
  ∑ i < k, nonnegPoissonBridgeProb i 0 * strictPosBridgeProb (k - i) s`. -/
theorem nonnegPoissonBridgeProb_eq_sum_strictPos {k s : ℕ} (hk1 : 1 ≤ k) (hs1 : 1 ≤ s) :
    nonnegPoissonBridgeProb k s =
      ∑ i ∈ Finset.range k, nonnegPoissonBridgeProb i 0 * strictPosBridgeProb (k - i) s := by
  let B : Set (Fin k → ℕ) :=
    {c : Fin k → ℕ |
      (∀ j, 1 ≤ j → j ≤ k → 0 ≤ walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) j) ∧
        walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) k = (s : ℤ)}
  let E : ℕ → Set (Fin k → ℕ) := fun i ↦
    B ∩ {c : Fin k → ℕ |
      walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) i = 0 ∧
        ∀ j, i < j → j ≤ k → 0 < walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) j}
  have hB_eq : B = ⋃ i ∈ Finset.range k, E i := by
    ext c; simp only [Set.mem_iUnion, Finset.mem_range, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hc ↦ ?_, fun ⟨_, _, hc, _⟩ ↦ hc⟩
    let Zs : Finset ℕ := (Finset.range k).filter fun i ↦
      walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) i = 0
    have h0 : 0 ∈ Zs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, by simp⟩
    let i₀ := Zs.max' ⟨0, h0⟩
    have hi₀_mem : i₀ ∈ Zs := Finset.max'_mem Zs ⟨0, h0⟩
    refine ⟨i₀, Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1, hc,
      (Finset.mem_filter.mp hi₀_mem).2, fun j hij hjk ↦ ?_⟩
    refine lt_of_le_of_ne (hc.1 j (by omega) hjk) fun hzero ↦ ?_
    rcases lt_or_eq_of_le hjk with hlt | rfl
    · exact absurd (Finset.le_max' Zs j
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hzero.symm⟩)) (not_le.mpr hij)
    · rw [hc.2] at hzero; omega
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint E := by
    intro i₁ hi₁ i₂ hi₂ hne
    refine Set.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos := hc₁.2.2 i₂ hlt (Finset.mem_range.mp hi₂).le; rw [hc₂.2.1] at hpos; omega
    · have hpos := hc₂.2.2 i₁ hgt (Finset.mem_range.mp hi₁).le; rw [hc₁.2.1] at hpos; omega
  change (poissonPiMeasure k).real B = _
  rw [hB_eq, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hsum_len : i + (k - i) = k := Nat.add_sub_of_le hik.le
  let e : Fin (i + (k - i)) ≃ Fin k := finCongr hsum_len
  let split : (Fin k → ℕ) → (Fin i → ℕ) × (Fin (k - i) → ℕ) := fun c ↦
    (fun r : Fin i ↦ c (e (finSumFinEquiv (Sum.inl r))),
     fun t : Fin (k - i) ↦ c (e (finSumFinEquiv (Sum.inr t))))
  let A₁ : Set (Fin i → ℕ) :=
    {u : Fin i → ℕ |
      (∀ j, 1 ≤ j → j ≤ i → 0 ≤ walkPrefixSum (fun r : Fin i ↦ (u r : ℤ) - 1) j) ∧
        walkPrefixSum (fun r : Fin i ↦ (u r : ℤ) - 1) i = 0}
  let A₂ : Set (Fin (k - i) → ℕ) :=
    {v : Fin (k - i) → ℕ |
      IsStrictPosPrefix (fun t : Fin (k - i) ↦ (v t : ℤ) - 1) ∧
        walkPrefixSum (fun t : Fin (k - i) ↦ (v t : ℤ) - 1) (k - i) = (s : ℤ)}
  have hEi : E i = split ⁻¹' (A₁ ×ˢ A₂) := by
    ext c; simp only [E, B, A₁, A₂, split, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_ofPred_eq, isStrictPosPrefix_iff]
    constructor
    · rintro ⟨⟨hall, hSk⟩, hSi, hgt⟩
      refine ⟨⟨fun j hj1 hji ↦ ?_, ?_⟩, ⟨fun t ht1 htki ↦ ?_, ?_⟩⟩
      · rw [← walkPrefixSum_split_finCongr_left hsum_len c hji]; exact hall j hj1 (hji.trans hik.le)
      · rw [← walkPrefixSum_split_finCongr_left hsum_len c le_rfl]; exact hSi
      · have hstep := walkPrefixSum_split_finCongr_add hsum_len c htki
        have hpos := hgt (i + t) (by omega) (by omega)
        dsimp only [e]; omega
      · have hstep := walkPrefixSum_split_finCongr_add hsum_len c le_rfl
        have hcong : walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) (i + (k - i)) =
            walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) k := congrArg _ hsum_len
        dsimp only [e]; omega
    · rintro ⟨⟨hall1, hSi⟩, ⟨hgt2, hSk⟩⟩
      have hSi' : walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) i = 0 :=
        (walkPrefixSum_split_finCongr_left hsum_len c le_rfl).trans hSi
      have hSk' : walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) k = (s : ℤ) := by
        have hstep := walkPrefixSum_split_finCongr_add hsum_len c le_rfl
        have hcong : walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) (i + (k - i)) =
            walkPrefixSum (fun r : Fin k ↦ (c r : ℤ) - 1) k := congrArg _ hsum_len
        dsimp only [e] at hSk; omega
      refine ⟨⟨fun j hj1 hjk ↦ ?_, hSk'⟩, hSi', fun j hij hjk ↦ ?_⟩
      · rcases le_or_gt j i with hji | hij
        · rw [walkPrefixSum_split_finCongr_left hsum_len c hji]; exact hall1 j hj1 hji
        · have ht1 : 1 ≤ j - i := by omega
          have htki : j - i ≤ k - i := by omega
          have hstep := walkPrefixSum_split_finCongr_add hsum_len c htki
          rw [show i + (j - i) = j by omega] at hstep
          have hpos := hgt2 (j - i) ht1 htki
          dsimp only [e] at hpos; omega
      · have ht1 : 1 ≤ j - i := by omega
        have htki : j - i ≤ k - i := by omega
        have hstep := walkPrefixSum_split_finCongr_add hsum_len c htki
        rw [show i + (j - i) = j by omega] at hstep
        have hpos := hgt2 (j - i) ht1 htki
        dsimp only [e] at hpos; omega
  rw [hEi, measureReal_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    poissonPiMeasure_map_split_finCongr hsum_len, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]
  rfl

private lemma poissonPiMeasure_cyclicShiftFin_invariant (m : ℕ) (r : Fin m) :
    (poissonPiMeasure m).map (fun c : Fin m → ℕ ↦ cyclicShiftFin c r) = poissonPiMeasure m := by
  let _ : NeZero m := ⟨by rintro rfl; exact Fin.elim0 r⟩
  let μ_shift : Measure (Fin m → ℕ) :=
    (poissonPiMeasure m).map (fun c : Fin m → ℕ ↦ cyclicShiftFin c r)
  have hprob : IsProbabilityMeasure μ_shift :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  change μ_shift = poissonPiMeasure m
  refine Measure.ext_of_measureReal_singleton fun c ↦ ?_
  have hpre :
      ((fun y : Fin m → ℕ ↦ cyclicShiftFin y r) ⁻¹' ({c} : Set (Fin m → ℕ))) =
        {cyclicShiftFin c (-r)} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, cyclicShiftFin_add, add_neg_cancel, cyclicShiftFin_zero],
      fun h ↦ by rw [h, cyclicShiftFin_add, neg_add_cancel, cyclicShiftFin_zero]⟩
  dsimp only [μ_shift]
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton c),
    hpre, ← measureReal_def, poissonPiMeasure_real_singleton, poissonPiMeasure_real_singleton]
  congr 1; exact Fintype.prod_equiv (cyclicShiftFinPerm (-r)) _ _ fun _ ↦ rfl

/-- Positivity cyclic-shift bound for `strictPosBridgeProb m s` (`1 ≤ m`, `1 ≤ s`):
`strictPosBridgeProb m s ≤ (s / m) * P(∑_{i < m} (X_i - 1) = s)`. -/
theorem strictPosBridgeProb_le_mul_prob_sum {m s : ℕ} (hm1 : 1 ≤ m) (hs1 : 1 ≤ s) :
    strictPosBridgeProb m s ≤
      ((s : ℝ) / (m : ℝ)) *
        (poissonPiMeasure m).real {c : Fin m → ℕ | ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)} := by
  let F : (Fin m → ℤ) → ℝ := fun w ↦ if ∑ i : Fin m, w i = (s : ℤ) then 1 else 0
  have hcyc := integral_indicator_isStrictPosPrefix_le (P := poissonPiMeasure m) (F := F) hm1
    (ξ := fun i : Fin m ↦ fun c : Fin m → ℕ ↦ (c i : ℤ) - 1)
    Measurable.of_discrete.aemeasurable
    (fun r ↦ by
      have hperm : (fun c : Fin m → ℕ ↦ cyclicShiftFin (fun i ↦ (c i : ℤ) - 1) r) =
          (fun c : Fin m → ℕ ↦ fun i ↦ (c i : ℤ) - 1) ∘
            (fun c : Fin m → ℕ ↦ cyclicShiftFin c r) := rfl
      rw [hperm, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        poissonPiMeasure_cyclicShiftFin_invariant m r])
    Measurable.of_discrete
    (fun w ↦ by dsimp [F]; split_ifs <;> norm_num)
    (fun w r ↦ by
      dsimp only [F]
      have hsum_eq : ∑ i : Fin m, cyclicShiftFin w r i = ∑ i : Fin m, w i :=
        Fintype.sum_equiv (cyclicShiftFinPerm r) _ _ fun _ ↦ rfl
      by_cases h1 : ∑ i : Fin m, w i = (s : ℤ)
      · have h2 : ∑ i : Fin m, cyclicShiftFin w r i = (s : ℤ) := hsum_eq.trans h1
        simp only [h1, h2, ↓reduceIte]
      · have h2 : ∑ i : Fin m, cyclicShiftFin w r i ≠ (s : ℤ) := fun h ↦ h1 (hsum_eq.symm.trans h)
        simp only [h1, h2, ↓reduceIte])
    (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun c ↦ by
        change ‖if ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ) then (1 : ℝ) else 0‖ ≤ 1
        split_ifs <;> norm_num))
  have hlhs : ∫ c in {c : Fin m → ℕ | IsStrictPosPrefix (fun i ↦ (c i : ℤ) - 1)},
      F (fun i ↦ (c i : ℤ) - 1) ∂(poissonPiMeasure m) = strictPosBridgeProb m s := by
    rw [← integral_indicator₀ MeasurableSet.of_discrete.nullMeasurableSet]
    have hind_eq :
        ({c : Fin m → ℕ | IsStrictPosPrefix (fun i ↦ (c i : ℤ) - 1)}.indicator
          fun c : Fin m → ℕ ↦ F (fun i ↦ (c i : ℤ) - 1)) =
        ({c : Fin m → ℕ | IsStrictPosPrefix (fun r : Fin m ↦ (c r : ℤ) - 1) ∧
          walkPrefixSum (fun r : Fin m ↦ (c r : ℤ) - 1) m = (s : ℤ)}).indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext c
      have hF_c : F (fun i ↦ (c i : ℤ) - 1) =
          if ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ) then (1 : ℝ) else 0 := rfl
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, walkPrefixSum_self, hF_c]
      by_cases h1 : IsStrictPosPrefix (fun i ↦ (c i : ℤ) - 1) <;>
        by_cases h2 : ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)
      · simp only [h1, h2, and_self, ↓reduceIte]
      · simp only [h1, h2, and_false, ↓reduceIte]
      · simp only [h1, h2, false_and, ↓reduceIte]
      · simp only [h1, h2, and_self, ↓reduceIte]
    rw [hind_eq, integral_indicator_const 1 MeasurableSet.of_discrete, smul_eq_mul, mul_one]; rfl
  have hrhs : ∫ c in {c : Fin m → ℕ | 0 < ∑ i : Fin m, ((c i : ℤ) - 1)},
      F (fun i ↦ (c i : ℤ) - 1) *
        ((min (∑ i : Fin m, ((c i : ℤ) - 1)) (m : ℤ) : ℤ) : ℝ) ∂(poissonPiMeasure m) ≤
      (s : ℝ) *
        (poissonPiMeasure m).real {c : Fin m → ℕ | ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)} := by
    rw [← integral_indicator₀ MeasurableSet.of_discrete.nullMeasurableSet]
    have hpt : ∀ c : Fin m → ℕ,
        ({c' : Fin m → ℕ | 0 < ∑ i : Fin m, ((c' i : ℤ) - 1)}.indicator
          (fun c' : Fin m → ℕ ↦ F (fun i ↦ (c' i : ℤ) - 1) *
            ((min (∑ i : Fin m, ((c' i : ℤ) - 1)) (m : ℤ) : ℤ) : ℝ))) c ≤
        ({c' : Fin m → ℕ | ∑ i : Fin m, ((c' i : ℤ) - 1) = (s : ℤ)}.indicator
          (fun _ ↦ (s : ℝ))) c := by
      intro c
      have hF_c : F (fun i ↦ (c i : ℤ) - 1) =
          if ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ) then (1 : ℝ) else 0 := rfl
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hF_c]
      by_cases hsum : ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)
      · simp only [hsum, ↓reduceIte, one_mul]
        split_ifs
        · exact_mod_cast min_le_left (s : ℤ) (m : ℤ)
        · exact Nat.cast_nonneg s
      · simp only [hsum, ↓reduceIte, zero_mul]
        split_ifs <;> exact le_rfl
    have hint1 : Integrable
        ({c' : Fin m → ℕ | 0 < ∑ i : Fin m, ((c' i : ℤ) - 1)}.indicator
          (fun c' : Fin m → ℕ ↦ F (fun i ↦ (c' i : ℤ) - 1) *
            ((min (∑ i : Fin m, ((c' i : ℤ) - 1)) (m : ℤ) : ℤ) : ℝ)))
        (poissonPiMeasure m) := by
      refine (integrable_const (s : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with c
      have hF_c : F (fun i ↦ (c i : ℤ) - 1) =
          if ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ) then (1 : ℝ) else 0 := rfl
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hF_c, Real.norm_eq_abs]
      by_cases hsum : ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)
      · simp only [hsum, ↓reduceIte, one_mul]
        split_ifs
        · rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((min (s : ℤ) (m : ℤ) : ℤ) : ℝ))]
          exact_mod_cast min_le_left (s : ℤ) (m : ℤ)
        · rw [abs_zero]
          exact Nat.cast_nonneg s
      · simp only [hsum, ↓reduceIte, zero_mul]
        split_ifs <;> simp [Nat.cast_nonneg s]
    calc ∫ c, _ ∂(poissonPiMeasure m)
        ≤ ∫ c, ({c' : Fin m → ℕ | ∑ i : Fin m, ((c' i : ℤ) - 1) = (s : ℤ)}.indicator
            (fun _ ↦ (s : ℝ))) c ∂(poissonPiMeasure m) :=
            integral_mono hint1 ((integrable_const (s : ℝ)).indicator MeasurableSet.of_discrete) hpt
      _ = (s : ℝ) *
            (poissonPiMeasure m).real {c : Fin m → ℕ | ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)} := by
            rw [integral_indicator_const (s : ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
  rw [hlhs] at hcyc
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  calc strictPosBridgeProb m s
      ≤ (m : ℝ)⁻¹ * _ := hcyc
    _ ≤ (m : ℝ)⁻¹ * ((s : ℝ) *
          (poissonPiMeasure m).real {c : Fin m → ℕ | ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)}) :=
          mul_le_mul_of_nonneg_left hrhs (inv_nonneg.mpr hm_pos.le)
    _ = ((s : ℝ) / (m : ℝ)) *
          (poissonPiMeasure m).real {c : Fin m → ℕ | ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)} := by
          rw [div_eq_inv_mul]; ring

/-- Local `m ^ (-3/2)` bound on `strictPosBridgeProb m s` (`1 ≤ m`, `1 ≤ s`). -/
theorem strictPosBridgeProb_le_mul_rpow {m s : ℕ} (hm1 : 1 ≤ m) (hs1 : 1 ≤ s) :
    strictPosBridgeProb m s ≤ (s : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hsum : (poissonPiMeasure m).real {c : Fin m → ℕ | ∑ i : Fin m, ((c i : ℤ) - 1) = (s : ℤ)} ≤
      (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [prob_sum_sub_eq_poissonPiMeasure]; exact poissonMeasure_real_sub_eq_le_inv_sqrt hm1 (s : ℤ)
  calc strictPosBridgeProb m s
      ≤ ((s : ℝ) / (m : ℝ)) * _ := strictPosBridgeProb_le_mul_prob_sum hm1 hs1
    _ ≤ ((s : ℝ) / (m : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (s : ℝ) * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ)⁻¹) := by rw [div_eq_mul_inv]; ring
    _ = (s : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 2; norm_num

private lemma summable_succ_rpow_neg_three_halves :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).congr fun n ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]
  exact h1.comp_injective Nat.succ_injective

/-- **Pointwise `s * k ^ (-3/2)` bound on `nonnegPoissonBridgeProb k s`**:
there exists `C > 0` such that for all `1 ≤ k` and `1 ≤ s`,
`nonnegPoissonBridgeProb k s ≤ C * s * k ^ (-3/2)`. -/
theorem exists_const_nonnegPoissonBridgeProb_le :
    ∃ C > 0, ∀ {k s : ℕ}, 1 ≤ k → 1 ≤ s →
      nonnegPoissonBridgeProb k s ≤ C * (s : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let S₃₂ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  have hS₃₂_pos : 0 < S₃₂ :=
    summable_succ_rpow_neg_three_halves.tsum_pos
      (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 0 (by simp)
  refine ⟨Real.exp 1 * (2 * (2 : ℝ) ^ (3 / 2 : ℝ) * S₃₂), by positivity, ?_⟩
  intro k s hk1 hs1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [nonnegPoissonBridgeProb_eq_sum_strictPos hk1 hs1]
  have h0_le : ∀ i : ℕ, nonnegPoissonBridgeProb i 0 ≤
      Real.exp 1 * ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun i ↦ by
    rw [nonnegPoissonBridgeProb_zero_eq]
    exact mul_le_mul_of_nonneg_left
      (Combinatorics.borelWeight_le_rpow_neg_three_halves (Nat.succ_pos i)) (Real.exp_nonneg 1)
  have hhalf_rpow : ∀ a : ℕ, k ≤ 2 * a →
      (a : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge : (k : ℝ) / 2 ≤ (a : ℝ) := by
      have : (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha
      linarith
    calc (a : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ((k : ℝ) / 2) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg ha_pos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hge (by positivity))
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hk_pos.le,
              Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  have hsplit : Finset.range k = Finset.range (k / 2) ∪ Finset.Ico (k / 2) k := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (k / 2)) (Finset.Ico (k / 2) k) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
  have hleft : ∑ i ∈ Finset.range (k / 2),
      ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * S₃₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    calc ∑ i ∈ Finset.range (k / 2),
            ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (∑ i ∈ Finset.range (k / 2), ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
            ((2 : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (hhalf_rpow (k - i) (by have := Finset.mem_range.mp hi; omega))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ S₃₂ * ((2 : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (summable_succ_rpow_neg_three_halves.sum_le_tsum _
                fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * S₃₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  have hright : ∑ i ∈ Finset.Ico (k / 2) k,
      ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * S₃₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hsum_shift : ∑ i ∈ Finset.Ico (k / 2) k, ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ S₃₂ := by
      have hbij : ∑ i ∈ Finset.Ico (k / 2) k, ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          ∑ j ∈ Finset.range (k - k / 2), ((j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_bij (fun i _ ↦ k - i - 1)
          (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have := Finset.mem_Ico.mp hi₁; have := Finset.mem_Ico.mp hi₂; omega)
          (fun j hj ↦ ⟨k - 1 - j, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hj; omega),
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun i hi ↦ by have hlt := (Finset.mem_Ico.mp hi).2; congr 2; omega)
      rw [hbij]
      exact summable_succ_rpow_neg_three_halves.sum_le_tsum _
        fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc ∑ i ∈ Finset.Ico (k / 2) k,
            ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ((2 : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ))) *
            ∑ i ∈ Finset.Ico (k / 2) k, ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
              (hhalf_rpow (i + 1) (by have := (Finset.mem_Ico.mp hi).1; omega))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ((2 : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ))) * S₃₂ :=
            mul_le_mul_of_nonneg_left hsum_shift (by positivity)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * S₃₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  calc ∑ i ∈ Finset.range k, nonnegPoissonBridgeProb i 0 * strictPosBridgeProb (k - i) s
      ≤ Real.exp 1 * (s : ℝ) * ∑ i ∈ Finset.range k,
          ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          calc nonnegPoissonBridgeProb i 0 * strictPosBridgeProb (k - i) s
              ≤ (Real.exp 1 * ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
                  ((s : ℝ) * ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
                  mul_le_mul (h0_le i) (strictPosBridgeProb_le_mul_rpow (by omega) hs1)
                    (strictPosBridgeProb_nonneg _ _) (by positivity)
            _ = _ := by ring
    _ = Real.exp 1 * (s : ℝ) *
          ((∑ i ∈ Finset.range (k / 2),
              ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) +
            ∑ i ∈ Finset.Ico (k / 2) k,
              ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k - i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [hsplit, Finset.sum_union hdisj]
    _ ≤ Real.exp 1 * (s : ℝ) *
          ((2 : ℝ) ^ (3 / 2 : ℝ) * S₃₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) +
            (2 : ℝ) ^ (3 / 2 : ℝ) * S₃₂ * (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by positivity)
    _ = Real.exp 1 * (2 * (2 : ℝ) ^ (3 / 2 : ℝ) * S₃₂) * (s : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
          ring

private lemma sum_mul_strictPosBridgeProb_le_of_tail {m x n : ℕ} (hm1 : 1 ≤ m) (hx1 : 1 ≤ x)
    {T : ℝ} (htail : (poissonMeasure (m : ℝ≥0)).real {u : ℕ | (x : ℤ) ≤ (u : ℤ) - (m : ℤ)} ≤ T) :
    ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb m s ≤ 2 * Real.sqrt T := by
  let Z : (Fin m → ℕ) → ℤ := fun c ↦ ∑ i : Fin m, ((c i : ℤ) - 1)
  let F : (Fin m → ℤ) → ℝ := fun w ↦
    if (x : ℤ) ≤ ∑ i : Fin m, w i ∧ ∑ i : Fin m, w i ≤ (n : ℤ) then
      ((∑ i : Fin m, w i : ℤ) : ℝ)
    else 0
  have hcyc := integral_indicator_isStrictPosPrefix_le (P := poissonPiMeasure m) (F := F) hm1
    (ξ := fun i : Fin m ↦ fun c : Fin m → ℕ ↦ (c i : ℤ) - 1)
    Measurable.of_discrete.aemeasurable
    (fun r ↦ by
      have hperm : (fun c : Fin m → ℕ ↦ cyclicShiftFin (fun i ↦ (c i : ℤ) - 1) r) =
          (fun c : Fin m → ℕ ↦ fun i ↦ (c i : ℤ) - 1) ∘
            (fun c : Fin m → ℕ ↦ cyclicShiftFin c r) := rfl
      rw [hperm, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        poissonPiMeasure_cyclicShiftFin_invariant m r])
    Measurable.of_discrete
    (fun w ↦ by
      dsimp [F]
      split_ifs with h
      · exact_mod_cast (Nat.cast_nonneg x).trans h.1
      · exact le_rfl)
    (fun w r ↦ by
      dsimp only [F]
      have hsum_eq : ∑ i : Fin m, cyclicShiftFin w r i = ∑ i : Fin m, w i :=
        Fintype.sum_equiv (cyclicShiftFinPerm r) _ _ fun _ ↦ rfl
      by_cases h1 : (x : ℤ) ≤ ∑ i : Fin m, w i ∧ ∑ i : Fin m, w i ≤ (n : ℤ)
      · simp only [h1, hsum_eq]
      · have h2 : ¬((x : ℤ) ≤ ∑ i : Fin m, cyclicShiftFin w r i ∧
            ∑ i : Fin m, cyclicShiftFin w r i ≤ (n : ℤ)) := by
          rw [hsum_eq]; exact h1
        simp only [h1, h2, ↓reduceIte])
    (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (n : ℝ)
      (Filter.Eventually.of_forall fun c ↦ by
        change ‖if (x : ℤ) ≤ ∑ i : Fin m, ((c i : ℤ) - 1) ∧
            ∑ i : Fin m, ((c i : ℤ) - 1) ≤ (n : ℤ) then
          ((∑ i : Fin m, ((c i : ℤ) - 1) : ℤ) : ℝ) else 0‖ ≤ (n : ℝ)
        split_ifs with h
        · rw [Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast (Nat.cast_nonneg x).trans h.1)]
          exact_mod_cast h.2
        · simp))
  have hlhs : ∫ c in {c : Fin m → ℕ | IsStrictPosPrefix (fun i ↦ (c i : ℤ) - 1)},
      F (fun i ↦ (c i : ℤ) - 1) ∂(poissonPiMeasure m) =
      ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb m s := by
    rw [← integral_indicator₀ MeasurableSet.of_discrete.nullMeasurableSet]
    have hind_sum :
        ({c : Fin m → ℕ | IsStrictPosPrefix (fun i ↦ (c i : ℤ) - 1)}.indicator
          fun c : Fin m → ℕ ↦ F (fun i ↦ (c i : ℤ) - 1)) =
        fun c : Fin m → ℕ ↦ ∑ s ∈ Finset.Icc x n,
          ({c' : Fin m → ℕ | IsStrictPosPrefix (fun r : Fin m ↦ (c' r : ℤ) - 1) ∧
            walkPrefixSum (fun r : Fin m ↦ (c' r : ℤ) - 1) m = (s : ℤ)}.indicator
            (fun _ ↦ (s : ℝ))) c := by
      ext c; simp only [Set.indicator_apply, Set.mem_ofPred_eq, walkPrefixSum_self]
      by_cases hp : IsStrictPosPrefix (fun i ↦ (c i : ℤ) - 1)
      · have hF_val : F (fun i ↦ (c i : ℤ) - 1) =
            if (x : ℤ) ≤ ∑ i : Fin m, ((c i : ℤ) - 1) ∧
              ∑ i : Fin m, ((c i : ℤ) - 1) ≤ (n : ℤ) then
              ((∑ i : Fin m, ((c i : ℤ) - 1) : ℤ) : ℝ) else 0 := rfl
        simp only [hp, ↓reduceIte, true_and, hF_val]
        by_cases hrange : (x : ℤ) ≤ ∑ i : Fin m, ((c i : ℤ) - 1) ∧
            ∑ i : Fin m, ((c i : ℤ) - 1) ≤ (n : ℤ)
        · simp only [hrange, and_self, ↓reduceIte]
          have hnn : 0 ≤ ∑ i : Fin m, ((c i : ℤ) - 1) := (Nat.cast_nonneg x).trans hrange.1
          let s₀ := (∑ i : Fin m, ((c i : ℤ) - 1)).toNat
          have hs₀Z : (s₀ : ℤ) = ∑ i : Fin m, ((c i : ℤ) - 1) := Int.toNat_of_nonneg hnn
          rw [Finset.sum_eq_single s₀]
          · simp only [hs₀Z.symm, ↓reduceIte, Int.cast_natCast]
          · intro s _ hne
            have hneZ : ∑ i : Fin m, ((c i : ℤ) - 1) ≠ (s : ℤ) := by omega
            simp only [hneZ, ↓reduceIte]
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
        · simp only [hrange, ↓reduceIte]; symm
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hs_mem := Finset.mem_Icc.mp hs
          have hneZ : ∑ i : Fin m, ((c i : ℤ) - 1) ≠ (s : ℤ) := by omega
          simp only [hneZ, ↓reduceIte]
      · simp only [hp, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hind_sum, integral_finsetSum (Finset.Icc x n)
      fun s _ ↦ (integrable_const (s : ℝ)).indicator MeasurableSet.of_discrete]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_indicator_const (s : ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_comm]; rfl
  let A_ge : Set (Fin m → ℕ) := {c : Fin m → ℕ | (x : ℤ) ≤ Z c}
  have hZ4_eq : (fun c : Fin m → ℕ ↦ ((Z c : ℝ) ^ 4)) =
      (fun u : ℕ ↦ ((u : ℝ) - (m : ℝ)) ^ 4) ∘ (fun c : Fin m → ℕ ↦ ∑ i : Fin m, c i) := by
    ext c; simp only [Function.comp_def, Z]; simp_rw [sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_neg, mul_one]; push_cast; ring
  have hZ_int4 : Integrable (fun c : Fin m → ℕ ↦ ((Z c : ℝ) ^ 4)) (poissonPiMeasure m) := by
    rw [hZ4_eq, ← integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable, (hasLaw_sum_poissonPiMeasure m).map_eq]
    have hpow4 : Integrable (fun u : ℕ ↦ (u : ℝ) ^ 4) (poissonMeasure (m : ℝ≥0)) := by
      simpa [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (m : ℝ≥0) 4
    have hpow2 : Integrable (fun u : ℕ ↦ (u : ℝ) ^ 2) (poissonMeasure (m : ℝ≥0)) := by
      simpa [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (m : ℝ≥0) 2
    refine ((hpow4.add (hpow2.const_mul (6 * (m : ℝ) ^ 2))).add
      (integrable_const ((m : ℝ) ^ 4))).mono' Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Pi.add_apply, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : 0 ≤ ((u : ℝ) ^ 2 - (m : ℝ) ^ 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * (m : ℝ) * (u : ℝ) * ((u : ℝ) - (m : ℝ)) ^ 2 := by positivity
    nlinarith
  have hZ_int2 : Integrable (fun c : Fin m → ℕ ↦ ((Z c : ℝ) ^ 2)) (poissonPiMeasure m) := by
    refine (hZ_int4.add (integrable_const (1 : ℝ))).mono'
      Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with c; rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ((Z c : ℝ) ^ 2 - 1)]
  have hrhs_le : ∫ c in {c : Fin m → ℕ | 0 < Z c},
      F (fun i ↦ (c i : ℤ) - 1) * ((min (Z c) (m : ℤ) : ℤ) : ℝ) ∂(poissonPiMeasure m) ≤
      ∫ c, (A_ge.indicator (fun _ ↦ (1 : ℝ)) c) * ((Z c : ℝ) ^ 2) ∂(poissonPiMeasure m) := by
    rw [← integral_indicator₀ MeasurableSet.of_discrete.nullMeasurableSet]
    have hpt : ∀ c : Fin m → ℕ,
        ({c' : Fin m → ℕ | 0 < Z c'}.indicator
          (fun c' : Fin m → ℕ ↦ F (fun i ↦ (c' i : ℤ) - 1) *
            ((min (Z c') (m : ℤ) : ℤ) : ℝ))) c ≤
        (A_ge.indicator (fun _ ↦ (1 : ℝ)) c) * ((Z c : ℝ) ^ 2) := by
      intro c
      have hF_c : F (fun i ↦ (c i : ℤ) - 1) =
          if (x : ℤ) ≤ Z c ∧ Z c ≤ (n : ℤ) then ((Z c : ℤ) : ℝ) else 0 := rfl
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hF_c, A_ge]
      by_cases hrange : (x : ℤ) ≤ Z c ∧ Z c ≤ (n : ℤ)
      · have hpos : 0 < Z c := by omega
        simp only [hpos, hrange, and_self, ↓reduceIte, one_mul]
        have hZ_nn : (0 : ℝ) ≤ (Z c : ℝ) := by exact_mod_cast hpos.le
        have hmin_le : ((min (Z c) (m : ℤ) : ℤ) : ℝ) ≤ (Z c : ℝ) := by
          exact_mod_cast min_le_left _ _
        nlinarith
      · simp only [hrange, ↓reduceIte, zero_mul]
        split_ifs <;> exact mul_nonneg (by norm_num) (sq_nonneg _)
    refine integral_mono ((hZ_int2.add (integrable_const (1 : ℝ))).mono'
      Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun c ↦ ?_))
      (hZ_int2.mono' Measurable.of_discrete.aestronglyMeasurable
        (Filter.Eventually.of_forall fun c ↦ ?_))
      hpt
    · have h0 : 0 ≤ ({c' : Fin m → ℕ | 0 < Z c'}.indicator
          (fun c' : Fin m → ℕ ↦ F (fun i ↦ (c' i : ℤ) - 1) *
            ((min (Z c') (m : ℤ) : ℤ) : ℝ))) c := by
        have hF_c : F (fun i ↦ (c i : ℤ) - 1) =
            if (x : ℤ) ≤ Z c ∧ Z c ≤ (n : ℤ) then ((Z c : ℤ) : ℝ) else 0 := rfl
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hF_c]
        split_ifs with hp hr
        · have : 0 ≤ min (Z c) (m : ℤ) := le_min hp.le (Nat.cast_nonneg m)
          have h1 : (0 : ℝ) ≤ (Z c : ℝ) := by exact_mod_cast hp.le
          have h2 : (0 : ℝ) ≤ ((min (Z c) (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
          exact mul_nonneg h1 h2
        · exact zero_mul _ |>.ge
        · exact le_rfl
      rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg h0]
      have h2 : A_ge.indicator (fun _ ↦ (1 : ℝ)) c * (Z c : ℝ) ^ 2 ≤ (Z c : ℝ) ^ 2 := by
        simp only [Set.indicator_apply]; split_ifs <;> simp [sq_nonneg]
      linarith [hpt c]
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (by simp only [Set.indicator_apply]; split_ifs <;> positivity)]
      simp only [Set.indicator_apply]; split_ifs <;> simp [sq_nonneg]
  have hsq_eq : (fun c : Fin m → ℕ ↦ (A_ge.indicator (fun _ ↦ (1 : ℝ)) c) ^ 2) =
      A_ge.indicator (fun _ ↦ (1 : ℝ)) := by ext c; simp [Set.indicator_apply]
  have hcs : ∫ c, (A_ge.indicator (fun _ ↦ (1 : ℝ)) c) * ((Z c : ℝ) ^ 2) ∂(poissonPiMeasure m) ≤
      Real.sqrt (∫ c, (A_ge.indicator (fun _ ↦ (1 : ℝ)) c) ^ 2 ∂(poissonPiMeasure m)) *
        Real.sqrt (∫ c, ((Z c : ℝ) ^ 2) ^ 2 ∂(poissonPiMeasure m)) := by
    let f : (Fin m → ℕ) → ℝ := A_ge.indicator (fun _ ↦ (1 : ℝ))
    let g : (Fin m → ℕ) → ℝ := fun c ↦ (Z c : ℝ) ^ 2
    have hf_int : Integrable (fun c ↦ f c ^ 2) (poissonPiMeasure m) :=
      hsq_eq ▸ (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
    have hg_int : Integrable (fun c ↦ g c ^ 2) (poissonPiMeasure m) :=
      hZ_int4.congr (Filter.Eventually.of_forall fun c ↦ by dsimp only [g]; ring)
    have hfg_int : Integrable (fun c ↦ f c * g c) (poissonPiMeasure m) :=
      hZ_int2.mono' Measurable.of_discrete.aestronglyMeasurable
        (Filter.Eventually.of_forall fun c ↦ by
          dsimp only [f, g]
          rw [Real.norm_eq_abs,
            abs_of_nonneg (by simp only [Set.indicator_apply]; split_ifs <;> positivity)]
          simp only [Set.indicator_apply]; split_ifs <;> simp [sq_nonneg])
    let A := ∫ c, f c ^ 2 ∂(poissonPiMeasure m)
    let B := ∫ c, g c ^ 2 ∂(poissonPiMeasure m)
    have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hae : ∀ᵐ c ∂(poissonPiMeasure m), f c ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf_int).mp hA0.symm
      have hint0 : ∫ c, f c * g c ∂(poissonPiMeasure m) = 0 :=
        integral_eq_zero_of_ae (hae.mono fun c hc ↦ by
          have hfc : f c = 0 := sq_eq_zero_iff.mp hc
          simp [hfc])
      change ∫ c, f c * g c ∂(poissonPiMeasure m) ≤ Real.sqrt A * Real.sqrt B
      rw [hint0, ← hA0]; simp
    rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hae : ∀ᵐ c ∂(poissonPiMeasure m), g c ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).mp hB0.symm
      have hint0 : ∫ c, f c * g c ∂(poissonPiMeasure m) = 0 :=
        integral_eq_zero_of_ae (hae.mono fun c hc ↦ by
          have hgc : g c = 0 := sq_eq_zero_iff.mp hc
          simp [hgc])
      change ∫ c, f c * g c ∂(poissonPiMeasure m) ≤ Real.sqrt A * Real.sqrt B
      rw [hint0, ← hB0]; simp
    let t := Real.sqrt B / Real.sqrt A
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
    have hpt_amgm : ∀ c, f c * g c ≤ (t / 2) * f c ^ 2 + (t⁻¹ / 2) * g c ^ 2 := fun c ↦ by
      have hsq : 0 ≤ (Real.sqrt t * f c - (Real.sqrt t)⁻¹ * g c) ^ 2 := sq_nonneg _
      have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      have hinv_t : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hsq_t]
      have hcancel : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
      have hexp : (Real.sqrt t * f c - (Real.sqrt t)⁻¹ * g c) ^ 2 =
          t * f c ^ 2 - 2 * (f c * g c) + t⁻¹ * g c ^ 2 := by
        calc (Real.sqrt t * f c - (Real.sqrt t)⁻¹ * g c) ^ 2
            = Real.sqrt t ^ 2 * f c ^ 2 -
                2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (f c * g c) +
                (Real.sqrt t)⁻¹ ^ 2 * g c ^ 2 := by ring
          _ = t * f c ^ 2 - 2 * (f c * g c) + t⁻¹ * g c ^ 2 := by
                rw [hsq_t, hinv_t, hcancel]; ring
      linarith
    calc ∫ c, f c * g c ∂(poissonPiMeasure m)
        ≤ ∫ c, ((t / 2) * f c ^ 2 + (t⁻¹ / 2) * g c ^ 2) ∂(poissonPiMeasure m) :=
            integral_mono hfg_int
              ((hf_int.const_mul (t / 2)).add (hg_int.const_mul (t⁻¹ / 2))) hpt_amgm
      _ = (t / 2) * A + (t⁻¹ / 2) * B := by
            rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _),
              integral_const_mul, integral_const_mul]
      _ = Real.sqrt A * Real.sqrt B := by
            dsimp only [t]
            have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
            have hB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
            have hA_sq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nn
            have hB_sq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nn
            calc (Real.sqrt B / Real.sqrt A / 2) * A +
                  ((Real.sqrt B / Real.sqrt A)⁻¹ / 2) * B
                = (Real.sqrt B / Real.sqrt A / 2) * (Real.sqrt A ^ 2) +
                    ((Real.sqrt B / Real.sqrt A)⁻¹ / 2) * (Real.sqrt B ^ 2) := by
                      rw [hA_sq, hB_sq]
              _ = Real.sqrt A * Real.sqrt B := by
                      field_simp [hA_ne, hB_ne]; ring
  have hnorm_ind : Real.sqrt (∫ c, (A_ge.indicator (fun _ ↦ (1 : ℝ)) c) ^ 2 ∂(poissonPiMeasure m)) ≤
      Real.sqrt T := by
    rw [hsq_eq, integral_indicator_const 1 MeasurableSet.of_discrete, smul_eq_mul, mul_one]
    have hpre : A_ge =
        (fun c : Fin m → ℕ ↦ ∑ i : Fin m, c i) ⁻¹' {u : ℕ | (x : ℤ) ≤ (u : ℤ) - (m : ℤ)} := by
      ext c; simp only [A_ge, Z, Set.mem_ofPred_eq, Set.mem_preimage]; simp_rw [sub_eq_add_neg]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_neg, mul_one, ← Nat.cast_sum]
    rw [hpre, measureReal_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      (hasLaw_sum_poissonPiMeasure m).map_eq, ← measureReal_def]
    exact Real.sqrt_le_sqrt htail
  have hnorm_Z4 : Real.sqrt (∫ c, ((Z c : ℝ) ^ 2) ^ 2 ∂(poissonPiMeasure m)) ≤ 2 * (m : ℝ) := by
    have heq4 : (fun c : Fin m → ℕ ↦ ((Z c : ℝ) ^ 2) ^ 2) =
        fun c : Fin m → ℕ ↦ ((fun u : ℕ ↦ ((u : ℝ) - (m : ℝ)) ^ 4) (∑ i : Fin m, c i)) := by
      ext c; have := congrFun hZ4_eq c; simp only [Function.comp_def] at this ⊢; linarith
    have hint_map : ∫ c : Fin m → ℕ, ((fun u : ℕ ↦ ((u : ℝ) - (m : ℝ)) ^ 4) (∑ i : Fin m, c i))
          ∂(poissonPiMeasure m) =
        ∫ u : ℕ, ((u : ℝ) - (m : ℝ)) ^ 4
          ∂((poissonPiMeasure m).map fun c : Fin m → ℕ ↦ ∑ i : Fin m, c i) := by
      symm
      exact integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable
    rw [heq4, hint_map, (hasLaw_sum_poissonPiMeasure m).map_eq]
    calc Real.sqrt (∫ u : ℕ, ((u : ℝ) - (m : ℝ)) ^ 4 ∂(poissonMeasure (m : ℝ≥0)))
        ≤ Real.sqrt ((2 * (m : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [integral_sub_pow_four_poissonMeasure_le hm1])
      _ = 2 * (m : ℝ) := Real.sqrt_sq (by positivity)
  rw [hlhs] at hcyc
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  calc ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb m s
      ≤ (m : ℝ)⁻¹ * _ := hcyc
    _ ≤ (m : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left hrhs_le (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * (Real.sqrt T * (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm_ind hnorm_Z4 (Real.sqrt_nonneg _) (by positivity))
            (inv_nonneg.mpr hm_pos.le)
    _ = 2 * Real.sqrt T := by field_simp [hm_pos.ne']

/-- Sub-exponential tail sum bound on `strictPosBridgeProb m s` (`1 ≤ m ≤ k`, `1 ≤ x`):
`∑ s ∈ Finset.Icc x n, s * strictPosBridgeProb m s ≤ 2 * exp(1/8) * exp(-x / (8√k))`. -/
theorem sum_mul_strictPosBridgeProb_le {k m x n : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (hx1 : 1 ≤ x) :
    ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb m s ≤
      2 * Real.exp (1 / 8 : ℝ) * Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ))) := by
  have hset : {u : ℕ | (x : ℤ) ≤ (u : ℤ) - (m : ℤ)} =
      {u : ℕ | (x : ℝ) ≤ (u : ℝ) - (m : ℝ)} := by
    ext u; simp only [Set.mem_ofPred_eq]; exact_mod_cast Iff.rfl
  have htail : (poissonMeasure (m : ℝ≥0)).real {u : ℕ | (x : ℤ) ≤ (u : ℤ) - (m : ℤ)} ≤
      Real.exp (1 / 4 : ℝ) * Real.exp (-(x : ℝ) / (4 * Real.sqrt (k : ℝ))) := by
    rw [hset]
    refine (poissonMeasure_real_sub_ge_le_exp_sqrt hm1 (Nat.cast_nonneg x)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm1)
    have hdiv : (x : ℝ) / (4 * Real.sqrt (k : ℝ)) ≤ (x : ℝ) / (4 * Real.sqrt (m : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg x) (by positivity)
        (by linarith [Real.sqrt_le_sqrt (by exact_mod_cast hmk : (m : ℝ) ≤ (k : ℝ))])
    rw [neg_div, neg_div]; linarith
  calc ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb m s
      ≤ 2 * Real.sqrt (Real.exp (1 / 4 : ℝ) *
          Real.exp (-(x : ℝ) / (4 * Real.sqrt (k : ℝ)))) :=
          sum_mul_strictPosBridgeProb_le_of_tail hm1 hx1 htail
    _ = 2 * Real.exp (1 / 8 : ℝ) * Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ))) := by
          rw [Real.sqrt_mul (Real.exp_nonneg _), ← Real.exp_half, ← Real.exp_half]
          ring_nf

private lemma sum_mul_strictPosBridgeProb_le_sq {m x n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb m s ≤
      2 * Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm1.trans hmn)
  have htail : (poissonMeasure (m : ℝ≥0)).real {u : ℕ | (x : ℤ) ≤ (u : ℤ) - (m : ℤ)} ≤
      Real.exp (-(x : ℝ) ^ 2 / (4 * (n : ℝ))) := by
    have hset : {u : ℕ | (x : ℤ) ≤ (u : ℤ) - (m : ℤ)} =
        {u : ℕ | (x : ℝ) ≤ (u : ℝ) - ((m : ℝ≥0) : ℝ)} := by
      ext u; simp only [Set.mem_ofPred_eq, NNReal.coe_natCast m]; exact_mod_cast Iff.rfl
    rw [hset]
    have hbern_eq : (m : ℝ) * (((x : ℝ) / (m : ℝ)) ^ 2 / (2 * (1 + ((x : ℝ) / (m : ℝ)) / 3))) =
        (x : ℝ) ^ 2 / (2 * ((m : ℝ) + (x : ℝ) / 3)) := by field_simp [hm_pos.ne']
    have hden_le : 2 * ((m : ℝ) + (x : ℝ) / 3) ≤ 4 * (n : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxn
      linarith
    have hexp_cmp : (x : ℝ) ^ 2 / (4 * (n : ℝ)) ≤
        (x : ℝ) ^ 2 / (2 * ((m : ℝ) + (x : ℝ) / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
    calc (poissonMeasure (m : ℝ≥0)).real {u : ℕ | (x : ℝ) ≤ (u : ℝ) - (m : ℝ)}
        ≤ Real.exp (-((m : ℝ) * bennettRate ((x : ℝ) / (m : ℝ)))) := by
            simpa [neg_mul] using poissonMeasure_real_sub_ge_le (r := (m : ℝ≥0))
              (by exact_mod_cast hm1) (Nat.cast_nonneg x)
      _ ≤ Real.exp (-((m : ℝ) * (((x : ℝ) / (m : ℝ)) ^ 2 /
            (2 * (1 + ((x : ℝ) / (m : ℝ)) / 3))))) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
              (bernstein_rate_le_bennettRate (div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg m)))
              hm_pos.le))
      _ = Real.exp (-((x : ℝ) ^ 2 / (2 * ((m : ℝ) + (x : ℝ) / 3)))) := by rw [hbern_eq]
      _ ≤ Real.exp (-(x : ℝ) ^ 2 / (4 * (n : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            rw [neg_div]; linarith
  calc ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb m s
      ≤ 2 * Real.sqrt (Real.exp (-(x : ℝ) ^ 2 / (4 * (n : ℝ)))) :=
          sum_mul_strictPosBridgeProb_le_of_tail hm1 hx1 htail
    _ = 2 * Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ))) := by rw [← Real.exp_half]; congr 2; ring

private lemma exists_const_sum_mul_nonnegPoissonBridgeProb_le_of_tail :
    ∃ C > 0, ∀ {k x n : ℕ} {B : ℝ}, 1 ≤ k → 1 ≤ x → 0 ≤ B →
      (∀ m, 1 ≤ m → m ≤ k →
        ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb m s ≤ B) →
      ∑ s ∈ Finset.Icc x n, (s : ℝ) * nonnegPoissonBridgeProb k s ≤ C * B := by
  let S₃₂ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  have hS₃₂_pos : 0 < S₃₂ :=
    summable_succ_rpow_neg_three_halves.tsum_pos
      (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 0 (by simp)
  refine ⟨Real.exp 1 * S₃₂, by positivity, fun {k x n B} hk1 hx1 hB hstrict ↦ ?_⟩
  have hsum0 : ∑ i ∈ Finset.range k, nonnegPoissonBridgeProb i 0 ≤ Real.exp 1 * S₃₂ := by
    calc ∑ i ∈ Finset.range k, nonnegPoissonBridgeProb i 0
        ≤ Real.exp 1 * ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ by
              rw [nonnegPoissonBridgeProb_zero_eq]
              exact mul_le_mul_of_nonneg_left
                (Combinatorics.borelWeight_le_rpow_neg_three_halves (Nat.succ_pos i))
                (Real.exp_nonneg 1)
      _ ≤ Real.exp 1 * S₃₂ := mul_le_mul_of_nonneg_left
            (summable_succ_rpow_neg_three_halves.sum_le_tsum _
              fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_nonneg 1)
  calc ∑ s ∈ Finset.Icc x n, (s : ℝ) * nonnegPoissonBridgeProb k s
      = ∑ i ∈ Finset.range k,
          nonnegPoissonBridgeProb i 0 *
            ∑ s ∈ Finset.Icc x n, (s : ℝ) * strictPosBridgeProb (k - i) s := by
          have hterm : ∀ s ∈ Finset.Icc x n, (s : ℝ) * nonnegPoissonBridgeProb k s =
              ∑ i ∈ Finset.range k,
                nonnegPoissonBridgeProb i 0 * ((s : ℝ) * strictPosBridgeProb (k - i) s) := by
            intro s hs
            rw [nonnegPoissonBridgeProb_eq_sum_strictPos hk1 (hx1.trans (Finset.mem_Icc.mp hs).1),
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (∑ i ∈ Finset.range k, nonnegPoissonBridgeProb i 0) * B := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (hstrict (k - i) (by have := Finset.mem_range.mp hi; omega) (Nat.sub_le k i))
            (nonnegPoissonBridgeProb_nonneg i 0)
    _ ≤ (Real.exp 1 * S₃₂) * B := mul_le_mul_of_nonneg_right hsum0 hB

/-- **Sub-exponential tail sum bound for `nonnegPoissonBridgeProb`**:
there exists `C > 0` such that for all `1 ≤ k`, `1 ≤ x`, and `n : ℕ`,
`∑ s ∈ Finset.Icc x n, s * nonnegPoissonBridgeProb k s ≤ C * exp(-x / (8√k))`. -/
theorem exists_const_sum_mul_nonnegPoissonBridgeProb_le :
    ∃ C > 0, ∀ {k x n : ℕ}, 1 ≤ k → 1 ≤ x →
      ∑ s ∈ Finset.Icc x n, (s : ℝ) * nonnegPoissonBridgeProb k s ≤
        C * Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_const_sum_mul_nonnegPoissonBridgeProb_le_of_tail
  refine ⟨C₀ * (2 * Real.exp (1 / 8 : ℝ)), by positivity, fun {k x n} hk1 hx1 ↦ ?_⟩
  calc ∑ s ∈ Finset.Icc x n, (s : ℝ) * nonnegPoissonBridgeProb k s
      ≤ C₀ * (2 * Real.exp (1 / 8 : ℝ) * Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ)))) :=
          hC₀ hk1 hx1 (by positivity) fun m hm1 hmk ↦ sum_mul_strictPosBridgeProb_le hm1 hmk hx1
    _ = C₀ * (2 * Real.exp (1 / 8 : ℝ)) * Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ))) := by ring

/-- **Sub-Gaussian tail sum bound for `nonnegPoissonBridgeProb`**:
there exists `C > 0` such that for all `1 ≤ k ≤ n` and `1 ≤ x ≤ n`,
`∑ s ∈ Finset.Icc x n, s * nonnegPoissonBridgeProb k s ≤ C * exp(-x^2 / (8n))`. -/
theorem exists_const_sum_mul_nonnegPoissonBridgeProb_le_sq :
    ∃ C > 0, ∀ {k x n : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ x → x ≤ n →
      ∑ s ∈ Finset.Icc x n, (s : ℝ) * nonnegPoissonBridgeProb k s ≤
        C * Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_const_sum_mul_nonnegPoissonBridgeProb_le_of_tail
  refine ⟨C₀ * 2, by positivity, fun {k x n} hk1 hkn hx1 hxn ↦ ?_⟩
  calc ∑ s ∈ Finset.Icc x n, (s : ℝ) * nonnegPoissonBridgeProb k s
      ≤ C₀ * (2 * Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ)))) :=
          hC₀ hk1 hx1 (by positivity) fun m hm1 hmk ↦
            sum_mul_strictPosBridgeProb_le_sq hm1 (hmk.trans hkn) hx1 hxn
    _ = C₀ * 2 * Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ))) := by ring

end BridgeBounds

/-! ### 3. One-step bridge recursion and suffix-marginal asymptotics -/

section SuffixBridgeLimit

/-- **One-step boundary recursion for `nonnegPoissonBridgeProb`**: for all `m, r : ℕ`,
`nonnegPoissonBridgeProb (m + 1) r = ∑ d ∈ Finset.Iic (r + 1),
  (Real.exp (-1) / ((r + 1 - d).factorial : ℝ)) * nonnegPoissonBridgeProb m d`. -/
theorem nonnegPoissonBridgeProb_succ_eq_sum (m r : ℕ) :
    nonnegPoissonBridgeProb (m + 1) r =
      ∑ d ∈ Finset.Iic (r + 1),
        (Real.exp (-1) / ((r + 1 - d).factorial : ℝ)) * nonnegPoissonBridgeProb m d := by
  let B : Set (Fin (m + 1) → ℕ) :=
    {c : Fin (m + 1) → ℕ |
      (∀ j, 1 ≤ j → j ≤ m + 1 → 0 ≤ walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) j) ∧
        walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) (m + 1) = (r : ℤ)}
  let split : (Fin (m + 1) → ℕ) → (Fin m → ℕ) × (Fin 1 → ℕ) := fun c ↦
    (fun i : Fin m ↦ c (finSumFinEquiv (Sum.inl i)),
     fun j : Fin 1 ↦ c (finSumFinEquiv (Sum.inr j)))
  let A_d : ℕ → Set (Fin m → ℕ) := fun d ↦
    {u : Fin m → ℕ |
      (∀ j, 1 ≤ j → j ≤ m → 0 ≤ walkPrefixSum (fun i : Fin m ↦ (u i : ℤ) - 1) j) ∧
        walkPrefixSum (fun i : Fin m ↦ (u i : ℤ) - 1) m = (d : ℤ)}
  let V_d : ℕ → Set (Fin 1 → ℕ) := fun d ↦
    {v : Fin 1 → ℕ | v 0 = r + 1 - d}
  have hB_eq : B = ⋃ d ∈ Finset.Iic (r + 1), split ⁻¹' (A_d d ×ˢ V_d d) := by
    ext c
    simp only [B, split, A_d, V_d, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Iic,
      Set.mem_preimage, Set.mem_prod]
    have hpref : ∀ j ≤ m,
        walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) j =
          walkPrefixSum (fun i : Fin m ↦ (c (finSumFinEquiv (Sum.inl i)) : ℤ) - 1) j := fun j hj ↦
      walkPrefixSum_split_finCongr_left rfl c hj
    have hlast : walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) (m + 1) =
        walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) m +
          ((c (finSumFinEquiv (Sum.inr 0)) : ℤ) - 1) := by
      have hs := walkPrefixSum_split_finCongr_add (a := m) (b := 1) (k := m + 1) rfl c le_rfl
      rw [walkPrefixSum_succ _ (Nat.succ_pos 0), walkPrefixSum_zero, zero_add] at hs
      exact hs
    constructor
    · rintro ⟨hall, htot⟩
      have hm_nn : 0 ≤ walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm1
        · simp
        · exact hall m hm1 (Nat.le_succ m)
      let d := (walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) m).toNat
      have hdZ : (d : ℤ) = walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) m :=
        Int.toNat_of_nonneg hm_nn
      have hc_nn : (0 : ℤ) ≤ (c (finSumFinEquiv (Sum.inr 0)) : ℤ) := Nat.cast_nonneg _
      have hd_le : d ≤ r + 1 := by omega
      refine ⟨d, hd_le, ⟨fun j hj1 hjm ↦ ?_, (hpref m le_rfl).symm.trans hdZ.symm⟩, ?_⟩
      · rw [← hpref j hjm]; exact hall j hj1 (hjm.trans (Nat.le_succ m))
      · omega
    · rintro ⟨d, hd_le, ⟨hall_u, hSm_u⟩, hv⟩
      have hSm : walkPrefixSum (fun i : Fin (m + 1) ↦ (c i : ℤ) - 1) m = (d : ℤ) :=
        (hpref m le_rfl).trans hSm_u
      refine ⟨fun j hj1 hjm1 ↦ ?_, ?_⟩
      · rcases le_or_gt j m with hjm | hgt
        · rw [hpref j hjm]; exact hall_u j hj1 hjm
        · have hjm_eq : j = m + 1 := by omega
          subst hjm_eq; rw [hlast, hSm]; omega
      · rw [hlast, hSm]; omega
  have hdisj : (Finset.Iic (r + 1) : Set ℕ).PairwiseDisjoint
      (fun d ↦ split ⁻¹' (A_d d ×ˢ V_d d)) := by
    intro d₁ _ d₂ _ hne
    refine Set.disjoint_left.mpr fun c h1 h2 ↦ hne ?_
    have e1 : walkPrefixSum (fun i : Fin m ↦ (c (finSumFinEquiv (Sum.inl i)) : ℤ) - 1) m =
        (d₁ : ℤ) := h1.1.2
    have e2 : walkPrefixSum (fun i : Fin m ↦ (c (finSumFinEquiv (Sum.inl i)) : ℤ) - 1) m =
        (d₂ : ℤ) := h2.1.2
    omega
  change (poissonPiMeasure (m + 1)).real B = _
  rw [hB_eq, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hV : (poissonPiMeasure 1).real (V_d d) =
      Real.exp (-1) / ((r + 1 - d).factorial : ℝ) := by
    have hV_eq : V_d d = {fun _ : Fin 1 ↦ r + 1 - d} := by
      ext v; simp only [V_d, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ congrFun h 0⟩
    rw [hV_eq, poissonPiMeasure_real_singleton, Fin.prod_univ_one]
    simp [div_eq_inv_mul]
  rw [measureReal_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    poissonPiMeasure_map_finSumFinEquiv m 1, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hV, mul_comm]
  rfl

/-- Limiting ratio `lim_{m → ∞} nonnegPoissonBridgeProb m d / borelWeight (m + a + 1)`, defined
recursively by `bridgeLimitCoeff 0 = exp 1` and
`bridgeLimitCoeff (r + 1) = exp 1 * bridgeLimitCoeff r -
  ∑ d ∈ Finset.Iic r, bridgeLimitCoeff d / (r + 1 - d)!`. -/
noncomputable def bridgeLimitCoeff : ℕ → ℝ
  | 0 => Real.exp 1
  | r + 1 =>
      Real.exp 1 * bridgeLimitCoeff r -
        ∑ d ∈ (Finset.Iic r).attach,
          bridgeLimitCoeff d.val / (((r + 1 - d.val).factorial : ℝ))
termination_by r => r
decreasing_by
  · omega
  · have := Finset.mem_Iic.mp d.property; omega

/-- Base value `bridgeLimitCoeff 0 = Real.exp 1`. -/
@[simp] theorem bridgeLimitCoeff_zero : bridgeLimitCoeff 0 = Real.exp 1 := by
  rw [bridgeLimitCoeff]

/-- Recursive step of `ProbabilityTheory.bridgeLimitCoeff`. -/
theorem bridgeLimitCoeff_succ (r : ℕ) :
    bridgeLimitCoeff (r + 1) =
      Real.exp 1 * bridgeLimitCoeff r -
        ∑ d ∈ Finset.Iic r, bridgeLimitCoeff d / (((r + 1 - d).factorial : ℝ)) := by
  rw [bridgeLimitCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Iic r)
    (fun d ↦ bridgeLimitCoeff d / (((r + 1 - d).factorial : ℝ)))

/-- Asymptotic convergence
`nonnegPoissonBridgeProb m d / borelWeight (m + a + 1) → bridgeLimitCoeff d`
as `m → ∞` for every fixed `d, a : ℕ`. -/
theorem tendsto_nonnegPoissonBridgeProb_div_borelWeight (d a : ℕ) :
    Tendsto (fun m : ℕ ↦ nonnegPoissonBridgeProb m d / Combinatorics.borelWeight (m + a + 1))
      atTop (nhds (bridgeLimitCoeff d)) := by
  induction d using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    rcases d with _ | r
    · rw [bridgeLimitCoeff_zero]
      have heq : (fun m : ℕ ↦ nonnegPoissonBridgeProb m 0 / Combinatorics.borelWeight (m + a + 1)) =
          fun m : ℕ ↦ Real.exp 1 *
            (Combinatorics.borelWeight (m + 1) / Combinatorics.borelWeight (m + a + 1)) := by
        ext m; rw [nonnegPoissonBridgeProb_zero_eq, mul_div_assoc]
      rw [heq]
      have hshift : Tendsto
          (fun m : ℕ ↦ Combinatorics.borelWeight (m + 1) / Combinatorics.borelWeight (m + a + 1))
          atTop (nhds 1) := by
        have h1 := Combinatorics.tendsto_borelWeight_sub_add_one_div a
        refine ((tendsto_add_atTop_iff_nat a).mpr h1).congr' ?_
        filter_upwards with m
        have hsub : m + a - a + 1 = m + 1 := by omega
        rw [hsub]
      simpa using hshift.const_mul (Real.exp 1)
    · rw [bridgeLimitCoeff_succ]
      have h_eventually : ∀ᶠ m in atTop,
          nonnegPoissonBridgeProb m (r + 1) / Combinatorics.borelWeight (m + a + 1) =
            Real.exp 1 *
              ((nonnegPoissonBridgeProb (m + 1) r / Combinatorics.borelWeight (m + 1 + a + 1)) *
                (Combinatorics.borelWeight (m + a + 2) / Combinatorics.borelWeight (m + a + 1))) -
              ∑ j ∈ Finset.Iic r,
                (1 / (((r + 1 - j).factorial : ℝ))) *
                  (nonnegPoissonBridgeProb m j / Combinatorics.borelWeight (m + a + 1)) := by
        filter_upwards with m
        have hrec := nonnegPoissonBridgeProb_succ_eq_sum m r
        have hIic : Finset.Iic (r + 1) = insert (r + 1) (Finset.Iic r) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        rw [hIic, Finset.sum_insert (by simp), add_comm] at hrec
        have hdiag : (Real.exp (-1) / (((r + 1 - (r + 1)).factorial : ℝ))) *
            nonnegPoissonBridgeProb m (r + 1) =
            Real.exp (-1) * nonnegPoissonBridgeProb m (r + 1) := by simp
        rw [hdiag] at hrec
        have hsolve : nonnegPoissonBridgeProb m (r + 1) =
            Real.exp 1 * nonnegPoissonBridgeProb (m + 1) r -
              ∑ j ∈ Finset.Iic r,
                (1 / (((r + 1 - j).factorial : ℝ))) * nonnegPoissonBridgeProb m j := by
          have hmul := congrArg (fun z : ℝ ↦ Real.exp 1 * z) hrec
          rw [mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
            Finset.mul_sum] at hmul
          have hterm_eq : ∀ j ∈ Finset.Iic r,
              Real.exp 1 * ((Real.exp (-1) / (((r + 1 - j).factorial : ℝ))) *
                nonnegPoissonBridgeProb m j) =
              (1 / (((r + 1 - j).factorial : ℝ))) * nonnegPoissonBridgeProb m j := fun j _ ↦ by
            calc Real.exp 1 * ((Real.exp (-1) / (((r + 1 - j).factorial : ℝ))) *
                  nonnegPoissonBridgeProb m j)
                = ((Real.exp 1 * Real.exp (-1)) / (((r + 1 - j).factorial : ℝ))) *
                    nonnegPoissonBridgeProb m j := by ring
              _ = (1 / (((r + 1 - j).factorial : ℝ))) * nonnegPoissonBridgeProb m j := by
                    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [Finset.sum_congr rfl hterm_eq, Nat.add_comm 1 m] at hmul
          linarith
        have hbw_ne : Combinatorics.borelWeight (m + a + 2) ≠ 0 :=
          (Combinatorics.borelWeight_pos (Nat.succ_pos _)).ne'
        have hidx : m + 1 + a + 1 = m + a + 2 := by omega
        rw [hsolve, sub_div, Finset.sum_div, hidx]
        congr 1
        · rw [mul_div_assoc, div_mul_div_cancel₀ hbw_ne]
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
      refine Tendsto.congr' (h_eventually.mono fun _ h ↦ h.symm) ?_
      have hterm1 : Tendsto (fun m : ℕ ↦ nonnegPoissonBridgeProb (m + 1) r /
          Combinatorics.borelWeight (m + 1 + a + 1)) atTop (nhds (bridgeLimitCoeff r)) :=
        (tendsto_add_atTop_iff_nat 1).mpr (ih r (Nat.lt_succ_self r) a)
      have hterm2 : Tendsto
          (fun m : ℕ ↦ Combinatorics.borelWeight (m + a + 2) /
            Combinatorics.borelWeight (m + a + 1)) atTop (nhds 1) := by
        have h1 := Combinatorics.tendsto_borelWeight_succ_div
        refine ((tendsto_add_atTop_iff_nat (a + 1)).mpr h1).congr fun m ↦ ?_
        have e1 : m + (a + 1) + 1 = m + a + 2 := by omega
        have e2 : m + (a + 1) = m + a + 1 := by omega
        rw [e1, e2]
      have hsum : Tendsto
          (fun m : ℕ ↦ ∑ j ∈ Finset.Iic r,
            (1 / (((r + 1 - j).factorial : ℝ))) *
              (nonnegPoissonBridgeProb m j / Combinatorics.borelWeight (m + a + 1)))
          atTop (nhds (∑ j ∈ Finset.Iic r,
            bridgeLimitCoeff j / (((r + 1 - j).factorial : ℝ)))) := by
        have hterm_lim : ∀ j ∈ Finset.Iic r, Tendsto
            (fun m : ℕ ↦ (1 / (((r + 1 - j).factorial : ℝ))) *
              (nonnegPoissonBridgeProb m j / Combinatorics.borelWeight (m + a + 1)))
            atTop (nhds (bridgeLimitCoeff j / (((r + 1 - j).factorial : ℝ)))) := fun j hj ↦ by
          have hj_lt : j < r + 1 := Nat.lt_succ_of_le (Finset.mem_Iic.mp hj)
          have hlim_eq : (1 / (((r + 1 - j).factorial : ℝ))) * bridgeLimitCoeff j =
              bridgeLimitCoeff j / (((r + 1 - j).factorial : ℝ)) := by ring
          rw [← hlim_eq]
          exact (ih j hj_lt a).const_mul (1 / (((r + 1 - j).factorial : ℝ)))
        have hsum_ind : ∀ S : Finset ℕ,
            (∀ j ∈ S, Tendsto
              (fun m : ℕ ↦ (1 / (((r + 1 - j).factorial : ℝ))) *
                (nonnegPoissonBridgeProb m j / Combinatorics.borelWeight (m + a + 1)))
              atTop (nhds (bridgeLimitCoeff j / (((r + 1 - j).factorial : ℝ))))) →
            Tendsto
              (fun m : ℕ ↦ ∑ j ∈ S,
                (1 / (((r + 1 - j).factorial : ℝ))) *
                  (nonnegPoissonBridgeProb m j / Combinatorics.borelWeight (m + a + 1)))
              atTop (nhds (∑ j ∈ S,
                bridgeLimitCoeff j / (((r + 1 - j).factorial : ℝ)))) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert b s hb ihs =>
            intro hS
            simp_rw [Finset.sum_insert hb]
            exact (hS b (Finset.mem_insert_self b s)).add
              (ihs fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
        exact hsum_ind (Finset.Iic r) hterm_lim
      simpa using ((hterm1.mul hterm2).const_mul (Real.exp 1)).sub hsum

/-- Nonnegativity of `ProbabilityTheory.bridgeLimitCoeff d`. -/
theorem bridgeLimitCoeff_nonneg (d : ℕ) : 0 ≤ bridgeLimitCoeff d :=
  ge_of_tendsto' (tendsto_nonnegPoissonBridgeProb_div_borelWeight d 0) fun m ↦
    div_nonneg (nonnegPoissonBridgeProb_nonneg m d)
      (Combinatorics.borelWeight_pos (Nat.succ_pos _)).le

/-- **Asymptotic limit of the suffix-walk marginal `P_n(S_{n - a} = d)`**:
for any fixed `a, d : ℕ`, as `n → ∞`, the conditioned excursion probability
`(P_n[| excursionEvent (X n)]).real {ω | centeredPoissonWalk (X n) (n - a) ω = d}`
converges to `bridgeLimitCoeff d * excursionSuffixHitProb a d`. -/
theorem tendsto_prob_cond_excursion_centeredPoissonWalk_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin (n + 1) → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n i, HasLaw (X n i) (poissonMeasure 1) (P n)) (a d : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ((P n)[| Combinatorics.excursionEvent (X n)]).real
        {ω | centeredPoissonWalk (X n) (n - a) ω = (d : ℤ)})
      atTop (nhds (bridgeLimitCoeff d * excursionSuffixHitProb a d)) := by
  have hlim_sub : Tendsto
      (fun n : ℕ ↦ (nonnegPoissonBridgeProb (n - a) d / Combinatorics.borelWeight (n - a + a + 1)) *
        excursionSuffixHitProb a d)
      atTop (nhds (bridgeLimitCoeff d * excursionSuffixHitProb a d)) :=
    ((tendsto_add_atTop_iff_nat a).mp
      (((tendsto_nonnegPoissonBridgeProb_div_borelWeight d a).mul_const
        (excursionSuffixHitProb a d)).congr'
        (Filter.Eventually.of_forall fun m ↦ by
          dsimp only
          have h1 : m + a - a = m := by omega
          rw [h1])))
  refine hlim_sub.congr' ?_
  filter_upwards [eventually_ge_atTop (a + 1)] with n hn
  have hk1 : 1 ≤ n - a := by omega
  have hkn : n - a ≤ n := Nat.sub_le n a
  have hsub_sub : n - (n - a) = a := by omega
  have hadd_sub : n - a + a + 1 = n + 1 := by omega
  rw [prob_cond_excursion_centeredPoissonWalk_eq hk1 hkn d (hindep n) (hlaw n), hsub_sub, hadd_sub,
    div_mul_eq_mul_div]

end SuffixBridgeLimit

end ProbabilityTheory
