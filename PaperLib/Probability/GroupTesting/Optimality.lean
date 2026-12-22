module

public import PaperLib.Probability.GroupTesting.LowerBound

/-!
# Optimality and Uniqueness of the Pairwise Testing Algorithm

This module proves Yao and Hwang's optimality and strict uniqueness theorems for the Pairwise
Testing Algorithm (PTA) among nested adaptive group testing algorithms under the Binomial Testing
Assumptions, on top of `PaperLib.Probability.GroupTesting.LowerBound`:

1. **Closed-interval optimality on $[(2 - \sqrt{2})/2, (3 - \sqrt{5})/2]$**:
   `ProbabilityTheory.ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm`,
   `ProbabilityTheory.binomExpectedCost_pta_le_of_isNestedAlgorithm`, and
   `ProbabilityTheory.binomExpectedCost_ptaTree_le_of_isNestedAlgorithm`.
2. **Strict uniqueness on $((2 - \sqrt{2})/2, (3 - \sqrt{5})/2)$**:
   `ProbabilityTheory.isPTAAt_of_binomExpectedCost_le` and
   `ProbabilityTheory.isPTA_of_binomExpectedCost_eq`.
3. **Counterexamples outside the interval and endpoint ties**:
   `ProbabilityTheory.tripleFin3`, `ProbabilityTheory.tripleFin3_isNestedAlgorithm`,
   `ProbabilityTheory.tripleFin3_not_isPTA`, `ProbabilityTheory.binomExpectedCost_tripleFin3`,
   `ProbabilityTheory.indivTree_fin_two_eq_pta_at_right_endpoint`,
   `ProbabilityTheory.tripleFin3_eq_pta_at_left_endpoint`,
   `ProbabilityTheory.pta_optimal_iff_mem_Icc`, and
   `ProbabilityTheory.pta_unique_optimal_iff_mem_Ioo`.
4. **Measure-theoretic BTA optimality and uniqueness lifts**:
   `ProbabilityTheory.integral_cost_of_isPTA`,
   `ProbabilityTheory.integral_cost_pta_le_of_isNestedAlgorithm`,
   `ProbabilityTheory.integral_cost_ptaTree_le_of_isNestedAlgorithm`,
   `ProbabilityTheory.isPTA_of_integral_cost_eq`,
   `ProbabilityTheory.integral_cost_pta_optimal_iff_mem_Icc`, and
   `ProbabilityTheory.integral_cost_pta_unique_optimal_iff_mem_Ioo`.

## Main declarations

- `ProbabilityTheory.ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm`,
  `ProbabilityTheory.binomExpectedCost_pta_le_of_isNestedAlgorithm`,
  `ProbabilityTheory.binomExpectedCost_ptaTree_le_of_isNestedAlgorithm`
- `ProbabilityTheory.isPTAAt_of_binomExpectedCost_le`,
  `ProbabilityTheory.isPTA_of_binomExpectedCost_eq`
- `ProbabilityTheory.tripleFin3`, `ProbabilityTheory.tripleFin3_isNestedAlgorithm`,
  `ProbabilityTheory.tripleFin3_not_isPTA`, `ProbabilityTheory.binomExpectedCost_tripleFin3`,
  `ProbabilityTheory.indivTree_fin_two_eq_pta_at_right_endpoint`,
  `ProbabilityTheory.tripleFin3_eq_pta_at_left_endpoint`,
  `ProbabilityTheory.pta_optimal_iff_mem_Icc`, `ProbabilityTheory.pta_unique_optimal_iff_mem_Ioo`
- `ProbabilityTheory.integral_cost_of_isPTA`,
  `ProbabilityTheory.integral_cost_pta_le_of_isNestedAlgorithm`,
  `ProbabilityTheory.integral_cost_ptaTree_le_of_isNestedAlgorithm`,
  `ProbabilityTheory.isPTA_of_integral_cost_eq`,
  `ProbabilityTheory.integral_cost_pta_optimal_iff_mem_Icc`,
  `ProbabilityTheory.integral_cost_pta_unique_optimal_iff_mem_Ioo`

## References

* Viktor Skorniakov, Ugnė Čižikovienė, *On the Optimal Pairwise Group Testing Algorithm*,
  arXiv:2207.10331 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory

namespace ProbabilityTheory

/-! ### Optimality, Strict Uniqueness, and Sharp Endpoint Characterizations -/

section OptimalityAndUniqueness

/-- Main PTA optimality theorem: on `[(2 - √2)/2, (3 - √5)/2]`, every nested group testing
algorithm on `U` has binomial expected cost at least `ptaExpectedCost p U.card`. -/
theorem ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm {α : Type*} [DecidableEq α]
    {U : Finset α} {T : QueryComplexity.DTree (Finset α) Bool (Finset α)}
    (hT : IsNestedAlgorithm U T) {p : ℝ} (hpL : (2 - Real.sqrt 2) / 2 ≤ p)
    (hpR : p ≤ (3 - Real.sqrt 5) / 2) :
    ptaExpectedCost p U.card ≤ binomExpectedCost U p T := by
  have h := yaoHwangLowerBound_le_stateWeightedCost (isNestedAlgorithm_iff U T |>.mp hT) hpL hpR
  simpa using h

/-- Every tree `P` satisfying `IsPTA U P` minimizes binomial expected cost among all nested
group testing algorithms `T` on `U` for `p ∈ [(2 - √2)/2, (3 - √5)/2]`. -/
theorem binomExpectedCost_pta_le_of_isNestedAlgorithm {α : Type*} [DecidableEq α] {U : Finset α}
    {P T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hP : IsPTA U P)
    (hT : IsNestedAlgorithm U T) {p : ℝ} (hpL : (2 - Real.sqrt 2) / 2 ≤ p)
    (hpR : p ≤ (3 - Real.sqrt 5) / 2) :
    binomExpectedCost U p P ≤ binomExpectedCost U p T := by
  rw [binomExpectedCost_of_isPTA hP p]
  exact ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm hT hpL hpR

/-- The canonical PTA tree `ptaTree U` minimizes binomial expected cost among all nested group
testing algorithms on `U` for `p ∈ [(2 - √2)/2, (3 - √5)/2]`. -/
theorem binomExpectedCost_ptaTree_le_of_isNestedAlgorithm {α : Type*} [LinearOrder α]
    (U : Finset α) {T : QueryComplexity.DTree (Finset α) Bool (Finset α)}
    (hT : IsNestedAlgorithm U T) {p : ℝ} (hpL : (2 - Real.sqrt 2) / 2 ≤ p)
    (hpR : p ≤ (3 - Real.sqrt 5) / 2) :
    binomExpectedCost U p (ptaTree U) ≤ binomExpectedCost U p T :=
  binomExpectedCost_pta_le_of_isNestedAlgorithm (ptaTree_isPTA U) hT hpL hpR

private lemma pair_split_choose {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {Q : Finset α} (hQ1 : Q.card = 1) (hQsub : Q ⊂ {a, b}) :
    ∃ x y : α,
      Q = {x} ∧ ({x, y} : Finset α) = {a, b} ∧ x ≠ y ∧ ({a, b} : Finset α) \ {x} = {y} := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hQ1
  have hx : x ∈ ({a, b} : Finset α) := hQsub.subset (Finset.mem_singleton_self x)
  rcases Finset.mem_insert.mp hx with rfl | hxb
  · refine ⟨x, b, rfl, rfl, hab, ?_⟩
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hzx⟩ ↦ h.elim (fun h1 ↦ absurd h1 hzx) id,
      by rintro rfl; exact ⟨Or.inr rfl, hab.symm⟩⟩
  · obtain rfl := Finset.mem_singleton.mp hxb
    refine ⟨x, a, rfl, Finset.pair_comm x a, hab.symm, ?_⟩
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hzx⟩ ↦ h.elim id (fun h1 ↦ absurd h1 hzx),
      by rintro rfl; exact ⟨Or.inl rfl, hab⟩⟩

private lemma isPTAAt_pair_subtrees {α : Type*} [DecidableEq α] {D B : Finset α}
    {a b : α} (hab : a ≠ b) {k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)}
    (hkf : IsNestedState D (B \ {a, b}) ∅ (k false))
    (hkt : IsNestedState D (B \ {a, b}) {a, b} (k true))
    (hsdiff : (B \ {a, b}).card = B.card - 2) (h2le : 2 ≤ B.card)
    {p : ℝ} (hpL : (2 - Real.sqrt 2) / 2 < p) (hpR : p < (3 - Real.sqrt 5) / 2)
    (hle : 1 + (1 - p) ^ 2 * binomExpectedCost (B \ {a, b}) p (k false) +
        stateWeightedCost (B \ {a, b}) {a, b} p (k true) ≤ ptaExpectedCost p B.card) :
    ∃ x y l, ({x, y} : Finset α) = {a, b} ∧ x ≠ y ∧ k true = .node {x} l ∧
      IsNestedState (D ∪ {x}) ((B \ {a, b}) ∪ {y}) ∅ (l true) ∧
      IsNestedState (D ∪ {y}) (B \ {a, b}) ∅ (l false) ∧
      binomExpectedCost (B \ {a, b}) p (k false) ≤ ptaExpectedCost p (B \ {a, b}).card ∧
      binomExpectedCost ((B \ {a, b}) ∪ {y}) p (l true) ≤
        ptaExpectedCost p ((B \ {a, b}) ∪ {y}).card ∧
      binomExpectedCost (B \ {a, b}) p (l false) ≤ ptaExpectedCost p (B \ {a, b}).card ∧
      ((B \ {a, b}) ∪ {y}).card = B.card - 1 := by
  obtain ⟨_, _, hq35, hq34, _⟩ := yaoHwangIntervalProps_of_mem_Ioo hpL hpR
  set q := 1 - p
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hCne : ({a, b} : Finset α).Nonempty := ⟨a, Finset.mem_insert_self a {b}⟩
  cases hkt_eq : k true with
  | leaf S =>
      rw [hkt_eq] at hkt
      obtain ⟨_, hCemp, _⟩ := (isNestedState_leaf _ _ _ S).mp hkt
      exact absurd hCemp hCne.ne_empty
  | node Q' l =>
      rw [hkt_eq] at hkt
      obtain ⟨_, _, _, _, hQ'ne, hQ'sub, hlt, hlf⟩ :=
        (isNestedState_node_nonempty D (B \ {a, b}) {a, b} Q' hCne l).mp hkt
      have hQ'pos : 1 ≤ Q'.card := Finset.card_pos.mpr hQ'ne
      have hQ'lt : Q'.card < ({a, b} : Finset α).card := Finset.card_lt_card hQ'sub
      have hQ'1 : Q'.card = 1 := by rw [Finset.card_pair hab] at hQ'lt; omega
      obtain ⟨x, y, rfl, hpair, hxy, hsdiff_xy⟩ := pair_split_choose hab hQ'1 hQ'sub
      have hcost_t := stateWeightedCost_node_nonempty hCne hkt p
      rw [hsdiff_xy, Finset.card_pair hab, Finset.card_singleton, pow_one] at hcost_t
      simp only [Finset.card_singleton, ↓reduceIte, hsdiff_xy] at hlt hlf
      have hdisj_lt : Disjoint ((B \ {a, b}) ∪ {y}) {x} :=
        Finset.disjoint_union_left.mpr ⟨disjoint_sdiff_self_left.mono_right
          (hpair ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y})),
          Finset.disjoint_singleton.mpr hxy.symm⟩
      have hdisj_lf : Disjoint (B \ {a, b}) {y} :=
        disjoint_sdiff_self_left.mono_right (hpair ▸ Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
      rw [stateWeightedCost_card_one_right hdisj_lt (Finset.card_singleton x) p
          (by simpa using hlt.queriesSubset),
        stateWeightedCost_card_one_right hdisj_lf (Finset.card_singleton y) p
          (by simpa using hlf.queriesSubset)] at hcost_t
      have hlb_f := yaoHwangLowerBound_le_stateWeightedCost hkf hpL.le hpR.le
      have hlb_lt := yaoHwangLowerBound_le_stateWeightedCost hlt hpL.le hpR.le
      have hlb_lf := yaoHwangLowerBound_le_stateWeightedCost hlf hpL.le hpR.le
      rw [Finset.card_empty, yaoHwangLowerBound_zero, stateWeightedCost_empty_right]
        at hlb_f hlb_lt hlb_lf
      have hy_not : y ∉ B \ {a, b} := fun h ↦ (Finset.mem_sdiff.mp h).2
        (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hcard_lt : ((B \ {a, b}) ∪ {y}).card = B.card - 1 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hy_not),
          Finset.card_singleton, hsdiff]; omega
      rw [hsdiff] at hlb_f hlb_lf
      rw [hcard_lt] at hlb_lt
      have hpta :
          ptaExpectedCost p B.card =
            2 - q ^ 2 + q * ptaExpectedCost p (B.card - 2) +
              p * ptaExpectedCost p (B.card - 1) := by
        have := ptaExpectedCost_succ_succ p (B.card - 2)
        rwa [show B.card - 2 + 2 = B.card by omega,
          show B.card - 2 + 1 = B.card - 1 by omega] at this
      have hsum_le :
          q ^ 2 * (binomExpectedCost (B \ {a, b}) p (k false) -
              ptaExpectedCost p (B.card - 2)) +
            p * (binomExpectedCost ((B \ {a, b}) ∪ {y}) p (l true) -
              ptaExpectedCost p (B.card - 1)) +
            q * p * (binomExpectedCost (B \ {a, b}) p (l false) -
              ptaExpectedCost p (B.card - 2)) ≤ 0 := by
        have hq_def : q = 1 - p := rfl
        rw [← hq_def] at hcost_t
        rw [hkt_eq] at hle
        have hsum_id :
            q ^ 2 * (binomExpectedCost (B \ {a, b}) p (k false) -
                ptaExpectedCost p (B.card - 2)) +
              p * (binomExpectedCost ((B \ {a, b}) ∪ {y}) p (l true) -
                ptaExpectedCost p (B.card - 1)) +
              q * p * (binomExpectedCost (B \ {a, b}) p (l false) -
                ptaExpectedCost p (B.card - 2)) =
              (1 + q ^ 2 * binomExpectedCost (B \ {a, b}) p (k false) +
                ((1 - q ^ 2) + p * binomExpectedCost ((B \ {a, b}) ∪ {y}) p (l true) +
                  q * (p * binomExpectedCost (B \ {a, b}) p (l false)))) -
                (2 - q ^ 2 + q * ptaExpectedCost p (B.card - 2) +
                  p * ptaExpectedCost p (B.card - 1)) := by ring
        rw [hsum_id, ← hcost_t, ← hpta]; linarith
      have h1 : 0 ≤ q ^ 2 * (binomExpectedCost (B \ {a, b}) p (k false) -
          ptaExpectedCost p (B.card - 2)) := mul_nonneg (sq_nonneg q) (by linarith)
      have h2 : 0 ≤ p * (binomExpectedCost ((B \ {a, b}) ∪ {y}) p (l true) -
          ptaExpectedCost p (B.card - 1)) := mul_nonneg hp0.le (by linarith)
      have h3 : 0 ≤ q * p * (binomExpectedCost (B \ {a, b}) p (l false) -
          ptaExpectedCost p (B.card - 2)) :=
        mul_nonneg (mul_nonneg hq0.le hp0.le) (by linarith)
      refine ⟨x, y, l, hpair, hxy, rfl, hlt, hlf, ?_, ?_, ?_, hcard_lt⟩
      · rw [hsdiff]
        have h1_le : q ^ 2 * (binomExpectedCost (B \ {a, b}) p (k false) -
            ptaExpectedCost p (B.card - 2)) ≤ 0 := by linarith
        linarith [nonpos_of_mul_nonpos_right h1_le (pow_pos hq0 2)]
      · rw [hcard_lt]
        have h2_le : p * (binomExpectedCost ((B \ {a, b}) ∪ {y}) p (l true) -
            ptaExpectedCost p (B.card - 1)) ≤ 0 := by linarith
        linarith [nonpos_of_mul_nonpos_right h2_le hp0]
      · rw [hsdiff]
        have h3_le : q * p * (binomExpectedCost (B \ {a, b}) p (l false) -
            ptaExpectedCost p (B.card - 2)) ≤ 0 := by linarith
        linarith [nonpos_of_mul_nonpos_right h3_le (mul_pos hq0 hp0)]

/-- State-level uniqueness of PTA on the open interval `((2 - √2)/2, (3 - √5)/2)`: any nested
state tree at `(D, B, ∅)` achieving expected cost `≤ ptaExpectedCost p B.card` satisfies
`IsPTAAt D B T`. -/
theorem isPTAAt_of_binomExpectedCost_le {α : Type*} [DecidableEq α] {D B : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : IsNestedState D B ∅ T)
    {p : ℝ} (hpL : (2 - Real.sqrt 2) / 2 < p) (hpR : p < (3 - Real.sqrt 5) / 2)
    (hle : binomExpectedCost B p T ≤ ptaExpectedCost p B.card) :
    IsPTAAt D B T := by
  obtain ⟨_, h2q2, hq35, hq34, hquart⟩ := yaoHwangIntervalProps_of_mem_Ioo hpL hpR
  set q := 1 - p
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  induction hcard : B.card using Nat.strongRecOn generalizing D B T with
  | ind n ih =>
      rw [hcard] at hle
      by_cases hBE : B = ∅
      · subst hBE; rw [(isNestedState_empty_empty_iff D T).mp hT]; exact .leaf D
      · cases T with
        | leaf S =>
            obtain ⟨rfl, _, _⟩ := (isNestedState_leaf D B ∅ S).mp hT
            exact absurd rfl hBE
        | node Q k =>
            obtain ⟨hDB, hQne, hQB, hkf, hkt⟩ := (isNestedState_node_empty D B Q k).mp hT
            have hQpos : 1 ≤ Q.card := Finset.card_pos.mpr hQne
            have hQle : Q.card ≤ n := hcard ▸ Finset.card_le_card hQB
            have hsdiff : (B \ Q).card = n - Q.card := by
              rw [Finset.card_sdiff_of_subset hQB, hcard]
            by_cases hQ1 : Q.card = 1
            · by_cases hn1 : n = 1
              · have hB1 : B.card = 1 := hcard.trans hn1
                have hQB_eq : Q = B := Finset.eq_of_subset_of_card_le hQB (by omega)
                subst hQB_eq
                simp only [hB1, ↓reduceIte, Finset.sdiff_self] at hkt hkf
                rw [isNestedState_empty_empty_iff] at hkt hkf
                have hk_eq : k = fun ans ↦ if ans then .leaf (D ∪ Q) else .leaf D := by
                  funext ans; cases ans <;> simp [hkt, hkf]
                rw [hk_eq]; exact .singleton hDB hB1
              · have hcost := stateWeightedCost_node_empty_card_one hT hQ1 p
                rw [stateWeightedCost_empty_right, stateWeightedCost_empty_right,
                  stateWeightedCost_empty_right] at hcost
                simp only [hQ1, ↓reduceIte] at hkt
                have hlb_t := yaoHwangLowerBound_le_stateWeightedCost hkt hpL.le hpR.le
                have hlb_f := yaoHwangLowerBound_le_stateWeightedCost hkf hpL.le hpR.le
                rw [Finset.card_empty, yaoHwangLowerBound_zero, stateWeightedCost_empty_right,
                  hsdiff, hQ1] at hlb_t hlb_f
                have h1 := mul_le_mul_of_nonneg_left hlb_t hp0.le
                have h2 := mul_le_mul_of_nonneg_left hlb_f hq0.le
                have hsum : p * ptaExpectedCost p (n - 1) +
                    (1 - p) * ptaExpectedCost p (n - 1) = ptaExpectedCost p (n - 1) := by ring
                have hdiff := ptaExpectedCost_diff_lt_one_of_pos hpL hpR (show 1 ≤ n - 1 by omega)
                rw [show n - 1 + 1 = n by omega] at hdiff
                exfalso; linarith
            · have hQ2 : 2 ≤ Q.card := by omega
              have hcost := stateWeightedCost_node_empty hT p
              rw [stateWeightedCost_empty_right, stateWeightedCost_empty_right] at hcost
              simp only [hQ1, ↓reduceIte] at hkt
              have hlb_f := yaoHwangLowerBound_le_stateWeightedCost hkf hpL.le hpR.le
              rw [Finset.card_empty, yaoHwangLowerBound_zero, stateWeightedCost_empty_right,
                hsdiff] at hlb_f
              have hlb_t := yaoHwangLowerBound_le_stateWeightedCost hkt hpL.le hpR.le
              rw [hsdiff] at hlb_t
              by_cases hQ2_eq : Q.card = 2
              · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hQ2_eq
                rw [hQ2_eq] at hcost hsdiff
                obtain ⟨x, y, l, hpair, hxy, hkt_eq, hlt, hlf, hkf_le, hlt_le, hlf_le, hlt_c⟩ :=
                  isPTAAt_pair_subtrees hab hkf hkt (hcard ▸ hsdiff) (by omega) hpL hpR
                    (by rw [hcard]; linarith)
                have hpta_kf := ih (n - 2) (by omega) hkf hkf_le (by rw [hsdiff])
                have hpta_lt := ih (n - 1) (by omega) hlt hlt_le (by rw [hlt_c, hcard])
                have hpta_lf := ih (n - 2) (by omega) hlf hlf_le (by rw [hsdiff])
                have haB : a ∈ B := hQB (Finset.mem_insert_self a {b})
                have hbB : b ∈ B := hQB (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
                exact .pair hDB a b haB hbB hab k hpta_kf x y l hpair hxy hkt_eq hpta_lt hpta_lf
              · have hQ3 : 3 ≤ Q.card := by omega
                rcases eq_or_lt_of_le hQ3 with hQ3_eq | hQ4
                · rw [← hQ3_eq, yaoHwangLowerBound_three] at hlb_t
                  rw [← hQ3_eq] at hcost hlb_f
                  rw [show n - 3 + 3 = n by omega] at hlb_t
                  have hmf := mul_le_mul_of_nonneg_left hlb_f (pow_nonneg hq0.le 3)
                  have hstr : 0 < q * (1 - 2 * q ^ 2) := mul_pos hq0 h2q2
                  exfalso; linarith
                · rw [yaoHwangLowerBound_of_four_le p (n - Q.card) hQ4] at hlb_t
                  rw [show n - Q.card + Q.card = n by omega] at hlb_t
                  have hmf := mul_le_mul_of_nonneg_left hlb_f (pow_nonneg hq0.le Q.card)
                  exfalso; linarith

/-- Uniqueness of PTA on the open interval `((2 - √2)/2, (3 - √5)/2)`: any nested group testing
algorithm on `U` matching `ptaExpectedCost p U.card` satisfies `IsPTA U T`. -/
theorem isPTA_of_binomExpectedCost_eq {α : Type*} [DecidableEq α] {U : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : IsNestedAlgorithm U T)
    {p : ℝ} (hpL : (2 - Real.sqrt 2) / 2 < p) (hpR : p < (3 - Real.sqrt 5) / 2)
    (heq : binomExpectedCost U p T = ptaExpectedCost p U.card) : IsPTA U T :=
  isPTAAt_of_binomExpectedCost_le (isNestedAlgorithm_iff U T |>.mp hT) hpL hpR heq.le

/-- Explicit nested tree on `Fin 3` querying the full triple `{0, 1, 2}` at the root and then
isolating defectives via `{0}`, `{1, 2}`, `{1}`, and `{2}`. Ties PTA at the left endpoint
`p = (2 - √2) / 2`. -/
@[expose]
def tripleFin3 : QueryComplexity.DTree (Finset (Fin 3)) Bool (Finset (Fin 3)) :=
  .node ({0, 1, 2} : Finset (Fin 3)) fun ans012 ↦
    if ans012 then
      .node {0} fun ans0 ↦
        if ans0 then
          .node {1, 2} fun ans12 ↦
            if ans12 then
              .node {1} fun ans1 ↦
                if ans1 then .node {2} fun ans2 ↦ if ans2 then .leaf {0, 1, 2} else .leaf {0, 1}
                else .leaf {0, 2}
            else .leaf {0}
        else
          .node {1} fun ans1 ↦
            if ans1 then .node {2} fun ans2 ↦ if ans2 then .leaf {1, 2} else .leaf {1}
            else .leaf {2}
    else .leaf ∅

lemma tripleFin3_def :
    tripleFin3 =
      QueryComplexity.DTree.node ({0, 1, 2} : Finset (Fin 3)) fun ans012 ↦
        if ans012 then
          .node {0} fun ans0 ↦
            if ans0 then
              .node {1, 2} fun ans12 ↦
                if ans12 then
                  .node {1} fun ans1 ↦
                    if ans1 then .node {2} fun ans2 ↦
                      if ans2 then .leaf {0, 1, 2} else .leaf {0, 1}
                    else .leaf {0, 2}
                else .leaf {0}
            else
              .node {1} fun ans1 ↦
                if ans1 then .node {2} fun ans2 ↦ if ans2 then .leaf {1, 2} else .leaf {1}
                else .leaf {2}
        else .leaf ∅ := rfl

private lemma isNestedState_triple12 (D : Finset (Fin 3)) (hD : Disjoint D {1, 2}) :
    IsNestedState D ∅ {1, 2} (.node {1} fun ans1 ↦
      if ans1 then .node {2} fun ans2 ↦ if ans2 then .leaf (D ∪ {1, 2}) else .leaf (D ∪ {1})
      else .leaf (D ∪ {2})) := by
  rw [isNestedState_node_nonempty _ _ _ _ (by decide)]
  refine ⟨by simp, hD, by simp, by decide, by decide, by decide, ?_, ?_⟩
  · have hcard : ({1} : Finset (Fin 3)).card = 1 := by decide
    have hsdiff : ({1, 2} : Finset (Fin 3)) \ {1} = {2} := by decide
    simp only [hcard, ↓reduceIte, hsdiff, Finset.empty_union]
    rw [isNestedState_node_empty]
    refine ⟨Finset.disjoint_union_left.mpr ⟨hD.mono_right (by decide), by decide⟩, by decide,
      Finset.Subset.rfl, ?_, ?_⟩
    · simp
    · have hc2 : ({2} : Finset (Fin 3)).card = 1 := by decide
      simp [hc2]
  · have hsdiff : ({1, 2} : Finset (Fin 3)) \ {1} = {2} := by decide
    have hcard : ({2} : Finset (Fin 3)).card = 1 := by decide
    simp [hsdiff, hcard]

/-- `tripleFin3` is a nested group testing algorithm on `Fin 3`. -/
theorem tripleFin3_isNestedAlgorithm :
    IsNestedAlgorithm (Finset.univ : Finset (Fin 3)) tripleFin3 := by
  rw [isNestedAlgorithm_iff, tripleFin3_def, isNestedState_node_empty]
  have huniv : (Finset.univ : Finset (Fin 3)) \ {0, 1, 2} = ∅ := by decide
  have hcard3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  refine ⟨by simp, by decide, by decide, by simp [huniv], ?_⟩
  simp only [hcard3, OfNat.ofNat_ne_one, ↓reduceIte, huniv]
  rw [isNestedState_node_nonempty _ _ _ _ (by decide)]
  have hsdiff0 : ({0, 1, 2} : Finset (Fin 3)) \ {0} = {1, 2} := by decide
  refine ⟨by simp, by simp, by simp, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [Finset.card_singleton, ↓reduceIte, hsdiff0, Finset.empty_union]
    rw [isNestedState_node_empty]
    have hcard12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    refine ⟨by decide, by decide, Finset.Subset.rfl, by simp, ?_⟩
    simp only [hcard12, OfNat.ofNat_ne_one, ↓reduceIte, Finset.sdiff_self]
    simpa [show ({0} ∪ {1, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
      show ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} by decide,
      show ({0} ∪ {2} : Finset (Fin 3)) = {0, 2} by decide] using
      isNestedState_triple12 {0} (by decide)
  · have hcard12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    simp only [hsdiff0, hcard12, OfNat.ofNat_ne_one, ↓reduceIte]
    simpa using isNestedState_triple12 ∅ (by simp)

/-- `tripleFin3` is not a PTA tree on `Fin 3` because its root pool has size 3. -/
theorem tripleFin3_not_isPTA :
    ¬ IsPTA (Finset.univ : Finset (Fin 3)) tripleFin3 := by
  intro hpta
  rw [isPTA_def, isPTAAt_two_le_iff ∅ (by simp)] at hpta
  obtain ⟨_, a, b, _, _, _, hab, heq, _⟩ := hpta
  rw [tripleFin3_def] at heq
  injection heq with hpool _
  have hcard := congrArg Finset.card hpool
  rw [show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide, Finset.card_pair hab] at hcard
  omega

private lemma tripleFin3_cost (b0 b1 b2 : Bool) :
    tripleFin3.cost (groupOracle fun x : Fin 3 ↦ match x with
      | 0 => b0 | 1 => b1 | 2 => b2) =
      if !b0 && !b1 && !b2 then 1
      else if !b0 && !b1 && b2 then 3
      else if !b0 && b1 then 4
      else if !b1 && !b2 then 3
      else if !b1 && b2 then 4
      else 5 := by
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [tripleFin3_def, QueryComplexity.DTree.cost_node, QueryComplexity.DTree.cost_leaf,
      groupOracle_def]

/-- Exact binomial expected cost polynomial of `tripleFin3` on `Fin 3`. -/
theorem binomExpectedCost_tripleFin3 (p : ℝ) :
    binomExpectedCost (Finset.univ : Finset (Fin 3)) p tripleFin3 =
      5 - 2 * (1 - p) - (1 - p) ^ 2 - (1 - p) ^ 3 := by
  rw [binomExpectedCost_def]
  let U : Finset (Fin 3) := Finset.univ
  let eqv : (U → Bool) ≃ Bool × Bool × Bool :=
    ⟨fun w ↦ (w ⟨0, Finset.mem_univ 0⟩, w ⟨1, Finset.mem_univ 1⟩, w ⟨2, Finset.mem_univ 2⟩),
      fun b i ↦ match i.val with | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2,
      fun w ↦ funext fun ⟨j, _⟩ ↦ by fin_cases j <;> rfl,
      fun ⟨_, _, _⟩ ↦ rfl⟩
  let eqvFin : Fin 3 ≃ U :=
    ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun j ↦ j.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hwt : ∀ b : Bool × Bool × Bool,
      binomCostWeight U p (eqv.symm b) =
        (if b.1 then p else 1 - p) * (if b.2.1 then p else 1 - p) *
          (if b.2.2 then p else 1 - p) := by
    rintro ⟨b0, b1, b2⟩
    rw [binomCostWeight_def, ← Fintype.prod_equiv eqvFin
      (fun i : Fin 3 ↦ if eqv.symm (b0, b1, b2) ⟨i, Finset.mem_univ i⟩ then p else 1 - p)
      _ (fun _ ↦ rfl), Fin.prod_univ_three]
    rfl
  have heqv := Fintype.sum_equiv eqv
    (fun w : U → Bool ↦ binomCostWeight U p w *
      (tripleFin3.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) : ℝ))
    (fun b : Bool × Bool × Bool ↦
      (if b.1 then p else 1 - p) * (if b.2.1 then p else 1 - p) *
        (if b.2.2 then p else 1 - p) *
        (tripleFin3.cost (groupOracle fun x ↦ match x with
          | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2) : ℝ))
    fun w ↦ by
      have hbw : binomCostWeight U p w =
          (if (eqv w).1 then p else 1 - p) * (if (eqv w).2.1 then p else 1 - p) *
            (if (eqv w).2.2 then p else 1 - p) := by simpa using hwt (eqv w)
      rw [hbw]; congr 1; apply congrArg Nat.cast; apply congrArg tripleFin3.cost
      apply congrArg groupOracle; funext x; fin_cases x <;> simp [U, eqv]
  rw [heqv]
  simp_rw [tripleFin3_cost, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num; ring

/-- Right-endpoint tie at `p = (3 - √5) / 2`: `indivTree` on `Fin 2` is nested, not PTA, and
achieves the exact same binomial expected cost as PTA. -/
theorem indivTree_fin_two_eq_pta_at_right_endpoint :
    IsNestedAlgorithm (Finset.univ : Finset (Fin 2)) (indivTree Finset.univ) ∧
      ¬ IsPTA (Finset.univ : Finset (Fin 2)) (indivTree Finset.univ) ∧
      binomExpectedCost (Finset.univ : Finset (Fin 2)) ((3 - Real.sqrt 5) / 2)
          (indivTree Finset.univ) =
        ptaExpectedCost ((3 - Real.sqrt 5) / 2) 2 := by
  refine ⟨indivTree_isNestedAlgorithm _, fun hpta ↦ ?_, ?_⟩
  · rw [isPTA_def, isPTAAt_two_le_iff ∅ (by simp)] at hpta
    obtain ⟨_, a, b, _, _, _, hab, heq, _⟩ := hpta
    rw [indivTree_def, indivTreeAt_nonempty ∅ Finset.univ_nonempty] at heq
    injection heq with hpool _
    have hcard := congrArg Finset.card hpool
    rw [Finset.card_singleton, Finset.card_pair hab] at hcard; omega
  · rw [binomExpectedCost_indivTree, Finset.card_univ, Fintype.card_fin, ptaExpectedCost_two]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq]; norm_num

/-- Left-endpoint tie at `p = (2 - √2) / 2`: `tripleFin3` is nested, not PTA, and achieves the
exact same binomial expected cost as PTA on `Fin 3`. -/
theorem tripleFin3_eq_pta_at_left_endpoint :
    IsNestedAlgorithm (Finset.univ : Finset (Fin 3)) tripleFin3 ∧
      ¬ IsPTA (Finset.univ : Finset (Fin 3)) tripleFin3 ∧
      binomExpectedCost (Finset.univ : Finset (Fin 3)) ((2 - Real.sqrt 2) / 2) tripleFin3 =
        ptaExpectedCost ((2 - Real.sqrt 2) / 2) 3 := by
  refine ⟨tripleFin3_isNestedAlgorithm, tripleFin3_not_isPTA, ?_⟩
  rw [binomExpectedCost_tripleFin3, ptaExpectedCost_three]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcb : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq]
  ring_nf; rw [hsq, hcb]; ring

/-- Complete characterization of PTA optimality for `p ∈ (0, 1)`: PTA minimizes expected cost over
all nested algorithms for all `n : ℕ` if and only if `(2 - √2) / 2 ≤ p ≤ (3 - √5) / 2`. -/
theorem pta_optimal_iff_mem_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (n : ℕ) (T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))),
        IsNestedAlgorithm Finset.univ T →
          ptaExpectedCost p n ≤ binomExpectedCost Finset.univ p T) ↔
      (2 - Real.sqrt 2) / 2 ≤ p ∧ p ≤ (3 - Real.sqrt 5) / 2 := by
  constructor
  · intro hopt
    set q := 1 - p
    have hq0 : 0 < q := by linarith
    have h2 := hopt 2 (indivTree Finset.univ) (indivTree_isNestedAlgorithm _)
    rw [binomExpectedCost_indivTree, Finset.card_univ, Fintype.card_fin, ptaExpectedCost_two] at h2
    norm_num at h2
    have h3 := hopt 3 tripleFin3 tripleFin3_isNestedAlgorithm
    rw [binomExpectedCost_tripleFin3, ptaExpectedCost_three] at h3
    have hq2_ge : 0 ≤ q ^ 2 + q - 1 := by dsimp [q]; linarith
    have hquad : 5 ≤ (2 * q + 1) ^ 2 := by
      linarith [show (2 * q + 1) ^ 2 - 5 = 4 * (q ^ 2 + q - 1) by ring]
    have hsq5 : Real.sqrt 5 ≤ 2 * q + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, hquad⟩
    have hq2 : 0 ≤ q * (1 - 2 * q ^ 2) := by dsimp [q]; linarith
    have h12q2 : (2 * q) ^ 2 ≤ 2 := by
      have : 0 ≤ 1 - 2 * q ^ 2 := nonneg_of_mul_nonneg_right hq2 hq0
      linarith
    have hsq2 : 2 * q ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le h12q2
    exact ⟨by dsimp [q] at hsq2; linarith, by dsimp [q] at hsq5; linarith⟩
  · rintro ⟨hpL, hpR⟩ n T hT
    simpa using ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm hT hpL hpR

/-- Complete characterization of PTA unique optimality for `p ∈ (0, 1)`: PTA is the unique optimal
nested algorithm for all `n : ℕ` if and only if `(2 - √2) / 2 < p < (3 - √5) / 2`. -/
theorem pta_unique_optimal_iff_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (n : ℕ) (T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))),
        IsNestedAlgorithm Finset.univ T →
          ptaExpectedCost p n ≤ binomExpectedCost Finset.univ p T ∧
            (binomExpectedCost Finset.univ p T = ptaExpectedCost p n →
              IsPTA Finset.univ T)) ↔
      (2 - Real.sqrt 2) / 2 < p ∧ p < (3 - Real.sqrt 5) / 2 := by
  constructor
  · intro huniq
    obtain ⟨hpL, hpR⟩ := (pta_optimal_iff_mem_Icc hp0 hp1).mp fun n T hT ↦ (huniq n T hT).1
    refine ⟨lt_of_le_of_ne hpL fun heq ↦ ?_, lt_of_le_of_ne hpR fun heq ↦ ?_⟩
    · obtain ⟨hnest, hnpta, hcost⟩ := tripleFin3_eq_pta_at_left_endpoint
      rw [heq] at hcost
      exact hnpta ((huniq 3 tripleFin3 hnest).2 hcost)
    · obtain ⟨hnest, hnpta, hcost⟩ := indivTree_fin_two_eq_pta_at_right_endpoint
      rw [← heq] at hcost
      exact hnpta ((huniq 2 (indivTree Finset.univ) hnest).2 hcost)
  · rintro ⟨hpL, hpR⟩ n T hT
    refine ⟨?_, fun heq ↦ isPTA_of_binomExpectedCost_eq hT hpL hpR (by simpa using heq)⟩
    simpa using ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm hT hpL.le hpR.le

end OptimalityAndUniqueness

/-! ### Measure-Theoretic BTA Optimality and Uniqueness Lifts -/

section MeasureTheoreticOptimality

/-- Under BTA1--BTA2, the Bochner-expected query cost of any PTA tree `P_tree` on `U` equals
`ptaExpectedCost p U.card`. -/
theorem integral_cost_of_isPTA {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : U → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : U, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    {P_tree : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hP : IsPTA U P_tree) :
    ∫ ω, (P_tree.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ) ∂P =
      ptaExpectedCost p U.card := by
  rw [integral_cost_eq_binomExpectedCost hp0 hp1 hX_indep hX_law P_tree,
    binomExpectedCost_of_isPTA hP p]

/-- Measure-theoretic BTA optimality: for `p ∈ [(2 - √2)/2, (3 - √5)/2]`, any PTA tree `P_tree`
on `U` minimizes Bochner-expected query cost among all nested algorithms `T` on `U`. -/
theorem integral_cost_pta_le_of_isNestedAlgorithm {α Ω : Type*} [DecidableEq α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : U → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : U, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    {P_tree T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hP : IsPTA U P_tree)
    (hT : IsNestedAlgorithm U T) (hpL : (2 - Real.sqrt 2) / 2 ≤ p)
    (hpR : p ≤ (3 - Real.sqrt 5) / 2) :
    ∫ ω, (P_tree.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ) ∂P ≤
      ∫ ω, (T.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ) ∂P := by
  rw [integral_cost_eq_binomExpectedCost hp0 hp1 hX_indep hX_law P_tree,
    integral_cost_eq_binomExpectedCost hp0 hp1 hX_indep hX_law T]
  exact binomExpectedCost_pta_le_of_isNestedAlgorithm hP hT hpL hpR

/-- Measure-theoretic BTA optimality specialized to the canonical PTA tree `ptaTree U`. -/
theorem integral_cost_ptaTree_le_of_isNestedAlgorithm {α Ω : Type*} [LinearOrder α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : U → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : U, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : IsNestedAlgorithm U T)
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2) :
    ∫ ω, ((ptaTree U).cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ) ∂P ≤
      ∫ ω, (T.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ) ∂P :=
  integral_cost_pta_le_of_isNestedAlgorithm hp0 hp1 hX_indep hX_law (ptaTree_isPTA U) hT hpL hpR

/-- Measure-theoretic BTA uniqueness on `((2 - √2)/2, (3 - √5)/2)`: any nested algorithm `T`
on `U` matching the PTA Bochner-expected cost satisfies `IsPTA U T`. -/
theorem isPTA_of_integral_cost_eq {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : U → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : U, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    {P_tree T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hP : IsPTA U P_tree)
    (hT : IsNestedAlgorithm U T) (hpL : (2 - Real.sqrt 2) / 2 < p)
    (hpR : p < (3 - Real.sqrt 5) / 2)
    (heq : ∫ ω, (T.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ) ∂P =
      ∫ ω, (P_tree.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ) ∂P) :
    IsPTA U T := by
  rw [integral_cost_eq_binomExpectedCost hp0 hp1 hX_indep hX_law T,
    integral_cost_of_isPTA hp0 hp1 hX_indep hX_law hP] at heq
  exact isPTA_of_binomExpectedCost_eq hT hpL hpR heq

/-- Complete measure-theoretic characterization on the canonical Bernoulli product spaces: for
`p ∈ (0, 1)`, `ptaTree Finset.univ` minimizes Bochner-expected query cost among nested algorithms
for all `n : ℕ` if and only if `(2 - √2) / 2 ≤ p ≤ (3 - √5) / 2`. -/
theorem integral_cost_pta_optimal_iff_mem_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (n : ℕ) (T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))),
        IsNestedAlgorithm Finset.univ T →
          ∫ ω : ↥(Finset.univ : Finset (Fin n)) → ℝ,
              ((ptaTree Finset.univ).cost (groupOracle fun x ↦
                if hx : x ∈ (Finset.univ : Finset (Fin n)) then decide (ω ⟨x, hx⟩ = 1)
                else false) : ℝ) ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) ≤
            ∫ ω : ↥(Finset.univ : Finset (Fin n)) → ℝ, (T.cost (groupOracle fun x ↦
              if hx : x ∈ (Finset.univ : Finset (Fin n)) then decide (ω ⟨x, hx⟩ = 1)
              else false) : ℝ) ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩))) ↔
      (2 - Real.sqrt 2) / 2 ≤ p ∧ p ≤ (3 - Real.sqrt 5) / 2 := by
  have hbridge : ∀ (n : ℕ) (T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))),
      ∫ ω : ↥(Finset.univ : Finset (Fin n)) → ℝ, (T.cost (groupOracle fun x ↦
          if hx : x ∈ (Finset.univ : Finset (Fin n)) then decide (ω ⟨x, hx⟩ = 1)
          else false) : ℝ) ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) =
        binomExpectedCost (Finset.univ : Finset (Fin n)) p T := fun n T ↦
    integral_cost_eq_binomExpectedCost hp0.le hp1.le
      (iIndepFun_coord_bernoulliPi Finset.univ hp0.le hp1.le)
      (hasLaw_coord_bernoulliPi Finset.univ hp0.le hp1.le) T
  simp_rw [hbridge, binomExpectedCost_of_isPTA (ptaTree_isPTA _), Finset.card_univ,
    Fintype.card_fin]
  exact pta_optimal_iff_mem_Icc hp0 hp1

/-- Complete measure-theoretic characterization of unique PTA optimality on the canonical Bernoulli
product spaces: for `p ∈ (0, 1)`, `ptaTree Finset.univ` is the unique Bochner-expected cost
minimizer among nested algorithms for all `n : ℕ` if and only if
`(2 - √2) / 2 < p < (3 - √5) / 2`. -/
theorem integral_cost_pta_unique_optimal_iff_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (n : ℕ) (T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))),
        IsNestedAlgorithm Finset.univ T →
          (∫ ω : ↥(Finset.univ : Finset (Fin n)) → ℝ,
              ((ptaTree Finset.univ).cost (groupOracle fun x ↦
                if hx : x ∈ (Finset.univ : Finset (Fin n)) then decide (ω ⟨x, hx⟩ = 1)
                else false) : ℝ) ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) ≤
            ∫ ω : ↥(Finset.univ : Finset (Fin n)) → ℝ, (T.cost (groupOracle fun x ↦
              if hx : x ∈ (Finset.univ : Finset (Fin n)) then decide (ω ⟨x, hx⟩ = 1)
              else false) : ℝ) ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩))) ∧
          (∫ ω : ↥(Finset.univ : Finset (Fin n)) → ℝ, (T.cost (groupOracle fun x ↦
              if hx : x ∈ (Finset.univ : Finset (Fin n)) then decide (ω ⟨x, hx⟩ = 1)
              else false) : ℝ) ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) =
            ∫ ω : ↥(Finset.univ : Finset (Fin n)) → ℝ,
              ((ptaTree Finset.univ).cost (groupOracle fun x ↦
                if hx : x ∈ (Finset.univ : Finset (Fin n)) then decide (ω ⟨x, hx⟩ = 1)
                else false) : ℝ) ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) →
            IsPTA Finset.univ T)) ↔
      (2 - Real.sqrt 2) / 2 < p ∧ p < (3 - Real.sqrt 5) / 2 := by
  have hbridge : ∀ (n : ℕ) (T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))),
      ∫ ω : ↥(Finset.univ : Finset (Fin n)) → ℝ, (T.cost (groupOracle fun x ↦
          if hx : x ∈ (Finset.univ : Finset (Fin n)) then decide (ω ⟨x, hx⟩ = 1)
          else false) : ℝ) ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) =
        binomExpectedCost (Finset.univ : Finset (Fin n)) p T := fun n T ↦
    integral_cost_eq_binomExpectedCost hp0.le hp1.le
      (iIndepFun_coord_bernoulliPi Finset.univ hp0.le hp1.le)
      (hasLaw_coord_bernoulliPi Finset.univ hp0.le hp1.le) T
  simp_rw [hbridge, binomExpectedCost_of_isPTA (ptaTree_isPTA _), Finset.card_univ,
    Fintype.card_fin]
  exact pta_unique_optimal_iff_mem_Ioo hp0 hp1

end MeasureTheoreticOptimality

end ProbabilityTheory
