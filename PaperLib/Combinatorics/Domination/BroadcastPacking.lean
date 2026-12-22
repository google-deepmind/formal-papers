module

public import PaperLib.Combinatorics.Domination.Broadcast
public import PaperLib.Combinatorics.Domination.Packing

import Mathlib.Tactic.FinCases

/-!
# Broadcast Domination Integer Programming, `2`-Packing Normal Form, and Benchmarks

Integer linear programming equivalence for $k$-limited broadcast domination, the
closed-neighborhood $2$-packing normal form and sharpness tree for optimal $2$-limited dominating
broadcasts, and exact benchmark evaluations on canonical Mathlib `SimpleGraph` carriers, proved
under standard Lean axioms.

## Main declarations

- **Zero--one integer linear program**: `SimpleGraph.IsBroadcastILPFeasible`,
  `SimpleGraph.broadcastILPObj`, `SimpleGraph.exists_isBroadcastILPFeasible_obj_eq`,
  `SimpleGraph.limitedBroadcastDomNum_eq_sInf_ilp`.
- **`2`-limited `2`-packing normal form and sharpness**:
  `SimpleGraph.two_le_edist_of_optimal_two`,
  `SimpleGraph.exists_optimal_isLimitedDominatingBroadcast_two_packing`,
  `SimpleGraph.doubleSpiderGraph`,
  `SimpleGraph.exists_graph_not_isTwoPacking_pos_of_optimal_two`.
- **Benchmarks and witnesses**: `SimpleGraph.limitedBroadcastDomNum_bot`,
  `SimpleGraph.broadcastDomNum_bot`, `SimpleGraph.limitedBroadcastDomNum_top`,
  `SimpleGraph.broadcastDomNum_top`, `SimpleGraph.limitedBroadcastDomNum_pathGraph_three`,
  `SimpleGraph.limitedBroadcastDomNum_cycleGraph_three`,
  `SimpleGraph.limitedBroadcastDomNum_cycleGraph_four`,
  `SimpleGraph.exists_isLimitedDominatingBroadcast_nontrivial`,
  `SimpleGraph.exists_not_isLimitedDominatingBroadcast_nontrivial`.

## References

* Aaron Slobodin, Gary MacGillivray, Wendy Myrvold, *Proving exact values for the $2$-limited
  broadcast domination number on grid graphs*, arXiv:2110.08943 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Zero--One Integer Linear Programming Formulation -/

section ILP
variable {V : Type*} [Fintype V]

/-- Feasibility predicate for the zero--one integer linear program of `k`-limited broadcast
domination on `G`: each entry `x i ℓ` lies in `{0, 1}` and every vertex `j` is covered by at
least one active pair `(i, ℓ)` with `G.edist i j ≤ ℓ.val + 1`. -/
def IsBroadcastILPFeasible (G : SimpleGraph V) (k : ℕ) (x : V → Fin k → ℕ) : Prop := by
  classical
  exact (∀ i ℓ, x i ℓ = 0 ∨ x i ℓ = 1) ∧
    ∀ j : V, 1 ≤ ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.filter (fun i ↦ G.edist i j ≤ ℓ.val + 1), x i ℓ

lemma isBroadcastILPFeasible_iff (G : SimpleGraph V) (k : ℕ) (x : V → Fin k → ℕ) :
    G.IsBroadcastILPFeasible k x ↔
      (∀ i ℓ, x i ℓ = 0 ∨ x i ℓ = 1) ∧
        ∀ j : V, 1 ≤ ∑ ℓ : Fin k,
          ∑ i ∈ (by classical exact Finset.univ.filter fun i ↦ G.edist i j ≤ ℓ.val + 1), x i ℓ :=
  Iff.rfl

/-- Objective function $\sum_{\ell < k} \sum_{i \in V} (\ell + 1) x_{i,\ell}$ of the broadcast
domination integer linear program. -/
def broadcastILPObj {k : ℕ} (x : V → Fin k → ℕ) : ℕ :=
  ∑ ℓ : Fin k, ∑ i : V, (ℓ.val + 1) * x i ℓ

lemma broadcastILPObj_def {k : ℕ} (x : V → Fin k → ℕ) :
    broadcastILPObj x = ∑ ℓ : Fin k, ∑ i : V, (ℓ.val + 1) * x i ℓ := Eq.symm rfl

/-- Every `k`-limited dominating broadcast `f` induces a feasible `0`--`1` ILP array `x` with
`broadcastILPObj x = broadcastCost f`. -/
theorem exists_isBroadcastILPFeasible_of_isLimitedDominatingBroadcast {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : G.IsLimitedDominatingBroadcast k f) :
    ∃ x : V → Fin k → ℕ, G.IsBroadcastILPFeasible k x ∧ broadcastILPObj x = broadcastCost f := by
  classical
  let x : V → Fin k → ℕ := fun i ℓ ↦ if f i = ℓ.val + 1 then 1 else 0
  refine ⟨x, ⟨fun i ℓ ↦ by dsimp [x]; split_ifs <;> simp, fun j ↦ ?_⟩, ?_⟩
  · obtain ⟨i₀, hi₀_pos, hi₀_dist⟩ := isDominatingBroadcast_iff.mp hf.2 j
    have hi₀_le : f i₀ ≤ k := hf.1 i₀
    let ℓ₀ : Fin k := ⟨f i₀ - 1, by omega⟩
    have hℓ₀ : ℓ₀.val + 1 = f i₀ := by dsimp [ℓ₀]; omega
    have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ G.edist i j ≤ (ℓ₀.val : ℕ∞) + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [(Nat.cast_add_one ℓ₀.val).symm, hℓ₀]
    have h1 : 1 ≤ x i₀ ℓ₀ := by simp [x, hℓ₀]
    have h2 : x i₀ ℓ₀ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ G.edist i j ≤ (ℓ₀.val : ℕ∞) + 1),
        x i ℓ₀ := Finset.single_le_sum (f := fun i ↦ x i ℓ₀) (fun _ _ ↦ Nat.zero_le _) hmem
    exact h1.trans (h2.trans (Finset.single_le_sum
      (f := fun ℓ : Fin k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ G.edist i j ≤ (ℓ.val : ℕ∞) + 1),
        x i ℓ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ₀)))
  · rw [broadcastILPObj_def, Finset.sum_comm, broadcastCost_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (f i) with h0 | hpos
    · simp [x, h0]
    · have hle : f i ≤ k := hf.1 i
      let ℓ₀ : Fin k := ⟨f i - 1, by omega⟩
      have hℓ₀ : ℓ₀.val + 1 = f i := by dsimp [ℓ₀]; omega
      rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ ℓ₀) h)]
      · simp [x, hℓ₀]
      · simp [x, show f i ≠ ℓ.val + 1 from fun heq ↦ hne (Fin.ext (by dsimp [ℓ₀]; omega))]

/-- Every feasible `0`--`1` ILP array `x` induces a `k`-limited dominating broadcast `f` with
`broadcastCost f ≤ broadcastILPObj x`. -/
theorem exists_isLimitedDominatingBroadcast_of_isBroadcastILPFeasible {G : SimpleGraph V} {k : ℕ}
    {x : V → Fin k → ℕ} (hx : G.IsBroadcastILPFeasible k x) :
    ∃ f : V → ℕ, G.IsLimitedDominatingBroadcast k f ∧ broadcastCost f ≤ broadcastILPObj x := by
  classical
  let f : V → ℕ := fun i ↦ Finset.univ.sup fun ℓ : Fin k ↦ (ℓ.val + 1) * x i ℓ
  have hlim : IsLimitedBroadcast k f := fun i ↦ Finset.sup_le fun ℓ _ ↦ by
    have hx_le : x i ℓ ≤ 1 := by rcases hx.1 i ℓ with h0 | h1 <;> omega
    exact (Nat.mul_le_mul_left _ hx_le).trans (by omega)
  have hdom : G.IsDominatingBroadcast f := isDominatingBroadcast_iff.mpr fun j ↦ by
    have hcov := hx.2 j
    have hex : ∃ ℓ : Fin k,
        ∃ i ∈ Finset.univ.filter (fun i ↦ G.edist i j ≤ (ℓ.val : ℕ∞) + 1), x i ℓ ≠ 0 := by
      by_contra hno; push Not at hno
      have hsum0 : (∑ ℓ : Fin k,
          ∑ i ∈ Finset.univ.filter (fun i ↦ G.edist i j ≤ (ℓ.val : ℕ∞) + 1), x i ℓ) = 0 :=
        Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun i hi ↦ hno ℓ i hi
      omega
    obtain ⟨ℓ, i, hi_mem, hne0⟩ := hex
    have hx1 : x i ℓ = 1 := by rcases hx.1 i ℓ with h0 | h1 <;> omega
    have hle_f : ℓ.val + 1 ≤ f i := by
      have hterm : ℓ.val + 1 = (ℓ.val + 1) * x i ℓ := by simp [hx1]
      exact hterm ▸ Finset.le_sup (f := fun ℓ : Fin k ↦ (ℓ.val + 1) * x i ℓ) (Finset.mem_univ ℓ)
    exact ⟨i, Nat.lt_of_lt_of_le (Nat.succ_pos _) hle_f,
      ((Finset.mem_filter.mp hi_mem).2).trans
        ((Nat.cast_add_one ℓ.val).symm.trans_le (Nat.cast_le.mpr hle_f))⟩
  have hcost : broadcastCost f ≤ broadcastILPObj x := by
    rw [broadcastILPObj_def, Finset.sum_comm, broadcastCost_def]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sup_le fun ℓ hℓ ↦
      Finset.single_le_sum (f := fun ℓ : Fin k ↦ (ℓ.val + 1) * x i ℓ) (fun _ _ ↦ Nat.zero_le _) hℓ
  exact ⟨f, ⟨hlim, hdom⟩, hcost⟩

/-- For `1 ≤ k`, `G` admits an ILP-feasible `0`--`1` array `x` achieving
`broadcastILPObj x = G.limitedBroadcastDomNum k`. -/
theorem exists_isBroadcastILPFeasible_obj_eq (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : V → Fin k → ℕ, G.IsBroadcastILPFeasible k x ∧
      broadcastILPObj x = G.limitedBroadcastDomNum k := by
  obtain ⟨f, hf, hcost⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq hk
  obtain ⟨x, hx, hobj⟩ := exists_isBroadcastILPFeasible_of_isLimitedDominatingBroadcast hf
  exact ⟨x, hx, hobj.trans hcost⟩

/-- For `1 ≤ k`, `G.limitedBroadcastDomNum k` equals the minimum objective value of the
broadcast domination zero--one integer linear program. -/
theorem limitedBroadcastDomNum_eq_sInf_ilp (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.limitedBroadcastDomNum k =
      sInf {c | ∃ x : V → Fin k → ℕ, G.IsBroadcastILPFeasible k x ∧ broadcastILPObj x = c} := by
  obtain ⟨x₀, hx₀, hobj₀⟩ := G.exists_isBroadcastILPFeasible_obj_eq hk
  refine le_antisymm ?_ (hobj₀ ▸ Nat.sInf_le ⟨x₀, hx₀, rfl⟩)
  obtain ⟨x, hx, hc⟩ := Nat.sInf_mem
    (s := {c | ∃ x : V → Fin k → ℕ, G.IsBroadcastILPFeasible k x ∧ broadcastILPObj x = c})
    ⟨G.limitedBroadcastDomNum k, x₀, hx₀, hobj₀⟩
  obtain ⟨f, hf, hle⟩ := exists_isLimitedDominatingBroadcast_of_isBroadcastILPFeasible hx
  exact (G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast hf).trans (hle.trans_eq hc)

end ILP

/-! ### 2. Structure of Optimal `2`-Limited Dominating Broadcasts -/

private lemma exists_common_ball_one_of_edist_le_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (hle : G.edist u v ≤ 2) : ∃ m : V, G.edist m u ≤ 1 ∧ G.edist m v ≤ 1 := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hle)
  have hw_le : w.length ≤ 2 := by exact_mod_cast (hw ▸ hle : (w.length : ℕ∞) ≤ 2)
  match w with
  | .nil => exact ⟨u, by simp, by simp⟩
  | .cons hadj₁ .nil => exact ⟨u, by simp, edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj₁)⟩
  | .cons hadj₁ (.cons hadj₂ .nil) =>
    exact ⟨_, edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj₁.symm),
      edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj₂)⟩
  | .cons _ (.cons _ (.cons _ _)) => simp only [Walk.length_cons] at hw_le; omega

section TwoPackingOptimality
variable {V : Type*} [Fintype V]

/-- In *every* optimal `2`-limited dominating broadcast `f` on `G`, any strength-`2` broadcaster
`u` and strength-`1` broadcaster `v` lie at extended distance at least `2` (in particular, are
non-adjacent). -/
theorem two_le_edist_of_optimal_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsLimitedDominatingBroadcast 2 f) (hopt : broadcastCost f = G.limitedBroadcastDomNum 2)
    {u v : V} (hu : f u = 2) (hv : f v = 1) : 2 ≤ G.edist u v := by
  classical
  by_contra hlt2
  have hne : u ≠ v := fun heq ↦ by subst heq; omega
  have hle1 : G.edist u v ≤ 1 := by
    have h12 : (1 : ℕ∞) + 1 = 2 := by norm_num
    rw [← h12, ENat.add_one_le_iff (by simp), not_lt] at hlt2; exact hlt2
  let f' : V → ℕ := fun w ↦ if w = v then 0 else f w
  have hf'_lim : IsLimitedBroadcast 2 f' := fun w ↦ by
    dsimp [f']
    split_ifs
    · exact Nat.zero_le 2
    · exact hf.1 w
  have hf'_dom : G.IsDominatingBroadcast f' := isDominatingBroadcast_iff.mpr fun x ↦ by
    obtain ⟨z, hz_pos, hz_dist⟩ := isDominatingBroadcast_iff.mp hf.2 x
    by_cases hzv : z = v
    · subst hzv
      have hdx : G.edist u x ≤ 2 :=
        G.edist_triangle.trans (by simpa [hv, one_add_one_eq_two] using add_le_add hle1 hz_dist)
      exact ⟨u, by simp [f', hne, hu], by simpa [f', hne, hu] using hdx⟩
    · exact ⟨z, by simp [f', hzv, hz_pos], by simpa [f', hzv] using hz_dist⟩
  have hf'_cost : broadcastCost f' + 1 = broadcastCost f := by
    have herase : ∑ w ∈ Finset.univ.erase v, f' w = ∑ w ∈ Finset.univ.erase v, f w :=
      Finset.sum_congr rfl fun w hw ↦ by simp [f', Finset.ne_of_mem_erase hw]
    rw [broadcastCost_def, broadcastCost_def,
      ← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ v),
      ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v), herase]
    simp [f', hv, add_comm]
  have hle := G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast ⟨hf'_lim, hf'_dom⟩
  omega

/-- Every finite simple graph `G` admits an optimal `2`-limited dominating broadcast `f`
(`broadcastCost f = G.limitedBroadcastDomNum 2`) whose strength-`1` broadcast set
`{v | f v = 1}` is a closed-neighborhood `2`-packing (`G.IsTwoPacking {v | f v = 1}`), with
`2 ≤ G.edist u v` whenever `f u = 2` and `f v = 1`, and no distinct `u, w, v` with `G.Adj w u`,
`G.Adj w v`, and `f u = 1 ∧ f w = 1 ∧ f v = 1`. -/
theorem exists_optimal_isLimitedDominatingBroadcast_two_packing (G : SimpleGraph V) :
    ∃ f : V → ℕ, G.IsLimitedDominatingBroadcast 2 f ∧
      broadcastCost f = G.limitedBroadcastDomNum 2 ∧
      G.IsTwoPacking {v | f v = 1} ∧
      (∀ u v, f u = 2 → f v = 1 → 2 ≤ G.edist u v) ∧
      (∀ u w v, G.Adj w u → G.Adj w v → ¬ (f u = 1 ∧ f w = 1 ∧ f v = 1)) := by
  classical
  let supp (g : V → ℕ) : Finset V := Finset.univ.filter fun w ↦ 0 < g w
  obtain ⟨f₀, hf₀, hcost₀⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq (by decide : 1 ≤ 2)
  let S_cards : Set ℕ := {m | ∃ f : V → ℕ, G.IsLimitedDominatingBroadcast 2 f ∧
    broadcastCost f = G.limitedBroadcastDomNum 2 ∧ (supp f).card = m}
  obtain ⟨f, hf, hcost, hcard_eq⟩ := Nat.sInf_mem (s := S_cards)
    ⟨(supp f₀).card, f₀, hf₀, hcost₀, rfl⟩
  have hmin : ∀ f' : V → ℕ, G.IsLimitedDominatingBroadcast 2 f' →
      broadcastCost f' ≤ broadcastCost f → (supp f).card ≤ (supp f').card := fun f' hf' hle ↦
    hcard_eq ▸ Nat.sInf_le ⟨f', hf', le_antisymm (hle.trans_eq hcost)
      (G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast hf'), rfl⟩
  have hpack : G.IsTwoPacking {v | f v = 1} := by
    rw [isTwoPacking_iff_three_le_edist]
    intro u hu v hv hne
    simp only [Set.mem_ofPred_eq] at hu hv
    by_contra hlt3
    have hle2 : G.edist u v ≤ 2 := by
      have h23 : (2 : ℕ∞) + 1 = 3 := by norm_num
      rw [← h23, ENat.add_one_le_iff (by simp), not_lt] at hlt3; exact hlt3
    obtain ⟨m, hmu, hmv⟩ := exists_common_ball_one_of_edist_le_two hle2
    let f' : V → ℕ := fun w ↦ if w = m then 2 else if w = u ∨ w = v then 0 else f w
    have hf'_lim : IsLimitedBroadcast 2 f' := fun w ↦ by
      dsimp [f']
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le 2
      · exact hf.1 w
    have hf'_dom : G.IsDominatingBroadcast f' := isDominatingBroadcast_iff.mpr fun x ↦ by
      obtain ⟨z, hz_pos, hz_dist⟩ := isDominatingBroadcast_iff.mp hf.2 x
      by_cases hzm : z = m
      · subst hzm
        have hz2 : G.edist z x ≤ 2 := hz_dist.trans (Nat.cast_le.mpr (hf.1 z))
        exact ⟨z, by simp [f'], by simpa [f'] using hz2⟩
      · by_cases hzu : z = u
        · subst hzu
          have hdx : G.edist m x ≤ 2 :=
            G.edist_triangle.trans (by simpa [hu, one_add_one_eq_two] using add_le_add hmu hz_dist)
          exact ⟨m, by simp [f'], by simpa [f'] using hdx⟩
        · by_cases hzv : z = v
          · subst hzv
            have hdx : G.edist m x ≤ 2 :=
              G.edist_triangle.trans
                (by simpa [hv, one_add_one_eq_two] using add_le_add hmv hz_dist)
            exact ⟨m, by simp [f'], by simpa [f'] using hdx⟩
          · exact ⟨z, by simp [f', hzm, hzu, hzv, hz_pos],
              by simpa [f', hzm, hzu, hzv] using hz_dist⟩
    have hf'_cost : broadcastCost f' ≤ broadcastCost f := by
      let A : Finset V := insert m {u, v}
      have hcompl : ∑ w ∈ Finset.univ \ A, f' w = ∑ w ∈ Finset.univ \ A, f w :=
        Finset.sum_congr rfl fun w hw ↦ by
          simp only [A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hw
          simp [f', hw.1, hw.2.1, hw.2.2]
      have hA_f' : ∑ w ∈ A, f' w = 2 := by
        rw [Finset.sum_eq_single m (fun w hwA hwm ↦ ?_)
          (fun hm ↦ absurd (Finset.mem_insert_self m {u, v}) hm)]
        · simp [f']
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
          rcases hwA with rfl | rfl | rfl
          · exact absurd rfl hwm
          · simp [f', hwm]
          · simp [f', hwm]
      have hA_f : 2 ≤ ∑ w ∈ A, f w := by
        calc 2 = f u + f v := by omega
          _ = ∑ w ∈ ({u, v} : Finset V), f w := (Finset.sum_pair hne).symm
          _ ≤ ∑ w ∈ A, f w := Finset.sum_le_sum_of_subset (Finset.subset_insert m {u, v})
      rw [broadcastCost_def, broadcastCost_def,
        ← Finset.sum_sdiff (Finset.subset_univ A) (f := f'),
        ← Finset.sum_sdiff (Finset.subset_univ A) (f := f), hcompl, hA_f']; omega
    have hsupp_sub : supp f' ⊆ insert m (supp f \ {u, v}) := fun w hw ↦ by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      by_cases hwm : w = m
      · simp [hwm]
      · have hnotuv : ¬ (w = u ∨ w = v) := fun huv ↦ by simp [f', hwm, huv] at hw
        push Not at hnotuv
        simp [supp, show 0 < f w by simpa [f', hwm, hnotuv.1, hnotuv.2] using hw,
          hnotuv.1, hnotuv.2]
    have huv_supp : ({u, v} : Finset V) ⊆ supp f := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp [supp, hu]
      · simp [supp, Finset.mem_singleton.mp hw', hv]
    have hcard_sdiff : (supp f \ {u, v}).card + 2 = (supp f).card := by
      simpa [Finset.card_pair hne] using Finset.card_sdiff_add_card_eq_card huv_supp
    have h1 := Finset.card_le_card hsupp_sub
    have h2 := Finset.card_insert_le m (supp f \ {u, v})
    exact absurd ((hmin f' ⟨hf'_lim, hf'_dom⟩ hf'_cost).trans (h1.trans h2)) (by omega)
  refine ⟨f, hf, hcost, hpack, fun u v hu hv ↦ two_le_edist_of_optimal_two hf hcost hu hv,
    fun u w v hwu _ ⟨hu, hw, _⟩ ↦ hpack.isIndepSet hw hu hwu.ne hwu⟩

end TwoPackingOptimality

section DoubleSpider

private def doubleSpiderDirEdge (i j : ℕ) : Bool :=
  (i == 0 && (j == 1 || j == 2 || j == 4 || j == 6)) ||
  (i == 1 && (j == 8 || j == 10 || j == 12)) ||
  (i == 2 && j == 3) || (i == 4 && j == 5) || (i == 6 && j == 7) ||
  (i == 8 && j == 9) || (i == 10 && j == 11) || (i == 12 && j == 13)

/-- Explicit `14`-vertex tree of maximum degree `4` formed by two adjacent centers `0` and `1`
each carrying three length-`2` pendant arms. -/
def doubleSpiderGraph : SimpleGraph (Fin 14) where
  Adj u v := doubleSpiderDirEdge u.val v.val = true ∨ doubleSpiderDirEdge v.val u.val = true
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

/-- Adjacency characterization for `SimpleGraph.doubleSpiderGraph`. -/
theorem doubleSpiderGraph_adj_iff (u v : Fin 14) :
    doubleSpiderGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 6)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 6)) ∨
      (u = 1 ∧ (v = 8 ∨ v = 10 ∨ v = 12)) ∨
      (v = 1 ∧ (u = 8 ∨ u = 10 ∨ u = 12)) ∨
      (u = 2 ∧ v = 3) ∨ (v = 2 ∧ u = 3) ∨
      (u = 4 ∧ v = 5) ∨ (v = 4 ∧ u = 5) ∨
      (u = 6 ∧ v = 7) ∨ (v = 6 ∧ u = 7) ∨
      (u = 8 ∧ v = 9) ∨ (v = 8 ∧ u = 9) ∨
      (u = 10 ∧ v = 11) ∨ (v = 10 ∧ u = 11) ∨
      (u = 12 ∧ v = 13) ∨ (v = 12 ∧ u = 13) := by
  dsimp [doubleSpiderGraph]
  fin_cases u <;> fin_cases v <;> decide

/-- Decidable adjacency on `SimpleGraph.doubleSpiderGraph`. -/
instance instDecidableRelDoubleSpiderGraphAdj : DecidableRel doubleSpiderGraph.Adj := fun u v ↦
  decidable_of_iff _ (doubleSpiderGraph_adj_iff u v).symm

private lemma doubleSpider_arm_cost {f : Fin 14 → ℕ}
    (hf : doubleSpiderGraph.IsLimitedDominatingBroadcast 2 f)
    {c a b : Fin 14} (hbc : b ≠ c) (hnadj_cb : ¬ doubleSpiderGraph.Adj c b)
    (hb_adj : ∀ w, doubleSpiderGraph.Adj b w ↔ w = a)
    (ha_adj : ∀ w, doubleSpiderGraph.Adj a w ↔ w = b ∨ w = c) :
    f c = 2 ∨ 1 ≤ f a + f b := by
  obtain ⟨w, _, hw_dist⟩ := isDominatingBroadcast_iff.mp hf.2 b
  have hle2 : doubleSpiderGraph.edist w b ≤ 2 := hw_dist.trans (Nat.cast_le.mpr (hf.1 w))
  by_cases hwb : w = b; · right; rw [← hwb]; omega
  by_cases hwa : w = a; · right; rw [← hwa]; omega
  by_cases hwc : w = c
  · left
    have hnot1 : ¬ doubleSpiderGraph.edist c b ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]; exact fun h ↦ h.elim hnadj_cb fun heq ↦ hbc heq.symm
    have h2 : (2 : ℕ∞) ≤ doubleSpiderGraph.edist c b := by
      have h12 : (1 : ℕ∞) + 1 = 2 := by norm_num
      rwa [← h12, ENat.add_one_le_iff (by simp), ← not_le]
    have hfc' : 2 ≤ f c := by exact_mod_cast (h2.trans (hwc ▸ hw_dist) : (2 : ℕ∞) ≤ f c)
    have := hf.1 c; omega
  · exfalso
    have hdisj : Disjoint (doubleSpiderGraph.closedNeighborSet w)
        (doubleSpiderGraph.closedNeighborSet b) := Set.disjoint_left.mpr fun x hxw hxb ↦ by
      rcases (doubleSpiderGraph.mem_closedNeighborSet b x).mp hxb with hxb_eq | hbx
      · rw [hxb_eq] at hxw
        exact ((doubleSpiderGraph.mem_closedNeighborSet w b).mp hxw).elim (Ne.symm hwb) fun h ↦
          hwa ((hb_adj w).mp h.symm)
      · rw [(hb_adj x).mp hbx] at hxw
        exact ((doubleSpiderGraph.mem_closedNeighborSet w a).mp hxw).elim (Ne.symm hwa) fun h ↦
          ((ha_adj w).mp h.symm).elim hwb hwc
    have : (3 : ℕ∞) ≤ 2 :=
      ((disjoint_closedNeighborSet_iff_three_le_edist hwb).mp hdisj).trans hle2
    norm_num at this

/-- Sharpness of `exists_optimal_isLimitedDominatingBroadcast_two_packing`: on `doubleSpiderGraph`,
`limitedBroadcastDomNum 2 = 4`, and for *every* optimal `2`-limited dominating broadcast `f`,
the full positive support `{v | 0 < f v}` fails to be a `2`-packing. -/
theorem exists_graph_not_isTwoPacking_pos_of_optimal_two :
    doubleSpiderGraph.limitedBroadcastDomNum 2 = 4 ∧
      ∀ f : Fin 14 → ℕ, doubleSpiderGraph.IsLimitedDominatingBroadcast 2 f →
        broadcastCost f = doubleSpiderGraph.limitedBroadcastDomNum 2 →
        ¬ doubleSpiderGraph.IsTwoPacking {v | 0 < f v} := by
  let f₀ : Fin 14 → ℕ := fun v ↦ if v = 0 ∨ v = 1 then 2 else 0
  have hf₀_dom : doubleSpiderGraph.IsLimitedDominatingBroadcast 2 f₀ := by
    refine ⟨fun v ↦ by dsimp [f₀]; split_ifs <;> decide, isDominatingBroadcast_iff.mpr fun v ↦ ?_⟩
    have hadj_le : ∀ {x y : Fin 14}, doubleSpiderGraph.Adj x y →
        doubleSpiderGraph.edist x y ≤ 2 := fun h ↦
      (edist_le_one_iff_adj_or_eq.mpr (Or.inl h)).trans (by decide)
    have hwalk2 : ∀ (y : Fin 14) {x z : Fin 14}, doubleSpiderGraph.Adj x y →
        doubleSpiderGraph.Adj y z → doubleSpiderGraph.edist x z ≤ 2 :=
      fun _ _ _ h1 h2 ↦ edist_le (.cons h1 (.cons h2 .nil))
    fin_cases v
    · exact ⟨0, by simp [f₀]⟩
    · exact ⟨1, by simp [f₀]⟩
    · exact ⟨0, by simp [f₀], hadj_le (by decide)⟩
    · exact ⟨0, by simp [f₀], hwalk2 2 (by decide) (by decide)⟩
    · exact ⟨0, by simp [f₀], hadj_le (by decide)⟩
    · exact ⟨0, by simp [f₀], hwalk2 4 (by decide) (by decide)⟩
    · exact ⟨0, by simp [f₀], hadj_le (by decide)⟩
    · exact ⟨0, by simp [f₀], hwalk2 6 (by decide) (by decide)⟩
    · exact ⟨1, by simp [f₀], hadj_le (by decide)⟩
    · exact ⟨1, by simp [f₀], hwalk2 8 (by decide) (by decide)⟩
    · exact ⟨1, by simp [f₀], hadj_le (by decide)⟩
    · exact ⟨1, by simp [f₀], hwalk2 10 (by decide) (by decide)⟩
    · exact ⟨1, by simp [f₀], hadj_le (by decide)⟩
    · exact ⟨1, by simp [f₀], hwalk2 12 (by decide) (by decide)⟩
  have hle4 : doubleSpiderGraph.limitedBroadcastDomNum 2 ≤ 4 :=
    (doubleSpiderGraph.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast hf₀_dom).trans_eq
      (by decide)
  have hforced : ∀ f : Fin 14 → ℕ, doubleSpiderGraph.IsLimitedDominatingBroadcast 2 f →
      broadcastCost f ≤ 4 → f 0 = 2 ∧ f 1 = 2 := by
    intro f hf hcost
    have ha1 := doubleSpider_arm_cost hf (c := 0) (a := 2) (b := 3) (by decide) (by decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
    have ha2 := doubleSpider_arm_cost hf (c := 0) (a := 4) (b := 5) (by decide) (by decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
    have ha3 := doubleSpider_arm_cost hf (c := 0) (a := 6) (b := 7) (by decide) (by decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
    have hb1 := doubleSpider_arm_cost hf (c := 1) (a := 8) (b := 9) (by decide) (by decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
    have hb2 := doubleSpider_arm_cost hf (c := 1) (a := 10) (b := 11) (by decide) (by decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
    have hb3 := doubleSpider_arm_cost hf (c := 1) (a := 12) (b := 13) (by decide) (by decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
    have h0le := hf.1 0; have h1le := hf.1 1
    have huniv : (Finset.univ : Finset (Fin 14)) =
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
    have hsum : broadcastCost f =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
          f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
      rw [broadcastCost_def, huniv]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton]; omega
    omega
  have heq4 : doubleSpiderGraph.limitedBroadcastDomNum 2 = 4 := by
    obtain ⟨f, hf, hcost⟩ :=
      doubleSpiderGraph.exists_isLimitedDominatingBroadcast_cost_eq (by decide : 1 ≤ 2)
    obtain ⟨hf0, hf1⟩ := hforced f hf (hcost.trans_le hle4)
    have hge4 : 4 ≤ broadcastCost f := by
      calc 4 = f 0 + f 1 := by omega
        _ = ∑ w ∈ ({0, 1} : Finset (Fin 14)), f w := (Finset.sum_pair (by decide)).symm
        _ ≤ broadcastCost f := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine ⟨heq4, fun f hf hcost hpack ↦ ?_⟩
  obtain ⟨hf0, hf1⟩ := hforced f hf (hcost.trans_le hle4)
  have h3 := (isTwoPacking_iff_three_le_edist _ _).mp hpack
    (show (0 : Fin 14) ∈ {v | 0 < f v} by simp [hf0])
    (show (1 : Fin 14) ∈ {v | 0 < f v} by simp [hf1]) (by decide)
  have : (3 : ℕ∞) ≤ 1 := h3.trans (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide)))
  norm_num at this

end DoubleSpider

/-! ### 3. Exact Evaluations on Benchmark Graph Families -/

section Benchmarks

/-- On the edgeless graph `⊥`, `limitedBroadcastDomNum k = Fintype.card V` for all `1 ≤ k`. -/
@[simp] theorem limitedBroadcastDomNum_bot {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k) :
    (⊥ : SimpleGraph V).limitedBroadcastDomNum k = Fintype.card V := by
  refine le_antisymm ((⊥ : SimpleGraph V).limitedBroadcastDomNum_le_card hk) ?_
  rw [le_limitedBroadcastDomNum_iff hk]
  intro f hf
  have hge1 : ∀ v : V, 1 ≤ f v := fun v ↦ by
    obtain ⟨u, hu_pos, hu_dist⟩ := isDominatingBroadcast_iff.mp hf.2 v
    by_cases huv : u = v
    · subst u; exact hu_pos
    · rw [edist_bot_of_ne huv] at hu_dist
      exact absurd (top_unique hu_dist) (ENat.natCast_ne_top (f u))
  simpa using broadcastCost_mono hge1

/-- On the edgeless graph `⊥`, `broadcastDomNum = Fintype.card V`. -/
@[simp] theorem broadcastDomNum_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).broadcastDomNum = Fintype.card V := by
  rcases isEmpty_or_nonempty V
  · simp
  · rw [(⊥ : SimpleGraph V).broadcastDomNum_eq_limitedBroadcastDomNum_card]
    exact limitedBroadcastDomNum_bot Fintype.card_pos

/-- On the complete graph `⊤` over a nonempty finite vertex type, `limitedBroadcastDomNum k = 1`. -/
@[simp] theorem limitedBroadcastDomNum_top {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
    (hk : 1 ≤ k) : (⊤ : SimpleGraph V).limitedBroadcastDomNum k = 1 :=
  ((⊤ : SimpleGraph V).limitedBroadcastDomNum_eq_one_iff hk).mpr dominationNumber_top

/-- On the complete graph `⊤` over a nonempty finite vertex type, `broadcastDomNum = 1`. -/
@[simp] theorem broadcastDomNum_top {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).broadcastDomNum = 1 := by
  rw [(⊤ : SimpleGraph V).broadcastDomNum_eq_limitedBroadcastDomNum_card]
  exact limitedBroadcastDomNum_top Fintype.card_pos

/-- On `pathGraph 3`, `limitedBroadcastDomNum k = 1` for all `1 ≤ k`. -/
@[simp] theorem limitedBroadcastDomNum_pathGraph_three {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph 3).limitedBroadcastDomNum k = 1 := by
  refine le_antisymm ?_ ((pathGraph 3).one_le_limitedBroadcastDomNum_of_nonempty hk)
  let f : Fin 3 → ℕ := fun v ↦ if v = 1 then 1 else 0
  have hlim : IsLimitedBroadcast k f := fun v ↦ by dsimp [f]; split_ifs <;> omega
  have hdom : (pathGraph 3).IsDominatingBroadcast f := isDominatingBroadcast_iff.mpr fun v ↦ by
    refine ⟨1, by simp [f], ?_⟩
    fin_cases v
    · exact edist_le_one_iff_adj_or_eq.mpr (Or.inl (pathGraph_adj.mpr (Or.inr rfl)))
    · simp [f]
    · exact edist_le_one_iff_adj_or_eq.mpr (Or.inl (pathGraph_adj.mpr (Or.inl rfl)))
  exact ((pathGraph 3).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
    ⟨hlim, hdom⟩).trans_eq (by decide)

/-- On `cycleGraph 3`, `limitedBroadcastDomNum k = 1` for all `1 ≤ k`. -/
@[simp] theorem limitedBroadcastDomNum_cycleGraph_three {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph 3).limitedBroadcastDomNum k = 1 :=
  le_antisymm
    ((limitedBroadcastDomNum_anti pathGraph_le_cycleGraph k).trans_eq
      (limitedBroadcastDomNum_pathGraph_three hk))
    ((cycleGraph 3).one_le_limitedBroadcastDomNum_of_nonempty hk)

/-- On `cycleGraph 4`, `limitedBroadcastDomNum k = 2` for all `1 ≤ k`. -/
@[simp] theorem limitedBroadcastDomNum_cycleGraph_four {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph 4).limitedBroadcastDomNum k = 2 := by
  have hle : (cycleGraph 4).limitedBroadcastDomNum k ≤ 2 :=
    ((cycleGraph 4).limitedBroadcastDomNum_le_dominationNumber hk).trans_eq
      dominationNumber_cycleGraph_four
  have hge1 : 1 ≤ (cycleGraph 4).limitedBroadcastDomNum k :=
    (cycleGraph 4).one_le_limitedBroadcastDomNum_of_nonempty hk
  have hne1 : (cycleGraph 4).limitedBroadcastDomNum k ≠ 1 := fun h1 ↦ by
    have := ((cycleGraph 4).limitedBroadcastDomNum_eq_one_iff hk).mp h1
    rw [dominationNumber_cycleGraph_four] at this; omega
  omega

/-- Positive witness for `IsLimitedDominatingBroadcast` on any nontrivial graph (`1 ≤ k`). -/
theorem exists_isLimitedDominatingBroadcast_nontrivial {V : Type*} [Nontrivial V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : V → ℕ, (∃ v, 0 < f v) ∧ G.IsLimitedDominatingBroadcast k f :=
  let ⟨v₀, _, _⟩ := exists_pair_ne V
  ⟨fun _ ↦ 1, ⟨v₀, Nat.zero_lt_one⟩, G.isLimitedDominatingBroadcast_const_one hk⟩

/-- Negative witness for `IsLimitedDominatingBroadcast` on any nontrivial graph. -/
theorem exists_not_isLimitedDominatingBroadcast_nontrivial {V : Type*} [Nontrivial V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, IsLimitedBroadcast k f ∧ ¬ G.IsLimitedDominatingBroadcast k f :=
  ⟨fun _ ↦ 0, isLimitedBroadcast_zero_fn k, fun h ↦
    not_isEmpty_of_nonempty V ((isDominatingBroadcast_zero_iff G).mp h.2)⟩

end Benchmarks

end SimpleGraph
