module

public import PaperLib.Optimization.Combinatorial.MinCostAssignment
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive Minimum-Cost Assignment Solver and Step-Count Complexity

Constructive `O(K^2 n log n)` successive shortest augmenting path solver (`solveFin` and `solve`)
for the minimum-cost `π`-assignment problem over any linearly ordered abelian group:

1. **Lazy-deletion leftist heap grid**: maintains per-pair heaps `heaps k l` of outgoing relocation
   costs `(c i l - c i k, i)`, charging lazy deletions against an amortized heap-size potential.
2. **Dense `O(K^2)` Dijkstra search and simple augmentation**: computes shortest reduced-cost paths
   from surplus clusters `{s | π s < counts s}` to deficit clusters `{t | counts t < π t}`, updates
   potentials `w k + dist k`, traces a simple augmenting path of length `< K`, and reduces cluster
   excess by `1` per round.
3. **Global optimality and complexity (`solveFin_spec`, `solve_spec`)**: certifies `π`-optimality,
   reduced-cost potentials, and total execution step count at most
   `32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1)`.

## Main declarations

- `Optimization.MinCostAssignment.solveFin`, `Optimization.MinCostAssignment.solveFin_spec`.
- `Optimization.MinCostAssignment.solve`, `Optimization.MinCostAssignment.solve_def`,
  `Optimization.MinCostAssignment.solve_spec`.

## References

* Peng Wang, Huikang Liu, Zirui Zhou, Anthony Man-Cho So, *Optimal Non-Convex Exact Recovery in
  Stochastic Block Model via Projected Power Method*, arXiv:2106.05644 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace Optimization.MinCostAssignment

open scoped BigOperators

private lemma card_filter_update {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (g : ι → κ) (e : ι) (v k : κ) :
    ((Finset.univ.filter fun j ↦ Function.update g e v j = k).card : ℤ) =
      ((Finset.univ.filter fun j ↦ g j = k).card : ℤ) +
        (if v = k then 1 else 0) - (if g e = k then 1 else 0) := by
  have hsum_eq : ∀ j : ι,
      (if Function.update g e v j = k then (1 : ℤ) else 0) =
        (if g j = k then 1 else 0) +
          if j = e then (if v = k then 1 else 0) - (if g e = k then 1 else 0) else 0 := fun j ↦ by
    by_cases hj : j = e <;> simp [hj]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hsum_eq j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; abel


/-! ### Constructive `O(K^2 n log n)` solver (`solveFin` and `solve`) -/

section SolverSection

private def finIdxLoop (N : ℕ) {α : Type*} (f : α → Fin N → α) (init : α) :
    ∀ m : ℕ, m ≤ N → α
  | 0, _ => init
  | m + 1, hm => f (finIdxLoop N f init m (Nat.le_of_succ_le hm)) ⟨m, hm⟩

private lemma finIdxLoop_ind {N : ℕ} {α : Type*} (f : α → Fin N → α) (init : α)
    (P : ℕ → α → Prop) (h0 : P 0 init)
    (hstep : ∀ (m : ℕ) (hm : m < N) (a : α), P m a → P (m + 1) (f a ⟨m, hm⟩)) :
    ∀ m (hm : m ≤ N), P m (finIdxLoop N f init m hm)
  | 0, _ => h0
  | m + 1, hm => hstep m hm _ (finIdxLoop_ind f init P h0 hstep m (Nat.le_of_succ_le hm))

private lemma sum_card_fiber {n K : ℕ} (f : Fin n → Fin K) {cnt : Fin K → ℕ}
    (h : ∀ k, cnt k = (Finset.univ.filter fun i ↦ f i = k).card) : ∑ k, cnt k = n := by
  rw [Finset.sum_congr rfl fun k _ ↦ h k, ← Finset.card_eq_sum_card_fiberwise
    (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _,
    Finset.card_univ, Fintype.card_fin]

private def excess {K : ℕ} (counts π : Fin K → ℕ) : ℕ := ∑ k, (counts k - π k)

private lemma excess_le_sum {K : ℕ} (counts π : Fin K → ℕ) : excess counts π ≤ ∑ k, counts k :=
  Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _

private lemma exists_lt_and_exists_gt_of_excess_pos {K : ℕ} {counts π : Fin K → ℕ}
    (hsum : ∑ k, counts k = ∑ k, π k) (hex : 0 < excess counts π) :
    (∃ s, π s < counts s) ∧ (∃ t, counts t < π t) := by
  have hs : ∃ s, π s < counts s := by
    by_contra hnone; push Not at hnone
    exact absurd (Finset.sum_eq_zero fun k _ ↦ Nat.sub_eq_zero_of_le (hnone k)) hex.ne'
  refine ⟨hs, ?_⟩; rcases hs with ⟨s, hs⟩; by_contra hnone; push Not at hnone
  have := Finset.sum_lt_sum (s := Finset.univ) (fun k _ ↦ hnone k) ⟨s, Finset.mem_univ s, hs⟩
  omega

private lemma eq_of_excess_eq_zero {K : ℕ} {counts π : Fin K → ℕ}
    (hsum : ∑ k, counts k = ∑ k, π k) (hex : excess counts π = 0) : ∀ k, counts k = π k := by
  have hle : ∀ k, counts k ≤ π k := fun k ↦ Nat.sub_eq_zero_iff_le.mp
    (Finset.sum_eq_zero_iff.mp hex k (Finset.mem_univ k))
  intro k; by_contra hne
  have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ hle j)
    ⟨k, Finset.mem_univ k, Nat.lt_of_le_of_ne (hle k) hne⟩
  omega

private abbrev HeapGrid (n K : ℕ) (G : Type*) := Fin K → Fin K → LeftistHeap (G ×ₗ Fin n)

private def totalHeapSize {n K : ℕ} {G : Type*} (heaps : HeapGrid n K G) : ℕ :=
  ∑ k, ∑ l, (heaps k l).size

private lemma totalHeapSize_update {n K : ℕ} {G : Type*} (heaps : HeapGrid n K G)
    (k l : Fin K) (h' : LeftistHeap (G ×ₗ Fin n)) :
    totalHeapSize (fun k' l' ↦ if k' = k ∧ l' = l then h' else heaps k' l') +
        (heaps k l).size = totalHeapSize heaps + h'.size := by
  have hrow : ∀ k' : Fin K, (∑ l', (if k' = k ∧ l' = l then h' else heaps k' l').size) +
      (if k' = k then (heaps k l).size else 0) =
      (∑ l', (heaps k' l').size) + (if k' = k then h'.size else 0) := fun k' ↦ by
    by_cases hk : k' = k
    · subst hk; simp only [true_and, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.add_sum_erase Finset.univ (fun l' ↦ (heaps k' l').size) (Finset.mem_univ l),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_congr rfl fun l' hl' ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hl')]]
      omega
    · simp [hk]
  simpa only [totalHeapSize, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] using Finset.sum_congr (rfl : (Finset.univ : Finset (Fin K)) = Finset.univ)
      fun k' _ ↦ hrow k'

private def SingleHeapInv {n K : ℕ} {G : Type*} [Sub G] [LinearOrder G]
    (c : Fin n → Fin K → G) (assign : Fin n → Fin K) (active : Fin n → Prop)
    (k l : Fin K) (h : LeftistHeap (G ×ₗ Fin n)) : Prop :=
  h.IsLeftist ∧ h.IsMinHeap ∧
    (∀ x ∈ h.toMultiset, (ofLex x).1 = c (ofLex x).2 l - c (ofLex x).2 k) ∧
    (k ≠ l → ∀ i, active i → assign i = k → toLex (c i l - c i k, i) ∈ h.toMultiset)

private def HeapInv {n K : ℕ} {G : Type*} [Sub G] [LinearOrder G]
    (c : Fin n → Fin K → G) (assign : Fin n → Fin K) (active : Fin n → Prop)
    (heaps : HeapGrid n K G) : Prop :=
  ∀ k l, SingleHeapInv c assign active k l (heaps k l)

private def popStaleFuel {n K : ℕ} {G : Type*} [LinearOrder G]
    (u : Fin K) (assign : Fin n → Fin K) :
    ℕ → LeftistHeap (G ×ₗ Fin n) → Option (G × Fin n) × LeftistHeap (G ×ₗ Fin n) × ℕ
  | 0, h => (none, h, 1)
  | _ + 1, .leaf => (none, .leaf, 1)
  | fuel + 1, .node r s x left right =>
    if assign (ofLex x).2 = u then (some (ofLex x), .node r s x left right, 1)
    else
      let ((_, h'), cost) := LeftistHeap.deleteMinWithCost (.node r s x left right)
      let (res, hF, rCost) := popStaleFuel u assign fuel h'
      (res, hF, cost + rCost)

private def popStale {n K : ℕ} {G : Type*} [LinearOrder G]
    (u : Fin K) (assign : Fin n → Fin K) (h : LeftistHeap (G ×ₗ Fin n)) :
    Option (G × Fin n) × LeftistHeap (G ×ₗ Fin n) × ℕ :=
  popStaleFuel u assign h.size h

private lemma popStaleFuel_spec {n K B : ℕ} {G : Type*} [Sub G] [LinearOrder G]
    {c : Fin n → Fin K → G} (u l : Fin K) (assign : Fin n → Fin K) :
    ∀ (fuel : ℕ) (h : LeftistHeap (G ×ₗ Fin n)),
      h.size ≤ fuel → SingleHeapInv c assign (fun _ ↦ True) u l h → h.size ≤ B →
      let r := popStaleFuel u assign fuel h
      SingleHeapInv c assign (fun _ ↦ True) u l r.2.1 ∧ r.2.1.size ≤ h.size ∧
        r.2.2 + (2 * Nat.log 2 (B + 1) + 2) * r.2.1.size ≤
          1 + (2 * Nat.log 2 (B + 1) + 2) * h.size ∧
        ((u ≠ l ∧ ∃ i, assign i = u) →
          ∃ val i, r.1 = some (val, i) ∧ assign i = u ∧ val = c i l - c i u ∧
            ∀ j, assign j = u → val ≤ c j l - c j u) ∧
        (∀ val i, r.1 = some (val, i) → assign i = u ∧ val = c i l - c i u)
  | 0, .leaf, _, hinv, _ => ⟨hinv, le_rfl, by simp [popStaleFuel],
      fun ⟨hne, i, hi⟩ ↦ by simpa using hinv.2.2.2 hne i trivial hi, fun _ _ e ↦ nomatch e⟩
  | 0, .node _ _ _ _ _, hle, hinv, _ => by have := hinv.1; simp at this hle; omega
  | _ + 1, .leaf, _, hinv, _ => ⟨hinv, le_rfl, by simp [popStaleFuel],
      fun ⟨hne, i, hi⟩ ↦ by simpa using hinv.2.2.2 hne i trivial hi, fun _ _ e ↦ nomatch e⟩
  | fuel + 1, .node r s x left right, hle, hinv, hsz => by
    dsimp only [popStaleFuel]; by_cases hact : assign (ofLex x).2 = u
    · simp only [hact, ↓reduceIte]
      refine ⟨hinv, le_rfl, by simp, fun ⟨hne, _⟩ ↦ ⟨(ofLex x).1, (ofLex x).2, rfl, hact,
        hinv.2.2.1 x (by simp), fun j hj ↦ Prod.Lex.monotone_fst x _
          (hinv.2.1.head_le_of_mem le_rfl (hinv.2.2.2 hne j trivial hj))⟩, fun val i h ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨hact, hinv.2.2.1 x (by simp)⟩
    · simp only [hact, ↓reduceIte]
      set del := LeftistHeap.deleteMinWithCost (.node r s x left right)
      have hdel_sz : del.1.2.size + 1 = s :=
        LeftistHeap.size_deleteMinWithCost_node r s x left right hinv.1
      have hdel_ms : x ::ₘ del.1.2.toMultiset = (LeftistHeap.node r s x left right).toMultiset :=
        LeftistHeap.toMultiset_deleteMinWithCost_node r s x left right
      have hinv' : SingleHeapInv c assign (fun _ ↦ True) u l del.1.2 := by
        refine ⟨hinv.1.deleteMinWithCost, hinv.2.1.deleteMinWithCost,
          fun y hy ↦ hinv.2.2.1 y (hdel_ms ▸ Multiset.mem_cons_of_mem hy), fun hne i _ hi ↦ ?_⟩
        have hm := hinv.2.2.2 hne i trivial hi; rw [← hdel_ms, Multiset.mem_cons] at hm
        exact hm.resolve_left fun heq ↦ hact (by rw [← heq]; exact hi)
      have hsB : s ≤ B := by simpa using hsz
      have hdelB : del.1.2.size ≤ B := by dsimp only [del] at hdel_sz ⊢; omega
      have ih := popStaleFuel_spec u l assign fuel del.1.2 (by simp at hle; omega) hinv' hdelB
      have hcost : del.2 ≤ 2 * Nat.log 2 (B + 1) + 2 := (LeftistHeap.deleteMinWithCost_cost_le
        hinv.1).trans (by have := Nat.log_mono_right (b := 2) (Nat.add_le_add_right hsz 1); omega)
      refine ⟨ih.1, ih.2.1.trans (by simp only [LeftistHeap.size_node]; omega), ?_, ih.2.2.2⟩
      have hih := ih.2.2.1
      subst del
      calc (LeftistHeap.node r s x left right).deleteMinWithCost.2 +
            (popStaleFuel u assign fuel
              (LeftistHeap.node r s x left right).deleteMinWithCost.1.2).2.2 +
            (2 * Nat.log 2 (B + 1) + 2) *
              (popStaleFuel u assign fuel
                (LeftistHeap.node r s x left right).deleteMinWithCost.1.2).2.1.size
          = (LeftistHeap.node r s x left right).deleteMinWithCost.2 +
              ((popStaleFuel u assign fuel
                (LeftistHeap.node r s x left right).deleteMinWithCost.1.2).2.2 +
                (2 * Nat.log 2 (B + 1) + 2) *
                  (popStaleFuel u assign fuel
                    (LeftistHeap.node r s x left right).deleteMinWithCost.1.2).2.1.size) :=
            Nat.add_assoc _ _ _
        _ ≤ (2 * Nat.log 2 (B + 1) + 2) +
              (1 + (2 * Nat.log 2 (B + 1) + 2) *
                (LeftistHeap.node r s x left right).deleteMinWithCost.1.2.size) :=
            Nat.add_le_add hcost hih
        _ = 1 + (2 * Nat.log 2 (B + 1) + 2) *
              ((LeftistHeap.node r s x left right).deleteMinWithCost.1.2.size + 1) := by ring
        _ = 1 + (2 * Nat.log 2 (B + 1) + 2) * (LeftistHeap.node r s x left right).size := by
            simp only [LeftistHeap.size_node, hdel_sz]

private lemma popStale_spec {n K B : ℕ} {G : Type*} [Sub G] [LinearOrder G]
    {c : Fin n → Fin K → G} (u l : Fin K) (assign : Fin n → Fin K)
    {h : LeftistHeap (G ×ₗ Fin n)} (hinv : SingleHeapInv c assign (fun _ ↦ True) u l h)
    (hsz : h.size ≤ B) :
    let r := popStale u assign h
    SingleHeapInv c assign (fun _ ↦ True) u l r.2.1 ∧ r.2.1.size ≤ h.size ∧
      r.2.2 + (2 * Nat.log 2 (B + 1) + 2) * r.2.1.size ≤
        1 + (2 * Nat.log 2 (B + 1) + 2) * h.size ∧
      ((u ≠ l ∧ ∃ i, assign i = u) →
        ∃ val i, r.1 = some (val, i) ∧ assign i = u ∧ val = c i l - c i u ∧
          ∀ j, assign j = u → val ≤ c j l - c j u) ∧
      (∀ val i, r.1 = some (val, i) → assign i = u ∧ val = c i l - c i u) :=
  popStaleFuel_spec u l assign h.size h le_rfl hinv hsz

private def argminCluster {n K : ℕ} {G : Type*} [LinearOrder G]
    (hK : 0 < K) (c : Fin n → Fin K → G) (i : Fin n) : Fin K :=
  finIdxLoop K (fun best k ↦ if c i k < c i best then k else best) ⟨0, hK⟩ K le_rfl

private lemma argminCluster_le {n K : ℕ} {G : Type*} [LinearOrder G]
    (hK : 0 < K) (c : Fin n → Fin K → G) (i : Fin n) (l : Fin K) :
    c i (argminCluster hK c i) ≤ c i l :=
  finIdxLoop_ind (N := K) (fun best k ↦ if c i k < c i best then k else best)
    ⟨0, hK⟩ (fun m best ↦ ∀ j : Fin K, j.val < m → c i best ≤ c i j) (fun _ hj ↦ by omega)
    (fun m hm best ih j hj ↦ by
      split_ifs with hlt <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltm | heqm
      · exact hlt.le.trans (ih j hltm)
      · rw [show j = ⟨m, hm⟩ from Fin.ext heqm]
      · exact ih j hltm
      · rw [show j = ⟨m, hm⟩ from Fin.ext heqm]; exact le_of_not_gt hlt) K le_rfl l l.isLt

private def insertAllTargets {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (i : Fin n) (k : Fin K) (heaps : HeapGrid n K G) :
    HeapGrid n K G × ℕ :=
  finIdxLoop K (fun (st : HeapGrid n K G × ℕ) l ↦
    if l = k then st
    else
      let res := LeftistHeap.insertWithCost (toLex (c i l - c i k, i)) (st.1 k l)
      (fun k' l' ↦ if k' = k ∧ l' = l then res.1 else st.1 k' l', st.2 + res.2))
    (heaps, 0) K le_rfl

private lemma insertAllTargets_spec {n K B : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (i : Fin n) (k : Fin K) {heaps : HeapGrid n K G}
    (hl : ∀ k' l', (heaps k' l').IsLeftist) (hsz : ∀ k' l', (heaps k' l').size ≤ B) :
    let res := insertAllTargets c i k heaps
    (∀ k' l', res.1 k' l' =
      if k' = k ∧ l' ≠ k then
        (LeftistHeap.insertWithCost (toLex (c i l' - c i k, i)) (heaps k' l')).1
      else heaps k' l') ∧
    (∀ k' l', (res.1 k' l').size ≤ (heaps k' l').size + if k' = k then 1 else 0) ∧
    totalHeapSize res.1 ≤ totalHeapSize heaps + K ∧
    res.2 ≤ K * (2 * Nat.log 2 (B + 1) + 2) := by
  let L := 2 * Nat.log 2 (B + 1) + 2
  have hloop := finIdxLoop_ind (N := K) (fun (st : HeapGrid n K G × ℕ) l ↦
    if l = k then st
    else
      let r := LeftistHeap.insertWithCost (toLex (c i l - c i k, i)) (st.1 k l)
      (fun k' l' ↦ if k' = k ∧ l' = l then r.1 else st.1 k' l', st.2 + r.2))
    (heaps, 0)
    (fun m st ↦ (∀ k' l', st.1 k' l' = if k' = k ∧ l' ≠ k ∧ l'.val < m then
        (LeftistHeap.insertWithCost (toLex (c i l' - c i k, i)) (heaps k' l')).1
      else heaps k' l') ∧ st.2 ≤ m * L) ⟨fun _ _ ↦ by simp, by simp⟩
    (fun m hm (hs, cost) ih ↦ by
      dsimp only at ih ⊢; let l : Fin K := ⟨m, hm⟩
      have hiff : ∀ k' l' : Fin K, ¬(k' = k ∧ l' = l) → l' ≠ k →
          ((k' = k ∧ l'.val < m + 1) ↔ (k' = k ∧ l'.val < m)) := fun k' l' hne _ ↦
        ⟨fun ⟨h1, h3⟩ ↦ ⟨h1, by have : l'.val ≠ m := fun e ↦ hne ⟨h1, Fin.ext e⟩; omega⟩,
          fun ⟨h1, h3⟩ ↦ ⟨h1, by omega⟩⟩
      split_ifs with hlk
      · refine ⟨fun k' l' ↦ (ih.1 k' l').trans ?_, ih.2.trans (Nat.mul_le_mul_right L (by omega))⟩
        by_cases h1 : k' = k ∧ l' ≠ k
        · have hne : ¬(k' = k ∧ l' = l) := fun ⟨_, h⟩ ↦ h1.2 (h.trans hlk)
          have hlt_iff : l'.val < m + 1 ↔ l'.val < m :=
            ⟨fun h ↦ ((hiff k' l' hne h1.2).mp ⟨h1.1, h⟩).2, fun h ↦ by omega⟩
          by_cases hm' : l'.val < m
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2, hm'⟩ h,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2, hlt_iff.mpr hm'⟩ h]
          · rw [ite_eq_right_iff.mpr (by tauto), ite_eq_right_iff.mpr (by tauto)]
        · rw [ite_eq_right_iff.mpr (by tauto), ite_eq_right_iff.mpr (by tauto)]
      · have hkl_eq : hs k l = heaps k l := by rw [ih.1 k l]; simp [l]
        have hcost_le :
            (LeftistHeap.insertWithCost (toLex (c i l - c i k, i)) (hs k l)).2 ≤ L := by
          rw [hkl_eq]
          have hc := LeftistHeap.insertWithCost_cost_le (toLex (c i l - c i k, i)) (hl k l)
          have := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (hsz k l) 1)
          exact hc.trans (by omega)
        refine ⟨fun k' l' ↦ ?_, ?_⟩
        · by_cases heq : k' = k ∧ l' = l
          · rcases heq with ⟨rfl, rfl⟩; simp [hkl_eq, hlk, l]
          · dsimp only [l] at heq; simp only [heq, ↓reduceIte, ih.1 k' l']
            by_cases h1 : l' ≠ k
            · have := hiff k' l' heq h1; simp [h1, this]
            · simp [h1]
        · have : (m + 1) * L = m * L + L := by ring
          have := ih.2; dsimp only [l] at hcost_le ⊢; omega) K le_rfl
  have heq : ∀ k' l', (insertAllTargets c i k heaps).1 k' l' =
      if k' = k ∧ l' ≠ k then
        (LeftistHeap.insertWithCost (toLex (c i l' - c i k, i)) (heaps k' l')).1
      else heaps k' l' := fun k' l' ↦ by
    dsimp only [insertAllTargets]; simpa [l'.isLt] using hloop.1 k' l'
  have hpt : ∀ k' l', ((insertAllTargets c i k heaps).1 k' l').size ≤
      (heaps k' l').size + if k' = k then 1 else 0 := fun k' l' ↦ by
    rw [heq k' l']
    by_cases h1 : k' = k ∧ l' ≠ k
    · rcases h1 with ⟨rfl, hne⟩
      simp only [hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [LeftistHeap.size_insertWithCost _ (hl k' l')]
    · simp only [h1, ↓reduceIte]; split_ifs <;> omega
  refine ⟨heq, hpt, (Finset.sum_le_sum fun k' _ ↦ Finset.sum_le_sum fun l' _ ↦
    hpt k' l').trans_eq (by simp [totalHeapSize, Finset.sum_add_distrib]), hloop.2⟩

private def initSolver {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (hK : 0 < K) (c : Fin n → Fin K → G) :
    (Fin n → Fin K) × (Fin K → ℕ) × (Fin K → G) × HeapGrid n K G × ℕ :=
  let assign : Fin n → Fin K := argminCluster hK c
  let res := finIdxLoop n (fun (st : (Fin K → ℕ) × HeapGrid n K G × ℕ) i ↦
    let k := assign i
    let counts' : Fin K → ℕ := fun k' ↦ if k' = k then st.1 k' + 1 else st.1 k'
    let ins := insertAllTargets c i k st.2.1
    (counts', ins.1, st.2.2 + K + ins.2)) ((fun _ ↦ 0), (fun _ _ ↦ .leaf), 0) n le_rfl
  (assign, res.1, (fun _ ↦ 0), res.2.1, res.2.2)

private def LoopInv {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (π : Fin K → ℕ)
    (assign : Fin n → Fin K) (counts : Fin K → ℕ) (w : Fin K → G) (heaps : HeapGrid n K G)
    (steps : ℕ) : Prop :=
  (∀ k, counts k = (Finset.univ.filter fun i ↦ assign i = k).card) ∧
  (∀ i l, c i (assign i) - c i l ≤ w (assign i) - w l) ∧
  HeapInv c assign (fun _ ↦ True) heaps ∧
  (∀ k l, (heaps k l).size ≤ 2 * n - excess counts π) ∧
  steps + (2 * Nat.log 2 (2 * n + 1) + 2) * totalHeapSize heaps ≤
    n * K + 2 * n * K * (2 * Nat.log 2 (2 * n + 1) + 2) +
      (n - excess counts π) * (8 * K ^ 2 + 2 * K ^ 2 * (2 * Nat.log 2 (2 * n + 1) + 2))

private lemma initSolver_spec {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (hK : 0 < K) (c : Fin n → Fin K → G) (π : Fin K → ℕ) :
    let res := initSolver hK c
    LoopInv c π res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2 := by
  let assign := argminCluster hK c
  let L := 2 * Nat.log 2 (2 * n + 1) + 2
  have hloop := finIdxLoop_ind (N := n) (fun (st : (Fin K → ℕ) × HeapGrid n K G × ℕ) i ↦
    let k := assign i
    let counts' : Fin K → ℕ := fun k' ↦ if k' = k then st.1 k' + 1 else st.1 k'
    let ins := insertAllTargets c i k st.2.1
    (counts', ins.1, st.2.2 + K + ins.2)) ((fun _ ↦ 0), (fun _ _ ↦ .leaf), 0)
    (fun m st ↦
      (∀ k, st.1 k = (Finset.univ.filter fun i : Fin n ↦ i.val < m ∧ assign i = k).card) ∧
      HeapInv c assign (fun i ↦ i.val < m) st.2.1 ∧ (∀ k l, (st.2.1 k l).size ≤ m) ∧
      st.2.2 + L * totalHeapSize st.2.1 ≤ m * K + 2 * m * K * L)
    ⟨fun _ ↦ by simp, fun _ _ ↦ ⟨by simp, by simp, by simp, fun _ _ h _ ↦ by omega⟩,
      fun _ _ ↦ by simp, by simp [totalHeapSize]⟩
    (fun m hm (cnt, hps, stp) ih ↦ by
      dsimp only at ih ⊢; let i : Fin n := ⟨m, hm⟩; let k := assign i
      obtain ⟨heq, hpt, hths, hcost⟩ := insertAllTargets_spec (B := 2 * n) c i k
        (fun k' l' ↦ (ih.2.1 k' l').1) (fun k' l' ↦ (ih.2.2.1 k' l').trans (by omega))
      refine ⟨fun k' ↦ ?_, fun k' l' ↦ ?_, fun k' l' ↦ ?_, ?_⟩
      · have hstep : ∀ j : Fin n, (if j.val < m + 1 ∧ assign j = k' then 1 else 0) =
            (if j.val < m ∧ assign j = k' then 1 else 0) +
              if j = i then (if k' = k then 1 else 0) else 0 := fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp [i, k, eq_comm]
          · have : j.val ≠ m := fun h ↦ hj (Fin.ext h)
            simp [hj, Nat.lt_succ_iff, le_iff_lt_or_eq, this]
        rw [ih.1 k']
        simp only [Finset.card_filter, hstep, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        split_ifs with hkk <;> simp [hkk]
      · rw [heq k' l']; have hcur := ih.2.1 k' l'; split_ifs with hkl
        · rcases hkl with ⟨rfl, hne⟩
          refine ⟨hcur.1.insertWithCost _, hcur.2.1.insertWithCost _, fun x hx ↦ ?_,
            fun _ j hj ha ↦ ?_⟩
          · rw [LeftistHeap.toMultiset_insertWithCost, Multiset.mem_cons] at hx
            exact hx.elim (fun h ↦ h ▸ rfl) (hcur.2.2.1 x)
          · rw [LeftistHeap.toMultiset_insertWithCost, Multiset.mem_cons]
            exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
              (fun h ↦ Or.inr (hcur.2.2.2 hne.symm j h ha))
              fun heqm ↦ Or.inl (by rw [show j = i from Fin.ext heqm])
        · refine ⟨hcur.1, hcur.2.1, hcur.2.2.1, fun hne j hj ha ↦ ?_⟩
          exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hcur.2.2.2 hne j · ha) fun heqm ↦ by
            have hji : j = i := Fin.ext heqm
            exact False.elim
              (hkl ⟨by rw [← ha, hji], fun h ↦ hne (by rw [← ha, hji]; exact h.symm)⟩)
      · exact (hpt k' l').trans (by have := ih.2.2.1 k' l'; split_ifs <;> omega)
      · have hmul : L * totalHeapSize (insertAllTargets c i k hps).1 ≤
            L * totalHeapSize hps + K * L :=
          (Nat.mul_le_mul_left L hths).trans (by rw [Nat.mul_add, mul_comm L K])
        have : (m + 1) * K = m * K + K := by ring
        have : 2 * (m + 1) * K * L = 2 * m * K * L + K * L + K * L := by ring
        have hcost' : (insertAllTargets c i k hps).2 ≤ K * L := hcost
        have hih := ih.2.2.2; dsimp only [i, k] at hmul hcost'; omega) n le_rfl
  have hcnt : ∀ k, (initSolver hK c).2.1 k =
      (Finset.univ.filter fun i ↦ (initSolver hK c).1 i = k).card := fun k ↦ by
    simpa [initSolver, assign] using hloop.1 k
  have hex_le : excess (initSolver hK c).2.1 π ≤ n :=
    (excess_le_sum _ π).trans_eq (sum_card_fiber _ hcnt)
  refine ⟨hcnt,
    fun i l ↦ by simpa [initSolver, assign, sub_nonpos] using argminCluster_le hK c i l,
    fun k l ↦ by simpa [initSolver, assign] using hloop.2.1 k l,
    fun k l ↦ by
      have : ((initSolver hK c).2.2.2.1 k l).size ≤ n := by
        simpa [initSolver, assign] using hloop.2.2.1 k l
      omega,
    by simpa [initSolver, assign, L] using hloop.2.2.2.trans (Nat.le_add_right _ _)⟩

private structure DijkstraState (n K : ℕ) (G : Type*) where
  visited : Fin K → Bool
  dist : Fin K → WithTop G
  parent : Fin K → Option (Fin K × Fin n)
  heaps : HeapGrid n K G
  steps : ℕ

private def pickMinUnvisited {K : ℕ} {G : Type*} [LinearOrder G]
    (visited : Fin K → Bool) (dist : Fin K → WithTop G) : Option (Fin K) × ℕ :=
  (finIdxLoop K (fun best k ↦ if visited k then best else match best with
    | none => some k | some b => if dist k < dist b then some k else some b) none K le_rfl, K)

private lemma pickMinUnvisited_spec {K : ℕ} {G : Type*} [LinearOrder G]
    (visited : Fin K → Bool) (dist : Fin K → WithTop G) (hex : ∃ x, visited x = false) :
    ∃ u, (pickMinUnvisited visited dist).1 = some u ∧ visited u = false ∧
      ∀ v, visited v = false → dist u ≤ dist v := by
  have hloop := finIdxLoop_ind (N := K) (fun best k ↦ if visited k then best else match best with
      | none => some k | some b => if dist k < dist b then some k else some b) none
    (fun m best ↦ (best = none → ∀ j : Fin K, j.val < m → visited j = true) ∧
      (∀ u, best = some u → visited u = false ∧
        ∀ j : Fin K, j.val < m → visited j = false → dist u ≤ dist j))
    ⟨fun _ _ hj ↦ by omega, (fun _ h ↦ nomatch h)⟩
    (fun m hm best ih ↦ by
      let k : Fin K := ⟨m, hm⟩; split_ifs with hvis
      · refine ⟨fun h j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (ih.1 h j)
          (fun e ↦ by rw [show j = k from Fin.ext e]; exact hvis),
          fun u hu ↦ ⟨(ih.2 u hu).1, fun j hj hv ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
            ((ih.2 u hu).2 j · hv)
            fun e ↦ by rw [show j = k from Fin.ext e, hvis] at hv; cases hv⟩⟩
      · have hvisf : visited k = false := Bool.eq_false_iff.mpr hvis
        cases best with
        | none =>
          refine ⟨(fun h ↦ nomatch h), fun u hu ↦ ?_⟩; obtain rfl : k = u := Option.some.inj hu
          exact ⟨hvisf, fun j hj hv ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
            (fun hlt ↦ absurd (ih.1 rfl j hlt) (by simp [hv]))
            fun e ↦ by rw [show j = k from Fin.ext e]⟩
        | some b =>
          dsimp only; have ihb := ih.2 b rfl; split_ifs with hlt
          · refine ⟨(fun h ↦ nomatch h), fun u hu ↦ ?_⟩; obtain rfl : k = u := Option.some.inj hu
            exact ⟨hvisf, fun j hj hv ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
              (fun h ↦ hlt.le.trans (ihb.2 j h hv))
              fun e ↦ by rw [show j = k from Fin.ext e]⟩
          · refine ⟨(fun h ↦ nomatch h), fun u hu ↦ ?_⟩; obtain rfl : b = u := Option.some.inj hu
            exact ⟨ihb.1, fun j hj hv ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
              (ihb.2 j · hv)
              fun e ↦ by rw [show j = k from Fin.ext e]; exact le_of_not_gt hlt⟩) K le_rfl
  cases hres : (pickMinUnvisited visited dist).1 with
  | none => rcases hex with ⟨x, hx⟩; have := hloop.1 hres x x.isLt; simp [hx] at this
  | some u => obtain ⟨hu1, hu2⟩ := hloop.2 u hres; exact ⟨u, rfl, hu1, fun v hv ↦ hu2 v v.isLt hv⟩

private def dijkstraRelaxEdge {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (assign : Fin n → Fin K) (w : Fin K → G) (u : Fin K)
    (cur : DijkstraState n K G) (v : Fin K) : DijkstraState n K G :=
  if cur.visited v then { cur with steps := cur.steps + 1 }
  else
    let pr := popStale u assign (cur.heaps u v)
    let heaps' : HeapGrid n K G := fun a b ↦ if a = u ∧ b = v then pr.2.1 else cur.heaps a b
    match pr.1 with
    | none => { cur with heaps := heaps', steps := cur.steps + pr.2.2 + 1 }
    | some (val, i) =>
      let cand : WithTop G := cur.dist u + ((val + w u - w v : G) : WithTop G)
      if cand < cur.dist v then
        ⟨cur.visited, fun x ↦ if x = v then cand else cur.dist x,
          fun x ↦ if x = v then some (u, i) else cur.parent x,
          heaps', cur.steps + pr.2.2 + 1⟩
      else { cur with heaps := heaps', steps := cur.steps + pr.2.2 + 1 }

private def dijkstraStep {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (assign : Fin n → Fin K) (w : Fin K → G) (st : DijkstraState n K G) : DijkstraState n K G :=
  let pick := pickMinUnvisited st.visited st.dist
  let st' : DijkstraState n K G := { st with steps := st.steps + pick.2 }
  match pick.1 with
  | none => st'
  | some u =>
    finIdxLoop K (dijkstraRelaxEdge assign w u)
      { st' with visited := (fun x ↦ if x = u then true else st'.visited x) } K le_rfl

private def runDijkstra {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (assign : Fin n → Fin K) (counts π : Fin K → ℕ) (w : Fin K → G)
    (heaps : HeapGrid n K G) (steps : ℕ) : DijkstraState n K G :=
  finIdxLoop K (fun st _ ↦ dijkstraStep assign w st)
    { visited := fun _ ↦ false, dist := fun k ↦ if π k < counts k then 0 else ⊤,
      parent := fun _ ↦ none, heaps := heaps, steps := steps } K le_rfl

private def DijkstraInv {n K B : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (assign : Fin n → Fin K) (counts π : Fin K → ℕ) (w : Fin K → G)
    (steps0 initHeapSz : ℕ) (maxSz : Fin K → Fin K → ℕ) (m : ℕ)
    (st : DijkstraState n K G) : Prop :=
  (Finset.univ.filter fun k ↦ st.visited k = true).card = m ∧ (∀ v, 0 ≤ st.dist v) ∧
  (∀ s, π s < counts s → st.dist s = 0) ∧ (∀ u, st.visited u = true → st.dist u ≠ ⊤) ∧
  (∀ u v, st.visited u = true → st.visited v = false → st.dist u ≤ st.dist v) ∧
  (∀ u, st.visited u = true → ∀ i, assign i = u →
    ∀ v, st.dist v ≤ st.dist u + ((c i v - c i u + w u - w v : G) : WithTop G)) ∧
  (∀ v u i, st.parent v = some (u, i) → st.visited u = true ∧ u ≠ v ∧ assign i = u ∧
    st.dist v = st.dist u + ((c i v - c i u + w u - w v : G) : WithTop G)) ∧
  (∀ v, st.dist v ≠ ⊤ → st.parent v = none → π v < counts v ∧ st.dist v = 0) ∧
  (∃ stepTime : Fin K → ℕ, (∀ v, st.visited v = true → stepTime v < m) ∧
    (∀ v u i, st.parent v = some (u, i) → st.visited v = false ∨ stepTime u < stepTime v)) ∧
  HeapInv c assign (fun _ ↦ True) st.heaps ∧ (∀ k l, (st.heaps k l).size ≤ maxSz k l) ∧
  st.steps + (2 * Nat.log 2 (B + 1) + 2) * totalHeapSize st.heaps ≤
    steps0 + m * (3 * K) + (2 * Nat.log 2 (B + 1) + 2) * initHeapSz

private lemma dijkstraStep_preserves {n K B : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {c : Fin n → Fin K → G} {assign : Fin n → Fin K}
    {counts π : Fin K → ℕ} {w : Fin K → G} {steps0 initHeapSz : ℕ}
    {maxSz : Fin K → Fin K → ℕ} (hmaxB : ∀ k l, maxSz k l ≤ B) {m : ℕ} (hm : m < K)
    (hcnt : ∀ k, counts k = (Finset.univ.filter fun i ↦ assign i = k).card)
    (hpot : ∀ i l, c i (assign i) - c i l ≤ w (assign i) - w l)
    (hex : ∃ s, π s < counts s) {st : DijkstraState n K G}
    (hinv : DijkstraInv (B := B) c assign counts π w steps0 initHeapSz maxSz m st) :
    DijkstraInv (B := B) c assign counts π w steps0 initHeapSz maxSz (m + 1)
      (dijkstraStep assign w st) := by
  let L := 2 * Nat.log 2 (B + 1) + 2
  rcases hinv with ⟨hcard, hnonneg, hsrc0, hfinv, hmono, hrel, hpar, htop_none,
    ⟨stepTime, hst_lt, hst_ord⟩, hheap, hmax, hcost⟩
  have hex_unvis : ∃ x, st.visited x = false := by
    by_contra hall; push Not at hall
    have : (Finset.univ.filter fun k : Fin K ↦ st.visited k = true).card = K := by
      simp [fun x ↦ Bool.eq_true_of_not_eq_false (hall x)]
    omega
  obtain ⟨u, hpick, hu_unvis, hu_min⟩ := pickMinUnvisited_spec st.visited st.dist hex_unvis
  let st' : DijkstraState n K G :=
    { st with steps := st.steps + (pickMinUnvisited st.visited st.dist).2 }
  let vis' : Fin K → Bool := fun x ↦ if x = u then true else st.visited x
  let st0 : DijkstraState n K G := { st' with visited := vis' }
  rw [show dijkstraStep assign w st = finIdxLoop K (dijkstraRelaxEdge assign w u) st0 K le_rfl by
    simp [dijkstraStep, hpick, st', st0, vis']]
  have hu_fin : st.dist u ≠ ⊤ := by
    rcases hex with ⟨s, hs⟩; by_cases hsv : st.visited s = false
    · have hle := hsrc0 s hs ▸ hu_min s hsv
      exact fun htop ↦ absurd (htop ▸ hle) (not_le_of_gt (WithTop.coe_lt_top 0))
    · have hpos : 0 < counts s := by omega
      rw [hcnt s, Finset.card_pos] at hpos; rcases hpos with ⟨i, hi⟩
      have hle := hrel s (Bool.eq_true_of_not_eq_false hsv) i (Finset.mem_filter.mp hi).2 u
      rw [hsrc0 s hs, zero_add] at hle
      exact fun htop ↦ absurd (htop ▸ hle) (not_le_of_gt (WithTop.coe_lt_top _))
  have hcard' : (Finset.univ.filter fun k ↦ vis' k = true).card = m + 1 := by
    have hsub : (Finset.univ.filter fun k ↦ vis' k = true) =
        insert u (Finset.univ.filter fun k ↦ st.visited k = true) := by
      ext k; simp only [vis', Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hku <;> simp [hku]
    rw [hsub, Finset.card_insert_of_notMem, hcard]; simp [hu_unvis]
  have hred_nonneg : ∀ a i b, assign i = a → (0 : G) ≤ c i b - c i a + w a - w b :=
    fun a i b hai ↦ (sub_nonneg.mpr (hai ▸ hpot i b)).trans_eq (by abel)
  have hinner := finIdxLoop_ind (N := K) (dijkstraRelaxEdge assign w u) st0
    (fun r cur ↦ cur.visited = vis' ∧
      (∀ x, vis' x = true → cur.dist x = st.dist x ∧ cur.parent x = st.parent x) ∧
      (∀ x, cur.dist x ≤ st.dist x ∧ 0 ≤ cur.dist x) ∧
      (∀ x, vis' x = false → st.dist u ≤ cur.dist x) ∧
      (∀ x : Fin K, x.val < r → vis' x = false → ∀ j, assign j = u →
        cur.dist x ≤ cur.dist u + ((c j x - c j u + w u - w x : G) : WithTop G)) ∧
      (∀ x a i, cur.parent x = some (a, i) →
        (cur.parent x = st.parent x ∧ cur.dist x = st.dist x) ∨
        (a = u ∧ vis' x = false ∧ assign i = u ∧ u ≠ x ∧
          cur.dist x = cur.dist u + ((c i x - c i u + w u - w x : G) : WithTop G))) ∧
      (∀ x, cur.parent x = none → cur.dist x = st.dist x ∧ st.parent x = none) ∧
      HeapInv c assign (fun _ ↦ True) cur.heaps ∧
      (∀ k l, (cur.heaps k l).size ≤ (st.heaps k l).size) ∧
      cur.steps + L * totalHeapSize cur.heaps ≤ st'.steps + 2 * r + L * totalHeapSize st.heaps)
    ⟨rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun x ↦ ⟨le_rfl, hnonneg x⟩,
      fun x hx ↦ hu_min x (by
        have hxu : x ≠ u := fun h ↦ by simp [vis', h] at hx
        simpa [vis', hxu] using hx),
      fun _ h _ ↦ by omega, fun _ _ _ _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ hp ↦ ⟨rfl, hp⟩,
      hheap, fun _ _ ↦ le_rfl, by dsimp only [st0, st']; exact le_rfl⟩
    (fun r hr cur ih ↦ by
      rcases ih with ⟨ivis, ivis_eq, idist_le, ihu_le, irel, ipar, inone, iheap, imax, icost⟩
      set v : Fin K := ⟨r, hr⟩; dsimp only [dijkstraRelaxEdge]; rw [ivis]
      by_cases hvv : vis' v = true
      · simp only [hvv, ↓reduceIte]
        refine ⟨trivial, ivis_eq, idist_le, ihu_le, fun x hx hxv j hj ↦
          (Nat.lt_succ_iff_lt_or_eq.mp hx).elim (irel x · hxv j hj)
            (fun e ↦ False.elim (by rw [show x = v from Fin.ext e, hvv] at hxv; cases hxv)),
          ipar, inone, iheap, imax, by omega⟩
      · have hvv_f : vis' v = false := Bool.eq_false_iff.mpr hvv
        have huv_ne : u ≠ v := fun h ↦ by simp [vis', h] at hvv_f
        rw [hvv_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        set pr := popStale u assign (cur.heaps u v)
        set heaps' : HeapGrid n K G := fun a b ↦ if a = u ∧ b = v then pr.2.1 else cur.heaps a b
        obtain ⟨ih1, ihsz, ihpop, hpop_fn, hpop_uncond⟩ :=
          popStale_spec u v assign (iheap u v) ((imax u v).trans ((hmax u v).trans (hmaxB u v)))
        have hheap' : HeapInv c assign (fun _ ↦ True) heaps' := fun a b ↦ by
          by_cases hab : a = u ∧ b = v
          · rcases hab with ⟨rfl, rfl⟩; simpa [heaps'] using ih1
          · simp [heaps', hab, iheap a b]
        have hmax' : ∀ a b, (heaps' a b).size ≤ (st.heaps a b).size := fun a b ↦ by
          dsimp [heaps']; split_ifs with h
          · exact h.1 ▸ h.2 ▸ ihsz.trans (imax _ _)
          · exact imax a b
        have hcost' : cur.steps + pr.2.2 + 1 + L * totalHeapSize heaps' ≤
            st'.steps + 2 * (r + 1) + L * totalHeapSize st.heaps := by
          have hths := congrArg (L * ·) (totalHeapSize_update cur.heaps u v pr.2.1)
          dsimp only [L] at icost hths ⊢; linarith [ihpop]
        cases hpop : pr.1 with
        | none =>
          refine ⟨rfl, ivis_eq, idist_le, ihu_le, fun x hx hxv j hj ↦ ?_, ipar, inone,
            hheap', hmax', hcost'⟩
          obtain ⟨_, _, hp, _⟩ := hpop_fn ⟨huv_ne, ⟨j, hj⟩⟩; rw [hpop] at hp; cases hp
        | some p =>
          rcases p with ⟨val, i⟩; obtain ⟨hai, hval⟩ := hpop_uncond val i hpop
          have hnn_v : (0 : G) ≤ val + w u - w v := hval ▸ hred_nonneg u i v hai
          let cand : WithTop G := cur.dist u + ((val + w u - w v : G) : WithTop G)
          have hcur_u : cur.dist u = st.dist u := (ivis_eq u (by simp [vis'])).1
          have hprop : ∀ j, assign j = u →
              cand ≤ cur.dist u + ((c j v - c j u + w u - w v : G) : WithTop G) := fun j hj ↦ by
            obtain ⟨_, _, hp, _, _, hmin⟩ := hpop_fn ⟨huv_ne, ⟨j, hj⟩⟩
            rw [hpop] at hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
            exact add_le_add le_rfl (WithTop.coe_le_coe.mpr
              (sub_le_sub_right (add_le_add (hmin j hj) le_rfl) _))
          dsimp only; split_ifs with hlt
          · refine ⟨rfl, fun x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx hxv j hj ↦ ?_,
              fun x a i' hp ↦ ?_, fun x hp ↦ ?_, hheap', hmax', hcost'⟩
            · have hxv : x ≠ v := fun h ↦ by rw [← h, hx] at hvv_f; cases hvv_f
              simpa [hxv] using ivis_eq x hx
            · by_cases hxv : x = v
              · subst hxv; exact ⟨by simpa using hlt.le.trans (idist_le v).1, by
                  simpa using (zero_add (0 : WithTop G)).symm.trans_le
                    (add_le_add (idist_le u).2 (WithTop.coe_le_coe.mpr hnn_v))⟩
              · simpa [hxv] using idist_le x
            · by_cases hxv : x = v
              · rw [hxv]; simp only [↓reduceIte, hcur_u]
                exact (add_zero (st.dist u)).symm.trans_le
                  (add_le_add le_rfl (WithTop.coe_le_coe.mpr hnn_v))
              · simpa [hxv] using ihu_le x hx
            · by_cases hxv_eq : x = v
              · rw [hxv_eq]; simp only [↓reduceIte, huv_ne]
                exact (hprop j hj).trans_eq (by dsimp only [cand])
              · simp only [hxv_eq, huv_ne, ↓reduceIte]
                exact (Nat.lt_succ_iff_lt_or_eq.mp hx).elim (irel x · hxv j hj)
                  fun e ↦ False.elim (hxv_eq (Fin.ext e))
            · by_cases hxv : x = v
              · subst hxv; simp only [↓reduceIte] at hp ⊢
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
                exact Or.inr ⟨rfl, hvv_f, hai, huv_ne, by simp [huv_ne, hval]⟩
              · simp only [hxv, huv_ne, ↓reduceIte] at hp ⊢; exact ipar x a i' hp
            · dsimp only at hp ⊢
              have hxv : x ≠ v := fun h ↦ by simp [h] at hp
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxv] at hp ⊢; exact inone x hp
          · refine ⟨rfl, ivis_eq, idist_le, ihu_le, fun x hx hxv j hj ↦ ?_, ipar, inone,
              hheap', hmax', hcost'⟩
            exact (Nat.lt_succ_iff_lt_or_eq.mp hx).elim (irel x · hxv j hj)
              fun e ↦ by
                rw [show x = v from Fin.ext e]
                exact (le_of_not_gt hlt).trans (hprop j hj)) K le_rfl
  rcases hinner with ⟨evis, evis_eq, edist_le, edu_le, erel, epar, enone, eheap, emax, ecost⟩
  let endSt := finIdxLoop K (dijkstraRelaxEdge assign w u) st0 K le_rfl
  have eu_dist : endSt.dist u = st.dist u := (evis_eq u (by simp [vis'])).1
  refine ⟨by rw [evis, hcard'], fun v ↦ (edist_le v).2,
    fun s hs ↦ le_antisymm ((edist_le s).1.trans (hsrc0 s hs).le) (edist_le s).2, ?_, ?_, ?_, ?_,
    fun x hne hpn ↦ (enone x hpn).1 ▸ htop_none x ((enone x hpn).1 ▸ hne) (enone x hpn).2, ?_,
    eheap, fun k l ↦ (emax k l).trans (hmax k l), ?_⟩
  · intro x hx; rw [evis] at hx; rw [(evis_eq x hx).1]
    by_cases hxu : x = u; exacts [hxu ▸ hu_fin, hfinv x (by simpa [vis', hxu] using hx)]
  · intro a b ha hb; rw [evis] at ha hb; rw [(evis_eq a ha).1]
    by_cases hau : a = u
    · exact hau ▸ edu_le b hb
    · exact (hmono a u (by simpa [vis', hau] using ha) hu_unvis).trans (edu_le b hb)
  · intro a ha j hj b; rw [evis] at ha; rw [(evis_eq a ha).1]
    by_cases hau : a = u
    · rw [hau]; by_cases hbv : vis' b = true
      · rw [(evis_eq b hbv).1]; by_cases hbu : b = u
        · rw [hbu]; exact le_add_of_nonneg_right
            (WithTop.coe_le_coe.mpr (hred_nonneg u j u (hau ▸ hj)))
        · simp only [vis', hbu, ↓reduceIte] at hbv
          exact (hmono b u hbv hu_unvis).trans (le_add_of_nonneg_right
            (WithTop.coe_le_coe.mpr (hred_nonneg u j b (hau ▸ hj))))
      · exact (erel b b.isLt (Bool.eq_false_iff.mpr hbv) j (hau ▸ hj)).trans_eq (by rw [eu_dist])
    · exact (edist_le b).1.trans (hrel a (by simpa [vis', hau] using ha) j hj b)
  · intro x a i hp; rcases epar x a i hp with ⟨hp', hd'⟩ | ⟨rfl, _, hai, hne, hd'⟩
    · obtain ⟨hsa, hne, hai, hsd⟩ := hpar x a i (hp'.symm.trans hp)
      have hva : vis' a = true := by simp [vis', hsa]
      exact ⟨by rw [evis]; exact hva, hne, hai, by rw [hd', (evis_eq a hva).1, hsd]⟩
    · exact ⟨by rw [evis]; simp [vis'], hne, hai, by rw [hd', eu_dist]⟩
  · refine ⟨fun x ↦ if x = u then m else stepTime x, fun v hv ↦ ?_, fun v a i hp ↦ ?_⟩
    · rw [evis] at hv; by_cases hvu : v = u; · subst hvu; simp
      · simp only [hvu, ↓reduceIte]
        exact (hst_lt v (by simpa [vis', hvu] using hv)).trans (by omega)
    · rcases epar v a i hp with ⟨hp', _⟩ | ⟨rfl, hvf, _, _, _⟩
      · have hsp : st.parent v = some (a, i) := hp'.symm.trans hp
        have hsa : st.visited a = true := (hpar v a i hsp).1
        have hau : a ≠ u := fun h ↦ by simp [h, hu_unvis] at hsa
        simp only [hau, ↓reduceIte]; by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte]; exact Or.inr (hst_lt a hsa)
        · simp only [hvu, ↓reduceIte, evis, vis']; exact (hst_ord v a i hsp).imp (by simp [·]) id
      · exact Or.inl (by rw [evis]; exact hvf)
  · have hpk : (pickMinUnvisited st.visited st.dist).2 = K := rfl
    have : (m + 1) * (3 * K) = m * (3 * K) + 3 * K := by ring
    dsimp only [st', L, endSt] at ecost hcost hpk ⊢; omega

private def unwrapDist {G : Type*} [Zero G] : WithTop G → G
  | ⊤ => 0 | (a : G) => a

private lemma unwrapDist_add_le {G : Type*} [AddCommMonoid G] [PartialOrder G]
    {a b : WithTop G} {c : G} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a ≤ b + c) :
    unwrapDist a ≤ unwrapDist b + c := by
  cases a with | top => exact absurd rfl ha | coe _ => cases b with
    | top => exact absurd rfl hb | coe _ => exact WithTop.coe_le_coe.mp h

private lemma unwrapDist_eq_add {G : Type*} [AddCommMonoid G]
    {a b : WithTop G} {c : G} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a = b + c) :
    unwrapDist a = unwrapDist b + c := by
  cases a with | top => exact absurd rfl ha | coe _ => cases b with
    | top => exact absurd rfl hb | coe _ => exact WithTop.coe_eq_coe.mp h

private lemma runDijkstra_spec {n K B : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {c : Fin n → Fin K → G} {assign : Fin n → Fin K}
    {counts π : Fin K → ℕ} {w : Fin K → G} {heaps : HeapGrid n K G} (steps : ℕ)
    (hcnt : ∀ k, counts k = (Finset.univ.filter fun i ↦ assign i = k).card)
    (hpot : ∀ i l, c i (assign i) - c i l ≤ w (assign i) - w l) (hex : ∃ s, π s < counts s)
    (hheap : HeapInv c assign (fun _ ↦ True) heaps) (hsz : ∀ k l, (heaps k l).size ≤ B) :
    let st := runDijkstra assign counts π w heaps steps
    let w' : Fin K → G := fun k ↦ w k + unwrapDist (st.dist k)
    (∀ i l, c i (assign i) - c i l ≤ w' (assign i) - w' l) ∧
    (∃ stepTime : Fin K → ℕ, (∀ v, stepTime v < K) ∧
      (∀ v u i, st.parent v = some (u, i) →
        u ≠ v ∧ assign i = u ∧ c i v - c i u = w' v - w' u ∧ stepTime u < stepTime v)) ∧
    (∀ v, st.parent v = none → π v < counts v) ∧ HeapInv c assign (fun _ ↦ True) st.heaps ∧
    (∀ k l, (st.heaps k l).size ≤ (heaps k l).size) ∧
    st.steps + (2 * Nat.log 2 (B + 1) + 2) * totalHeapSize st.heaps ≤
      steps + 3 * K ^ 2 + (2 * Nat.log 2 (B + 1) + 2) * totalHeapSize heaps := by
  let init : DijkstraState n K G :=
    { visited := fun _ ↦ false, dist := fun k ↦ if π k < counts k then 0 else ⊤,
      parent := fun _ ↦ none, heaps := heaps, steps := steps }
  have h0 : DijkstraInv (B := B) c assign counts π w steps (totalHeapSize heaps)
      (fun k l ↦ (heaps k l).size) 0 init := by
    refine ⟨by simp [init], fun v ↦ by dsimp [init]; split_ifs; exacts [le_rfl, le_top],
      fun s hs ↦ by simp [init, hs], fun u hu ↦ by simp [init] at hu,
      fun u _ hu ↦ by simp [init] at hu, fun u hu ↦ by simp [init] at hu,
      fun _ _ _ hp ↦ by simp [init] at hp, fun v hne _ ↦ ?_,
      ⟨fun _ ↦ 0, fun _ hv ↦ by simp [init] at hv, fun _ _ _ hp ↦ by simp [init] at hp⟩,
      hheap, fun _ _ ↦ le_rfl, by simp [init]⟩
    dsimp [init] at hne ⊢; split_ifs at hne with hlt; exacts [⟨hlt, by simp [hlt]⟩, absurd rfl hne]
  dsimp only [runDijkstra, init] at *
  rcases finIdxLoop_ind (N := K) (fun st _ ↦ dijkstraStep assign w st)
      { visited := fun _ ↦ false, dist := fun k ↦ if π k < counts k then 0 else ⊤,
        parent := fun _ ↦ none, heaps := heaps, steps := steps }
      (DijkstraInv (B := B) c assign counts π w steps (totalHeapSize heaps)
        (fun k l ↦ (heaps k l).size)) h0
      (fun _ hm _ ih ↦ dijkstraStep_preserves hsz hm hcnt hpot hex ih) K le_rfl with
    ⟨hcard, _, _, hfinv, _, hrel, hpar, htop_none, ⟨stepTime, hst_lt, hst_ord⟩,
      hheap', hmax', hcost⟩
  set st := finIdxLoop K (fun st _ ↦ dijkstraStep assign w st)
    { visited := fun _ ↦ false, dist := fun k ↦ if π k < counts k then 0 else ⊤,
      parent := fun _ ↦ none, heaps := heaps, steps := steps } K le_rfl
  have hvis : ∀ k : Fin K, st.visited k = true := fun k ↦ by
    have : (Finset.univ.filter fun k : Fin K ↦ st.visited k = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hkmem : k ∈ Finset.univ.filter fun k : Fin K ↦ st.visited k = true := by
      rw [this]; exact Finset.mem_univ k
    exact (Finset.mem_filter.mp hkmem).2
  have hfin : ∀ k : Fin K, st.dist k ≠ ⊤ := fun k ↦ hfinv k (hvis k)
  refine ⟨fun i l ↦ ?_, ⟨stepTime, fun v ↦ hst_lt v (hvis v), fun v u i hp ↦ ?_⟩,
    fun v hp ↦ (htop_none v (hfin v) hp).1, hheap', hmax', ?_⟩
  · have hr := unwrapDist_add_le (hfin l) (hfin (assign i))
      (hrel (assign i) (hvis (assign i)) i rfl l)
    exact sub_nonpos.mp ((sub_nonpos.mpr hr).trans_eq' (by abel))
  · obtain ⟨_, hne, hai, hdist⟩ := hpar v u i hp
    have hd := unwrapDist_eq_add (hfin v) (hfin u) hdist
    refine ⟨hne, hai, ?_, (hst_ord v u i hp).resolve_left (by rw [hvis v]; decide)⟩
    have hsub : c i v - c i u =
        (unwrapDist (st.dist v) - unwrapDist (st.dist u)) - (w u - w v) := by
      rw [hd]; abel
    dsimp only [st] at hsub ⊢; rw [hsub]; abel
  · have : K * (3 * K) = 3 * K ^ 2 := by ring
    simpa only [this] using hcost

private def findDeficit {K : ℕ} (counts π : Fin K → ℕ) : Option (Fin K) × ℕ :=
  (finIdxLoop K (fun acc k ↦ match acc with
    | some _ => acc | none => if counts k < π k then some k else none) none K le_rfl, K)

private lemma findDeficit_spec {K : ℕ} (counts π : Fin K → ℕ) (hdef : ∃ t, counts t < π t) :
    ∃ t, (findDeficit counts π).1 = some t ∧ counts t < π t := by
  have hloop := finIdxLoop_ind (N := K) (fun acc k ↦ match acc with
      | some _ => acc | none => if counts k < π k then some k else none) none
    (fun m acc ↦ (∀ t, acc = some t → counts t < π t) ∧
      (acc = none → ∀ j : Fin K, j.val < m → π j ≤ counts j))
    ⟨(fun _ h ↦ nomatch h), fun _ _ hj ↦ by omega⟩
    (fun m hm acc ih ↦ by
      cases acc with
      | some _ => exact ⟨fun t ht ↦ ih.1 t ht, (fun h ↦ nomatch h)⟩
      | none =>
        dsimp only; split_ifs with hlt
        · exact ⟨fun t ht ↦ Option.some.inj ht ▸ hlt, (fun h ↦ nomatch h)⟩
        · exact ⟨(fun _ h ↦ nomatch h), fun _ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
            (ih.2 rfl j) fun e ↦ by rw [show j = ⟨m, hm⟩ from Fin.ext e]; omega⟩) K le_rfl
  cases hres : (findDeficit counts π).1 with
  | none => rcases hdef with ⟨t, ht⟩; have := hloop.2 hres t t.isLt; omega
  | some t => exact ⟨t, rfl, hloop.1 t hres⟩

private def ValidMoves {n K : ℕ} {G : Type*} [Sub G] (c : Fin n → Fin K → G)
    (assign : Fin n → Fin K) (w : Fin K → G) (stepTime : Fin K → ℕ) :
    Fin K → Fin K → List (Fin K × Fin n × Fin K) → Prop
  | s, t, [] => s = t
  | s, t, (u, i, v) :: rest =>
    v = t ∧ u ≠ v ∧ assign i = u ∧ c i v - c i u = w v - w u ∧ stepTime u < stepTime v ∧
      ValidMoves c assign w stepTime s u rest

private lemma ValidMoves.stepTime_le {n K : ℕ} {G : Type*} [Sub G] {c : Fin n → Fin K → G}
    {assign : Fin n → Fin K} {w : Fin K → G} {stepTime : Fin K → ℕ} :
    ∀ {ms : List (Fin K × Fin n × Fin K)} {s t : Fin K},
      ValidMoves c assign w stepTime s t ms →
      stepTime s ≤ stepTime t ∧ ∀ a j b, (a, j, b) ∈ ms →
        stepTime a < stepTime b ∧ stepTime b ≤ stepTime t
  | [], _, _, h => ⟨by rw [h], fun _ _ _ hm ↦ by simp at hm⟩
  | (u, i, v) :: rest, s, t, h => by
    rcases h with ⟨rfl, _, _, _, hlt, hrest⟩
    obtain ⟨ihs, ihm⟩ := ValidMoves.stepTime_le hrest
    refine ⟨ihs.trans hlt.le, fun a j b hm ↦ (List.mem_cons.mp hm).elim
      (fun heq ↦ by obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨hlt, le_rfl⟩)
      fun hm' ↦ ⟨(ihm a j b hm').1, (ihm a j b hm').2.trans hlt.le⟩⟩

private def traceMovesFuel {n K : ℕ} (parent : Fin K → Option (Fin K × Fin n)) :
    ℕ → Fin K → List (Fin K × Fin n × Fin K) × Fin K × ℕ
  | 0, cur => ([], cur, 1)
  | fuel + 1, cur => match parent cur with
    | none => ([], cur, 1)
    | some (u, i) => let r := traceMovesFuel parent fuel u; ((u, i, cur) :: r.1, r.2.1, r.2.2 + 1)

private def traceMoves {n K : ℕ} (parent : Fin K → Option (Fin K × Fin n)) (t : Fin K) :
    List (Fin K × Fin n × Fin K) × Fin K × ℕ := traceMovesFuel parent K t

private lemma traceMovesFuel_spec {n K : ℕ} {G : Type*} [Sub G] (c : Fin n → Fin K → G)
    (assign : Fin n → Fin K) (counts π : Fin K → ℕ) (w : Fin K → G)
    (parent : Fin K → Option (Fin K × Fin n)) (stepTime : Fin K → ℕ)
    (hnone : ∀ v, parent v = none → π v < counts v)
    (hpar : ∀ v u i, parent v = some (u, i) →
      u ≠ v ∧ assign i = u ∧ c i v - c i u = w v - w u ∧ stepTime u < stepTime v) :
    ∀ fuel t, stepTime t < fuel →
      let r := traceMovesFuel parent fuel t
      π r.2.1 < counts r.2.1 ∧ ValidMoves c assign w stepTime r.2.1 t r.1 ∧
        r.1.length ≤ stepTime t ∧ r.2.2 ≤ stepTime t + 1
  | 0, _, hlt => by omega
  | fuel + 1, t, hlt => by
    dsimp only [traceMovesFuel]; cases hp : parent t with
    | none => exact ⟨hnone t hp, rfl, by simp, by simp⟩
    | some p =>
      rcases p with ⟨u, i⟩; obtain ⟨hne, hai, htight, hst⟩ := hpar t u i hp
      have ih := traceMovesFuel_spec c assign counts π w parent stepTime hnone hpar fuel u
        (by omega)
      exact ⟨ih.1, ⟨rfl, hne, hai, htight, hst, ih.2.1⟩, by simp; omega, by simp; omega⟩

private lemma traceMoves_spec {n K : ℕ} {G : Type*} [Sub G] (c : Fin n → Fin K → G)
    (assign : Fin n → Fin K) (counts π : Fin K → ℕ) (w : Fin K → G)
    (parent : Fin K → Option (Fin K × Fin n)) (stepTime : Fin K → ℕ)
    (hlt : ∀ v, stepTime v < K) (hnone : ∀ v, parent v = none → π v < counts v)
    (hpar : ∀ v u i, parent v = some (u, i) →
      u ≠ v ∧ assign i = u ∧ c i v - c i u = w v - w u ∧ stepTime u < stepTime v) (t : Fin K) :
    let r := traceMoves parent t
    π r.2.1 < counts r.2.1 ∧ ValidMoves c assign w stepTime r.2.1 t r.1 ∧
      r.1.length < K ∧ r.2.2 ≤ K := by
  have h := traceMovesFuel_spec c assign counts π w parent stepTime hnone hpar K t (hlt t)
  exact ⟨h.1, h.2.1, h.2.2.1.trans_lt (hlt t), h.2.2.2.trans (hlt t)⟩

private def applyMoves {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (assign : Fin n → Fin K) (counts : Fin K → ℕ)
    (heaps : HeapGrid n K G) (steps : ℕ) :
    List (Fin K × Fin n × Fin K) → (Fin n → Fin K) × (Fin K → ℕ) × HeapGrid n K G × ℕ
  | [] => (assign, counts, heaps, steps)
  | (u, i, v) :: rest =>
    let res := applyMoves c assign counts heaps steps rest
    let counts' : Fin K → ℕ := fun k ↦
      if k = v then res.2.1 v + 1 else if k = u then res.2.1 u - 1 else res.2.1 k
    let ins := insertAllTargets c i v res.2.2.1
    (Function.update res.1 i v, counts', ins.1, res.2.2.2 + 1 + ins.2)

private lemma applyMoves_spec {n K B0 : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (c : Fin n → Fin K → G) (assign : Fin n → Fin K) (counts : Fin K → ℕ)
    (w : Fin K → G) (stepTime : Fin K → ℕ) (heaps : HeapGrid n K G) (steps : ℕ)
    (hcnt : ∀ k, counts k = (Finset.univ.filter fun j ↦ assign j = k).card)
    (hpot : ∀ j l, c j (assign j) - c j l ≤ w (assign j) - w l)
    (hheap : HeapInv c assign (fun _ ↦ True) heaps)
    (hsz : ∀ k l, (heaps k l).size ≤ B0) (hB0 : B0 + 1 ≤ 2 * n) :
    ∀ (ms : List (Fin K × Fin n × Fin K)) (s t : Fin K),
      ValidMoves c assign w stepTime s t ms →
      let res := applyMoves c assign counts heaps steps ms
      let L := 2 * Nat.log 2 (2 * n + 1) + 2
      (∀ j, res.1 j ≠ assign j → ∃ a b, (a, j, b) ∈ ms ∧ assign j = a ∧ stepTime a < stepTime t) ∧
      (∀ k, res.2.1 k = (Finset.univ.filter fun j ↦ res.1 j = k).card) ∧
      (∀ k, (res.2.1 k : ℤ) =
        (counts k : ℤ) + (if k = t then 1 else 0) - (if k = s then 1 else 0)) ∧
      (∀ j l, c j (res.1 j) - c j l ≤ w (res.1 j) - w l) ∧
      HeapInv c res.1 (fun _ ↦ True) res.2.2.1 ∧
      (∀ k l, (res.2.2.1 k l).size ≤
        (heaps k l).size + if stepTime k ≤ stepTime t then 1 else 0) ∧
      res.2.2.2 + L * totalHeapSize res.2.2.1 ≤
        steps + ms.length * (1 + 2 * K * L) + L * totalHeapSize heaps
  | [], s, t, hval => by
    subst hval; dsimp only [applyMoves]
    exact ⟨fun _ h ↦ absurd rfl h, hcnt, fun _ ↦ by simp, hpot, hheap, fun _ _ ↦ by simp, by simp⟩
  | (u, i, v) :: rest, s, t, hval => by
    rcases hval with ⟨rfl, huv, hai, htight, hst, hrest⟩
    rcases applyMoves_spec c assign counts w stepTime heaps steps hcnt hpot hheap hsz hB0
        rest s u hrest with ⟨ih_diff, ih_cnt, ih_z, ih_pot, ih_heap, ih_sz, ih_cost⟩
    set res := applyMoves c assign counts heaps steps rest
    have hi_eq : res.1 i = u := by
      by_contra hne; obtain ⟨a, _, _, ha, hlt⟩ := ih_diff i (hai ▸ hne)
      rw [hai] at ha; subst ha; exact lt_irrefl _ hlt
    obtain ⟨ins_eq, ins_pt, ins_ths, ins_cost⟩ := insertAllTargets_spec (B := 2 * n) c i v
      (fun k l ↦ (ih_heap k l).1) (fun k l ↦ by
        have := ih_sz k l; have := hsz k l; split_ifs at * <;> omega)
    have hu_pos : 0 < res.2.1 u := by rw [ih_cnt u]; exact Finset.card_pos.mpr ⟨i, by simp [hi_eq]⟩
    refine ⟨fun j hj ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun j l ↦ ?_, fun k l ↦ ?_, fun k l ↦ ?_, ?_⟩
    · dsimp only [applyMoves] at hj; by_cases hji : j = i
      · subst hji; exact ⟨u, v, List.mem_cons_self, hai, hst⟩
      · obtain ⟨a, b, hmem, hja, hlt⟩ := ih_diff j (by rwa [Function.update_of_ne hji] at hj)
        exact ⟨a, b, List.mem_cons_of_mem _ hmem, hja, hlt.trans hst⟩
    · apply Nat.cast_injective (R := ℤ)
      have hupd := card_filter_update res.1 i v k
      have hu1 : 1 ≤ res.2.1 u := hu_pos
      rw [hi_eq, ← ih_cnt k] at hupd
      have hfst : (applyMoves c assign counts heaps steps ((u, i, v) :: rest)).1 =
          Function.update res.1 i v := rfl
      have hsnd : (applyMoves c assign counts heaps steps ((u, i, v) :: rest)).2.1 =
          fun k' ↦ if k' = v then res.2.1 v + 1 else
            if k' = u then res.2.1 u - 1 else res.2.1 k' := rfl
      rw [hfst, hsnd]
      by_cases hkv : k = v
      · subst hkv; simp only [↓reduceIte, huv] at hupd ⊢; rw [hupd]; push_cast; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkv] at hupd
        by_cases hku : k = u
        · subst hku; simp only [↓reduceIte, huv] at hupd ⊢; rw [hupd, Nat.cast_sub hu1]; ring
        · dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkv,
            ite_eq_right_iff.mpr fun h ↦ absurd h hku]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hku] at hupd
          rw [hupd]; ring
    · have hzk := ih_z k; have hs_le := hrest.stepTime_le.1
      have hs_ne_v : s ≠ v := fun h ↦ by subst h; omega
      have hu1 : 1 ≤ (applyMoves c assign counts heaps steps rest).2.1 u := hu_pos
      dsimp only [applyMoves, res] at hzk ⊢
      by_cases hkv : k = v
      · subst hkv; simp only [↓reduceIte, huv.symm, hs_ne_v.symm] at hzk ⊢; push_cast; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkv]
        by_cases hku : k = u
        · subst hku; simp only [↓reduceIte, huv, Nat.cast_sub hu1] at hzk ⊢; omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkv,
            ite_eq_right_iff.mpr fun h ↦ absurd h hku]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hku] at hzk
          omega
    · dsimp only [applyMoves]; by_cases hji : j = i
      · rw [hji, Function.update_self]; have h1 := hi_eq ▸ ih_pot i l
        exact (by abel : c i v - c i l = (c i v - c i u) + (c i u - c i l)).trans_le
          ((add_le_add htight.le h1).trans_eq (by abel))
      · rw [Function.update_of_ne hji]; exact ih_pot j l
    · dsimp only [applyMoves]; rw [ins_eq k l]; have hcur := ih_heap k l; split_ifs with hkv
      · rcases hkv with ⟨rfl, hne⟩
        refine ⟨hcur.1.insertWithCost _, hcur.2.1.insertWithCost _, fun x hx ↦ ?_,
          fun _ j _ hj ↦ ?_⟩
        · rw [LeftistHeap.toMultiset_insertWithCost, Multiset.mem_cons] at hx
          exact hx.elim (fun h ↦ h ▸ rfl) (hcur.2.2.1 x)
        · rw [LeftistHeap.toMultiset_insertWithCost, Multiset.mem_cons]
          by_cases hji : j = i
          · exact Or.inl (hji ▸ rfl)
          · exact Or.inr (hcur.2.2.2 hne.symm j trivial (by rwa [Function.update_of_ne hji] at hj))
      · refine ⟨hcur.1, hcur.2.1, hcur.2.2.1, fun hne j _ hj ↦ ?_⟩
        by_cases hji : j = i
        · rw [hji, Function.update_self] at hj
          exact False.elim (hkv ⟨hj.symm, fun h ↦ hne (hj.symm.trans h.symm)⟩)
        · exact hcur.2.2.2 hne j trivial (by rwa [Function.update_of_ne hji] at hj)
    · dsimp only [applyMoves, res] at ins_pt ih_sz ⊢
      have hp1 := ins_pt k l; have hp2 := ih_sz k l; have := hst.le
      split_ifs at hp1 hp2 ⊢ <;> subst_vars <;> omega
    · set L := 2 * Nat.log 2 (2 * n + 1) + 2
      have hmul : L * totalHeapSize (insertAllTargets c i v res.2.2.1).1 ≤
          L * totalHeapSize res.2.2.1 + K * L :=
        (Nat.mul_le_mul_left L ins_ths).trans (by rw [Nat.mul_add, mul_comm L K])
      have h1 : ((u, i, v) :: rest).length * (1 + 2 * K * L) =
          rest.length * (1 + 2 * K * L) + (1 + K * L + K * L) := by simp [List.length_cons]; ring
      dsimp only [res, applyMoves, L] at ih_cost ins_cost hmul h1 ⊢; omega

private lemma excess_augment_eq {K : ℕ} {counts counts' π : Fin K → ℕ} {s t : Fin K}
    (hs : π s < counts s) (ht : counts t < π t)
    (hcnt : ∀ k, (counts' k : ℤ) = (counts k : ℤ) + (if k = t then 1 else 0) -
      (if k = s then 1 else 0)) :
    excess counts' π + 1 = excess counts π := by
  have hst : s ≠ t := fun h ↦ by subst h; omega
  have hpt : ∀ k : Fin K, (counts' k - π k) + (if k = s then 1 else 0) = counts k - π k :=
    fun k ↦ by
    have hk := hcnt k
    by_cases hks : k = s
    · simp only [hks, ↓reduceIte, hst] at hk ⊢; omega
    · by_cases hkt : k = t
      · subst hkt; simp only [↓reduceIte, hst.symm] at hk ⊢; omega
      · have hck : counts' k = counts k := Nat.cast_injective (by simp [hks, hkt] at hk; omega)
        simp [hks, hck]
  simpa [excess, Finset.sum_add_distrib] using Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦
    hpt k

private def augmentStep {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (π : Fin K → ℕ) (assign : Fin n → Fin K) (counts : Fin K → ℕ)
    (w : Fin K → G) (heaps : HeapGrid n K G) (steps : ℕ) :
    (Fin n → Fin K) × (Fin K → ℕ) × (Fin K → G) × HeapGrid n K G × ℕ :=
  let defRes := findDeficit counts π
  match defRes.1 with
  | none => (assign, counts, w, heaps, steps + defRes.2)
  | some t =>
    let d := runDijkstra assign counts π w heaps (steps + defRes.2)
    let w' : Fin K → G := fun k ↦ w k + unwrapDist (d.dist k)
    let tr := traceMoves d.parent t
    let am := applyMoves c assign counts d.heaps (d.steps + tr.2.2) tr.1
    (am.1, am.2.1, w', am.2.2.1, am.2.2.2)

private lemma augmentStep_spec {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (c : Fin n → Fin K → G) (π : Fin K → ℕ)
    {assign : Fin n → Fin K} {counts : Fin K → ℕ} {w : Fin K → G} {heaps : HeapGrid n K G}
    {steps : ℕ} (hsum : ∑ k, counts k = ∑ k, π k) (hex : 0 < excess counts π)
    (hinv : LoopInv c π assign counts w heaps steps) :
    let res := augmentStep c π assign counts w heaps steps
    LoopInv c π res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2 ∧
      (∑ k, res.2.1 k = ∑ k, π k) ∧ excess res.2.1 π + 1 = excess counts π := by
  rcases hinv with ⟨hcnt, hpot, hheap, hsz, hcost⟩
  obtain ⟨⟨s0, hs0⟩, ⟨t0, ht0⟩⟩ := exists_lt_and_exists_gt_of_excess_pos hsum hex
  obtain ⟨t, hdef_eq, ht⟩ := findDeficit_spec counts π ⟨t0, ht0⟩
  have hdef_cost : (findDeficit counts π).2 = K := rfl
  have hex_le_n : excess counts π ≤ n := (excess_le_sum counts π).trans_eq (sum_card_fiber _ hcnt)
  obtain ⟨hw', ⟨stepTime, hst_lt, hpar⟩, hnone, hd_heap, hd_sz, hd_cost⟩ :=
    runDijkstra_spec (B := 2 * n) (steps + (findDeficit counts π).2) hcnt hpot ⟨s0, hs0⟩
      hheap (fun k l ↦ (hsz k l).trans (by omega))
  set d := runDijkstra assign counts π w heaps (steps + (findDeficit counts π).2)
  set w' : Fin K → G := fun k ↦ w k + unwrapDist (d.dist k)
  obtain ⟨hs, hvm, hlen, htr_cost⟩ :=
    traceMoves_spec c assign counts π w' d.parent stepTime hst_lt hnone hpar t
  have hd_sz' : ∀ k l, (d.heaps k l).size ≤ 2 * n - excess counts π :=
    fun k l ↦ (hd_sz k l).trans (hsz k l)
  set am := applyMoves c assign counts d.heaps (d.steps + (traceMoves d.parent t).2.2)
    (traceMoves d.parent t).1
  obtain ⟨_, hcnt', hz', hpot', hheap', hsz', ham_cost⟩ := applyMoves_spec c assign counts w'
    stepTime d.heaps (d.steps + (traceMoves d.parent t).2.2) hcnt hw' hd_heap hd_sz' (by omega)
    (traceMoves d.parent t).1 (traceMoves d.parent t).2.1 t hvm
  rw [show augmentStep c π assign counts w heaps steps = (am.1, am.2.1, w', am.2.2.1, am.2.2.2) by
    simp [augmentStep, hdef_eq, d, w', am]]
  have hex_eq : excess am.2.1 π + 1 = excess counts π := excess_augment_eq hs ht hz'
  have hsum' : ∑ k, am.2.1 k = ∑ k, π k :=
    (sum_card_fiber _ hcnt').trans ((sum_card_fiber _ hcnt).symm.trans hsum)
  refine ⟨⟨hcnt', hpot', hheap', fun k l ↦ ?_, ?_⟩, hsum', hex_eq⟩
  · have h1 := hsz' k l; have h2 := hd_sz' k l
    have hex_2n : excess counts π ≤ 2 * n := by omega
    have hex_lt : excess am.2.1 π < excess counts π := by omega
    dsimp only [am] at h1 hex_lt ⊢
    split_ifs at h1 <;> omega
  · set L := 2 * Nat.log 2 (2 * n + 1) + 2
    have hK_le : K ≤ K ^ 2 := Nat.le_self_pow (by decide) K
    have hlen_le : (traceMoves d.parent t).1.length * (1 + 2 * K * L) ≤ K + 2 * K ^ 2 * L :=
      (Nat.mul_le_mul_right _ hlen.le).trans_eq (by ring)
    have hmul_diff : (n - excess am.2.1 π) * (8 * K ^ 2 + 2 * K ^ 2 * L) =
        (n - excess counts π) * (8 * K ^ 2 + 2 * K ^ 2 * L) + (8 * K ^ 2 + 2 * K ^ 2 * L) := by
      rw [show n - excess am.2.1 π = (n - excess counts π) + 1 by omega]; ring
    rw [hdef_cost] at hd_cost
    have htr_le : (traceMoves d.parent t).2.2 ≤ K := htr_cost
    have hK2 : K ≤ K ^ 2 := hK_le
    dsimp only [am, d, L] at hd_cost hcost hlen_le hmul_diff ham_cost htr_le ⊢; omega

private def solveLoop {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (π : Fin K → ℕ) :
    ℕ → (Fin n → Fin K) × (Fin K → ℕ) × (Fin K → G) × HeapGrid n K G × ℕ →
    (Fin n → Fin K) × (Fin K → ℕ) × (Fin K → G) × HeapGrid n K G × ℕ
  | 0, st => st
  | fuel + 1, st =>
    if excess st.2.1 π = 0 then st
    else solveLoop c π fuel (augmentStep c π st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)

private lemma solveLoop_spec {n K : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (c : Fin n → Fin K → G) (π : Fin K → ℕ) :
    ∀ fuel st, excess st.2.1 π ≤ fuel → ∑ k, st.2.1 k = ∑ k, π k →
      LoopInv c π st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      let res := solveLoop c π fuel st
      excess res.2.1 π = 0 ∧ (∑ k, res.2.1 k = ∑ k, π k) ∧
        LoopInv c π res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2
  | 0, st, hle, hsum, hinv => ⟨Nat.eq_zero_of_le_zero hle, hsum, hinv⟩
  | fuel + 1, st, hle, hsum, hinv => by
    dsimp only [solveLoop]; split_ifs with hz
    · exact ⟨hz, hsum, hinv⟩
    · obtain ⟨hinv', hsum', hex_eq⟩ := augmentStep_spec c π hsum (Nat.pos_of_ne_zero hz) hinv
      exact solveLoop_spec c π fuel _ (by omega) hsum' hinv'

/-- Constructive `O(K^2 n log n)` minimum-cost `π`-assignment solver on `Fin n → Fin K`,
returning `(assignment, clusterPotentials, stepCount)`. -/
def solveFin (n K : ℕ) (hK : 0 < K) {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (π : Fin K → ℕ) : (Fin n → Fin K) × (Fin K → G) × ℕ :=
  let res := solveLoop c π n (initSolver hK c)
  (res.1, res.2.2.1, res.2.2.2.2)

private lemma solveFin_def (n K : ℕ) (hK : 0 < K) {G : Type*} [AddCommGroup G] [LinearOrder G]
    (c : Fin n → Fin K → G) (π : Fin K → ℕ) : solveFin n K hK c π =
      let res := solveLoop c π n (initSolver hK c)
      (res.1, res.2.2.1, res.2.2.2.2) := by rfl

private lemma two_mul_log_two_mul_add_one_le (n : ℕ) :
    2 * Nat.log 2 (2 * n + 1) + 2 ≤ 4 * (Nat.log 2 (n + 2) + 1) := by
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  rw [Nat.pow_succ'] at hlog
  have hlog_le := Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega)
    (by rw [Nat.pow_succ']; omega : 2 * n + 1 < 2 ^ (Nat.log 2 (n + 2) + 2)))
  omega

/-- **Correctness and `O(K^2 n log n)` step-count bound for `solveFin`**: when `∑ k, π k = n` and
`0 < K`, `solveFin` returns an optimal `π`-assignment, witnessing reduced-cost potentials, and a
step count bounded by `32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1)`. -/
theorem solveFin_spec {n K : ℕ} (hK : 0 < K) {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (c : Fin n → Fin K → G) (π : Fin K → ℕ) (hπ : ∑ k, π k = n) :
    let sol := solveFin n K hK c π
    IsOptimalAssignment π c sol.1 ∧
      (∀ i k l, sol.1 i = k → c i k - c i l ≤ sol.2.1 k - sol.2.1 l) ∧
      sol.2.2 ≤ 32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) := by
  let init := initSolver hK c
  have hinit_inv := initSolver_spec hK c π
  have hinit_sum : ∑ k, init.2.1 k = ∑ k, π k := (sum_card_fiber _ hinit_inv.1).trans hπ.symm
  obtain ⟨hex0, hsum_fin, hcnt_fin, hpot_fin, _, _, hcost_fin⟩ :=
    solveLoop_spec c π n init ((excess_le_sum init.2.1 π).trans_eq (hinit_sum.trans hπ))
      hinit_sum hinit_inv
  have hfeas : IsFeasibleAssignment π (solveFin n K hK c π).1 :=
    isFeasibleAssignment_iff.mpr fun k ↦ by
      rw [solveFin_def]; dsimp only; rw [← hcnt_fin k]; exact eq_of_excess_eq_zero hsum_fin hex0 k
  have hpot : ∀ i k l, (solveFin n K hK c π).1 i = k →
      c i k - c i l ≤ (solveFin n K hK c π).2.1 k - (solveFin n K hK c π).2.1 l := by
    intro i k l hik; rw [solveFin_def] at hik ⊢; dsimp only at hik ⊢; rw [← hik]; exact hpot_fin i l
  refine ⟨isOptimalAssignment_of_exists_potentials hfeas ⟨_, hpot⟩, hpot, ?_⟩
  rw [solveFin_def]; dsimp only
  set L := 2 * Nat.log 2 (2 * n + 1) + 2; set M := Nat.log 2 (n + 2) + 1
  have hL : L ≤ 4 * M := two_mul_log_two_mul_add_one_le n
  have hM : 1 ≤ M := by omega
  have hK2 : K ≤ K ^ 2 := Nat.le_self_pow (by decide) K
  have h1 : n * K ≤ n * K ^ 2 * M :=
    (Nat.mul_le_mul_left n hK2).trans (Nat.le_mul_of_pos_right _ hM)
  have h2 : 2 * n * K * L ≤ 8 * n * K ^ 2 * M :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left (2 * n) hK2) hL).trans_eq (by ring)
  have h3 : n * (8 * K ^ 2 + 2 * K ^ 2 * L) ≤ 16 * n * K ^ 2 * M :=
    (Nat.mul_le_mul_left n (Nat.add_le_add (Nat.le_mul_of_pos_right _ hM)
      (Nat.mul_le_mul_left (2 * K ^ 2) hL))).trans_eq (by ring)
  have h0 : (solveLoop c π n init).2.2.2.2 ≤
      n * K + 2 * n * K * L + n * (8 * K ^ 2 + 2 * K ^ 2 * L) := by
    rw [hex0, Nat.sub_zero] at hcost_fin; exact (Nat.le_add_right _ _).trans hcost_fin
  exact h0.trans (by nlinarith)

/-- Constructive `O(|κ|^2 |ι| log |ι|)` minimum-cost `π`-assignment solver over arbitrary finite
types `ι` and nonempty finite cluster types `κ`, returning `(assignment, clusterPotentials,
stepCount)`. -/
noncomputable def solve {ι κ G : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [AddCommGroup G] [LinearOrder G] (c : ι → κ → G) (π : κ → ℕ) : (ι → κ) × (κ → G) × ℕ :=
  let eι := Fintype.equivFin ι; let eκ := Fintype.equivFin κ
  let res := solveFin (Fintype.card ι) (Fintype.card κ) Fintype.card_pos
    (fun i k ↦ c (eι.symm i) (eκ.symm k)) (π ∘ eκ.symm)
  (fun i ↦ eκ.symm (res.1 (eι i)), fun k ↦ res.2.1 (eκ k), res.2.2)

/-- Definitional equality for `solve`. -/
lemma solve_def {ι κ G : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [AddCommGroup G] [LinearOrder G] (c : ι → κ → G) (π : κ → ℕ) : solve c π =
      let eι := Fintype.equivFin ι; let eκ := Fintype.equivFin κ
      let res := solveFin (Fintype.card ι) (Fintype.card κ) Fintype.card_pos
        (fun i k ↦ c (eι.symm i) (eκ.symm k)) (π ∘ eκ.symm)
      (fun i ↦ eκ.symm (res.1 (eι i)), fun k ↦ res.2.1 (eκ k), res.2.2) := by rfl

/-- **Correctness and `O(|κ|^2 |ι| log |ι|)` complexity of `solve`**: for any `π` summing to
`Fintype.card ι`, `solve c π` produces an optimal `π`-assignment, witnessing reduced-cost
potentials, and step count at most
`32 * (Fintype.card κ) ^ 2 * Fintype.card ι * (Nat.log 2 (Fintype.card ι + 2) + 1)`. -/
theorem solve_spec {ι κ G : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (c : ι → κ → G) (π : κ → ℕ) (hπ : ∑ k, π k = Fintype.card ι) :
    let sol := solve c π
    IsOptimalAssignment π c sol.1 ∧
      (∀ i k l, sol.1 i = k → c i k - c i l ≤ sol.2.1 k - sol.2.1 l) ∧
      sol.2.2 ≤ 32 * (Fintype.card κ) ^ 2 * Fintype.card ι *
        (Nat.log 2 (Fintype.card ι + 2) + 1) := by
  let eι := Fintype.equivFin ι; let eκ := Fintype.equivFin κ
  have hπ' : ∑ k, (π ∘ eκ.symm) k = Fintype.card ι := by
    simpa only [Function.comp_apply] using (eκ.symm.sum_comp π).trans hπ
  obtain ⟨hopt, hpot, hsteps⟩ := solveFin_spec Fintype.card_pos
    (fun i k ↦ c (eι.symm i) (eκ.symm k)) (π ∘ eκ.symm) hπ'
  refine ⟨?_, fun i k l hik ↦ ?_, by rw [solve_def]; exact hsteps⟩
  · rw [solve_def]; dsimp only; rw [← isOptimalAssignment_comp_equiv eι.symm eκ.symm]
    convert hopt using 2 with i'; simp [eι, eκ]
  · rw [solve_def] at hik ⊢; dsimp only at hik ⊢
    simpa [eι, eκ] using hpot (eι i) (eκ k) (eκ l) (by simpa [eκ] using congrArg eκ hik)

end SolverSection


/-! ### Solver instantiation witnesses on `Fin 4 → Fin 2` -/

section SolverWitnesses

/-- **Solver instantiation witness**: `solve` returns an optimal assignment for `finFourTwoCap`
and `finFourTwoCost` within the explicit `O(K^2 n log n)` step bound. -/
theorem solve_finFourTwo_spec :
    IsOptimalAssignment finFourTwoCap finFourTwoCost
        (solve finFourTwoCost finFourTwoCap).1 ∧
      (solve finFourTwoCost finFourTwoCap).2.2 ≤
        32 * (Fintype.card (Fin 2)) ^ 2 * Fintype.card (Fin 4) *
          (Nat.log 2 (Fintype.card (Fin 4) + 2) + 1) := by
  obtain ⟨hopt, _, hsteps⟩ :=
    solve_spec finFourTwoCost finFourTwoCap (by simp [Fin.sum_univ_two])
  exact ⟨hopt, hsteps⟩

/-- **Exact minimum-cost witness**: on `finFourTwoCost` (where greedy column minima overload
cluster `1`), `solve` achieves the exact optimal total cost `2` (strictly below the feasible
suboptimal assignment cost `4`). -/
theorem assignmentCost_solve_finFourTwo :
    assignmentCost finFourTwoCost (solve finFourTwoCost finFourTwoCap).1 = 2 ∧
      assignmentCost finFourTwoCost (solve finFourTwoCost finFourTwoCap).1 <
        assignmentCost finFourTwoCost finFourTwoSuboptAssign := by
  have hopt := solve_finFourTwo_spec.1
  have hle1 := hopt.le_cost isOptimalAssignment_finFourTwoOptAssign.feasible
  have hle2 := isOptimalAssignment_finFourTwoOptAssign.le_cost hopt.feasible
  have hval : assignmentCost finFourTwoCost finFourTwoOptAssign = 2 := by
    simp [Fin.sum_univ_four]
  have hsub : assignmentCost finFourTwoCost finFourTwoSuboptAssign = 4 := by
    simp [Fin.sum_univ_four]
  exact ⟨by omega, by omega⟩

end SolverWitnesses

end Optimization.MinCostAssignment
