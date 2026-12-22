module

public import PaperLib.Dynamics.HybridSystem.Preisach.StackTrajectory

import Mathlib.Algebra.BigOperators.Fin

/-!
# Extremum Stack Depth Bounds and Amortized Update Complexity

Combinatorial depth bounds and potential-based amortized $O(1)$ update complexity for the Preisach
alternating extremum stack:

1. **Amortized $O(1)$ online update complexity**:
   - Single-step potential bound `Dynamics.length_step_add_stepOps_le`:
     $|\delta(\Pi, x)| + c(\Pi, x) \le |\Pi| + 2$.
   - Word-level operation bounds `Dynamics.length_add_totalOps_le`, `Dynamics.totalOps_le`, and
     `Dynamics.totalOps_le_sub_length`: $\sum_{t=1}^n c_t \le 2n - (|\Pi_n| - 1) \le 2n$.
   - Trajectory step-cost sum `Dynamics.sum_stepOps_trajectory_le` and
     `Dynamics.sum_stepOps_trajectory_le_two_mul`.
2. **Time-horizon and finite-alphabet stack depth bounds**:
   - Top-gap indicator `Dynamics.ExtremumStack.topGap` ($\delta(\Pi) = \mathbf{1}_{m_k < M_k}$) and
     the potential invariant $2|\Pi_t| + \delta(\Pi_t) \le t + 2$.
   - Half-time depth bound `Dynamics.length_extremumStack_le_half` and
     `Dynamics.length_extremumStackTrajectory_le`: $|\Pi_t| \le \lfloor t / 2 \rfloor + 1$.
   - Sharp finite-alphabet bound `Dynamics.two_mul_length_sub_one_le_card_of_fintype`:
     $2|\Pi| - 1 \le |\alpha|$, yielding $|\Pi| \le (|\alpha| - 1)/2 + 1$ and
     $|\Pi_t| \le \min(\lfloor t / 2 \rfloor + 1, \lfloor L / 2 \rfloor + 1)$ on `PreisachGrid L`.

## Main declarations

- `Dynamics.length_step_add_stepOps_le`, `Dynamics.length_add_totalOps_le`,
  `Dynamics.totalOps_le`, `Dynamics.totalOps_le_sub_length`, `Dynamics.totalOps_ofFn_eq_sum`,
  `Dynamics.sum_stepOps_trajectory_le`, `Dynamics.sum_stepOps_trajectory_le_two_mul`:
  amortized $O(1)$ transition complexity.
- `Dynamics.ExtremumStack.topGap`, `Dynamics.two_mul_length_add_topGap_step_le`,
  `Dynamics.two_mul_length_add_topGap_le`, `Dynamics.length_extremumStack_le_half`,
  `Dynamics.length_extremumStackTrajectory_le`: half-time stack depth bounds.
- `Dynamics.two_mul_length_sub_one_le_card_of_fintype`, `Dynamics.length_le_card_of_fintype`,
  `Dynamics.length_le_half_card_of_fintype`, `Dynamics.length_extremumStackTrajectory_grid_le`:
  finite-alphabet and discrete grid depth bounds.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section ComplexityBounds

/-- Potential identity for a single transition: `|(s.step x)| + stepOps(s, x) ≤ |s| + 2`. -/
theorem length_step_add_stepOps_le {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (x : α) :
    (s.step x).length + s.stepOps x ≤ s.length + 2 := by
  rcases lt_trichotomy x s.currentLevel with hlt | rfl | hgt
  · obtain ⟨hrest, hpairs, hops⟩ := ExtremumStack.stepWithOps_of_lt hlt
    have hsplit :
        s.pairs.length =
          (s.pairs.takeWhile (fun p ↦ decide (p.2 < x))).length +
            (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).length := by
      have happ :
          s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) ++
            s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) = s.pairs :=
        List.takeWhile_append_dropWhile
      have hlen := congrArg List.length happ.symm
      exact hlen.trans List.length_append
    have hpos : 0 < (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).length :=
      List.length_pos_of_ne_nil hrest
    simp only [ExtremumStack.length_def, hpairs, hops, List.length_append, List.length_singleton]
    omega
  · simp [ExtremumStack.step_of_eq rfl, ExtremumStack.stepOps_of_eq rfl]
  · obtain ⟨hpairs, hops⟩ := ExtremumStack.stepWithOps_of_gt hgt
    have hle : (s.pairs.takeWhile (fun p ↦ decide (x < p.1))).length ≤ s.pairs.length :=
      (List.takeWhile_prefix _).length_le
    simp only [ExtremumStack.length_def, hpairs, hops, List.length_append, List.length_singleton]
    omega

/-- Amortized operation bound with terminal stack potential:
`|(extremumStack w)| + totalOps(w) ≤ 2 * |w| - 1`. -/
theorem length_add_totalOps_le {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (extremumStack w).length + (extremumStackWithOps w).2 ≤ 2 * w.toList.length - 1 := by
  induction w using NonemptyWord.snocInduction with
  | singleton x => simp
  | snoc w x ih =>
    have hpos : 0 < w.toList.length := w.toList_length_pos
    have hstep := length_step_add_stepOps_le (extremumStack w) x
    simp only [extremumStack_snoc, extremumStackWithOps_snoc, NonemptyWord.toList_snoc,
      List.length_append, List.length_singleton]
    omega

/-- Total transition operations over a nonempty word `w` satisfy `totalOps(w) ≤ 2 * |w| - 1`. -/
theorem totalOps_le {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (extremumStackWithOps w).2 ≤ 2 * w.toList.length - 1 := by
  have h := length_add_totalOps_le w
  omega

/-- Sharp amortized cost bound subtracting final stack growth `|Π(w)| - 1`. -/
theorem totalOps_le_sub_length {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (extremumStackWithOps w).2 ≤ 2 * (w.toList.length - 1) - ((extremumStack w).length - 1) := by
  have h := length_add_totalOps_le w
  have hlen : 0 < (extremumStack w).length := (extremumStack w).length_pos
  have hw : 0 < w.toList.length := w.toList_length_pos
  omega

/-- Total transition operations on `NonemptyWord.ofFn u` equal the sum of per-step operation
costs $\sum_{t=1}^n c_t$ along `extremumStackTrajectory u`. -/
theorem totalOps_ofFn_eq_sum {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    (extremumStackWithOps (NonemptyWord.ofFn u)).2 =
      ∑ t : Fin n, (extremumStackTrajectory u t.castSucc).stepOps (u t.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [NonemptyWord.ofFn_succ, extremumStackWithOps_snoc,
      ih (fun i : Fin (n + 1) ↦ u i.castSucc),
      Fin.sum_univ_castSucc (M := ℕ)
        (fun t : Fin (n + 1) ↦ (extremumStackTrajectory u t.castSucc).stepOps (u t.succ)),
      Fin.succ_last]
    dsimp only
    congr 1
    · refine Finset.sum_congr (M := ℕ) rfl fun t _ ↦ ?_
      have htraj :
          extremumStackTrajectory (fun i : Fin (n + 1) ↦ u i.castSucc) t.castSucc =
            extremumStackTrajectory u t.castSucc.castSucc := by
        rw [← extremumStack_prefix_ofFn, ← extremumStack_prefix_ofFn]
        congr 1
        ext1
        apply List.ext_getElem
        · simp
          omega
        · intro i hi₁ hi₂
          simp only [NonemptyWord.toList_prefix, NonemptyWord.toList_ofFn, List.getElem_take,
            List.getElem_ofFn]
          rfl
      rw [htraj]
      rfl
    · have hlast :
          extremumStack (NonemptyWord.ofFn (fun i : Fin (n + 1) ↦ u i.castSucc)) =
            extremumStackTrajectory u (Fin.last n).castSucc := by
        rw [← extremumStackTrajectory_last, ← extremumStack_prefix_ofFn,
          ← extremumStack_prefix_ofFn]
        congr 1
        ext1
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          simp only [NonemptyWord.toList_prefix, NonemptyWord.toList_ofFn, List.getElem_take,
            List.getElem_ofFn]
          rfl
      rw [hlast]

/-- Sharp trajectory step-cost bound $\sum_{t=1}^n c_t \le 2n - (|\Pi_n| - 1)$. -/
theorem sum_stepOps_trajectory_le {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) :
    (∑ t : Fin n, (extremumStackTrajectory u t.castSucc).stepOps (u t.succ)) ≤
      2 * n - ((extremumStackTrajectory u (Fin.last n)).length - 1) := by
  rw [← totalOps_ofFn_eq_sum u, extremumStackTrajectory_last u]
  simpa using totalOps_le_sub_length (NonemptyWord.ofFn u)

/-- Amortized $O(1)$ per-step bound: $\sum_{t=1}^n c_t \le 2n$. -/
theorem sum_stepOps_trajectory_le_two_mul {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) :
    (∑ t : Fin n, (extremumStackTrajectory u t.castSucc).stepOps (u t.succ)) ≤ 2 * n :=
  (sum_stepOps_trajectory_le u).trans (Nat.sub_le _ _)

/-- Top-gap indicator $\delta(\Pi) \in \{0, 1\}$, equal to `1` iff $M_k > m_k$. -/
def ExtremumStack.topGap {α : Type*} [LinearOrder α] (s : ExtremumStack α) : ℕ :=
  if s.currentLevel < s.topMax then 1 else 0

/-- Definitional expansion of `ExtremumStack.topGap`. -/
theorem ExtremumStack.topGap_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.topGap = if s.currentLevel < s.topMax then 1 else 0 :=
  rfl

/-- Top-gap indicator of `ExtremumStack.singleton x` is `0`. -/
@[simp, grind =]
theorem ExtremumStack.topGap_singleton {α : Type*} [LinearOrder α] (x : α) :
    (ExtremumStack.singleton x).topGap = 0 := by
  simp [topGap]

/-- Top-gap indicator is at most `1`. -/
theorem ExtremumStack.topGap_le_one {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.topGap ≤ 1 := by
  dsimp only [topGap]
  split_ifs <;> omega

private lemma mem_takeWhile {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hpa
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact ih hx
    · simp at hx

private lemma topGap_of_upward_no_pop {α : Type*} [LinearOrder α]
    {s : ExtremumStack α} {x : α} (hx : s.currentLevel < x)
    (hfull : (s.pairs.takeWhile (fun p ↦ decide (x < p.1))).length = s.pairs.length) :
    s.topGap = 1 := by
  have htake : s.pairs.takeWhile (fun p ↦ decide (x < p.1)) = s.pairs :=
    (List.takeWhile_prefix _).eq_of_length hfull
  have hmem : s.topPair ∈ s.pairs.takeWhile (fun p ↦ decide (x < p.1)) := by
    rw [htake]
    exact List.getLast_mem s.nonempty
  have hdec : decide (x < s.topPair.1) = true :=
    @mem_takeWhile (α × α) (fun p ↦ decide (x < p.1)) s.pairs s.topPair hmem
  have hlt : x < s.topPair.1 := decide_eq_true_iff.mp hdec
  have hgap : s.currentLevel < s.topMax := hx.trans hlt
  simp [ExtremumStack.topGap, hgap]

/-- Single-step depth-plus-gap invariant:
`2 * |s.step x| + topGap(s.step x) ≤ 2 * |s| + topGap(s) + 1`. -/
theorem two_mul_length_add_topGap_step_le {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (x : α) :
    2 * (s.step x).length + (s.step x).topGap ≤ 2 * s.length + s.topGap + 1 := by
  rcases lt_trichotomy x s.currentLevel with hlt | rfl | hgt
  · obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt hlt
    have hsplit :
        s.pairs.length =
          (s.pairs.takeWhile (fun p ↦ decide (p.2 < x))).length +
            (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).length := by
      have happ :
          s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) ++
            s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) = s.pairs :=
        List.takeWhile_append_dropWhile
      have hlen := congrArg List.length happ.symm
      exact hlen.trans List.length_append
    have hpos : 0 < (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).length :=
      List.length_pos_of_ne_nil hrest
    have hlen : (s.step x).length ≤ s.length := by
      simp only [ExtremumStack.length_def, hpairs, List.length_append, List.length_singleton]
      omega
    have hgap : (s.step x).topGap ≤ 1 := (s.step x).topGap_le_one
    omega
  · simp
  · obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt hgt
    have hle : (s.pairs.takeWhile (fun p ↦ decide (x < p.1))).length ≤ s.pairs.length :=
      (List.takeWhile_prefix _).length_le
    have hgap_zero : (s.step x).topGap = 0 := by
      simp [ExtremumStack.topGap, ExtremumStack.currentLevel_def, ExtremumStack.topMax_def,
        ExtremumStack.topPair_def, hpairs]
    have hlen : (s.step x).length =
        (s.pairs.takeWhile (fun p ↦ decide (x < p.1))).length + 1 := by
      simp [ExtremumStack.length_def, hpairs]
    rcases eq_or_lt_of_le hle with hfull | hlt_len
    · have hsgap : s.topGap = 1 := topGap_of_upward_no_pop hgt hfull
      rw [hgap_zero, hsgap, hlen, hfull]
      rfl
    · rw [hgap_zero, hlen]
      change 2 * ((s.pairs.takeWhile (fun p ↦ decide (x < p.1))).length + 1) + 0 ≤
        2 * s.pairs.length + s.topGap + 1
      omega

/-- Depth-plus-gap invariant over nonempty words:
`2 * |extremumStack w| + topGap(extremumStack w) ≤ |w| + 1`. -/
theorem two_mul_length_add_topGap_le {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    2 * (extremumStack w).length + (extremumStack w).topGap ≤ w.toList.length + 1 := by
  induction w using NonemptyWord.snocInduction with
  | singleton x => simp
  | snoc w x ih =>
    have hstep := two_mul_length_add_topGap_step_le (extremumStack w) x
    simp only [extremumStack_snoc, NonemptyWord.toList_snoc, List.length_append,
      List.length_singleton]
    omega

/-- Half-length stack depth bound: `|extremumStack w| ≤ (|w| - 1) / 2 + 1`. -/
theorem length_extremumStack_le_half {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (extremumStack w).length ≤ (w.toList.length - 1) / 2 + 1 := by
  have h := two_mul_length_add_topGap_le w
  have hw : 0 < w.toList.length := w.toList_length_pos
  omega

/-- Half-time stack depth bound along a trajectory:
`|(extremumStackTrajectory u t)| ≤ t / 2 + 1`. -/
theorem length_extremumStackTrajectory_le {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) (t : Fin (n + 1)) :
    (extremumStackTrajectory u t).length ≤ t.val / 2 + 1 := by
  rw [← extremumStack_prefix_ofFn]
  have h := length_extremumStack_le_half ((NonemptyWord.ofFn u).«prefix» t.val)
  have hlen : ((NonemptyWord.ofFn u).«prefix» t.val).toList.length = t.val + 1 := by
    simp only [NonemptyWord.toList_prefix, NonemptyWord.toList_ofFn, List.ofFn_succ,
      List.take_succ_cons, List.length_cons, List.length_take, List.length_ofFn,
      Nat.add_right_cancel_iff, inf_eq_left]
    exact Nat.le_of_lt_succ t.isLt
  rw [hlen] at h
  simpa using h

/-- Sharp finite-alphabet bound: the alternating chain $M_1 > \dots > M_k \ge m_k > \dots > m_1$
exhibits `2 * s.length - 1` distinct elements in `α`, so `2 * s.length - 1 ≤ Fintype.card α`. -/
theorem two_mul_length_sub_one_le_card_of_fintype {α : Type*} [LinearOrder α] [Fintype α]
    (s : ExtremumStack α) :
    2 * s.length - 1 ≤ Fintype.card α := by
  let elems : List α := s.pairs.map Prod.fst ++ s.pairs.dropLast.reverse.map Prod.snd
  have hfst : (s.pairs.map Prod.fst).IsChain (fun a b : α ↦ b < a) :=
    (List.isChain_map Prod.fst).mpr s.chain_fst
  have hsnd : (s.pairs.dropLast.reverse.map Prod.snd).IsChain (fun a b : α ↦ b < a) := by
    rw [List.isChain_map]
    exact List.isChain_reverse.mpr s.chain_snd.dropLast
  have hchain : elems.IsChain (fun a b : α ↦ b < a) := by
    rcases hdl : s.pairs.dropLast with - | ⟨d₀, ds⟩
    · simp [elems, hdl, hfst]
    · have hne_dl : s.pairs.dropLast ≠ [] := by rw [hdl]; exact List.cons_ne_nil d₀ ds
      let prev := s.pairs.dropLast.getLast hne_dl
      have hdl_eq : s.pairs.dropLast = s.pairs.dropLast.dropLast ++ [prev] :=
        (List.dropLast_append_getLast hne_dl).symm
      have hsplit : s.pairs = s.pairs.dropLast ++ [s.topPair] :=
        (List.dropLast_append_getLast s.nonempty).symm
      have hfst_last : (s.pairs.map Prod.fst).getLast? = some s.topMax := by
        conv_lhs => rw [hsplit]
        simp [ExtremumStack.topMax_def]
      have hsnd_head : (s.pairs.dropLast.reverse.map Prod.snd).head? = some prev.2 := by
        conv_lhs => rw [hdl_eq]
        simp
      refine hfst.append hsnd fun a ha b hb ↦ ?_
      rw [hfst_last, Option.mem_some_iff] at ha
      rw [hsnd_head, Option.mem_some_iff] at hb
      subst ha hb
      have hlt : prev.2 < s.currentLevel :=
        s.chain_snd.rel_getLast_dropLast hne_dl
      exact hlt.trans_le s.currentLevel_le_topMax
  have : IsTrans α (fun a b : α ↦ b < a) := ⟨fun _ _ _ hab hbc ↦ lt_trans hbc hab⟩
  have hnodup : elems.Nodup := hchain.pairwise.nodup
  have hcard := hnodup.length_le_card
  have hlen_pos : 0 < s.pairs.length := s.length_pos
  have hlen_elems : elems.length = 2 * s.length - 1 := by
    simp [elems, ExtremumStack.length_def]
    omega
  omega

/-- Finite-alphabet bound on stack depth: `s.length ≤ Fintype.card α`. -/
theorem length_le_card_of_fintype {α : Type*} [LinearOrder α] [Fintype α]
    (s : ExtremumStack α) :
    s.length ≤ Fintype.card α := by
  have h := two_mul_length_sub_one_le_card_of_fintype s
  have hpos := s.length_pos
  omega

/-- Half-cardinality bound on stack depth over a finite alphabet:
`s.length ≤ (Fintype.card α - 1) / 2 + 1`. -/
theorem length_le_half_card_of_fintype {α : Type*} [LinearOrder α] [Fintype α]
    (s : ExtremumStack α) :
    s.length ≤ (Fintype.card α - 1) / 2 + 1 := by
  have h := two_mul_length_sub_one_le_card_of_fintype s
  have hpos := s.length_pos
  omega

/-- Combined time-and-grid stack depth bound on `PreisachGrid L`:
`|(extremumStackTrajectory u t)| ≤ min (t / 2 + 1) (L / 2 + 1)`. -/
theorem length_extremumStackTrajectory_grid_le {L n : ℕ}
    (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)) :
    (extremumStackTrajectory u t).length ≤ min (t.val / 2 + 1) (L / 2 + 1) := by
  refine le_min (length_extremumStackTrajectory_le u t) ?_
  have hgrid := length_le_half_card_of_fintype (extremumStackTrajectory u t)
  rwa [PreisachGrid.card_preisachGrid, Nat.add_sub_cancel] at hgrid

end ComplexityBounds

end Dynamics

end
