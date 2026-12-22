module

public import PaperLib.Computability.Complexity.EdmondsMatching.Grow
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set

/-!
# Edmonds' Maximum Weight Matching Algorithm: Shrink (Case 3b)

This module proves invariant preservation and strict phase-potential progress for `shrinkStep`
(Case 3b of Edmonds' primal-dual blossom algorithm: contracting an odd cycle formed by a tight
EVEN--EVEN edge within a single alternating tree into a fresh zero-dual EVEN surface blossom).

## Main results

* `PaperLib.Complexity.Edmonds.shrinkStep_inv`: `shrinkStep` preserves `EdmondsInv` (advancing `k`
  to `k + 1`), preserves `st.matching`, increments `st.nextBid`, and strictly increases
  `phasePotential`.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
-/

public section

namespace PaperLib.Complexity.Edmonds

private theorem getElem_idx_eq {α : Type*} {l : List α} {i j : ℕ}
    {hi : i < l.length} {hj : j < l.length} (h : i = j) : l[i] = l[j] := by
  subst h; rfl

private theorem if_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem if_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]
/-! ### Case 3b: `shrinkStep_inv` -/

private theorem blossomDualSum_append_zero (blossoms : List Blossom) {B : Blossom} (hz : B.z = 0)
    (u v : ℕ) :
    blossomDualSum (blossoms ++ [B]) u v = blossomDualSum blossoms u v := by
  simp_rw [blossomDualSum_eq]
  rw [List.filter_append, List.map_append, List.sum_append]
  simp only [List.filter_cons, List.filter_nil]
  cases decide (u ∈ B.members) && decide (v ∈ B.members) <;> simp [hz]

private theorem membersOf_append_ne (N : ℕ) (blossoms : List Blossom) {B : Blossom} {c : ℕ}
    (hne : c ≠ B.bid) :
    membersOf N (blossoms ++ [B]) c = membersOf N blossoms c := by
  simp_rw [membersOf_eq]
  split_ifs
  · rfl
  · rw [List.find?_append]
    cases blossoms.find? fun B' => B'.bid == c with
    | some _ => rfl
    | none => simp [beq_eq_false_iff_ne.mpr hne.symm]

private theorem pathFromRoot_prefix_eq_of_eq {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) {tp tq : TreeNode} (htp : tp ∈ st.tree) (htq : tq ∈ st.tree) :
    let pathP := pathFromRoot N st.tree tp.pid
    let pathQ := pathFromRoot N st.tree tq.pid
    ∀ i j (hi : i < pathP.length) (hj : j < pathQ.length),
      pathP[i] = pathQ[j] → i = j ∧ ∀ t (ht1 : t < pathP.length) (ht2 : t < pathQ.length),
        t ≤ i → pathP[t] = pathQ[t] := by
  dsimp only
  have hP := hT.pathFromRoot_spec htp; dsimp only at hP
  have hQ := hT.pathFromRoot_spec htq; dsimp only at hQ
  set pathP := pathFromRoot N st.tree tp.pid
  set pathQ := pathFromRoot N st.tree tq.pid
  intro i
  induction i with
  | zero =>
    intro j hi hj heq
    obtain ⟨t1, ht1_m, ht1_pid, _, ht1_par, _⟩ := hP.2.2.2.2.2.2 0 hi
    obtain ⟨t2, ht2_m, ht2_pid, _, _, ht2_par⟩ := hQ.2.2.2.2.2.2 j hj
    have hteq : t1 = t2 := hT.eq_of_pid_eq ht1_m ht2_m (ht1_pid.trans (heq.trans ht2_pid.symm))
    have hj0 : j = 0 := by
      by_contra hpos
      have h1 := ht1_par rfl
      have h2 := ht2_par (by omega)
      rw [hteq] at h1; rw [h1] at h2; cases h2
    subst hj0
    exact ⟨rfl, fun t ht1 ht2 ht => by
      obtain rfl : t = 0 := by omega
      exact heq⟩
  | succ i' ih =>
    intro j hi hj heq
    obtain ⟨t1, ht1_m, ht1_pid, _, _, ht1_par⟩ := hP.2.2.2.2.2.2 (i' + 1) hi
    obtain ⟨t2, ht2_m, ht2_pid, _, ht2_par0, ht2_par⟩ := hQ.2.2.2.2.2.2 j hj
    have hteq : t1 = t2 := hT.eq_of_pid_eq ht1_m ht2_m (ht1_pid.trans (heq.trans ht2_pid.symm))
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      have h1 := ht1_par (by omega)
      have h2 := ht2_par0 hj0
      rw [hteq] at h1; rw [h2] at h1; cases h1
    have hpar1 : t1.parent = some (pathP[i']'(by omega)) := by
      dsimp only [pathP]; rw [ht1_par (by omega)]; rfl
    have hpar2 : t2.parent = some (pathQ[j - 1]'(by omega)) := ht2_par hj_pos
    rw [hteq] at hpar1
    have hprev := Option.some.inj (hpar1.symm.trans hpar2)
    obtain ⟨hij', hall⟩ := ih (j - 1) (by omega) (by omega) hprev
    have hij : i' + 1 = j := by omega
    refine ⟨hij, fun t ht1 ht2 ht => ?_⟩
    by_cases hlt : t ≤ i'
    · exact hall t ht1 ht2 hlt
    · have hte : t = i' + 1 := by omega
      subst hte
      exact heq.trans (getElem_idx_eq hij.symm)

private theorem shrinkStep_blossomInv {N : ℕ} {W : List ℤ} {T : ℕ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hM : IsMatchingList N st.matching)
    (hB : BlossomInv N W st) (hT : TreeInv N W st) (hnext_ge : N ≤ st.nextBid)
    {u v : ℕ} (hu : u < N) (hv : v < N) (hsk_uv : slack N W st u v = 0)
    {tp tq : TreeNode} (htp : tp ∈ st.tree) (htq : tq ∈ st.tree)
    (hp_even : tp.isOdd = false) (hq_even : tq.isOdd = false)
    (hp_pid : tp.pid = surface st.blossoms u) (hq_pid : tq.pid = surface st.blossoms v)
    (hne_pq : tp.pid ≠ tq.pid) (hroot_eq : tp.root = tq.root) :
    let st' := shrinkStep N st u v tp.pid tq.pid
    let pathP := pathFromRoot N st.tree tp.pid
    let pathQ := pathFromRoot N st.tree tq.pid
    let cp := commonPrefixLen pathP pathQ
    let armP := pathP.drop (cp - 1)
    let armQ := pathQ.drop (cp - 1)
    let cyc := armP ++ (armQ.drop 1).reverse
    cyc.Nodup ∧ 3 ≤ cyc.length ∧ cyc.length % 2 = 1 ∧
    (∀ c ∈ cyc, ∃ tx ∈ st.tree, tx.pid = c ∧ tx.root = tp.root) ∧
    BlossomInv N W st' := by
  dsimp only
  have hP := hT.pathFromRoot_spec htp; dsimp only at hP
  have hQ := hT.pathFromRoot_spec htq; dsimp only at hQ
  obtain ⟨hcp_odd, hP_odd, hQ_odd⟩ := hT.lca_isEven hM hB htp htq hp_even hq_even hroot_eq
  set pathP := pathFromRoot N st.tree tp.pid
  set pathQ := pathFromRoot N st.tree tq.pid
  have hP_len_eq : (pathFromRoot N st.tree tp.pid).length = pathP.length := rfl
  have hQ_len_eq : (pathFromRoot N st.tree tq.pid).length = pathQ.length := rfl
  have hP_pos : 0 < pathP.length := List.length_pos_of_ne_nil hP.1
  have hQ_pos : 0 < pathQ.length := List.length_pos_of_ne_nil hQ.1
  have hhead : pathP[0] = pathQ[0] := by
    have h1 : pathP.head? = some pathP[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hP_pos]
    have h2 : pathQ.head? = some pathQ[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hQ_pos]
    exact Option.some.inj
      (h1.symm.trans (hP.2.2.2.1.trans (hroot_eq ▸ hQ.2.2.2.1.symm) |>.trans h2))
  set cp := commonPrefixLen pathP pathQ
  obtain ⟨hcp1, hcpP, hcpQ, hcp_eq, hcp_ne⟩ := commonPrefixLen_spec hP_pos hQ_pos hhead
  set armP := pathP.drop (cp - 1)
  set armQ := pathQ.drop (cp - 1)
  set revQ := (armQ.drop 1).reverse
  set cyc := armP ++ revQ
  have harmP_len : armP.length = pathP.length - (cp - 1) := List.length_drop
  have harmQ_len : armQ.length = pathQ.length - (cp - 1) := List.length_drop
  have hrevQ_len : revQ.length = pathQ.length - cp := by
    simp [revQ, armQ]; omega
  have hcyc_len : cyc.length = (pathP.length - (cp - 1)) + (pathQ.length - cp) := by
    simp [cyc, harmP_len, hrevQ_len]
  have hnot_both_end : ¬(pathP.length = cp ∧ pathQ.length = cp) := by
    rintro ⟨h1, h2⟩
    have hlastP : pathP[cp - 1]'(by omega) = tp.pid := by
      have : pathP.getLast? = some tp.pid := hP.2.2.2.2.1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      exact (getElem_idx_eq (by omega)).trans this
    have hlastQ : pathQ[cp - 1]'(by omega) = tq.pid := by
      have : pathQ.getLast? = some tq.pid := hQ.2.2.2.2.1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      exact (getElem_idx_eq (by omega)).trans this
    have heq := hcp_eq (cp - 1) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
    exact hne_pq (hlastP.symm.trans (heq.trans hlastQ))
  have hcyc_ge3 : 3 ≤ cyc.length := by omega
  have hcyc_odd : cyc.length % 2 = 1 := by omega
  have hcyc_nd : cyc.Nodup := by
    rw [List.nodup_append]
    refine ⟨hP.2.1.drop, List.nodup_reverse.mpr hQ.2.1.drop.drop, fun x hxP y hyQ hxy => ?_⟩
    subst hxy
    rw [List.mem_reverse] at hyQ
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hxP
    obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hyQ
    simp only [armP, List.getElem_drop] at hxi
    simp only [armQ, List.getElem_drop] at hxj
    have hi' : cp - 1 + i < pathP.length := by simp [armP] at hi; omega
    have hj' : cp - 1 + (1 + j) < pathQ.length := by simp [armQ] at hj; omega
    have heq_pq : pathP[cp - 1 + i]'hi' = pathQ[cp - 1 + (1 + j)]'hj' := hxi.trans hxj.symm
    obtain ⟨hij, hall⟩ := pathFromRoot_prefix_eq_of_eq hT htp htq _ _ hi' hj' heq_pq
    have hcp_ltP : cp < pathP.length := by omega
    have hcp_ltQ : cp < pathQ.length := by omega
    have heq_cp := hall cp hcp_ltP hcp_ltQ (by omega)
    have hne_cp := hcp_ne hcp_ltP hcp_ltQ
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hcp_ltP,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hcp_ltQ] at hne_cp
    exact hne_cp heq_cp
  have hcyc_tree : ∀ c ∈ cyc, ∃ tx ∈ st.tree, tx.pid = c ∧ tx.root = tp.root := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hP.2.2.2.2.2.1 c (List.mem_of_mem_drop h1)
    · rw [List.mem_reverse] at h2
      obtain ⟨tx, htx_m, htx_pid, htx_r⟩ :=
        hQ.2.2.2.2.2.1 c (List.mem_of_mem_drop (List.mem_of_mem_drop h2))
      exact ⟨tx, htx_m, htx_pid, htx_r.trans hroot_eq.symm⟩
  have hcyc_surf : ∀ c ∈ cyc, ∃ w < N, surface st.blossoms w = c := fun c hc => by
    obtain ⟨tx, htx_m, htx_pid, _⟩ := hcyc_tree c hc
    exact htx_pid ▸ hT.2.1 tx htx_m
  have hcyc_disj : ∀ i (hi : i < cyc.length), ∀ j (hj : j < cyc.length), i ≠ j →
      ∀ w, w ∈ membersOf N st.blossoms (cyc.getD i 0) →
        w ∉ membersOf N st.blossoms (cyc.getD j 0) := by
    intro i hi j hj hij w hw1 hw2
    have hci : cyc.getD i 0 ∈ cyc := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hcj : cyc.getD j 0 ∈ cyc := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    obtain ⟨wi, hwi, hsi⟩ := hcyc_surf _ hci
    obtain ⟨wj, hwj, hsj⟩ := hcyc_surf _ hcj
    have h1 := (hB.surface_eq_of_mem_surface hwi (hsi.symm ▸ hw1)).trans hsi
    have h2 := (hB.surface_eq_of_mem_surface hwj (hsj.symm ▸ hw2)).trans hsj
    have hceq : cyc[i] = cyc[j] := by
      rw [← List.getD_eq_getElem _ _ hi, ← List.getD_eq_getElem _ _ hj]; exact h1.symm.trans h2
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcyc_nd)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hceq)
    exact hij (by simpa using this)
  set newBid := st.nextBid
  set edgesP := (armP.drop 1).map fun x =>
    swapPair ((treeNode? st.tree x).elim (0, 0) TreeNode.parentEdge)
  set edgesQ := revQ.map fun x => (treeNode? st.tree x).elim (0, 0) TreeNode.parentEdge
  set cycEdges := edgesP ++ [(u, v)] ++ edgesQ
  set mems := cyc.flatMap fun c => membersOf N st.blossoms c
  set newB : Blossom := ⟨newBid, mems, cyc, cycEdges, 0⟩
  set st' := shrinkStep N st u v tp.pid tq.pid
  have hB'_eq : st'.blossoms = st.blossoms ++ [newB] := rfl
  have hslack : ∀ x y, slack N W st' x y = slack N W st x y := fun x y => by
    simp_rw [slack_eq]
    change st.y.getD x 0 + st.y.getD y 0 + blossomDualSum (st.blossoms ++ [newB]) x y -
      wGet N W x y = _
    rw [blossomDualSum_append_zero _ rfl]
  have hlt_next : ∀ c ∈ cyc, c < newBid := by
    intro c hc
    obtain ⟨w, hw, hsw⟩ := hcyc_surf c hc
    rcases hsw ▸ hB.surface_lt_or_mem hw with hlt | ⟨B', hB', hB'b⟩
    · omega
    · rw [← hB'b]; exact (hB.1 B' hB').2
  have hmems_nd : mems.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨w, hw, hsw⟩ := hcyc_surf c hc
      exact (hB.membersOf_nodup_and_lt (hsw ▸ hB.surface_lt_or_mem hw)).1
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx1 hx2
      exact hcyc_disj i hi j hj (Nat.ne_of_lt hij) x
        (by rwa [List.getD_eq_getElem _ _ hi]) (by rwa [List.getD_eq_getElem _ _ hj])
  have hmems_lt : ∀ w ∈ mems, w < N := by
    intro w hw
    obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.mp hw
    obtain ⟨w0, hw0, hsw0⟩ := hcyc_surf c hc
    exact (hB.membersOf_nodup_and_lt (hsw0 ▸ hB.surface_lt_or_mem hw0)).2.1 w hwc
  have hmems_len : 3 ≤ mems.length ∧ mems.length % 2 = 1 := by
    have hsum : mems.length = (cyc.map fun c => (membersOf N st.blossoms c).length).sum := by
      simp [mems, List.length_flatMap]
    have hodd_each : ∀ c ∈ cyc, 1 ≤ (membersOf N st.blossoms c).length ∧
        (membersOf N st.blossoms c).length % 2 = 1 := by
      intro c hc
      obtain ⟨w, hw, hsw⟩ := hcyc_surf c hc
      rcases hsw ▸ hB.surface_lt_or_mem hw with hlt | ⟨B', hB', hB'b⟩
      · simp [membersOf_eq, hlt]
      · rw [← hB'b, hB.membersOf_blossom hB']
        have := hB.2.2.1 B' hB'; omega
    have haux : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ (membersOf N st.blossoms c).length ∧
          (membersOf N st.blossoms c).length % 2 = 1) →
        l.length ≤ (l.map fun c => (membersOf N st.blossoms c).length).sum ∧
        (l.map fun c => (membersOf N st.blossoms c).length).sum % 2 = l.length % 2 := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have ha := hl a List.mem_cons_self
        have iht := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have := haux cyc hodd_each
    omega
  have hce_len : cycEdges.length = cyc.length := by
    simp [cycEdges, edgesP, edgesQ, harmP_len, hrevQ_len, hcyc_len]; omega
  -- Helper: check each cycle edge `j < cyc.length`
  have hce_spec : ∀ j (hj : j < cyc.length),
      let e := cycEdges.getD j (0, 0)
      e.1 ∈ membersOf N st.blossoms (cyc.getD j 0) ∧
      e.2 ∈ membersOf N st.blossoms (cyc.getD ((j + 1) % cyc.length) 0) ∧
      slack N W st e.1 e.2 = 0 ∧
      (j % 2 = 1 → canonEdge e.1 e.2 ∈ st.matching) := by
    intro j hj
    set a2 := pathP.length - cp with ha2_def
    have hedgesP_len : edgesP.length = a2 := by simp [edgesP, armP, ha2_def]; omega
    have hcyc_eq : ∀ k (hk : k < cyc.length),
        cyc.getD k 0 = if hkP : k < armP.length then pathP[cp - 1 + k]'(by omega)
          else pathQ[pathQ.length - 1 - (k - armP.length)]'(by omega) := by
      intro k hk
      rw [List.getD_eq_getElem _ _ hk]
      by_cases hkP : k < armP.length
      · simp only [cyc, List.getElem_append_left hkP, armP, List.getElem_drop, hkP, ↓reduceDIte]
      · simp only [cyc, List.getElem_append_right (Nat.le_of_not_lt hkP), hkP, ↓reduceDIte, revQ,
          List.getElem_reverse, armQ, List.getElem_drop]
        exact getElem_idx_eq (by simp [armQ, harmP_len] at *; omega)
    by_cases hjP : j < a2
    · -- Case A: `j < edgesP.length`
      have he_eq : cycEdges.getD j (0, 0) =
          swapPair ((treeNode? st.tree (pathP[cp + j]'(by omega))).elim (0, 0)
            TreeNode.parentEdge) := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        dsimp only [cycEdges]
        rw [List.getElem_append_left (by rw [List.length_append, hedgesP_len]; simp; omega),
          List.getElem_append_left (by omega)]
        simp only [edgesP, List.getElem_map, armP, List.getElem_drop]
        exact congrArg (fun x => swapPair ((treeNode? st.tree x).elim (0, 0) TreeNode.parentEdge))
          (getElem_idx_eq (by omega))
      have hc1 : cyc.getD j 0 = pathP[cp - 1 + j]'(by omega) := by
        rw [hcyc_eq j hj]; simp [harmP_len, show j < pathP.length - (cp - 1) by omega]
      have hmod : (j + 1) % cyc.length = j + 1 := Nat.mod_eq_of_lt (by omega)
      have hc2 : cyc.getD ((j + 1) % cyc.length) 0 = pathP[cp + j]'(by omega) := by
        rw [hmod, hcyc_eq (j + 1) (by omega)]
        simp only [harmP_len, show j + 1 < pathP.length - (cp - 1) by omega, ↓reduceDIte]
        exact getElem_idx_eq (by omega)
      obtain ⟨tx, htx_m, htx_pid, htx_odd, _, htx_par⟩ := hP.2.2.2.2.2.2 (cp + j) (by omega)
      have hpar : tx.parent = some (pathP[cp - 1 + j]'(by omega)) := by
        rw [htx_par (by omega)]; congr 1; exact getElem_idx_eq (by omega)
      obtain ⟨tpar, htpar_m, htpar_pid, _, _, he1, he2, hsk, heM⟩ :=
        hT.2.2.2.2.1 tx htx_m _ hpar
      have hfind : treeNode? st.tree (pathP[cp + j]'(by omega)) = some tx := by
        rw [← htx_pid]; exact hT.treeNode?_eq_some_of_mem htx_m
      have hpe : cycEdges.getD j (0, 0) = (tx.parentEdge.2, tx.parentEdge.1) := by
        rw [he_eq, hfind]; rfl
      have hlt1 : tx.parentEdge.1 < N := by
        obtain ⟨w, hw, hs⟩ := hT.2.1 tx htx_m
        exact (hB.membersOf_nodup_and_lt (hs ▸ hB.surface_lt_or_mem hw)).2.1 _ he1
      have hlt2 : tx.parentEdge.2 < N := by
        obtain ⟨w, hw, hs⟩ := hT.2.1 tpar htpar_m
        exact (hB.membersOf_nodup_and_lt (hs ▸ hB.surface_lt_or_mem hw)).2.1 _
          (htpar_pid.symm ▸ he2)
      rw [hpe, hc1, hc2]
      refine ⟨he2, htx_pid ▸ he1, (slack_comm hW st hlt2 hlt1).trans hsk, fun hodd => ?_⟩
      have hev : tx.isOdd = false := by rw [htx_odd]; simp; omega
      exact canonEdge_comm _ _ ▸ heM hev
    · by_cases hjeq : j = a2
      · -- Case B: bridging edge `(u, v)` at `j = a2`
        have he_eq : cycEdges.getD j (0, 0) = (u, v) := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          dsimp only [cycEdges]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by omega)]
          simp [hedgesP_len, hjeq]
        have hc1 : cyc.getD j 0 = tp.pid := by
          rw [hcyc_eq j hj]
          simp only [harmP_len, show j < pathP.length - (cp - 1) by omega, ↓reduceDIte]
          have := hP.2.2.2.2.1
          rw [List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (show pathP.length - 1 < pathP.length by omega),
            Option.some.injEq] at this
          exact (getElem_idx_eq (by omega)).trans this
        have hc2 : cyc.getD ((j + 1) % cyc.length) 0 = tq.pid := by
          by_cases hb0 : pathQ.length = cp
          · have hmod : (j + 1) % cyc.length = 0 := by
              rw [show j + 1 = cyc.length by omega, Nat.mod_self]
            rw [hmod, hcyc_eq 0 (by omega)]
            simp only [harmP_len, show 0 < pathP.length - (cp - 1) by omega, ↓reduceDIte]
            have hcp_l := hcp_eq (cp - 1) (by omega)
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hcp_l
            have := hQ.2.2.2.2.1
            rw [List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (show pathQ.length - 1 < pathQ.length by omega),
              Option.some.injEq] at this
            exact (getElem_idx_eq (by omega)).trans
              (hcp_l.trans ((getElem_idx_eq (by omega)).trans this))
          · have hmod : (j + 1) % cyc.length = j + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod, hcyc_eq (j + 1) (by omega)]
            simp only [harmP_len, show ¬(j + 1 < pathP.length - (cp - 1)) by omega, ↓reduceDIte]
            have := hQ.2.2.2.2.1
            rw [List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (show pathQ.length - 1 < pathQ.length by omega),
              Option.some.injEq] at this
            exact (getElem_idx_eq (by omega)).trans this
        rw [he_eq, hc1, hc2, hp_pid, hq_pid]
        exact ⟨hB.mem_membersOf_surface hu, hB.mem_membersOf_surface hv, hsk_uv,
          fun hodd => by omega⟩
      · -- Case C: `a2 + 1 ≤ j < cyc.length` (`edgesQ`)
        set r := j - (a2 + 1) with hr_def
        have hr_lt : r < revQ.length := by omega
        have he_eq : cycEdges.getD j (0, 0) =
            (treeNode? st.tree (pathQ[pathQ.length - 1 - r]'(by omega))).elim (0, 0)
              TreeNode.parentEdge := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          dsimp only [cycEdges]
          rw [List.getElem_append_right (by simp [hedgesP_len]; omega)]
          simp only [edgesQ, List.getElem_map, List.length_append, List.length_singleton,
            hedgesP_len, revQ, List.getElem_reverse, armQ, List.getElem_drop]
          exact congrArg (fun x => (treeNode? st.tree x).elim (0, 0) TreeNode.parentEdge)
            (getElem_idx_eq (by simp [armQ] at *; omega))
        have hc1 : cyc.getD j 0 = pathQ[pathQ.length - 1 - r]'(by omega) := by
          rw [hcyc_eq j hj]
          simp only [harmP_len, show ¬(j < pathP.length - (cp - 1)) by omega, ↓reduceDIte]
          exact getElem_idx_eq (by omega)
        have hc2 : cyc.getD ((j + 1) % cyc.length) 0 =
            pathQ[pathQ.length - 1 - r - 1]'(by omega) := by
          by_cases hlast : j + 1 = cyc.length
          · rw [hlast, Nat.mod_self, hcyc_eq 0 (by omega)]
            simp only [harmP_len, show 0 < pathP.length - (cp - 1) by omega, ↓reduceDIte]
            have hcp_l := hcp_eq (cp - 1) (by omega)
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hcp_l
            exact (getElem_idx_eq (by omega)).trans
              (hcp_l.trans (getElem_idx_eq (by omega)))
          · have hmod : (j + 1) % cyc.length = j + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod, hcyc_eq (j + 1) (by omega)]
            simp only [harmP_len, show ¬(j + 1 < pathP.length - (cp - 1)) by omega, ↓reduceDIte]
            exact getElem_idx_eq (by omega)
        obtain ⟨tx, htx_m, htx_pid, htx_odd, _, htx_par⟩ :=
          hQ.2.2.2.2.2.2 (pathQ.length - 1 - r) (by omega)
        have hpar := htx_par (by omega)
        obtain ⟨_, _, _, _, _, he1, he2, hsk, heM⟩ := hT.2.2.2.2.1 tx htx_m _ hpar
        have hfind : treeNode? st.tree (pathQ[pathQ.length - 1 - r]'(by omega)) = some tx := by
          rw [← htx_pid]; exact hT.treeNode?_eq_some_of_mem htx_m
        have hpe : cycEdges.getD j (0, 0) = tx.parentEdge := by rw [he_eq, hfind]; rfl
        rw [hpe, hc1, hc2]
        refine ⟨htx_pid ▸ he1, he2, hsk, fun hodd => ?_⟩
        have hev : tx.isOdd = false := by rw [htx_odd]; simp; omega
        exact heM hev
  -- Now assemble `BlossomInv N W st'`:
  have hnewBid_def : newBid = st.nextBid := rfl
  refine ⟨hcyc_nd, hcyc_ge3, hcyc_odd, hcyc_tree, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `N ≤ B'.bid < st'.nextBid`
    intro B' hB'
    rw [hB'_eq, List.mem_append, List.mem_singleton] at hB'
    rcases hB' with hold | rfl
    · have := hB.1 B' hold; change N ≤ B'.bid ∧ B'.bid < newBid + 1; omega
    · change N ≤ newBid ∧ newBid < newBid + 1; omega
  · -- 2. `(st'.blossoms.map Blossom.bid).Nodup`
    rw [hB'_eq, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hB.2.1, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb; subst hb; subst hab
    obtain ⟨B', hB', hbid⟩ := List.mem_map.mp ha
    change B'.bid = newBid at hbid
    have := (hB.1 B' hB').2; omega
  · -- 3. `members` specs
    intro B' hB'
    rw [hB'_eq, List.mem_append, List.mem_singleton] at hB'
    rcases hB' with hold | rfl
    · exact hB.2.2.1 B' hold
    · exact ⟨hmems_nd, hmems_lt, hmems_len.1, hmems_len.2⟩
  · -- 4. Cycle specs for every `idx < st'.blossoms.length`
    intro idx hidx
    rw [hB'_eq, List.length_append, List.length_singleton] at hidx
    by_cases hlt : idx < st.blossoms.length
    · have hget : st'.blossoms[idx]'(by rw [hB'_eq]; simp; omega) = st.blossoms[idx]'hlt := by
        simp [hB'_eq, List.getElem_append_left hlt]
      have hcy := hB.2.2.2.1 idx hlt
      have hmem_c : ∀ c ∈ st.blossoms[idx].cycle,
          membersOf N st'.blossoms c = membersOf N st.blossoms c := fun c hc => by
        refine membersOf_append_ne N st.blossoms ?_
        rcases hcy.2.2.2.2.1 c hc with h | ⟨k, hki, hkb⟩
        · change c ≠ newBid; omega
        · have := (hB.1 _ (List.getElem_mem (hki.trans hlt))).2; change c ≠ newBid; omega
      simp only [hget]
      refine ⟨hcy.1, hcy.2.1, hcy.2.2.1, hcy.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases hcy.2.2.2.2.1 c hc with h | ⟨k, hki, hkb⟩
        · exact Or.inl h
        · exact Or.inr ⟨k, hki, by simp [hB'_eq, List.getElem_append_left (hki.trans hlt), hkb]⟩
      · intro i hi j hj hij w hw1 hw2
        have hci : st.blossoms[idx].cycle.getD i 0 ∈ st.blossoms[idx].cycle := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        have hcj : st.blossoms[idx].cycle.getD j 0 ∈ st.blossoms[idx].cycle := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        rw [hmem_c _ hci] at hw1; rw [hmem_c _ hcj] at hw2
        exact hcy.2.2.2.2.2.1 i hi j hj hij w hw1 hw2
      · intro w
        rw [hcy.2.2.2.2.2.2.1 w]
        exact exists_congr fun c => and_congr_right fun hc => by rw [hmem_c c hc]
      · intro j hj
        have hcj1 : st.blossoms[idx].cycle.getD j 0 ∈ st.blossoms[idx].cycle := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hcj2 : st.blossoms[idx].cycle.getD ((j + 1) % st.blossoms[idx].cycle.length) 0 ∈
            st.blossoms[idx].cycle := by
          rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
        rw [hmem_c _ hcj1, hmem_c _ hcj2, hslack]
        exact hcy.2.2.2.2.2.2.2 j hj
    · have hidx_eq : idx = st.blossoms.length := by omega
      have hget : st'.blossoms[idx]'(by rw [hB'_eq]; simp; omega) = newB := by
        simp [hB'_eq, hidx_eq]
      have hmem_c : ∀ c ∈ cyc, membersOf N st'.blossoms c = membersOf N st.blossoms c :=
        fun c hc => membersOf_append_ne N st.blossoms (Nat.ne_of_lt (hlt_next c hc))
      simp only [hget]
      refine ⟨hcyc_nd, hcyc_ge3, hcyc_odd, hce_len, ?_, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨w, hw, hsw⟩ := hcyc_surf c hc
        rcases hsw ▸ hB.surface_lt_or_mem hw with h | ⟨B', hB', hB'b⟩
        · exact Or.inl h
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB'
          exact Or.inr ⟨k, by omega, by simp [hB'_eq, List.getElem_append_left hk, hB'b]⟩
      · intro i hi j hj hij w hw1 hw2
        have hci : cyc.getD i 0 ∈ cyc := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        have hcj : cyc.getD j 0 ∈ cyc := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        rw [hmem_c _ hci] at hw1; rw [hmem_c _ hcj] at hw2
        exact hcyc_disj i hi j hj hij w hw1 hw2
      · intro w
        change w ∈ cyc.flatMap (fun c => membersOf N st.blossoms c) ↔ _
        rw [List.mem_flatMap]
        exact exists_congr fun c => and_congr_right fun hc => by rw [hmem_c c hc]
      · intro j hj
        have hcj1 : cyc.getD j 0 ∈ cyc := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hcj2 : cyc.getD ((j + 1) % cyc.length) 0 ∈ cyc := by
          rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
        rw [hmem_c _ hcj1, hmem_c _ hcj2, hslack]
        exact hce_spec j hj
  · -- 5. Disjoint parent cycles (`c ∈ cyc` was surface, so not in any old cycle)
    intro i hi j hj hij c hci hcj
    have hnot_old : ∀ c ∈ cyc, ∀ k (hk : k < st.blossoms.length), c ∉ st.blossoms[k].cycle := by
      intro c hc k hk hck
      obtain ⟨w, hw, hsw⟩ := hcyc_surf c hc
      have hspec := hB.surfaceBlossom?_spec w
      cases hs : surfaceBlossom? st.blossoms w with
      | none =>
        rw [hs] at hspec
        have hcw : c = w := hsw.symm.trans hspec.2
        rw [hcw] at hck
        have hw_mem := hB.mem_members_of_child hk hck (v := w) (by simp [membersOf_eq, hw])
        exact hspec.1 _ (List.getElem_mem hk) hw_mem
      | some B0 =>
        rw [hs] at hspec
        have hcB0 : c = B0.bid := hsw.symm.trans hspec.2.2.1
        exact hspec.2.2.2.2 _ (List.getElem_mem hk) (hcB0 ▸ hck)
    rw [hB'_eq, List.length_append, List.length_singleton] at hi hj
    by_cases hi' : i < st.blossoms.length
    · by_cases hj' : j < st.blossoms.length
      · simp only [hB'_eq, List.getElem_append_left hi', List.getElem_append_left hj'] at hci hcj
        exact hB.2.2.2.2 i hi' j hj' hij c hci hcj
      · have hjeq : j = st.blossoms.length := by omega
        simp only [hB'_eq, List.getElem_append_left hi', hjeq, List.getElem_append_right le_rfl,
          Nat.sub_self, List.getElem_cons_zero] at hci hcj
        exact hnot_old c hcj i hi' hci
    · have hieq : i = st.blossoms.length := by omega
      have hj' : j < st.blossoms.length := by omega
      simp only [hB'_eq, List.getElem_append_left hj', hieq, List.getElem_append_right le_rfl,
        Nat.sub_self, List.getElem_cons_zero] at hci hcj
      exact hnot_old c hci j hj' hcj

/-- **Case 3b (Shrink) Invariant and Progress**: contracting the odd cycle formed by a tight edge
`(u, v)` between two distinct EVEN surface pseudonodes in the same tree preserves `EdmondsInv`
(with `k + 1`), preserves `st.matching`, increments `st.nextBid`, and strictly increases
`phasePotential`. -/
theorem shrinkStep_inv {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st) (hk : k + 1 ≤ T)
    (hnext_ge : N ≤ st.nextBid)
    {u v : ℕ} (hu : u < N) (hv : v < N) (hsk_uv : slack N W st u v = 0)
    {tp tq : TreeNode} (htp : tp ∈ st.tree) (htq : tq ∈ st.tree)
    (hp_even : tp.isOdd = false) (hq_even : tq.isOdd = false)
    (hp_pid : tp.pid = surface st.blossoms u) (hq_pid : tq.pid = surface st.blossoms v)
    (hne_pq : tp.pid ≠ tq.pid) (hroot_eq : tp.root = tq.root) :
    let st' := shrinkStep N st u v (surface st.blossoms u) (surface st.blossoms v)
    st'.matching = st.matching ∧
    st'.nextBid = st.nextBid + 1 ∧
    EdmondsInv N W T (k + 1) M₀ st' ∧
    phasePotential N st < phasePotential N st' := by
  dsimp only
  rw [← hp_pid, ← hq_pid]
  rcases hInv with ⟨hM, hy_len, hz_nn, hfeas, hM_tight, hy_div, hz_div, hy_bd, hz_bd,
    hnext, hB, hT⟩
  have hM0_nn : 0 ≤ M₀ := by
    have h0 := hy_bd 0 (by have := hW.1; omega)
    have hpow : (0 : ℤ) < (8 : ℤ) ^ k := by positivity
    nlinarith [abs_nonneg (st.y.getD 0 0)]
  obtain ⟨hcyc_nd, hcyc_ge3, hcyc_odd, hcyc_tree, hB'⟩ :=
    shrinkStep_blossomInv hW hM hB hT hnext_ge hu hv hsk_uv htp htq hp_even hq_even
      hp_pid hq_pid hne_pq hroot_eq
  have hP := hT.pathFromRoot_spec htp; dsimp only at hP
  have hQ := hT.pathFromRoot_spec htq; dsimp only at hQ
  obtain ⟨hcp_odd, hP_odd, hQ_odd⟩ := hT.lca_isEven hM hB htp htq hp_even hq_even hroot_eq
  set pathP := pathFromRoot N st.tree tp.pid
  set pathQ := pathFromRoot N st.tree tq.pid
  have hP_len_eq : (pathFromRoot N st.tree tp.pid).length = pathP.length := rfl
  have hQ_len_eq : (pathFromRoot N st.tree tq.pid).length = pathQ.length := rfl
  have hP_pos : 0 < pathP.length := List.length_pos_of_ne_nil hP.1
  have hQ_pos : 0 < pathQ.length := List.length_pos_of_ne_nil hQ.1
  have hhead : pathP[0] = pathQ[0] := by
    have h1 : pathP.head? = some pathP[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hP_pos]
    have h2 : pathQ.head? = some pathQ[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hQ_pos]
    exact Option.some.inj
      (h1.symm.trans (hP.2.2.2.1.trans (hroot_eq ▸ hQ.2.2.2.1.symm) |>.trans h2))
  set cp := commonPrefixLen pathP pathQ
  obtain ⟨hcp1, hcpP, hcpQ, hcp_eq, hcp_ne⟩ := commonPrefixLen_spec hP_pos hQ_pos hhead
  set armP := pathP.drop (cp - 1)
  set armQ := pathQ.drop (cp - 1)
  set lca := armP.getD 0 tp.pid
  set revQ := (armQ.drop 1).reverse
  set cyc := armP ++ revQ
  set newBid := st.nextBid
  set st' := shrinkStep N st u v tp.pid tq.pid
  have hB'_idx : st.blossoms.length < st'.blossoms.length := by
    change st.blossoms.length < (st.blossoms ++ [_]).length; simp
  set newB : Blossom := st'.blossoms[st.blossoms.length]'hB'_idx
  have hnewB_bid : newB.bid = newBid := by simp [newB, st', shrinkStep_eq, newBid]
  have hnewB_cyc : newB.cycle = cyc := by
    simp [newB, st', shrinkStep_eq, cyc, armP, revQ, armQ, cp, pathP, pathQ]
  have hnewB_z : newB.z = 0 := by simp [newB, st', shrinkStep_eq]
  have hB'_eq : st'.blossoms = st.blossoms ++ [newB] := by
    change st.blossoms ++ [_] = st.blossoms ++ [newB]
    congr 1; simp [newB, st', shrinkStep_eq]
  have hnewB_mems_eq : newB.members = cyc.flatMap (fun c => membersOf N st.blossoms c) := by
    simp [newB, st', shrinkStep_eq, cyc, armP, revQ, armQ, cp, pathP, pathQ]
  have hnewB_mems : ∀ w, w ∈ newB.members ↔ ∃ c ∈ cyc, w ∈ membersOf N st.blossoms c := fun w => by
    rw [hnewB_mems_eq]; exact List.mem_flatMap
  -- Characterize `lca` and `tnLca`:
  have hlca_eq : lca = pathP[cp - 1]'(by omega) := by
    have hpos : 0 < armP.length := by simp [armP]; omega
    change armP.getD 0 tp.pid = _
    rw [List.getD_eq_getElem _ _ hpos]; simp [armP]
  have hlca_cyc0 : cyc.getD 0 0 = lca := by
    have hpos : 0 < armP.length := by simp [armP]; omega
    rw [List.getD_eq_getElem _ _ (by simp [cyc]; omega)]
    simp [cyc, List.getElem_append_left hpos, hlca_eq, armP]
  have hlca_in_cyc : lca ∈ cyc := by
    rw [← hlca_cyc0, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨tnLca0, htnLca0_m, htnLca0_pid, htnLca0_odd, htnLca0_par0, htnLca0_par⟩ :=
    hP.2.2.2.2.2.2 (cp - 1) (by omega)
  have htnLca0_even : tnLca0.isOdd = false := by
    rw [htnLca0_odd]
    have hmod : (cp - 1) % 2 = 0 := by omega
    simp [hmod]
  have htnLca0_find : treeNode? st.tree lca = some tnLca0 := by
    rw [hlca_eq, ← htnLca0_pid]; exact hT.treeNode?_eq_some_of_mem htnLca0_m
  have htnLca_eq : (treeNode? st.tree lca).getD ⟨lca, false, none, (0, 0), lca⟩ = tnLca0 := by
    rw [htnLca0_find]; rfl
  have htnLca0_root : tnLca0.root = tp.root := by
    obtain ⟨t', ht'_m, ht'_pid, ht'_r⟩ := hP.2.2.2.2.2.1 lca (hlca_eq ▸ List.getElem_mem _)
    have := hT.eq_of_pid_eq htnLca0_m ht'_m (htnLca0_pid.trans (hlca_eq.symm.trans ht'_pid.symm))
    exact this ▸ ht'_r
  -- Surface characterization in `st'`:
  have hsurf_in_mems : ∀ w < N, w ∈ newB.members ↔ surface st.blossoms w ∈ cyc := fun w hw => by
    rw [hnewB_mems]
    constructor
    · rintro ⟨c, hc, hwc⟩
      obtain ⟨tx, htx_m, htx_pid, _⟩ := hcyc_tree c hc
      obtain ⟨v0, hv0, hs0⟩ := hT.2.1 tx htx_m
      have : surface st.blossoms w = c :=
        (hB.surface_eq_of_mem_surface hv0 (hs0.symm ▸ htx_pid.symm ▸ hwc)).trans
          (hs0.trans htx_pid)
      exact this ▸ hc
    · intro hs; exact ⟨surface st.blossoms w, hs, hB.mem_membersOf_surface hw⟩
  have hsurf' : ∀ w < N, surface st'.blossoms w =
      if surface st.blossoms w ∈ cyc then newBid else surface st.blossoms w := by
    intro w hw
    conv_lhs => rw [surface_eq, surfaceBlossom?_eq]
    rw [hB'_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
    by_cases hm : w ∈ newB.members
    · have hc := (hsurf_in_mems w hw).mp hm
      simp only [hm, decide_true, Option.elim_some, hnewB_bid]
      exact (if_t hc).symm
    · have hc : surface st.blossoms w ∉ cyc := fun h => hm ((hsurf_in_mems w hw).mpr h)
      simp only [hm, decide_false]
      exact (if_f hc).symm
  have hnewB_memOf : membersOf N st'.blossoms newBid = newB.members := by
    rw [← hnewB_bid, hB'.membersOf_blossom (hB'_eq ▸ List.mem_append_right _ List.mem_cons_self)]
  have hold_lt_newBid : ∀ tn ∈ st.tree, tn.pid < newBid := fun tn htn => by
    obtain ⟨w, hw, hs⟩ := hT.2.1 tn htn
    rcases hs ▸ hB.surface_lt_or_mem hw with hlt | ⟨B', hB', hB'b⟩
    · omega
    · rw [← hB'b]; exact (hB.1 B' hB').2
  have hmemOf_old : ∀ tn ∈ st.tree,
      membersOf N st'.blossoms tn.pid = membersOf N st.blossoms tn.pid := fun tn htn => by
    rw [hB'_eq]
    exact membersOf_append_ne N st.blossoms (hnewB_bid ▸ Nat.ne_of_lt (hold_lt_newBid tn htn))
  -- Every `c ∈ cyc \ {lca}` has its `surfaceMate?` INSIDE `cyc` (and its `parent` INSIDE `cyc`)!
  have hcyc_non_lca_mate : ∀ c ∈ cyc, c ≠ lca →
      ∃ c' ∈ cyc, c' ≠ c ∧ ∃ a b, surfaceMate? st.blossoms st.matching c = some (c', (a, b)) := by
    intro c hc hne_lca
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      have : cyc[0] = lca := by rw [← List.getD_eq_getElem _ _ hi]; exact hlca_cyc0
      exact hne_lca this
    have hcy_new := hB'.2.2.2.1 st.blossoms.length hB'_idx
    change newB.cycle.Nodup ∧ _ at hcy_new
    -- `i ≥ 1` belongs to odd-indexed pair `(2*m + 1, 2*m + 2)` with `2*m + 2 < cyc.length`!
    set idxE := if i % 2 = 1 then i else i - 1
    have hidxE_lt : idxE < cyc.length := by dsimp [idxE]; split_ifs <;> omega
    have hidxE_odd : idxE % 2 = 1 := by dsimp [idxE]; split_ifs <;> omega
    have hidxE_next_lt : idxE + 1 < cyc.length := by dsimp [idxE]; split_ifs <;> omega
    have hmod_next : (idxE + 1) % cyc.length = idxE + 1 := Nat.mod_eq_of_lt hidxE_next_lt
    have he := hcy_new.2.2.2.2.2.2.2 idxE (hnewB_cyc.symm ▸ hidxE_lt)
    have hM_e := he.2.2.2 hidxE_odd
    set e := newB.cycleEdges.getD idxE (0, 0)
    have hc1_mem : cyc.getD idxE 0 ∈ cyc := by
      rw [List.getD_eq_getElem _ _ hidxE_lt]; exact List.getElem_mem hidxE_lt
    have hc2_mem : cyc.getD (idxE + 1) 0 ∈ cyc := by
      rw [List.getD_eq_getElem _ _ hidxE_next_lt]; exact List.getElem_mem hidxE_next_lt
    obtain ⟨t1, ht1_m, ht1_pid, _⟩ := hcyc_tree _ hc1_mem
    obtain ⟨t2, ht2_m, ht2_pid, _⟩ := hcyc_tree _ hc2_mem
    have he1_old : e.1 ∈ membersOf N st.blossoms (cyc.getD idxE 0) := by
      have h1 := he.1; rw [hnewB_cyc, ← ht1_pid, hmemOf_old t1 ht1_m, ht1_pid] at h1; exact h1
    have he2_old : e.2 ∈ membersOf N st.blossoms (cyc.getD (idxE + 1) 0) := by
      have h2 := he.2.1
      rw [hnewB_cyc, hmod_next, ← ht2_pid, hmemOf_old t2 ht2_m, ht2_pid] at h2; exact h2
    obtain ⟨v1, hv1, hs1⟩ := hT.2.1 t1 ht1_m
    obtain ⟨v2, hv2, hs2⟩ := hT.2.1 t2 ht2_m
    have hse1 : surface st.blossoms e.1 = cyc.getD idxE 0 :=
      (hB.surface_eq_of_mem_surface hv1 (hs1.symm ▸ ht1_pid.symm ▸ he1_old)).trans
        (hs1.trans ht1_pid)
    have hse2 : surface st.blossoms e.2 = cyc.getD (idxE + 1) 0 :=
      (hB.surface_eq_of_mem_surface hv2 (hs2.symm ▸ ht2_pid.symm ▸ he2_old)).trans
        (hs2.trans ht2_pid)
    have hne12 : cyc.getD idxE 0 ≠ cyc.getD (idxE + 1) 0 := by
      rw [List.getD_eq_getElem _ _ hidxE_lt, List.getD_eq_getElem _ _ hidxE_next_lt]
      intro h
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcyc_nd)
        (a₁ := ⟨idxE, hidxE_lt⟩) (a₂ := ⟨idxE + 1, hidxE_next_lt⟩) h)
      simp at this
    by_cases hodd_i : i % 2 = 1
    · have hidx_eq : idxE = i := by simp [idxE, hodd_i]
      rw [hidx_eq, List.getD_eq_getElem _ _ hi] at hse1 hne12
      refine ⟨cyc.getD (i + 1) 0, hidx_eq ▸ hc2_mem, hne12.symm, e.1, e.2, ?_⟩
      exact (hB.surfaceMate?_eq_some_iff hM
        ⟨v1, hv1, hs1.trans (ht1_pid.trans (by rw [hidx_eq, List.getD_eq_getElem _ _ hi]))⟩
        _ e.1 e.2).mpr ⟨hM_e, hse1, hidx_eq ▸ hse2, hne12⟩
    · have hidx_eq : idxE + 1 = i := by dsimp [idxE]; simp [hodd_i]; omega
      rw [hidx_eq, List.getD_eq_getElem _ _ hi] at hse2 hne12
      refine ⟨cyc.getD idxE 0, hc1_mem, hne12, e.2, e.1, ?_⟩
      exact (hB.surfaceMate?_eq_some_iff hM
        ⟨v2, hv2, hs2.trans (ht2_pid.trans (by rw [hidx_eq, List.getD_eq_getElem _ _ hi]))⟩
        _ e.2 e.1).mpr ⟨canonEdge_comm _ _ ▸ hM_e, hse2, hse1, hne12.symm⟩
  -- Every `c ∈ cyc \ {lca}` has its `parent` inside `cyc`:
  have hcyc_par_in_cyc : ∀ tn ∈ st.tree, tn.pid ∈ cyc → tn.pid ≠ lca →
      ∃ par ∈ cyc, tn.parent = some par := by
    intro tn htn hc hne_lca
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp h1
      simp only [armP, List.getElem_drop] at hci
      have hi_pos : 0 < i := by
        by_contra h0
        obtain rfl : i = 0 := by omega
        exact hne_lca (hci.symm.trans ((getElem_idx_eq (by omega)).trans hlca_eq.symm))
      obtain ⟨tx, htx_m, htx_pid, _, _, htx_par⟩ :=
        hP.2.2.2.2.2.2 (cp - 1 + i) (by simp [armP] at hi; omega)
      have hteq : tn = tx := hT.eq_of_pid_eq htn htx_m (hci.symm.trans htx_pid.symm)
      subst hteq
      refine ⟨pathP[cp - 1 + i - 1]'(by simp [armP] at hi; omega), ?_, htx_par (by omega)⟩
      apply List.mem_append_left
      rw [List.mem_iff_getElem]
      refine ⟨i - 1, by simp [armP] at hi ⊢; omega, ?_⟩
      simp only [armP, List.getElem_drop]; exact getElem_idx_eq (by omega)
    · rw [List.mem_reverse] at h2
      obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp h2
      simp only [armQ, List.getElem_drop] at hcj
      obtain ⟨tx, htx_m, htx_pid, _, _, htx_par⟩ :=
        hQ.2.2.2.2.2.2 (cp - 1 + (1 + j)) (by simp [armQ] at hj; omega)
      have hteq : tn = tx := hT.eq_of_pid_eq htn htx_m (hcj.symm.trans htx_pid.symm)
      subst hteq
      refine ⟨pathQ[cp - 1 + (1 + j) - 1]'(by simp [armQ] at hj; omega), ?_, htx_par (by omega)⟩
      by_cases hj0 : j = 0
      · subst hj0
        have heq_lca : pathQ[cp - 1 + (1 + 0) - 1]'(by omega) = lca := by
          have := hcp_eq (cp - 1) (by omega)
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
          exact (getElem_idx_eq (by omega)).trans (this.symm.trans hlca_eq.symm)
        rw [heq_lca]; exact hlca_in_cyc
      · apply List.mem_append_right; rw [List.mem_reverse, List.mem_iff_getElem]
        refine ⟨j - 1, by simp [armQ] at hj ⊢; omega, ?_⟩
        simp only [armQ, List.getElem_drop]; exact getElem_idx_eq (by omega)
  -- Rank bound: `rank lca ≤ rank c` for every `c ∈ cyc` (and strict for `c ≠ lca`),
  -- so if `tnLca0.parent = some par`, then `par ∉ cyc`!
  obtain ⟨rank, hrank⟩ := hT.2.2.2.2.2.2
  have hpath_rank : ∀ {t : TreeNode} (ht : t ∈ st.tree),
      let path := pathFromRoot N st.tree t.pid
      ∀ i j (hi : i < path.length) (hj : j < path.length),
        i < j → rank path[i] < rank path[j] := by
    intro t ht path
    have hS := hT.pathFromRoot_spec ht; dsimp only at hS
    have hinc : ∀ m (hm : m + 1 < path.length), rank (path[m]'(by omega)) < rank path[m + 1] := by
      intro m hm
      obtain ⟨tx, htx_m, htx_pid, _, _, htx_par⟩ := hS.2.2.2.2.2.2 (m + 1) hm
      exact htx_pid ▸ hrank tx htx_m _ (htx_par (by omega))
    intro i j
    induction j with
    | zero => intro _ _ hij; omega
    | succ j' ihj =>
      intro hi hj hij
      by_cases h : i = j'
      · subst h; exact hinc i hj
      · exact (ihj hi (by omega) (by omega)).trans (hinc j' hj)
  have hlca_rank_le : ∀ c ∈ cyc, rank lca ≤ rank c := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
      simp only [armP, List.getElem_drop]
      by_cases hi0 : i = 0
      · subst hi0; rw [hlca_eq]; exact le_rfl
      · rw [hlca_eq]
        exact le_of_lt (hpath_rank htp (cp - 1) (cp - 1 + i) (by omega)
          (by simp [armP] at hi; omega) (by omega))
    · rw [List.mem_reverse] at h2
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
      simp only [armQ, List.getElem_drop]
      have hlcaQ : lca = pathQ[cp - 1]'(by omega) := by
        have := hcp_eq (cp - 1) (by omega)
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
        exact hlca_eq.trans this
      rw [hlcaQ]
      exact le_of_lt (hpath_rank htq (cp - 1) (cp - 1 + (1 + j)) (by omega)
        (by simp [armQ] at hj; omega) (by omega))
  -- Any `tn ∈ st.tree` with `tn.pid ∉ cyc` and `tn.parent = some par` (`par ∈ cyc`) must be ODD!
  have hchild_of_cyc_odd : ∀ tn ∈ st.tree, tn.pid ∉ cyc → ∀ par ∈ cyc, tn.parent = some par →
      tn.isOdd = true := by
    intro tn htn hnot_c par hpar_c hpar
    by_contra hnot_odd
    have hev : tn.isOdd = false := by cases h : tn.isOdd <;> simp_all
    obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, _, he1, he2, _, heM⟩ :=
      hT.2.2.2.2.1 tn htn par hpar
    have hpar_isOdd : tpar.isOdd = true := by rw [htpar_odd, hev]; rfl
    have hpar_ne_lca : par ≠ lca := fun h => by
      have := hT.eq_of_pid_eq htpar_m htnLca0_m
        (htpar_pid.trans (h.trans (hlca_eq.trans htnLca0_pid.symm)))
      subst this; rw [hpar_isOdd] at htnLca0_even; cases htnLca0_even
    obtain ⟨c', hc', _, a', b', hm'⟩ := hcyc_non_lca_mate par hpar_c hpar_ne_lca
    have hM_e := heM hev
    obtain ⟨w1, hw1, hs1⟩ := hT.2.1 tn htn
    obtain ⟨w2, hw2, hs2⟩ := hT.2.1 tpar htpar_m
    have hse1 : surface st.blossoms tn.parentEdge.1 = tn.pid :=
      (hB.surface_eq_of_mem_surface hw1 (hs1.symm ▸ he1)).trans hs1
    have hse2 : surface st.blossoms tn.parentEdge.2 = par :=
      (hB.surface_eq_of_mem_surface hw2 (hs2.symm ▸ htpar_pid.symm ▸ he2)).trans
        (hs2.trans htpar_pid)
    have hne_tp : par ≠ tn.pid := fun h => hnot_c (h ▸ hpar_c)
    have hm2 := (hB.surfaceMate?_eq_some_iff hM (htpar_pid ▸ hT.2.1 tpar htpar_m)
      tn.pid tn.parentEdge.2 tn.parentEdge.1).mpr ⟨canonEdge_comm _ _ ▸ hM_e, hse2, hse1, hne_tp⟩
    have heq : c' = tn.pid := congrArg Prod.fst (Option.some.inj (hm'.symm.trans hm2))
    exact hnot_c (heq ▸ hc')
  -- Characterize `surfaceMate? st'` on `newBid` and on every surface `p' ∉ cyc`:
  have hM' : IsMatchingList N st'.matching := hM
  have hst'_M : st'.matching = st.matching := rfl
  have hmate'_out : ∀ p', (∃ w < N, surface st.blossoms w = p') → p' ∉ cyc →
      ((surfaceMate? st'.blossoms st.matching p').isNone ↔
        (surfaceMate? st.blossoms st.matching p').isNone) ∧
      (∀ r a b, surfaceMate? st.blossoms st.matching p' = some (r, (a, b)) →
        surfaceMate? st'.blossoms st.matching p' =
          some (if r ∈ cyc then newBid else r, (a, b))) := by
    intro p' hp' hp'_not
    obtain ⟨w0, hw0, hsw0⟩ := hp'
    have hp'_surf' : ∃ w < N, surface st'.blossoms w = p' :=
      ⟨w0, hw0, by rw [hsurf' w0 hw0, hsw0, if_f hp'_not]⟩
    have hfwd : ∀ r a b, surfaceMate? st.blossoms st.matching p' = some (r, (a, b)) →
        surfaceMate? st'.blossoms st.matching p' =
          some (if r ∈ cyc then newBid else r, (a, b)) := by
      intro r a b hm
      obtain ⟨hM_ab, hsa, hsb, hne⟩ := (hB.surfaceMate?_eq_some_iff hM ⟨w0, hw0, hsw0⟩ r a b).mp hm
      have hab_lt : a < N ∧ b < N := by
        have hlt := hM.1 _ hM_ab
        rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (rw [h1, h2] at hlt; omega)
      have hsa' : surface st'.blossoms a = p' := by rw [hsurf' a hab_lt.1, hsa, if_f hp'_not]
      have hsb' : surface st'.blossoms b = if r ∈ cyc then newBid else r := by
        rw [hsurf' b hab_lt.2, hsb]
      have hne' : p' ≠ if r ∈ cyc then newBid else r := by
        split_ifs with hrc
        · intro h
          rcases hsw0 ▸ hB.surface_lt_or_mem hw0 with hlt | ⟨B', hB', hB'b⟩
          · omega
          · have := (hB.1 B' hB').2; omega
        · exact hne
      exact (hB'.surfaceMate?_eq_some_iff hM' hp'_surf' _ a b).mpr ⟨hM_ab, hsa', hsb', hne'⟩
    refine ⟨?_, hfwd⟩
    cases hm : surfaceMate? st.blossoms st.matching p' with
    | some val =>
      rw [hfwd val.1 val.2.1 val.2.2 hm]; simp
    | none =>
      simp only [Option.isNone_none, iff_true]
      cases hm' : surfaceMate? st'.blossoms st.matching p' with
      | none => rfl
      | some val =>
        exfalso
        obtain ⟨hM_ab, hsa', hsb', hne'⟩ :=
          (hB'.surfaceMate?_eq_some_iff hM' hp'_surf' val.1 val.2.1 val.2.2).mp hm'
        have hab_lt : val.2.1 < N ∧ val.2.2 < N := by
          have hlt := hM.1 _ hM_ab
          rcases canonEdge_mem_endpoints (a := val.2.1) (b := val.2.2) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hlt; omega)
        rw [hsurf' val.2.1 hab_lt.1] at hsa'
        have hsa_not : surface st.blossoms val.2.1 ∉ cyc := by
          intro hin; rw [if_t hin] at hsa'
          rcases hsw0 ▸ hB.surface_lt_or_mem hw0 with hlt | ⟨B', hB', hB'b⟩
          · omega
          · have := (hB.1 B' hB').2; omega
        rw [if_f hsa_not] at hsa'
        have hne_old : p' ≠ surface st.blossoms val.2.2 := fun h => by
          rw [hsurf' val.2.2 hab_lt.2, ← h, if_f hp'_not] at hsb'; exact hne' hsb'
        have hm_some := (hB.surfaceMate?_eq_some_iff hM ⟨w0, hw0, hsw0⟩
          (surface st.blossoms val.2.2) val.2.1 val.2.2).mpr ⟨hM_ab, hsa', rfl, hne_old⟩
        rw [hm] at hm_some; cases hm_some
  have hmate'_newB :
      (surfaceMate? st'.blossoms st.matching newBid).isNone ↔
        (surfaceMate? st.blossoms st.matching lca).isNone := by
    have hnewB_surf : ∃ w < N, surface st'.blossoms w = newBid :=
      ⟨u, hu, by rw [hsurf' u hu, ← hp_pid, if_t (List.mem_append_left _
        (by rw [List.mem_iff_getElem]; refine ⟨armP.length - 1, by simp [armP]; omega, ?_⟩
            simp only [armP, List.getElem_drop]
            have := hP.2.2.2.2.1
            rw [List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (show pathP.length - 1 < pathP.length by omega),
              Option.some.injEq] at this
            exact (getElem_idx_eq (by simp; omega)).trans this))]⟩
    obtain ⟨vL, hvL, hsL⟩ := hT.2.1 tnLca0 htnLca0_m
    have hlca_surf : ∃ w < N, surface st.blossoms w = lca :=
      ⟨vL, hvL, hsL.trans (htnLca0_pid.trans hlca_eq.symm)⟩
    cases hm : surfaceMate? st.blossoms st.matching lca with
    | some val =>
      obtain ⟨hM_ab, hsa, hsb, hne⟩ :=
        (hB.surfaceMate?_eq_some_iff hM hlca_surf val.1 val.2.1 val.2.2).mp hm
      have hab_lt : val.2.1 < N ∧ val.2.2 < N := by
        have hlt := hM.1 _ hM_ab
        rcases canonEdge_mem_endpoints (a := val.2.1) (b := val.2.2) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hlt; omega)
      -- Every `c ∈ cyc \ {lca}` is matched inside `cyc \ {lca}` (odd-indexed pairs `(2m+1, 2m+2)`):
      have hval1_not : val.1 ∉ cyc := by
        intro hval1_c
        obtain ⟨c', hc', _, a', b', hm'⟩ := hcyc_non_lca_mate val.1 hval1_c hne.symm
        have hm_rev := (hB.surfaceMate?_eq_some_iff hM ⟨val.2.2, hab_lt.2, hsb⟩ lca
          val.2.2 val.2.1).mpr ⟨canonEdge_comm _ _ ▸ hM_ab, hsb, hsa, hne.symm⟩
        -- `c' = lca` is impossible since every `cyc[i]` (`i ≥ 1`) matches `cyc[i±1]` (`≥ 1`):
        obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hval1_c
        have hi_pos : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0
          have : cyc[0] = lca := by rw [← List.getD_eq_getElem _ _ hi]; exact hlca_cyc0
          exact hne (this.symm.trans hci)
        set idxE := if i % 2 = 1 then i else i - 1
        have hidxE_lt : idxE < cyc.length := by dsimp [idxE]; split_ifs <;> omega
        have hidxE_odd : idxE % 2 = 1 := by dsimp [idxE]; split_ifs <;> omega
        have hidxE_next_lt : idxE + 1 < cyc.length := by dsimp [idxE]; split_ifs <;> omega
        have hmod_next : (idxE + 1) % cyc.length = idxE + 1 := Nat.mod_eq_of_lt hidxE_next_lt
        have hcy_new := hB'.2.2.2.1 st.blossoms.length hB'_idx
        change newB.cycle.Nodup ∧ _ at hcy_new
        have he := hcy_new.2.2.2.2.2.2.2 idxE (hnewB_cyc.symm ▸ hidxE_lt)
        have hM_e := he.2.2.2 hidxE_odd
        set e := newB.cycleEdges.getD idxE (0, 0)
        have hc1_mem : cyc.getD idxE 0 ∈ cyc := by
          rw [List.getD_eq_getElem _ _ hidxE_lt]; exact List.getElem_mem hidxE_lt
        have hc2_mem : cyc.getD (idxE + 1) 0 ∈ cyc := by
          rw [List.getD_eq_getElem _ _ hidxE_next_lt]; exact List.getElem_mem hidxE_next_lt
        obtain ⟨t1, ht1_m, ht1_pid, _⟩ := hcyc_tree _ hc1_mem
        obtain ⟨t2, ht2_m, ht2_pid, _⟩ := hcyc_tree _ hc2_mem
        have he1_old : e.1 ∈ membersOf N st.blossoms (cyc.getD idxE 0) := by
          have h1 := he.1; rw [hnewB_cyc, ← ht1_pid, hmemOf_old t1 ht1_m, ht1_pid] at h1; exact h1
        have he2_old : e.2 ∈ membersOf N st.blossoms (cyc.getD (idxE + 1) 0) := by
          have h2 := he.2.1
          rw [hnewB_cyc, hmod_next, ← ht2_pid, hmemOf_old t2 ht2_m, ht2_pid] at h2; exact h2
        obtain ⟨v1, hv1, hs1⟩ := hT.2.1 t1 ht1_m
        obtain ⟨v2, hv2, hs2⟩ := hT.2.1 t2 ht2_m
        have hse1 : surface st.blossoms e.1 = cyc.getD idxE 0 :=
          (hB.surface_eq_of_mem_surface hv1 (hs1.symm ▸ ht1_pid.symm ▸ he1_old)).trans
            (hs1.trans ht1_pid)
        have hse2 : surface st.blossoms e.2 = cyc.getD (idxE + 1) 0 :=
          (hB.surface_eq_of_mem_surface hv2 (hs2.symm ▸ ht2_pid.symm ▸ he2_old)).trans
            (hs2.trans ht2_pid)
        have hne12 : cyc.getD idxE 0 ≠ cyc.getD (idxE + 1) 0 := by
          rw [List.getD_eq_getElem _ _ hidxE_lt, List.getD_eq_getElem _ _ hidxE_next_lt]
          intro h
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcyc_nd)
            (a₁ := ⟨idxE, hidxE_lt⟩) (a₂ := ⟨idxE + 1, hidxE_next_lt⟩) h)
          simp at this
        have hne_lca_idx : ∀ k (hk : k < cyc.length), 0 < k → cyc.getD k 0 ≠ lca := by
          intro k hk hk0 heql
          rw [← hlca_cyc0, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)] at heql
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcyc_nd)
            (a₁ := ⟨k, hk⟩) (a₂ := ⟨0, by omega⟩) heql)
          simp at this; omega
        by_cases hodd_i : i % 2 = 1
        · have hidx_eq : idxE = i := by simp [idxE, hodd_i]
          have hse1' : surface st.blossoms e.1 = val.1 := by
            rw [hse1, hidx_eq, List.getD_eq_getElem _ _ hi, hci]
          have hm_c := (hB.surfaceMate?_eq_some_iff hM ⟨val.2.2, hab_lt.2, hsb⟩
            (cyc.getD (idxE + 1) 0) e.1 e.2).mpr ⟨hM_e, hse1', hse2, by
              rw [← hci, ← List.getD_eq_getElem _ _ hi, ← hidx_eq]; exact hne12⟩
          have hlca_eq_c := congrArg Prod.fst (Option.some.inj (hm_c.symm.trans hm_rev))
          exact hne_lca_idx (idxE + 1) hidxE_next_lt (by omega) hlca_eq_c
        · have hidx_eq : idxE + 1 = i := by dsimp [idxE]; simp [hodd_i]; omega
          have hse2' : surface st.blossoms e.2 = val.1 := by
            rw [hse2, hidx_eq, List.getD_eq_getElem _ _ hi, hci]
          have hm_c := (hB.surfaceMate?_eq_some_iff hM ⟨val.2.2, hab_lt.2, hsb⟩
            (cyc.getD idxE 0) e.2 e.1).mpr ⟨canonEdge_comm _ _ ▸ hM_e, hse2', hse1, by
              rw [← hci, ← List.getD_eq_getElem _ _ hi, ← hidx_eq]; exact hne12.symm⟩
          have hlca_eq_c := congrArg Prod.fst (Option.some.inj (hm_c.symm.trans hm_rev))
          exact hne_lca_idx idxE hidxE_lt (by omega) hlca_eq_c
      have hne_new : newBid ≠ val.1 := fun h => by
        rcases hsb ▸ hB.surface_lt_or_mem hab_lt.2 with hlt | ⟨B', hB', hB'b⟩
        · omega
        · have := (hB.1 B' hB').2; omega
      have hm' := (hB'.surfaceMate?_eq_some_iff hM' hnewB_surf val.1 val.2.1 val.2.2).mpr
        ⟨hM_ab, by rw [hsurf' val.2.1 hab_lt.1, hsa, if_t hlca_in_cyc],
          by rw [hsurf' val.2.2 hab_lt.2, hsb, if_f hval1_not], hne_new⟩
      rw [hst'_M] at hm'
      rw [hm']
    | none =>
      simp only [Option.isNone_none, iff_true]
      cases hm' : surfaceMate? st'.blossoms st.matching newBid with
      | none => rfl
      | some val =>
        exfalso
        obtain ⟨hM_ab, hsa', hsb', hne'⟩ :=
          (hB'.surfaceMate?_eq_some_iff hM' hnewB_surf val.1 val.2.1 val.2.2).mp hm'
        have hab_lt : val.2.1 < N ∧ val.2.2 < N := by
          have hlt := hM.1 _ hM_ab
          rcases canonEdge_mem_endpoints (a := val.2.1) (b := val.2.2) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hlt; omega)
        have ha_in : surface st.blossoms val.2.1 ∈ cyc := by
          by_contra hnot
          rw [hsurf' val.2.1 hab_lt.1, if_f hnot] at hsa'
          rcases hB.surface_lt_or_mem hab_lt.1 with hlt | ⟨B', hB', hB'b⟩
          · omega
          · have := (hB.1 B' hB').2; omega
        have hb_not : surface st.blossoms val.2.2 ∉ cyc := by
          intro hin; rw [hsurf' val.2.2 hab_lt.2, if_t hin] at hsb'; exact hne' hsb'
        have ha_ne_lca : surface st.blossoms val.2.1 ≠ lca := fun heq => by
          have hne_old : lca ≠ surface st.blossoms val.2.2 := fun h => hb_not (h ▸ hlca_in_cyc)
          have hm_some := (hB.surfaceMate?_eq_some_iff hM hlca_surf
            (surface st.blossoms val.2.2) val.2.1 val.2.2).mpr ⟨hM_ab, heq, rfl, hne_old⟩
          rw [hm] at hm_some; cases hm_some
        obtain ⟨c', hc', _, _, _, hm_c⟩ :=
          hcyc_non_lca_mate (surface st.blossoms val.2.1) ha_in ha_ne_lca
        have hne_old : surface st.blossoms val.2.1 ≠ surface st.blossoms val.2.2 :=
          fun h => hb_not (h ▸ ha_in)
        have hm2 := (hB.surfaceMate?_eq_some_iff hM ⟨val.2.1, hab_lt.1, rfl⟩
          (surface st.blossoms val.2.2) val.2.1 val.2.2).mpr ⟨hM_ab, rfl, rfl, hne_old⟩
        have heq : c' = surface st.blossoms val.2.2 :=
          congrArg Prod.fst (Option.some.inj (hm_c.symm.trans hm2))
        exact hb_not (heq ▸ hc')
  -- Define `newLcaNode` and `keptTree` matching `shrinkStep`:
  set newRoot := if tnLca0.parent.isNone then newBid else tnLca0.root
  set newLcaNode : TreeNode := ⟨newBid, false, tnLca0.parent, tnLca0.parentEdge, newRoot⟩
  let mapNode : TreeNode → TreeNode := fun tn =>
    let par' := match tn.parent with
      | some par => if decide (par ∈ cyc) then some newBid else some par
      | none => none
    let root' := if tn.root == lca && tnLca0.parent.isNone then newBid else tn.root
    { tn with parent := par', root := root' }
  set keptTree := (st.tree.filter fun tn => !decide (tn.pid ∈ cyc)).map mapNode
  have htree'_eq : st'.tree = keptTree ++ [newLcaNode] := by
    have hstep_tree : st'.tree =
        ((st.tree.filter fun tn => !decide (tn.pid ∈ cyc)).map fun tn =>
          let par' := match tn.parent with
            | some par => if decide (par ∈ cyc) then some newBid else some par
            | none => none
          let tnLca := (treeNode? st.tree lca).getD ⟨lca, false, none, (0, 0), lca⟩
          let root' := if tn.root == lca && tnLca.parent.isNone then newBid else tn.root
          { tn with parent := par', root := root' }) ++
        [let tnLca := (treeNode? st.tree lca).getD ⟨lca, false, none, (0, 0), lca⟩
         let newR := if tnLca.parent.isNone then newBid else tnLca.root
         ⟨newBid, false, tnLca.parent, tnLca.parentEdge, newR⟩] := rfl
    rw [hstep_tree]; dsimp only; rw [htnLca_eq]
  have hkept_mem : ∀ tn', tn' ∈ keptTree ↔
      ∃ tn ∈ st.tree, tn.pid ∉ cyc ∧ mapNode tn = tn' := fun tn' => by
    simp only [keptTree, List.mem_map, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not, and_assoc]
  -- Helper: if `tnLca0.parent = none`, then `tnLca0.root = lca` and `lca = tp.root`:
  have hlca_par_none : tnLca0.parent = none → tnLca0.root = lca ∧ lca = tp.root := fun hp0 => by
    have hi := hT.2.2.2.1 tnLca0 htnLca0_m hp0
    have h1 : tnLca0.root = lca := hi.2.trans (htnLca0_pid.trans hlca_eq.symm)
    exact ⟨h1, h1.symm.trans htnLca0_root⟩
  have hslack : ∀ x y, slack N W st' x y = slack N W st x y := fun x y => by
    simp_rw [slack_eq]
    change st.y.getD x 0 + st.y.getD y 0 + blossomDualSum st'.blossoms x y - wGet N W x y = _
    rw [hB'_eq, blossomDualSum_append_zero _ hnewB_z]
  -- Prove `TreeInv N W st'`:
  have hT' : TreeInv N W st' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. `Nodup` `pid`s
      rw [htree'_eq, List.map_append, List.map_singleton, List.nodup_append]
      have hkept_pids : keptTree.map TreeNode.pid =
          (st.tree.filter fun tn => !decide (tn.pid ∈ cyc)).map TreeNode.pid := by
        simp only [keptTree, List.map_map]; apply List.map_congr_left; intro a _; rfl
      refine ⟨hkept_pids ▸ (hT.1.sublist (List.filter_sublist.map _)), List.nodup_singleton _,
        fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; subst hab
      rw [hkept_pids] at ha
      obtain ⟨tn, htn, hpid⟩ := List.mem_map.mp ha
      change tn.pid = newBid at hpid
      have := hold_lt_newBid tn (List.mem_filter.mp htn).1; omega
    · -- 2. Every `tn' ∈ st'.tree` is a surface pseudonode in `st'`
      intro tn' htn'
      rw [htree'_eq, List.mem_append, List.mem_singleton] at htn'
      rcases htn' with hk' | rfl
      · obtain ⟨tn, htn, hnot_c, rfl⟩ := (hkept_mem tn').mp hk'
        obtain ⟨w, hw, hsw⟩ := hT.2.1 tn htn
        exact ⟨w, hw, by rw [hsurf' w hw, hsw, if_f hnot_c]⟩
      · exact ⟨u, hu, by rw [hsurf' u hu, ← hp_pid, if_t (List.mem_append_left _
          (by rw [List.mem_iff_getElem]; refine ⟨armP.length - 1, by simp [armP]; omega, ?_⟩
              simp only [armP, List.getElem_drop]
              have := hP.2.2.2.2.1
              rw [List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (show pathP.length - 1 < pathP.length by omega),
                Option.some.injEq]
                at this
              exact (getElem_idx_eq (by simp; omega)).trans this))]⟩
    · -- 3. Exposed iff root
      intro p' hp'
      obtain ⟨w, hw, hsw'⟩ := hp'
      rw [hsurf' w hw] at hsw'
      by_cases hwc : surface st.blossoms w ∈ cyc
      · rw [if_t hwc] at hsw'; subst hsw'
        rw [hst'_M, hmate'_newB]
        obtain ⟨vL, hvL, hsL⟩ := hT.2.1 tnLca0 htnLca0_m
        rw [hT.2.2.1 lca ⟨vL, hvL, hsL.trans (htnLca0_pid.trans hlca_eq.symm)⟩]
        constructor
        · rintro ⟨tn, htn, hpid, hpar⟩
          have hteq := hT.eq_of_pid_eq htn htnLca0_m (hpid.trans (hlca_eq.trans htnLca0_pid.symm))
          subst hteq
          exact ⟨newLcaNode, htree'_eq ▸ List.mem_append_right _ List.mem_cons_self, rfl, hpar⟩
        · rintro ⟨tn', htn', hpid', hpar'⟩
          rw [htree'_eq, List.mem_append, List.mem_singleton] at htn'
          rcases htn' with hk' | rfl
          · obtain ⟨tn, htn, _, rfl⟩ := (hkept_mem tn').mp hk'
            have := hold_lt_newBid tn htn; change tn.pid = newBid at hpid'; omega
          · exact ⟨tnLca0, htnLca0_m, htnLca0_pid.trans hlca_eq.symm, hpar'⟩
      · rw [if_f hwc] at hsw'; subst hsw'
        rw [hst'_M, (hmate'_out (surface st.blossoms w) ⟨w, hw, rfl⟩ hwc).1,
          hT.2.2.1 (surface st.blossoms w) ⟨w, hw, rfl⟩]
        constructor
        · rintro ⟨tn, htn, hpid, hpar⟩
          refine ⟨mapNode tn, htree'_eq ▸ List.mem_append_left _
            ((hkept_mem _).mpr ⟨tn, htn, hpid.symm ▸ hwc, rfl⟩), hpid, ?_⟩
          simp [mapNode, hpar]
        · rintro ⟨tn', htn', hpid', hpar'⟩
          rw [htree'_eq, List.mem_append, List.mem_singleton] at htn'
          rcases htn' with hk' | rfl
          · obtain ⟨tn, htn, _, rfl⟩ := (hkept_mem tn').mp hk'
            refine ⟨tn, htn, hpid', ?_⟩
            dsimp [mapNode] at hpar'
            cases hp0 : tn.parent with
            | none => rfl
            | some par =>
              rw [hp0] at hpar'; dsimp only at hpar'; split_ifs at hpar'
          · exfalso
            rcases hB.surface_lt_or_mem hw with hlt | ⟨B', hB', hB'b⟩
            · change newBid = _ at hpid'; omega
            · change newBid = _ at hpid'; have := (hB.1 B' hB').2; omega
    · -- 4. Root nodes are EVEN with `root = pid`
      intro tn' htn' hpar'
      rw [htree'_eq, List.mem_append, List.mem_singleton] at htn'
      rcases htn' with hk' | rfl
      · obtain ⟨tn, htn, hnot_c, rfl⟩ := (hkept_mem tn').mp hk'
        have hpar : tn.parent = none := by
          dsimp only [mapNode] at hpar'
          cases hp0 : tn.parent with
          | none => rfl
          | some par =>
            rw [hp0] at hpar'; dsimp only at hpar'; split_ifs at hpar'
        have hi := hT.2.2.2.1 tn htn hpar
        refine ⟨hi.1, ?_⟩
        dsimp only [mapNode]
        have hne_pl : tn.pid ≠ lca := fun h => hnot_c (h ▸ hlca_in_cyc)
        rw [hi.2, beq_eq_false_iff_ne.mpr hne_pl]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨rfl, ?_⟩
        dsimp only [newLcaNode] at hpar' ⊢
        dsimp only [newRoot]
        rw [hpar']; rfl
    · -- 5. Non-root parent edges
      intro tn' htn' par' hpar'
      rw [htree'_eq, List.mem_append, List.mem_singleton] at htn'
      rcases htn' with hk' | rfl
      · obtain ⟨tn, htn, hnot_c, rfl⟩ := (hkept_mem tn').mp hk'
        cases hp0 : tn.parent with
        | none => simp [mapNode, hp0] at hpar'
        | some par =>
          obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, htpar_root, he1, he2, hsk, heM⟩ :=
            hT.2.2.2.2.1 tn htn par hp0
          by_cases hpc : par ∈ cyc
          · have hpeq : par' = newBid := by simpa [mapNode, hp0, hpc] using hpar'.symm
            subst hpeq
            have hodd_tn := hchild_of_cyc_odd tn htn hnot_c par hpc hp0
            obtain ⟨tx, htx_m, htx_pid, htx_r⟩ := hcyc_tree par hpc
            have htpar_eq : tpar = tx :=
              hT.eq_of_pid_eq htpar_m htx_m (htpar_pid.trans htx_pid.symm)
            have htn_root : tn.root = tp.root := htpar_root.symm.trans (htpar_eq ▸ htx_r)
            have hroot_match : (mapNode tn).root = newRoot := by
              dsimp [mapNode, newRoot]
              cases hlp : tnLca0.parent with
              | none =>
                have ⟨h1, h2⟩ := hlca_par_none hlp
                simp [htn_root, h2]
              | some _ => simp [htn_root, htnLca0_root]
            refine ⟨newLcaNode, htree'_eq ▸ List.mem_append_right _ List.mem_cons_self, rfl,
              by dsimp only [newLcaNode, mapNode]; rw [hodd_tn]; rfl, hroot_match.symm,
              by rw [hmemOf_old tn htn]; exact he1,
              by rw [hnewB_memOf, hnewB_mems]; exact ⟨par, hpc, he2⟩,
              (hslack _ _).trans hsk, fun h => by simp [mapNode, hodd_tn] at h⟩
          · have hpeq : par' = par := by simpa [mapNode, hp0, hpc] using hpar'.symm
            subst hpeq
            have htpar_not : tpar.pid ∉ cyc := htpar_pid.symm ▸ hpc
            refine ⟨mapNode tpar, htree'_eq ▸ List.mem_append_left _
              ((hkept_mem _).mpr ⟨tpar, htpar_m, htpar_not, rfl⟩), htpar_pid, htpar_odd,
              by dsimp [mapNode]; rw [htpar_root],
              by rw [hmemOf_old tn htn]; exact he1,
              by rw [← htpar_pid, hmemOf_old tpar htpar_m, htpar_pid]; exact he2,
              (hslack _ _).trans hsk, heM⟩
      · -- `tn' = newLcaNode`: `tnLca0.parent = some par'`
        dsimp only [newLcaNode] at hpar'
        obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, htpar_root, he1, he2, hsk, heM⟩ :=
          hT.2.2.2.2.1 tnLca0 htnLca0_m par' hpar'
        have hpar_not_cyc : par' ∉ cyc := fun hpc => by
          have h1 := hlca_rank_le par' hpc
          have h2 := hrank tnLca0 htnLca0_m par' hpar'
          rw [htnLca0_pid, ← hlca_eq] at h2; omega
        refine ⟨mapNode tpar, htree'_eq ▸ List.mem_append_left _
          ((hkept_mem _).mpr ⟨tpar, htpar_m, htpar_pid.symm ▸ hpar_not_cyc, rfl⟩),
          htpar_pid, by dsimp only [newLcaNode, mapNode]; rw [htpar_odd, htnLca0_even],
          by dsimp only [mapNode, newLcaNode, newRoot]
             rw [htpar_root, hpar']
             simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte],
          by rw [hnewB_memOf, hnewB_mems]
             exact ⟨lca, hlca_in_cyc, (htnLca0_pid.trans hlca_eq.symm) ▸ he1⟩,
          by rw [← htpar_pid, hmemOf_old tpar htpar_m, htpar_pid]; exact he2,
          (hslack _ _).trans hsk, fun _ => heM htnLca0_even⟩
    · -- 6. ODD nodes have their surface mate as EVEN child
      intro tn' htn' hodd'
      rw [htree'_eq, List.mem_append, List.mem_singleton] at htn'
      rcases htn' with hk' | rfl
      · obtain ⟨tn, htn, hnot_c, rfl⟩ := (hkept_mem tn').mp hk'
        obtain ⟨r, a, b, hmate, tr, htr_m, htr_pid, htr_even, htr_par⟩ :=
          hT.2.2.2.2.2.1 tn htn hodd'
        have hmate' := (hmate'_out tn.pid (hT.2.1 tn htn) hnot_c).2 r a b hmate
        by_cases hrc : r ∈ cyc
        · -- Since `tr.parent = some tn.pid` with `tn.pid ∉ cyc`, `tr` MUST be `tnLca0`!
          have hr_lca : r = lca := by
            by_contra hne_l
            obtain ⟨par, hpar_c, hpar_eq⟩ := hcyc_par_in_cyc tr htr_m (htr_pid.symm ▸ hrc)
              (htr_pid.symm ▸ hne_l)
            have := Option.some.inj (htr_par.symm.trans hpar_eq)
            exact hnot_c (this ▸ hpar_c)
          have htr_eq : tr = tnLca0 :=
            hT.eq_of_pid_eq htr_m htnLca0_m
              (htr_pid.trans (hr_lca.trans (hlca_eq.trans htnLca0_pid.symm)))
          rw [if_t hrc] at hmate'
          exact ⟨newBid, a, b, hmate', newLcaNode,
            htree'_eq ▸ List.mem_append_right _ List.mem_cons_self, rfl, rfl,
            by change tnLca0.parent = some tn.pid; rw [← htr_eq]; exact htr_par⟩
        · rw [if_f hrc] at hmate'
          refine ⟨r, a, b, hmate', mapNode tr,
            htree'_eq ▸ List.mem_append_left _
              ((hkept_mem _).mpr ⟨tr, htr_m, htr_pid.symm ▸ hrc, rfl⟩),
            htr_pid, htr_even, ?_⟩
          simp [mapNode, htr_par, hnot_c]
      · cases hodd'
    · -- 7. Acyclicity rank function `rank' x := if x = newBid then rank lca else rank x`
      let rank' : ℕ → ℕ := fun x => if x = newBid then rank lca else rank x
      refine ⟨rank', fun tn' htn' par' hpar' => ?_⟩
      rw [htree'_eq, List.mem_append, List.mem_singleton] at htn'
      rcases htn' with hk' | rfl
      · obtain ⟨tn, htn, hnot_c, rfl⟩ := (hkept_mem tn').mp hk'
        have htn_ne : tn.pid ≠ newBid := Nat.ne_of_lt (hold_lt_newBid tn htn)
        cases hp0 : tn.parent with
        | none => simp [mapNode, hp0] at hpar'
        | some par =>
          by_cases hpc : par ∈ cyc
          · have hpeq : par' = newBid := by simpa [mapNode, hp0, hpc] using hpar'.symm
            subst hpeq
            change rank' newBid < rank' tn.pid
            dsimp only [rank']; rw [if_t rfl, if_f htn_ne]
            exact lt_of_le_of_lt (hlca_rank_le par hpc) (hrank tn htn par hp0)
          · have hpeq : par' = par := by simpa [mapNode, hp0, hpc] using hpar'.symm
            subst hpeq
            obtain ⟨tpar, htpar_m, htpar_pid, _, _, _, _, _, _⟩ := hT.2.2.2.2.1 tn htn par' hp0
            have hpar_ne : par' ≠ newBid := htpar_pid ▸ Nat.ne_of_lt (hold_lt_newBid tpar htpar_m)
            change rank' par' < rank' tn.pid
            dsimp only [rank']; rw [if_f hpar_ne, if_f htn_ne]
            exact hrank tn htn par' hp0
      · obtain ⟨tpar, htpar_m, htpar_pid, _, _, _, _, _, _⟩ :=
          hT.2.2.2.2.1 tnLca0 htnLca0_m par' hpar'
        have hpar_ne : par' ≠ newBid := htpar_pid ▸ Nat.ne_of_lt (hold_lt_newBid tpar htpar_m)
        change rank' par' < rank' newBid
        dsimp only [rank']; rw [if_f hpar_ne, if_t rfl]
        have := hrank tnLca0 htnLca0_m par' hpar'
        rwa [htnLca0_pid, ← hlca_eq] at this
  -- Phase potential strictly increases: `cyc` contains an ODD node whose vertex becomes EVEN!
  have hmono_even : ∀ w < N, isEven st.tree (surface st.blossoms w) = true →
      isEven st'.tree (surface st'.blossoms w) = true := by
    intro w hw hev
    rw [hsurf' w hw]
    by_cases hwc : surface st.blossoms w ∈ cyc
    · rw [if_t hwc]
      exact isEven_of_mem hT' (htree'_eq ▸ List.mem_append_right _ List.mem_cons_self) rfl
    · rw [if_f hwc]
      obtain ⟨tn, htn, hpid, hodd, _⟩ := exists_of_isEven hev
      have hm' : mapNode tn ∈ st'.tree :=
        htree'_eq ▸ List.mem_append_left _ ((hkept_mem _).mpr ⟨tn, htn, hpid.symm ▸ hwc, rfl⟩)
      rw [← hpid]
      change isEven st'.tree (mapNode tn).pid = true
      exact isEven_of_mem hT' hm' hodd
  have hex_odd_cyc : ∃ x ∈ cyc, ∃ tx ∈ st.tree, tx.pid = x ∧ tx.isOdd = true := by
    by_cases hPgt : cp < pathP.length
    · obtain ⟨tx, htx_m, htx_pid, htx_odd, _, _⟩ := hP.2.2.2.2.2.2 cp hPgt
      refine ⟨pathP[cp]'hPgt, List.mem_append_left _ ?_, tx, htx_m, htx_pid,
        by rw [htx_odd]; simp only [hcp_odd, beq_self_eq_true]⟩
      rw [List.mem_iff_getElem]; refine ⟨1, by simp [armP]; omega, ?_⟩
      simp only [armP, List.getElem_drop]; exact getElem_idx_eq (by omega)
    · have hQgt : cp < pathQ.length := by
        by_contra hle; have : pathP.length = cp ∧ pathQ.length = cp := by omega
        have hlastP : pathP[cp - 1]'(by omega) = tp.pid := by
          have := hP.2.2.2.2.1
          rw [List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (show pathP.length - 1 < pathP.length by omega),
            Option.some.injEq] at this
          exact (getElem_idx_eq (by omega)).trans this
        have hlastQ : pathQ[cp - 1]'(by omega) = tq.pid := by
          have := hQ.2.2.2.2.1
          rw [List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (show pathQ.length - 1 < pathQ.length by omega),
            Option.some.injEq] at this
          exact (getElem_idx_eq (by omega)).trans this
        have heq := hcp_eq (cp - 1) (by omega)
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
        exact hne_pq (hlastP.symm.trans (heq.trans hlastQ))
      obtain ⟨tx, htx_m, htx_pid, htx_odd, _, _⟩ := hQ.2.2.2.2.2.2 cp hQgt
      refine ⟨pathQ[cp]'hQgt, List.mem_append_right _ ?_, tx, htx_m, htx_pid,
        by rw [htx_odd]; simp only [hcp_odd, beq_self_eq_true]⟩
      rw [List.mem_reverse, List.mem_iff_getElem]; refine ⟨0, by simp [armQ]; omega, ?_⟩
      simp only [armQ, List.getElem_drop]; exact getElem_idx_eq (by omega)
  obtain ⟨xOdd, hxOdd_cyc, txOdd, htxOdd_m, htxOdd_pid, htxOdd_odd⟩ := hex_odd_cyc
  obtain ⟨vOdd, hvOdd_lt, hvOdd_surf⟩ := hT.2.1 txOdd htxOdd_m
  have heven_lt : evenVertexCount N st < evenVertexCount N st' := by
    refine filter_length_lt_of_imp (List.range N) _ _
      (fun w hw => hmono_even w (List.mem_range.mp hw))
      ⟨vOdd, List.mem_range.mpr hvOdd_lt, ?_, ?_⟩
    · simp_rw [isEven_eq]; rw [hvOdd_surf, hT.treeNode?_eq_some_of_mem htxOdd_m]; simp [htxOdd_odd]
    · rw [hsurf' vOdd hvOdd_lt, if_t (hvOdd_surf ▸ htxOdd_pid ▸ hxOdd_cyc)]
      exact isEven_of_mem hT' (htree'_eq ▸ List.mem_append_right _ List.mem_cons_self) rfl
  have hnonEven_le : nonEvenBlossomCount st' ≤ nonEvenBlossomCount st := by
    have hfilt_eq : nonEvenBlossomCount st' =
        ((st.blossoms ++ [newB]).filter fun B =>
          match B.members.head? with
          | none => false
          | some w => !isEven st'.tree (surface st'.blossoms w)).length :=
      congrArg (fun L => (L.filter fun B =>
        match B.members.head? with
        | none => false
        | some w => !isEven st'.tree (surface st'.blossoms w)).length) hB'_eq
    rw [hfilt_eq, List.filter_append, List.length_append]
    simp_rw [nonEvenBlossomCount_eq]
    have hnewB_zero : ([newB].filter fun B =>
        match B.members.head? with
        | none => false
        | some w => !isEven st'.tree (surface st'.blossoms w)).length = 0 := by
      simp only [List.filter_cons, List.filter_nil]
      cases hh : newB.members.head? with
      | none => simp
      | some w0 =>
        have hw0_mem : w0 ∈ newB.members := List.mem_of_head? hh
        have hw0_lt : w0 < N :=
          (hB'.2.2.1 newB (hB'_eq ▸ List.mem_append_right _ List.mem_cons_self)).2.1 w0 hw0_mem
        have hw0_s : surface st'.blossoms w0 = newBid := by
          rw [hsurf' w0 hw0_lt, if_t ((hsurf_in_mems w0 hw0_lt).mp hw0_mem)]
        have hw0_ev : isEven st'.tree (surface st'.blossoms w0) = true :=
          hw0_s ▸ isEven_of_mem hT' (htree'_eq ▸ List.mem_append_right _ List.mem_cons_self) rfl
        simp [hw0_ev]
    rw [hnewB_zero, Nat.add_zero]
    refine filter_length_le_of_imp st.blossoms _ _ fun B hBm hB' => ?_
    cases hh : B.members.head? with
    | none => simp [hh] at hB'
    | some w =>
      have hw_lt : w < N := (hB.2.2.1 B hBm).2.1 w (List.mem_of_head? hh)
      simp only [hh, Bool.not_eq_true'] at hB' ⊢
      by_contra hne
      have hev : isEven st.tree (surface st.blossoms w) = true := by
        cases h : isEven st.tree (surface st.blossoms w) <;> simp_all
      have := hmono_even w hw_lt hev
      rw [hB'] at this; cases this
  have hpot : phasePotential N st < phasePotential N st' := by
    simp_rw [phasePotential_eq]; omega
  have h8 : (8 : ℤ) ^ k * M₀ ≤ (8 : ℤ) ^ (k + 1) * M₀ := by
    have : (8 : ℤ) ^ k ≤ (8 : ℤ) ^ (k + 1) := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℤ) < 8) k]
    exact mul_le_mul_of_nonneg_right this hM0_nn
  refine ⟨rfl, rfl, ⟨hM, hy_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB', hT'⟩, hpot⟩
  · intro B' hB'm
    rw [hB'_eq, List.mem_append, List.mem_singleton] at hB'm
    rcases hB'm with hold | rfl
    · exact hz_nn B' hold
    · rw [hnewB_z]
  · intro x hx y hy hne; rw [hslack]; exact hfeas x hx y hy hne
  · intro e he; rw [hslack]; exact hM_tight e he
  · intro w hw; exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hy_div w hw)
  · intro B' hB'm
    rw [hB'_eq, List.mem_append, List.mem_singleton] at hB'm
    rcases hB'm with hold | rfl
    · exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hz_div B' hold)
    · rw [hnewB_z]; exact dvd_zero _
  · intro w hw; exact (hy_bd w hw).trans h8
  · intro B' hB'm
    rw [hB'_eq, List.mem_append, List.mem_singleton] at hB'm
    rcases hB'm with hold | rfl
    · exact (hz_bd B' hold).trans h8
    · rw [hnewB_z, abs_zero]; positivity
  · change newBid + 1 ≤ N + (k + 1); omega


end PaperLib.Complexity.Edmonds
