module

public import PaperLib.Computability.Complexity.EdmondsMatching.Rebase
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Edmonds' Maximum Weight Matching Algorithm: Augmentation (Case 3a)

This module proves invariant preservation and matching-cardinality progress for `augmentStep`
(Case 3a of Edmonds' primal-dual blossom algorithm: augmenting the matching along an alternating
surface path joining two distinct trees via a tight EVEN--EVEN edge, rebasing all visited blossoms
top-down via `rebaseOneBlossom`, and reinitializing the alternating forest).

## Main results

* `PaperLib.Complexity.Edmonds.augmentStep_inv`: `augmentStep` preserves `EdmondsInv` (advancing
  the iteration counter from `k` to `k + 1`) and strictly increases `st.matching.length` by `1`.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
-/

public section

namespace PaperLib.Complexity.Edmonds

/-! ### Specification of `armAugmentData` -/

private theorem getD_flatMap_pair {α : Type*} (m : ℕ) (f : ℕ → α × α) (d : α)
    {k : ℕ} (hk : k < 2 * m) :
    ((List.range m).flatMap fun t => [(f t).1, (f t).2]).getD k d =
      if k % 2 = 0 then (f (k / 2)).1 else (f (k / 2)).2 := by
  induction m generalizing k with
  | zero => omega
  | succ m' ihm =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlenm : ((List.range m').flatMap fun t => [(f t).1, (f t).2]).length = 2 * m' := by
      simpa using length_flatMap_pair (List.range m') (fun t => (f t).1) (fun t => (f t).2)
    have hlen2 : (((List.range m').flatMap fun t => [(f t).1, (f t).2]) ++
        [(f m').1, (f m').2]).length = 2 * m' + 2 := by simp [hlenm]
    by_cases hkm : k < 2 * m'
    · rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
        ← List.getD_eq_getElem _ _ (by omega)]
      exact ihm hkm
    · rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
      rcases show k = 2 * m' ∨ k = 2 * m' + 1 by omega with rfl | rfl
      · simp [hlenm]
      · simp [hlenm, show 2 * m' + 1 - 2 * m' = 1 by omega, show (2 * m' + 1) / 2 = m' by omega]

private theorem armAugmentData_spec {N : ℕ} {W : List ℤ} {T : ℕ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hM : IsMatchingList N st.matching)
    (hB : BlossomInv N W st) (hT : TreeInv N W st)
    {tp : TreeNode} (htp : tp ∈ st.tree) (hp_even : tp.isOdd = false)
    {endV : ℕ} (hendV : endV ∈ membersOf N st.blossoms tp.pid) :
    let path := pathFromRoot N st.tree tp.pid
    let a := path.length / 2
    let (rem, add, reqs) := armAugmentData st.tree path endV
    path.length = 2 * a + 1 ∧
    rem.length = a ∧ add.length = a ∧
    rem.Nodup ∧
    (∀ e ∈ rem, e ∈ st.matching ∧
      surface st.blossoms e.1 ≠ surface st.blossoms e.2 ∧
      surface st.blossoms e.1 ∈ path ∧ surface st.blossoms e.2 ∈ path) ∧
    add.Nodup ∧
    (∀ e ∈ add, e.1 < e.2 ∧ e.2 < N ∧ slack N W st e.1 e.2 = 0 ∧ e ∉ st.matching ∧
      surface st.blossoms e.1 ≠ surface st.blossoms e.2 ∧
      surface st.blossoms e.1 ∈ path ∧ surface st.blossoms e.2 ∈ path) ∧
    reqs.map Prod.fst = path ∧
    (∀ r ∈ reqs, r.2 ∈ membersOf N st.blossoms r.1) ∧
    (∀ w < N,
      (vdeg add w : ℤ) + (if w = endV then 1 else 0) =
        (reqs.map fun r => if w = r.2 then (1 : ℤ) else 0).sum) ∧
    (∀ w < N,
      (vdeg rem w : ℤ) + (if w = oldBase hM hB tp.root then 1 else 0) =
        (reqs.map fun r => if w = oldBase hM hB r.1 then (1 : ℤ) else 0).sum) := by
  have hP := hT.pathFromRoot_spec htp; dsimp only at hP
  set path := pathFromRoot N st.tree tp.pid with hpath_def
  set a := path.length / 2 with ha_def
  have hP_pos : 0 < path.length := List.length_pos_of_ne_nil hP.1
  have hP_odd : path.length = 2 * a + 1 := by
    have hodd := (hT.lca_isEven hM hB htp htp hp_even hp_even rfl).2.1
    rw [← hpath_def] at hodd
    omega
  have hpath_elem : ∀ i (hi : i < path.length),
      ∃ tx ∈ st.tree, tx.pid = path[i] ∧ tx.isOdd = (i % 2 == 1) ∧
        (i = 0 → tx.parent = none) ∧
        (∀ hpos : 0 < i, tx.parent = some (path[i - 1]'(by omega))) := hP.2.2.2.2.2.2
  have hpath_getD : ∀ i (hi : i < path.length), path.getD i 0 = path[i] := fun i hi =>
    List.getD_eq_getElem _ _ hi
  have hpath_inj : ∀ i j (hi : i < path.length) (hj : j < path.length),
      path[i] = path[j] → i = j := by
    intro i j hi hj heq
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP.2.1)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
    simpa using hfin
  have hsurf_of : ∀ {t : TreeNode} {x : ℕ}, t ∈ st.tree → x ∈ membersOf N st.blossoms t.pid →
      surface st.blossoms x = t.pid := fun ht hx => by
    obtain ⟨v, hv, h⟩ := hT.2.1 _ ht
    rw [← h] at hx ⊢; exact hB.surface_eq_of_mem_surface hv hx
  have hlt_of : ∀ {t : TreeNode} {x : ℕ}, t ∈ st.tree → x ∈ membersOf N st.blossoms t.pid →
      x < N := fun {t x} ht hx => by
    obtain ⟨v, hv, h⟩ := hT.2.1 _ ht
    exact (hB.membersOf_nodup_and_lt (h ▸ hB.surface_lt_or_mem hv)).2.1 x hx
  have hget_idx : ∀ {i j : ℕ} {hi : i < path.length} {hj : j < path.length},
      i = j → path[i] = path[j] := fun h => by subst h; rfl
  have hrem_step : ∀ t (ht : t < a),
      let xEven := path.getD (2 * t + 2) 0
      let pe := (treeNode? st.tree xEven).elim (0, 0) TreeNode.parentEdge
      canonEdge pe.1 pe.2 ∈ st.matching ∧
      surface st.blossoms pe.1 = path[2 * t + 2]'(by omega) ∧
      surface st.blossoms pe.2 = path[2 * t + 1]'(by omega) ∧
      pe.1 = oldBase hM hB (path[2 * t + 2]'(by omega)) ∧
      pe.2 = oldBase hM hB (path[2 * t + 1]'(by omega)) ∧
      pe.1 ≠ pe.2 := by
    intro t ht
    obtain ⟨tx, htx_m, htx_pid, htx_odd, _, htx_par⟩ := hpath_elem (2 * t + 2) (by omega)
    have hpar : tx.parent = some (path[2 * t + 1]'(by omega)) := by
      rw [htx_par (by omega)]; exact congrArg some (hget_idx (by omega))
    have hev : tx.isOdd = false := by rw [htx_odd]; simp
    obtain ⟨tpar, htpar_m, htpar_pid, _, _, he1, he2, _, heM⟩ := hT.2.2.2.2.1 tx htx_m _ hpar
    have hM_e := heM hev
    have hfind : treeNode? st.tree (path.getD (2 * t + 2) 0) = some tx := by
      rw [hpath_getD _ (by omega), ← htx_pid]; exact hT.treeNode?_eq_some_of_mem htx_m
    have hpe : (treeNode? st.tree (path.getD (2 * t + 2) 0)).elim (0, 0) TreeNode.parentEdge =
        tx.parentEdge := by rw [hfind]; rfl
    dsimp only; rw [hpe]
    have hs1 : surface st.blossoms tx.parentEdge.1 = path[2 * t + 2]'(by omega) :=
      (hsurf_of htx_m he1).trans htx_pid
    have hs2 : surface st.blossoms tx.parentEdge.2 = path[2 * t + 1]'(by omega) :=
      (hsurf_of htpar_m (htpar_pid.symm ▸ he2)).trans htpar_pid
    have hne_p : path[2 * t + 2]'(by omega) ≠ path[2 * t + 1]'(by omega) := fun h => by
      have := hpath_inj (2 * t + 2) (2 * t + 1) (by omega) (by omega) h; omega
    have hpid1 : path[2 * t + 2]'(by omega) < N ∨
        ∃ B ∈ st.blossoms, B.bid = path[2 * t + 2]'(by omega) := by
      obtain ⟨v, hv, h⟩ := hT.2.1 tx htx_m; exact htx_pid ▸ h ▸ hB.surface_lt_or_mem hv
    have hpid2 : path[2 * t + 1]'(by omega) < N ∨
        ∃ B ∈ st.blossoms, B.bid = path[2 * t + 1]'(by omega) := by
      obtain ⟨v, hv, h⟩ := hT.2.1 tpar htpar_m; exact htpar_pid ▸ h ▸ hB.surface_lt_or_mem hv
    have hnot2 : tx.parentEdge.2 ∉ membersOf N st.blossoms (path[2 * t + 2]'(by omega)) :=
      fun h => hne_p.symm (hs2.symm.trans ((hsurf_of htx_m (htx_pid.symm ▸ h)).trans htx_pid))
    have hnot1 : tx.parentEdge.1 ∉ membersOf N st.blossoms (path[2 * t + 1]'(by omega)) :=
      fun h => hne_p (hs1.symm.trans ((hsurf_of htpar_m (htpar_pid.symm ▸ h)).trans htpar_pid))
    refine ⟨hM_e, hs1, hs2,
      oldBase_eq_of_crossing hM hB hpid1 hM_e (htx_pid ▸ he1) hnot2,
      oldBase_eq_of_crossing hM hB hpid2 (canonEdge_comm _ _ ▸ hM_e) he2 hnot1,
      fun h => hne_p (hs1.symm.trans ((congrArg (surface st.blossoms) h).trans hs2))⟩
  have hadd_step : ∀ t (ht : t < a),
      let xOdd := path.getD (2 * t + 1) 0
      let pe := (treeNode? st.tree xOdd).elim (0, 0) TreeNode.parentEdge
      pe.1 ∈ membersOf N st.blossoms (path[2 * t + 1]'(by omega)) ∧
      pe.2 ∈ membersOf N st.blossoms (path[2 * t]'(by omega)) ∧
      surface st.blossoms pe.1 = path[2 * t + 1]'(by omega) ∧
      surface st.blossoms pe.2 = path[2 * t]'(by omega) ∧
      pe.1 < N ∧ pe.2 < N ∧ pe.1 ≠ pe.2 ∧
      slack N W st (canonEdge pe.1 pe.2).1 (canonEdge pe.1 pe.2).2 = 0 ∧
      canonEdge pe.1 pe.2 ∉ st.matching := by
    intro t ht
    obtain ⟨tx, htx_m, htx_pid, htx_odd, _, htx_par⟩ := hpath_elem (2 * t + 1) (by omega)
    have hpar : tx.parent = some (path[2 * t]'(by omega)) := by
      rw [htx_par (by omega)]; exact congrArg some (hget_idx (by omega))
    obtain ⟨tpar, htpar_m, htpar_pid, _, _, he1, he2, hsk, _⟩ := hT.2.2.2.2.1 tx htx_m _ hpar
    have hfind : treeNode? st.tree (path.getD (2 * t + 1) 0) = some tx := by
      rw [hpath_getD _ (by omega), ← htx_pid]; exact hT.treeNode?_eq_some_of_mem htx_m
    have hpe : (treeNode? st.tree (path.getD (2 * t + 1) 0)).elim (0, 0) TreeNode.parentEdge =
        tx.parentEdge := by rw [hfind]; rfl
    dsimp only; rw [hpe]
    have hs1 : surface st.blossoms tx.parentEdge.1 = path[2 * t + 1]'(by omega) :=
      (hsurf_of htx_m he1).trans htx_pid
    have hs2 : surface st.blossoms tx.parentEdge.2 = path[2 * t]'(by omega) :=
      (hsurf_of htpar_m (htpar_pid.symm ▸ he2)).trans htpar_pid
    have hne_p : path[2 * t + 1]'(by omega) ≠ path[2 * t]'(by omega) := fun h => by
      have := hpath_inj (2 * t + 1) (2 * t) (by omega) (by omega) h; omega
    have h1lt := hlt_of htx_m he1
    have h2lt := hlt_of htpar_m (htpar_pid.symm ▸ he2)
    have hne_v : tx.parentEdge.1 ≠ tx.parentEdge.2 := fun h =>
      hne_p (hs1.symm.trans ((congrArg (surface st.blossoms) h).trans hs2))
    have hsk_can : slack N W st (canonEdge tx.parentEdge.1 tx.parentEdge.2).1
        (canonEdge tx.parentEdge.1 tx.parentEdge.2).2 = 0 := by
      rcases canonEdge_mem_endpoints (a := tx.parentEdge.1) (b := tx.parentEdge.2) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hsk
      · rw [h1, h2, slack_comm hW st h2lt h1lt]; exact hsk
    have hnotM : canonEdge tx.parentEdge.1 tx.parentEdge.2 ∉ st.matching := by
      intro hinM
      obtain ⟨hM_rem, hs1r, hs2r, _, _, _⟩ := hrem_step t ht
      have hne_20 : path[2 * t + 2]'(by omega) ≠ path[2 * t]'(by omega) := fun h => by
        have := hpath_inj (2 * t + 2) (2 * t) (by omega) (by omega) h; omega
      have hne_12 : path[2 * t + 1]'(by omega) ≠ path[2 * t + 2]'(by omega) := fun h => by
        have := hpath_inj (2 * t + 1) (2 * t + 2) (by omega) (by omega) h; omega
      have hm1 := (hB.surfaceMate?_eq_some_iff hM (htx_pid ▸ hT.2.1 tx htx_m)
        (path[2 * t]'(by omega)) tx.parentEdge.1 tx.parentEdge.2).mpr ⟨hinM, hs1, hs2, hne_p⟩
      have hm2 := (hB.surfaceMate?_eq_some_iff hM (htx_pid ▸ hT.2.1 tx htx_m)
        (path[2 * t + 2]'(by omega)) _ _).mpr ⟨canonEdge_comm _ _ ▸ hM_rem, hs2r, hs1r, hne_12⟩
      exact hne_20 (congrArg Prod.fst (Option.some.inj (hm2.symm.trans hm1)))
    exact ⟨htx_pid ▸ he1, he2, hs1, hs2, h1lt, h2lt, hne_v, hsk_can, hnotM⟩
  dsimp only; rw [armAugmentData_eq]; dsimp only
  have hlast_eq : path[2 * a]'(by omega) = tp.pid := by
    have : path.getLast? = some tp.pid := hP.2.2.2.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
    exact (show path[2 * a]'(by omega) = path[path.length - 1]'(by omega) by congr 1; omega).trans
      this
  have hfirst_eq : path[0]'(by omega) = tp.root := by
    have : path.head? = some tp.root := hP.2.2.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
    exact this
  refine ⟨hP_odd, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [List.mem_range] at ht₁ ht₂
    obtain ⟨_, hs1a, hs2a, _, _, _⟩ := hrem_step t₁ ht₁
    obtain ⟨_, hs1b, hs2b, _, _, _⟩ := hrem_step t₂ ht₂
    rcases canonEdge_eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := hpath_inj (2 * t₁ + 2) (2 * t₂ + 2) (by omega) (by omega)
        (hs1a.symm.trans ((congrArg (surface st.blossoms) h1).trans hs1b))
      omega
    · have := hpath_inj (2 * t₁ + 2) (2 * t₂ + 1) (by omega) (by omega)
        (hs1a.symm.trans ((congrArg (surface st.blossoms) h1).trans hs2b))
      omega
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at ht
    obtain ⟨hM_e, hs1, hs2, _, _, _⟩ := hrem_step t ht
    have hne : path[2 * t + 2]'(by omega) ≠ path[2 * t + 1]'(by omega) := fun h => by
      have := hpath_inj (2 * t + 2) (2 * t + 1) (by omega) (by omega) h; omega
    refine ⟨hM_e, ?_, ?_, ?_⟩ <;>
    · rcases canonEdge_mem_endpoints (a := ((treeNode? st.tree (path.getD (2 * t + 2) 0)).elim
          (0, 0) TreeNode.parentEdge).1)
        (b := ((treeNode? st.tree (path.getD (2 * t + 2) 0)).elim
          (0, 0) TreeNode.parentEdge).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, hs1, hs2]; first | exact hne | exact List.getElem_mem _
      · simp only [h1, h2, hs1, hs2]; first | exact hne.symm | exact List.getElem_mem _
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [List.mem_range] at ht₁ ht₂
    obtain ⟨_, _, hs1a, hs2a, _, _, _, _, _⟩ := hadd_step t₁ ht₁
    obtain ⟨_, _, hs1b, hs2b, _, _, _, _, _⟩ := hadd_step t₂ ht₂
    rcases canonEdge_eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := hpath_inj (2 * t₁ + 1) (2 * t₂ + 1) (by omega) (by omega)
        (hs1a.symm.trans ((congrArg (surface st.blossoms) h1).trans hs1b))
      omega
    · have := hpath_inj (2 * t₁ + 1) (2 * t₂) (by omega) (by omega)
        (hs1a.symm.trans ((congrArg (surface st.blossoms) h1).trans hs2b))
      omega
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at ht
    obtain ⟨_, _, hs1, hs2, h1lt, h2lt, hne_v, hsk_can, hnotM⟩ := hadd_step t ht
    have hne : path[2 * t + 1]'(by omega) ≠ path[2 * t]'(by omega) := fun h => by
      have := hpath_inj (2 * t + 1) (2 * t) (by omega) (by omega) h; omega
    have hlt2 : (canonEdge ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim (0, 0)
        TreeNode.parentEdge).1 ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim (0, 0)
        TreeNode.parentEdge).2).2 < N := by
      rcases canonEdge_mem_endpoints (a := ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim
          (0, 0) TreeNode.parentEdge).1)
        (b := ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim
          (0, 0) TreeNode.parentEdge).2) with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact h2lt
      · rw [h2]; exact h1lt
    refine ⟨canonEdge_fst_lt_snd hne_v, hlt2, hsk_can, hnotM, ?_, ?_, ?_⟩ <;>
    · rcases canonEdge_mem_endpoints (a := ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim
          (0, 0) TreeNode.parentEdge).1)
        (b := ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim
          (0, 0) TreeNode.parentEdge).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, hs1, hs2]; first | exact hne | exact List.getElem_mem _
      · simp only [h1, h2, hs1, hs2]; first | exact hne.symm | exact List.getElem_mem _
  · have hlen_fm : ((List.range a).flatMap fun t =>
        let xEven := path.getD (2 * t) 0
        let xOdd := path.getD (2 * t + 1) 0
        let pe := (treeNode? st.tree xOdd).elim (0, 0) TreeNode.parentEdge
        [(xEven, pe.2), (xOdd, pe.1)]).length = 2 * a := by
      simpa using length_flatMap_pair (List.range a)
        (fun t => (path.getD (2 * t) 0,
          ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim (0, 0) TreeNode.parentEdge).2))
        (fun t => (path.getD (2 * t + 1) 0,
          ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim (0, 0) TreeNode.parentEdge).1))
    apply List.ext_getElem
    · simp only [List.length_map, List.length_append, List.length_singleton]
      rw [← ha_def, hlen_fm]; omega
    · intro i hi1 hi2
      simp only [List.getElem_map]
      by_cases hlast : i = 2 * a
      · subst hlast
        rw [List.getElem_append_right (by rw [← ha_def, hlen_fm])]
        simp only [← ha_def, hlen_fm, Nat.sub_self, List.getElem_cons_zero]
        exact hpath_getD (2 * a) (by omega)
      · have hilt : i < 2 * a := by omega
        rw [List.getElem_append_left (by rw [← ha_def, hlen_fm]; omega)]
        have hget := getD_flatMap_pair a (fun t =>
          let xEven := path.getD (2 * t) 0
          let xOdd := path.getD (2 * t + 1) 0
          let pe := (treeNode? st.tree xOdd).elim (0, 0) TreeNode.parentEdge
          ((xEven, pe.2), (xOdd, pe.1))) (0, 0) hilt
        rw [← List.getD_eq_getElem _ (0, 0) (by rw [← ha_def, hlen_fm]; omega), ← ha_def, hget]
        split_ifs with hev
        · dsimp only; rw [show 2 * (i / 2) = i by omega, hpath_getD i hi2]
        · dsimp only; rw [show 2 * (i / 2) + 1 = i by omega, hpath_getD i hi2]
  · intro r hr
    rw [List.mem_append, List.mem_flatMap, List.mem_singleton] at hr
    rcases hr with ⟨t, ht, hrt⟩ | rfl
    · rw [List.mem_range] at ht
      obtain ⟨he1, he2, _, _, _, _, _, _, _⟩ := hadd_step t (ha_def ▸ ht)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
      rcases hrt with rfl | rfl
      · exact (hpath_getD (2 * t) (by omega)).symm ▸ he2
      · exact (hpath_getD (2 * t + 1) (by omega)).symm ▸ he1
    · rw [← ha_def, hpath_getD (2 * a) (by omega), hlast_eq]; exact hendV
  · intro w _
    rw [vdeg_eq_sum_endpoints (fun e he => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at ht
      exact Nat.ne_of_lt (canonEdge_fst_lt_snd (hadd_step t (ha_def ▸ ht)).2.2.2.2.2.2.1))]
    rw [List.map_map, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_flatMap, list_sum_flatMap]
    congr 1
    apply congrArg List.sum; refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rcases canonEdge_mem_endpoints (a := ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim
        (0, 0) TreeNode.parentEdge).1)
      (b := ((treeNode? st.tree (path.getD (2 * t + 1) 0)).elim
        (0, 0) TreeNode.parentEdge).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, add_comm]
    · rw [h1, h2]
  · intro w _
    rw [vdeg_eq_sum_endpoints (fun e he => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at ht
      exact Nat.ne_of_lt (canonEdge_fst_lt_snd (hrem_step t (ha_def ▸ ht)).2.2.2.2.2))]
    rw [List.map_map, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_flatMap, list_sum_flatMap]
    have htele : ∀ m ≤ a,
        ((List.range m).map fun t =>
          (if w = (canonEdge ((treeNode? st.tree (path.getD (2 * t + 2) 0)).elim (0, 0)
            TreeNode.parentEdge).1 ((treeNode? st.tree (path.getD (2 * t + 2) 0)).elim (0, 0)
            TreeNode.parentEdge).2).1 then (1 : ℤ) else 0) +
          (if w = (canonEdge ((treeNode? st.tree (path.getD (2 * t + 2) 0)).elim (0, 0)
            TreeNode.parentEdge).1 ((treeNode? st.tree (path.getD (2 * t + 2) 0)).elim (0, 0)
            TreeNode.parentEdge).2).2 then 1 else 0)).sum +
        (if w = oldBase hM hB (path.getD 0 0) then (1 : ℤ) else 0) =
        ((List.range m).map fun t =>
          (if w = oldBase hM hB (path.getD (2 * t) 0) then (1 : ℤ) else 0) +
          (if w = oldBase hM hB (path.getD (2 * t + 1) 0) then 1 else 0)).sum +
        (if w = oldBase hM hB (path.getD (2 * m) 0) then 1 else 0) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m' ihm =>
        have ih' := ihm (by omega)
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        obtain ⟨_, _, _, hb1, hb2, _⟩ := hrem_step m' (by omega)
        have hstep_eq :
            (if w = (canonEdge ((treeNode? st.tree (path.getD (2 * m' + 2) 0)).elim (0, 0)
              TreeNode.parentEdge).1 ((treeNode? st.tree (path.getD (2 * m' + 2) 0)).elim (0, 0)
              TreeNode.parentEdge).2).1 then (1 : ℤ) else 0) +
            (if w = (canonEdge ((treeNode? st.tree (path.getD (2 * m' + 2) 0)).elim (0, 0)
              TreeNode.parentEdge).1 ((treeNode? st.tree (path.getD (2 * m' + 2) 0)).elim (0, 0)
              TreeNode.parentEdge).2).2 then 1 else 0) =
            (if w = oldBase hM hB (path.getD (2 * m' + 1) 0) then (1 : ℤ) else 0) +
            (if w = oldBase hM hB (path.getD (2 * (m' + 1)) 0) then 1 else 0) := by
          rcases canonEdge_mem_endpoints
              (a := ((treeNode? st.tree (path.getD (2 * m' + 2) 0)).elim
                (0, 0) TreeNode.parentEdge).1)
              (b := ((treeNode? st.tree (path.getD (2 * m' + 2) 0)).elim
                (0, 0) TreeNode.parentEdge).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, hb1, hb2, hpath_getD (2 * m' + 1) (by omega),
              show 2 * (m' + 1) = 2 * m' + 2 by omega, hpath_getD (2 * m' + 2) (by omega),
              add_comm]
          · rw [h1, h2, hb1, hb2, hpath_getD (2 * m' + 1) (by omega),
              show 2 * (m' + 1) = 2 * m' + 2 by omega, hpath_getD (2 * m' + 2) (by omega)]
        linarith
    have hmain := htele a le_rfl
    rw [hpath_getD 0 (by omega), hfirst_eq] at hmain
    rw [← ha_def]
    simpa only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] using hmain

/-! ### Main theorem: `augmentStep_inv` -/

/-- **Case 3a (Augment) Invariant and Progress**: augmenting along a tight edge `(u, v)` between
two EVEN surface pseudonodes in distinct trees preserves `EdmondsInv` (with `k + 1`) and increases
`st.matching.length` by exactly `1`. -/
theorem augmentStep_inv {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st) (hk : k + 1 ≤ T)
    {u v : ℕ} (hu : u < N) (hv : v < N) (hsk_uv : slack N W st u v = 0)
    {tp tq : TreeNode} (htp : tp ∈ st.tree) (htq : tq ∈ st.tree)
    (hp_even : tp.isOdd = false) (hq_even : tq.isOdd = false)
    (hp_pid : tp.pid = surface st.blossoms u) (hq_pid : tq.pid = surface st.blossoms v)
    (hroot_ne : tp.root ≠ tq.root) :
    let st' := augmentStep N st u v (surface st.blossoms u) (surface st.blossoms v)
    st'.matching.length = st.matching.length + 1 ∧
    EdmondsInv N W T (k + 1) M₀ st' := by
  dsimp only
  rw [← hp_pid, ← hq_pid]
  rcases hInv with ⟨hM, hy_len, hz_nn, hfeas, hM_tight, hy_div, hz_div, hy_bd, hz_bd,
    hnext, hB, hT⟩
  have hM0_nn : 0 ≤ M₀ := by
    have h0 := hy_bd 0 (by have := hW.1; omega)
    have hpow : (0 : ℤ) < (8 : ℤ) ^ k := by positivity
    nlinarith [abs_nonneg (st.y.getD 0 0)]
  have hu_mem : u ∈ membersOf N st.blossoms tp.pid := hp_pid ▸ hB.mem_membersOf_surface hu
  have hv_mem : v ∈ membersOf N st.blossoms tq.pid := hq_pid ▸ hB.mem_membersOf_surface hv
  have hArmP := armAugmentData_spec hW hM hB hT htp hp_even hu_mem
  have hArmQ := armAugmentData_spec hW hM hB hT htq hq_even hv_mem
  set pathP := pathFromRoot N st.tree tp.pid with hpathP_def
  set pathQ := pathFromRoot N st.tree tq.pid with hpathQ_def
  obtain ⟨hP_odd, hremP_len, haddP_len, hremP_nd, hremP_el, haddP_nd, haddP_el, hreqP_fst,
    hreqP_mem, haddP_deg, hremP_deg⟩ := hArmP
  obtain ⟨hQ_odd, hremQ_len, haddQ_len, hremQ_nd, hremQ_el, haddQ_nd, haddQ_el, hreqQ_fst,
    hreqQ_mem, haddQ_deg, hremQ_deg⟩ := hArmQ
  have hspecP := hT.pathFromRoot_spec htp; dsimp only at hspecP
  have hspecQ := hT.pathFromRoot_spec htq; dsimp only at hspecQ
  have hPQ_disj : ∀ x ∈ pathP, x ∉ pathQ := by
    intro x hxP hxQ
    obtain ⟨t1, ht1_m, ht1_pid, ht1_r⟩ := hspecP.2.2.2.2.2.1 x hxP
    obtain ⟨t2, ht2_m, ht2_pid, ht2_r⟩ := hspecQ.2.2.2.2.2.1 x hxQ
    have := hT.eq_of_pid_eq ht1_m ht2_m (ht1_pid.trans ht2_pid.symm)
    subst this; exact hroot_ne (ht1_r.symm.trans ht2_r)
  have hp_in_P : tp.pid ∈ pathP := List.mem_of_getLast? hspecP.2.2.2.2.1
  have hq_in_Q : tq.pid ∈ pathQ := List.mem_of_getLast? hspecQ.2.2.2.2.1
  have hsurf_uv_ne : surface st.blossoms u ≠ surface st.blossoms v := fun h =>
    hPQ_disj tp.pid hp_in_P ((hp_pid.trans (h.trans hq_pid.symm)) ▸ hq_in_Q)
  have huv_ne : u ≠ v := fun h => hsurf_uv_ne (congrArg _ h)
  have huv_notM : canonEdge u v ∉ st.matching := by
    intro hinM
    have hm := (hB.surfaceMate?_eq_some_iff hM ⟨u, hu, rfl⟩ (surface st.blossoms v) u v).mpr
      ⟨hinM, rfl, rfl, hsurf_uv_ne⟩
    cases hpar : tp.parent with
    | none =>
      have hexp := (hT.2.2.1 tp.pid (hT.2.1 tp htp)).mpr ⟨tp, htp, rfl, hpar⟩
      rw [hp_pid, hm] at hexp; simp at hexp
    | some par =>
      obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, _, he1, he2, _, heM⟩ :=
        hT.2.2.2.2.1 tp htp par hpar
      have hM_par := heM hp_even
      have hne_par : tp.pid ≠ par := fun h => by
        have := hT.eq_of_pid_eq htp htpar_m (h.trans htpar_pid.symm)
        subst this; rw [hp_even] at htpar_odd; simp at htpar_odd
      have hs1 : surface st.blossoms tp.parentEdge.1 = tp.pid := by
        rw [hp_pid] at he1 ⊢; exact hB.surface_eq_of_mem_surface hu he1
      have hs2 : surface st.blossoms tp.parentEdge.2 = par := by
        obtain ⟨w, hw, hws⟩ := hT.2.1 tpar htpar_m
        rw [htpar_pid] at hws; rw [← hws] at he2 ⊢; exact hB.surface_eq_of_mem_surface hw he2
      have hm2 := (hB.surfaceMate?_eq_some_iff hM ⟨u, hu, hp_pid.symm⟩ par
        tp.parentEdge.1 tp.parentEdge.2).mpr ⟨hM_par, hs1, hs2, hne_par⟩
      rw [hp_pid] at hm2
      have hq_par : surface st.blossoms v = par :=
        congrArg Prod.fst (Option.some.inj (hm.symm.trans hm2))
      have := hT.eq_of_pid_eq htq htpar_m (hq_pid.trans (hq_par.trans htpar_pid.symm))
      subst this; rw [hp_even, hq_even] at htpar_odd; simp at htpar_odd
  let remP := (armAugmentData st.tree pathP u).1
  let addP := (armAugmentData st.tree pathP u).2.1
  let reqP := (armAugmentData st.tree pathP u).2.2
  let remQ := (armAugmentData st.tree pathQ v).1
  let addQ := (armAugmentData st.tree pathQ v).2.1
  let reqQ := (armAugmentData st.tree pathQ v).2.2
  let rem0 := remP ++ remQ
  let add0 := canonEdge u v :: (addP ++ addQ)
  let req0 := reqP ++ reqQ
  let M0 := (st.matching.filter fun e => !decide (e ∈ rem0)) ++ add0
  have hrem0_nd : rem0.Nodup := by
    rw [List.nodup_append]; refine ⟨hremP_nd, hremQ_nd, fun a ha b hb hab => ?_⟩
    subst hab; exact hPQ_disj _ (hremP_el a ha).2.2.1 (hremQ_el a hb).2.2.1
  have hadd0_nd : add0.Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun h => ?_, haddP_nd, haddQ_nd, fun a ha b hb hab => ?_⟩
    · rw [List.mem_append] at h
      rcases h with hP | hQ
      · have hs := (haddP_el _ hP).2.2.2.2.2
        rcases canonEdge_mem_endpoints (a := u) (b := v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hPQ_disj _ (h2 ▸ hs.2) (hq_pid ▸ hq_in_Q)
        · exact hPQ_disj _ (h1 ▸ hs.1) (hq_pid ▸ hq_in_Q)
      · have hs := (haddQ_el _ hQ).2.2.2.2.2
        rcases canonEdge_mem_endpoints (a := u) (b := v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hPQ_disj _ (hp_pid ▸ hp_in_P) (h1 ▸ hs.1)
        · exact hPQ_disj _ (hp_pid ▸ hp_in_P) (h2 ▸ hs.2)
    · subst hab; exact hPQ_disj _ (haddP_el a ha).2.2.2.2.2.1 (haddQ_el a hb).2.2.2.2.2.1
  have hrem0_sub : ∀ e ∈ rem0, e ∈ st.matching := fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact (hremP_el e h).1
    · exact (hremQ_el e h).1
  have hadd0_disj : ∀ e ∈ add0, e ∉ st.matching := fun e he => by
    rcases List.mem_cons.mp he with rfl | h
    · exact huv_notM
    · rcases List.mem_append.mp h with h | h
      · exact (haddP_el e h).2.2.2.1
      · exact (haddQ_el e h).2.2.2.1
  obtain ⟨hM0_nd, hM0_len, hM0_mem, hM0_deg⟩ :=
    list_diff_add_spec (isMatchingList_nodup hM) hrem0_nd hrem0_sub hadd0_nd hadd0_disj
  have hM0_len_eq : M0.length = st.matching.length + 1 := by
    have h1 : rem0.length = pathP.length / 2 + pathQ.length / 2 := by
      change (remP ++ remQ).length = _
      rw [List.length_append]
      exact congrArg₂ (· + ·) hremP_len hremQ_len
    have h2 : add0.length = 1 + (pathP.length / 2 + pathQ.length / 2) := by
      change (canonEdge u v :: (addP ++ addQ)).length = _
      rw [List.length_cons, List.length_append]
      have : addP.length + addQ.length = pathP.length / 2 + pathQ.length / 2 :=
        congrArg₂ (· + ·) haddP_len haddQ_len
      omega
    have hrem_le : rem0.length ≤ st.matching.length := by
      have hcard : rem0.toFinset ⊆ st.matching.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hrem0_sub x (List.mem_toFinset.mp hx))
      rw [← List.toFinset_card_of_nodup hrem0_nd,
        ← List.toFinset_card_of_nodup (isMatchingList_nodup hM)]
      exact Finset.card_le_card hcard
    change (st.matching.filter (fun e => !decide (e ∈ rem0)) ++ add0).length = _
    omega
  have hreq0_nd : (req0.map Prod.fst).Nodup := by
    have hp : reqP.map Prod.fst = pathP := hreqP_fst
    have hq : reqQ.map Prod.fst = pathQ := hreqQ_fst
    rw [show req0 = reqP ++ reqQ from rfl, List.map_append, hp, hq, List.nodup_append]
    exact ⟨hspecP.2.1, hspecQ.2.1, fun a ha b hb hab => hPQ_disj a ha (hab ▸ hb)⟩
  have hreq0_mem : ∀ r ∈ req0, r.2 ∈ membersOf N st.blossoms r.1 ∧
      ∃ w < N, surface st.blossoms w = r.1 := by
    intro r hr
    rcases List.mem_append.mp hr with hP | hQ
    · have hm := hreqP_mem r hP
      have hin : r.1 ∈ pathP := hreqP_fst ▸ List.mem_map.mpr ⟨r, hP, rfl⟩
      obtain ⟨tx, htx_m, htx_pid, _⟩ := hspecP.2.2.2.2.2.1 r.1 hin
      exact ⟨hm, htx_pid ▸ hT.2.1 tx htx_m⟩
    · have hm := hreqQ_mem r hQ
      have hin : r.1 ∈ pathQ := hreqQ_fst ▸ List.mem_map.mpr ⟨r, hQ, rfl⟩
      obtain ⟨tx, htx_m, htx_pid, _⟩ := hspecQ.2.2.2.2.2.1 r.1 hin
      exact ⟨hm, htx_pid ▸ hT.2.1 tx htx_m⟩
  have hInitInv : RebaseInv hM hB tp.root tq.root st.blossoms [] M0 req0 [] := by
    refine ⟨hM0_nd, hM0_len_eq, ?_, ?_, ?_, ?_, ?_, rfl, fun i hi _ => by simp at hi⟩
    · intro e he
      rcases (hM0_mem e).mp he with ⟨heM, _⟩ | heA
      · exact ⟨(hM.1 e heM).1, (hM.1 e heM).2, hM_tight e heM⟩
      · rcases List.mem_cons.mp heA with rfl | h
        · have hlt2 : (canonEdge u v).2 < N := by
            rcases canonEdge_mem_endpoints (a := u) (b := v) with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact hv
            · rw [h2]; exact hu
          have hsk : slack N W st (canonEdge u v).1 (canonEdge u v).2 = 0 := by
            rcases canonEdge_mem_endpoints (a := u) (b := v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact hsk_uv
            · rw [h1, h2, slack_comm hW st hv hu]; exact hsk_uv
          exact ⟨canonEdge_fst_lt_snd huv_ne, hlt2, hsk⟩
        · rcases List.mem_append.mp h with hP | hQ
          · have hp := haddP_el e hP; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
          · have hq := haddQ_el e hQ; exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
    · intro B hBm e he1 he2
      have hsurf_eq : surface st.blossoms e.1 = surface st.blossoms e.2 :=
        hB.surface_const_on_blossom hBm he1 he2
      have hnot_rem : e ∉ rem0 := fun hr => by
        rcases List.mem_append.mp hr with hP | hQ
        · exact (hremP_el e hP).2.1 hsurf_eq
        · exact (hremQ_el e hQ).2.1 hsurf_eq
      have hnot_add : e ∉ add0 := fun ha => by
        rcases List.mem_cons.mp ha with rfl | h
        · rcases canonEdge_mem_endpoints (a := u) (b := v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at hsurf_eq; exact hsurf_uv_ne hsurf_eq
          · rw [h1, h2] at hsurf_eq; exact hsurf_uv_ne hsurf_eq.symm
        · rcases List.mem_append.mp h with hP | hQ
          · exact (haddP_el e hP).2.2.2.2.1 hsurf_eq
          · exact (haddQ_el e hQ).2.2.2.2.1 hsurf_eq
      rw [hM0_mem]; tauto
    · intro ⟨B, w⟩ hp
      simp_rw [activeReqs_eq] at hp; rw [List.mem_filterMap] at hp
      obtain ⟨B1, hB1, hmap⟩ := hp; simp only [Option.map_eq_some_iff] at hmap
      obtain ⟨r, hfr, hpair⟩ := hmap; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hrm := List.mem_of_find?_eq_some hfr
      have hfp := List.find?_some hfr
      have hrp := beq_iff_eq.mp hfp
      have hm := (hreq0_mem r hrm).1
      rwa [hrp, hB.membersOf_blossom hB1] at hm
    · intro ⟨B1, w1⟩ hp1 ⟨B2, w2⟩ hp2 hne x hx1 hx2
      simp_rw [activeReqs_eq] at hp1 hp2; rw [List.mem_filterMap] at hp1 hp2
      obtain ⟨B1', hB1', hm1⟩ := hp1; simp only [Option.map_eq_some_iff] at hm1
      obtain ⟨r1, hfr1, hp1e⟩ := hm1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp1e
      obtain ⟨B2', hB2', hm2⟩ := hp2; simp only [Option.map_eq_some_iff] at hm2
      obtain ⟨r2, hfr2, hp2e⟩ := hm2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp2e
      have hfp1 := List.find?_some hfr1; have hr1p := beq_iff_eq.mp hfp1
      have hfp2 := List.find?_some hfr2; have hr2p := beq_iff_eq.mp hfp2
      obtain ⟨u1, hu1, hs1⟩ := (hreq0_mem r1 (List.mem_of_find?_eq_some hfr1)).2
      obtain ⟨u2, hu2, hs2⟩ := (hreq0_mem r2 (List.mem_of_find?_eq_some hfr2)).2
      have h1 : surface st.blossoms x = B1'.bid := by
        have := hB.surface_eq_of_mem_surface hu1 (by
          rw [hs1, hr1p, hB.membersOf_blossom hB1']; exact hx1)
        exact this.trans (hs1.trans hr1p)
      have h2 : surface st.blossoms x = B2'.bid := by
        have := hB.surface_eq_of_mem_surface hu2 (by
          rw [hs2, hr2p, hB.membersOf_blossom hB2']; exact hx2)
        exact this.trans (hs2.trans hr2p)
      exact hne (h1.symm.trans h2)
    · intro w hw
      have hd0 := hM0_deg w
      have hrem0_d : vdeg rem0 w = vdeg remP w + vdeg remQ w := vdeg_append remP remQ w
      have hadd0_d : (vdeg add0 w : ℤ) =
          (if w = u then (1 : ℤ) else 0) + (if w = v then 1 else 0) +
          (vdeg addP w : ℤ) + (vdeg addQ w : ℤ) := by
        change (vdeg (canonEdge u v :: (addP ++ addQ)) w : ℤ) = _
        rw [vdeg_cons, vdeg_append, Nat.cast_add, Nat.cast_add]
        have hcan : (if (canonEdge u v).1 = w ∨ (canonEdge u v).2 = w then (1 : ℤ) else 0) =
            (if w = u then (1 : ℤ) else 0) + (if w = v then 1 else 0) := by
          rcases canonEdge_mem_endpoints (a := u) (b := v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; by_cases hwu : w = u
            · subst hwu; simp [huv_ne]
            · by_cases hwv : w = v
              · subst hwv; simp [hwu]
              · have : ¬(u = w ∨ v = w) := by rintro (rfl | rfl) <;> contradiction
                simp [this, hwu, hwv]
          · rw [h1, h2]; by_cases hwu : w = u
            · subst hwu; simp [huv_ne]
            · by_cases hwv : w = v
              · subst hwv; simp [hwu]
              · have : ¬(v = w ∨ u = w) := by rintro (rfl | rfl) <;> contradiction
                simp [this, hwu, hwv]
        have hcast : ((if (canonEdge u v).1 = w ∨ (canonEdge u v).2 = w then 1 else 0 : ℕ) : ℤ) =
            if (canonEdge u v).1 = w ∨ (canonEdge u v).2 = w then (1 : ℤ) else 0 := by
          split_ifs <;> rfl
        rw [hcast, hcan]; ring
      let g : ℕ × ℕ → ℤ := fun r =>
        (if w = r.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB r.1 then 1 else 0)
      have hperm_act : ((activeReqs st.blossoms req0).map fun p => (p.1.bid, p.2)).Perm
          (req0.filter fun r => decide (N ≤ r.1)) := by
        have hnd1 : ((activeReqs st.blossoms req0).map fun p => (p.1.bid, p.2)).Nodup := by
          have hsub : ∀ (L : List Blossom), (((activeReqs L req0).map fun p =>
                (p.1.bid, p.2)).map Prod.fst).Sublist (L.map Blossom.bid) := by
            intro L; simp_rw [activeReqs_eq]
            induction L with
            | nil => simp
            | cons x xs ih =>
              simp only [List.filterMap_cons, List.map_cons]
              cases req0.find? fun r => r.1 == x.bid
              · exact List.Sublist.cons x.bid ih
              · simpa using List.Sublist.cons_cons x.bid ih
          exact List.Nodup.of_map Prod.fst (hB.2.1.sublist (hsub st.blossoms))
        have hnd2 : (req0.filter fun r => decide (N ≤ r.1)).Nodup :=
          (List.Nodup.of_map Prod.fst hreq0_nd).filter _
        rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
        intro ⟨pid, x⟩
        simp_rw [activeReqs_eq]
        simp only [List.mem_map, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq,
          List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨B', x'⟩, ⟨B1, hB1, r, hfr, rfl, rfl⟩, rfl, rfl⟩
          have hrm := List.mem_of_find?_eq_some hfr
          have hfp := List.find?_some hfr
          have hrp := beq_iff_eq.mp hfp
          exact ⟨by rwa [← hrp], (hB.1 B' hB1).1⟩
        · rintro ⟨hin, hge⟩
          obtain ⟨v0, hv0, hsv0⟩ := (hreq0_mem (pid, x) hin).2
          rcases hB.surface_lt_or_mem hv0 with hlt | ⟨B1, hB1, hB1bid⟩
          · rw [hsv0] at hlt; omega
          · rw [hsv0] at hB1bid
            have hex : ∃ r ∈ req0, (r.1 == B1.bid) = true := ⟨(pid, x), hin, by simp [hB1bid]⟩
            obtain ⟨r0, hfr0⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
            have hr0m := List.mem_of_find?_eq_some hfr0
            have hfp0 := List.find?_some hfr0
            have hr0p := beq_iff_eq.mp hfp0
            have hr0_eq : r0 = (pid, x) := by
              obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hr0m
              obtain ⟨i2, hi2, h2⟩ := List.mem_iff_getElem.mp hin
              have hi12 : i1 = i2 := congrArg Fin.val
                ((List.nodup_iff_injective_getElem.mp hreq0_nd)
                  (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩)
                  (by simpa [h2, hB1bid] using hr0p))
              subst hi12; exact h2
            subst hr0_eq
            exact ⟨(B1, x), ⟨B1, hB1, (pid, x), hfr0, rfl⟩, hB1bid, rfl⟩
      have hsum_act : ((activeReqs st.blossoms req0).map fun p =>
            (if w = p.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB p.1.bid then 1 else 0)).sum =
          (req0.map g).sum := by
        have hcomp : ((activeReqs st.blossoms req0).map fun p =>
            (if w = p.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB p.1.bid then 1 else 0)) =
            (((activeReqs st.blossoms req0).map fun p => (p.1.bid, p.2)).map g) := by
          rw [List.map_map]; rfl
        rw [hcomp, (hperm_act.map g).sum_eq]
        have hzero : ∀ r ∈ req0, decide (N ≤ r.1) = false → g r = 0 := by
          intro r hr hf
          have hlt : r.1 < N := by
            simp only [decide_eq_false_iff_not, not_le] at hf
            exact hf
          have hrm := (hreq0_mem r hr).1
          simp only [membersOf_eq, hlt, ↓reduceIte, List.mem_singleton] at hrm
          dsimp [g]; rw [hrm, oldBase_lt hM hB hlt]; ring
        have hfilt_sum : ∀ (L : List (ℕ × ℕ)), (∀ r ∈ L, decide (N ≤ r.1) = false → g r = 0) →
            ((L.filter fun r => decide (N ≤ r.1)).map g).sum = (L.map g).sum := by
          intro L hL; induction L with
          | nil => simp
          | cons r rs ih =>
            have ih' := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            cases hd : decide (N ≤ r.1)
            · simp only [Bool.false_eq_true, ↓reduceIte, hL r List.mem_cons_self hd, zero_add]
              exact ih'
            · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih']
        exact hfilt_sum req0 hzero
      have hreq0_sum : (req0.map g).sum =
          (reqP.map fun r => if w = r.2 then (1 : ℤ) else 0).sum -
          (reqP.map fun r => if w = oldBase hM hB r.1 then (1 : ℤ) else 0).sum +
          ((reqQ.map fun r => if w = r.2 then (1 : ℤ) else 0).sum -
          (reqQ.map fun r => if w = oldBase hM hB r.1 then (1 : ℤ) else 0).sum) := by
        have hsub_sum : ∀ (l : List (ℕ × ℕ)), (l.map g).sum =
            (l.map fun r => if w = r.2 then (1 : ℤ) else 0).sum -
            (l.map fun r => if w = oldBase hM hB r.1 then (1 : ℤ) else 0).sum := by
          intro l; induction l with
          | nil => simp
          | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih, g]; ring
        rw [show req0 = reqP ++ reqQ from rfl, List.map_append, List.sum_append,
          hsub_sum reqP, hsub_sum reqQ]
      have hP_ad : (vdeg addP w : ℤ) + (if w = u then 1 else 0) =
          (reqP.map fun r => if w = r.2 then (1 : ℤ) else 0).sum := haddP_deg w hw
      have hP_rd : (vdeg remP w : ℤ) + (if w = oldBase hM hB tp.root then 1 else 0) =
          (reqP.map fun r => if w = oldBase hM hB r.1 then (1 : ℤ) else 0).sum := hremP_deg w hw
      have hQ_ad : (vdeg addQ w : ℤ) + (if w = v then 1 else 0) =
          (reqQ.map fun r => if w = r.2 then (1 : ℤ) else 0).sum := haddQ_deg w hw
      have hQ_rd : (vdeg remQ w : ℤ) + (if w = oldBase hM hB tq.root then 1 else 0) =
          (reqQ.map fun r => if w = oldBase hM hB r.1 then (1 : ℤ) else 0).sum := hremQ_deg w hw
      rw [hrem0_d, Nat.cast_add] at hd0
      linarith
  have hfold : ∀ n ≤ st.blossoms.length,
      let acc := (st.blossoms.reverse.take n).foldl (rebaseOneBlossom N st.blossoms) (M0, req0, [])
      RebaseInv hM hB tp.root tq.root
        (st.blossoms.take (st.blossoms.length - n))
        (st.blossoms.drop (st.blossoms.length - n))
        acc.1 acc.2.1 acc.2.2 := by
    intro n hn
    induction n with
    | zero => simpa [List.take_zero, List.drop_length, List.take_length] using hInitInv
    | succ n' ihn =>
      have ih' := ihn (by omega)
      let m := st.blossoms.length - (n' + 1)
      have hm_lt : m < st.blossoms.length := by omega
      have htake_rev : st.blossoms.reverse.take (n' + 1) =
          st.blossoms.reverse.take n' ++ [st.blossoms[m]'hm_lt] := by
        have hn'_lt : n' < st.blossoms.reverse.length := by simp; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hn'_lt, Option.toList_some,
          List.getElem_reverse]
        congr 3; omega
      have hpref_split : st.blossoms.take (st.blossoms.length - n') =
          st.blossoms.take m ++ [st.blossoms[m]'hm_lt] := by
        rw [show st.blossoms.length - n' = m + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem hm_lt, Option.toList_some]
      have hsuf_split : st.blossoms.drop m =
          st.blossoms[m]'hm_lt :: st.blossoms.drop (st.blossoms.length - n') := by
        rw [show st.blossoms.length - n' = m + 1 by omega, List.cons_getElem_drop_succ (h := hm_lt)]
      have hfull_split : st.blossoms =
          st.blossoms.take m ++
            st.blossoms[m]'hm_lt :: st.blossoms.drop (st.blossoms.length - n') :=
        by rw [← hsuf_split, List.take_append_drop]
      dsimp only
      rw [htake_rev, List.foldl_append, List.foldl_cons, List.foldl_nil, hsuf_split]
      rw [hpref_split] at ih'
      exact rebaseOneBlossom_step hW hM hB hfull_split ih'
  have hFinal := hfold st.blossoms.length le_rfl
  rw [Nat.sub_self, List.take_zero, List.drop_zero,
    show st.blossoms.reverse.take st.blossoms.length = st.blossoms.reverse by
      rw [← List.length_reverse, List.take_length]] at hFinal
  rcases hFinal with ⟨hM1_nd, hM1_len, hM1_el, _, _, _, hM1_deg, hb1_len, hb1_spec⟩
  set res := st.blossoms.reverse.foldl (rebaseOneBlossom N st.blossoms) (M0, req0, [])
  set M1 := res.1
  set blossoms1 := res.2.2
  set st' := augmentStep N st u v tp.pid tq.pid
  have hM1_valid : IsMatchingList N M1 := by
    refine ⟨fun e he => ⟨(hM1_el e he).1, (hM1_el e he).2.1⟩, fun w hw => ?_⟩
    have hdw := hM1_deg w hw
    simp only [activeReqs_eq, List.filterMap_nil, List.map_nil, List.sum_nil, add_zero] at hdw
    have hrootP_exp : vdeg st.matching (oldBase hM hB tp.root) = 0 := by
      obtain ⟨tr, htr_m, htr_pid, _, htr_par, _⟩ :=
        hspecP.2.2.2.2.2.2 0 (List.length_pos_of_ne_nil hspecP.1)
      have htr_r : tr.pid = tp.root := by
        have := hspecP.2.2.2.1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hspecP.1),
          Option.some.injEq] at this
        exact htr_pid.trans this
      exact oldBase_vdeg_zero_of_exposed hM hB (htr_r ▸ hT.2.1 tr htr_m)
        ((hT.2.2.1 tp.root (htr_r ▸ hT.2.1 tr htr_m)).mpr ⟨tr, htr_m, htr_r, htr_par rfl⟩)
    have hrootQ_exp : vdeg st.matching (oldBase hM hB tq.root) = 0 := by
      obtain ⟨tr, htr_m, htr_pid, _, htr_par, _⟩ :=
        hspecQ.2.2.2.2.2.2 0 (List.length_pos_of_ne_nil hspecQ.1)
      have htr_r : tr.pid = tq.root := by
        have := hspecQ.2.2.2.1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hspecQ.1),
          Option.some.injEq] at this
        exact htr_pid.trans this
      exact oldBase_vdeg_zero_of_exposed hM hB (htr_r ▸ hT.2.1 tr htr_m)
        ((hT.2.2.1 tq.root (htr_r ▸ hT.2.1 tr htr_m)).mpr ⟨tr, htr_m, htr_r, htr_par rfl⟩)
    have hroots_base_ne : oldBase hM hB tp.root ≠ oldBase hM hB tq.root := by
      intro heq
      obtain ⟨trP, htrPm, htrPpid, _, _, _⟩ :=
        hspecP.2.2.2.2.2.2 0 (List.length_pos_of_ne_nil hspecP.1)
      obtain ⟨trQ, htrQm, htrQpid, _, _, _⟩ :=
        hspecQ.2.2.2.2.2.2 0 (List.length_pos_of_ne_nil hspecQ.1)
      have htrPr : trP.pid = tp.root := by
        have := hspecP.2.2.2.1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hspecP.1),
          Option.some.injEq] at this
        exact htrPpid.trans this
      have htrQr : trQ.pid = tq.root := by
        have := hspecQ.2.2.2.1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hspecQ.1),
          Option.some.injEq] at this
        exact htrQpid.trans this
      obtain ⟨vP, hvP, hsP⟩ := htrPr ▸ hT.2.1 trP htrPm
      obtain ⟨vQ, hvQ, hsQ⟩ := htrQr ▸ hT.2.1 trQ htrQm
      have hbP : oldBase hM hB tp.root ∈ membersOf N st.blossoms tp.root := by
        rcases hsP ▸ hB.surface_lt_or_mem hvP with hlt | ⟨B1, hB1, hB1b⟩
        · rw [oldBase_lt hM hB hlt]; simp [membersOf_eq, hlt]
        · obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hB1; rw [← hB1b]
          rw [hB.membersOf_blossom (List.getElem_mem hi1)]; exact (oldBase_blossom_spec hM hB hi1).1
      have hbQ : oldBase hM hB tq.root ∈ membersOf N st.blossoms tq.root := by
        rcases hsQ ▸ hB.surface_lt_or_mem hvQ with hlt | ⟨B2, hB2, hB2b⟩
        · rw [oldBase_lt hM hB hlt]; simp [membersOf_eq, hlt]
        · obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hB2; rw [← hB2b]
          rw [hB.membersOf_blossom (List.getElem_mem hi2)]; exact (oldBase_blossom_spec hM hB hi2).1
      have hbP' : oldBase hM hB tp.root ∈ membersOf N st.blossoms (surface st.blossoms vP) := by
        rwa [hsP]
      have hbQ' : oldBase hM hB tq.root ∈ membersOf N st.blossoms (surface st.blossoms vQ) := by
        rwa [hsQ]
      have hs1 := (hB.surface_eq_of_mem_surface hvP hbP').trans hsP
      have hs2 := (hB.surface_eq_of_mem_surface hvQ hbQ').trans hsQ
      exact hroot_ne (hs1.symm.trans ((congrArg (surface st.blossoms) heq).trans hs2))
    have hdeg_le := hM.2 w hw
    change vdeg st.matching w ≤ 1 at hdeg_le
    change vdeg M1 w ≤ 1
    by_cases hwP : w = oldBase hM hB tp.root
    · subst hwP
      simp only [↓reduceIte, hroots_base_ne, hrootP_exp, Nat.cast_zero] at hdw; omega
    · by_cases hwQ : w = oldBase hM hB tq.root
      · subst hwQ; simp only [hwP, ↓reduceIte, hrootQ_exp, Nat.cast_zero] at hdw; omega
      · simp only [hwP, hwQ, ↓reduceIte] at hdw; omega
  have hsame_bmz : ∀ i (hi : i < st.blossoms.length),
      (blossoms1[i]'(hb1_len.symm ▸ hi)).bid = st.blossoms[i].bid ∧
      (blossoms1[i]'(hb1_len.symm ▸ hi)).members = st.blossoms[i].members ∧
      (blossoms1[i]'(hb1_len.symm ▸ hi)).z = st.blossoms[i].z := by
    intro i hi
    obtain ⟨j, _, heq, _⟩ := hb1_spec i hi (hb1_len.symm ▸ hi)
    rw [heq]; exact ⟨rfl, rfl, rfl⟩
  have hdual_eq : ∀ x y, blossomDualSum blossoms1 x y = blossomDualSum st.blossoms x y := by
    intro x y
    simp_rw [blossomDualSum_eq]
    have haux : ∀ (l₁ l₂ : List Blossom) (hl : l₁.length = l₂.length),
        (∀ i (hi : i < l₂.length), (l₁[i]'(hl.symm ▸ hi)).members = l₂[i].members ∧
          (l₁[i]'(hl.symm ▸ hi)).z = l₂[i].z) →
        ((l₁.filter fun B => decide (x ∈ B.members) && decide (y ∈ B.members)).map Blossom.z).sum =
        ((l₂.filter fun B => decide (x ∈ B.members) && decide (y ∈ B.members)).map Blossom.z).sum :=
      by
      intro l₁; induction l₁ with
      | nil => intro l₂ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
      | cons a t₁ ih =>
        intro l₂ hl hspec; cases l₂ with
        | nil => simp at hl
        | cons b t₂ =>
          have h0 := hspec 0 (by simp)
          have iht := ih t₂ (by simpa using hl) (fun i hi => hspec (i + 1) (by simpa using hi))
          simp only [List.getElem_cons_zero] at h0
          simp only [List.filter_cons, h0.1]
          cases decide (x ∈ b.members) && decide (y ∈ b.members)
          · exact iht
          · simp only [↓reduceIte, List.map_cons, List.sum_cons, h0.2, iht]
    exact haux blossoms1 st.blossoms hb1_len fun i hi =>
      ⟨(hsame_bmz i hi).2.1, (hsame_bmz i hi).2.2⟩
  have hslack : ∀ x y, slack N W st' x y = slack N W st x y := fun x y => by
    simp_rw [slack_eq]
    change st.y.getD x 0 + st.y.getD y 0 + blossomDualSum blossoms1 x y - wGet N W x y = _
    rw [hdual_eq]
  have hmemOf_eq : ∀ c, membersOf N blossoms1 c = membersOf N st.blossoms c := by
    intro c; simp_rw [membersOf_eq]; split_ifs
    · rfl
    · have haux : ∀ (l₁ l₂ : List Blossom) (hl : l₁.length = l₂.length),
          (∀ i (hi : i < l₂.length), (l₁[i]'(hl.symm ▸ hi)).bid = l₂[i].bid ∧
            (l₁[i]'(hl.symm ▸ hi)).members = l₂[i].members) →
          (l₁.find? fun B => B.bid == c).elim [] Blossom.members =
          (l₂.find? fun B => B.bid == c).elim [] Blossom.members := by
        intro l₁; induction l₁ with
        | nil => intro l₂ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
        | cons a t₁ ih =>
          intro l₂ hl hspec; cases l₂ with
          | nil => simp at hl
          | cons b t₂ =>
            have h0 := hspec 0 (by simp); simp only [List.getElem_cons_zero] at h0
            simp only [List.find?_cons, h0.1]
            cases b.bid == c
            · exact ih t₂ (by simpa using hl) fun i hi => hspec (i + 1) (by simpa using hi)
            · simp [h0.2]
      exact haux blossoms1 st.blossoms hb1_len fun i hi =>
        ⟨(hsame_bmz i hi).1, (hsame_bmz i hi).2.1⟩
  have hst'_B : st'.blossoms = blossoms1 := rfl
  have hB1 : BlossomInv N W st' := by
    have hmap_bid : blossoms1.map Blossom.bid = st.blossoms.map Blossom.bid := by
      apply List.ext_getElem
      · simp [hb1_len]
      · intro i hi1 hi2; simp only [List.getElem_map]
        exact (hsame_bmz i (by simpa using hi2)).1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro B' hB'
      rw [hst'_B] at hB'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB'
      have hi' : i < st.blossoms.length := hb1_len ▸ hi
      rw [(hsame_bmz i hi').1]; exact hB.1 _ (List.getElem_mem hi')
    · change (blossoms1.map Blossom.bid).Nodup; rw [hmap_bid]; exact hB.2.1
    · intro B' hB'
      rw [hst'_B] at hB'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB'
      have hi' : i < st.blossoms.length := hb1_len ▸ hi
      rw [(hsame_bmz i hi').2.1]; exact hB.2.2.1 _ (List.getElem_mem hi')
    · intro idx hidx
      have hidx' : idx < st.blossoms.length := hb1_len ▸ hidx
      obtain ⟨j, hj, hBo_eq, hBo_odd⟩ := hb1_spec idx hidx' hidx
      have hcy := hB.2.2.2.1 idx hidx'
      set Bs := st.blossoms[idx]'hidx'
      have hBo_eq' : blossoms1[idx]'(hst'_B ▸ hidx) =
          { Bs with cycle := rotateLeft Bs.cycle j, cycleEdges := rotateLeft Bs.cycleEdges j } :=
        hBo_eq
      have hlen_c : (blossoms1[idx]'(hst'_B ▸ hidx)).cycle.length = Bs.cycle.length := by
        rw [hBo_eq']; exact rotateLeft_length _ _
      have hperm_c : (blossoms1[idx]'(hst'_B ▸ hidx)).cycle.Perm Bs.cycle := by
        rw [hBo_eq']; exact rotateLeft_perm _ _
      dsimp only
      simp only [hst'_B]
      refine ⟨by rw [hBo_eq']; exact rotateLeft_nodup hcy.1 j,
        hlen_c.symm ▸ hcy.2.1, hlen_c.symm ▸ hcy.2.2.1,
        by rw [hBo_eq']; simp [rotateLeft_length, hcy.2.2.2.1], ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases hcy.2.2.2.2.1 c (hperm_c.subset hc) with hlt | ⟨k, hki, hkb⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨k, hki, (hsame_bmz k (hki.trans hidx')).1.trans hkb⟩
      · intro a ha b hb hab x hx1 hx2
        rw [hBo_eq'] at ha hb hx1 hx2
        rw [rotateLeft_length] at ha hb
        rw [rotateLeft_getD Bs.cycle 0 hj ha, hmemOf_eq] at hx1
        rw [rotateLeft_getD Bs.cycle 0 hj hb, hmemOf_eq] at hx2
        have hne_mod : (j + a) % Bs.cycle.length ≠ (j + b) % Bs.cycle.length := by
          intro hmod
          have h1 : (j + a) % Bs.cycle.length = if j + a < Bs.cycle.length then j + a
              else j + a - Bs.cycle.length := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · conv_lhs => rw [show j + a = Bs.cycle.length + (j + a - Bs.cycle.length) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have h2 : (j + b) % Bs.cycle.length = if j + b < Bs.cycle.length then j + b
              else j + b - Bs.cycle.length := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · conv_lhs => rw [show j + b = Bs.cycle.length + (j + b - Bs.cycle.length) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hmod; split_ifs at hmod <;> omega
        exact hcy.2.2.2.2.2.1 _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) hne_mod x
          hx1 hx2
      · intro x
        rw [(hsame_bmz idx hidx').2.1, hcy.2.2.2.2.2.2.1 x]
        exact exists_congr fun c => by rw [hperm_c.mem_iff, hmemOf_eq]
      · intro m hm
        have hm' : m < Bs.cycle.length := hlen_c ▸ hm
        have he_rot : (blossoms1[idx]'(hst'_B ▸ hidx)).cycleEdges.getD m (0, 0) =
            Bs.cycleEdges.getD ((j + m) % Bs.cycle.length) (0, 0) := by
          rw [hBo_eq']
          exact (rotateLeft_getD Bs.cycleEdges (0, 0) (hcy.2.2.2.1.symm ▸ hj)
            (hcy.2.2.2.1.symm ▸ hm')).trans (by rw [hcy.2.2.2.1])
        have hc1_rot : (blossoms1[idx]'(hst'_B ▸ hidx)).cycle.getD m 0 =
            Bs.cycle.getD ((j + m) % Bs.cycle.length) 0 := by
          rw [hBo_eq']; exact rotateLeft_getD Bs.cycle 0 hj hm'
        have hc2_rot : (blossoms1[idx]'(hst'_B ▸ hidx)).cycle.getD
              ((m + 1) % (blossoms1[idx]'(hst'_B ▸ hidx)).cycle.length) 0 =
            Bs.cycle.getD (((j + m) % Bs.cycle.length + 1) % Bs.cycle.length) 0 := by
          rw [hlen_c, hBo_eq', rotateLeft_getD Bs.cycle 0 hj (Nat.mod_lt _ (by omega))]
          congr 1
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
        have heS := hcy.2.2.2.2.2.2.2 ((j + m) % Bs.cycle.length) (Nat.mod_lt _ (by omega))
        refine ⟨?_, ?_, ?_, fun hodd => hBo_odd m hm hodd⟩
        · rw [he_rot, hc1_rot, hmemOf_eq]; exact heS.1
        · rw [he_rot, hc2_rot, hmemOf_eq]; exact heS.2.1
        · rw [he_rot, hslack]; exact heS.2.2.1
    · intro i hi j hj hij c hci hcj
      simp only [hst'_B] at hci hcj
      have hi' : i < st.blossoms.length := hb1_len ▸ hi
      have hj' : j < st.blossoms.length := hb1_len ▸ hj
      obtain ⟨ri, _, hBi, _⟩ := hb1_spec i hi' hi
      obtain ⟨rj, _, hBj, _⟩ := hb1_spec j hj' hj
      have hBi' : (blossoms1[i]'(hst'_B ▸ hi)).cycle = rotateLeft st.blossoms[i].cycle ri :=
        congrArg Blossom.cycle hBi
      have hBj' : (blossoms1[j]'(hst'_B ▸ hj)).cycle = rotateLeft st.blossoms[j].cycle rj :=
        congrArg Blossom.cycle hBj
      have hci' : c ∈ st.blossoms[i].cycle := (rotateLeft_perm _ ri).subset (hBi' ▸ hci)
      have hcj' : c ∈ st.blossoms[j].cycle := (rotateLeft_perm _ rj).subset (hBj' ▸ hcj)
      exact hB.2.2.2.2 i hi' j hj' hij c hci' hcj'
  have hT1 : TreeInv N W st' :=
    BlossomInv.initTree_treeInv (st := { st with matching := M1, blossoms := blossoms1 })
  have h8 : (8 : ℤ) ^ k * M₀ ≤ (8 : ℤ) ^ (k + 1) * M₀ := by
    have : (8 : ℤ) ^ k ≤ (8 : ℤ) ^ (k + 1) := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℤ) < 8) k]
    exact mul_le_mul_of_nonneg_right this hM0_nn
  refine ⟨hM1_len, ⟨hM1_valid, hy_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB1, hT1⟩⟩
  · intro B' hB'
    rw [hst'_B] at hB'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB'
    rw [(hsame_bmz i (hb1_len ▸ hi)).2.2]; exact hz_nn _ (List.getElem_mem _)
  · intro x hx y hy hne; rw [hslack]; exact hfeas x hx y hy hne
  · intro e he; rw [hslack]; exact (hM1_el e he).2.2
  · intro x hx; exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hy_div x hx)
  · intro B' hB'
    rw [hst'_B] at hB'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB'
    rw [(hsame_bmz i (hb1_len ▸ hi)).2.2]
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hz_div _ (List.getElem_mem _))
  · intro x hx; exact (hy_bd x hx).trans h8
  · intro B' hB'
    rw [hst'_B] at hB'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB'
    rw [(hsame_bmz i (hb1_len ▸ hi)).2.2]
    exact (hz_bd _ (List.getElem_mem _)).trans h8
  · change st.nextBid ≤ N + (k + 1); omega

end PaperLib.Complexity.Edmonds
