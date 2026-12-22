module

public import PaperLib.Computability.Complexity.EdmondsMatching.Hierarchy
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.Tauto

/-!
# Edmonds' Maximum Weight Matching Algorithm: Top-Down Blossom Rebasing

This module develops the vertex-degree balance invariant `RebaseInv` and proves
`rebaseOneBlossom_step`, showing that each step of the top-down `foldl` over `st.blossoms.reverse`
in Edmonds' augmentation routine rotates the visited blossom's odd cycle so that its new external
base sits at index `0`, flips the even-length alternating segment inside the blossom, emits child
rebase requests, and preserves the exact integer degree-balance equation.

## Main definitions

* `PaperLib.Complexity.Edmonds.vdeg`: number of edges in a matching incident to a vertex.
* `PaperLib.Complexity.Edmonds.oldBase`: unique base vertex of a pseudonode in `st.matching`.
* `PaperLib.Complexity.Edmonds.activeReqs`: pending rebase requests on an unprocessed blossom
  prefix.
* `PaperLib.Complexity.Edmonds.RebaseInv`: top-down fold invariant across `st.blossoms.reverse`.

## Main results

* `PaperLib.Complexity.Edmonds.list_diff_add_spec`: duplicate-free edge replacement updates length
  and vertex degrees additively.
* `PaperLib.Complexity.Edmonds.rebaseOneBlossom_step`: single-blossom preservation of `RebaseInv`.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
-/

public section

namespace PaperLib.Complexity.Edmonds

/-! ### `rotateLeft`, flatMap sums, vertex degree, and list-difference helpers -/

theorem rotateLeft_perm {α : Type*} (l : List α) (k : ℕ) : (rotateLeft l k).Perm l := by
  simp_rw [rotateLeft_eq]
  exact List.perm_append_comm.trans (by rw [List.take_append_drop])

theorem rotateLeft_length {α : Type*} (l : List α) (k : ℕ) : (rotateLeft l k).length = l.length :=
  (rotateLeft_perm l k).length_eq

theorem rotateLeft_nodup {α : Type*} {l : List α} (h : l.Nodup) (k : ℕ) :
    (rotateLeft l k).Nodup :=
  (rotateLeft_perm l k).nodup_iff.mpr h

theorem rotateLeft_getD {α : Type*} (l : List α) (d : α) {k i : ℕ}
    (hk : k < l.length) (hi : i < l.length) :
    (rotateLeft l k).getD i d = l.getD ((k + i) % l.length) d := by
  have hi' : i < (l.drop k ++ l.take k).length := by
    have hlen := rotateLeft_length l k
    rw [rotateLeft_eq] at hlen; omega
  change (l.drop k ++ l.take k).getD i d = _
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  by_cases hsum : k + i < l.length
  · have hlt : i < (l.drop k).length := by simp; omega
    rw [List.getElem_append_left hlt, List.getElem_drop]
    congr 1; exact (Nat.mod_eq_of_lt hsum).symm
  · have hle : (l.drop k).length ≤ i := by simp; omega
    rw [List.getElem_append_right hle, List.getElem_take]
    congr 1
    rw [List.length_drop]
    have hmod : (k + i) % l.length = k + i - l.length := by
      have : k + i = l.length + (k + i - l.length) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℤ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem length_flatMap_pair {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun x => [f x, g x]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]; omega

/-- Number of edges in `M` incident to vertex `w`. -/
@[expose] def vdeg (M : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  (M.filter fun e => e.1 == w || e.2 == w).length

@[simp] theorem vdeg_nil (w : ℕ) : vdeg [] w = 0 := rfl

theorem vdeg_cons (e : ℕ × ℕ) (M : List (ℕ × ℕ)) (w : ℕ) :
    vdeg (e :: M) w = (if e.1 = w ∨ e.2 = w then 1 else 0) + vdeg M w := by
  unfold vdeg; simp only [List.filter_cons]
  by_cases h : e.1 = w ∨ e.2 = w
  · have hb : (e.1 == w || e.2 == w) = true := by simp [h]
    simp [hb, h]; omega
  · have hb : (e.1 == w || e.2 == w) = false := by
      simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
    simp [hb, h]

theorem vdeg_append (M₁ M₂ : List (ℕ × ℕ)) (w : ℕ) :
    vdeg (M₁ ++ M₂) w = vdeg M₁ w + vdeg M₂ w := by
  unfold vdeg; rw [List.filter_append, List.length_append]

theorem vdeg_perm {M₁ M₂ : List (ℕ × ℕ)} (hp : M₁.Perm M₂) (w : ℕ) :
    vdeg M₁ w = vdeg M₂ w :=
  (hp.filter _).length_eq

theorem vdeg_eq_sum_endpoints {L : List (ℕ × ℕ)} (hL : ∀ e ∈ L, e.1 ≠ e.2) (w : ℕ) :
    (vdeg L w : ℤ) = (L.map fun e =>
      (if w = e.1 then (1 : ℤ) else 0) + (if w = e.2 then 1 else 0)).sum := by
  induction L with
  | nil => simp [vdeg_nil]
  | cons e es ih =>
    have hne := hL e List.mem_cons_self
    have ihes := ih fun e' h => hL e' (List.mem_cons_of_mem _ h)
    rw [vdeg_cons, Nat.cast_add, ihes, List.map_cons, List.sum_cons]
    by_cases h1 : w = e.1
    · subst h1; simp [hne]
    · by_cases h2 : w = e.2
      · subst h2; simp [h1]
      · have hor : ¬(e.1 = w ∨ e.2 = w) := by rintro (rfl | rfl) <;> contradiction
        simp [hor, h1, h2]

/-- Core set-difference + disjoint-addition lemma for duplicate-free edge lists:
updating `M` to `(M.filter (!· ∈ rem)) ++ add` preserves `Nodup`, updates length by
`add.length - rem.length`, and updates every vertex degree `vdeg` by `vdeg add - vdeg rem`. -/
theorem list_diff_add_spec {M rem add : List (ℕ × ℕ)}
    (hM_nd : M.Nodup) (hrem_nd : rem.Nodup) (hrem_sub : ∀ e ∈ rem, e ∈ M)
    (hadd_nd : add.Nodup) (hadd_disj : ∀ e ∈ add, e ∉ M) :
    let M' := (M.filter fun e => !decide (e ∈ rem)) ++ add
    M'.Nodup ∧
    M'.length + rem.length = M.length + add.length ∧
    (∀ e, e ∈ M' ↔ (e ∈ M ∧ e ∉ rem) ∨ e ∈ add) ∧
    (∀ w, (vdeg M' w : ℤ) = (vdeg M w : ℤ) - (vdeg rem w : ℤ) + (vdeg add w : ℤ)) := by
  dsimp only
  set keep := M.filter fun e => !decide (e ∈ rem) with hkeep_def
  have hperm : M.Perm (keep ++ rem) := by
    rw [List.perm_iff_count]
    intro e
    rw [List.count_append]
    by_cases he : e ∈ rem
    · have h0 : keep.count e = 0 := List.count_eq_zero.mpr (by simp [keep, he])
      rw [h0, zero_add, List.count_eq_one_of_mem hM_nd (hrem_sub e he),
        List.count_eq_one_of_mem hrem_nd he]
    · have h1 : keep.count e = M.count e := by
        rw [hkeep_def, List.count_filter]; simp [he]
      rw [h1, List.count_eq_zero.mpr he, add_zero]
  have hkeep_nd : keep.Nodup := hM_nd.filter _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hkeep_nd, hadd_nd, fun a ha b hb hab => ?_⟩
    subst hab
    exact hadd_disj a hb (List.mem_filter.mp ha).1
  · have hlen := hperm.length_eq
    rw [List.length_append] at hlen ⊢
    omega
  · intro e
    simp only [keep, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  · intro w
    have hv := vdeg_perm hperm w
    rw [vdeg_append] at hv ⊢
    omega

/-! ### Unique base vertex of every pseudonode in the original matching `st.matching` -/

/-- Unique base vertex of pseudonode `pid` in `st.matching` (`pid` itself if `< N`, else the unique
vertex of the blossom not matched internally). -/
noncomputable def oldBase {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st) (pid : ℕ) : ℕ :=
  if pid < N then pid
  else if h : ∃ idx, ∃ _ : idx < st.blossoms.length, st.blossoms[idx].bid = pid then
    (hB.blossom_full_and_base hM h.choose h.choose_spec.1).2.choose
  else 0

theorem oldBase_lt {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st) {v : ℕ} (hv : v < N) :
    oldBase hM hB v = v := by
  simp [oldBase, hv]

theorem oldBase_blossom_spec {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st)
    {idx : ℕ} (hidx : idx < st.blossoms.length) :
    let B := st.blossoms[idx]
    let b := oldBase hM hB B.bid
    b ∈ B.members ∧
    (∀ v ∈ B.members, v ≠ b → ∃ e ∈ edgesInside st.matching B.members, e.1 = v ∨ e.2 = v) ∧
    (∀ e ∈ edgesInside st.matching B.members, e.1 ≠ b ∧ e.2 ≠ b) ∧
    b ∈ membersOf N st.blossoms (B.cycle.getD 0 0) := by
  dsimp only
  have hge := (hB.1 _ (List.getElem_mem hidx)).1
  have hex : ∃ i, ∃ _ : i < st.blossoms.length, st.blossoms[i].bid = st.blossoms[idx].bid :=
    ⟨idx, hidx, rfl⟩
  have hdef : oldBase hM hB st.blossoms[idx].bid =
      (hB.blossom_full_and_base hM hex.choose hex.choose_spec.1).2.choose := by
    unfold oldBase
    simp only [show ¬st.blossoms[idx].bid < N by omega, ↓reduceIte, hex, ↓reduceDIte]
  have hi_eq : hex.choose = idx := hB.idx_eq_of_bid_eq hex.choose_spec.1 hidx hex.choose_spec.2
  rw [hdef]
  have hspec := (hB.blossom_full_and_base hM hex.choose hex.choose_spec.1).2.choose_spec
  simpa [hi_eq] using hspec

theorem oldBase_eq_of_crossing {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st)
    {pid : ℕ} (hpid : pid < N ∨ ∃ B ∈ st.blossoms, B.bid = pid)
    {a b : ℕ} (heM : canonEdge a b ∈ st.matching)
    (ha : a ∈ membersOf N st.blossoms pid) (hb : b ∉ membersOf N st.blossoms pid) :
    a = oldBase hM hB pid := by
  rcases hpid with hlt | ⟨B, hBm, rfl⟩
  · rw [oldBase_lt hM hB hlt]
    simp only [membersOf_eq, hlt, ↓reduceIte, List.mem_singleton] at ha; exact ha
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
    rw [hB.membersOf_blossom (List.getElem_mem hidx)] at ha hb
    obtain ⟨_, hcov, _, _⟩ := oldBase_blossom_spec hM hB hidx
    by_contra hne
    obtain ⟨e', he'in, hae'⟩ := hcov a ha hne
    have he'M := (List.mem_filter.mp he'in).1
    have he'ends := (List.mem_filter.mp he'in).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he'ends
    have halt : a < N := (hB.2.2.1 _ (List.getElem_mem hidx)).2.1 a ha
    have heq := hM.eq_of_inc halt heM he'M
      ((canonEdge_mem_endpoints (a := a) (b := b)).imp And.left And.right) hae'
    rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hb (by rw [← h2, heq]; exact he'ends.2)
    · exact hb (by rw [← h1, heq]; exact he'ends.1)

theorem oldBase_blossom_eq_c0 {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st)
    {idx : ℕ} (hidx : idx < st.blossoms.length) :
    oldBase hM hB st.blossoms[idx].bid = oldBase hM hB (st.blossoms[idx].cycle.getD 0 0) := by
  obtain ⟨hb_mem, _, hb_unc, hb_c0⟩ := oldBase_blossom_spec hM hB hidx
  have hcy := hB.2.2.2.1 idx hidx
  have hc0_mem : st.blossoms[idx].cycle.getD 0 0 ∈ st.blossoms[idx].cycle := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  rcases hcy.2.2.2.2.1 _ hc0_mem with hlt | ⟨k, hki, hkb⟩
  · rw [oldBase_lt hM hB hlt]
    simp only [membersOf_eq, hlt, ↓reduceIte, List.mem_singleton] at hb_c0; exact hb_c0
  · rw [← hkb] at hb_c0 ⊢
    rw [hB.membersOf_blossom (List.getElem_mem (hki.trans hidx))] at hb_c0
    obtain ⟨_, hcovk, _, _⟩ := oldBase_blossom_spec hM hB (hki.trans hidx)
    by_contra hne
    obtain ⟨e, hein, hbe⟩ := hcovk _ hb_c0 hne
    have heM := (List.mem_filter.mp hein).1
    have heends := (List.mem_filter.mp hein).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heends
    have heB : e ∈ edgesInside st.matching st.blossoms[idx].members := by
      rw [edgesInside_eq, List.mem_filter]
      refine ⟨heM, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hB.mem_members_of_child hidx (hkb ▸ hc0_mem)
          (by rw [hB.membersOf_blossom (List.getElem_mem (hki.trans hidx))]; exact heends.1),
        hB.mem_members_of_child hidx (hkb ▸ hc0_mem)
          (by rw [hB.membersOf_blossom (List.getElem_mem (hki.trans hidx))]; exact heends.2)⟩
    have := hb_unc e heB
    rcases hbe with h1 | h2
    · exact this.1 h1
    · exact this.2 h2

theorem oldBase_vdeg_zero_of_exposed {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st)
    {p : ℕ} (hp : ∃ v < N, surface st.blossoms v = p)
    (hexp : (surfaceMate? st.blossoms st.matching p).isNone = true) :
    vdeg st.matching (oldBase hM hB p) = 0 := by
  obtain ⟨v₀, hv₀, hp_eq⟩ := hp
  have hpid : p < N ∨ ∃ B ∈ st.blossoms, B.bid = p := hp_eq ▸ hB.surface_lt_or_mem hv₀
  rw [vdeg, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e heM hinc
  simp only [Bool.or_eq_true, beq_iff_eq] at hinc
  have he_lt := hM.1 e heM
  have hb_in : oldBase hM hB p ∈ membersOf N st.blossoms p := by
    rcases hpid with hlt | ⟨B, hBm, rfl⟩
    · rw [oldBase_lt hM hB hlt]; simp [membersOf_eq, hlt]
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
      rw [hB.membersOf_blossom (List.getElem_mem hidx)]
      exact (oldBase_blossom_spec hM hB hidx).1
  have hnot_both : ¬(e.1 ∈ membersOf N st.blossoms p ∧ e.2 ∈ membersOf N st.blossoms p) := by
    rintro ⟨h1, h2⟩
    rcases hpid with hlt | ⟨B, hBm, rfl⟩
    · simp only [membersOf_eq, hlt, ↓reduceIte, List.mem_singleton] at h1 h2; omega
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
      rw [hB.membersOf_blossom (List.getElem_mem hidx)] at h1 h2
      have hunc := (oldBase_blossom_spec hM hB hidx).2.2.1 e
        (List.mem_filter.mpr ⟨heM, by simp [h1, h2]⟩)
      rcases hinc with h | h
      · exact hunc.1 h
      · exact hunc.2 h
  have hsurf_b : surface st.blossoms (oldBase hM hB p) = p := by
    rw [← hp_eq] at hb_in ⊢; exact hB.surface_eq_of_mem_surface hv₀ hb_in
  have hother : ∃ w, w < N ∧ surface st.blossoms w ≠ p ∧
      canonEdge (oldBase hM hB p) w ∈ st.matching := by
    rcases hinc with h1 | h2
    · refine ⟨e.2, he_lt.2, ?_, ?_⟩
      · intro h; apply hnot_both
        exact ⟨h1 ▸ hb_in, h ▸ hB.mem_membersOf_surface he_lt.2⟩
      · rw [← h1, canonEdge_eq_of_lt he_lt.1]; exact heM
    · refine ⟨e.1, by omega, ?_, ?_⟩
      · intro h; apply hnot_both
        exact ⟨h ▸ hB.mem_membersOf_surface (by omega), h2 ▸ hb_in⟩
      · rw [← h2, canonEdge_comm, canonEdge_eq_of_lt he_lt.1]; exact heM
  obtain ⟨w, _, hsw, hcanM⟩ := hother
  have hsome := (hB.surfaceMate?_eq_some_iff hM ⟨v₀, hv₀, hp_eq⟩
    (surface st.blossoms w) (oldBase hM hB p) w).mpr ⟨hcanM, hsurf_b, rfl, hsw.symm⟩
  rw [hsome] at hexp; simp at hexp

/-! ### Top-down blossom rebasing invariant and single-blossom step -/

/-- Pending `(B, v)` rebase requests on the still-unprocessed blossom prefix `pref`. -/
@[expose] def activeReqs (pref : List Blossom) (req : List (ℕ × ℕ)) : List (Blossom × ℕ) :=
  pref.filterMap fun B => (req.find? fun r => r.1 == B.bid).map fun r => (B, r.2)

theorem activeReqs_eq (pref : List Blossom) (req : List (ℕ × ℕ)) :
    activeReqs pref req =
      pref.filterMap fun B => (req.find? fun r => r.1 == B.bid).map fun r => (B, r.2) := rfl

@[simp] theorem activeReqs_nil (req : List (ℕ × ℕ)) : activeReqs [] req = [] := rfl

/-- Top-down fold invariant after processing suffix `suf` of `st.blossoms = pref ++ suf`. -/
@[expose] def RebaseInv {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st)
    (rootP rootQ : ℕ) (pref suf : List Blossom)
    (M : List (ℕ × ℕ)) (req : List (ℕ × ℕ)) (outB : List Blossom) : Prop :=
  M.Nodup ∧
  M.length = st.matching.length + 1 ∧
  (∀ e ∈ M, e.1 < e.2 ∧ e.2 < N ∧ slack N W st e.1 e.2 = 0) ∧
  (∀ B ∈ pref, ∀ e, e.1 ∈ B.members → e.2 ∈ B.members → (e ∈ M ↔ e ∈ st.matching)) ∧
  (∀ p ∈ activeReqs pref req, p.2 ∈ p.1.members) ∧
  (∀ p₁ ∈ activeReqs pref req, ∀ p₂ ∈ activeReqs pref req, p₁.1.bid ≠ p₂.1.bid →
    ∀ v, v ∈ p₁.1.members → v ∉ p₂.1.members) ∧
  (∀ w < N, (vdeg M w : ℤ) =
    (vdeg st.matching w : ℤ) +
      (if w = oldBase hM hB rootP then 1 else 0) +
      (if w = oldBase hM hB rootQ then 1 else 0) +
      ((activeReqs pref req).map fun p =>
        (if w = p.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB p.1.bid then 1 else 0)).sum) ∧
  outB.length = suf.length ∧
  (∀ i (hi : i < suf.length) (hio : i < outB.length),
    let Bo := outB[i]'hio
    let Bs := suf[i]'hi
    ∃ j < Bs.cycle.length,
      Bo = { Bs with cycle := rotateLeft Bs.cycle j, cycleEdges := rotateLeft Bs.cycleEdges j } ∧
      ∀ idx < Bo.cycle.length, idx % 2 = 1 →
        let e := Bo.cycleEdges.getD idx (0, 0)
        canonEdge e.1 e.2 ∈ M)

theorem activeReqs_append_singleton (pref' : List Blossom) (B : Blossom)
    (req : List (ℕ × ℕ)) :
    activeReqs (pref' ++ [B]) req =
      activeReqs pref' req ++
        match req.find? fun r => r.1 == B.bid with
        | none => []
        | some (_, v) => [(B, v)] := by
  unfold activeReqs
  rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases req.find? fun r => r.1 == B.bid <;> rfl

/-- Single step of `rebaseOneBlossom`: processing the last blossom `B` of `pref = pref' ++ [B]`
preserves `RebaseInv`. -/
theorem rebaseOneBlossom_step {N : ℕ} {W : List ℤ} {T : ℕ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st)
    {rootP rootQ : ℕ} {pref' suf : List Blossom} {B : Blossom}
    (hsplit : st.blossoms = pref' ++ B :: suf)
    {M : List (ℕ × ℕ)} {req : List (ℕ × ℕ)} {outB : List Blossom}
    (hInv : RebaseInv hM hB rootP rootQ (pref' ++ [B]) suf M req outB) :
    let res := rebaseOneBlossom N st.blossoms (M, req, outB) B
    RebaseInv hM hB rootP rootQ pref' (B :: suf) res.1 res.2.1 res.2.2 := by
  rcases hInv with ⟨hM_nd, hM_len, hM_el, hint, hreq_mem, hreq_disj, hdeg, hout_len, hout_spec⟩
  have hidxB : pref'.length < st.blossoms.length := by rw [hsplit]; simp
  have hB_eq : st.blossoms[pref'.length]'hidxB = B := by simp [hsplit]
  have hcy := hB.2.2.2.1 pref'.length hidxB
  rw [hB_eq] at hcy
  set L := B.cycle.length with hL_def
  have hL_ge : 3 ≤ L := hcy.2.1
  have hL_odd : L % 2 = 1 := hcy.2.2.1
  have hB_mem_st : B ∈ st.blossoms := hB_eq ▸ List.getElem_mem hidxB
  have hB_in_pref : B ∈ pref' ++ [B] := by simp
  have hpref'_sub : ∀ B' ∈ pref', B' ∈ pref' ++ [B] := fun B' h => List.mem_append_left _ h
  have hpref'_idx : ∀ B' ∈ pref', ∃ k, ∃ hk : k < pref'.length,
      st.blossoms[k]'(hk.trans hidxB) = B' := fun B' hB' => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB'
    exact ⟨k, hk, by simp [hsplit, List.getElem_append_left hk]⟩
  rw [rebaseOneBlossom_eq]; dsimp only
  cases hfB : req.find? fun r => r.1 == B.bid with
  | none =>
    have hact_eq : activeReqs (pref' ++ [B]) req = activeReqs pref' req := by
      rw [activeReqs_append_singleton, hfB, List.append_nil]
    rw [hact_eq] at hreq_mem hreq_disj hdeg
    refine ⟨hM_nd, hM_len, hM_el, fun B' hB' => hint B' (hpref'_sub B' hB'),
      hreq_mem, hreq_disj, hdeg, by simp [hout_len], ?_⟩
    intro i hi hio
    cases i with
    | zero =>
      refine ⟨0, by simp only [List.getElem_cons_zero, ← hL_def]; omega,
        by simp [rotateLeft_eq], ?_⟩
      intro idx hidx hodd
      have hidx' : idx < B.cycle.length := by simpa [rotateLeft_eq] using hidx
      have he := hcy.2.2.2.2.2.2.2 idx hidx'
      have hM_orig : canonEdge (B.cycleEdges.getD idx (0, 0)).1
          (B.cycleEdges.getD idx (0, 0)).2 ∈ st.matching := he.2.2.2 hodd
      have hc1 : B.cycle.getD idx 0 ∈ st.blossoms[pref'.length].cycle := by
        rw [hB_eq, List.getD_eq_getElem _ _ hidx']; exact List.getElem_mem hidx'
      have hc2 : B.cycle.getD ((idx + 1) % L) 0 ∈ st.blossoms[pref'.length].cycle := by
        rw [hB_eq, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
      have he1B : (B.cycleEdges.getD idx (0, 0)).1 ∈ B.members :=
        hB_eq ▸ hB.mem_members_of_child hidxB hc1 (by simpa [hB_eq] using he.1)
      have he2B : (B.cycleEdges.getD idx (0, 0)).2 ∈ B.members :=
        hB_eq ▸ hB.mem_members_of_child hidxB hc2 (by simpa [hB_eq, ← hL_def] using he.2.1)
      have hboth : (canonEdge (B.cycleEdges.getD idx (0, 0)).1
          (B.cycleEdges.getD idx (0, 0)).2).1 ∈ B.members ∧
          (canonEdge (B.cycleEdges.getD idx (0, 0)).1
          (B.cycleEdges.getD idx (0, 0)).2).2 ∈ B.members := by
        rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD idx (0, 0)).1)
            (b := (B.cycleEdges.getD idx (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨he1B, he2B⟩
        · rw [h1, h2]; exact ⟨he2B, he1B⟩
      exact (hint B hB_in_pref _ hboth.1 hboth.2).mpr hM_orig
    | succ i' =>
      simpa using hout_spec i' (by simpa using hi) (by simpa using hio)
  | some rv =>
    rcases rv with ⟨bid', v⟩
    have hact_split : activeReqs (pref' ++ [B]) req = activeReqs pref' req ++ [(B, v)] := by
      rw [activeReqs_append_singleton, hfB]
    have hvB : v ∈ B.members := hreq_mem (B, v) (by rw [hact_split]; simp)
    have hno_child_req : ∀ B' ∈ pref', (∃ w, w ∈ B'.members ∧ w ∈ B.members) →
        (req.find? fun r => r.1 == B'.bid) = none := by
      intro B' hB' ⟨w, hw1, hw2⟩
      cases hf' : req.find? fun r => r.1 == B'.bid with
      | none => rfl
      | some rv' =>
        exfalso
        have hmem1 : (B', rv'.2) ∈ activeReqs (pref' ++ [B]) req := by
          rw [hact_split, List.mem_append]; left
          unfold activeReqs; rw [List.mem_filterMap]
          exact ⟨B', hB', by simp [hf']⟩
        have hmem2 : (B, v) ∈ activeReqs (pref' ++ [B]) req := by rw [hact_split]; simp
        obtain ⟨k, hk, hBk⟩ := hpref'_idx B' hB'
        have hne_bid : B'.bid ≠ B.bid := fun h => by
          have := hB.idx_eq_of_bid_eq (hk.trans hidxB) hidxB (by rw [hBk, hB_eq, h])
          omega
        exact hreq_disj _ hmem1 _ hmem2 hne_bid w hw1 hw2
    let j := ((List.range L).find? fun idx =>
      decide (v ∈ membersOf N st.blossoms (B.cycle.getD idx 0))).getD 0
    have hj_spec : j < L ∧ v ∈ membersOf N st.blossoms (B.cycle.getD j 0) := by
      obtain ⟨c, hc, hvc⟩ := (hcy.2.2.2.2.2.2.1 v).mp hvB
      obtain ⟨j0, hj0, hcj0⟩ := List.mem_iff_getElem.mp hc
      have hex : ∃ idx ∈ List.range L,
          decide (v ∈ membersOf N st.blossoms (B.cycle.getD idx 0)) = true :=
        ⟨j0, List.mem_range.mpr hj0, decide_eq_true (by rwa [List.getD_eq_getElem _ _ hj0, hcj0])⟩
      obtain ⟨jf, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hj_eq : j = jf := by dsimp [j]; rw [hfind]; rfl
      have hpf := List.find?_some hfind
      rw [hj_eq]
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hfind), decide_eq_true_eq.mp hpf⟩
    have hcycle_inj : ∀ a < L, ∀ b < L, B.cycle.getD a 0 = B.cycle.getD b 0 → a = b := by
      intro a ha b hb heq
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at heq
      have hfin := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcy.1)
        (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
      simpa using hfin
    have hce_prop : ∀ m < L,
        let e := B.cycleEdges.getD m (0, 0)
        e.1 ∈ membersOf N st.blossoms (B.cycle.getD m 0) ∧
        e.2 ∈ membersOf N st.blossoms (B.cycle.getD ((m + 1) % L) 0) ∧
        e.1 ∈ B.members ∧ e.2 ∈ B.members ∧ e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧
        slack N W st (canonEdge e.1 e.2).1 (canonEdge e.1 e.2).2 = 0 ∧
        (m % 2 = 1 → canonEdge e.1 e.2 ∈ M ∧
          e.1 = oldBase hM hB (B.cycle.getD m 0) ∧
          e.2 = oldBase hM hB (B.cycle.getD ((m + 1) % L) 0)) ∧
        (m % 2 = 0 → canonEdge e.1 e.2 ∉ M) := by
      intro m hm
      have he := hcy.2.2.2.2.2.2.2 m hm
      set e := B.cycleEdges.getD m (0, 0)
      have hc1 : B.cycle.getD m 0 ∈ B.cycle := by
        rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
      have hc2 : B.cycle.getD ((m + 1) % L) 0 ∈ B.cycle := by
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
      have he1B : e.1 ∈ B.members :=
        hB_eq ▸ hB.mem_members_of_child hidxB (hB_eq.symm ▸ hc1) he.1
      have he2B : e.2 ∈ B.members :=
        hB_eq ▸ hB.mem_members_of_child hidxB (hB_eq.symm ▸ hc2)
          (by simpa [hB_eq, ← hL_def] using he.2.1)
      have he1lt : e.1 < N := (hB.2.2.1 B hB_mem_st).2.1 e.1 he1B
      have he2lt : e.2 < N := (hB.2.2.1 B hB_mem_st).2.1 e.2 he2B
      have hne_idx : m ≠ (m + 1) % L := by
        by_cases hlast : m + 1 = L
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have he1_not2 : e.1 ∉ membersOf N st.blossoms (B.cycle.getD ((m + 1) % L) 0) :=
        hcy.2.2.2.2.2.1 m hm ((m + 1) % L) (Nat.mod_lt _ (by omega)) hne_idx e.1 he.1
      have he2_not1 : e.2 ∉ membersOf N st.blossoms (B.cycle.getD m 0) :=
        hcy.2.2.2.2.2.1 ((m + 1) % L) (Nat.mod_lt _ (by omega)) m hm hne_idx.symm e.2
          (hL_def ▸ he.2.1)
      have hne_e : e.1 ≠ e.2 := fun h => he2_not1 (h ▸ he.1)
      have hsk_can : slack N W st (canonEdge e.1 e.2).1 (canonEdge e.1 e.2).2 = 0 := by
        rcases canonEdge_mem_endpoints (a := e.1) (b := e.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact he.2.2.1
        · rw [h1, h2, slack_comm hW st he2lt he1lt]; exact he.2.2.1
      have hbothB : (canonEdge e.1 e.2).1 ∈ B.members ∧ (canonEdge e.1 e.2).2 ∈ B.members := by
        rcases canonEdge_mem_endpoints (a := e.1) (b := e.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨he1B, he2B⟩
        · rw [h1, h2]; exact ⟨he2B, he1B⟩
      have hpid_of : ∀ c ∈ B.cycle, c < N ∨ ∃ B' ∈ st.blossoms, B'.bid = c := fun c hc => by
        rcases hcy.2.2.2.2.1 c hc with hlt | ⟨k, hki, hkb⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨_, List.getElem_mem (hki.trans hidxB), hkb⟩
      refine ⟨he.1, hL_def ▸ he.2.1, he1B, he2B, he1lt, he2lt, hne_e, hsk_can, ?_, ?_⟩
      · intro hodd
        have horig := he.2.2.2 hodd
        exact ⟨(hint B hB_in_pref _ hbothB.1 hbothB.2).mpr horig,
          oldBase_eq_of_crossing hM hB (hpid_of _ hc1) horig he.1 he2_not1,
          oldBase_eq_of_crossing hM hB (hpid_of _ hc2) (canonEdge_comm _ _ ▸ horig)
            (hL_def ▸ he.2.1) he1_not2⟩
      · intro heven hinM
        have horig : canonEdge e.1 e.2 ∈ st.matching :=
          (hint B hB_in_pref _ hbothB.1 hbothB.2).mp hinM
        by_cases hlast : m + 1 = L
        · have hprev_lt : m - 1 < L := by omega
          have hprev_odd : (m - 1) % 2 = 1 := by omega
          have he' := hcy.2.2.2.2.2.2.2 (m - 1) hprev_lt
          have horig' := he'.2.2.2 hprev_odd
          have hmod_p : (m - 1 + 1) % L = m := by
            rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt hm]
          have he'2_in : (B.cycleEdges.getD (m - 1) (0, 0)).2 ∈
              membersOf N st.blossoms (B.cycle.getD m 0) := by
            simpa [← hL_def, hmod_p] using he'.2.1
          have he'1_not : (B.cycleEdges.getD (m - 1) (0, 0)).1 ∉
              membersOf N st.blossoms (B.cycle.getD m 0) :=
            hcy.2.2.2.2.2.1 (m - 1) hprev_lt m hm (by omega) _ he'.1
          have hcr1 : ((canonEdge e.1 e.2).1 ∈ membersOf N st.blossoms (B.cycle.getD m 0) ∧
                (canonEdge e.1 e.2).2 ∉ membersOf N st.blossoms (B.cycle.getD m 0)) ∨
              ((canonEdge e.1 e.2).2 ∈ membersOf N st.blossoms (B.cycle.getD m 0) ∧
                (canonEdge e.1 e.2).1 ∉ membersOf N st.blossoms (B.cycle.getD m 0)) := by
            rcases canonEdge_mem_endpoints (a := e.1) (b := e.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; rw [h1, h2]; exact ⟨he.1, he2_not1⟩
            · right; rw [h1, h2]; exact ⟨he.1, he2_not1⟩
          have hcr2 : ((canonEdge (B.cycleEdges.getD (m - 1) (0, 0)).1
                (B.cycleEdges.getD (m - 1) (0, 0)).2).1 ∈
                membersOf N st.blossoms (B.cycle.getD m 0) ∧
                (canonEdge (B.cycleEdges.getD (m - 1) (0, 0)).1
                (B.cycleEdges.getD (m - 1) (0, 0)).2).2 ∉
                membersOf N st.blossoms (B.cycle.getD m 0)) ∨
              ((canonEdge (B.cycleEdges.getD (m - 1) (0, 0)).1
                (B.cycleEdges.getD (m - 1) (0, 0)).2).2 ∈
                membersOf N st.blossoms (B.cycle.getD m 0) ∧
                (canonEdge (B.cycleEdges.getD (m - 1) (0, 0)).1
                (B.cycleEdges.getD (m - 1) (0, 0)).2).1 ∉
                membersOf N st.blossoms (B.cycle.getD m 0)) := by
            rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (m - 1) (0, 0)).1)
                (b := (B.cycleEdges.getD (m - 1) (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · right; rw [h1, h2]; exact ⟨he'2_in, he'1_not⟩
            · left; rw [h1, h2]; exact ⟨he'2_in, he'1_not⟩
          have heq_e := hB.at_most_one_crossing_edge hM (hpid_of _ hc1) horig horig' hcr1 hcr2
          rcases canonEdge_eq_iff.mp heq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact he'1_not (h1 ▸ he.1)
          · exact hcy.2.2.2.2.2.1 (m - 1) hprev_lt ((m + 1) % L) (Nat.mod_lt _ (by omega))
              (by rw [hlast, Nat.mod_self]; omega) _ he'.1 (h2 ▸ hL_def ▸ he.2.1)
        · have hnext_lt : m + 1 < L := by omega
          have hnext_odd : (m + 1) % 2 = 1 := by omega
          have he' := hcy.2.2.2.2.2.2.2 (m + 1) hnext_lt
          have horig' := he'.2.2.2 hnext_odd
          have hmod_m : (m + 1) % L = m + 1 := Nat.mod_eq_of_lt hnext_lt
          have hmod_n : (m + 1 + 1) % L = m + 2 := Nat.mod_eq_of_lt (by omega)
          have he2_in : e.2 ∈ membersOf N st.blossoms (B.cycle.getD (m + 1) 0) :=
            hmod_m ▸ hL_def ▸ he.2.1
          have he1_not : e.1 ∉ membersOf N st.blossoms (B.cycle.getD (m + 1) 0) :=
            hmod_m ▸ he1_not2
          have he'2_not : (B.cycleEdges.getD (m + 1) (0, 0)).2 ∉
              membersOf N st.blossoms (B.cycle.getD (m + 1) 0) :=
            hcy.2.2.2.2.2.1 (m + 2) (by omega) (m + 1) hnext_lt (by omega) _
              (by simpa [← hL_def, hmod_n] using he'.2.1)
          have hcr1 : ((canonEdge e.1 e.2).1 ∈
                membersOf N st.blossoms (B.cycle.getD (m + 1) 0) ∧
                (canonEdge e.1 e.2).2 ∉ membersOf N st.blossoms (B.cycle.getD (m + 1) 0)) ∨
              ((canonEdge e.1 e.2).2 ∈ membersOf N st.blossoms (B.cycle.getD (m + 1) 0) ∧
                (canonEdge e.1 e.2).1 ∉ membersOf N st.blossoms (B.cycle.getD (m + 1) 0)) := by
            rcases canonEdge_mem_endpoints (a := e.1) (b := e.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · right; rw [h1, h2]; exact ⟨he2_in, he1_not⟩
            · left; rw [h1, h2]; exact ⟨he2_in, he1_not⟩
          have hcr2 : ((canonEdge (B.cycleEdges.getD (m + 1) (0, 0)).1
                (B.cycleEdges.getD (m + 1) (0, 0)).2).1 ∈
                membersOf N st.blossoms (B.cycle.getD (m + 1) 0) ∧
                (canonEdge (B.cycleEdges.getD (m + 1) (0, 0)).1
                (B.cycleEdges.getD (m + 1) (0, 0)).2).2 ∉
                membersOf N st.blossoms (B.cycle.getD (m + 1) 0)) ∨
              ((canonEdge (B.cycleEdges.getD (m + 1) (0, 0)).1
                (B.cycleEdges.getD (m + 1) (0, 0)).2).2 ∈
                membersOf N st.blossoms (B.cycle.getD (m + 1) 0) ∧
                (canonEdge (B.cycleEdges.getD (m + 1) (0, 0)).1
                (B.cycleEdges.getD (m + 1) (0, 0)).2).1 ∉
                membersOf N st.blossoms (B.cycle.getD (m + 1) 0)) := by
            rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (m + 1) (0, 0)).1)
                (b := (B.cycleEdges.getD (m + 1) (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; rw [h1, h2]; exact ⟨he'.1, he'2_not⟩
            · right; rw [h1, h2]; exact ⟨he'.1, he'2_not⟩
          have hc_next : B.cycle.getD (m + 1) 0 ∈ B.cycle := by
            rw [List.getD_eq_getElem _ _ hnext_lt]; exact List.getElem_mem hnext_lt
          have heq_e := hB.at_most_one_crossing_edge hM (hpid_of _ hc_next) horig horig' hcr1 hcr2
          rcases canonEdge_eq_iff.mp heq_e with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact he1_not (h1 ▸ he'.1)
          · exact hcy.2.2.2.2.2.1 m hm (m + 2) (by omega) (by omega) _ he.1
              (h1 ▸ by simpa [← hL_def, hmod_n] using he'.2.1)
    have hce_inj : ∀ a < L, ∀ b < L,
        canonEdge (B.cycleEdges.getD a (0, 0)).1 (B.cycleEdges.getD a (0, 0)).2 =
        canonEdge (B.cycleEdges.getD b (0, 0)).1 (B.cycleEdges.getD b (0, 0)).2 → a = b := by
      intro a ha b hb heq
      have hea := hce_prop a ha; have heb := hce_prop b hb
      rcases canonEdge_eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · by_contra hne; exact hcy.2.2.2.2.2.1 a ha b hb hne _ hea.1 (h1 ▸ heb.1)
      · have h1' : a = (b + 1) % L := by
          by_contra hne
          exact hcy.2.2.2.2.2.1 a ha ((b + 1) % L) (Nat.mod_lt _ (by omega)) hne _ hea.1
            (h1 ▸ heb.2.1)
        have h2' : (a + 1) % L = b := by
          by_contra hne
          exact hcy.2.2.2.2.2.1 ((a + 1) % L) (Nat.mod_lt _ (by omega)) b hb hne _ hea.2.1
            (h2 ▸ heb.1)
        have hmod2 : (a + 2) % L = a % L := by
          calc (a + 2) % L = ((a + 1) + 1) % L := rfl
            _ = ((a + 1) % L + 1 % L) % L := Nat.add_mod (a + 1) 1 L
            _ = (b % L + 1 % L) % L := by rw [h2', Nat.mod_eq_of_lt hb]
            _ = (b + 1) % L := (Nat.add_mod b 1 L).symm
            _ = a := h1'.symm
            _ = a % L := (Nat.mod_eq_of_lt ha).symm
        by_cases hlt : a + 2 < L
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt ha] at hmod2; omega
        · have : (a + 2) % L = a + 2 - L := by
            conv_lhs => rw [show a + 2 = L + (a + 2 - L) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [this, Nat.mod_eq_of_lt ha] at hmod2; omega
    let seg :=
      if j % 2 == 0 then
        let r := j / 2
        let rem := (List.range r).map fun t =>
          let e := B.cycleEdges.getD (2 * t + 1) (0, 0)
          canonEdge e.1 e.2
        let add := (List.range r).map fun t =>
          let e := B.cycleEdges.getD (2 * t) (0, 0)
          canonEdge e.1 e.2
        let reqs := ((List.range r).flatMap fun t =>
          let e := B.cycleEdges.getD (2 * t) (0, 0)
          [(B.cycle.getD (2 * t) 0, e.1), (B.cycle.getD (2 * t + 1) 0, e.2)]) ++
            [(B.cycle.getD j 0, v)]
        (rem, add, reqs)
      else
        let r := j / 2
        let k := L / 2
        let cnt := k - r
        let rem := (List.range cnt).map fun s =>
          let e := B.cycleEdges.getD (2 * (r + s) + 1) (0, 0)
          canonEdge e.1 e.2
        let add := (List.range cnt).map fun s =>
          let e := B.cycleEdges.getD (2 * (r + s) + 2) (0, 0)
          canonEdge e.1 e.2
        let reqs := (B.cycle.getD j 0, v) :: (List.range cnt).flatMap fun s =>
          let idx := 2 * (r + s) + 2
          let e := B.cycleEdges.getD idx (0, 0)
          [(B.cycle.getD idx 0, e.1), (B.cycle.getD ((idx + 1) % L) 0, e.2)]
        (rem, add, reqs)
    set rem := seg.1
    set add := seg.2.1
    set newReqs := seg.2.2
    have hseg : rem.length = add.length ∧ rem.Nodup ∧ add.Nodup ∧
        (∀ e ∈ rem, e ∈ M ∧ ∃ m < L, m % 2 = 1 ∧
          e = canonEdge (B.cycleEdges.getD m (0, 0)).1 (B.cycleEdges.getD m (0, 0)).2) ∧
        (∀ e ∈ add, e ∉ M ∧ e.1 < e.2 ∧ e.2 < N ∧ slack N W st e.1 e.2 = 0 ∧
          ∃ m < L, m % 2 = 0 ∧
            e = canonEdge (B.cycleEdges.getD m (0, 0)).1 (B.cycleEdges.getD m (0, 0)).2) ∧
        (newReqs.map Prod.fst).Nodup ∧
        (∀ r ∈ newReqs, r.1 ∈ B.cycle ∧ r.2 ∈ membersOf N st.blossoms r.1) ∧
        (∀ w < N, (vdeg add w : ℤ) + (if w = v then 1 else 0) =
          (newReqs.map fun r => if w = r.2 then (1 : ℤ) else 0).sum) ∧
        (∀ w < N, (vdeg rem w : ℤ) + (if w = oldBase hM hB B.bid then 1 else 0) =
          (newReqs.map fun r => if w = oldBase hM hB r.1 then (1 : ℤ) else 0).sum) ∧
        (∀ i' < L, i' % 2 = 1 →
          let e := (rotateLeft B.cycleEdges j).getD i' (0, 0)
          (canonEdge e.1 e.2 ∈ M ∧ canonEdge e.1 e.2 ∉ rem) ∨ canonEdge e.1 e.2 ∈ add) := by
      have hb0_eq : oldBase hM hB B.bid = oldBase hM hB (B.cycle.getD 0 0) :=
        hB_eq ▸ oldBase_blossom_eq_c0 hM hB hidxB
      by_cases hjeven : j % 2 = 0
      · have hrem_eq : rem = (List.range (j / 2)).map fun t =>
            canonEdge (B.cycleEdges.getD (2 * t + 1) (0, 0)).1
              (B.cycleEdges.getD (2 * t + 1) (0, 0)).2 := by simp [rem, seg, hjeven]
        have hadd_eq : add = (List.range (j / 2)).map fun t =>
            canonEdge (B.cycleEdges.getD (2 * t) (0, 0)).1
              (B.cycleEdges.getD (2 * t) (0, 0)).2 := by simp [add, seg, hjeven]
        have hnr_eq : newReqs = ((List.range (j / 2)).flatMap fun t =>
            [(B.cycle.getD (2 * t) 0, (B.cycleEdges.getD (2 * t) (0, 0)).1),
             (B.cycle.getD (2 * t + 1) 0, (B.cycleEdges.getD (2 * t) (0, 0)).2)]) ++
            [(B.cycle.getD j 0, v)] := by simp [newReqs, seg, hjeven]
        refine ⟨by simp [hrem_eq, hadd_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrem_eq, List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb heq; rw [List.mem_range] at ha hb
          have := hce_inj (2 * a + 1) (by omega) (2 * b + 1) (by omega) heq; omega
        · rw [hadd_eq, List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb heq; rw [List.mem_range] at ha hb
          have := hce_inj (2 * a) (by omega) (2 * b) (by omega) heq; omega
        · intro e he; rw [hrem_eq] at he
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at ht
          have hp := hce_prop (2 * t + 1) (by omega)
          exact ⟨(hp.2.2.2.2.2.2.2.2.1 (by omega)).1, 2 * t + 1, by omega, by omega, rfl⟩
        · intro e he; rw [hadd_eq] at he
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at ht
          have hp := hce_prop (2 * t) (by omega)
          have hlt2 : (canonEdge (B.cycleEdges.getD (2 * t) (0, 0)).1
              (B.cycleEdges.getD (2 * t) (0, 0)).2).2 < N := by
            rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (2 * t) (0, 0)).1)
              (b := (B.cycleEdges.getD (2 * t) (0, 0)).2) with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact hp.2.2.2.2.2.1
            · rw [h2]; exact hp.2.2.2.2.1
          exact ⟨hp.2.2.2.2.2.2.2.2.2 (by omega), canonEdge_fst_lt_snd hp.2.2.2.2.2.2.1, hlt2,
            hp.2.2.2.2.2.2.2.1, 2 * t, by omega, by omega, rfl⟩
        · rw [hnr_eq, List.map_append, List.map_flatMap, List.map_singleton, List.nodup_append]
          refine ⟨?_, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
          · rw [List.nodup_flatMap]
            refine ⟨fun t ht => ?_, ?_⟩
            · rw [List.mem_range] at ht
              simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
                List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
              intro h; have := hcycle_inj (2 * t) (by omega) (2 * t + 1) (by omega) h; omega
            · rw [List.pairwise_iff_getElem]
              intro a b ha hb hab x hxa hxb
              simp only [List.length_range] at ha hb
              simp only [List.getElem_range, List.map_cons, List.map_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hxa hxb
              rcases hxa with rfl | rfl <;> rcases hxb with h | h <;>
                (have := hcycle_inj _ (by omega) _ (by omega) h; omega)
          · subst hxy; rw [List.mem_singleton] at hy; subst hy
            simp only [List.mem_flatMap, List.mem_range, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            obtain ⟨t, ht, h | h⟩ := hx
            · have := hcycle_inj (2 * t) (by omega) j hj_spec.1 h.symm; omega
            · have := hcycle_inj (2 * t + 1) (by omega) j hj_spec.1 h.symm; omega
        · intro r hr; rw [hnr_eq, List.mem_append, List.mem_flatMap, List.mem_singleton] at hr
          rcases hr with ⟨t, ht, hrt⟩ | rfl
          · rw [List.mem_range] at ht
            have hp := hce_prop (2 * t) (by omega)
            have hmod : (2 * t + 1) % L = 2 * t + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
            rcases hrt with rfl | rfl
            · exact ⟨by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _, hp.1⟩
            · exact ⟨by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _,
                hmod ▸ hp.2.1⟩
          · exact ⟨by rw [List.getD_eq_getElem _ _ hj_spec.1]; exact List.getElem_mem _, hj_spec.2⟩
        · intro w _
          rw [hadd_eq, vdeg_eq_sum_endpoints (fun e he => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at ht
            exact Nat.ne_of_lt (canonEdge_fst_lt_snd (hce_prop (2 * t) (by omega)).2.2.2.2.2.2.1))]
          rw [List.map_map, hnr_eq, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, List.map_flatMap, list_sum_flatMap]
          congr 1; apply congrArg List.sum; refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero]
          rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (2 * t) (0, 0)).1)
            (b := (B.cycleEdges.getD (2 * t) (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; ring
        · intro w _
          rw [hrem_eq, hb0_eq, vdeg_eq_sum_endpoints (fun e he => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at ht
            exact Nat.ne_of_lt (canonEdge_fst_lt_snd
              (hce_prop (2 * t + 1) (by omega)).2.2.2.2.2.2.1))]
          rw [List.map_map, hnr_eq, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, List.map_flatMap, list_sum_flatMap]
          have htele : ∀ m ≤ j / 2,
              ((List.range m).map fun t =>
                (if w = (canonEdge (B.cycleEdges.getD (2 * t + 1) (0, 0)).1
                  (B.cycleEdges.getD (2 * t + 1) (0, 0)).2).1 then (1 : ℤ) else 0) +
                (if w = (canonEdge (B.cycleEdges.getD (2 * t + 1) (0, 0)).1
                  (B.cycleEdges.getD (2 * t + 1) (0, 0)).2).2 then 1 else 0)).sum +
              (if w = oldBase hM hB (B.cycle.getD 0 0) then (1 : ℤ) else 0) =
              ((List.range m).map fun t =>
                (if w = oldBase hM hB (B.cycle.getD (2 * t) 0) then (1 : ℤ) else 0) +
                (if w = oldBase hM hB (B.cycle.getD (2 * t + 1) 0) then 1 else 0)).sum +
              (if w = oldBase hM hB (B.cycle.getD (2 * m) 0) then 1 else 0) := by
            intro m hm; induction m with
            | zero => simp
            | succ m' ihm =>
              have ih' := ihm (by omega)
              simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              have hp := (hce_prop (2 * m' + 1) (by omega)).2.2.2.2.2.2.2.2.1 (by omega)
              have hmod : (2 * m' + 1 + 1) % L = 2 * (m' + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hb2 : (B.cycleEdges.getD (2 * m' + 1) (0, 0)).2 =
                  oldBase hM hB (B.cycle.getD (2 * (m' + 1)) 0) := hmod ▸ hp.2.2
              have hstep_eq :
                  (if w = (canonEdge (B.cycleEdges.getD (2 * m' + 1) (0, 0)).1
                    (B.cycleEdges.getD (2 * m' + 1) (0, 0)).2).1 then (1 : ℤ) else 0) +
                  (if w = (canonEdge (B.cycleEdges.getD (2 * m' + 1) (0, 0)).1
                    (B.cycleEdges.getD (2 * m' + 1) (0, 0)).2).2 then 1 else 0) =
                  (if w = oldBase hM hB (B.cycle.getD (2 * m' + 1) 0) then (1 : ℤ) else 0) +
                  (if w = oldBase hM hB (B.cycle.getD (2 * (m' + 1)) 0) then 1 else 0) := by
                rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (2 * m' + 1) (0, 0)).1)
                  (b := (B.cycleEdges.getD (2 * m' + 1) (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2, hp.2.1, hb2]
                · rw [h1, h2, hp.2.1, hb2]; ring
              linarith
          have hm := htele (j / 2) le_rfl
          rw [show 2 * (j / 2) = j by omega] at hm
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact hm
        · intro i' hi' hodd'
          have hlen_e : B.cycleEdges.length = L := hcy.2.2.2.1
          rw [rotateLeft_getD B.cycleEdges (0, 0) (hlen_e.symm ▸ hj_spec.1) (hlen_e.symm ▸ hi'),
            hlen_e]
          by_cases hsum : j + i' < L
          · left
            rw [Nat.mod_eq_of_lt hsum]
            refine ⟨((hce_prop (j + i') hsum).2.2.2.2.2.2.2.2.1 (by omega)).1, ?_⟩
            rw [hrem_eq, List.mem_map]; rintro ⟨t, ht, heq⟩; rw [List.mem_range] at ht
            have := hce_inj (2 * t + 1) (by omega) (j + i') hsum heq; omega
          · right
            have hmod : (j + i') % L = j + i' - L := by
              conv_lhs => rw [show j + i' = L + (j + i' - L) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, hadd_eq, List.mem_map]
            refine ⟨(j + i' - L) / 2, List.mem_range.mpr (by omega), ?_⟩
            rw [show 2 * ((j + i' - L) / 2) = j + i' - L by omega]
      · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
        let cnt := L / 2 - j / 2
        have hrem_eq : rem = (List.range cnt).map fun s =>
            canonEdge (B.cycleEdges.getD (2 * (j / 2 + s) + 1) (0, 0)).1
              (B.cycleEdges.getD (2 * (j / 2 + s) + 1) (0, 0)).2 := by
          simp [rem, seg, hne0, cnt]
        have hadd_eq : add = (List.range cnt).map fun s =>
            canonEdge (B.cycleEdges.getD (2 * (j / 2 + s) + 2) (0, 0)).1
              (B.cycleEdges.getD (2 * (j / 2 + s) + 2) (0, 0)).2 := by
          simp [add, seg, hne0, cnt]
        have hnr_eq : newReqs = (B.cycle.getD j 0, v) :: (List.range cnt).flatMap fun s =>
            let idx := 2 * (j / 2 + s) + 2
            [(B.cycle.getD idx 0, (B.cycleEdges.getD idx (0, 0)).1),
             (B.cycle.getD ((idx + 1) % L) 0, (B.cycleEdges.getD idx (0, 0)).2)] := by
          simp [newReqs, seg, hne0, cnt]
        refine ⟨by simp [hrem_eq, hadd_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrem_eq, List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb heq; rw [List.mem_range] at ha hb
          have := hce_inj (2 * (j / 2 + a) + 1) (by omega) (2 * (j / 2 + b) + 1) (by omega) heq
          omega
        · rw [hadd_eq, List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb heq; rw [List.mem_range] at ha hb
          have := hce_inj (2 * (j / 2 + a) + 2) (by omega) (2 * (j / 2 + b) + 2) (by omega) heq
          omega
        · intro e he; rw [hrem_eq] at he
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at hs
          have hp := hce_prop (2 * (j / 2 + s) + 1) (by omega)
          exact ⟨(hp.2.2.2.2.2.2.2.2.1 (by omega)).1, 2 * (j / 2 + s) + 1, by omega, by omega, rfl⟩
        · intro e he; rw [hadd_eq] at he
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at hs
          have hp := hce_prop (2 * (j / 2 + s) + 2) (by omega)
          have hlt2 : (canonEdge (B.cycleEdges.getD (2 * (j / 2 + s) + 2) (0, 0)).1
              (B.cycleEdges.getD (2 * (j / 2 + s) + 2) (0, 0)).2).2 < N := by
            rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (2 * (j / 2 + s) + 2) (0, 0)).1)
              (b := (B.cycleEdges.getD (2 * (j / 2 + s) + 2) (0, 0)).2) with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact hp.2.2.2.2.2.1
            · rw [h2]; exact hp.2.2.2.2.1
          exact ⟨hp.2.2.2.2.2.2.2.2.2 (by omega), canonEdge_fst_lt_snd hp.2.2.2.2.2.2.1, hlt2,
            hp.2.2.2.2.2.2.2.1, 2 * (j / 2 + s) + 2, by omega, by omega, rfl⟩
        · rw [hnr_eq, List.map_cons, List.map_flatMap, List.nodup_cons]
          constructor
          · simp only [List.mem_flatMap, List.mem_range, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false]
            rintro ⟨s, hs, h | h⟩
            · have := hcycle_inj j hj_spec.1 (2 * (j / 2 + s) + 2) (by omega) h; omega
            · have heq := hcycle_inj j hj_spec.1 ((2 * (j / 2 + s) + 2 + 1) % L)
                (Nat.mod_lt _ (by omega)) h
              by_cases hlast : 2 * (j / 2 + s) + 3 = L
              · rw [show 2 * (j / 2 + s) + 2 + 1 = L by omega, Nat.mod_self] at heq; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [List.nodup_flatMap]
            refine ⟨fun s hs => ?_, ?_⟩
            · rw [List.mem_range] at hs
              simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
                List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
              intro h
              have heq := hcycle_inj (2 * (j / 2 + s) + 2) (by omega)
                ((2 * (j / 2 + s) + 2 + 1) % L) (Nat.mod_lt _ (by omega)) h
              by_cases hlast : 2 * (j / 2 + s) + 3 = L
              · rw [show 2 * (j / 2 + s) + 2 + 1 = L by omega, Nat.mod_self] at heq; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
            · rw [List.pairwise_iff_getElem]
              intro a b ha hb hab x hxa hxb
              simp only [List.length_range] at ha hb
              simp only [List.getElem_range, List.map_cons, List.map_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hxa hxb
              have hmod_a : (2 * (j / 2 + a) + 2 + 1) % L = 2 * (j / 2 + a) + 3 :=
                Nat.mod_eq_of_lt (by omega)
              rcases hxa with rfl | rfl <;> rcases hxb with h | h
              · have := hcycle_inj _ (by omega) _ (by omega) h; omega
              · have heq := hcycle_inj _ (by omega) _ (Nat.mod_lt _ (by omega)) h
                by_cases hlast : 2 * (j / 2 + b) + 3 = L
                · rw [show 2 * (j / 2 + b) + 2 + 1 = L by omega, Nat.mod_self] at heq; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
              · rw [hmod_a] at h; have := hcycle_inj _ (by omega) _ (by omega) h; omega
              · rw [hmod_a] at h
                have heq := hcycle_inj _ (by omega) _ (Nat.mod_lt _ (by omega)) h
                by_cases hlast : 2 * (j / 2 + b) + 3 = L
                · rw [show 2 * (j / 2 + b) + 2 + 1 = L by omega, Nat.mod_self] at heq; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
        · intro r hr; rw [hnr_eq, List.mem_cons, List.mem_flatMap] at hr
          rcases hr with rfl | ⟨s, hs, hrt⟩
          · exact ⟨by rw [List.getD_eq_getElem _ _ hj_spec.1]; exact List.getElem_mem _, hj_spec.2⟩
          · rw [List.mem_range] at hs
            have hp := hce_prop (2 * (j / 2 + s) + 2) (by omega)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
            rcases hrt with rfl | rfl
            · exact ⟨by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _, hp.1⟩
            · exact ⟨by rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
                        exact List.getElem_mem _, hp.2.1⟩
        · intro w _
          rw [hadd_eq, vdeg_eq_sum_endpoints (fun e he => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at hs
            exact Nat.ne_of_lt (canonEdge_fst_lt_snd
              (hce_prop (2 * (j / 2 + s) + 2) (by omega)).2.2.2.2.2.2.1))]
          rw [List.map_map, hnr_eq, List.map_cons, List.sum_cons, List.map_flatMap,
            list_sum_flatMap, add_comm]
          congr 1; apply congrArg List.sum; refine List.map_congr_left fun s _ => ?_
          simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero]
          rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (2 * (j / 2 + s) + 2) (0, 0)).1)
            (b := (B.cycleEdges.getD (2 * (j / 2 + s) + 2) (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; ring
        · intro w _
          rw [hrem_eq, hb0_eq, vdeg_eq_sum_endpoints (fun e he => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at hs
            exact Nat.ne_of_lt (canonEdge_fst_lt_snd
              (hce_prop (2 * (j / 2 + s) + 1) (by omega)).2.2.2.2.2.2.1))]
          rw [List.map_map, hnr_eq, List.map_cons, List.sum_cons, List.map_flatMap,
            list_sum_flatMap]
          have htele : ∀ m ≤ cnt,
              ((List.range m).map fun s =>
                (if w = (canonEdge (B.cycleEdges.getD (2 * (j / 2 + s) + 1) (0, 0)).1
                  (B.cycleEdges.getD (2 * (j / 2 + s) + 1) (0, 0)).2).1 then (1 : ℤ) else 0) +
                (if w = (canonEdge (B.cycleEdges.getD (2 * (j / 2 + s) + 1) (0, 0)).1
                  (B.cycleEdges.getD (2 * (j / 2 + s) + 1) (0, 0)).2).2 then 1 else 0)).sum +
              (if w = oldBase hM hB (B.cycle.getD ((2 * (j / 2 + m) + 1) % L) 0)
                then (1 : ℤ) else 0) =
              (if w = oldBase hM hB (B.cycle.getD j 0) then (1 : ℤ) else 0) +
              ((List.range m).map fun s =>
                (if w = oldBase hM hB (B.cycle.getD (2 * (j / 2 + s) + 2) 0)
                  then (1 : ℤ) else 0) +
                (if w = oldBase hM hB (B.cycle.getD ((2 * (j / 2 + s) + 2 + 1) % L) 0)
                  then 1 else 0)).sum := by
            intro m hm; induction m with
            | zero =>
              have hj_eq : (2 * (j / 2) + 1) % L = j := by
                rw [show 2 * (j / 2) + 1 = j by omega, Nat.mod_eq_of_lt hj_spec.1]
              simp only [List.range_zero, List.map_nil, List.sum_nil, zero_add, add_zero, hj_eq]
            | succ m' ihm =>
              have ih' := ihm (by omega)
              simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              have hp := (hce_prop (2 * (j / 2 + m') + 1) (by omega)).2.2.2.2.2.2.2.2.1 (by omega)
              have hmod1 : (2 * (j / 2 + m') + 1) % L = 2 * (j / 2 + m') + 1 :=
                Nat.mod_eq_of_lt (by omega)
              have hmod2 : (2 * (j / 2 + m') + 1 + 1) % L = 2 * (j / 2 + m') + 2 :=
                Nat.mod_eq_of_lt (by omega)
              have hb2 : (B.cycleEdges.getD (2 * (j / 2 + m') + 1) (0, 0)).2 =
                  oldBase hM hB (B.cycle.getD (2 * (j / 2 + m') + 2) 0) := hmod2 ▸ hp.2.2
              have hmod3 : 2 * (j / 2 + (m' + 1)) + 1 = 2 * (j / 2 + m') + 2 + 1 := by omega
              have hstep_eq :
                  (if w = (canonEdge (B.cycleEdges.getD (2 * (j / 2 + m') + 1) (0, 0)).1
                    (B.cycleEdges.getD (2 * (j / 2 + m') + 1) (0, 0)).2).1 then (1 : ℤ) else 0) +
                  (if w = (canonEdge (B.cycleEdges.getD (2 * (j / 2 + m') + 1) (0, 0)).1
                    (B.cycleEdges.getD (2 * (j / 2 + m') + 1) (0, 0)).2).2 then 1 else 0) =
                  (if w = oldBase hM hB (B.cycle.getD ((2 * (j / 2 + m') + 1) % L) 0)
                    then (1 : ℤ) else 0) +
                  (if w = oldBase hM hB (B.cycle.getD (2 * (j / 2 + m') + 2) 0)
                    then 1 else 0) := by
                rw [hmod1]
                rcases canonEdge_mem_endpoints
                    (a := (B.cycleEdges.getD (2 * (j / 2 + m') + 1) (0, 0)).1)
                    (b := (B.cycleEdges.getD (2 * (j / 2 + m') + 1) (0, 0)).2) with
                    ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2, hp.2.1, hb2]
                · rw [h1, h2, hp.2.1, hb2]; ring
              rw [hmod3]
              linarith
          have hm := htele cnt le_rfl
          have hmod_end : (2 * (j / 2 + cnt) + 1) % L = 0 := by
            rw [show 2 * (j / 2 + cnt) + 1 = L by omega, Nat.mod_self]
          rw [hmod_end] at hm
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact hm
        · intro i' hi' hodd'
          have hlen_e : B.cycleEdges.length = L := hcy.2.2.2.1
          rw [rotateLeft_getD B.cycleEdges (0, 0) (hlen_e.symm ▸ hj_spec.1) (hlen_e.symm ▸ hi'),
            hlen_e]
          by_cases hsum : j + i' < L
          · right
            rw [Nat.mod_eq_of_lt hsum, hadd_eq, List.mem_map]
            refine ⟨(j + i' - (j + 1)) / 2, List.mem_range.mpr (by omega), ?_⟩
            rw [show 2 * (j / 2 + (j + i' - (j + 1)) / 2) + 2 = j + i' by omega]
          · left
            have hmod : (j + i') % L = j + i' - L := by
              conv_lhs => rw [show j + i' = L + (j + i' - L) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            refine ⟨((hce_prop (j + i' - L) (by omega)).2.2.2.2.2.2.2.2.1 (by omega)).1, ?_⟩
            rw [hrem_eq, List.mem_map]; rintro ⟨s, hs, heq⟩; rw [List.mem_range] at hs
            have := hce_inj (2 * (j / 2 + s) + 1) (by omega) (j + i' - L) (by omega) heq; omega
    obtain ⟨hrem_add_len, hrem_nd, hadd_nd, hrem_spec, hadd_spec, hnr_nd, hnr_mem, hadd_deg,
      hrem_deg, hrot_odd⟩ := hseg
    obtain ⟨hM'_nd, hM'_len, hM'_mem, hM'_deg⟩ := list_diff_add_spec hM_nd hrem_nd
      (fun e he => (hrem_spec e he).1) hadd_nd (fun e he => (hadd_spec e he).1)
    set M' := (M.filter fun e => !decide (e ∈ rem)) ++ add
    set req' := req ++ newReqs
    have hfind_pref' : ∀ B' ∈ pref',
        (req'.find? fun r => r.1 == B'.bid) =
          match req.find? fun r => r.1 == B'.bid with
          | some r => some r
          | none => newReqs.find? fun r => r.1 == B'.bid := fun B' _ => by
      dsimp only [req']
      rw [List.find?_append]
      cases req.find? fun r => r.1 == B'.bid <;> rfl
    have hnew_fresh : ∀ B' ∈ pref', (∃ r ∈ newReqs, r.1 = B'.bid) →
        (req.find? fun r => r.1 == B'.bid) = none := by
      intro B' hB' ⟨r, hr, hrb⟩
      have hcyB' : B'.bid ∈ B.cycle := hrb ▸ (hnr_mem r hr).1
      obtain ⟨k, hk, hBk⟩ := hpref'_idx B' hB'
      obtain ⟨w, _, hw⟩ := hB.membersOf_nonempty
        (Or.inr ⟨B', hBk ▸ List.getElem_mem (hk.trans hidxB), rfl⟩)
      rw [hB.membersOf_blossom (hBk ▸ List.getElem_mem (hk.trans hidxB))] at hw
      exact hno_child_req B' hB' ⟨w, hw, hB_eq ▸ hB.mem_members_of_child hidxB (hB_eq.symm ▸ hcyB')
        (by rwa [hB.membersOf_blossom (hBk ▸ List.getElem_mem (hk.trans hidxB))])⟩
    have hnr_split : ∀ r ∈ newReqs,
        (r.1 < N ∧ r.2 = r.1) ∨ (∃ B' ∈ pref', B'.bid = r.1) := by
      intro r hr
      have ⟨hrc, hrm⟩ := hnr_mem r hr
      rcases hcy.2.2.2.2.1 r.1 hrc with hlt | ⟨k, hki, hkb⟩
      · left; exact ⟨hlt, by simp only [membersOf_eq, hlt, ↓reduceIte, List.mem_singleton] at hrm
                             exact hrm⟩
      · right
        refine ⟨pref'[k]'hki, List.getElem_mem hki, ?_⟩
        have : st.blossoms[k]'(hki.trans hidxB) = pref'[k]'hki := by
          simp [hsplit, List.getElem_append_left hki]
        rw [← this, hkb]
    have hact'_iff : ∀ p, p ∈ activeReqs pref' req' ↔
        p ∈ activeReqs pref' req ∨ (p.1 ∈ pref' ∧ (p.1.bid, p.2) ∈ newReqs) := by
      intro ⟨B', w⟩
      unfold activeReqs
      simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨B1, hB1, r, hfr, rfl, rfl⟩
        rw [hfind_pref' B1 hB1] at hfr
        cases hfold : req.find? fun x => x.1 == B1.bid with
        | some r0 =>
          rw [hfold] at hfr; cases hfr
          exact Or.inl ⟨B1, hB1, r, hfold, rfl, rfl⟩
        | none =>
          rw [hfold] at hfr
          have hrm := List.mem_of_find?_eq_some hfr
          have hfp := List.find?_some hfr
          have hrp := beq_iff_eq.mp hfp
          exact Or.inr ⟨hB1, by rwa [← hrp]⟩
      · rintro (⟨B1, hB1, r, hfr, rfl, rfl⟩ | ⟨hB', hin⟩)
        · refine ⟨B1, hB1, r, ?_, rfl, rfl⟩
          rw [hfind_pref' B1 hB1, hfr]
        · have hnone := hnew_fresh B' hB' ⟨(B'.bid, w), hin, rfl⟩
          have hex : ∃ r ∈ newReqs, (r.1 == B'.bid) = true :=
            ⟨(B'.bid, w), hin, beq_self_eq_true _⟩
          obtain ⟨r0, hfr0⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
          have hr0m := List.mem_of_find?_eq_some hfr0
          have hfp0 := List.find?_some hfr0
          have hr0p := beq_iff_eq.mp hfp0
          have hr0_eq : r0 = (B'.bid, w) := by
            obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hr0m
            obtain ⟨i2, hi2, h2⟩ := List.mem_iff_getElem.mp hin
            have hi12 : i1 = i2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnr_nd)
              (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩)
              (by simpa [h2] using hr0p))
            subst hi12; exact h2
          subst hr0_eq
          exact ⟨B', hB', (B'.bid, w), by rw [hfind_pref' B' hB', hnone]; exact hfr0, rfl, rfl⟩
    have hB_disj_children : ∀ B' ∈ pref', ∀ e, e.1 ∈ B'.members → e.2 ∈ B'.members →
        e ∉ rem ∧ e ∉ add := by
      intro B' hB' e he1 he2
      obtain ⟨k, hk, hBk⟩ := hpref'_idx B' hB'
      have hnot_ce : ∀ m < L,
          e ≠ canonEdge (B.cycleEdges.getD m (0, 0)).1 (B.cycleEdges.getD m (0, 0)).2 := by
        intro m hm hEq
        have hmp := hce_prop m hm
        have hm1 : (B.cycleEdges.getD m (0, 0)).1 ∈ B'.members ∧
            (B.cycleEdges.getD m (0, 0)).2 ∈ B'.members := by
          rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD m (0, 0)).1)
            (b := (B.cycleEdges.getD m (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ hEq ▸ he1, h2 ▸ hEq ▸ he2⟩
          · exact ⟨h2 ▸ hEq ▸ he2, h1 ▸ hEq ▸ he1⟩
        have he1lt := hmp.2.2.2.2.1
        have hdk := (hB.mem_members_iff_isDesc he1lt k (hk.trans hidxB)).mp (hBk.symm ▸ hm1.1)
        have hdB := (hB.mem_members_iff_isDesc he1lt pref'.length hidxB).mp
          (hB_eq.symm ▸ hmp.2.2.1)
        have hcomp := IsDesc.comparable hB (hk.trans hidxB) hdk hdB (le_of_lt hk)
        have hsub_one : ∃ idx0 < L, ∀ x ∈ B'.members,
            x ∈ membersOf N st.blossoms (B.cycle.getD idx0 0) := by
          have hwalk : ∀ {c : ℕ}, IsDesc st.blossoms c pref'.length → c ≠ B.bid →
              ∃ c0 ∈ B.cycle, ∀ x ∈ membersOf N st.blossoms c, x ∈ membersOf N st.blossoms c0 := by
            intro c hd
            generalize htarget : pref'.length = tgt at hd
            induction hd with
            | self _ => intro hne; exact absurd (htarget ▸ hB_eq ▸ rfl) hne
            | @step c1 mid1 idx1 hmid1 hidx1 hc1 hup1 ih1 =>
              intro _
              by_cases hmeq : mid1 = pref'.length
              · subst hmeq
                exact ⟨c1, hB_eq ▸ hc1, fun x hx => hx⟩
              · have hne_mid : st.blossoms[mid1].bid ≠ B.bid := fun h =>
                  hmeq (hB.idx_eq_of_bid_eq hmid1 hidxB (h.trans (congrArg Blossom.bid hB_eq.symm)))
                obtain ⟨c0, hc0, hsub⟩ := ih1 htarget hne_mid
                refine ⟨c0, hc0, fun x hx => hsub x ?_⟩
                rw [hB.membersOf_blossom (List.getElem_mem hmid1)]
                exact hB.mem_members_of_child hmid1 hc1 hx
          have hne_kB : (st.blossoms[k]'(hk.trans hidxB)).bid ≠ B.bid := fun h => by
            have := hB.idx_eq_of_bid_eq (hk.trans hidxB) hidxB
              (h.trans (congrArg Blossom.bid hB_eq.symm))
            omega
          obtain ⟨c0, hc0, hsub⟩ := hwalk hcomp hne_kB
          obtain ⟨idx0, hidx0, hci0⟩ := List.mem_iff_getElem.mp hc0
          refine ⟨idx0, hidx0, fun x hx => ?_⟩
          rw [List.getD_eq_getElem _ _ hidx0, hci0]
          exact hsub x (by rw [hB.membersOf_blossom (List.getElem_mem (hk.trans hidxB)), hBk]
                           exact hx)
        obtain ⟨idx0, hidx0, hsub0⟩ := hsub_one
        have hin1 := hsub0 _ hm1.1
        have hin2 := hsub0 _ hm1.2
        have hm_eq : m = idx0 := by
          by_contra hne; exact hcy.2.2.2.2.2.1 m hm idx0 hidx0 hne _ hmp.1 hin1
        have hm1_eq : (m + 1) % L = idx0 := by
          by_contra hne
          exact hcy.2.2.2.2.2.1 ((m + 1) % L) (Nat.mod_lt _ (by omega)) idx0 hidx0 hne _ hmp.2.1
            hin2
        by_cases hlast : m + 1 = L
        · rw [hlast, Nat.mod_self] at hm1_eq; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hm1_eq; omega
      exact ⟨fun hr => by obtain ⟨_, m, hm, _, heq⟩ := hrem_spec e hr; exact hnot_ce m hm heq,
        fun ha => by obtain ⟨_, _, _, _, m, hm, _, heq⟩ := hadd_spec e ha; exact hnot_ce m hm heq⟩
    have hsum_act' : ∀ w < N,
        ((activeReqs pref' req').map fun p =>
          (if w = p.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB p.1.bid then 1 else 0)).sum =
        ((activeReqs pref' req).map fun p =>
          (if w = p.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB p.1.bid then 1 else 0)).sum +
        (newReqs.map fun r =>
          (if w = r.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB r.1 then 1 else 0)).sum := by
      intro w _
      let f : Blossom × ℕ → ℤ := fun p =>
        (if w = p.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB p.1.bid then 1 else 0)
      have hsplit_sum : ∀ (l : List Blossom), (∀ B' ∈ l, B' ∈ pref') →
          ((activeReqs l req').map f).sum = ((activeReqs l req).map f).sum +
            ((l.filterMap fun B' =>
              (newReqs.find? fun r => r.1 == B'.bid).map fun r => (B', r.2)).map f).sum := by
        intro l hl
        induction l with
        | nil => simp [activeReqs]
        | cons B1 l' ihl =>
          have hB1 := hl B1 List.mem_cons_self
          have ih' := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
          simp_rw [activeReqs_eq] at ih' ⊢
          simp only [List.filterMap_cons, hfind_pref' B1 hB1]
          cases hf1 : req.find? fun r => r.1 == B1.bid with
          | some r1 =>
            have hnone_nr : (newReqs.find? fun r => r.1 == B1.bid) = none := by
              rw [List.find?_eq_none]
              intro r hr hbeq
              have hrb := beq_iff_eq.mp hbeq
              have hnone := hnew_fresh B1 hB1 ⟨r, hr, hrb⟩
              rw [hnone] at hf1; cases hf1
            simp only [hnone_nr, Option.map_none, Option.map_some, List.map_cons, List.sum_cons]
            linarith
          | none =>
            cases hf2 : newReqs.find? fun r => r.1 == B1.bid with
            | none => simp only [Option.map_none]; exact ih'
            | some r2 =>
              simp only [Option.map_none, Option.map_some, List.map_cons, List.sum_cons]
              linarith
      rw [hsplit_sum pref' (fun _ h => h)]
      congr 1
      let g : ℕ × ℕ → ℤ := fun r =>
        (if w = r.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB r.1 then 1 else 0)
      have hpref'_nd : (pref'.map Blossom.bid).Nodup :=
        hB.2.1.sublist (by rw [hsplit]; exact (List.sublist_append_left pref' _).map Blossom.bid)
      have hsub_nr : ((pref'.filterMap fun B' =>
          (newReqs.find? fun r => r.1 == B'.bid).map fun r => (B', r.2)).map
            fun p => (p.1.bid, p.2)).Perm
          (newReqs.filter fun r => decide (N ≤ r.1)) := by
        have hnd1 : ((pref'.filterMap fun B' =>
            (newReqs.find? fun r => r.1 == B'.bid).map fun r => (B', r.2)).map
              fun p => (p.1.bid, p.2)).Nodup := by
          have hnd_fst : (((pref'.filterMap fun B' =>
              (newReqs.find? fun r => r.1 == B'.bid).map fun r => (B', r.2)).map
                fun p => (p.1.bid, p.2)).map Prod.fst).Nodup := by
            have hsub : ∀ (L : List Blossom), (((L.filterMap fun B' =>
                (newReqs.find? fun r => r.1 == B'.bid).map fun r => (B', r.2)).map
                  fun p => (p.1.bid, p.2)).map Prod.fst).Sublist (L.map Blossom.bid) := by
              intro L; induction L with
              | nil => simp
              | cons x xs ih =>
                simp only [List.filterMap_cons, List.map_cons]
                cases newReqs.find? fun r => r.1 == x.bid
                · exact List.Sublist.cons x.bid ih
                · simpa using List.Sublist.cons_cons x.bid ih
            exact hpref'_nd.sublist (hsub pref')
          exact List.Nodup.of_map Prod.fst hnd_fst
        have hnd2 : (newReqs.filter fun r => decide (N ≤ r.1)).Nodup :=
          (List.Nodup.of_map Prod.fst hnr_nd).filter _
        rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
        intro ⟨pid, u⟩
        simp only [List.mem_map, List.mem_filterMap, Option.map_eq_some_iff,
          List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨B', u'⟩, ⟨B1, hB1, r, hfr, hpair⟩, hpair2⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
          have hrm := List.mem_of_find?_eq_some hfr
          have hfp := List.find?_some hfr
          have hrp := beq_iff_eq.mp hfp
          obtain ⟨k, hk, hBk⟩ := hpref'_idx B1 hB1
          exact ⟨by rwa [← hrp], (hB.1 B1 (hBk ▸ List.getElem_mem (hk.trans hidxB))).1⟩
        · rintro ⟨hin, hge⟩
          rcases hnr_split (pid, u) hin with ⟨hlt, _⟩ | ⟨B', hB', hB'bid⟩
          · omega
          · have hex : ∃ r ∈ newReqs, (r.1 == B'.bid) = true :=
              ⟨(pid, u), hin, by simp [hB'bid]⟩
            obtain ⟨r0, hfr0⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
            have hr0m := List.mem_of_find?_eq_some hfr0
            have hfp0 := List.find?_some hfr0
            have hr0p := beq_iff_eq.mp hfp0
            have hr0_eq : r0 = (pid, u) := by
              obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hr0m
              obtain ⟨i2, hi2, h2⟩ := List.mem_iff_getElem.mp hin
              have hi12 : i1 = i2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnr_nd)
                (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩)
                (by simpa [h2, hB'bid] using hr0p))
              subst hi12; exact h2
            subst hr0_eq
            exact ⟨(B', u), ⟨B', hB', (pid, u), hfr0, rfl⟩, Prod.ext hB'bid rfl⟩
      have hsum_eq1 : ((pref'.filterMap fun B' =>
          (newReqs.find? fun r => r.1 == B'.bid).map fun r => (B', r.2)).map f).sum =
          ((newReqs.filter fun r => decide (N ≤ r.1)).map g).sum := by
        have hcomp : ((pref'.filterMap fun B' =>
            (newReqs.find? fun r => r.1 == B'.bid).map fun r => (B', r.2)).map f) =
            (((pref'.filterMap fun B' =>
              (newReqs.find? fun r => r.1 == B'.bid).map fun r => (B', r.2)).map
                fun p => (p.1.bid, p.2)).map g) := by
          rw [List.map_map]; rfl
        rw [hcomp]
        have hperm_sum : ∀ {l₁ l₂ : List ℤ}, l₁.Perm l₂ → l₁.sum = l₂.sum := by
          intro l₁ l₂ hp
          induction hp with
          | nil => rfl
          | cons _ _ ih => simp [ih]
          | swap _ _ _ => simp; ring
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        exact hperm_sum (hsub_nr.map g)
      rw [hsum_eq1]
      have hzero_lt : ∀ r ∈ newReqs, decide (N ≤ r.1) = false → g r = 0 := by
        intro r hr hf
        have hlt : r.1 < N := by simpa using hf
        rcases hnr_split r hr with ⟨_, heq⟩ | ⟨B', hB', hB'bid⟩
        · dsimp [g]; rw [heq, oldBase_lt hM hB hlt]; ring
        · obtain ⟨k, hk, hBk⟩ := hpref'_idx B' hB'
          have := (hB.1 B' (hBk ▸ List.getElem_mem (hk.trans hidxB))).1; omega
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
      exact hfilt_sum newReqs hzero_lt
    refine ⟨hM'_nd, by change M'.length = st.matching.length + 1; omega, ?_, ?_, ?_, ?_, ?_,
      by simp [hout_len], ?_⟩
    · intro e he
      rcases (hM'_mem e).mp he with ⟨heM, _⟩ | heA
      · exact hM_el e heM
      · obtain ⟨_, h1, h2, hsk, _⟩ := hadd_spec e heA; exact ⟨h1, h2, hsk⟩
    · intro B' hB' e he1 he2
      have ⟨hnotr, hnota⟩ := hB_disj_children B' hB' e he1 he2
      rw [hM'_mem, hint B' (hpref'_sub B' hB') e he1 he2]
      tauto
    · intro p hp
      rcases (hact'_iff p).mp hp with hold | ⟨hB', hin⟩
      · exact hreq_mem p (by rw [hact_split]; exact List.mem_append_left _ hold)
      · obtain ⟨k, hk, hBk⟩ := hpref'_idx p.1 hB'
        have hm := (hnr_mem _ hin).2
        rwa [hB.membersOf_blossom (hBk ▸ List.getElem_mem (hk.trans hidxB))] at hm
    · intro p₁ hp₁ p₂ hp₂ hne w hw₁ hw₂
      rcases (hact'_iff p₁).mp hp₁ with h1 | ⟨hB1, hin1⟩ <;>
        rcases (hact'_iff p₂).mp hp₂ with h2 | ⟨hB2, hin2⟩
      · exact hreq_disj p₁ (by rw [hact_split]; exact List.mem_append_left _ h1)
          p₂ (by rw [hact_split]; exact List.mem_append_left _ h2) hne w hw₁ hw₂
      · obtain ⟨k2, hk2, hBk2⟩ := hpref'_idx p₂.1 hB2
        have hwB : w ∈ B.members := hB_eq ▸ hB.mem_members_of_child hidxB
          (hB_eq.symm ▸ (hnr_mem _ hin2).1)
          (by rwa [hB.membersOf_blossom (hBk2 ▸ List.getElem_mem (hk2.trans hidxB))])
        obtain ⟨k1, hk1, hBk1⟩ := hpref'_idx p₁.1 (by
          simp_rw [activeReqs_eq] at h1; rw [List.mem_filterMap] at h1
          obtain ⟨B1, hB1m, hmap⟩ := h1; simp only [Option.map_eq_some_iff] at hmap
          obtain ⟨_, _, hpair⟩ := hmap; cases hpair; exact hB1m)
        have hne1B : p₁.1.bid ≠ B.bid := fun h => by
          have := hB.idx_eq_of_bid_eq (hk1.trans hidxB) hidxB (by rw [hBk1, hB_eq, h]); omega
        exact hreq_disj p₁ (by rw [hact_split]; exact List.mem_append_left _ h1)
          (B, v) (by rw [hact_split]; simp) hne1B w hw₁ hwB
      · obtain ⟨k1, hk1, hBk1⟩ := hpref'_idx p₁.1 hB1
        have hwB : w ∈ B.members := hB_eq ▸ hB.mem_members_of_child hidxB
          (hB_eq.symm ▸ (hnr_mem _ hin1).1)
          (by rwa [hB.membersOf_blossom (hBk1 ▸ List.getElem_mem (hk1.trans hidxB))])
        obtain ⟨k2, hk2, hBk2⟩ := hpref'_idx p₂.1 (by
          simp_rw [activeReqs_eq] at h2; rw [List.mem_filterMap] at h2
          obtain ⟨B2, hB2m, hmap⟩ := h2; simp only [Option.map_eq_some_iff] at hmap
          obtain ⟨_, _, hpair⟩ := hmap; cases hpair; exact hB2m)
        have hne2B : p₂.1.bid ≠ B.bid := fun h => by
          have := hB.idx_eq_of_bid_eq (hk2.trans hidxB) hidxB (by rw [hBk2, hB_eq, h]); omega
        exact hreq_disj p₂ (by rw [hact_split]; exact List.mem_append_left _ h2)
          (B, v) (by rw [hact_split]; simp) hne2B w hw₂ hwB
      · obtain ⟨i1, hi1, hci1⟩ := List.mem_iff_getElem.mp (hnr_mem _ hin1).1
        obtain ⟨i2, hi2, hci2⟩ := List.mem_iff_getElem.mp (hnr_mem _ hin2).1
        obtain ⟨k1, hk1, hBk1⟩ := hpref'_idx p₁.1 hB1
        obtain ⟨k2, hk2, hBk2⟩ := hpref'_idx p₂.1 hB2
        have hi_ne : i1 ≠ i2 := fun h => by subst h; exact hne (hci1.symm.trans hci2)
        have hw1' : w ∈ membersOf N st.blossoms (B.cycle.getD i1 0) := by
          rw [List.getD_eq_getElem _ _ hi1, hci1,
            hB.membersOf_blossom (hBk1 ▸ List.getElem_mem (hk1.trans hidxB))]
          exact hw₁
        have hw2' : w ∈ membersOf N st.blossoms (B.cycle.getD i2 0) := by
          rw [List.getD_eq_getElem _ _ hi2, hci2,
            hB.membersOf_blossom (hBk2 ▸ List.getElem_mem (hk2.trans hidxB))]
          exact hw₂
        exact hcy.2.2.2.2.2.1 i1 hi1 i2 hi2 hi_ne w hw1' hw2'
    · intro w hw
      have hdw := hdeg w hw
      rw [hact_split, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        at hdw
      have hdm := hM'_deg w
      have had := hadd_deg w hw
      have hrd := hrem_deg w hw
      have hsa := hsum_act' w hw
      have hsplit_nr : ∀ (L : List (ℕ × ℕ)), (L.map fun r =>
            (if w = r.2 then (1 : ℤ) else 0) - (if w = oldBase hM hB r.1 then 1 else 0)).sum =
          (L.map fun r => if w = r.2 then (1 : ℤ) else 0).sum -
          (L.map fun r => if w = oldBase hM hB r.1 then (1 : ℤ) else 0).sum := by
        intro L; induction L with
        | nil => simp
        | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hsplit_nr newReqs] at hsa
      linarith
    · intro i hi hio
      cases i with
      | zero =>
        refine ⟨j, hj_spec.1, rfl, ?_⟩
        intro idx hidx hodd
        have hidx' : idx < L := by simpa [rotateLeft_length] using hidx
        exact (hM'_mem _).mpr (hrot_odd idx hidx' hodd)
      | succ i' =>
        have hi' : i' < suf.length := by simpa using hi
        have hio' : i' < outB.length := by simpa using hio
        obtain ⟨ji, hji, hBo_eq, hBo_odd⟩ := hout_spec i' hi' hio'
        refine ⟨ji, hji, hBo_eq, fun idx hidx hodd => ?_⟩
        have hinM := hBo_odd idx hidx hodd
        rw [hM'_mem]; left; refine ⟨hinM, fun hrem => ?_⟩
        obtain ⟨_, m, hm, _, heq_e⟩ := hrem_spec _ hrem
        have hmp := hce_prop m hm
        have hBo_len : (outB[i']'hio').cycle.length = suf[i'].cycle.length := by
          rw [hBo_eq]; exact rotateLeft_length _ _
        have hidx_lt : idx < suf[i'].cycle.length := hBo_len ▸ hidx
        have hsi_idx : pref'.length + 1 + i' < st.blossoms.length := by rw [hsplit]; simp; omega
        have hsi_eq : st.blossoms[pref'.length + 1 + i']'hsi_idx = suf[i'] := by
          simp [hsplit,
            List.getElem_append_right (show pref'.length ≤ pref'.length + 1 + i' by omega),
            show pref'.length + 1 + i' - pref'.length = i' + 1 by omega]
        have hcy_s := hB.2.2.2.1 (pref'.length + 1 + i') hsi_idx
        rw [hsi_eq] at hcy_s
        set eS := (outB[i']'hio').cycleEdges.getD idx (0, 0)
        have heS_eq : eS =
            suf[i'].cycleEdges.getD ((ji + idx) % suf[i'].cycle.length) (0, 0) := by
          dsimp [eS]; rw [hBo_eq]
          exact rotateLeft_getD suf[i'].cycleEdges (0, 0) (hcy_s.2.2.2.1.symm ▸ hji)
            (hcy_s.2.2.2.1.symm ▸ hidx_lt) |>.trans (by rw [hcy_s.2.2.2.1])
        set idxS := (ji + idx) % suf[i'].cycle.length
        have hidxS_lt : idxS < suf[i'].cycle.length := Nat.mod_lt _ (by omega)
        have heS_spec := hcy_s.2.2.2.2.2.2.2 idxS hidxS_lt
        rw [← heS_eq] at heS_spec
        have heS_in_B : eS.1 ∈ B.members ∧ eS.2 ∈ B.members := by
          rcases canonEdge_eq_iff.mp heq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ hmp.2.2.1, h2 ▸ hmp.2.2.2.1⟩
          · exact ⟨h1 ▸ hmp.2.2.2.1, h2 ▸ hmp.2.2.1⟩
        have heS1_s : eS.1 ∈ suf[i'].members := hsi_eq ▸ hB.mem_members_of_child hsi_idx
          (hsi_eq.symm ▸ by rw [List.getD_eq_getElem _ _ hidxS_lt]; exact List.getElem_mem _)
          heS_spec.1
        have heS1_lt : eS.1 < N := (hB.2.2.1 B hB_mem_st).2.1 eS.1 heS_in_B.1
        have hd1 := (hB.mem_members_iff_isDesc heS1_lt pref'.length hidxB).mp
          (hB_eq.symm ▸ heS_in_B.1)
        have hd2 := (hB.mem_members_iff_isDesc heS1_lt (pref'.length + 1 + i') hsi_idx).mp
          (hsi_eq.symm ▸ heS1_s)
        have hcomp := IsDesc.comparable hB hidxB hd1 hd2 (by omega)
        have hwalk : ∀ {c : ℕ}, IsDesc st.blossoms c (pref'.length + 1 + i') → c ≠ suf[i'].bid →
            ∃ c0 ∈ suf[i'].cycle,
              ∀ x ∈ membersOf N st.blossoms c, x ∈ membersOf N st.blossoms c0 := by
          intro c hd
          generalize htarget : pref'.length + 1 + i' = tgt at hd
          induction hd with
          | self _ =>
            intro hne
            have hbid : st.blossoms[pref'.length + 1 + i'].bid = suf[i'].bid :=
              congrArg Blossom.bid hsi_eq
            exact absurd (htarget ▸ hbid) hne
          | @step c1 mid1 idx1 hmid1 hidx1 hc1 hup1 ih1 =>
            intro _
            by_cases hmeq : mid1 = pref'.length + 1 + i'
            · subst hmeq; exact ⟨c1, hsi_eq ▸ hc1, fun x hx => hx⟩
            · have hne_mid : st.blossoms[mid1].bid ≠ suf[i'].bid := fun h =>
                hmeq (hB.idx_eq_of_bid_eq hmid1 hsi_idx
                  (h.trans (congrArg Blossom.bid hsi_eq.symm)))
              obtain ⟨c0, hc0, hsub⟩ := ih1 htarget hne_mid
              refine ⟨c0, hc0, fun x hx => hsub x ?_⟩
              rw [hB.membersOf_blossom (List.getElem_mem hmid1)]
              exact hB.mem_members_of_child hmid1 hc1 hx
        have hne_Bs : B.bid ≠ suf[i'].bid := fun h => by
          have := hB.idx_eq_of_bid_eq hidxB hsi_idx (by rw [hB_eq, hsi_eq, h]); omega
        obtain ⟨c0, hc0, hsub⟩ := hwalk hcomp (hB_eq.symm ▸ hne_Bs)
        obtain ⟨j0, hj0, hcj0⟩ := List.mem_iff_getElem.mp hc0
        have hin1 : eS.1 ∈ membersOf N st.blossoms (suf[i'].cycle.getD j0 0) := by
          rw [List.getD_eq_getElem _ _ hj0, hcj0]
          exact hsub eS.1 (by rw [hB.membersOf_blossom (List.getElem_mem hidxB), hB_eq]
                              exact heS_in_B.1)
        have hin2 : eS.2 ∈ membersOf N st.blossoms (suf[i'].cycle.getD j0 0) := by
          rw [List.getD_eq_getElem _ _ hj0, hcj0]
          exact hsub eS.2 (by rw [hB.membersOf_blossom (List.getElem_mem hidxB), hB_eq]
                              exact heS_in_B.2)
        have heq1 : idxS = j0 := by
          by_contra hne; exact hcy_s.2.2.2.2.2.1 idxS hidxS_lt j0 hj0 hne _ heS_spec.1 hin1
        have heq2 : (idxS + 1) % suf[i'].cycle.length = j0 := by
          by_contra hne
          exact hcy_s.2.2.2.2.2.1 ((idxS + 1) % suf[i'].cycle.length)
            (Nat.mod_lt _ (by have := hcy_s.2.1; omega)) j0 hj0 hne _ heS_spec.2.1 hin2
        have hLs := hcy_s.2.1
        by_cases hlast : idxS + 1 = suf[i'].cycle.length
        · rw [hlast, Nat.mod_self] at heq2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq2; omega

end PaperLib.Complexity.Edmonds
