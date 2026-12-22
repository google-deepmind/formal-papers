module

public import PaperLib.Computability.Complexity.EdmondsMatching.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
/-!
# Structural Theory of Edmonds' Blossom Hierarchy and Alternating Forest
This module develops the structural consequences of `BlossomInv` and `TreeInv` in
`PaperLib.Computability.Complexity.EdmondsMatching.Defs`:

* **Laminarity & size bound**: every two active blossoms are either disjoint or nested in strict
  topological order, `surface` identifies the unique parentless (maximal) pseudonode containing
  each vertex, and `2 * st.blossoms.length < N`.
* **Factor-criticality & fullness**: every active blossom `B` contains `B.members.length / 2`
  matching edges, leaving a unique base vertex `baseVertex` uncovered internally, so every surface
  pseudonode has at most one external matching edge.
* **Alternating forest paths & LCA**: acyclicity (`∃ rank`) implies `pathFromRoot` terminates in
  `≤ N` steps at the tree root without duplicates, alternating between EVEN and ODD nodes, and the
  lowest common ancestor of two distinct EVEN nodes in the same tree is EVEN.

## Main results
* `PaperLib.Complexity.Edmonds.BlossomInv.laminar_lt`: active blossoms form a laminar family.
* `PaperLib.Complexity.Edmonds.BlossomInv.surfaceBlossom?_spec`: characterization of `surface`.
* `PaperLib.Complexity.Edmonds.BlossomInv.two_mul_length_lt`: `2 * st.blossoms.length < N`.
* `PaperLib.Complexity.Edmonds.BlossomInv.blossom_full_and_base`: every blossom is full and has a
  unique internal-unmatched base vertex.
* `PaperLib.Complexity.Edmonds.BlossomInv.initTree_treeInv`: `initTree` satisfies `TreeInv`.
* `PaperLib.Complexity.Edmonds.TreeInv.pathFromRoot_spec`: root-to-node path specification.
* `PaperLib.Complexity.Edmonds.TreeInv.lca_isEven`: LCA of distinct EVEN nodes is EVEN.
-/
public section
namespace PaperLib.Complexity.Edmonds

/-! ### Basic helper lemmas on `canonEdge`, matching incidence, `membersOf`, and `BlossomInv` -/

theorem canonEdge_comm (a b : ℕ) : canonEdge a b = canonEdge b a := by
  simp_rw [canonEdge_eq]; split_ifs <;> first | rfl | (congr 1 <;> omega)

theorem canonEdge_eq_of_lt {a b : ℕ} (h : a < b) : canonEdge a b = (a, b) := by
  simp_rw [canonEdge_eq]; simp [le_of_lt h]

theorem canonEdge_fst_lt_snd {a b : ℕ} (h : a ≠ b) : (canonEdge a b).1 < (canonEdge a b).2 := by
  simp_rw [canonEdge_eq]; split_ifs <;> omega

theorem canonEdge_mem_endpoints {a b : ℕ} :
    ((canonEdge a b).1 = a ∧ (canonEdge a b).2 = b) ∨
      ((canonEdge a b).1 = b ∧ (canonEdge a b).2 = a) := by
  simp_rw [canonEdge_eq]; split_ifs <;> simp

theorem canonEdge_eq_iff {a b c d : ℕ} :
    canonEdge a b = canonEdge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp_rw [canonEdge_eq]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem blossomDualSum_comm (blossoms : List Blossom) (u v : ℕ) :
    blossomDualSum blossoms u v = blossomDualSum blossoms v u := by
  simp_rw [blossomDualSum_eq]
  exact congrArg List.sum (congrArg (List.map Blossom.z) (List.filter_congr fun _ _ =>
    Bool.and_comm _ _))

theorem slack_comm {N : ℕ} {W : List ℤ} {T : ℕ} (hW : ValidWeightMatrix N W T)
    (st : EdmondsState) {u v : ℕ} (hu : u < N) (hv : v < N) :
    slack N W st u v = slack N W st v u := by
  simp_rw [slack_eq]; rw [hW.2.2.2.1 u hu v hv, blossomDualSum_comm]; ring

/-- In a valid matching, any two edges incident to the same vertex `w < N` are equal. -/
theorem IsMatchingList.eq_of_inc {N : ℕ} {M : List (ℕ × ℕ)} (hM : IsMatchingList N M)
    {e₁ e₂ : ℕ × ℕ} {w : ℕ} (hw : w < N) (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M)
    (hw₁ : e₁.1 = w ∨ e₁.2 = w) (hw₂ : e₂.1 = w ∨ e₂.2 = w) : e₁ = e₂ := by
  by_contra hne
  have hsub : ({e₁, e₂} : Finset (ℕ × ℕ)) ⊆
      (M.filter fun x => x.1 == w || x.2 == w).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [List.mem_toFinset, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
    rcases hx with rfl | rfl
    · exact ⟨h₁, hw₁⟩
    · exact ⟨h₂, hw₂⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, List.toFinset_card_of_nodup ((isMatchingList_nodup hM).filter _)]
    at hcard
  have := hM.2 w hw
  omega

/-- Handshaking sum on a duplicate-free vertex list `S` for edges with both endpoints in `S`. -/
theorem sum_incident_eq_two_mul {S : List ℕ} (hS_nd : S.Nodup) {L : List (ℕ × ℕ)}
    (hL : ∀ e ∈ L, e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S) :
    (S.map fun u => (L.filter fun e => e.1 == u || e.2 == u).length).sum = 2 * L.length := by
  induction L with
  | nil => simp
  | cons e es ih =>
    have he := hL e List.mem_cons_self
    have hes : ∀ e' ∈ es, e'.1 < e'.2 ∧ e'.1 ∈ S ∧ e'.2 ∈ S := fun e' h =>
      hL e' (List.mem_cons_of_mem _ h)
    have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (l.map fun u => f u + g u).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; omega
    have hstep : (S.map fun u =>
          ((e :: es).filter fun e' => e'.1 == u || e'.2 == u).length).sum =
        (S.map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum +
          (S.map fun u => (es.filter fun e' => e'.1 == u || e'.2 == u).length).sum := by
      rw [← hadd]; congr 1; refine List.map_congr_left fun u _ => ?_
      simp only [List.filter_cons]
      by_cases hu : e.1 = u ∨ e.2 = u
      · simp [show (e.1 == u || e.2 == u) = true by simp [hu], hu]; omega
      · simp [show (e.1 == u || e.2 == u) = false by
          simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto, hu]
    rw [hstep, ih hes, List.length_cons]
    have htwo : (S.map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum = 2 := by
      have hfi : (S.map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum =
          (S.filter fun u => decide (e.1 = u ∨ e.2 = u)).length := by
        clear hstep hes ih hL he hadd hS_nd
        induction S with
        | nil => simp
        | cons a t iht => by_cases h : e.1 = a ∨ e.2 = a <;> simp [h, iht]; omega
      rw [hfi, ← List.toFinset_card_of_nodup (hS_nd.filter _)]
      have hset : (S.filter fun u => decide (e.1 = u ∨ e.2 = u)).toFinset = {e.1, e.2} := by
        ext u; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h.imp Eq.symm Eq.symm, fun h => by
          rcases h with rfl | rfl
          · exact ⟨he.2.1, Or.inl rfl⟩
          · exact ⟨he.2.2, Or.inr rfl⟩⟩
      rw [hset, Finset.card_pair (Nat.ne_of_lt he.1)]
    omega

theorem BlossomInv.idx_eq_of_bid_eq {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {i j : ℕ} (hi : i < st.blossoms.length) (hj : j < st.blossoms.length)
    (heq : st.blossoms[i].bid = st.blossoms[j].bid) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hB.2.1)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using heq))

theorem BlossomInv.find_bid_eq {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {idx : ℕ} (hidx : idx < st.blossoms.length) :
    st.blossoms.find? (fun B => B.bid == st.blossoms[idx].bid) = some st.blossoms[idx] := by
  have hex : ∃ B ∈ st.blossoms, (B.bid == st.blossoms[idx].bid) = true :=
    ⟨st.blossoms[idx], List.getElem_mem hidx, beq_self_eq_true _⟩
  obtain ⟨B, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hp := List.find?_some hfind; rw [beq_iff_eq] at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hfind)
  have hji := hB.idx_eq_of_bid_eq hj hidx hp
  subst hji; exact hfind

theorem BlossomInv.find_bid_eq_of_mem {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {B : Blossom} (hBm : B ∈ st.blossoms) :
    st.blossoms.find? (fun B' => B'.bid == B.bid) = some B := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
  exact hB.find_bid_eq hidx

theorem BlossomInv.membersOf_lt {N : ℕ} {st : EdmondsState}
    {v : ℕ} (hv : v < N) : membersOf N st.blossoms v = [v] := by
  simp [membersOf_eq, hv]

theorem BlossomInv.membersOf_blossom {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {B : Blossom} (hBm : B ∈ st.blossoms) :
    membersOf N st.blossoms B.bid = B.members := by
  have hge := (hB.1 B hBm).1
  simp_rw [membersOf_eq]
  simp [Nat.not_lt.mpr hge, hB.find_bid_eq_of_mem hBm]

theorem BlossomInv.membersOf_nonempty {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {pid : ℕ}
    (hpid : pid < N ∨ ∃ B ∈ st.blossoms, B.bid = pid) :
    ∃ v < N, v ∈ membersOf N st.blossoms pid := by
  rcases hpid with hlt | ⟨B, hBm, rfl⟩
  · exact ⟨pid, hlt, by simp [membersOf_eq, hlt]⟩
  · rw [hB.membersOf_blossom hBm]
    have hinfo := hB.2.2.1 B hBm
    have hne : B.members ≠ [] := by intro h; rw [h] at hinfo; simp at hinfo
    obtain ⟨v, vs, hveq⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨v, hinfo.2.1 v (hveq ▸ List.mem_cons_self), hveq ▸ List.mem_cons_self⟩

theorem BlossomInv.membersOf_nodup_and_lt {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {pid : ℕ}
    (hpid : pid < N ∨ ∃ B ∈ st.blossoms, B.bid = pid) :
    (membersOf N st.blossoms pid).Nodup ∧
      (∀ v ∈ membersOf N st.blossoms pid, v < N) ∧
      (membersOf N st.blossoms pid).length % 2 = 1 := by
  rcases hpid with hlt | ⟨B, hBm, rfl⟩
  · simp [membersOf_eq, hlt]
  · rw [hB.membersOf_blossom hBm]
    have hinfo := hB.2.2.1 B hBm
    exact ⟨hinfo.1, hinfo.2.1, hinfo.2.2.2⟩

theorem BlossomInv.mem_members_of_child {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {idx : ℕ} (hidx : idx < st.blossoms.length)
    {c : ℕ} (hc : c ∈ st.blossoms[idx].cycle) {v : ℕ}
    (hv : v ∈ membersOf N st.blossoms c) : v ∈ st.blossoms[idx].members :=
  (hB.2.2.2.1 idx hidx).2.2.2.2.2.2.1 v |>.mpr ⟨c, hc, hv⟩

/-! ### Ancestor chains, laminarity, surface pseudonodes, and size bound -/

/-- `IsDesc blossoms c idx` holds when pseudonode `c` is an ancestor-tree descendant of
`blossoms[idx]` (either `c = blossoms[idx].bid`, or `c` lies in a child cycle leading up to
`blossoms[idx]`). -/
inductive IsDesc (blossoms : List Blossom) : ℕ → ℕ → Prop
  | self {idx : ℕ} (hidx : idx < blossoms.length) : IsDesc blossoms blossoms[idx].bid idx
  | step {c mid idx : ℕ} (hmid : mid < blossoms.length) (hidx : idx < blossoms.length)
      (hc : c ∈ blossoms[mid].cycle) (hup : IsDesc blossoms blossoms[mid].bid idx) :
      IsDesc blossoms c idx

theorem IsDesc.idx_lt {blossoms : List Blossom} {c j : ℕ} (h : IsDesc blossoms c j) :
    j < blossoms.length := by
  cases h with
  | self hj => exact hj
  | step _ hj _ _ => exact hj

theorem IsDesc.eq_or_mem_cycle {blossoms : List Blossom} {c j : ℕ} (h : IsDesc blossoms c j) :
    (∃ hj : j < blossoms.length, c = blossoms[j].bid) ∨
      ∃ mid, ∃ _ : mid < blossoms.length, c ∈ blossoms[mid].cycle := by
  cases h with
  | self hj => exact Or.inl ⟨hj, rfl⟩
  | step hmid _ hc _ => exact Or.inr ⟨_, hmid, hc⟩

theorem IsDesc.trans_blossom {blossoms : List Blossom} {c i j : ℕ}
    (hi : i < blossoms.length) (h1 : IsDesc blossoms c i)
    (h2 : IsDesc blossoms blossoms[i].bid j) : IsDesc blossoms c j := by
  have hj := h2.idx_lt
  induction h1 with
  | self _ => exact h2
  | step hmid _ hc _ ih => exact IsDesc.step hmid hj hc (ih hi h2)

theorem IsDesc.le_of_bid {N : ℕ} {W : List ℤ} {st : EdmondsState} (hB : BlossomInv N W st)
    {i j : ℕ} (hi : i < st.blossoms.length) (h : IsDesc st.blossoms st.blossoms[i].bid j) :
    i ≤ j := by
  generalize heq : st.blossoms[i].bid = c at h
  induction h generalizing i with
  | @self idx' hj => have := hB.idx_eq_of_bid_eq hi hj heq; omega
  | @step c' mid' idx' hmid hj hc _ ih =>
    rcases (hB.2.2.2.1 mid' hmid).2.2.2.2.1 c' hc with hlt | ⟨k, hkm, hkb⟩
    · have := (hB.1 _ (List.getElem_mem hi)).1; omega
    · have hik := hB.idx_eq_of_bid_eq hi (hkm.trans hmid) (heq.trans hkb.symm)
      have hle := ih hmid rfl; omega

/-- Every `IsDesc` chain from a pseudonode `c` to two indices `i, j` is totally ordered:
if `i ≤ j` then `st.blossoms[i].bid` is a descendant of `j`. -/
theorem IsDesc.comparable {N : ℕ} {W : List ℤ} {st : EdmondsState} (hB : BlossomInv N W st) :
    ∀ {c i j : ℕ} (hi : i < st.blossoms.length),
      IsDesc st.blossoms c i → IsDesc st.blossoms c j →
      i ≤ j → IsDesc st.blossoms st.blossoms[i].bid j := by
  intro c i j hi h1 h2 hij
  have hj := h2.idx_lt
  induction h1 with
  | self _ => exact h2
  | @step c' mid1 idx1 hmid1 _ hc1 hup1 ih =>
    cases h2 with
    | self _ =>
      rcases (hB.2.2.2.1 mid1 hmid1).2.2.2.2.1 _ hc1 with hlt | ⟨k, hkm, hkb⟩
      · have := (hB.1 _ (List.getElem_mem hj)).1; omega
      · have hjk := hB.idx_eq_of_bid_eq hj (hkm.trans hmid1) hkb.symm
        have hmi := hup1.le_of_bid hB hmid1; omega
    | @step _ mid2 _ hmid2 _ hc2 hup2 =>
      have hmeq : mid1 = mid2 := by
        by_contra hne; exact hB.2.2.2.2 mid1 hmid1 mid2 hmid2 hne c' hc1 hc2
      subst hmeq; exact ih hi hup2 hij

theorem BlossomInv.mem_members_iff_isDesc {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {v : ℕ} (hv : v < N) :
    ∀ idx (hidx : idx < st.blossoms.length),
      v ∈ st.blossoms[idx].members ↔ IsDesc st.blossoms v idx := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hidx
    constructor
    · intro hvm
      have hcy := hB.2.2.2.1 idx hidx
      obtain ⟨c, hc, hvc⟩ := (hcy.2.2.2.2.2.2.1 v).mp hvm
      rcases hcy.2.2.2.2.1 c hc with hclt | ⟨k, hki, hkb⟩
      · have hveq : v = c := by
          simp only [membersOf_eq, hclt, ↓reduceIte, List.mem_singleton] at hvc; exact hvc
        exact IsDesc.step hidx hidx (hveq ▸ hc) (IsDesc.self hidx)
      · rw [← hkb, hB.membersOf_blossom (List.getElem_mem (hki.trans hidx))] at hvc
        have hd := (ih k hki (hki.trans hidx)).mp hvc
        have hstep : IsDesc st.blossoms (st.blossoms[k]'(hki.trans hidx)).bid idx :=
          IsDesc.step hidx hidx (hkb ▸ hc) (IsDesc.self hidx)
        exact hd.trans_blossom (hki.trans hidx) hstep
    · intro hd
      have hsub : ∀ {c j : ℕ} (hj : j < st.blossoms.length),
          IsDesc st.blossoms c j → ∀ w ∈ membersOf N st.blossoms c, w ∈ st.blossoms[j].members := by
        intro c j hj hdj
        induction hdj with
        | self hj' =>
          intro w hw; rwa [hB.membersOf_blossom (List.getElem_mem hj')] at hw
        | @step c' mid' idx' hm hj' hcm _ ih' =>
          intro w hw
          have hwm : w ∈ st.blossoms[mid'].members := hB.mem_members_of_child hm hcm hw
          exact ih' hj' w (by rwa [hB.membersOf_blossom (List.getElem_mem hm)])
      exact hsub hidx hd v (by simp [membersOf_eq, hv])

/-- **Laminarity**: for any `i < j < st.blossoms.length`, either `st.blossoms[i].members` and
`st.blossoms[j].members` are disjoint, or `st.blossoms[i].members ⊆ st.blossoms[j].members`. -/
theorem BlossomInv.laminar_lt {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {i j : ℕ} (hi : i < j) (hj : j < st.blossoms.length) :
    (∀ v, v ∈ (st.blossoms[i]'(hi.trans hj)).members → v ∉ st.blossoms[j].members) ∨
      (∀ v, v ∈ (st.blossoms[i]'(hi.trans hj)).members → v ∈ st.blossoms[j].members) := by
  by_cases hshare : ∃ v, v ∈ (st.blossoms[i]'(hi.trans hj)).members ∧ v ∈ st.blossoms[j].members
  · right
    obtain ⟨v₀, hv₀i, hv₀j⟩ := hshare
    have hv₀lt : v₀ < N := (hB.2.2.1 _ (List.getElem_mem (hi.trans hj))).2.1 v₀ hv₀i
    have hd1 := (hB.mem_members_iff_isDesc hv₀lt i (hi.trans hj)).mp hv₀i
    have hd2 := (hB.mem_members_iff_isDesc hv₀lt j hj).mp hv₀j
    have hcomp := IsDesc.comparable hB (hi.trans hj) hd1 hd2 (le_of_lt hi)
    intro v hvi
    have hvlt : v < N := (hB.2.2.1 _ (List.getElem_mem (hi.trans hj))).2.1 v hvi
    have hdv := (hB.mem_members_iff_isDesc hvlt i (hi.trans hj)).mp hvi
    exact (hB.mem_members_iff_isDesc hvlt j hj).mpr (hdv.trans_blossom (hi.trans hj) hcomp)
  · left; push Not at hshare; exact hshare

/-- Every active blossom containing `v` has index `≤` the index of `surfaceBlossom? st.blossoms v`,
and `surfaceBlossom?` is the unique parentless blossom containing `v` (if any exists). -/
theorem BlossomInv.surfaceBlossom?_spec {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) (v : ℕ) :
    match surfaceBlossom? st.blossoms v with
    | none => (∀ B ∈ st.blossoms, v ∉ B.members) ∧ surface st.blossoms v = v
    | some B => B ∈ st.blossoms ∧ v ∈ B.members ∧ surface st.blossoms v = B.bid ∧
        (∀ B' ∈ st.blossoms, v ∈ B'.members → ∀ w ∈ B'.members, w ∈ B.members) ∧
        (∀ B' ∈ st.blossoms, B.bid ∉ B'.cycle) := by
  cases hs : surfaceBlossom? st.blossoms v with
  | none =>
    dsimp only
    refine ⟨fun B hBm hvm => ?_, ?_⟩
    · simp_rw [surfaceBlossom?_eq] at hs
      have h := List.find?_eq_none.mp hs B (List.mem_reverse.mpr hBm)
      simp [hvm] at h
    · simp [surface_eq, hs]
  | some B =>
    dsimp only
    have hsurf_eq : surface st.blossoms v = B.bid := by simp [surface_eq, hs]
    simp_rw [surfaceBlossom?_eq] at hs
    have hBm : B ∈ st.blossoms := List.mem_reverse.mp (List.mem_of_find?_eq_some hs)
    have hvB : v ∈ B.members := by
      have hp := List.find?_some hs
      exact decide_eq_true_eq.mp hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
    have hmax : ∀ j (hj : j < st.blossoms.length), v ∈ st.blossoms[j].members → j ≤ idx := by
      intro j hj hvj
      by_contra hgt
      obtain ⟨_, l₁, l₂, hrev, hnone⟩ := List.find?_eq_some_iff_append.mp hs
      have hlen_l1 : l₁.length = st.blossoms.length - 1 - idx := by
        have hget : st.blossoms.reverse[st.blossoms.length - 1 - idx]'(by simp; omega) =
            st.blossoms[idx] := by
          rw [List.getElem_reverse]; congr 1; omega
        have hpos_l1 : l₁.length < st.blossoms.reverse.length := by rw [hrev]; simp
        have hget2 : st.blossoms.reverse[l₁.length]'hpos_l1 = st.blossoms[idx] := by simp [hrev]
        have hnd : st.blossoms.reverse.Nodup :=
          List.nodup_reverse.mpr (List.Nodup.of_map Blossom.bid hB.2.1)
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨l₁.length, hpos_l1⟩) (a₂ := ⟨st.blossoms.length - 1 - idx, by simp; omega⟩)
          (hget2.trans hget.symm))
      have hk : st.blossoms.length - 1 - j < l₁.length := by omega
      have h1 : l₁[st.blossoms.length - 1 - j]'hk = st.blossoms[j] := by
        have h2 : st.blossoms.reverse[st.blossoms.length - 1 - j]'(by simp; omega) =
            l₁[st.blossoms.length - 1 - j]'hk := by simp [hrev, List.getElem_append_left hk]
        rw [← h2, List.getElem_reverse]; congr 1; omega
      have := hnone st.blossoms[j] (h1 ▸ List.getElem_mem hk)
      simp [hvj] at this
    refine ⟨List.getElem_mem hidx, hvB, hsurf_eq, ?_, ?_⟩
    · intro B' hB'm hvB' w hwB'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB'm
      have hle := hmax j hj hvB'
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hwB'
      · rcases hB.laminar_lt hlt hidx with hdisj | hsub
        · exact absurd hvB (hdisj v hvB')
        · exact hsub w hwB'
    · intro B' hB'm hcy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB'm
      have hvB' : v ∈ st.blossoms[j].members :=
        hB.mem_members_of_child hj hcy (by rwa [hB.membersOf_blossom (List.getElem_mem hidx)])
      have hle := hmax j hj hvB'
      have hlt : idx < j := by
        rcases (hB.2.2.2.1 j hj).2.2.2.2.1 _ hcy with h1 | ⟨k, hkj, hkb⟩
        · have := (hB.1 _ (List.getElem_mem hidx)).1; omega
        · have := hB.idx_eq_of_bid_eq hidx (hkj.trans hj) hkb.symm; omega
      omega

theorem BlossomInv.mem_membersOf_surface {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {v : ℕ} (hv : v < N) :
    v ∈ membersOf N st.blossoms (surface st.blossoms v) := by
  have hs := hB.surfaceBlossom?_spec v
  cases h : surfaceBlossom? st.blossoms v with
  | none =>
    rw [h] at hs; rw [hs.2, membersOf_lt hv]; simp
  | some B =>
    rw [h] at hs; rw [hs.2.2.1, hB.membersOf_blossom hs.1]; exact hs.2.1

theorem BlossomInv.surface_eq_of_mem_surface {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {v w : ℕ} (hv : v < N)
    (hw : w ∈ membersOf N st.blossoms (surface st.blossoms v)) :
    surface st.blossoms w = surface st.blossoms v := by
  have hsv := hB.surfaceBlossom?_spec v
  cases h : surfaceBlossom? st.blossoms v with
  | none =>
    rw [h] at hsv
    rw [hsv.2, membersOf_lt hv, List.mem_singleton] at hw
    subst hw; rfl
  | some B =>
    rw [h] at hsv
    rw [hsv.2.2.1, hB.membersOf_blossom hsv.1] at hw
    have hwlt : w < N := (hB.2.2.1 B hsv.1).2.1 w hw
    have hsw := hB.surfaceBlossom?_spec w
    cases h2 : surfaceBlossom? st.blossoms w with
    | none =>
      rw [h2] at hsw; exact absurd hw (hsw.1 B hsv.1)
    | some B2 =>
      rw [h2] at hsw
      rw [hsw.2.2.1, hsv.2.2.1]
      have hvB2 : v ∈ B2.members := hsw.2.2.2.1 B hsv.1 hw v hsv.2.1
      obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hsv.1
      obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hsw.1
      have h12 : i1 = i2 := by
        have hlt_absurd : ∀ {a b x : ℕ} (ha : a < st.blossoms.length) (hb : b < st.blossoms.length),
            x < N → a < b → x ∈ st.blossoms[a].members → x ∈ st.blossoms[b].members →
            (∀ B' ∈ st.blossoms, st.blossoms[a].bid ∉ B'.cycle) → False := by
          intro a b x ha hb hx hab hxa hxb hno
          have hcomp := IsDesc.comparable hB ha ((hB.mem_members_iff_isDesc hx a ha).mp hxa)
            ((hB.mem_members_iff_isDesc hx b hb).mp hxb) (le_of_lt hab)
          rcases hcomp.eq_or_mem_cycle with ⟨_, hbid⟩ | ⟨mid, hmid, hc⟩
          · have := hB.idx_eq_of_bid_eq ha hb hbid; omega
          · exact hno _ (List.getElem_mem hmid) hc
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_absurd hi1 hi2 hv hlt hsv.2.1 hvB2 hsv.2.2.2.2
        · exact hlt_absurd hi2 hi1 hwlt hgt hsw.2.1 hw hsw.2.2.2.2
      subst h12; rfl

theorem BlossomInv.surface_const_on_blossom {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {B : Blossom} (hBm : B ∈ st.blossoms)
    {u v : ℕ} (hu : u ∈ B.members) (hv : v ∈ B.members) :
    surface st.blossoms u = surface st.blossoms v := by
  have hult : u < N := (hB.2.2.1 B hBm).2.1 u hu
  have hsu := hB.surfaceBlossom?_spec u
  cases h : surfaceBlossom? st.blossoms u with
  | none => rw [h] at hsu; exact absurd hu (hsu.1 B hBm)
  | some B0 =>
    rw [h] at hsu
    have hvB0 : v ∈ B0.members := hsu.2.2.2.1 B hBm hu v hv
    exact (hB.surface_eq_of_mem_surface hult
      (by rw [hsu.2.2.1, hB.membersOf_blossom hsu.1]; exact hvB0)).symm

/-- If two vertices lie in different surface pseudonodes, no active blossom contains both. -/
theorem BlossomInv.blossomDualSum_eq_zero_of_surface_ne {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {u v : ℕ} (hne : surface st.blossoms u ≠ surface st.blossoms v) :
    blossomDualSum st.blossoms u v = 0 := by
  simp_rw [blossomDualSum_eq]
  have hnil : (st.blossoms.filter fun B => decide (u ∈ B.members) && decide (v ∈ B.members)) =
      [] := by
    rw [List.filter_eq_nil_iff]
    intro B hBm hboth
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
    exact hne (hB.surface_const_on_blossom hBm hboth.1 hboth.2)
  rw [hnil]; rfl

theorem BlossomInv.surface_lt_or_mem {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {v : ℕ} (hv : v < N) :
    surface st.blossoms v < N ∨ ∃ B ∈ st.blossoms, B.bid = surface st.blossoms v := by
  have hs := hB.surfaceBlossom?_spec v
  cases h : surfaceBlossom? st.blossoms v with
  | none => rw [h] at hs; exact Or.inl (hs.2.symm ▸ hv)
  | some B => rw [h] at hs; exact Or.inr ⟨B, hs.1, hs.2.2.1.symm⟩

/-- **Blossom count bound**: since every active blossom merges `≥ 3` distinct parentless
pseudonodes into `1`, `2 * st.blossoms.length < N` whenever `1 ≤ N`. -/
theorem BlossomInv.two_mul_length_lt {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hN : 1 ≤ N) (hB : BlossomInv N W st) :
    2 * st.blossoms.length < N := by
  let U : Finset ℕ := Finset.range N ∪ (st.blossoms.map Blossom.bid).toFinset
  have hdisj_U : Disjoint (Finset.range N) (st.blossoms.map Blossom.bid).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    obtain ⟨B, hBm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx2)
    have := (hB.1 B hBm).1; omega
  have hU_card : U.card = N + st.blossoms.length := by
    rw [Finset.card_union_of_disjoint hdisj_U, Finset.card_range,
      List.toFinset_card_of_nodup hB.2.1, List.length_map]
  let C (i : Fin st.blossoms.length) : Finset ℕ := (st.blossoms[i.val].cycle).toFinset
  have hC_sub : ∀ i : Fin st.blossoms.length, C i ⊆ U := by
    intro i c hc
    have hcm := List.mem_toFinset.mp hc
    rcases (hB.2.2.2.1 i.val i.isLt).2.2.2.2.1 c hcm with hlt | ⟨k, hki, hkb⟩
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨_, List.getElem_mem (hki.trans i.isLt), hkb⟩))
  have hC_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin st.blossoms.length))) C := by
    intro i _ j _ hne
    change Disjoint (C i) (C j)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hB.2.2.2.2 i.val i.isLt j.val j.isLt (fun h => hne (Fin.ext h)) c
      (List.mem_toFinset.mp hc1) (List.mem_toFinset.mp hc2)
  have h0_not : surface st.blossoms 0 ∉
      (Finset.univ : Finset (Fin st.blossoms.length)).biUnion C := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, C, List.mem_toFinset]
    intro i
    have hs := hB.surfaceBlossom?_spec 0
    cases h : surfaceBlossom? st.blossoms 0 with
    | none =>
      rw [h] at hs; rw [hs.2]
      intro hmem
      have h0in := hB.mem_members_of_child i.isLt hmem (v := 0)
        (by simp [membersOf_eq, show 0 < N by omega])
      exact hs.1 _ (List.getElem_mem i.isLt) h0in
    | some B0 =>
      rw [h] at hs; rw [hs.2.2.1]
      exact hs.2.2.2.2 _ (List.getElem_mem i.isLt)
  have h0_mem : surface st.blossoms 0 ∈ U := by
    rcases hB.surface_lt_or_mem (show 0 < N by omega) with hlt | ⟨B0, hB0m, hbid⟩
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨B0, hB0m, hbid⟩))
  have hssub : (Finset.univ : Finset (Fin st.blossoms.length)).biUnion C ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.biUnion_subset.mpr fun i _ => hC_sub i)]
    exact ⟨surface st.blossoms 0, h0_mem, h0_not⟩
  have hlt_card := Finset.card_lt_card hssub
  rw [Finset.card_biUnion hC_disj, hU_card] at hlt_card
  have hsum_ge : 3 * st.blossoms.length ≤ ∑ i : Fin st.blossoms.length, (C i).card := by
    have h3 : ∀ i : Fin st.blossoms.length, 3 ≤ (C i).card := fun i => by
      dsimp only [C]
      rw [List.toFinset_card_of_nodup (hB.2.2.2.1 i.val i.isLt).1]
      exact (hB.2.2.2.1 i.val i.isLt).2.1
    calc
      3 * st.blossoms.length = ∑ _i : Fin st.blossoms.length, 3 := by simp [mul_comm]
      _ ≤ ∑ i : Fin st.blossoms.length, (C i).card := Finset.sum_le_sum fun i _ => h3 i
  omega

/-! ### Factor-criticality, fullness, and unique base vertex of every active blossom -/

/-- Edges of `M` having both endpoints inside `S`. -/
@[expose] def edgesInside (M : List (ℕ × ℕ)) (S : List ℕ) : List (ℕ × ℕ) :=
  M.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)

theorem edgesInside_eq (M : List (ℕ × ℕ)) (S : List ℕ) :
    edgesInside M S = M.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S) := rfl

/-- **Fullness and unique base vertex**: under `IsMatchingList` and `BlossomInv`, every active
blossom `B` has `|M ∩ E(B)| = |B| / 2`, leaving a unique base vertex `b ∈ C_0` not matched by any
edge inside `B`. -/
theorem BlossomInv.blossom_full_and_base {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st) :
    ∀ idx (hidx : idx < st.blossoms.length),
      let B := st.blossoms[idx]
      (edgesInside st.matching B.members).length = B.members.length / 2 ∧
        ∃ b ∈ B.members,
          (∀ v ∈ B.members, v ≠ b →
            ∃ e ∈ edgesInside st.matching B.members, e.1 = v ∨ e.2 = v) ∧
          (∀ e ∈ edgesInside st.matching B.members, e.1 ≠ b ∧ e.2 ≠ b) ∧
          b ∈ membersOf N st.blossoms (B.cycle.getD 0 0) := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hidx
    set B := st.blossoms[idx] with hB_def
    have hcy := hB.2.2.2.1 idx hidx
    rw [← hB_def] at hcy
    have hBm := hB.2.2.1 B (hB_def ▸ List.getElem_mem hidx)
    set L := B.cycle.length with hL_def
    have hL_ge : 3 ≤ L := hcy.2.1
    have hL_odd : L % 2 = 1 := hcy.2.2.1
    have hchild_info : ∀ j < L,
        let S := membersOf N st.blossoms (B.cycle.getD j 0)
        (edgesInside st.matching S).length = S.length / 2 ∧
        ∃ b ∈ S,
          (∀ v ∈ S, v ≠ b → ∃ e ∈ edgesInside st.matching S, e.1 = v ∨ e.2 = v) ∧
          (∀ e ∈ edgesInside st.matching S, e.1 ≠ b ∧ e.2 ≠ b) := by
      intro j hj
      have hc_mem : B.cycle.getD j 0 ∈ B.cycle := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      rcases hcy.2.2.2.2.1 _ hc_mem with hlt | ⟨k, hki, hkb⟩
      · simp only [membersOf_eq, hlt, ↓reduceIte, List.length_singleton]
        have hnil : edgesInside st.matching [B.cycle.getD j 0] = [] := by
          rw [edgesInside, List.filter_eq_nil_iff]
          intro e he hboth
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_singleton] at hboth
          have := (hM.1 e he).1; omega
        rw [hnil]
        exact ⟨rfl, B.cycle.getD j 0, List.mem_singleton_self _,
          fun v hv hne => absurd (List.mem_singleton.mp hv) hne,
          fun _ he => by cases he⟩
      · rw [← hkb, hB.membersOf_blossom (List.getElem_mem (hki.trans hidx))]
        obtain ⟨hcard, b, hb, hcov, hunc, _⟩ := ih k hki (hki.trans hidx)
        exact ⟨hcard, b, hb, hcov, hunc⟩
    set k := L / 2
    let cycM : List (ℕ × ℕ) := (List.range k).map fun t =>
      let e := B.cycleEdges.getD (2 * t + 1) (0, 0)
      canonEdge e.1 e.2
    have hcycM_in : ∀ e ∈ cycM, e ∈ edgesInside st.matching B.members := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      rw [List.mem_range] at ht
      have hj : 2 * t + 1 < L := by omega
      have hje := hcy.2.2.2.2.2.2.2 (2 * t + 1) hj
      have hmemM : canonEdge (B.cycleEdges.getD (2 * t + 1) (0, 0)).1
          (B.cycleEdges.getD (2 * t + 1) (0, 0)).2 ∈ st.matching := hje.2.2.2 (by omega)
      have hc1 : B.cycle.getD (2 * t + 1) 0 ∈ B.cycle := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hc2 : B.cycle.getD ((2 * t + 1 + 1) % L) 0 ∈ B.cycle := by
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
      have he1 : (B.cycleEdges.getD (2 * t + 1) (0, 0)).1 ∈ B.members :=
        hB_def ▸ hB.mem_members_of_child hidx (hB_def ▸ hc1) hje.1
      have he2 : (B.cycleEdges.getD (2 * t + 1) (0, 0)).2 ∈ B.members :=
        hB_def ▸ hB.mem_members_of_child hidx (hB_def ▸ hc2) (hL_def ▸ hje.2.1)
      rw [edgesInside, List.mem_filter]
      refine ⟨hmemM, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (2 * t + 1) (0, 0)).1)
          (b := (B.cycleEdges.getD (2 * t + 1) (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨he1, he2⟩
      · rw [h1, h2]; exact ⟨he2, he1⟩
    obtain ⟨_, b₀, hb₀S, hb₀cov, _⟩ := hchild_info 0 (by omega)
    have hb₀B : b₀ ∈ B.members :=
      hB_def ▸ hB.mem_members_of_child hidx
        (hB_def ▸ by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _) hb₀S
    have hcov_all : ∀ v ∈ B.members, v ≠ b₀ →
        ∃ e ∈ edgesInside st.matching B.members, e.1 = v ∨ e.2 = v := by
      intro v hv hne
      obtain ⟨c, hc, hvc⟩ := (hcy.2.2.2.2.2.2.1 v).mp hv
      obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
      have hjL : j < L := hj
      have hcj' : B.cycle.getD j 0 = c := (List.getD_eq_getElem _ _ hj).trans hcj
      rw [← hcj'] at hvc
      obtain ⟨_, bj, _, hbjcov, hbjunc⟩ := hchild_info j hjL
      by_cases hvbj : v = bj
      · subst hvbj
        by_cases hj0 : j = 0
        · subst hj0
          exfalso; apply hne
          by_contra hne2
          obtain ⟨e, he, hv_e⟩ := hb₀cov v hvc hne2
          have := hbjunc e he
          rcases hv_e with rfl | rfl
          · exact this.1 rfl
          · exact this.2 rfl
        · have hcross : ∃ t < k,
              let e := canonEdge (B.cycleEdges.getD (2 * t + 1) (0, 0)).1
                (B.cycleEdges.getD (2 * t + 1) (0, 0)).2
              e ∈ edgesInside st.matching B.members ∧
              ((e.1 ∈ membersOf N st.blossoms (B.cycle.getD j 0) ∧
                e.2 ∉ membersOf N st.blossoms (B.cycle.getD j 0)) ∨
               (e.2 ∈ membersOf N st.blossoms (B.cycle.getD j 0) ∧
                e.1 ∉ membersOf N st.blossoms (B.cycle.getD j 0))) := by
            by_cases hodd : j % 2 = 1
            · refine ⟨j / 2, by omega, ?_, ?_⟩
              · exact hcycM_in _ (List.mem_map.mpr ⟨j / 2, List.mem_range.mpr (by omega), rfl⟩)
              · have h2t : 2 * (j / 2) + 1 = j := by omega
                have hje := hcy.2.2.2.2.2.2.2 j hjL
                have hmod : (j + 1) % L = j + 1 := Nat.mod_eq_of_lt (by omega)
                rw [h2t]
                have hdisj := hcy.2.2.2.2.2.1 (j + 1) (by omega) j hjL (by omega)
                have hnot2 : (B.cycleEdges.getD j (0, 0)).2 ∉
                    membersOf N st.blossoms (B.cycle.getD j 0) :=
                  hdisj _ (hmod ▸ hL_def ▸ hje.2.1)
                rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD j (0, 0)).1)
                    (b := (B.cycleEdges.getD j (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; rw [h1, h2]; exact ⟨hje.1, hnot2⟩
                · right; rw [h1, h2]; exact ⟨hje.1, hnot2⟩
            · refine ⟨j / 2 - 1, by omega, ?_, ?_⟩
              · exact hcycM_in _ (List.mem_map.mpr ⟨j / 2 - 1, List.mem_range.mpr (by omega), rfl⟩)
              · have h2t : 2 * (j / 2 - 1) + 1 = j - 1 := by omega
                have hj1 : j - 1 < L := by omega
                have hje := hcy.2.2.2.2.2.2.2 (j - 1) hj1
                have hmod : (j - 1 + 1) % L = j := by
                  rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hjL]
                rw [h2t]
                have hdisj := hcy.2.2.2.2.2.1 (j - 1) hj1 j hjL (by omega)
                have hnot1 : (B.cycleEdges.getD (j - 1) (0, 0)).1 ∉
                    membersOf N st.blossoms (B.cycle.getD j 0) := hdisj _ hje.1
                have he2_in : (B.cycleEdges.getD (j - 1) (0, 0)).2 ∈
                    membersOf N st.blossoms (B.cycle.getD j 0) := by
                  simpa [← hL_def, hmod] using hje.2.1
                rcases canonEdge_mem_endpoints (a := (B.cycleEdges.getD (j - 1) (0, 0)).1)
                    (b := (B.cycleEdges.getD (j - 1) (0, 0)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · right; rw [h1, h2]; exact ⟨he2_in, hnot1⟩
                · left; rw [h1, h2]; exact ⟨he2_in, hnot1⟩
          obtain ⟨t, _, heB, hside⟩ := hcross
          set e := canonEdge (B.cycleEdges.getD (2 * t + 1) (0, 0)).1
            (B.cycleEdges.getD (2 * t + 1) (0, 0)).2
          have heM : e ∈ st.matching := (List.mem_filter.mp heB).1
          have heq_w : ∀ w, (e.1 = w ∧ e.2 ∉ membersOf N st.blossoms (B.cycle.getD j 0) ∨
              e.2 = w ∧ e.1 ∉ membersOf N st.blossoms (B.cycle.getD j 0)) →
              w ∈ membersOf N st.blossoms (B.cycle.getD j 0) → w = v := by
            intro w hwside hwS
            by_contra hwnv
            obtain ⟨e', he'S, hwe'⟩ := hbjcov w hwS hwnv
            have he'M : e' ∈ st.matching := (List.mem_filter.mp he'S).1
            have he'ends := (List.mem_filter.mp he'S).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at he'ends
            have hwlt : w < N := by
              have h1 := (hM.1 e' he'M).1; have h2 := (hM.1 e' he'M).2
              rcases hwe' with rfl | rfl <;> omega
            have heq := hM.eq_of_inc hwlt heM he'M (hwside.imp And.left And.left) hwe'
            subst heq
            rcases hwside with ⟨_, hnot⟩ | ⟨_, hnot⟩
            · exact hnot he'ends.2
            · exact hnot he'ends.1
          rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨e, heB, Or.inl (heq_w e.1 (Or.inl ⟨rfl, h2⟩) h1)⟩
          · exact ⟨e, heB, Or.inr (heq_w e.2 (Or.inr ⟨rfl, h2⟩) h1)⟩
      · obtain ⟨e, heS, hve⟩ := hbjcov v hvc hvbj
        have heM := (List.mem_filter.mp heS).1
        have heends := (List.mem_filter.mp heS).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at heends
        refine ⟨e, ?_, hve⟩
        rw [edgesInside, List.mem_filter]
        refine ⟨heM, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hB_def ▸ hB.mem_members_of_child hidx (hB_def ▸ hcj' ▸ hc) heends.1,
          hB_def ▸ hB.mem_members_of_child hidx (hB_def ▸ hcj' ▸ hc) heends.2⟩
    set M_in := edgesInside st.matching B.members with hMin_def
    have hle : M_in.length ≤ B.members.length / 2 :=
      card_matching_inside_odd_le hM hBm.1 hBm.2.1 hBm.2.2.2
    have hsum_in : (B.members.map fun u =>
        (M_in.filter fun e => e.1 == u || e.2 == u).length).sum = 2 * M_in.length := by
      refine sum_incident_eq_two_mul hBm.1 fun e he => ?_
      obtain ⟨heM, heB⟩ := List.mem_filter.mp he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at heB
      exact ⟨(hM.1 e heM).1, heB.1, heB.2⟩
    have hdeg_ge : ∀ v ∈ B.members, v ≠ b₀ →
        1 ≤ (M_in.filter fun e => e.1 == v || e.2 == v).length := by
      intro v hv hne
      obtain ⟨e, he, hve⟩ := hcov_all v hv hne
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨he, by
        simp only [Bool.or_eq_true, beq_iff_eq]; exact hve⟩)
    have hsum_ge : B.members.length - 1 +
        (M_in.filter fun e => e.1 == b₀ || e.2 == b₀).length ≤
        (B.members.map fun u => (M_in.filter fun e => e.1 == u || e.2 == u).length).sum := by
      have haux : ∀ (l : List ℕ) (f : ℕ → ℕ), l.Nodup → b₀ ∈ l → (∀ v ∈ l, v ≠ b₀ → 1 ≤ f v) →
          l.length - 1 + f b₀ ≤ (l.map f).sum := by
        intro l f hnd hmem hge
        induction l with
        | nil => cases hmem
        | cons a t ih_l =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rcases List.mem_cons.mp hmem with rfl | ht
          · have h1 : ∀ v ∈ t, 1 ≤ f v := fun v hv =>
              hge v (List.mem_cons_of_mem _ hv) (fun h => hnd.1 (h ▸ hv))
            have hge_t : ∀ (u : List ℕ), (∀ v ∈ u, 1 ≤ f v) → u.length ≤ (u.map f).sum := by
              intro u; induction u with
              | nil => intro _; simp
              | cons x xs ixs =>
                intro hu; simp only [List.length_cons, List.map_cons, List.sum_cons]
                have := hu x List.mem_cons_self
                have := ixs fun y hy => hu y (List.mem_cons_of_mem _ hy)
                omega
            have := hge_t t h1; omega
          · have ha : 1 ≤ f a := hge a List.mem_cons_self (fun h => hnd.1 (h ▸ ht))
            have htl := ih_l hnd.2 ht (fun v hv => hge v (List.mem_cons_of_mem _ hv))
            have hpos : 1 ≤ t.length := List.length_pos_of_mem ht
            omega
      exact haux B.members _ hBm.1 hb₀B hdeg_ge
    have hodd := hBm.2.2.2
    have hM_in_len : M_in.length = B.members.length / 2 := by omega
    have hb₀_zero : (M_in.filter fun e => e.1 == b₀ || e.2 == b₀).length = 0 := by omega
    have hb₀_unc : ∀ e ∈ M_in, e.1 ≠ b₀ ∧ e.2 ≠ b₀ := by
      intro e he
      have hnil := List.length_eq_zero_iff.mp hb₀_zero
      have h := List.filter_eq_nil_iff.mp hnil e he
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
      exact h
    exact ⟨hM_in_len, b₀, hb₀B, hcov_all, hb₀_unc, hb₀S⟩

/-- Corollary: for every pseudonode `pid` (`< N` or active blossom), there is at most ONE edge of
`st.matching` crossing the boundary of `membersOf N st.blossoms pid`. -/
theorem BlossomInv.at_most_one_crossing_edge {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st) {pid : ℕ}
    (hpid : pid < N ∨ ∃ B ∈ st.blossoms, B.bid = pid)
    {e₁ e₂ : ℕ × ℕ} (he₁ : e₁ ∈ st.matching) (he₂ : e₂ ∈ st.matching)
    (hc₁ : (e₁.1 ∈ membersOf N st.blossoms pid ∧ e₁.2 ∉ membersOf N st.blossoms pid) ∨
           (e₁.2 ∈ membersOf N st.blossoms pid ∧ e₁.1 ∉ membersOf N st.blossoms pid))
    (hc₂ : (e₂.1 ∈ membersOf N st.blossoms pid ∧ e₂.2 ∉ membersOf N st.blossoms pid) ∨
           (e₂.2 ∈ membersOf N st.blossoms pid ∧ e₂.1 ∉ membersOf N st.blossoms pid)) :
    e₁ = e₂ := by
  have hbase : ∃ b ∈ membersOf N st.blossoms pid,
      ∀ v ∈ membersOf N st.blossoms pid, v ≠ b →
        ∃ e ∈ edgesInside st.matching (membersOf N st.blossoms pid), e.1 = v ∨ e.2 = v := by
    rcases hpid with hlt | ⟨B, hBm, rfl⟩
    · exact ⟨pid, by simp [membersOf_eq, hlt], fun v hv hne => by
        simp only [membersOf_eq, hlt, ↓reduceIte, List.mem_singleton] at hv; exact absurd hv hne⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
      obtain ⟨_, b, hb, hcov, _, _⟩ := hB.blossom_full_and_base hM idx hidx
      rw [hB.membersOf_blossom (List.getElem_mem hidx)]
      exact ⟨b, hb, hcov⟩
  obtain ⟨b, hbS, hcov⟩ := hbase
  have hmust_b : ∀ e ∈ st.matching,
      ((e.1 ∈ membersOf N st.blossoms pid ∧ e.2 ∉ membersOf N st.blossoms pid) ∨
       (e.2 ∈ membersOf N st.blossoms pid ∧ e.1 ∉ membersOf N st.blossoms pid)) →
      e.1 = b ∨ e.2 = b := by
    intro e he hcr
    have hstep : ∀ w, (e.1 = w ∧ e.2 ∉ membersOf N st.blossoms pid ∨
        e.2 = w ∧ e.1 ∉ membersOf N st.blossoms pid) →
        w ∈ membersOf N st.blossoms pid → w = b := by
      intro w hside hwS
      by_contra hne
      obtain ⟨e', he'S, hwe'⟩ := hcov w hwS hne
      have he'M := (List.mem_filter.mp he'S).1
      have he'ends := (List.mem_filter.mp he'S).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he'ends
      have hwlt : w < N := (hB.membersOf_nodup_and_lt hpid).2.1 w hwS
      have heq := hM.eq_of_inc hwlt he he'M (hside.imp And.left And.left) hwe'
      subst heq
      rcases hside with ⟨_, hnot⟩ | ⟨_, hnot⟩
      · exact hnot he'ends.2
      · exact hnot he'ends.1
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (hstep e.1 (Or.inl ⟨rfl, h2⟩) h1)
    · exact Or.inr (hstep e.2 (Or.inr ⟨rfl, h2⟩) h1)
  have hblt : b < N := (hB.membersOf_nodup_and_lt hpid).2.1 b hbS
  exact hM.eq_of_inc hblt he₁ he₂ (hmust_b e₁ he₁ hc₁) (hmust_b e₂ he₂ hc₂)

/-- Characterization of `surfaceMate?`: for any surface pseudonode `p`, `surfaceMate?` returns
`some (q, (a, b))` iff `canonEdge a b ∈ st.matching`, `surface a = p`, `surface b = q`, and
`p ≠ q`. -/
theorem BlossomInv.surfaceMate?_eq_some_iff {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st)
    {p : ℕ} (hp : ∃ v < N, surface st.blossoms v = p) (q a b : ℕ) :
    surfaceMate? st.blossoms st.matching p = some (q, (a, b)) ↔
      canonEdge a b ∈ st.matching ∧
      surface st.blossoms a = p ∧ surface st.blossoms b = q ∧ p ≠ q := by
  obtain ⟨v₀, hv₀, hp_eq⟩ := hp
  have hpid : p < N ∨ ∃ B ∈ st.blossoms, B.bid = p := hp_eq ▸ hB.surface_lt_or_mem hv₀
  have hsurf_iff : ∀ u < N, surface st.blossoms u = p ↔ u ∈ membersOf N st.blossoms p := by
    intro u hu
    constructor
    · intro hsu; exact hsu ▸ hB.mem_membersOf_surface hu
    · intro hum; rw [← hp_eq] at hum ⊢; exact hB.surface_eq_of_mem_surface hv₀ hum
  constructor
  · intro h
    simp_rw [surfaceMate?_eq] at h
    cases hf : st.matching.find? (fun e =>
        let s1 := surface st.blossoms e.1
        let s2 := surface st.blossoms e.2
        (s1 == p && s2 != p) || (s2 == p && s1 != p)) with
    | none => simp [hf] at h
    | some e =>
      rw [hf, Option.map_some, Option.some.injEq] at h
      have heM := List.mem_of_find?_eq_some hf
      have heP := List.find?_some hf
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at heP
      have he_lt := hM.1 e heM
      have hcan : canonEdge e.1 e.2 = e := canonEdge_eq_of_lt he_lt.1
      split_ifs at h with h1
      · have hs1 : surface st.blossoms e.1 = p := beq_iff_eq.mp h1
        have hs2 : surface st.blossoms e.2 ≠ p := by
          rcases heP with ⟨_, hne⟩ | ⟨_, hne⟩
          · exact hne
          · exact absurd hs1 hne
        obtain ⟨rfl, hpair⟩ : surface st.blossoms e.2 = q ∧ (e.1, e.2) = (a, b) := by
          simpa [Prod.mk.injEq] using h
        have ha : e.1 = a := congrArg Prod.fst hpair
        have hb : e.2 = b := congrArg Prod.snd hpair
        subst ha; subst hb
        exact ⟨hcan.symm ▸ heM, hs1, rfl, hs2.symm⟩
      · have hs1 : surface st.blossoms e.1 ≠ p := fun heq => h1 (beq_iff_eq.mpr heq)
        have hs2 : surface st.blossoms e.2 = p := by
          rcases heP with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact absurd h2 hs1
          · exact h2
        obtain ⟨rfl, hpair⟩ : surface st.blossoms e.1 = q ∧ (e.2, e.1) = (a, b) := by
          simpa [Prod.mk.injEq] using h
        have ha : e.2 = a := congrArg Prod.fst hpair
        have hb : e.1 = b := congrArg Prod.snd hpair
        subst ha; subst hb
        rw [canonEdge_comm, hcan]
        exact ⟨heM, hs2, rfl, hs1.symm⟩
  · rintro ⟨heM, hsa, hsb, hpq⟩
    have he_lt := hM.1 _ heM
    let pred : ℕ × ℕ → Bool := fun e =>
      let s1 := surface st.blossoms e.1
      let s2 := surface st.blossoms e.2
      (s1 == p && s2 != p) || (s2 == p && s1 != p)
    have hpred : pred (canonEdge a b) = true := by
      simp only [pred, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]; exact ⟨hsa, hsb ▸ hpq.symm⟩
      · right; rw [h1, h2]; exact ⟨hsa, hsb ▸ hpq.symm⟩
    have his : (st.matching.find? pred).isSome = true :=
      List.find?_isSome.mpr ⟨canonEdge a b, heM, hpred⟩
    obtain ⟨e', hf⟩ := Option.isSome_iff_exists.mp his
    have he'M := List.mem_of_find?_eq_some hf
    have he'P := List.find?_some hf
    simp only [pred, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he'P
    have he'_lt := hM.1 e' he'M
    have hcr1 : (e'.1 ∈ membersOf N st.blossoms p ∧ e'.2 ∉ membersOf N st.blossoms p) ∨
        (e'.2 ∈ membersOf N st.blossoms p ∧ e'.1 ∉ membersOf N st.blossoms p) := by
      rcases he'P with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hsurf_iff e'.1 (by omega)).mp h1,
          fun hm => h2 ((hsurf_iff e'.2 he'_lt.2).mpr hm)⟩
      · exact Or.inr ⟨(hsurf_iff e'.2 he'_lt.2).mp h1,
          fun hm => h2 ((hsurf_iff e'.1 (by omega)).mpr hm)⟩
    have hcr2 : ((canonEdge a b).1 ∈ membersOf N st.blossoms p ∧
          (canonEdge a b).2 ∉ membersOf N st.blossoms p) ∨
        ((canonEdge a b).2 ∈ membersOf N st.blossoms p ∧
          (canonEdge a b).1 ∉ membersOf N st.blossoms p) := by
      rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have ha_lt : a < N := by rw [← h1]; omega
        have hb_lt : b < N := by rw [← h2]; exact he_lt.2
        rw [h1, h2]
        exact ⟨(hsurf_iff a ha_lt).mp hsa,
          fun hm => hpq.symm (hsb.symm.trans ((hsurf_iff b hb_lt).mpr hm))⟩
      · right
        have ha_lt : a < N := by rw [← h2]; exact he_lt.2
        have hb_lt : b < N := by rw [← h1]; omega
        rw [h1, h2]
        exact ⟨(hsurf_iff a ha_lt).mp hsa,
          fun hm => hpq.symm (hsb.symm.trans ((hsurf_iff b hb_lt).mpr hm))⟩
    have heq : e' = canonEdge a b := hB.at_most_one_crossing_edge hM hpid he'M heM hcr1 hcr2
    subst heq
    simp_rw [surfaceMate?_eq]
    change (st.matching.find? pred).map _ = _
    rw [hf, Option.map_some, Option.some.injEq]
    rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp [hsa, hsb]
    · rw [h1, h2]; simp [hsb, hpq.symm]

/-- If `2 * st.matching.length ≠ N` (with `N` even), there exist at least two distinct exposed
surface pseudonodes. -/
theorem BlossomInv.exists_two_exposed_surface {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hNeven : N % 2 = 0) (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st)
    (hnotperf : 2 * st.matching.length ≠ N) :
    ∃ p₁ p₂, p₁ ≠ p₂ ∧
      (∃ v₁ < N, surface st.blossoms v₁ = p₁) ∧
      (∃ v₂ < N, surface st.blossoms v₂ = p₂) ∧
      (surfaceMate? st.blossoms st.matching p₁).isNone ∧
      (surfaceMate? st.blossoms st.matching p₂).isNone := by
  let unm := (List.range N).filter fun v => !isMatchedVertex st.matching v
  have hunm_card : unm.length + 2 * st.matching.length = N := by
    have hsum : ((List.range N).map fun v =>
        (st.matching.filter fun e => e.1 == v || e.2 == v).length).sum =
        2 * st.matching.length :=
      sum_incident_eq_two_mul List.nodup_range fun e he => by
        have h := hM.1 e he
        exact ⟨h.1, List.mem_range.mpr (by omega), List.mem_range.mpr h.2⟩
    have hmatch_eq : ((List.range N).map fun v =>
        (st.matching.filter fun e => e.1 == v || e.2 == v).length).sum =
        ((List.range N).filter fun v => isMatchedVertex st.matching v).length := by
      have haux : ∀ (l : List ℕ), (∀ v ∈ l, v < N) →
          (l.map fun v => (st.matching.filter fun e => e.1 == v || e.2 == v).length).sum =
            (l.filter fun v => isMatchedVertex st.matching v).length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have ha := hl a List.mem_cons_self
          have ht : ∀ v ∈ t, v < N := fun v hv => hl v (List.mem_cons_of_mem _ hv)
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih ht]
          have hle := hM.2 a ha
          cases hm : isMatchedVertex st.matching a
          · have h0 : (st.matching.filter fun e => e.1 == a || e.2 == a).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro e he hba
              have : isMatchedVertex st.matching a = true := List.any_eq_true.mpr ⟨e, he, hba⟩
              rw [hm] at this; exact Bool.noConfusion this
            simp [h0]
          · obtain ⟨e, he, hba⟩ := List.any_eq_true.mp hm
            have hpos : 0 < (st.matching.filter fun e => e.1 == a || e.2 == a).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨he, hba⟩)
            simp only [↓reduceIte, List.length_cons]; omega
      exact haux (List.range N) (fun _ h => List.mem_range.mp h)
    have hpart : unm.length +
        ((List.range N).filter fun v => isMatchedVertex st.matching v).length = N := by
      have haux : ∀ (l : List ℕ) (p : ℕ → Bool),
          (l.filter fun x => !p x).length + (l.filter p).length = l.length := by
        intro l p; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons, List.length_cons]
          cases p a <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
            Bool.false_eq_true, List.length_cons] <;> omega
      simpa [unm] using haux (List.range N) (isMatchedVertex st.matching)
    omega
  have hunm_ge2 : 2 ≤ unm.length := by omega
  have hnd_unm : unm.Nodup := List.nodup_range.filter _
  obtain ⟨v₁, v₂, hne_v, hv₁, hv₂⟩ : ∃ v₁ v₂, v₁ ≠ v₂ ∧ v₁ ∈ unm ∧ v₂ ∈ unm := by
    cases h : unm with
    | nil => rw [h] at hunm_ge2; simp at hunm_ge2
    | cons a t =>
      cases ht : t with
      | nil => rw [h, ht] at hunm_ge2; simp at hunm_ge2
      | cons b rest =>
        rw [h, ht, List.nodup_cons] at hnd_unm
        exact ⟨a, b, fun hab => hnd_unm.1 (hab ▸ List.mem_cons_self),
          List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have hv₁_lt : v₁ < N := List.mem_range.mp (List.mem_filter.mp hv₁).1
  have hv₂_lt : v₂ < N := List.mem_range.mp (List.mem_filter.mp hv₂).1
  have hmem_unm : ∀ {v}, v ∈ unm → ∀ e ∈ st.matching, e.1 ≠ v ∧ e.2 ≠ v := fun hv => by
    have h := (List.mem_filter.mp hv).2
    simpa only [Bool.not_eq_true', isMatchedVertex_eq, List.any_eq_false, Bool.or_eq_true,
      beq_iff_eq, not_or] using h
  have hv₁_unm := hmem_unm hv₁
  have hv₂_unm := hmem_unm hv₂
  have hunm_exp : ∀ v < N, (∀ e ∈ st.matching, e.1 ≠ v ∧ e.2 ≠ v) →
      (surfaceMate? st.blossoms st.matching (surface st.blossoms v)).isNone ∧
      (∀ w < N, w ≠ v → surface st.blossoms w = surface st.blossoms v →
        ∃ e ∈ st.matching, e.1 = w ∨ e.2 = w) := by
    intro v hv hunv
    have hbase : ∀ w ∈ membersOf N st.blossoms (surface st.blossoms v), w ≠ v →
        ∃ e ∈ edgesInside st.matching (membersOf N st.blossoms (surface st.blossoms v)),
          e.1 = w ∨ e.2 = w := by
      have hs := hB.surfaceBlossom?_spec v
      cases h : surfaceBlossom? st.blossoms v with
      | none =>
        rw [h] at hs; rw [hs.2, membersOf_lt hv]
        intro w hw hne; exact absurd (List.mem_singleton.mp hw) hne
      | some B =>
        rw [h] at hs; rw [hs.2.2.1, hB.membersOf_blossom hs.1]
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hs.1
        obtain ⟨_, b, _, hcov, _, _⟩ := hB.blossom_full_and_base hM idx hidx
        have hvb : v = b := by
          by_contra hne
          obtain ⟨e, he, hve⟩ := hcov v hs.2.1 hne
          have := hunv e (List.mem_filter.mp he).1
          rcases hve with rfl | rfl
          · exact this.1 rfl
          · exact this.2 rfl
        subst hvb; exact hcov
    refine ⟨?_, fun w hw hne hseq => ?_⟩
    · rw [Option.isNone_iff_eq_none]
      cases hm : surfaceMate? st.blossoms st.matching (surface st.blossoms v) with
      | none => rfl
      | some qa =>
        exfalso
        rcases qa with ⟨q, a, b⟩
        obtain ⟨heM, hsa, hsb, hpq⟩ :=
          (hB.surfaceMate?_eq_some_iff hM ⟨v, hv, rfl⟩ q a b).mp hm
        have he_lt := hM.1 _ heM
        have halt : a < N := by
          rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        have haS : a ∈ membersOf N st.blossoms (surface st.blossoms v) :=
          hsa ▸ hB.mem_membersOf_surface halt
        have hav : a ≠ v := by
          intro h; subst h
          have := hunv _ heM
          rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact this.1 h1
          · exact this.2 h2
        obtain ⟨e', he'S, hae'⟩ := hbase a haS hav
        have he'M := (List.mem_filter.mp he'S).1
        have he'ends := (List.mem_filter.mp he'S).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he'ends
        have heq := hM.eq_of_inc halt heM he'M
          ((canonEdge_mem_endpoints (a := a) (b := b)).imp And.left And.right) hae'
        have hb_in : b ∈ membersOf N st.blossoms (surface st.blossoms v) := by
          rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2, heq]; exact he'ends.2
          · rw [← h1, heq]; exact he'ends.1
        exact hpq.symm (hsb.symm.trans (hB.surface_eq_of_mem_surface hv hb_in))
    · have hwS : w ∈ membersOf N st.blossoms (surface st.blossoms v) :=
        hseq ▸ hB.mem_membersOf_surface hw
      obtain ⟨e, heS, hwe⟩ := hbase w hwS hne
      exact ⟨e, (List.mem_filter.mp heS).1, hwe⟩
  have h1 := hunm_exp v₁ hv₁_lt hv₁_unm
  have h2 := hunm_exp v₂ hv₂_lt hv₂_unm
  refine ⟨surface st.blossoms v₁, surface st.blossoms v₂, ?_, ⟨v₁, hv₁_lt, rfl⟩, ⟨v₂, hv₂_lt, rfl⟩,
    h1.1, h2.1⟩
  intro heq
  obtain ⟨e, heM, hv2e⟩ := h1.2 v₂ hv₂_lt hne_v.symm heq.symm
  have := hv₂_unm e heM
  rcases hv2e with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl

/-! ### `initTree` satisfies `TreeInv` -/

theorem surfaceIds_spec (N : ℕ) (blossoms : List Blossom) :
    (surfaceIds N blossoms).Nodup ∧
      ∀ p, p ∈ surfaceIds N blossoms ↔ ∃ v < N, surface blossoms v = p := by
  have hfold : ∀ (l acc : List ℕ), acc.Nodup →
      let res := l.foldl (fun a x => if decide (x ∈ a) then a else a ++ [x]) acc
      res.Nodup ∧ ∀ p, p ∈ res ↔ p ∈ acc ∨ p ∈ l := by
    intro l
    induction l with
    | nil => intro acc hnd; exact ⟨hnd, fun p => by simp⟩
    | cons x xs ih =>
      intro acc hnd
      simp only [List.foldl_cons]
      by_cases hx : x ∈ acc
      · simp only [hx, decide_true, ↓reduceIte]
        obtain ⟨hnd', hmem'⟩ := ih acc hnd
        refine ⟨hnd', fun p => ?_⟩
        rw [hmem']; simp only [List.mem_cons]
        exact ⟨fun h => h.imp id Or.inr, fun h => by rcases h with h | rfl | h <;> tauto⟩
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hnd2 : (acc ++ [x]).Nodup := by
          rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton x, fun a ha b hb heq => by
            rw [List.mem_singleton] at hb; subst hb; subst heq; exact hx ha⟩
        obtain ⟨hnd', hmem'⟩ := ih (acc ++ [x]) hnd2
        refine ⟨hnd', fun p => ?_⟩
        rw [hmem']; simp only [List.mem_append, List.mem_cons]
        tauto
  obtain ⟨hnd, hmem⟩ := hfold ((List.range N).map (surface blossoms)) [] List.nodup_nil
  refine ⟨hnd, fun p => ?_⟩
  simp_rw [surfaceIds_eq]
  rw [hmem]
  simp only [List.not_mem_nil, false_or, List.mem_map, List.mem_range]

theorem BlossomInv.initTree_treeInv {N : ℕ} {W : List ℤ} {st : EdmondsState} :
    TreeInv N W { st with tree := initTree N st.matching st.blossoms } := by
  obtain ⟨hnd_s, hmem_s⟩ := surfaceIds_spec N st.blossoms
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [initTree_eq]; rw [List.map_map]
    exact (show (TreeNode.pid ∘ fun p => (⟨p, false, none, (0, 0), p⟩ : TreeNode)) = id from rfl)
      ▸ List.map_id _ ▸ hnd_s.filter _
  · intro tn htn; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htn
    exact (hmem_s p).mp (List.mem_filter.mp hp).1
  · intro p hp
    simp only [initTree_eq, List.mem_map, List.mem_filter, Bool.not_eq_true']
    constructor
    · intro hnone
      refine ⟨⟨p, false, none, (0, 0), p⟩, ⟨p, ⟨(hmem_s p).mpr hp, ?_⟩, rfl⟩, rfl, rfl⟩
      cases h : surfaceMate? st.blossoms st.matching p <;> simp_all
    · rintro ⟨tn, ⟨p', ⟨_, hns⟩, rfl⟩, rfl, _⟩
      cases h : surfaceMate? st.blossoms st.matching p' <;> simp_all
  · intro tn htn _; obtain ⟨p, _, rfl⟩ := List.mem_map.mp htn; exact ⟨rfl, rfl⟩
  · intro tn htn par hpar; obtain ⟨p, _, rfl⟩ := List.mem_map.mp htn; cases hpar
  · intro tn htn hodd; obtain ⟨p, _, rfl⟩ := List.mem_map.mp htn; cases hodd
  · exact ⟨fun _ => 0, fun tn htn par hpar => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp htn; cases hpar⟩

/-! ### Alternating forest paths and LCA -/

theorem TreeInv.treeNode?_eq_some_of_mem {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) {tn : TreeNode} (htn : tn ∈ st.tree) :
    treeNode? st.tree tn.pid = some tn := by
  have hex : ∃ t ∈ st.tree, (t.pid == tn.pid) = true := ⟨tn, htn, beq_self_eq_true _⟩
  obtain ⟨t, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have htm := List.mem_of_find?_eq_some hf
  have hpeq := List.find?_some hf; rw [beq_iff_eq] at hpeq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htn
  have hij : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hT.1)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using hpeq))
  subst hij; exact hf

theorem TreeInv.eq_of_pid_eq {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) {t₁ t₂ : TreeNode} (h₁ : t₁ ∈ st.tree) (h₂ : t₂ ∈ st.tree)
    (hpid : t₁.pid = t₂.pid) : t₁ = t₂ := by
  have hf1 := hT.treeNode?_eq_some_of_mem h₁
  have hf2 := hT.treeNode?_eq_some_of_mem h₂
  rw [hpid] at hf1
  exact Option.some.inj (hf1.symm.trans hf2)

theorem TreeInv.tree_length_le {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) : st.tree.length ≤ N := by
  let f : TreeNode → ℕ := fun tn =>
    if h : ∃ v < N, surface st.blossoms v = tn.pid then h.choose else 0
  have hinj : ∀ a ∈ st.tree, ∀ b ∈ st.tree, f a = f b → a = b := by
    intro a ha b hb hfeq
    have hfa := hT.2.1 a ha
    have hfb := hT.2.1 b hb
    simp only [f, hfa, hfb, ↓reduceDIte] at hfeq
    have hpid : a.pid = b.pid :=
      hfa.choose_spec.2.symm.trans ((congrArg (surface st.blossoms) hfeq).trans hfb.choose_spec.2)
    have h1 := hT.treeNode?_eq_some_of_mem ha
    have h2 := hT.treeNode?_eq_some_of_mem hb
    rw [hpid] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hnd : st.tree.Nodup := List.Nodup.of_map TreeNode.pid hT.1
  have hsub : st.tree.toFinset.image f ⊆ Finset.range N := by
    intro v hv
    obtain ⟨tn, htn, rfl⟩ := Finset.mem_image.mp hv
    have hfa := hT.2.1 tn (List.mem_toFinset.mp htn)
    simp only [f, hfa, ↓reduceDIte]
    exact Finset.mem_range.mpr hfa.choose_spec.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, Finset.card_image_of_injOn (fun a ha b hb h =>
    hinj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) h),
    List.toFinset_card_of_nodup hnd] at hcard
  exact hcard

/-- Full specification of `pathFromRoot N st.tree p` for any node `tn ∈ st.tree` with `tn.pid = p`:
it starts at `tn.root`, ends at `p`, is duplicate-free, every node lies in `st.tree` with the same
`root`, consecutive elements follow `parent`, parities alternate starting from `false` (EVEN),
and its length is `≤ N`. -/
theorem TreeInv.pathFromRoot_spec {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) {tn : TreeNode} (htn : tn ∈ st.tree) :
    let path := pathFromRoot N st.tree tn.pid
    path ≠ [] ∧
    path.Nodup ∧
    path.length ≤ N ∧
    path.head? = some tn.root ∧
    path.getLast? = some tn.pid ∧
    (∀ x ∈ path, ∃ tx ∈ st.tree, tx.pid = x ∧ tx.root = tn.root) ∧
    (∀ i (hi : i < path.length),
      ∃ tx ∈ st.tree, tx.pid = path[i] ∧ tx.isOdd = (i % 2 == 1) ∧
        (i = 0 → tx.parent = none) ∧
        (∀ hpos : 0 < i, tx.parent = some (path[i - 1]'(by omega)))) := by
  obtain ⟨rank, hrank⟩ := hT.2.2.2.2.2.2
  have hchain : ∀ k,
      let acc := (pathStep st.tree)^[k] [tn.pid]
      acc ≠ [] ∧ acc.getLast? = some tn.pid ∧
      (∀ x ∈ acc, ∃ tx ∈ st.tree, tx.pid = x ∧ tx.root = tn.root) ∧
      (∀ i, i + 1 < acc.length →
        ∃ tx ∈ st.tree, tx.pid = acc.getD (i + 1) 0 ∧ tx.parent = some (acc.getD i 0)) ∧
      (acc.length ≤ k + 1) ∧
      (acc.length < k + 1 → ∃ tr ∈ st.tree, acc.head? = some tr.pid ∧ tr.parent = none) := by
    intro k
    induction k with
    | zero =>
      refine ⟨List.cons_ne_nil _ _, rfl, fun x hx => ?_, fun i hi => by simp at hi, le_rfl,
        fun h => by simp at h⟩
      rw [List.mem_singleton.mp hx]; exact ⟨tn, htn, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hne, hlast, hmem, hconsec, hlen, hstop⟩ := ih
      set acc := (pathStep st.tree)^[k] [tn.pid]
      dsimp only
      rw [Function.iterate_succ_apply']
      obtain ⟨hd, tl, hacc⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨thd, hthd_m, hthd_pid, hthd_root⟩ := hmem hd (hacc ▸ List.mem_cons_self)
      have hfind : treeNode? st.tree hd = some thd := hthd_pid ▸ hT.treeNode?_eq_some_of_mem hthd_m
      cases hpar : thd.parent with
      | none =>
        have hstep_eq : pathStep st.tree acc = acc := by simp [pathStep_eq, hacc, hfind, hpar]
        rw [hstep_eq]
        exact ⟨hne, hlast, hmem, hconsec, by omega, fun _ =>
          ⟨thd, hthd_m, by simp [hacc, hthd_pid], hpar⟩⟩
      | some par =>
        have hstep_eq : pathStep st.tree acc = par :: acc := by
          simp [pathStep_eq, hacc, hfind, hpar]
        rw [hstep_eq]
        obtain ⟨tpar, htpar_m, htpar_pid, _, htpar_root, _, _, _, _⟩ :=
          hT.2.2.2.2.1 thd hthd_m par hpar
        refine ⟨List.cons_ne_nil _ _, by simpa [List.getLast?_cons_of_ne_nil hne] using hlast,
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨tpar, htpar_m, htpar_pid, htpar_root.trans hthd_root⟩
            · exact hmem x hx',
          fun i hi => by
            cases i with
            | zero =>
              refine ⟨thd, hthd_m, ?_, by simpa using hpar⟩
              simp [hacc, hthd_pid]
            | succ i' => simpa using hconsec i' (by simpa using hi),
          by simp; omega, fun hlt => ?_⟩
        exfalso
        have hlt' : acc.length < k + 1 := by simp at hlt; omega
        obtain ⟨tr, htr_m, htr_head, htr_par⟩ := hstop hlt'
        have htr_pid : tr.pid = hd := by
          rw [hacc, List.head?_cons, Option.some.injEq] at htr_head; exact htr_head.symm
        have heq_t : tr = thd := hT.eq_of_pid_eq htr_m hthd_m (htr_pid.trans hthd_pid.symm)
        rw [heq_t, hpar] at htr_par; cases htr_par
  obtain ⟨hne, hlast, hmem, hconsec, hlen, hstop⟩ := hchain N
  set path := pathFromRoot N st.tree tn.pid with hpath_def
  have hpath_eq : (pathStep st.tree)^[N] [tn.pid] = path := rfl
  rw [hpath_eq] at hne hlast hmem hconsec hlen hstop
  have hrank_inc : ∀ i (hi : i + 1 < path.length),
      rank (path[i]'(by omega)) < rank path[i + 1] := by
    intro i hi
    obtain ⟨tx, htx_m, htx_pid, htx_par⟩ := hconsec i hi
    rw [List.getD_eq_getElem _ _ hi] at htx_pid
    rw [List.getD_eq_getElem _ _ (by omega)] at htx_par
    exact htx_pid ▸ hrank tx htx_m _ htx_par
  have hrank_lt : ∀ i j (hi : i < path.length) (hj : j < path.length), i < j →
      rank path[i] < rank path[j] := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j' ihj =>
      by_cases hij' : i = j'
      · subst hij'; exact hrank_inc i hj
      · exact (ihj (by omega) (by omega)).trans (hrank_inc j' hj)
  have hnd : path.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    by_contra hne_ij
    rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hgt
    · have := hrank_lt i j hi hj hlt; rw [heq] at this; exact lt_irrefl _ this
    · have := hrank_lt j i hj hi hgt; rw [heq] at this; exact lt_irrefl _ this
  have hlen_le : path.length ≤ N := by
    have hsub : path.toFinset ⊆ (st.tree.map TreeNode.pid).toFinset := by
      intro x hx
      obtain ⟨tx, htx_m, htx_pid, _⟩ := hmem x (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨tx, htx_m, htx_pid⟩)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hT.1, List.length_map] at hc
    exact hc.trans hT.tree_length_le
  obtain ⟨tr, htr_m, htr_head, htr_par⟩ := hstop (by omega)
  have htr_info := hT.2.2.2.1 tr htr_m htr_par
  have htr_pid : tr.pid = path[0]'(List.length_pos_of_ne_nil hne) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne),
      Option.some.injEq] at htr_head
    exact htr_head.symm
  obtain ⟨tr', htr'_m, htr'_pid, htr'_root⟩ := hmem (path[0]'(List.length_pos_of_ne_nil hne))
    (List.getElem_mem _)
  have htr_eq : tr = tr' := hT.eq_of_pid_eq htr_m htr'_m (htr_pid.trans htr'_pid.symm)
  have hhead : path.head? = some tn.root := by
    rw [htr_head, Option.some.injEq, htr_info.2.symm, htr_eq, htr'_root]
  have hall : ∀ i (hi : i < path.length),
      ∃ tx ∈ st.tree, tx.pid = path[i] ∧ tx.isOdd = (i % 2 == 1) ∧
        (i = 0 → tx.parent = none) ∧
        (∀ hpos : 0 < i, tx.parent = some (path[i - 1]'(by omega))) := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact ⟨tr, htr_m, htr_pid, by simpa using htr_info.1, fun _ => htr_par, fun h => by omega⟩
    | succ i' ihi =>
      intro hi
      obtain ⟨tprev, htprev_m, htprev_pid, htprev_odd, _, _⟩ := ihi (by omega)
      obtain ⟨tx, htx_m, htx_pid, htx_par⟩ := hconsec i' hi
      rw [List.getD_eq_getElem _ _ hi] at htx_pid
      rw [List.getD_eq_getElem _ _ (by omega)] at htx_par
      obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, _, _, _, _, _⟩ :=
        hT.2.2.2.2.1 tx htx_m (path[i']'(by omega)) htx_par
      have htpar_eq : tpar = tprev :=
        hT.eq_of_pid_eq htpar_m htprev_m (htpar_pid.trans htprev_pid.symm)
      subst htpar_eq
      have htx_odd : tx.isOdd = ((i' + 1) % 2 == 1) := by
        have hneg : (!tx.isOdd) = (i' % 2 == 1) := htpar_odd.symm.trans htprev_odd
        cases h : tx.isOdd <;> simp [h] at hneg ⊢ <;> omega
      exact ⟨tx, htx_m, htx_pid, htx_odd, fun h => by omega, fun _ => htx_par⟩
  exact ⟨hne, hnd, hlen_le, hhead, hlast, hmem, hall⟩

/-- Properties of `commonPrefixLen l₁ l₂` when `l₁` and `l₂` share their first element. -/
theorem commonPrefixLen_spec {l₁ l₂ : List ℕ}
    (h0₁ : 0 < l₁.length) (h0₂ : 0 < l₂.length) (hhead : l₁[0] = l₂[0]) :
    let cp := commonPrefixLen l₁ l₂
    1 ≤ cp ∧ cp ≤ l₁.length ∧ cp ≤ l₂.length ∧
    (∀ j < cp, l₁.getD j 0 = l₂.getD j 0) ∧
    (cp < l₁.length → cp < l₂.length → l₁[cp]! ≠ l₂[cp]!) := by
  let P : ℕ → Bool := fun i =>
    decide (i < l₂.length) && (List.range (i + 1)).all fun j => l₁.getD j 0 == l₂.getD j 0
  have hP_down : ∀ i₁ i₂, i₁ ≤ i₂ → P i₂ = true → P i₁ = true := by
    intro i₁ i₂ hle h2
    simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at h2 ⊢
    exact ⟨by omega, fun j hj => h2.2 j (by omega)⟩
  have hfilt_eq : ∀ (m : ℕ) (Q : ℕ → Bool), (∀ a b, a ≤ b → Q b = true → Q a = true) →
      (List.range m).filter Q = List.range ((List.range m).filter Q).length := by
    intro m Q hQ
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      cases hm' : Q m'
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact ih
      · have hfull : (List.range m').filter Q = List.range m' :=
          List.filter_eq_self.mpr fun i hi => hQ i m' (le_of_lt (List.mem_range.mp hi)) hm'
        rw [hfull]; simp [List.range_succ]
  have hEq := hfilt_eq l₁.length P hP_down
  let cp := commonPrefixLen l₁ l₂
  have hcp_mem : ∀ j, j < cp ↔ j < l₁.length ∧ P j = true := by
    intro j
    have : j ∈ (List.range l₁.length).filter P ↔ j ∈ List.range cp := by
      change j ∈ (List.range l₁.length).filter P ↔
        j ∈ List.range ((List.range l₁.length).filter P).length
      rw [← hEq]
    simpa [List.mem_filter, List.mem_range] using this.symm
  have hP0 : P 0 = true := by
    simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq]
    refine ⟨h0₂, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [List.getD_eq_getElem _ _ h0₁, List.getD_eq_getElem _ _ h0₂, hhead]
  have h1 : 1 ≤ cp := by have := (hcp_mem 0).mpr ⟨h0₁, hP0⟩; omega
  have hle1 : cp ≤ l₁.length := by
    change ((List.range l₁.length).filter P).length ≤ l₁.length
    exact (List.length_filter_le _ _).trans (by simp)
  have hle2 : cp ≤ l₂.length := by
    have hlt := (hcp_mem (cp - 1)).mp (by omega)
    simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hlt; omega
  refine ⟨h1, hle1, hle2, fun j hj => ?_, fun h1lt h2lt heq => ?_⟩
  · have hPj := ((hcp_mem j).mp hj).2
    simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hPj
    exact hPj.2 j (Nat.lt_succ_self j)
  · have hPcp : P cp = true := by
      simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        beq_iff_eq]
      refine ⟨h2lt, fun j hj => ?_⟩
      by_cases hjlt : j < cp
      · have hPj := ((hcp_mem j).mp hjlt).2
        simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
          beq_iff_eq] at hPj
        exact hPj.2 j (Nat.lt_succ_self j)
      · have hjeq : j = cp := by omega
        subst hjeq
        rw [List.getD_eq_getElem _ _ h1lt, List.getD_eq_getElem _ _ h2lt]
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1lt,
          List.getElem?_eq_getElem h2lt] using heq
    have := (hcp_mem cp).mpr ⟨h1lt, hPcp⟩; omega

/-- **LCA Parity Theorem**: if `tp, tq ∈ st.tree` are two distinct EVEN nodes with the same root,
then `cp = commonPrefixLen (pathFromRoot N st.tree tp.pid) (pathFromRoot N st.tree tq.pid)` is
**ODD** (so `cp - 1` is EVEN, meaning the LCA is an EVEN node and both arms have odd length). -/
theorem TreeInv.lca_isEven {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hM : IsMatchingList N st.matching) (hB : BlossomInv N W st) (hT : TreeInv N W st)
    {tp tq : TreeNode} (htp : tp ∈ st.tree) (htq : tq ∈ st.tree)
    (hp_even : tp.isOdd = false) (hq_even : tq.isOdd = false)
    (hroot : tp.root = tq.root) :
    let pathP := pathFromRoot N st.tree tp.pid
    let pathQ := pathFromRoot N st.tree tq.pid
    let cp := commonPrefixLen pathP pathQ
    cp % 2 = 1 ∧ pathP.length % 2 = 1 ∧ pathQ.length % 2 = 1 := by
  dsimp only
  have hP := hT.pathFromRoot_spec htp; dsimp only at hP
  have hQ := hT.pathFromRoot_spec htq; dsimp only at hQ
  have hP_pos : 0 < (pathFromRoot N st.tree tp.pid).length := List.length_pos_of_ne_nil hP.1
  have hQ_pos : 0 < (pathFromRoot N st.tree tq.pid).length := List.length_pos_of_ne_nil hQ.1
  have hhead : (pathFromRoot N st.tree tp.pid)[0] = (pathFromRoot N st.tree tq.pid)[0] := by
    have h1 : (pathFromRoot N st.tree tp.pid).head? =
        some (pathFromRoot N st.tree tp.pid)[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hP_pos]
    have h2 : (pathFromRoot N st.tree tq.pid).head? =
        some (pathFromRoot N st.tree tq.pid)[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hQ_pos]
    exact Option.some.inj (h1.symm.trans (hP.2.2.2.1.trans (hroot ▸ hQ.2.2.2.1.symm) |>.trans h2))
  have hlen_odd : ∀ {t : TreeNode}, t ∈ st.tree → t.isOdd = false →
      (pathFromRoot N st.tree t.pid).length % 2 = 1 := by
    intro t ht hev
    have hS := hT.pathFromRoot_spec ht; dsimp only at hS
    have hpos := List.length_pos_of_ne_nil hS.1
    obtain ⟨tx, htx_m, htx_pid, htx_odd, _, _⟩ :=
      hS.2.2.2.2.2.2 ((pathFromRoot N st.tree t.pid).length - 1) (by omega)
    have hlast : (pathFromRoot N st.tree t.pid)[(pathFromRoot N st.tree t.pid).length - 1] =
        t.pid := by
      have := hS.2.2.2.2.1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      exact this
    have htx_eq : tx = t := hT.eq_of_pid_eq htx_m ht (htx_pid.trans hlast)
    rw [htx_eq, hev] at htx_odd
    have : (((pathFromRoot N st.tree t.pid).length - 1) % 2 == 1) = false := htx_odd.symm
    simp only [beq_eq_false_iff_ne] at this; omega
  have hP_odd := hlen_odd htp hp_even
  have hQ_odd := hlen_odd htq hq_even
  obtain ⟨hcp1, hcpP, hcpQ, hcp_eq, hcp_ne⟩ := commonPrefixLen_spec hP_pos hQ_pos hhead
  refine ⟨?_, hP_odd, hQ_odd⟩
  by_contra hnotodd
  have hcpeven : commonPrefixLen (pathFromRoot N st.tree tp.pid)
      (pathFromRoot N st.tree tq.pid) % 2 = 0 := by omega
  have hltP : commonPrefixLen (pathFromRoot N st.tree tp.pid) (pathFromRoot N st.tree tq.pid) <
      (pathFromRoot N st.tree tp.pid).length := by omega
  have hltQ : commonPrefixLen (pathFromRoot N st.tree tp.pid) (pathFromRoot N st.tree tq.pid) <
      (pathFromRoot N st.tree tq.pid).length := by omega
  have hne_c : (pathFromRoot N st.tree tp.pid)[commonPrefixLen (pathFromRoot N st.tree tp.pid)
      (pathFromRoot N st.tree tq.pid)] ≠
      (pathFromRoot N st.tree tq.pid)[commonPrefixLen (pathFromRoot N st.tree tp.pid)
      (pathFromRoot N st.tree tq.pid)] := by
    have := hcp_ne hltP hltQ
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hltP,
      List.getElem?_eq_getElem hltQ] using this
  obtain ⟨tc1, htc1_m, htc1_pid, htc1_odd, _, htc1_par⟩ := hP.2.2.2.2.2.2 _ hltP
  obtain ⟨tc2, htc2_m, htc2_pid, htc2_odd, _, htc2_par⟩ := hQ.2.2.2.2.2.2 _ hltQ
  have hlca_eq : (pathFromRoot N st.tree tp.pid)[commonPrefixLen (pathFromRoot N st.tree tp.pid)
      (pathFromRoot N st.tree tq.pid) - 1]'(by omega) =
      (pathFromRoot N st.tree tq.pid)[commonPrefixLen (pathFromRoot N st.tree tp.pid)
      (pathFromRoot N st.tree tq.pid) - 1]'(by omega) := by
    have := hcp_eq (commonPrefixLen (pathFromRoot N st.tree tp.pid)
      (pathFromRoot N st.tree tq.pid) - 1) (by omega)
    rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
  have hpar1 := htc1_par (by omega)
  have hpar2 : tc2.parent = some ((pathFromRoot N st.tree tp.pid)[commonPrefixLen
      (pathFromRoot N st.tree tp.pid) (pathFromRoot N st.tree tq.pid) - 1]'(by omega)) :=
    hlca_eq ▸ htc2_par (by omega)
  obtain ⟨tlca1, htlca1_m, htlca1_pid, _, _, he1_c, he1_lca, _, he1_M⟩ :=
    hT.2.2.2.2.1 tc1 htc1_m _ hpar1
  obtain ⟨_, _, _, _, _, he2_c, he2_lca, _, he2_M⟩ := hT.2.2.2.2.1 tc2 htc2_m _ hpar2
  have he1M' := he1_M (by rw [htc1_odd]; simp [hcpeven])
  have he2M' := he2_M (by rw [htc2_odd]; simp [hcpeven])
  obtain ⟨v0, hv0, hlca_s⟩ := htlca1_pid ▸ hT.2.1 tlca1 htlca1_m
  have hsurf_of : ∀ {t : TreeNode} {x : ℕ}, t ∈ st.tree → x ∈ membersOf N st.blossoms t.pid →
      surface st.blossoms x = t.pid := fun ht hx => by
    obtain ⟨v, hv, h⟩ := hT.2.1 _ ht
    rw [← h] at hx ⊢; exact hB.surface_eq_of_mem_surface hv hx
  have hne_lca1 : tc1.pid ≠ (pathFromRoot N st.tree tp.pid)[commonPrefixLen
      (pathFromRoot N st.tree tp.pid) (pathFromRoot N st.tree tq.pid) - 1]'(by omega) := by
    rw [htc1_pid]; intro h
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP.2.1)
      (a₁ := ⟨_, hltP⟩) (a₂ := ⟨_, by omega⟩) h)
    dsimp only at hfin; omega
  have hne_lca2 : tc2.pid ≠ (pathFromRoot N st.tree tp.pid)[commonPrefixLen
      (pathFromRoot N st.tree tp.pid) (pathFromRoot N st.tree tq.pid) - 1]'(by omega) := by
    rw [htc2_pid, hlca_eq]; intro h
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQ.2.1)
      (a₁ := ⟨_, hltQ⟩) (a₂ := ⟨_, by omega⟩) h)
    dsimp only at hfin; omega
  have hm1 := (hB.surfaceMate?_eq_some_iff hM ⟨v0, hv0, hlca_s⟩ tc1.pid tc1.parentEdge.2
    tc1.parentEdge.1).mpr ⟨canonEdge_comm tc1.parentEdge.2 tc1.parentEdge.1 ▸ he1M',
      htlca1_pid ▸ hsurf_of htlca1_m (htlca1_pid.symm ▸ he1_lca),
      hsurf_of htc1_m he1_c, hne_lca1.symm⟩
  have hm2 := (hB.surfaceMate?_eq_some_iff hM ⟨v0, hv0, hlca_s⟩ tc2.pid tc2.parentEdge.2
    tc2.parentEdge.1).mpr ⟨canonEdge_comm tc2.parentEdge.2 tc2.parentEdge.1 ▸ he2M',
      htlca1_pid ▸ hsurf_of htlca1_m (htlca1_pid.symm ▸ he2_lca),
      hsurf_of htc2_m he2_c, hne_lca2.symm⟩
  exact hne_c (htc1_pid.symm.trans ((congrArg Prod.fst (Option.some.inj (hm1.symm.trans hm2))).trans
    htc2_pid))

end PaperLib.Complexity.Edmonds
