module

public import PaperLib.Computability.Complexity.EdmondsMatching.Hierarchy
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set
import Mathlib.Tactic.Tauto

/-!
# Edmonds' Maximum Weight Matching Algorithm: Blossom Expansion (Case 1)

This module proves invariant preservation and strict phase-potential progress for `expandStep`
(Case 1 of Edmonds' primal-dual blossom algorithm: expanding a zero-dual ODD surface blossom
`B` and replacing it in the alternating forest by the even-length alternating chain from its
entry child `C_j` to its base child `C_0`).

## Main results

* `PaperLib.Complexity.Edmonds.expandStep_blossomInv`: `expandStep` preserves `BlossomInv`.
* `PaperLib.Complexity.Edmonds.expandStep_inv`: `expandStep` preserves `EdmondsInv` (advancing
  the iteration counter from `k` to `k + 1`), preserves `st.matching`, and strictly increases
  `phasePotential`.
-/

public section

namespace PaperLib.Complexity.Edmonds

/-! ### Helper lemmas for removing a zero-dual surface blossom -/

theorem blossomDualSum_filter_zero {blossoms : List Blossom} {bid : ℕ}
    (hz : ∀ B ∈ blossoms, B.bid = bid → B.z = 0) (u v : ℕ) :
    blossomDualSum (blossoms.filter fun B => B.bid != bid) u v =
      blossomDualSum blossoms u v := by
  induction blossoms with
  | nil => rfl
  | cons B Bs ih =>
    have ih' := ih fun B' hB' => hz B' (List.mem_cons_of_mem _ hB')
    simp_rw [blossomDualSum_eq] at ih' ⊢
    simp only [List.filter_cons]
    by_cases hbid : B.bid = bid
    · have hbn : (B.bid != bid) = false := by simp [hbid]
      have hBz : B.z = 0 := hz B List.mem_cons_self hbid
      simp only [hbn, Bool.false_eq_true, ↓reduceIte]
      cases h : decide (u ∈ B.members) && decide (v ∈ B.members)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
      · simp only [↓reduceIte, List.map_cons, List.sum_cons, hBz, zero_add]; exact ih'
    · have hbn : (B.bid != bid) = true := by simp [hbid]
      simp only [hbn, ↓reduceIte, List.filter_cons]
      cases h : decide (u ∈ B.members) && decide (v ∈ B.members)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
      · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih']

theorem find?_filter_ne {α : Type*} (l : List α) (f : α → ℕ) (a b : ℕ) (hne : a ≠ b) :
    (l.filter fun x => f x != b).find? (fun x => f x == a) = l.find? (fun x => f x == a) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hxb : f x = b
    · have h1 : (f x != b) = false := by simp [hxb]
      have h2 : (f x == a) = false := by simp [hxb, hne.symm]
      simp [h1, h2, ih]
    · have h1 : (f x != b) = true := by simp [hxb]
      simp only [h1, ↓reduceIte, List.find?_cons]
      cases f x == a <;> simp [ih]

theorem membersOf_filter_ne (N : ℕ) (blossoms : List Blossom) {bid c : ℕ} (hne : c ≠ bid) :
    membersOf N (blossoms.filter fun B => B.bid != bid) c = membersOf N blossoms c := by
  simp_rw [membersOf_eq]
  split_ifs
  · rfl
  · rw [find?_filter_ne blossoms Blossom.bid c bid hne]

theorem find?_filter_of_false {α : Type*} (l : List α) (q p : α → Bool)
    (h : ∀ x ∈ l, q x = false → p x = false) :
    (l.filter q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons]
    cases hqx : q x
    · have hpx : p x = false := h x List.mem_cons_self hqx
      simp [hpx, ih']
    · simp only [↓reduceIte, List.find?_cons]
      cases p x <;> simp [ih']

private theorem list_split_two {α : Type*} (l : List α) {m k : ℕ}
    (hmk : m < k) (hk : k < l.length) :
    ∃ lA lB lC, l = lA ++ l[m] :: lB ++ l[k] :: lC := by
  have h1 : l = l.take m ++ l[m] :: l.drop (m + 1) := by
    rw [List.getElem_cons_drop (h := hmk.trans hk), List.take_append_drop]
  have hkm : k - (m + 1) < (l.drop (m + 1)).length := by simp; omega
  have h2 : l.drop (m + 1) = (l.drop (m + 1)).take (k - (m + 1)) ++
      (l.drop (m + 1))[k - (m + 1)] :: (l.drop (m + 1)).drop (k - (m + 1) + 1) := by
    rw [List.getElem_cons_drop (h := hkm), List.take_append_drop]
  have hget : (l.drop (m + 1))[k - (m + 1)] = l[k] := by
    simp only [List.getElem_drop]; congr 1; omega
  rw [hget] at h2
  refine ⟨l.take m, (l.drop (m + 1)).take (k - (m + 1)),
    (l.drop (m + 1)).drop (k - (m + 1) + 1), ?_⟩
  conv_lhs => rw [h1, h2]
  simp [List.append_assoc]

/-- Removing a surface blossom `B` from `st.blossoms` leaves `surface` unchanged outside
`B.members`, and inside `B.members` exposes each child pseudonode `c ∈ B.cycle`. -/
theorem BlossomInv.surface_filter_surfaceBlossom {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {idxB : ℕ} (hidxB : idxB < st.blossoms.length)
    (hsurfB : ∀ B' ∈ st.blossoms, st.blossoms[idxB].bid ∉ B'.cycle) :
    let B := st.blossoms[idxB]
    let newB := st.blossoms.filter fun B' => B'.bid != B.bid
    (∀ v < N, v ∉ B.members → surface newB v = surface st.blossoms v) ∧
    (∀ j < B.cycle.length, ∀ v ∈ membersOf N st.blossoms (B.cycle.getD j 0),
      surface newB v = B.cycle.getD j 0) := by
  dsimp only
  set B := st.blossoms[idxB] with hB_def
  let newB := st.blossoms.filter fun B' => B'.bid != B.bid
  have hrev : newB.reverse = st.blossoms.reverse.filter fun B' => B'.bid != B.bid := by
    simp [newB, List.filter_reverse]
  have hcy := hB.2.2.2.1 idxB hidxB
  rw [← hB_def] at hcy
  constructor
  · intro v _ hvnot
    change surface newB v = surface st.blossoms v
    simp_rw [surface_eq, surfaceBlossom?_eq]
    rw [hrev, find?_filter_of_false]
    intro B' hB'm hq
    have hB's : B' ∈ st.blossoms := List.mem_reverse.mp hB'm
    have hbid : B'.bid = B.bid := by simpa using hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB's
    have hki : k = idxB := hB.idx_eq_of_bid_eq hk hidxB (hB_def ▸ hbid)
    subst hki
    simp [← hB_def, hvnot]
  · intro j hj v hv
    change surface newB v = B.cycle.getD j 0
    have hc_mem : B.cycle.getD j 0 ∈ B.cycle := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hvB : v ∈ B.members := hB_def ▸ hB.mem_members_of_child hidxB (hB_def ▸ hc_mem) hv
    have hvlt : v < N := (hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)).2.1 v hvB
    rcases hcy.2.2.2.2.1 _ hc_mem with hlt | ⟨k, hki, hkb⟩
    · have hveq : v = B.cycle.getD j 0 := by
        simp only [membersOf_eq, hlt, ↓reduceIte, List.mem_singleton] at hv; exact hv
      have hnone : surfaceBlossom? newB v = none := by
        simp_rw [surfaceBlossom?_eq]
        rw [List.find?_eq_none]
        intro B' hB'm
        have hB'f := List.mem_filter.mp (List.mem_reverse.mp hB'm)
        have hne_bid : B'.bid ≠ B.bid := by simpa using hB'f.2
        simp only [decide_eq_true_eq]
        intro hvB'
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hB'f.1
        have hdm := (hB.mem_members_iff_isDesc hvlt m hm).mp hvB'
        cases hdm with
        | self _ => have := (hB.1 _ (List.getElem_mem hm)).1; omega
        | @step _ mid _ hmid _ hcm hup =>
          have hmid_eq : mid = idxB := by
            by_contra hne
            exact hB.2.2.2.2 mid hmid idxB hidxB hne v hcm (hB_def ▸ hveq ▸ hc_mem)
          subst hmid_eq
          have hle := hup.le_of_bid hB hidxB
          rcases eq_or_lt_of_le hle with rfl | hlt_m
          · exact hne_bid (congrArg Blossom.bid hB_def)
          · rcases hup.eq_or_mem_cycle with ⟨_, hbid_eq⟩ | ⟨mid2, hmid2, hcm2⟩
            · have := hB.idx_eq_of_bid_eq hidxB hm hbid_eq; omega
            · exact hsurfB _ (List.getElem_mem hmid2) hcm2
      simp_rw [surface_eq]; rw [hnone]; exact hveq
    · set Bk := st.blossoms[k]'(hki.trans hidxB) with hBk_def
      have hvBk : v ∈ Bk.members := by
        rw [← hkb, hB.membersOf_blossom (List.getElem_mem (hki.trans hidxB))] at hv; exact hv
      have hBk_ne : Bk.bid ≠ B.bid := by
        intro h
        have := hB.idx_eq_of_bid_eq (hki.trans hidxB) hidxB (hB_def ▸ hBk_def ▸ h)
        omega
      have hBk_in : Bk ∈ newB := List.mem_filter.mpr
        ⟨List.getElem_mem (hki.trans hidxB), by simp [hBk_ne]⟩
      have hmax : ∀ m (hm : m < st.blossoms.length),
          st.blossoms[m].bid ≠ B.bid → v ∈ st.blossoms[m].members → m ≤ k := by
        intro m hm hne_m hvm
        by_contra hgt
        have hdm := (hB.mem_members_iff_isDesc hvlt m hm).mp hvm
        have hdk := (hB.mem_members_iff_isDesc hvlt k (hki.trans hidxB)).mp hvBk
        have hcomp := IsDesc.comparable hB (hki.trans hidxB) hdk hdm (by omega)
        rcases hcomp.eq_or_mem_cycle with ⟨_, hbid_eq⟩ | ⟨mid, hmid, hcm⟩
        · have := hB.idx_eq_of_bid_eq (hki.trans hidxB) hm hbid_eq; omega
        · have hmid_eq : mid = idxB := by
            by_contra hne
            exact hB.2.2.2.2 mid hmid idxB hidxB hne Bk.bid hcm (hB_def ▸ hkb ▸ hc_mem)
          subst mid
          have hdesc_B : IsDesc st.blossoms B.bid m := by
            have h1 := (hB.mem_members_iff_isDesc hvlt idxB hidxB).mp hvB
            have hle_im : idxB ≤ m := by
              generalize hx : Bk.bid = x at hcomp
              cases hcomp with
              | self _ =>
                have := hB.idx_eq_of_bid_eq (hki.trans hidxB) hm (hBk_def ▸ hx)
                omega
              | @step _ mid' _ hmid' _ hcm' hup' =>
                have hmeq : mid' = idxB := by
                  by_contra hne
                  exact hB.2.2.2.2 mid' hmid' idxB hidxB hne x hcm' (hx ▸ hB_def ▸ hkb ▸ hc_mem)
                subst mid'
                exact hup'.le_of_bid hB hidxB
            exact hB_def ▸ IsDesc.comparable hB hidxB h1 hdm hle_im
          have hle := hdesc_B.le_of_bid hB hidxB
          rcases eq_or_lt_of_le hle with rfl | _
          · exact hne_m (congrArg Blossom.bid hB_def)
          · rcases hdesc_B.eq_or_mem_cycle with ⟨_, hbid_eq⟩ | ⟨mid2, hmid2, hcm2⟩
            · have := hB.idx_eq_of_bid_eq hidxB hm (hB_def ▸ hbid_eq); omega
            · exact hsurfB _ (List.getElem_mem hmid2) (hB_def ▸ hcm2)
      have hfind : surfaceBlossom? newB v = some Bk := by
        simp_rw [surfaceBlossom?_eq]
        have hex : ∃ B' ∈ newB.reverse, decide (v ∈ B'.members) = true :=
          ⟨Bk, List.mem_reverse.mpr hBk_in, decide_eq_true hvBk⟩
        obtain ⟨B0, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
        have hB0_rev := List.mem_of_find?_eq_some hf
        have hB0_f := List.mem_filter.mp (List.mem_reverse.mp hB0_rev)
        have hpB0 := List.find?_some hf
        have hvB0 : v ∈ B0.members := decide_eq_true_eq.mp hpB0
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hB0_f.1
        have hm_le : m ≤ k := hmax m hm (by simpa using hB0_f.2) hvB0
        have hk_le : k ≤ m := by
          obtain ⟨_, l₁, l₂, hrev_eq, hnone⟩ := List.find?_eq_some_iff_append.mp hf
          by_contra hlt_mk
          obtain ⟨lA, lB, lC, hsplit⟩ :=
            list_split_two st.blossoms (m := m) (k := k) (by omega) (hki.trans hidxB)
          have hnew_eq : newB = lA.filter (fun B' => B'.bid != B.bid) ++
              st.blossoms[m] :: lB.filter (fun B' => B'.bid != B.bid) ++
              Bk :: lC.filter (fun B' => B'.bid != B.bid) := by
            change st.blossoms.filter (fun B' => B'.bid != B.bid) = _
            conv_lhs => rw [hsplit]
            simp [List.filter_append, hB0_f.2, ← hBk_def, hBk_ne, List.append_assoc]
          have hrev2 : newB.reverse =
              ((lC.filter fun B' => B'.bid != B.bid).reverse ++
                Bk :: (lB.filter fun B' => B'.bid != B.bid).reverse) ++
              st.blossoms[m] :: (lA.filter fun B' => B'.bid != B.bid).reverse := by
            rw [hnew_eq]; simp [List.reverse_append, List.append_assoc]
          have hnd_new : newB.reverse.Nodup :=
            List.nodup_reverse.mpr ((List.Nodup.of_map Blossom.bid hB.2.1).filter _)
          set pref := (lC.filter fun B' => B'.bid != B.bid).reverse ++
            Bk :: (lB.filter fun B' => B'.bid != B.bid).reverse
          have hlen_eq : l₁.length = pref.length := by
            have hpos1 : l₁.length < newB.reverse.length := by rw [hrev_eq]; simp
            have hpos2 : pref.length < newB.reverse.length := by rw [hrev2]; simp
            have hg1 : newB.reverse[l₁.length]'hpos1 = st.blossoms[m] := by simp [hrev_eq]
            have hg2 : newB.reverse[pref.length]'hpos2 = st.blossoms[m] := by simp [hrev2]
            exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_new)
              (a₁ := ⟨l₁.length, hpos1⟩) (a₂ := ⟨pref.length, hpos2⟩) (hg1.trans hg2.symm))
          have hpref : l₁ = pref := (List.append_inj (hrev_eq.symm.trans hrev2) hlen_eq).1
          have hBk_in_l1 : Bk ∈ l₁ := by rw [hpref]; simp [pref]
          have := hnone Bk hBk_in_l1
          simp [hvBk] at this
        have hmk_eq : m = k := by omega
        subst hmk_eq
        exact hf
      simp_rw [surface_eq]; rw [hfind]; exact hBk_def ▸ hkb

/-! ### `expandStep` preserves `BlossomInv` -/

private theorem expandStep_slack_eq {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {idxB : ℕ} (hidxB : idxB < st.blossoms.length)
    (hBz : st.blossoms[idxB].z = 0) (tnB : TreeNode) (u v : ℕ) :
    slack N W (expandStep N st st.blossoms[idxB] tnB) u v = slack N W st u v := by
  rw [slack_eq, slack_eq]
  change st.y.getD u 0 + st.y.getD v 0 + blossomDualSum (st.blossoms.filter _) u v -
    wGet N W u v = _
  rw [blossomDualSum_filter_zero]
  intro B' hB' hbid
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hB'
  have hmi := hB.idx_eq_of_bid_eq hm hidxB hbid
  subst hmi; exact hBz

theorem expandStep_blossomInv {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) {idxB : ℕ} (hidxB : idxB < st.blossoms.length)
    (hBz : st.blossoms[idxB].z = 0)
    (hsurfB : ∀ B' ∈ st.blossoms, st.blossoms[idxB].bid ∉ B'.cycle) (tnB : TreeNode) :
    BlossomInv N W (expandStep N st st.blossoms[idxB] tnB) := by
  set B := st.blossoms[idxB] with hB_def
  set st' := expandStep N st B tnB
  have hnewB : st'.blossoms = st.blossoms.filter fun B' => B'.bid != B.bid := rfl
  have hslack : ∀ u v, slack N W st' u v = slack N W st u v :=
    expandStep_slack_eq hB hidxB hBz tnB
  have hsublist : st'.blossoms.Sublist st.blossoms := List.filter_sublist
  have hmem_orig : ∀ B' ∈ st'.blossoms, B' ∈ st.blossoms ∧ B'.bid ≠ B.bid := fun B' h => by
    have hf := List.mem_filter.mp h; exact ⟨hf.1, by simpa using hf.2⟩
  have hsplit : st'.blossoms = st.blossoms.take idxB ++ st.blossoms.drop (idxB + 1) := by
    have hdecomp : st.blossoms = st.blossoms.take idxB ++ B :: st.blossoms.drop (idxB + 1) := by
      rw [hB_def, List.cons_getElem_drop_succ (h := hidxB), List.take_append_drop]
    have hkeep_take : (st.blossoms.take idxB).filter (fun B' => B'.bid != B.bid) =
        st.blossoms.take idxB := List.filter_eq_self.mpr fun B' hB' => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB'
      simp only [List.length_take, Nat.min_eq_left (le_of_lt hidxB)] at hk
      simp only [List.getElem_take, bne_iff_ne]
      intro h; have := hB.idx_eq_of_bid_eq (hk.trans hidxB) hidxB (hB_def ▸ h); omega
    have hkeep_drop : (st.blossoms.drop (idxB + 1)).filter (fun B' => B'.bid != B.bid) =
        st.blossoms.drop (idxB + 1) := List.filter_eq_self.mpr fun B' hB' => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB'
      simp only [List.length_drop] at hk
      simp only [List.getElem_drop, bne_iff_ne]
      intro h; have := hB.idx_eq_of_bid_eq (show idxB + 1 + k < st.blossoms.length by omega)
        hidxB (hB_def ▸ h); omega
    rw [hnewB]; conv_lhs => rw [hdecomp]
    simp [List.filter_append, hkeep_take, hkeep_drop]
  have hidx_map : ∀ i (hi : i < st'.blossoms.length),
      ∃ orig, ∃ horig : orig < st.blossoms.length,
        st.blossoms[orig] = st'.blossoms[i] ∧
        ∀ j (hj : j < st.blossoms.length), j < orig → st.blossoms[j].bid ≠ B.bid →
          ∃ i', ∃ hi' : i' < i, (st'.blossoms[i']'(hi'.trans hi)).bid = st.blossoms[j].bid := by
    intro i hi
    by_cases hlt : i < idxB
    · refine ⟨i, hlt.trans hidxB, ?_, fun j hj hji _ => ⟨j, hji, ?_⟩⟩
      · simp [hsplit,
          List.getElem_append_left (show i < (st.blossoms.take idxB).length by simp; omega)]
      · simp [hsplit,
          List.getElem_append_left (show j < (st.blossoms.take idxB).length by simp; omega)]
    · have hi_lt : i + 1 < st.blossoms.length := by
        rw [hsplit, List.length_append, List.length_take, List.length_drop] at hi; omega
      refine ⟨i + 1, hi_lt, ?_, fun j hj hji hne => ?_⟩
      · have hle : (st.blossoms.take idxB).length ≤ i := by simp; omega
        simp only [hsplit, List.getElem_append_right hle, List.length_take,
          Nat.min_eq_left (le_of_lt hidxB), List.getElem_drop]
        congr 1; omega
      · by_cases hjB : j < idxB
        · refine ⟨j, by omega, ?_⟩
          simp [hsplit,
            List.getElem_append_left (show j < (st.blossoms.take idxB).length by simp; omega)]
        · have hjgt : idxB < j := by
            by_contra hle; have hje : j = idxB := by omega
            subst hje; exact hne (congrArg Blossom.bid hB_def)
          refine ⟨j - 1, by omega, ?_⟩
          have hle : (st.blossoms.take idxB).length ≤ j - 1 := by simp; omega
          simp only [hsplit, List.getElem_append_right hle, List.length_take,
            Nat.min_eq_left (le_of_lt hidxB), List.getElem_drop]
          congr 2; omega
  refine ⟨fun B' hB' => hB.1 B' (hmem_orig B' hB').1,
    hB.2.1.sublist (hsublist.map Blossom.bid),
    fun B' hB' => hB.2.2.1 B' (hmem_orig B' hB').1, ?_, ?_⟩
  · intro i hi
    obtain ⟨orig, horig, heq, hprev⟩ := hidx_map i hi
    have hcy := hB.2.2.2.1 orig horig
    rw [heq] at hcy
    have hnoB : ∀ c ∈ st'.blossoms[i].cycle, c ≠ B.bid := fun c hc hcb =>
      hsurfB _ (heq ▸ List.getElem_mem horig) (hB_def ▸ hcb ▸ hc)
    have hmem_eq : ∀ c ∈ st'.blossoms[i].cycle,
        membersOf N st'.blossoms c = membersOf N st.blossoms c := fun c hc =>
      membersOf_filter_ne N st.blossoms (hnoB c hc)
    refine ⟨hcy.1, hcy.2.1, hcy.2.2.1, hcy.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases hcy.2.2.2.2.1 c hc with hlt | ⟨j, hjo, hjb⟩
      · exact Or.inl hlt
      · right
        obtain ⟨i', hi', hi'b⟩ := hprev j (hjo.trans horig) hjo (hjb ▸ hnoB c hc)
        exact ⟨i', hi', hi'b.trans hjb⟩
    · intro a ha b hb hab v hv
      have hca : st'.blossoms[i].cycle.getD a 0 ∈ st'.blossoms[i].cycle := by
        rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha
      have hcb : st'.blossoms[i].cycle.getD b 0 ∈ st'.blossoms[i].cycle := by
        rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem hb
      rw [hmem_eq _ hca] at hv; rw [hmem_eq _ hcb]
      exact hcy.2.2.2.2.2.1 a ha b hb hab v hv
    · intro v
      rw [hcy.2.2.2.2.2.2.1 v]
      exact exists_congr fun c => and_congr_right fun hc => by rw [hmem_eq c hc]
    · intro j hj
      have hj' := hcy.2.2.2.2.2.2.2 j hj
      have hcj : st'.blossoms[i].cycle.getD j 0 ∈ st'.blossoms[i].cycle := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hcj1 : st'.blossoms[i].cycle.getD ((j + 1) % st'.blossoms[i].cycle.length) 0 ∈
          st'.blossoms[i].cycle := by
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
      refine ⟨(hmem_eq _ hcj).symm ▸ hj'.1, (hmem_eq _ hcj1).symm ▸ hj'.2.1,
        (hslack _ _).trans hj'.2.2.1, hj'.2.2.2⟩
  · intro i hi j hj hij c hci hcj
    obtain ⟨o1, ho1, heq1, _⟩ := hidx_map i hi
    obtain ⟨o2, ho2, heq2, _⟩ := hidx_map j hj
    have ho_ne : o1 ≠ o2 := by
      intro h; subst h
      have hbid : st'.blossoms[i].bid = st'.blossoms[j].bid := by rw [← heq1, ← heq2]
      have hnd := hB.2.1.sublist (hsublist.map Blossom.bid)
      exact hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using hbid)))
    exact hB.2.2.2.2 o1 ho1 o2 ho2 ho_ne c (heq1.symm ▸ hci) (heq2.symm ▸ hcj)

/-! ### Modular helpers for `expandStep` tree and potential analysis -/

private def expandChain (B : Blossom) (tnB : TreeNode) (j : ℕ) : List TreeNode :=
  let L := B.cycle.length
  if j % 2 == 0 then
    (List.range (j / 2)).flatMap fun t =>
      [⟨B.cycle.getD (2 * t + 1) 0, false, some (B.cycle.getD (2 * t + 2) 0),
        B.cycleEdges.getD (2 * t + 1) (0, 0), tnB.root⟩,
       ⟨B.cycle.getD (2 * t) 0, true, some (B.cycle.getD (2 * t + 1) 0),
        B.cycleEdges.getD (2 * t) (0, 0), tnB.root⟩]
  else
    (List.range (L / 2 - j / 2)).flatMap fun s =>
      let idx := j + 2 * s
      [⟨B.cycle.getD (idx + 1) 0, false, some (B.cycle.getD idx 0),
        swapPair (B.cycleEdges.getD idx (0, 0)), tnB.root⟩,
       ⟨B.cycle.getD ((idx + 2) % L) 0, true, some (B.cycle.getD (idx + 1) 0),
        swapPair (B.cycleEdges.getD (idx + 1) (0, 0)), tnB.root⟩]

private def expandBaseTree (st : EdmondsState) (B : Blossom) : List TreeNode :=
  (st.tree.filter fun tn => tn.pid != B.bid).map fun tn =>
    if tn.parent == some B.bid then { tn with parent := some (B.cycle.getD 0 0) } else tn

private theorem expandStep_tree_eq (N : ℕ) (st : EdmondsState) (B : Blossom) (tnB : TreeNode) :
    let j := ((List.range B.cycle.length).find? fun idx =>
      decide (tnB.parentEdge.1 ∈ membersOf N st.blossoms (B.cycle.getD idx 0))).getD 0
    (expandStep N st B tnB).tree =
      expandBaseTree st B ++
        (⟨B.cycle.getD j 0, true, tnB.parent, tnB.parentEdge, tnB.root⟩ :: expandChain B tnB j) :=
  rfl

private theorem expandChain_nodup_and_mem {B : Blossom} {tnB : TreeNode} {j : ℕ}
    (hnd : B.cycle.Nodup) (hL_ge : 3 ≤ B.cycle.length) (hL_odd : B.cycle.length % 2 = 1)
    (hj : j < B.cycle.length) :
    let entry : TreeNode := ⟨B.cycle.getD j 0, true, tnB.parent, tnB.parentEdge, tnB.root⟩
    ((entry :: expandChain B tnB j).map TreeNode.pid).Nodup ∧
    (∀ tn ∈ entry :: expandChain B tnB j, tn.pid ∈ B.cycle) ∧
    (∃ t0 ∈ entry :: expandChain B tnB j,
      t0.pid = B.cycle.getD 0 0 ∧ t0.isOdd = true ∧ t0.root = tnB.root) := by
  dsimp only
  set L := B.cycle.length with hL_def
  have hcycle_inj : ∀ a < L, ∀ b < L, B.cycle.getD a 0 = B.cycle.getD b 0 → a = b := by
    intro a ha b hb heq
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at heq
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · by_cases hjeven : j % 2 = 0
    · have hch_map : (expandChain B tnB j).map TreeNode.pid =
          (List.range (j / 2)).flatMap fun t =>
            [B.cycle.getD (2 * t + 1) 0, B.cycle.getD (2 * t) 0] := by
        simp [expandChain, hjeven, List.map_flatMap]
      rw [List.map_cons, hch_map, List.nodup_cons]
      constructor
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        rintro ⟨t, ht, h | h⟩
        · have := hcycle_inj (2 * t + 1) (by omega) j hj h.symm; omega
        · have := hcycle_inj (2 * t) (by omega) j hj h.symm; omega
      · rw [List.nodup_flatMap]
        refine ⟨fun t ht => ?_, ?_⟩
        · rw [List.mem_range] at ht
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          intro h; have := hcycle_inj (2 * t + 1) (by omega) (2 * t) (by omega) h; omega
        · rw [List.pairwise_iff_getElem]
          intro a b ha hb hab x hxa hxb
          simp only [List.getElem_range, List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
          simp only [List.length_range] at ha hb
          rcases hxa with rfl | rfl <;> rcases hxb with h | h <;>
            (have := hcycle_inj _ (by omega) _ (by omega) h; omega)
    · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
      have hch_map : (expandChain B tnB j).map TreeNode.pid =
          (List.range (L / 2 - j / 2)).flatMap fun s =>
            [B.cycle.getD (j + 2 * s + 1) 0, B.cycle.getD ((j + 2 * s + 2) % L) 0] := by
        simp [expandChain, hne0, hL_def, List.map_flatMap]
      rw [List.map_cons, hch_map, List.nodup_cons]
      constructor
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        rintro ⟨s, hs, h | h⟩
        · have := hcycle_inj (j + 2 * s + 1) (by omega) j hj h.symm; omega
        · have heq := hcycle_inj ((j + 2 * s + 2) % L) (Nat.mod_lt _ (by omega)) j hj h.symm
          by_cases hlast : j + 2 * s + 2 = L
          · rw [hlast, Nat.mod_self] at heq; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [List.nodup_flatMap]
        refine ⟨fun s hs => ?_, ?_⟩
        · rw [List.mem_range] at hs
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          intro h
          have heq := hcycle_inj (j + 2 * s + 1) (by omega)
            ((j + 2 * s + 2) % L) (Nat.mod_lt _ (by omega)) h
          by_cases hlast : j + 2 * s + 2 = L
          · rw [hlast, Nat.mod_self] at heq; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [List.pairwise_iff_getElem]
          intro a b ha hb hab x hxa hxb
          simp only [List.getElem_range, List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
          simp only [List.length_range] at ha hb
          have hmod_a : (j + 2 * a + 2) % L = j + 2 * a + 2 := Nat.mod_eq_of_lt (by omega)
          rcases hxa with rfl | rfl <;> rcases hxb with h | h
          · have := hcycle_inj _ (by omega) _ (by omega) h; omega
          · have heq := hcycle_inj _ (by omega) _ (Nat.mod_lt _ (by omega)) h
            by_cases hlast : j + 2 * b + 2 = L
            · rw [hlast, Nat.mod_self] at heq; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [hmod_a] at h; have := hcycle_inj _ (by omega) _ (by omega) h; omega
          · rw [hmod_a] at h
            have heq := hcycle_inj _ (by omega) _ (Nat.mod_lt _ (by omega)) h
            by_cases hlast : j + 2 * b + 2 = L
            · rw [hlast, Nat.mod_self] at heq; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
  · intro tn htn
    rcases List.mem_cons.mp htn with rfl | hch
    · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    · by_cases hjeven : j % 2 = 0
      · simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
        obtain ⟨t, ht, rfl | rfl⟩ := hch
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
        simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
        obtain ⟨s, hs, rfl | rfl⟩ := hch
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        · rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
  · by_cases hjeven : j % 2 = 0
    · by_cases hj0 : j = 0
      · exact ⟨_, List.mem_cons_self, by simp [hj0], rfl, rfl⟩
      · refine ⟨⟨B.cycle.getD 0 0, true, some (B.cycle.getD 1 0), B.cycleEdges.getD 0 (0, 0),
          tnB.root⟩, List.mem_cons_of_mem _ ?_, rfl, rfl, rfl⟩
        simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_range]
        exact ⟨0, by omega, by simp⟩
    · refine ⟨⟨B.cycle.getD 0 0, true, some (B.cycle.getD (L - 1) 0),
        swapPair (B.cycleEdges.getD (L - 1) (0, 0)), tnB.root⟩,
        List.mem_cons_of_mem _ ?_, rfl, rfl, rfl⟩
      have hne0 : (j % 2 == 0) = false := by simp [hjeven]
      simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
        List.mem_range]
      refine ⟨L / 2 - j / 2 - 1, by omega, ?_⟩
      have h1 : j + 2 * (L / 2 - j / 2 - 1) + 1 = L - 1 := by omega
      have h2 : (j + 2 * (L / 2 - j / 2 - 1) + 2) % L = 0 := by
        rw [show j + 2 * (L / 2 - j / 2 - 1) + 2 = L by omega, Nat.mod_self]
      simp [← hL_def, h1, h2]

private theorem expandStep_potential_lt {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) (hT : TreeInv N W st)
    {idxB : ℕ} (hidxB : idxB < st.blossoms.length)
    (hsurfB : ∀ B' ∈ st.blossoms, st.blossoms[idxB].bid ∉ B'.cycle)
    {tnB : TreeNode} (htnB : tnB ∈ st.tree) (hoddB : tnB.isOdd = true)
    (hBpid : st.blossoms[idxB].bid = tnB.pid)
    (hT' : TreeInv N W (expandStep N st st.blossoms[idxB] tnB)) :
    phasePotential N st < phasePotential N (expandStep N st st.blossoms[idxB] tnB) := by
  set B := st.blossoms[idxB] with hB_def
  set st' := expandStep N st B tnB
  obtain ⟨vB, hvB_lt, hvB_surf⟩ := hT.2.1 tnB htnB
  have hsurf_out := (hB.surface_filter_surfaceBlossom hidxB hsurfB).1
  have hbase_mem : ∀ tn', tn' ∈ expandBaseTree st B ↔
      ∃ tn ∈ st.tree, tn.pid ≠ B.bid ∧
        tn' = if tn.parent == some B.bid then
          { tn with parent := some (B.cycle.getD 0 0) } else tn := by
    intro tn'; simp only [expandBaseTree, List.mem_map, List.mem_filter, bne_iff_ne]
    exact ⟨fun ⟨tn, ⟨h1, h2⟩, h3⟩ => ⟨tn, h1, h2, h3.symm⟩,
      fun ⟨tn, h1, h2, h3⟩ => ⟨tn, ⟨h1, h2⟩, h3.symm⟩⟩
  have heven_mono : ∀ v < N, isEven st.tree (surface st.blossoms v) = true →
      isEven st'.tree (surface st'.blossoms v) = true := by
    intro v hv hev
    simp_rw [isEven_eq] at hev ⊢
    cases hf : treeNode? st.tree (surface st.blossoms v) with
    | none => simp [hf] at hev
    | some tn =>
      rw [hf] at hev; simp only [Option.elim_some, Bool.not_eq_true'] at hev
      have htn_m := List.mem_of_find?_eq_some hf
      have htn_pid_b := List.find?_some hf
      have htn_pid : tn.pid = surface st.blossoms v := beq_iff_eq.mp htn_pid_b
      have hne_B : tn.pid ≠ B.bid := by
        intro h; have := hT.eq_of_pid_eq htn_m htnB (h.trans hBpid)
        subst this; rw [hoddB] at hev; cases hev
      have hv_notB : v ∉ B.members := by
        intro hvm
        have hconst := hB.surface_const_on_blossom (hB_def ▸ List.getElem_mem hidxB) hvm
          (by rw [← hB.membersOf_blossom (hB_def ▸ List.getElem_mem hidxB), hBpid, ← hvB_surf]
              exact hB.mem_membersOf_surface hvB_lt)
        exact hne_B (htn_pid.trans (hconst.trans (hvB_surf.trans hBpid.symm)))
      have hso : surface st'.blossoms v = surface st.blossoms v := hsurf_out v hv hv_notB
      rw [hso, ← htn_pid]
      let tn' := if tn.parent == some B.bid then { tn with parent := some (B.cycle.getD 0 0) }
        else tn
      have htn'_m : tn' ∈ st'.tree := by
        rw [expandStep_tree_eq]
        exact List.mem_append_left _ ((hbase_mem tn').mpr ⟨tn, htn_m, hne_B, rfl⟩)
      have hpid' : tn'.pid = tn.pid := by dsimp [tn']; split_ifs <;> rfl
      have hodd' : tn'.isOdd = false := by dsimp [tn']; split_ifs <;> exact hev
      rw [← hpid', hT'.treeNode?_eq_some_of_mem htn'_m]; simp [hodd']
  have himp_len : ∀ {α : Type} (l : List α) (a b : α → Bool),
      (∀ x ∈ l, a x = true → b x = true) → (l.filter a).length ≤ (l.filter b).length := by
    intro α l a b hab; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      have iht := ih fun y hy => hab y (List.mem_cons_of_mem _ hy)
      cases ha : a x
      · cases b x <;> simp <;> omega
      · simp [hab x List.mem_cons_self ha]; omega
  have heven_le : evenVertexCount N st ≤ evenVertexCount N st' := by
    simp_rw [evenVertexCount_eq]
    exact himp_len (List.range N) (fun v => isEven st.tree (surface st.blossoms v))
      (fun v => isEven st'.tree (surface st'.blossoms v))
      (fun v hv => heven_mono v (List.mem_range.mp hv))
  have hnonEven_lt : nonEvenBlossomCount st' < nonEvenBlossomCount st := by
    simp_rw [nonEvenBlossomCount_eq]
    let p : Blossom → Bool := fun B' => match B'.members.head? with
      | none => false
      | some v => !isEven st.tree (surface st.blossoms v)
    let q : Blossom → Bool := fun B' => match B'.members.head? with
      | none => false
      | some v => !isEven st'.tree (surface st'.blossoms v)
    have hle1 : (st'.blossoms.filter q).length ≤ (st'.blossoms.filter p).length :=
      himp_len st'.blossoms q p fun B' hB' hqB' => by
        have hB's := (List.mem_filter.mp hB').1
        dsimp only [q, p] at hqB' ⊢
        cases hh : B'.members.head? with
        | none => simp [hh] at hqB'
        | some v =>
          rw [hh] at hqB'
          have hvlt : v < N := (hB.2.2.1 B' hB's).2.1 v (List.mem_of_head? hh)
          simp only [Bool.not_eq_true'] at hqB' ⊢
          cases h1 : isEven st.tree (surface st.blossoms v)
          · rfl
          · rw [heven_mono v hvlt h1] at hqB'; exact Bool.noConfusion hqB'
    have hpB : p B = true := by
      have hBm := hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)
      have hne : B.members ≠ [] := by intro h; rw [h] at hBm; simp at hBm
      obtain ⟨v, vs, hv_eq⟩ := List.exists_cons_of_ne_nil hne
      dsimp only [p]; rw [hv_eq, List.head?_cons]
      have hsv : surface st.blossoms v = B.bid := by
        have hconst := hB.surface_const_on_blossom (hB_def ▸ List.getElem_mem hidxB)
          (hv_eq ▸ List.mem_cons_self)
          (by rw [← hB.membersOf_blossom (hB_def ▸ List.getElem_mem hidxB), hBpid, ← hvB_surf]
              exact hB.mem_membersOf_surface hvB_lt)
        exact hconst.trans (hvB_surf.trans hBpid.symm)
      dsimp only; rw [hsv, hBpid]; simp [isEven_eq, hT.treeNode?_eq_some_of_mem htnB, hoddB]
    have hlt2 : (st'.blossoms.filter p).length < (st.blossoms.filter p).length := by
      have haux : ∀ (l : List Blossom), B ∈ l → p B = true →
          ((l.filter fun B' => B'.bid != B.bid).filter p).length < (l.filter p).length := by
        intro l hBl hpB'
        induction l with
        | nil => cases hBl
        | cons x xs ih =>
          simp only [List.filter_cons]
          rcases List.mem_cons.mp hBl with rfl | hxs
          · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hpB', List.length_cons]
            have hsub : ((xs.filter fun B' => B'.bid != B.bid).filter p).length ≤
                (xs.filter p).length :=
              List.Sublist.length_le (List.Sublist.filter p List.filter_sublist)
            omega
          · have hlt := ih hxs
            by_cases hxb : x.bid = B.bid
            · simp only [hxb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              cases p x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
            · have hbt : (x.bid != B.bid) = true := by simp [hxb]
              simp only [hbt, ↓reduceIte, List.filter_cons]
              cases p x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      exact haux st.blossoms (hB_def ▸ List.getElem_mem hidxB) hpB
    exact hle1.trans_lt hlt2
  simp_rw [phasePotential_eq]; omega

/-! ### `expandStep` preserves `TreeInv` -/

private theorem expandStep_treeInv {N : ℕ} {W : List ℤ} {T : ℕ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hM : IsMatchingList N st.matching)
    (hB : BlossomInv N W st) (hT : TreeInv N W st)
    {idxB : ℕ} (hidxB : idxB < st.blossoms.length)
    (hBz : st.blossoms[idxB].z = 0)
    (hsurfB_all : ∀ B' ∈ st.blossoms, st.blossoms[idxB].bid ∉ B'.cycle)
    {tnB : TreeNode} (htnB : tnB ∈ st.tree) (hoddB : tnB.isOdd = true)
    (hBpid : st.blossoms[idxB].bid = tnB.pid) :
    TreeInv N W (expandStep N st st.blossoms[idxB] tnB) := by
  set B := st.blossoms[idxB] with hB_def
  set st' := expandStep N st B tnB
  have hM' : IsMatchingList N st'.matching := hM
  have hB' : BlossomInv N W st' := expandStep_blossomInv hB hidxB hBz hsurfB_all tnB
  have hsurf_spec := hB.surface_filter_surfaceBlossom hidxB hsurfB_all
  have hsurf_out : ∀ v < N, v ∉ B.members → surface st'.blossoms v = surface st.blossoms v :=
    hsurf_spec.1
  have hsurf_in : ∀ idx (hidx : idx < B.cycle.length),
      ∀ v ∈ membersOf N st.blossoms (B.cycle.getD idx 0),
        surface st'.blossoms v = B.cycle.getD idx 0 := hsurf_spec.2
  have hslack : ∀ u v, slack N W st' u v = slack N W st u v :=
    expandStep_slack_eq hB hidxB hBz tnB
  have hcy := hB.2.2.2.1 idxB hidxB
  rw [← hB_def] at hcy
  set L := B.cycle.length with hL_def
  have hL_ge : 3 ≤ L := hcy.2.1
  have hL_odd : L % 2 = 1 := hcy.2.2.1
  obtain ⟨vB, hvB_lt, hvB_surf⟩ := hT.2.1 tnB htnB
  have hcycle_ne_B : ∀ c ∈ B.cycle, c ≠ B.bid := fun c hc h =>
    hsurfB_all B (hB_def ▸ List.getElem_mem hidxB) (h ▸ hc)
  have hmem_child_eq : ∀ c ∈ B.cycle, membersOf N st'.blossoms c = membersOf N st.blossoms c :=
    fun c hc => membersOf_filter_ne N st.blossoms (hcycle_ne_B c hc)
  have hsurf_of_memB : ∀ v ∈ B.members, surface st.blossoms v = B.bid := fun v hv => by
    have hconst := hB.surface_const_on_blossom (hB_def ▸ List.getElem_mem hidxB) hv
      (by rw [← hB.membersOf_blossom (hB_def ▸ List.getElem_mem hidxB), hBpid, ← hvB_surf]
          exact hB.mem_membersOf_surface hvB_lt)
    exact hconst.trans (hvB_surf.trans hBpid.symm)
  have hcycle_not_old_surf : ∀ c ∈ B.cycle, ∀ v < N, surface st.blossoms v ≠ c := by
    intro c hc v hv heq
    have hv_in : v ∈ membersOf N st.blossoms c := heq ▸ hB.mem_membersOf_surface hv
    have hvBm : v ∈ B.members := hB_def ▸ hB.mem_members_of_child hidxB (hB_def ▸ hc) hv_in
    exact hcycle_ne_B c hc (heq.symm.trans (hsurf_of_memB v hvBm))
  have hparB_ne : tnB.parent ≠ none := by
    intro h; have := (hT.2.2.2.1 tnB htnB h).1; rw [hoddB] at this; exact Bool.noConfusion this
  obtain ⟨parB, hparB⟩ := Option.ne_none_iff_exists'.mp hparB_ne
  obtain ⟨tparB, htparB_m, htparB_pid, htparB_odd, htparB_root,
      hvIn_mem, hpar_mem, hpar_slack, _⟩ := hT.2.2.2.2.1 tnB htnB parB hparB
  have hvIn_B : tnB.parentEdge.1 ∈ B.members := by
    rwa [← hBpid, hB.membersOf_blossom (hB_def ▸ List.getElem_mem hidxB)] at hvIn_mem
  let j := ((List.range L).find? fun idx =>
    decide (tnB.parentEdge.1 ∈ membersOf N st.blossoms (B.cycle.getD idx 0))).getD 0
  have hj_spec : j < L ∧ tnB.parentEdge.1 ∈ membersOf N st.blossoms (B.cycle.getD j 0) := by
    obtain ⟨c, hc, hvc⟩ := (hcy.2.2.2.2.2.2.1 tnB.parentEdge.1).mp hvIn_B
    obtain ⟨j0, hj0, hcj0⟩ := List.mem_iff_getElem.mp hc
    have hex : ∃ idx ∈ List.range L,
        decide (tnB.parentEdge.1 ∈ membersOf N st.blossoms (B.cycle.getD idx 0)) = true :=
      ⟨j0, List.mem_range.mpr hj0, decide_eq_true (by rwa [List.getD_eq_getElem _ _ hj0, hcj0])⟩
    obtain ⟨jf, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hj_eq : j = jf := by dsimp [j]; rw [hfind]; rfl
    have hpf := List.find?_some hfind
    rw [hj_eq]
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hfind), decide_eq_true_eq.mp hpf⟩
  -- External matching edge of `B` is incident to `C_0`:
  obtain ⟨rB, aB, bB, hmateB, trB, htrB_m, htrB_pid, htrB_even, htrB_par⟩ :=
    hT.2.2.2.2.2.1 tnB htnB hoddB
  obtain ⟨hM_ab, hsaB, hsbB, hne_Br⟩ :=
    (hB.surfaceMate?_eq_some_iff hM ⟨vB, hvB_lt, hvB_surf⟩ rB aB bB).mp hmateB
  have haB_lt : aB < N := by
    have hlt := hM.1 _ hM_ab
    rcases canonEdge_mem_endpoints (a := aB) (b := bB) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  have hbB_lt : bB < N := by
    have hlt := hM.1 _ hM_ab
    rcases canonEdge_mem_endpoints (a := aB) (b := bB) with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have haB_B : aB ∈ B.members := by
    have h := hB.mem_membersOf_surface haB_lt
    rwa [hsaB, ← hBpid, hB.membersOf_blossom (hB_def ▸ List.getElem_mem hidxB)] at h
  have hbB_notB : bB ∉ B.members := fun hb =>
    hne_Br (hsaB.symm.trans ((hsurf_of_memB aB haB_B).trans
      ((hsurf_of_memB bB hb).symm.trans hsbB)))
  have hcross_in_c0 : ∀ a b, canonEdge a b ∈ st.matching → a ∈ B.members → b ∉ B.members →
      a ∈ membersOf N st.blossoms (B.cycle.getD 0 0) := by
    intro a b heM haB hbnot
    obtain ⟨_, b₀, _, hcov, _, hb₀c0⟩ := hB.blossom_full_and_base hM idxB hidxB
    have hab₀ : a = b₀ := by
      by_contra hne
      obtain ⟨e', he'in, hae'⟩ := hcov a haB hne
      have he'M := (List.mem_filter.mp he'in).1
      have he'ends := (List.mem_filter.mp he'in).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he'ends
      have halt : a < N := (hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)).2.1 a haB
      have heq := hM.eq_of_inc halt heM he'M
        ((canonEdge_mem_endpoints (a := a) (b := b)).imp And.left And.right) hae'
      rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hbnot (by rw [← h2, heq]; exact he'ends.2)
      · exact hbnot (by rw [← h1, heq]; exact he'ends.1)
    exact hab₀ ▸ hb₀c0
  have haB_c0 : aB ∈ membersOf N st.blossoms (B.cycle.getD 0 0) :=
    hcross_in_c0 aB bB hM_ab haB_B hbB_notB
  set c0 := B.cycle.getD 0 0 with hc0_def
  have hc0_mem : c0 ∈ B.cycle := by
    rw [hc0_def, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hmate_c0 : surfaceMate? st'.blossoms st'.matching c0 = some (rB, (aB, bB)) := by
    refine (hB'.surfaceMate?_eq_some_iff hM' ⟨aB, haB_lt, hsurf_in 0 (by omega) aB haB_c0⟩
      rB aB bB).mpr ⟨hM_ab, hsurf_in 0 (by omega) aB haB_c0,
      (hsurf_out bB hbB_lt hbB_notB).trans hsbB, fun h => hcycle_not_old_surf c0
        hc0_mem bB hbB_lt (hsbB.trans h.symm)⟩
  have hmate_cycle_pair : ∀ t < L / 2,
      let e := B.cycleEdges.getD (2 * t + 1) (0, 0)
      let c1 := B.cycle.getD (2 * t + 1) 0
      let c2 := B.cycle.getD (2 * t + 2) 0
      surfaceMate? st'.blossoms st'.matching c1 = some (c2, (e.1, e.2)) ∧
      surfaceMate? st'.blossoms st'.matching c2 = some (c1, (e.2, e.1)) := by
    intro t ht
    have h1lt : 2 * t + 1 < L := by omega
    have h2lt : 2 * t + 2 < L := by omega
    have hmod : (2 * t + 1 + 1) % L = 2 * t + 2 := Nat.mod_eq_of_lt h2lt
    have he := hcy.2.2.2.2.2.2.2 (2 * t + 1) h1lt
    set e := B.cycleEdges.getD (2 * t + 1) (0, 0)
    have heM : canonEdge e.1 e.2 ∈ st'.matching := he.2.2.2 (by omega)
    have he1_in := he.1
    have he2_in : e.2 ∈ membersOf N st.blossoms (B.cycle.getD (2 * t + 2) 0) := by
      simpa [← hL_def, hmod] using he.2.1
    have he1_lt : e.1 < N := (hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)).2.1 e.1
      (hB_def ▸ hB.mem_members_of_child hidxB
        (hB_def ▸ by rw [List.getD_eq_getElem _ _ h1lt]; exact List.getElem_mem h1lt) he1_in)
    have he2_lt : e.2 < N := (hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)).2.1 e.2
      (hB_def ▸ hB.mem_members_of_child hidxB
        (hB_def ▸ by rw [List.getD_eq_getElem _ _ h2lt]; exact List.getElem_mem h2lt) he2_in)
    have hs1 := hsurf_in _ h1lt e.1 he1_in
    have hs2 := hsurf_in _ h2lt e.2 he2_in
    have hne12 : B.cycle.getD (2 * t + 1) 0 ≠ B.cycle.getD (2 * t + 2) 0 := by
      rw [List.getD_eq_getElem _ _ h1lt, List.getD_eq_getElem _ _ h2lt]; intro h
      have hfin := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcy.1)
        (a₁ := ⟨2 * t + 1, h1lt⟩) (a₂ := ⟨2 * t + 2, h2lt⟩) h)
      dsimp only at hfin; omega
    exact ⟨(hB'.surfaceMate?_eq_some_iff hM' ⟨e.1, he1_lt, hs1⟩ _ e.1 e.2).mpr
        ⟨heM, hs1, hs2, hne12⟩,
      (hB'.surfaceMate?_eq_some_iff hM' ⟨e.2, he2_lt, hs2⟩ _ e.2 e.1).mpr
        ⟨canonEdge_comm e.2 e.1 ▸ heM, hs2, hs1, hne12.symm⟩⟩
  have hmate_out : ∀ p, (∃ v < N, surface st.blossoms v = p) → p ≠ B.bid →
      ((surfaceMate? st'.blossoms st'.matching p).isNone ↔
        (surfaceMate? st.blossoms st.matching p).isNone) ∧
      (∀ q a b, surfaceMate? st.blossoms st.matching p = some (q, (a, b)) →
        surfaceMate? st'.blossoms st'.matching p =
          some (if q == B.bid then c0 else q, (a, b))) := by
    intro p ⟨vp, hvp, hp_eq⟩ hp_ne
    have hvp_notB : vp ∉ B.members := fun h => hp_ne (hp_eq.symm.trans (hsurf_of_memB vp h))
    have hp_surf' : ∃ v < N, surface st'.blossoms v = p :=
      ⟨vp, hvp, (hsurf_out vp hvp hvp_notB).trans hp_eq⟩
    have hdir : ∀ q a b, surfaceMate? st.blossoms st.matching p = some (q, (a, b)) →
        surfaceMate? st'.blossoms st'.matching p = some (if q == B.bid then c0 else q, (a, b)) := by
      intro q a b hm
      obtain ⟨heM, hsa, hsb, hpq⟩ := (hB.surfaceMate?_eq_some_iff hM ⟨vp, hvp, hp_eq⟩ q a b).mp hm
      have halt : a < N := by
        have hlt := hM.1 _ heM
        rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      have hblt : b < N := by
        have hlt := hM.1 _ heM
        rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      have ha_notB : a ∉ B.members := fun ha => hp_ne (hsa.symm.trans (hsurf_of_memB a ha))
      have hsa' : surface st'.blossoms a = p := (hsurf_out a halt ha_notB).trans hsa
      by_cases hqB : q = B.bid
      · subst hqB
        have hbB : b ∈ B.members := by
          have h := hB.mem_membersOf_surface hblt
          rwa [hsb, hB.membersOf_blossom (hB_def ▸ List.getElem_mem hidxB)] at h
        have hbc0 := hcross_in_c0 b a (canonEdge_comm b a ▸ heM) hbB ha_notB
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (hB'.surfaceMate?_eq_some_iff hM' hp_surf' c0 a b).mpr
          ⟨heM, hsa', hsurf_in 0 (by omega) b hbc0, fun h => hcycle_not_old_surf c0
            hc0_mem vp hvp (hp_eq.trans h)⟩
      · have hb_notB : b ∉ B.members := fun hb => hqB (hsb.symm.trans (hsurf_of_memB b hb))
        simp only [beq_eq_false_iff_ne.mpr hqB, Bool.false_eq_true, ↓reduceIte]
        exact (hB'.surfaceMate?_eq_some_iff hM' hp_surf' q a b).mpr
          ⟨heM, hsa', (hsurf_out b hblt hb_notB).trans hsb, hpq⟩
    refine ⟨?_, hdir⟩
    cases hm : surfaceMate? st.blossoms st.matching p with
    | some qa => rcases qa with ⟨q, a, b⟩; rw [hdir q a b hm]; simp
    | none =>
      simp only [Option.isNone_none, iff_true, Option.isNone_iff_eq_none]
      cases hm' : surfaceMate? st'.blossoms st'.matching p with
      | none => rfl
      | some qa =>
        exfalso; rcases qa with ⟨q', a, b⟩
        obtain ⟨heM, hsa', hsb', hpq'⟩ := (hB'.surfaceMate?_eq_some_iff hM' hp_surf' q' a b).mp hm'
        have halt : a < N := by
          have hlt := hM.1 _ heM
          rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        have hblt : b < N := by
          have hlt := hM.1 _ heM
          rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
        have ha_notB : a ∉ B.members := by
          intro ha
          obtain ⟨c, hc, hac⟩ := (hcy.2.2.2.2.2.2.1 a).mp ha
          obtain ⟨idx, hidx, hci⟩ := List.mem_iff_getElem.mp hc
          have hs := hsurf_in idx hidx a (by rwa [List.getD_eq_getElem _ _ hidx, hci])
          rw [List.getD_eq_getElem _ _ hidx, hci] at hs
          exact hcycle_not_old_surf c hc vp hvp (hp_eq.trans (hsa'.symm.trans hs))
        have hsa : surface st.blossoms a = p := (hsurf_out a halt ha_notB).symm.trans hsa'
        have hsb_ne : surface st.blossoms b ≠ p := fun h =>
          hpq' (hsb'.symm.trans ((hsurf_out b hblt (fun hb => hp_ne (h.symm.trans
            (hsurf_of_memB b hb)))).trans h)).symm
        have hsome := (hB.surfaceMate?_eq_some_iff hM ⟨vp, hvp, hp_eq⟩ (surface st.blossoms b)
          a b).mpr ⟨heM, hsa, rfl, hsb_ne.symm⟩
        rw [hm] at hsome; cases hsome
  -- Unpack tree decomposition via `expandStep_tree_eq`:
  let entryNode : TreeNode := ⟨B.cycle.getD j 0, true, tnB.parent, tnB.parentEdge, tnB.root⟩
  have htree_eq : st'.tree = expandBaseTree st B ++ (entryNode :: expandChain B tnB j) :=
    expandStep_tree_eq N st B tnB
  obtain ⟨hnew_nodup, hnew_pids_in_cycle, hc0_in_new⟩ :=
    expandChain_nodup_and_mem hcy.1 hL_ge hL_odd hj_spec.1
  have hcycle_surf' : ∀ i < L, ∃ v < N, surface st'.blossoms v = B.cycle.getD i 0 := by
    intro i hi
    have hci_mem : B.cycle.getD i 0 ∈ B.cycle := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hcm : B.cycle.getD i 0 < N ∨ ∃ B' ∈ st.blossoms, B'.bid = B.cycle.getD i 0 := by
      rcases hcy.2.2.2.2.1 _ hci_mem with hlt | ⟨k, hki, hkb⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨_, List.getElem_mem (hki.trans hidxB), hkb⟩
    obtain ⟨v, hvlt, hv_in⟩ := hB.membersOf_nonempty hcm
    exact ⟨v, hvlt, hsurf_in i hi v hv_in⟩
  have hbase_mem : ∀ tn', tn' ∈ expandBaseTree st B ↔
      ∃ tn ∈ st.tree, tn.pid ≠ B.bid ∧
        tn' = if tn.parent == some B.bid then { tn with parent := some c0 } else tn := by
    intro tn'; simp only [expandBaseTree, List.mem_map, List.mem_filter, bne_iff_ne]
    exact ⟨fun ⟨tn, ⟨h1, h2⟩, h3⟩ => ⟨tn, h1, h2, h3.symm⟩,
      fun ⟨tn, h1, h2, h3⟩ => ⟨tn, ⟨h1, h2⟩, h3.symm⟩⟩
  have hbase_pids : (expandBaseTree st B).map TreeNode.pid =
      (st.tree.filter fun tn => tn.pid != B.bid).map TreeNode.pid := by
    unfold expandBaseTree; rw [List.map_map]; refine List.map_congr_left fun tn _ => ?_
    dsimp only [Function.comp_apply]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `Nodup` of `st'.tree.map TreeNode.pid`
    rw [htree_eq, List.map_append, hbase_pids, List.nodup_append]
    refine ⟨hT.1.sublist (List.filter_sublist.map TreeNode.pid), hnew_nodup, ?_⟩
    intro x hx1 y hy2 hxy; subst hxy
    obtain ⟨tn, htnf, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨v, hv, hv_eq⟩ := hT.2.1 tn (List.mem_filter.mp htnf).1
    obtain ⟨tn2, htn2, hpid2⟩ := List.mem_map.mp hy2
    exact hcycle_not_old_surf tn.pid (hpid2 ▸ hnew_pids_in_cycle tn2 htn2) v hv hv_eq
  · -- 2. Every node in `st'.tree` is a surface pseudonode of `st'`
    intro tn' htn'
    rw [htree_eq, List.mem_append] at htn'
    rcases htn' with hb | hn
    · obtain ⟨tn, htn, hne, rfl⟩ := (hbase_mem tn').mp hb
      have hpid_eq : (if tn.parent == some B.bid then { tn with parent := some c0 } else tn).pid =
          tn.pid := by split_ifs <;> rfl
      rw [hpid_eq]
      obtain ⟨v, hv, hvs⟩ := hT.2.1 tn htn
      exact ⟨v, hv,
        (hsurf_out v hv (fun hvm => hne (hvs.symm.trans (hsurf_of_memB v hvm)))).trans hvs⟩
    · obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (hnew_pids_in_cycle tn' hn)
      exact ((List.getD_eq_getElem _ _ hi).trans hci) ▸ hcycle_surf' i hi
  · -- 3. Exposed iff root in `st'.tree`
    intro p ⟨v, hv, hvp⟩
    by_cases hvB : v ∈ B.members
    · obtain ⟨c, hc, hvc⟩ := (hcy.2.2.2.2.2.2.1 v).mp hvB
      obtain ⟨idx, hidx, hci⟩ := List.mem_iff_getElem.mp hc
      have hpeq : p = B.cycle.getD idx 0 := by
        rw [← hvp, hsurf_in idx hidx v (by rwa [List.getD_eq_getElem _ _ hidx, hci])]
      subst hpeq
      have hnot_exp : (surfaceMate? st'.blossoms st'.matching (B.cycle.getD idx 0)).isNone =
          false := by
        by_cases h0 : idx = 0
        · subst h0; rw [hmate_c0]; rfl
        · by_cases hodd : idx % 2 = 1
          · have h2 : 2 * (idx / 2) + 1 = idx := by omega
            have := (hmate_cycle_pair (idx / 2) (by omega)).1
            rw [h2] at this; rw [this]; rfl
          · have h2 : 2 * (idx / 2 - 1) + 2 = idx := by omega
            have := (hmate_cycle_pair (idx / 2 - 1) (by omega)).2
            rw [h2] at this; rw [this]; rfl
      rw [hnot_exp]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro tn' htn' hpid' hpar'
      rw [htree_eq, List.mem_append] at htn'
      rcases htn' with hb | hn
      · obtain ⟨tn, htn, _, rfl⟩ := (hbase_mem tn').mp hb
        have hpid_eq : (if tn.parent == some B.bid then { tn with parent := some c0 } else tn).pid =
            tn.pid := by split_ifs <;> rfl
        rw [hpid_eq] at hpid'
        obtain ⟨w, hw, hws⟩ := hT.2.1 tn htn
        exact hcycle_not_old_surf _
          (by rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx)
          w hw (hws.trans hpid')
      · rcases List.mem_cons.mp hn with rfl | hch
        · exact hparB_ne hpar'
        · by_cases hjeven : j % 2 = 0
          · simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
              List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
            obtain ⟨_, _, rfl | rfl⟩ := hch <;> cases hpar'
          · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
            simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
              List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
            obtain ⟨_, _, rfl | rfl⟩ := hch <;> cases hpar'
    · have hvp_old : surface st.blossoms v = p := (hsurf_out v hv hvB).symm.trans hvp
      have hp_ne : p ≠ B.bid := fun h => hvB (by
        have hm := hB.mem_membersOf_surface hv
        rwa [hvp_old, h, hB.membersOf_blossom (hB_def ▸ List.getElem_mem hidxB)] at hm)
      rw [(hmate_out p ⟨v, hv, hvp_old⟩ hp_ne).1, hT.2.2.1 p ⟨v, hv, hvp_old⟩]
      constructor
      · rintro ⟨tn, htn, rfl, hpar⟩
        refine ⟨tn, ?_, rfl, hpar⟩
        rw [htree_eq, List.mem_append]; left
        exact (hbase_mem tn).mpr ⟨tn, htn, hp_ne, by simp [hpar]⟩
      · rintro ⟨tn', htn', hpid', hpar'⟩
        rw [htree_eq, List.mem_append] at htn'
        rcases htn' with hb | hn
        · obtain ⟨tn, htn, _, rfl⟩ := (hbase_mem tn').mp hb
          by_cases hpb : tn.parent = some B.bid
          · simp [hpb] at hpar'
          · have hbf : (tn.parent == some B.bid) = false := by simp [hpb]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hpid' hpar'
            exact ⟨tn, htn, hpid', hpar'⟩
        · exact absurd hvp_old (hcycle_not_old_surf p (hpid' ▸ hnew_pids_in_cycle tn' hn) v hv)
  · -- 4. Roots have `isOdd = false` and `root = pid`
    intro tn' htn' hpar'
    rw [htree_eq, List.mem_append] at htn'
    rcases htn' with hb | hn
    · obtain ⟨tn, htn, _, rfl⟩ := (hbase_mem tn').mp hb
      by_cases hpb : tn.parent = some B.bid
      · simp [hpb] at hpar'
      · have hbf : (tn.parent == some B.bid) = false := by simp [hpb]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hpar' ⊢
        exact hT.2.2.2.1 tn htn hpar'
    · rcases List.mem_cons.mp hn with rfl | hch
      · exact absurd hpar' hparB_ne
      · by_cases hjeven : j % 2 = 0
        · simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
          obtain ⟨_, _, rfl | rfl⟩ := hch <;> cases hpar'
        · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
          simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
          obtain ⟨_, _, rfl | rfl⟩ := hch <;> cases hpar'
  · -- 5. Non-root tree edges
    intro tn' htn' par hpar'
    rw [htree_eq, List.mem_append] at htn'
    rcases htn' with hb | hn
    · obtain ⟨tn, htn, hne, rfl⟩ := (hbase_mem tn').mp hb
      by_cases hpb : tn.parent = some B.bid
      · simp only [hpb, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpar' ⊢
        subst hpar'
        obtain ⟨tB2, htB2_m, htB2_pid, htB2_odd, htB2_root, he1, he2, hsk, heM⟩ :=
          hT.2.2.2.2.1 tn htn B.bid hpb
        have htB2_eq : tB2 = tnB := hT.eq_of_pid_eq htB2_m htnB (htB2_pid.trans hBpid)
        subst htB2_eq
        have htn_even : tn.isOdd = false := by
          cases h : tn.isOdd <;> simp [h, hoddB] at htB2_odd ⊢
        have hM_tn := heM htn_even
        have he2_B : tn.parentEdge.2 ∈ B.members := by
          rwa [hB.membersOf_blossom (hB_def ▸ List.getElem_mem hidxB)] at he2
        have he1_notB : tn.parentEdge.1 ∉ B.members := fun h1 => by
          obtain ⟨v, hv, hvs⟩ := hT.2.1 tn htn
          have hs1 : surface st.blossoms tn.parentEdge.1 = tn.pid := by
            rw [← hvs] at he1 ⊢; exact hB.surface_eq_of_mem_surface hv he1
          exact hne (hs1.symm.trans (hsurf_of_memB _ h1))
        have he2_c0 := hcross_in_c0 tn.parentEdge.2 tn.parentEdge.1
          (canonEdge_comm _ _ ▸ hM_tn) he2_B he1_notB
        obtain ⟨t0, ht0_m, ht0_pid, ht0_odd, ht0_root⟩ := hc0_in_new
        refine ⟨t0, htree_eq ▸ List.mem_append_right _ ht0_m, ht0_pid, by simp [ht0_odd, htn_even],
          ht0_root.trans htB2_root, (membersOf_filter_ne N st.blossoms hne).symm ▸ he1, ?_,
          (hslack _ _).trans hsk, heM⟩
        rw [hmem_child_eq c0 hc0_mem]
        exact he2_c0
      · have hbf : (tn.parent == some B.bid) = false := by simp [hpb]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hpar' ⊢
        have hpar_ne : par ≠ B.bid := fun h => hpb (h ▸ hpar')
        obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, htpar_root, he1, he2, hsk, heM⟩ :=
          hT.2.2.2.2.1 tn htn par hpar'
        let tpar' := if tpar.parent == some B.bid then { tpar with parent := some c0 } else tpar
        have htpar'_m : tpar' ∈ st'.tree := htree_eq ▸ List.mem_append_left _
          ((hbase_mem tpar').mpr ⟨tpar, htpar_m, htpar_pid ▸ hpar_ne, rfl⟩)
        exact ⟨tpar', htpar'_m, by dsimp [tpar']; split_ifs <;> exact htpar_pid,
          by dsimp [tpar']; split_ifs <;> exact htpar_odd,
          by dsimp [tpar']; split_ifs <;> exact htpar_root,
          (membersOf_filter_ne N st.blossoms hne).symm ▸ he1,
          (membersOf_filter_ne N st.blossoms hpar_ne).symm ▸ he2,
          (hslack _ _).trans hsk, heM⟩
    · rcases List.mem_cons.mp hn with rfl | hch
      · have hpar_eq : par = parB := Option.some.inj (hpar'.symm.trans hparB)
        subst par
        have hparB_ne_B : parB ≠ B.bid := fun h => by
          have := hT.eq_of_pid_eq htparB_m htnB (htparB_pid.trans (h.trans hBpid))
          subst this; rw [hoddB] at htparB_odd; simp at htparB_odd
        let tpar' := if tparB.parent == some B.bid then { tparB with parent := some c0 } else tparB
        have htpar'_m : tpar' ∈ st'.tree := htree_eq ▸ List.mem_append_left _
          ((hbase_mem tpar').mpr ⟨tparB, htparB_m, htparB_pid ▸ hparB_ne_B, rfl⟩)
        have hcj_mem : B.cycle.getD j 0 ∈ B.cycle := by
          rw [List.getD_eq_getElem _ _ hj_spec.1]; exact List.getElem_mem hj_spec.1
        exact ⟨tpar', htpar'_m, by dsimp [tpar']; split_ifs <;> exact htparB_pid,
          by dsimp [tpar', entryNode]; split_ifs <;> rw [htparB_odd, hoddB],
          by dsimp [tpar']; split_ifs <;> exact htparB_root,
          (hmem_child_eq _ hcj_mem).symm ▸ hj_spec.2,
          (membersOf_filter_ne N st.blossoms hparB_ne_B).symm ▸ hpar_mem,
          (hslack _ _).trans hpar_slack, fun h => by cases h⟩
      · by_cases hjeven : j % 2 = 0
        · simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
          obtain ⟨t, ht, rfl | rfl⟩ := hch
          · have hpar_eq : par = B.cycle.getD (2 * t + 2) 0 := Option.some.inj hpar'.symm
            subst hpar_eq
            have h1lt : 2 * t + 1 < L := by omega
            have h2lt : 2 * t + 2 < L := by omega
            have he := hcy.2.2.2.2.2.2.2 (2 * t + 1) h1lt
            have hmod : (2 * t + 1 + 1) % L = 2 * t + 2 := Nat.mod_eq_of_lt h2lt
            have hc1m : B.cycle.getD (2 * t + 1) 0 ∈ B.cycle := by
              rw [List.getD_eq_getElem _ _ h1lt]; exact List.getElem_mem h1lt
            have hc2m : B.cycle.getD (2 * t + 2) 0 ∈ B.cycle := by
              rw [List.getD_eq_getElem _ _ h2lt]; exact List.getElem_mem h2lt
            have htpar_ex : ∃ tp ∈ entryNode :: expandChain B tnB j,
                tp.pid = B.cycle.getD (2 * t + 2) 0 ∧ tp.isOdd = true ∧ tp.root = tnB.root := by
              by_cases hlast : 2 * t + 2 = j
              · exact ⟨entryNode, List.mem_cons_self, by simp [entryNode, hlast], rfl, rfl⟩
              · refine ⟨⟨B.cycle.getD (2 * (t + 1)) 0, true,
                  some (B.cycle.getD (2 * (t + 1) + 1) 0),
                  B.cycleEdges.getD (2 * (t + 1)) (0, 0), tnB.root⟩,
                  List.mem_cons_of_mem _ ?_,
                  by rw [show 2 * (t + 1) = 2 * t + 2 by omega], rfl, rfl⟩
                simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
                  List.mem_range]
                exact ⟨t + 1, by omega, by simp⟩
            obtain ⟨tp, htp_m, htp_pid, htp_odd, htp_root⟩ := htpar_ex
            exact ⟨tp, htree_eq ▸ List.mem_append_right _ htp_m, htp_pid, by simpa using htp_odd,
              htp_root, (hmem_child_eq _ hc1m).symm ▸ he.1,
              (hmem_child_eq _ hc2m).symm ▸ (by simpa [← hL_def, hmod] using he.2.1),
              (hslack _ _).trans he.2.2.1, fun _ => he.2.2.2 (by omega)⟩
          · have hpar_eq : par = B.cycle.getD (2 * t + 1) 0 := Option.some.inj hpar'.symm
            subst hpar_eq
            have h0lt : 2 * t < L := by omega
            have h1lt : 2 * t + 1 < L := by omega
            have he := hcy.2.2.2.2.2.2.2 (2 * t) h0lt
            have hmod : (2 * t + 1) % L = 2 * t + 1 := Nat.mod_eq_of_lt h1lt
            have hc0m : B.cycle.getD (2 * t) 0 ∈ B.cycle := by
              rw [List.getD_eq_getElem _ _ h0lt]; exact List.getElem_mem h0lt
            have hc1m : B.cycle.getD (2 * t + 1) 0 ∈ B.cycle := by
              rw [List.getD_eq_getElem _ _ h1lt]; exact List.getElem_mem h1lt
            refine ⟨⟨B.cycle.getD (2 * t + 1) 0, false, some (B.cycle.getD (2 * t + 2) 0),
                B.cycleEdges.getD (2 * t + 1) (0, 0), tnB.root⟩,
              htree_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ?_), rfl, rfl, rfl,
              (hmem_child_eq _ hc0m).symm ▸ he.1,
              (hmem_child_eq _ hc1m).symm ▸ (by simpa [← hL_def, hmod] using he.2.1),
              (hslack _ _).trans he.2.2.1, fun h => by cases h⟩
            simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
              List.mem_range]
            exact ⟨t, ht, by simp⟩
        · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
          simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
          obtain ⟨s, hs, rfl | rfl⟩ := hch
          · have hpar_eq : par = B.cycle.getD (j + 2 * s) 0 := Option.some.inj hpar'.symm
            subst hpar_eq
            have h0lt : j + 2 * s < L := by omega
            have h1lt : j + 2 * s + 1 < L := by omega
            have he := hcy.2.2.2.2.2.2.2 (j + 2 * s) h0lt
            have hmod : (j + 2 * s + 1) % L = j + 2 * s + 1 := Nat.mod_eq_of_lt h1lt
            have hc0m : B.cycle.getD (j + 2 * s) 0 ∈ B.cycle := by
              rw [List.getD_eq_getElem _ _ h0lt]; exact List.getElem_mem h0lt
            have hc1m : B.cycle.getD (j + 2 * s + 1) 0 ∈ B.cycle := by
              rw [List.getD_eq_getElem _ _ h1lt]; exact List.getElem_mem h1lt
            have he1_lt : (B.cycleEdges.getD (j + 2 * s) (0, 0)).1 < N :=
              (hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)).2.1 _
                (hB_def ▸ hB.mem_members_of_child hidxB (hB_def ▸ hc0m) he.1)
            have he2_lt : (B.cycleEdges.getD (j + 2 * s) (0, 0)).2 < N :=
              (hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)).2.1 _
                (hB_def ▸ hB.mem_members_of_child hidxB (hB_def ▸ hc1m)
                  (by simpa [← hL_def, hmod] using he.2.1))
            have htpar_ex : ∃ tp ∈ entryNode :: expandChain B tnB j,
                tp.pid = B.cycle.getD (j + 2 * s) 0 ∧ tp.isOdd = true ∧ tp.root = tnB.root := by
              cases s with
              | zero => exact ⟨entryNode, List.mem_cons_self, by simp [entryNode], rfl, rfl⟩
              | succ s' =>
                refine ⟨⟨B.cycle.getD ((j + 2 * s' + 2) % L) 0, true,
                  some (B.cycle.getD (j + 2 * s' + 1) 0),
                  swapPair (B.cycleEdges.getD (j + 2 * s' + 1) (0, 0)), tnB.root⟩,
                  List.mem_cons_of_mem _ ?_, ?_, rfl, rfl⟩
                · simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
                    List.mem_range]
                  exact ⟨s', by omega, by simp [← hL_def]⟩
                · rw [Nat.mod_eq_of_lt (by omega), show j + 2 * s' + 2 = j + 2 * (s' + 1) by omega]
            obtain ⟨tp, htp_m, htp_pid, htp_odd, htp_root⟩ := htpar_ex
            exact ⟨tp, htree_eq ▸ List.mem_append_right _ htp_m, htp_pid, by simpa using htp_odd,
              htp_root,
              (hmem_child_eq _ hc1m).symm ▸ (by simpa [swapPair_eq, ← hL_def, hmod] using he.2.1),
              (hmem_child_eq _ hc0m).symm ▸ (by simpa [swapPair_eq] using he.1),
              (hslack _ _).trans ((slack_comm hW st he2_lt he1_lt).trans he.2.2.1),
              fun _ => by
                change canonEdge _ _ ∈ st.matching
                simpa [swapPair_eq, canonEdge_comm] using he.2.2.2 (by omega)⟩
          · have hpar_eq : par = B.cycle.getD (j + 2 * s + 1) 0 := Option.some.inj hpar'.symm
            subst hpar_eq
            have h1lt : j + 2 * s + 1 < L := by omega
            have h2lt : (j + 2 * s + 2) % L < L := Nat.mod_lt _ (by omega)
            have he := hcy.2.2.2.2.2.2.2 (j + 2 * s + 1) h1lt
            have hc1m : B.cycle.getD (j + 2 * s + 1) 0 ∈ B.cycle := by
              rw [List.getD_eq_getElem _ _ h1lt]; exact List.getElem_mem h1lt
            have hc2m : B.cycle.getD ((j + 2 * s + 2) % L) 0 ∈ B.cycle := by
              rw [List.getD_eq_getElem _ _ h2lt]; exact List.getElem_mem h2lt
            have he1_lt : (B.cycleEdges.getD (j + 2 * s + 1) (0, 0)).1 < N :=
              (hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)).2.1 _
                (hB_def ▸ hB.mem_members_of_child hidxB (hB_def ▸ hc1m) he.1)
            have he2_lt : (B.cycleEdges.getD (j + 2 * s + 1) (0, 0)).2 < N :=
              (hB.2.2.1 B (hB_def ▸ List.getElem_mem hidxB)).2.1 _
                (hB_def ▸ hB.mem_members_of_child hidxB (hB_def ▸ hc2m)
                  (by simpa [← hL_def, show j + 2 * s + 1 + 1 = j + 2 * s + 2 by omega]
                      using he.2.1))
            refine ⟨⟨B.cycle.getD (j + 2 * s + 1) 0, false, some (B.cycle.getD (j + 2 * s) 0),
                swapPair (B.cycleEdges.getD (j + 2 * s) (0, 0)), tnB.root⟩,
              htree_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ?_), rfl, rfl, rfl,
              (hmem_child_eq _ hc2m).symm ▸ (by
                simpa [swapPair_eq, ← hL_def, show j + 2 * s + 1 + 1 = j + 2 * s + 2 by omega]
                  using he.2.1),
              (hmem_child_eq _ hc1m).symm ▸ (by simpa [swapPair_eq] using he.1),
              (hslack _ _).trans ((slack_comm hW st he2_lt he1_lt).trans he.2.2.1),
              fun h => by cases h⟩
            simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
              List.mem_range]
            exact ⟨s, hs, by simp [← hL_def]⟩
  · -- 6. ODD nodes have their surface mate as EVEN child
    intro tn' htn' hodd'
    rw [htree_eq, List.mem_append] at htn'
    rcases htn' with hb | hn
    · obtain ⟨tn, htn, hne, rfl⟩ := (hbase_mem tn').mp hb
      have hpid_eq : (if tn.parent == some B.bid then { tn with parent := some c0 } else tn).pid =
          tn.pid := by split_ifs <;> rfl
      have hodd_tn : tn.isOdd = true := by split_ifs at hodd' <;> exact hodd'
      rw [hpid_eq]
      obtain ⟨r, a, b, hmate, tr, htr_m, htr_pid, htr_even, htr_par⟩ :=
        hT.2.2.2.2.2.1 tn htn hodd_tn
      have hr_ne_B : r ≠ B.bid := fun h => by
        have := hT.eq_of_pid_eq htr_m htnB (htr_pid.trans (h.trans hBpid))
        subst this; rw [hoddB] at htr_even; cases htr_even
      have hmate' := (hmate_out tn.pid (hT.2.1 tn htn) hne).2 r a b hmate
      simp only [beq_eq_false_iff_ne.mpr hr_ne_B, Bool.false_eq_true, ↓reduceIte] at hmate'
      have htr_par_ne : (tr.parent == some B.bid) = false := by rw [htr_par]; simp [hne]
      exact ⟨r, a, b, hmate', tr, htree_eq ▸ List.mem_append_left _
        ((hbase_mem tr).mpr ⟨tr, htr_m, htr_pid ▸ hr_ne_B, by simp [htr_par_ne]⟩),
        htr_pid, htr_even, htr_par⟩
    · have htrB_ne_B : trB.pid ≠ B.bid := fun h => by
        have := hT.eq_of_pid_eq htrB_m htnB (h.trans hBpid)
        subst this; rw [hoddB] at htrB_even; cases htrB_even
      have htrB_in : { trB with parent := some c0 } ∈ st'.tree := htree_eq ▸ List.mem_append_left _
        ((hbase_mem _).mpr ⟨trB, htrB_m, htrB_ne_B, by simp [htrB_par, hBpid]⟩)
      rcases List.mem_cons.mp hn with rfl | hch
      · by_cases hjeven : j % 2 = 0
        · by_cases hj0 : j = 0
          · exact ⟨rB, aB, bB, by simpa [entryNode, c0, hj0] using hmate_c0,
              { trB with parent := some c0 }, htrB_in, htrB_pid, htrB_even,
              by simp [entryNode, c0, hj0]⟩
          · have hm := (hmate_cycle_pair (j / 2 - 1) (by omega)).2
            have h2j : 2 * (j / 2 - 1) + 2 = j := by omega
            rw [h2j] at hm
            refine ⟨B.cycle.getD (2 * (j / 2 - 1) + 1) 0, _, _, hm,
              ⟨B.cycle.getD (2 * (j / 2 - 1) + 1) 0, false, some (B.cycle.getD j 0),
                B.cycleEdges.getD (2 * (j / 2 - 1) + 1) (0, 0), tnB.root⟩,
              htree_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ?_), rfl, rfl, rfl⟩
            simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
              List.mem_range]
            exact ⟨j / 2 - 1, by omega, by simp [h2j]⟩
        · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
          have hm := (hmate_cycle_pair (j / 2) (by omega)).1
          have h2j : 2 * (j / 2) + 1 = j := by omega
          have h2j2 : 2 * (j / 2) + 2 = j + 1 := by omega
          rw [h2j, h2j2] at hm
          refine ⟨B.cycle.getD (j + 1) 0, _, _, hm,
            ⟨B.cycle.getD (j + 1) 0, false, some (B.cycle.getD j 0),
              swapPair (B.cycleEdges.getD j (0, 0)), tnB.root⟩,
            htree_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ?_), rfl, rfl, rfl⟩
          simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range]
          exact ⟨0, by omega, by simp⟩
      · by_cases hjeven : j % 2 = 0
        · simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
          obtain ⟨t, ht, rfl | rfl⟩ := hch
          · cases hodd'
          · cases t with
            | zero =>
              exact ⟨rB, aB, bB, hmate_c0, { trB with parent := some c0 }, htrB_in,
                htrB_pid, htrB_even, rfl⟩
            | succ t' =>
              have hm := (hmate_cycle_pair t' (by omega)).2
              refine ⟨B.cycle.getD (2 * t' + 1) 0, _, _,
                by simpa [show 2 * t' + 2 = 2 * (t' + 1) by omega] using hm,
                ⟨B.cycle.getD (2 * t' + 1) 0, false, some (B.cycle.getD (2 * (t' + 1)) 0),
                  B.cycleEdges.getD (2 * t' + 1) (0, 0), tnB.root⟩,
                htree_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ?_), rfl, rfl, rfl⟩
              simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
                List.mem_range]
              exact ⟨t', by omega, by simp [show 2 * t' + 2 = 2 * (t' + 1) by omega]⟩
        · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
          simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
          obtain ⟨s, hs, rfl | rfl⟩ := hch
          · cases hodd'
          · by_cases hlast : j + 2 * s + 2 = L
            · simp only [← hL_def, hlast, Nat.mod_self]
              exact ⟨rB, aB, bB, hmate_c0, { trB with parent := some c0 }, htrB_in,
                htrB_pid, htrB_even, rfl⟩
            · have hmod : (j + 2 * s + 2) % L = j + 2 * s + 2 := Nat.mod_eq_of_lt (by omega)
              simp only [← hL_def, hmod]
              have hm := (hmate_cycle_pair (j / 2 + s + 1) (by omega)).1
              have h1 : 2 * (j / 2 + s + 1) + 1 = j + 2 * s + 2 := by omega
              have h2 : 2 * (j / 2 + s + 1) + 2 = j + 2 * (s + 1) + 1 := by omega
              rw [h1, h2] at hm
              refine ⟨B.cycle.getD (j + 2 * (s + 1) + 1) 0, _, _, hm,
                ⟨B.cycle.getD (j + 2 * (s + 1) + 1) 0, false,
                  some (B.cycle.getD (j + 2 * (s + 1)) 0),
                  swapPair (B.cycleEdges.getD (j + 2 * (s + 1)) (0, 0)), tnB.root⟩,
                htree_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ?_), rfl, rfl,
                by rw [show j + 2 * (s + 1) = j + 2 * s + 2 by omega]⟩
              simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
                List.mem_range]
              exact ⟨s + 1, by omega, by simp⟩
  · -- 7. Acyclicity rank function `rank'`
    obtain ⟨rank, hrank⟩ := hT.2.2.2.2.2.2
    let offset : ℕ → ℕ := fun i =>
      if j % 2 == 0 then j - i
      else if i = 0 then L - j else i - j
    let rank' : ℕ → ℕ := fun pid =>
      match (List.range L).find? fun i => B.cycle.getD i 0 == pid with
      | some i => (L + 1) * rank B.bid + offset i
      | none => (L + 1) * rank pid
    have hcycle_inj : ∀ a < L, ∀ b < L, B.cycle.getD a 0 = B.cycle.getD b 0 → a = b := by
      intro a ha b hb heq
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at heq
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcy.1)
        (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
      simpa using this
    have hrank'_cycle : ∀ i < L, rank' (B.cycle.getD i 0) = (L + 1) * rank B.bid + offset i := by
      intro i hi
      have hex : ∃ idx ∈ List.range L, (B.cycle.getD idx 0 == B.cycle.getD i 0) = true :=
        ⟨i, List.mem_range.mpr hi, beq_self_eq_true _⟩
      obtain ⟨idx, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hidx_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hp := List.find?_some hf
      have heq := hcycle_inj idx hidx_lt i hi (beq_iff_eq.mp hp)
      subst heq; dsimp only [rank']; rw [hf]
    have hrank'_old : ∀ tn ∈ st.tree, rank' tn.pid = (L + 1) * rank tn.pid := fun tn htn => by
      have hnone : ((List.range L).find? fun i => B.cycle.getD i 0 == tn.pid) = none := by
        rw [List.find?_eq_none]
        intro i hi; rw [List.mem_range] at hi; simp only [beq_iff_eq]
        intro h; obtain ⟨v, hv, hvs⟩ := hT.2.1 tn htn
        exact hcycle_not_old_surf tn.pid
          (by rw [← h, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi) v hv hvs
      dsimp only [rank']; rw [hnone]
    refine ⟨rank', fun tn' htn' par hpar' => ?_⟩
    rw [htree_eq, List.mem_append] at htn'
    rcases htn' with hb | hn
    · obtain ⟨tn, htn, _, rfl⟩ := (hbase_mem tn').mp hb
      by_cases hpb : tn.parent = some B.bid
      · simp only [hpb, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpar' ⊢
        subst hpar'
        rw [hrank'_cycle 0 (by omega), hrank'_old tn htn]
        have hlt := hrank tn htn B.bid hpb
        have hoff : offset 0 < L + 1 := by dsimp [offset]; split_ifs <;> omega
        nlinarith
      · have hbf : (tn.parent == some B.bid) = false := by simp [hpb]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hpar' ⊢
        obtain ⟨tpar, htpar_m, htpar_pid, _, _, _, _, _, _⟩ := hT.2.2.2.2.1 tn htn par hpar'
        rw [← htpar_pid, hrank'_old tpar htpar_m, htpar_pid, hrank'_old tn htn]
        exact Nat.mul_lt_mul_of_pos_left (hrank tn htn par hpar') (by omega)
    · rcases List.mem_cons.mp hn with rfl | hch
      · have hpar_eq : par = parB := Option.some.inj (hpar'.symm.trans hparB)
        subst par
        rw [← htparB_pid, hrank'_old tparB htparB_m, htparB_pid,
          show entryNode.pid = B.cycle.getD j 0 from rfl, hrank'_cycle j hj_spec.1]
        have hlt := hrank tnB htnB parB hparB
        rw [← hBpid] at hlt
        have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < L + 1 by omega)
        omega
      · by_cases hjeven : j % 2 = 0
        · simp only [expandChain, hjeven, beq_self_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
          obtain ⟨t, ht, rfl | rfl⟩ := hch
          · have hpar_eq : par = B.cycle.getD (2 * t + 2) 0 := Option.some.inj hpar'.symm
            subst hpar_eq
            rw [hrank'_cycle (2 * t + 2) (by omega), hrank'_cycle (2 * t + 1) (by omega)]
            dsimp [offset]; simp [hjeven]; omega
          · have hpar_eq : par = B.cycle.getD (2 * t + 1) 0 := Option.some.inj hpar'.symm
            subst hpar_eq
            rw [hrank'_cycle (2 * t + 1) (by omega), hrank'_cycle (2 * t) (by omega)]
            dsimp [offset]; simp [hjeven]; omega
        · have hne0 : (j % 2 == 0) = false := by simp [hjeven]
          simp only [expandChain, hne0, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hch
          obtain ⟨s, hs, rfl | rfl⟩ := hch
          · have hpar_eq : par = B.cycle.getD (j + 2 * s) 0 := Option.some.inj hpar'.symm
            subst hpar_eq
            rw [hrank'_cycle (j + 2 * s) (by omega), hrank'_cycle (j + 2 * s + 1) (by omega)]
            have hj_ne0 : j ≠ 0 := by omega
            dsimp [offset]; simp [hne0, hj_ne0]; omega
          · have hpar_eq : par = B.cycle.getD (j + 2 * s + 1) 0 := Option.some.inj hpar'.symm
            subst hpar_eq
            rw [hrank'_cycle (j + 2 * s + 1) (by omega), ← hL_def,
              hrank'_cycle ((j + 2 * s + 2) % L) (Nat.mod_lt _ (by omega))]
            by_cases hlast : j + 2 * s + 2 = L
            · dsimp [offset]; simp [hne0, hlast, Nat.mod_self]; omega
            · have hmod : (j + 2 * s + 2) % L = j + 2 * s + 2 := Nat.mod_eq_of_lt (by omega)
              dsimp [offset]; simp [hne0, hmod]; omega

/-- **Case 1 (Expand) Invariant and Progress**: expanding a zero-dual ODD surface blossom `B`
preserves `EdmondsInv` (with `k + 1`), preserves `st.matching`, and strictly increases
`phasePotential`. -/
theorem expandStep_inv {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st) (hk : k + 1 ≤ T)
    {tnB : TreeNode} (htnB : tnB ∈ st.tree) (hoddB : tnB.isOdd = true)
    {B : Blossom} (hBm : B ∈ st.blossoms) (hBpid : B.bid = tnB.pid) (hBz : B.z = 0) :
    let st' := expandStep N st B tnB
    st'.matching = st.matching ∧
    EdmondsInv N W T (k + 1) M₀ st' ∧
    phasePotential N st < phasePotential N st' := by
  rcases hInv with ⟨hM, hy_len, hz_nn, hfeas, hM_tight, hy_div, hz_div, hy_bd, hz_bd,
    hnext, hB, hT⟩
  have hM0_nn : 0 ≤ M₀ := by
    have h0 := hy_bd 0 (by have := hW.1; omega)
    have hpow : (0 : ℤ) < (8 : ℤ) ^ k := by positivity
    nlinarith [abs_nonneg (st.y.getD 0 0)]
  obtain ⟨idxB, hidxB, rfl⟩ := List.mem_iff_getElem.mp hBm
  obtain ⟨vB, _, hvB_surf⟩ := hT.2.1 tnB htnB
  have hsurfB_all : ∀ B' ∈ st.blossoms, st.blossoms[idxB].bid ∉ B'.cycle := by
    have hs := hB.surfaceBlossom?_spec vB
    cases h : surfaceBlossom? st.blossoms vB with
    | none =>
      rw [h] at hs
      have hge := (hB.1 _ (List.getElem_mem hidxB)).1
      omega
    | some B0 =>
      rw [h] at hs
      obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.mp hs.1
      have hjeq := hB.idx_eq_of_bid_eq hj0 hidxB (hs.2.2.1.symm.trans (hvB_surf.trans hBpid.symm))
      subst hjeq; exact hs.2.2.2.2
  have hslack : ∀ u v, slack N W (expandStep N st st.blossoms[idxB] tnB) u v = slack N W st u v :=
    expandStep_slack_eq hB hidxB hBz tnB
  have hB' := expandStep_blossomInv hB hidxB hBz hsurfB_all tnB
  have hT' := expandStep_treeInv hW hM hB hT hidxB hBz hsurfB_all htnB hoddB hBpid
  have hpot := expandStep_potential_lt hB hT hidxB hsurfB_all htnB hoddB hBpid hT'
  have h8 : (8 : ℤ) ^ k * M₀ ≤ (8 : ℤ) ^ (k + 1) * M₀ := by
    have : (8 : ℤ) ^ k ≤ (8 : ℤ) ^ (k + 1) := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℤ) < 8) k]
    exact mul_le_mul_of_nonneg_right this hM0_nn
  exact ⟨rfl, ⟨hM, hy_len, fun B' hB' => hz_nn B' (List.mem_filter.mp hB').1,
    fun u hu v hv hne => (hslack u v).symm ▸ hfeas u hu v hv hne,
    fun e he => (hslack e.1 e.2).trans (hM_tight e he),
    fun v hv => dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hy_div v hv),
    fun B' hB' => dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hz_div B' (List.mem_filter.mp hB').1),
    fun v hv => (hy_bd v hv).trans h8,
    fun B' hB' => (hz_bd B' (List.mem_filter.mp hB').1).trans h8,
    by change st.nextBid ≤ N + (k + 1); omega, hB', hT'⟩, hpot⟩

end PaperLib.Complexity.Edmonds
