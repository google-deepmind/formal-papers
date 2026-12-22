module

public import PaperLib.Computability.Complexity.EdmondsMatching.Hierarchy
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Edmonds' Maximum Weight Matching Algorithm: Grow (Case 2)

This module proves helper specifications for forest labels and invariant preservation plus strict
phase-potential progress for `growStep` (Case 2 of Edmonds' primal-dual blossom algorithm).

## Main results

* `PaperLib.Complexity.Edmonds.isUnlabeled_surfaceMate?_isSome`: under `TreeInv`, every unlabeled
  surface pseudonode has an external matching edge.
* `PaperLib.Complexity.Edmonds.growStep_inv`: `growStep` preserves `EdmondsInv` (advancing `k` to
  `k + 1`), preserves `st.matching` and `st.nextBid`, and strictly increases `phasePotential`.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
-/

public section

namespace PaperLib.Complexity.Edmonds
/-! ### Helper lemmas for `isEven`/`isOdd`/`isUnlabeled` and monotone filter lengths -/

theorem isUnlabeled_imp_treeNode?_eq_none {tree : List TreeNode} {p : ℕ}
    (h : isUnlabeled tree p = true) : treeNode? tree p = none := by
  simp_rw [isUnlabeled_eq] at h
  cases htn : treeNode? tree p with
  | none => rfl
  | some _ => simp [htn] at h

theorem exists_of_isEven {tree : List TreeNode} {p : ℕ} (h : isEven tree p = true) :
    ∃ tn ∈ tree, tn.pid = p ∧ tn.isOdd = false ∧ treeNode? tree p = some tn := by
  simp_rw [isEven_eq] at h
  cases htn : treeNode? tree p with
  | none => simp [htn] at h
  | some tn =>
    simp only [htn, Option.elim_some, Bool.not_eq_true'] at h
    have hp := List.find?_some htn
    exact ⟨tn, List.mem_of_find?_eq_some htn, beq_iff_eq.mp hp, h, rfl⟩

theorem exists_of_isOdd {tree : List TreeNode} {p : ℕ} (h : isOdd tree p = true) :
    ∃ tn ∈ tree, tn.pid = p ∧ tn.isOdd = true ∧ treeNode? tree p = some tn := by
  simp_rw [isOdd_eq] at h
  cases htn : treeNode? tree p with
  | none => simp [htn] at h
  | some tn =>
    simp only [htn, Option.elim_some] at h
    have hp := List.find?_some htn
    exact ⟨tn, List.mem_of_find?_eq_some htn, beq_iff_eq.mp hp, h, rfl⟩

theorem isEven_of_mem {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) {tn : TreeNode} (htn : tn ∈ st.tree) (hev : tn.isOdd = false) :
    isEven st.tree tn.pid = true := by
  simp_rw [isEven_eq]; rw [hT.treeNode?_eq_some_of_mem htn]; simp [hev]

theorem isOdd_of_mem {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) {tn : TreeNode} (htn : tn ∈ st.tree) (hodd : tn.isOdd = true) :
    isOdd st.tree tn.pid = true := by
  simp_rw [isOdd_eq]; rw [hT.treeNode?_eq_some_of_mem htn]; exact hodd

theorem filter_length_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    cases hp : p a
    · cases q a <;> simp <;> omega
    · rw [h a List.mem_cons_self hp]; simp; omega

theorem filter_length_lt_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hex : ∃ x ∈ l, p x = false ∧ q x = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := hex; cases hx
  | cons a t ih =>
    have ht : ∀ x ∈ t, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    obtain ⟨x, hx, hpx, hqx⟩ := hex
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [hpx, hqx]; simp; have := filter_length_le_of_imp t p q ht; omega
    · have iht := ih ht ⟨x, hxt, hpx, hqx⟩
      cases hp : p a
      · cases q a <;> simp <;> omega
      · rw [h a List.mem_cons_self hp]; simp; omega

/-- Every unlabeled surface pseudonode is externally matched under `TreeInv`. -/
theorem isUnlabeled_surfaceMate?_isSome {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) {p : ℕ} (hp : ∃ v < N, surface st.blossoms v = p)
    (hunl : isUnlabeled st.tree p = true) :
    ∃ r a b, surfaceMate? st.blossoms st.matching p = some (r, (a, b)) := by
  have hnone := isUnlabeled_imp_treeNode?_eq_none hunl
  have hnot_none : (surfaceMate? st.blossoms st.matching p).isNone = false := by
    rw [Bool.eq_false_iff]
    intro hisn
    obtain ⟨tn, htn, hpid, _⟩ := (hT.2.2.1 p hp).mp hisn
    have := hT.treeNode?_eq_some_of_mem htn
    rw [hpid, hnone] at this; cases this
  cases hm : surfaceMate? st.blossoms st.matching p with
  | none => simp [hm] at hnot_none
  | some val => exact ⟨val.1, val.2.1, val.2.2, rfl⟩

/-! ### Case 2: `growStep_inv` -/

/-- **Case 2 (Grow) Invariant and Progress**: adding a tight edge `(u, v)` from EVEN `p` to
UNLABELED `q` (externally matched via `(a, b)` to `r`) preserves `EdmondsInv` (with `k + 1`),
preserves `st.matching` and `st.nextBid`, and strictly increases `phasePotential`. -/
theorem growStep_inv {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st) (hk : k + 1 ≤ T)
    {u v r a b : ℕ} (hu : u < N) (hv : v < N) (hsk_uv : slack N W st u v = 0)
    (hp_even : isEven st.tree (surface st.blossoms u) = true)
    (hq_unl : isUnlabeled st.tree (surface st.blossoms v) = true)
    (hmate : surfaceMate? st.blossoms st.matching (surface st.blossoms v) = some (r, (a, b))) :
    let p := surface st.blossoms u
    let q := surface st.blossoms v
    let rootP := (treeNode? st.tree p).elim p TreeNode.root
    let st' := growStep st u v p q r a b rootP
    st'.matching = st.matching ∧
    st'.nextBid = st.nextBid ∧
    EdmondsInv N W T (k + 1) M₀ st' ∧
    phasePotential N st < phasePotential N st' := by
  dsimp only
  rcases hInv with ⟨hM, hy_len, hz_nn, hfeas, hM_tight, hy_div, hz_div, hy_bd, hz_bd,
    hnext, hB, hT⟩
  have hM0_nn : 0 ≤ M₀ := by
    have h0 := hy_bd 0 (by have := hW.1; omega)
    have hpow : (0 : ℤ) < (8 : ℤ) ^ k := by positivity
    nlinarith [abs_nonneg (st.y.getD 0 0)]
  set p := surface st.blossoms u
  set q := surface st.blossoms v
  obtain ⟨tp, htp_m, htp_pid, htp_even, htp_find⟩ := exists_of_isEven hp_even
  have hrootP : (treeNode? st.tree p).elim p TreeNode.root = tp.root := by rw [htp_find]; rfl
  have hq_none : treeNode? st.tree q = none := isUnlabeled_imp_treeNode?_eq_none hq_unl
  have hq_not_tree : ∀ tn ∈ st.tree, tn.pid ≠ q := fun tn htn hpid => by
    have := hT.treeNode?_eq_some_of_mem htn; rw [hpid, hq_none] at this; cases this
  obtain ⟨hab_M, ha_s, hb_s, hqr_ne⟩ :=
    (hB.surfaceMate?_eq_some_iff hM ⟨v, hv, rfl⟩ r a b).mp hmate
  have hqr_ne' : q ≠ r := hqr_ne
  have hab_lt : a < N ∧ b < N := by
    have hlt := hM.1 _ hab_M
    rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hlt; omega
    · rw [h1, h2] at hlt; omega
  have hab_sk : slack N W st b a = 0 := by
    have ht := hM_tight _ hab_M
    rcases canonEdge_mem_endpoints (a := a) (b := b) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at ht; exact (slack_comm hW st hab_lt.2 hab_lt.1).trans ht
    · rw [h1, h2] at ht; exact ht
  have hmate_r : surfaceMate? st.blossoms st.matching r = some (q, (b, a)) :=
    (hB.surfaceMate?_eq_some_iff hM ⟨b, hab_lt.2, hb_s⟩ q b a).mpr
      ⟨canonEdge_comm b a ▸ hab_M, hb_s, ha_s, hqr_ne.symm⟩
  -- Show `r` is also UNLABELED in `st.tree`:
  have hr_not_tree : ∀ tn ∈ st.tree, tn.pid ≠ r := by
    intro tr htr htr_pid
    cases hodd : tr.isOdd with
    | true =>
      obtain ⟨r', a', b', hm', tr', htr'_m, htr'_pid, _, _⟩ := hT.2.2.2.2.2.1 tr htr hodd
      rw [htr_pid, hmate_r] at hm'
      have hq_eq : q = r' := congrArg Prod.fst (Option.some.inj hm')
      exact hq_not_tree tr' htr'_m (htr'_pid.trans hq_eq.symm)
    | false =>
      cases hpar : tr.parent with
      | none =>
        have hexp := (hT.2.2.1 r ⟨b, hab_lt.2, hb_s⟩).mpr ⟨tr, htr, htr_pid, hpar⟩
        rw [hmate_r] at hexp; simp at hexp
      | some par =>
        obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, _, he1, he2, _, heM⟩ :=
          hT.2.2.2.2.1 tr htr par hpar
        have hM_par := heM hodd
        have hs1 : surface st.blossoms tr.parentEdge.1 = r := by
          rw [htr_pid, ← hb_s] at he1
          exact (hB.surface_eq_of_mem_surface hab_lt.2 he1).trans hb_s
        have hs2 : surface st.blossoms tr.parentEdge.2 = par := by
          obtain ⟨w, hw, hws⟩ := hT.2.1 tpar htpar_m
          rw [htpar_pid] at hws; rw [← hws] at he2 ⊢
          exact hB.surface_eq_of_mem_surface hw he2
        have hne_rp : r ≠ par := fun h => by
          have := hT.eq_of_pid_eq htr htpar_m (htr_pid.trans (h.trans htpar_pid.symm))
          subst this; rw [hodd] at htpar_odd; simp at htpar_odd
        have hm2 := (hB.surfaceMate?_eq_some_iff hM ⟨b, hab_lt.2, hb_s⟩ par
          tr.parentEdge.1 tr.parentEdge.2).mpr ⟨hM_par, hs1, hs2, hne_rp⟩
        have hq_eq : q = par := congrArg Prod.fst (Option.some.inj (hmate_r.symm.trans hm2))
        exact hq_not_tree tpar htpar_m (htpar_pid.trans hq_eq.symm)
  set st' := growStep st u v p q r a b ((treeNode? st.tree p).elim p TreeNode.root)
  set tnQ : TreeNode := ⟨q, true, some p, (v, u), tp.root⟩
  set tnR : TreeNode := ⟨r, false, some q, (b, a), tp.root⟩
  have htree'_eq : st'.tree = st.tree ++ [tnQ, tnR] := by
    dsimp only [st']; rw [growStep_eq]; dsimp only; rw [hrootP]
  have hT' : TreeInv N W st' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htree'_eq, List.map_append, List.nodup_append]
      refine ⟨hT.1, by simp [tnQ, tnR, hqr_ne'], fun x hx y hy hxy => ?_⟩
      subst hxy
      obtain ⟨tn, htn, rfl⟩ := List.mem_map.mp hx
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h
      · exact hq_not_tree tn htn h
      · exact hr_not_tree tn htn h
    · intro tn htn
      rw [htree'_eq, List.mem_append] at htn
      rcases htn with hold | hnew
      · exact hT.2.1 tn hold
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with rfl | rfl
        · exact ⟨v, hv, rfl⟩
        · exact ⟨b, hab_lt.2, hb_s⟩
    · intro x hx
      change (surfaceMate? st.blossoms st.matching x).isNone = true ↔ _
      rw [hT.2.2.1 x hx]
      constructor
      · rintro ⟨tn, htn, hpid, hpar⟩
        exact ⟨tn, htree'_eq ▸ List.mem_append_left _ htn, hpid, hpar⟩
      · rintro ⟨tn, htn, hpid, hpar⟩
        rw [htree'_eq, List.mem_append] at htn
        rcases htn with hold | hnew
        · exact ⟨tn, hold, hpid, hpar⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
          rcases hnew with rfl | rfl <;> cases hpar
    · intro tn htn hpar
      rw [htree'_eq, List.mem_append] at htn
      rcases htn with hold | hnew
      · exact hT.2.2.2.1 tn hold hpar
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with rfl | rfl <;> cases hpar
    · intro tn htn par hpar
      rw [htree'_eq, List.mem_append] at htn
      rcases htn with hold | hnew
      · obtain ⟨tpar, htpar_m, htpar_rest⟩ := hT.2.2.2.2.1 tn hold par hpar
        exact ⟨tpar, htree'_eq ▸ List.mem_append_left _ htpar_m, htpar_rest⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with rfl | rfl
        · have hpeq : par = p := Option.some.inj hpar.symm; subst hpeq
          exact ⟨tp, htree'_eq ▸ List.mem_append_left _ htp_m, htp_pid,
            by dsimp [tnQ]; simp [htp_even], rfl,
            hB.mem_membersOf_surface hv, hB.mem_membersOf_surface hu,
            (slack_comm hW st hv hu).trans hsk_uv, fun h => by cases h⟩
        · have hpeq : par = q := Option.some.inj hpar.symm; subst hpeq
          exact ⟨tnQ, htree'_eq ▸ List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl,
            by change b ∈ membersOf N st.blossoms r; rw [← hb_s]
               exact hB.mem_membersOf_surface hab_lt.2,
            by change a ∈ membersOf N st.blossoms (surface st.blossoms v); rw [← ha_s]
               exact hB.mem_membersOf_surface hab_lt.1,
            hab_sk, fun _ => canonEdge_comm b a ▸ hab_M⟩
    · intro tn htn hodd
      rw [htree'_eq, List.mem_append] at htn
      rcases htn with hold | hnew
      · obtain ⟨r', a', b', hm', tr', htr'_m, htr'_rest⟩ := hT.2.2.2.2.2.1 tn hold hodd
        exact ⟨r', a', b', hm', tr', htree'_eq ▸ List.mem_append_left _ htr'_m, htr'_rest⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with rfl | rfl
        · exact ⟨r, a, b, hmate, tnR,
            htree'_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
            rfl, rfl, rfl⟩
        · cases hodd
    · obtain ⟨rank, hrank⟩ := hT.2.2.2.2.2.2
      let S := (st.tree.map fun tn => rank tn.pid).sum
      let rank' : ℕ → ℕ := fun x => if x = r then S + 2 else if x = q then S + 1 else rank x
      have hle_S : ∀ tn ∈ st.tree, rank tn.pid ≤ S := fun tn htn =>
        List.le_sum_of_mem (List.mem_map.mpr ⟨tn, htn, rfl⟩)
      have hrank'_old : ∀ tn ∈ st.tree, rank' tn.pid = rank tn.pid := fun tn htn => by
        dsimp only [rank']
        simp [hr_not_tree tn htn, hq_not_tree tn htn]
      refine ⟨rank', fun tn htn par hpar => ?_⟩
      rw [htree'_eq, List.mem_append] at htn
      rcases htn with hold | hnew
      · obtain ⟨tpar, htpar_m, htpar_pid, _, _, _, _, _, _⟩ := hT.2.2.2.2.1 tn hold par hpar
        rw [← htpar_pid, hrank'_old tpar htpar_m, htpar_pid, hrank'_old tn hold]
        exact hrank tn hold par hpar
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with rfl | rfl
        · have hpeq : par = p := Option.some.inj hpar.symm; subst hpeq
          rw [← htp_pid, hrank'_old tp htp_m]
          have h1 := hle_S tp htp_m
          have h2 : rank' q = S + 1 := by dsimp [rank']; simp [hqr_ne']
          change rank tp.pid < rank' q; omega
        · have hpeq : par = q := Option.some.inj hpar.symm; subst hpeq
          have h1 : rank' q = S + 1 := by dsimp [rank']; simp [hqr_ne']
          have h2 : rank' r = S + 2 := by dsimp [rank']; simp
          change rank' q < rank' r; omega
  -- Phase potential strictly increases: `b < N` becomes newly EVEN (`surface b = r`)!
  have hmono_even : ∀ w, isEven st.tree (surface st.blossoms w) = true →
      isEven st'.tree (surface st'.blossoms w) = true := by
    intro w hw
    obtain ⟨tn, htn, hpid, hev, _⟩ := exists_of_isEven hw
    have htn' : tn ∈ st'.tree := htree'_eq ▸ List.mem_append_left _ htn
    change isEven st'.tree (surface st.blossoms w) = true
    rw [← hpid]; exact isEven_of_mem hT' htn' hev
  have heven_lt : evenVertexCount N st < evenVertexCount N st' := by
    refine filter_length_lt_of_imp (List.range N) _ _ (fun w _ => hmono_even w)
      ⟨b, List.mem_range.mpr hab_lt.2, ?_, ?_⟩
    · simp_rw [isEven_eq]
      have hnone : treeNode? st.tree (surface st.blossoms b) = none := by
        rw [hb_s, treeNode?_eq, List.find?_eq_none]
        intro tn htn hbeq; exact hr_not_tree tn htn (beq_iff_eq.mp hbeq)
      rw [hnone]; rfl
    · change isEven st'.tree (surface st.blossoms b) = true
      rw [hb_s]
      exact isEven_of_mem hT' (htree'_eq ▸ List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
  have hnonEven_le : nonEvenBlossomCount st' ≤ nonEvenBlossomCount st := by
    refine filter_length_le_of_imp st.blossoms _ _ fun B _ hB' => ?_
    cases hh : B.members.head? with
    | none => simp [hh] at hB'
    | some w =>
      simp only [hh, Bool.not_eq_true'] at hB' ⊢
      by_contra hne
      have hev : isEven st.tree (surface st.blossoms w) = true := by
        cases h : isEven st.tree (surface st.blossoms w) <;> simp_all
      have := hmono_even w hev
      rw [hB'] at this; cases this
  have hpot : phasePotential N st < phasePotential N st' := by
    simp_rw [phasePotential_eq]; omega
  have h8 : (8 : ℤ) ^ k * M₀ ≤ (8 : ℤ) ^ (k + 1) * M₀ := by
    have : (8 : ℤ) ^ k ≤ (8 : ℤ) ^ (k + 1) := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℤ) < 8) k]
    exact mul_le_mul_of_nonneg_right this hM0_nn
  exact ⟨rfl, rfl, ⟨hM, hy_len, hz_nn, hfeas, hM_tight,
    fun w hw => dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hy_div w hw),
    fun B hBm => dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hz_div B hBm),
    fun w hw => (hy_bd w hw).trans h8,
    fun B hBm => (hz_bd B hBm).trans h8,
    by change st.nextBid ≤ N + (k + 1); omega, hB, hT'⟩, hpot⟩


end PaperLib.Complexity.Edmonds
