module

public import PaperLib.Combinatorics.SimpleGraph.TotalEccentricity
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Tree Centers, Eccentricity Profiles, and Dankelmann's Total Eccentricity Formula

This module establishes the classical Jordan center dichotomy for finite trees and Dankelmann's
exact transmission identities for total eccentricity:

1. **Jordan center dichotomy (`SimpleGraph.IsTree.exists_center_singleton_or_adj_pair`)**: the
   center `T.center` of every finite tree `T` consists either of a single vertex `{p}`
   or of two adjacent vertices `{p, q}` with `T.Adj p q`.
2. **Eccentricity profile from the center**:
   `SimpleGraph.IsTree.toNat_eccent_eq_toNat_radius_add_sInf`,
   `SimpleGraph.IsTree.toNat_eccent_eq_of_center_eq_singleton`, and
   `SimpleGraph.IsTree.toNat_eccent_eq_of_center_eq_pair` express `(T.eccent v).toNat` as
   `(T.radius).toNat` plus the shortest distance from `v` to `T.center`.
3. **Dankelmann's transmission formulas**:
   `SimpleGraph.IsTree.totalEccentricity_eq_transmission_center` and
   `SimpleGraph.IsTree.two_mul_totalEccentricity_eq_transmission_center` express
   `T.totalEccentricity` in terms of `T.radius` and the transmissions of the center vertex or
   vertices.

## Main declarations

- `SimpleGraph.IsTree.dist_le_one_of_mem_center`
- `SimpleGraph.IsTree.exists_center_singleton_or_adj_pair`
- `SimpleGraph.IsTree.toNat_eccent_eq_toNat_radius_add_sInf`
- `SimpleGraph.IsTree.toNat_eccent_eq_of_center_eq_singleton`
- `SimpleGraph.IsTree.toNat_eccent_eq_of_center_eq_pair`
- `SimpleGraph.IsTree.totalEccentricity_eq_transmission_center`
- `SimpleGraph.IsTree.two_mul_totalEccentricity_eq_transmission_center`

## References

* Hamid Darabi, Yaser Alizadeh, Sandi Klavžar, Kinkar Chandra Das, *On the Relation Between
  Wiener Index and Eccentricity of a Graph*, arXiv:2103.02307 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

section TreeCenter

variable {V : Type*}

private lemma walk_snd_mem_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.snd ∈ p.support := by
  cases p <;> simp

private lemma takeUntil_snd_of_ne {G : SimpleGraph V} [DecidableEq V] {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) (huw : u ≠ w) :
    (p.takeUntil w hw).snd = p.snd := by
  cases p with
  | nil => simp at hw; exact (huw hw.symm).elim
  | cons hadj r => simp [Walk.takeUntil, huw]

private lemma dropUntil_cons_snd {G : SimpleGraph V} [DecidableEq V] {u m v : V}
    (hum : G.Adj u m) (r : G.Walk m v) :
    (Walk.cons hum r).dropUntil m (by simp) = r := by
  simp [Walk.dropUntil, hum.ne]

private lemma IsTree.dist_triangle' {T : SimpleGraph V} (hT : T.IsTree) (x y z : V) :
    T.dist x z ≤ T.dist x y + T.dist y z := by
  calc T.dist x z ≤ ((hT.uniquePath x y).append (hT.uniquePath y z)).length :=
        dist_le _
    _ = T.dist x y + T.dist y z := by
        rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]

private lemma IsTree.isPath_cons_of_snd_ne {T : SimpleGraph V} (hT : T.IsTree) {u m w : V}
    (hum : T.Adj u m) (q : T.Walk m w) (hq : q.IsPath)
    (hsnd : m ≠ w → q.snd ≠ u) :
    (Walk.cons hum q).IsPath := by
  classical
  rw [Walk.cons_isPath_iff]
  refine ⟨hq, fun hu ↦ ?_⟩
  rcases eq_or_ne m w with rfl | hne
  · rw [hT.uniquePath_eq_of_isPath hq, hT.uniquePath_self] at hu
    simp only [Walk.support_nil, List.mem_singleton] at hu
    exact hum.ne hu
  · have htake : (q.takeUntil u hu).IsPath := hq.takeUntil hu
    have htake_eq : q.takeUntil u hu = hT.uniquePath m u := hT.uniquePath_eq_of_isPath htake
    have hmu_eq : hT.uniquePath m u = (hum.symm).toWalk :=
      (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hum.ne.symm]))).symm
    have hsnd_take : (q.takeUntil u hu).snd = q.snd :=
      takeUntil_snd_of_ne q hu hum.ne.symm
    rw [htake_eq, hmu_eq] at hsnd_take
    exact hsnd hne hsnd_take.symm

private lemma IsTree.dist_add_one_eq_of_snd_ne {T : SimpleGraph V} (hT : T.IsTree) {u m w : V}
    (hum : T.Adj u m) (hsnd : m ≠ w → (hT.uniquePath m w).snd ≠ u) :
    T.dist u w = 1 + T.dist m w := by
  have hp : (Walk.cons hum (hT.uniquePath m w)).IsPath :=
    hT.isPath_cons_of_snd_ne hum (hT.uniquePath m w) (hT.uniquePath_isPath m w) hsnd
  have heq : Walk.cons hum (hT.uniquePath m w) = hT.uniquePath u w :=
    hT.uniquePath_eq_of_isPath hp
  rw [← hT.uniquePath_length_eq_dist u w, ← heq, Walk.length_cons,
    hT.uniquePath_length_eq_dist m w]
  omega

/-- In a finite tree `T`, any two vertices belonging to `T.center` are at distance at most `1`. -/
theorem IsTree.dist_le_one_of_mem_center [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {p q : V} (hp : p ∈ T.center) (hq : q ∈ T.center) : T.dist p q ≤ 1 := by
  classical
  by_contra! hgt
  let r : ℕ := (T.radius).toNat
  have hpr : (T.eccent p).toNat = r := congrArg ENat.toNat hp
  have hqr : (T.eccent q).toNat = r := congrArg ENat.toNat hq
  let pq : T.Walk p q := hT.uniquePath p q
  have hpq_len : 2 ≤ pq.length := by
    rw [hT.uniquePath_length_eq_dist]; exact hgt
  have hp_ne_q : p ≠ q := fun h ↦ by
    subst h
    have hnil : pq = .nil := hT.uniquePath_self p
    rw [hnil, Walk.length_nil] at hpq_len
    omega
  let m : V := pq.snd
  have hpm : T.Adj p m := pq.adj_snd (Walk.not_nil_of_ne hp_ne_q)
  have hpm_dist : T.dist p m = 1 := dist_eq_one_iff_adj.mpr hpm
  have hmq_dist : T.dist m q + 1 = T.dist p q := by
    have hsplit := hT.dist_add_dist_eq_of_mem_uniquePath_support
      (u := p) (v := m) (w := q) (walk_snd_mem_support pq)
    omega
  have hm_ne_q : m ≠ q := fun h ↦ by
    have h0 : T.dist m q = 0 := h ▸ dist_self
    omega
  have hbr_pm : T.IsBridge s(p, m) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hpm
  have hq_not_pm : q ∉ T.bridgeReachSet p m := by
    intro hq_pm
    have hd := hbr_pm.dist_eq_add_one_add_of_adj hpm hq_pm (T.self_mem_bridgeReachSet m p)
    rw [dist_self, add_zero, T.dist_comm (u := q) (v := m), T.dist_comm (u := q) (v := p)] at hd
    omega
  have hq_br : q ∈ T.bridgeReachSet m p :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_pm q).mpr hq_not_pm
  have hm_lt : ∀ w : V, T.dist m w < r := by
    intro w
    rcases eq_or_ne m w with rfl | hmw
    · rw [dist_self]
      have : 1 ≤ r := by
        rw [← hpr]
        calc 1 ≤ T.dist p q := by omega
          _ ≤ (T.eccent p).toNat := hT.connected.dist_le_toNat_eccent p q
      omega
    · by_cases hsnd_p : (hT.uniquePath m w).snd = p
      · have hw_br : w ∈ T.bridgeReachSet p m := by
          let mw : T.Walk m w := hT.uniquePath m w
          have hdrop : mw.dropUntil p (hsnd_p ▸ walk_snd_mem_support mw) = hT.uniquePath p w :=
            hT.uniquePath_eq_of_isPath
              ((hT.uniquePath_isPath m w).dropUntil (hsnd_p ▸ walk_snd_mem_support mw))
          have hm_not_pw : m ∉ (hT.uniquePath p w).support := by
            have hnodup : mw.support.Nodup := (hT.uniquePath_isPath m w).support_nodup
            cases hmw_eq : mw with
            | nil => exact (hmw rfl).elim
            | @cons _ p' _ hadj rest =>
              have hp_eq : p' = p := by simp [← hsnd_p, mw, hmw_eq]
              subst hp_eq
              simp only [hmw_eq, dropUntil_cons_snd] at hdrop
              rw [← hdrop]
              rw [hmw_eq, Walk.support_cons, List.nodup_cons] at hnodup
              exact hnodup.1
          rw [mem_bridgeReachSet]
          refine ⟨(hT.uniquePath p w).toDeleteEdges _ fun e he hmem ↦ ?_⟩
          rw [Set.mem_singleton_iff] at hmem
          subst hmem
          exact hm_not_pw (Walk.snd_mem_support_of_mem_edges (hT.uniquePath p w) he)
        have hwm := hbr_pm.dist_eq_add_one_add_of_adj hpm hw_br (T.self_mem_bridgeReachSet m p)
        have hwq := hbr_pm.dist_eq_add_one_add_of_adj hpm hw_br hq_br
        have hqw_le : T.dist q w ≤ r := hqr ▸ hT.connected.dist_le_toNat_eccent q w
        rw [dist_self, add_zero, T.dist_comm (u := w) (v := m)] at hwm
        rw [T.dist_comm (u := w) (v := q)] at hwq
        have hmq_pos : 1 ≤ T.dist m q := by
          have : 0 < T.dist m q := hT.connected.pos_dist_of_ne hm_ne_q
          omega
        omega
      · have hdpw : T.dist p w = 1 + T.dist m w :=
          hT.dist_add_one_eq_of_snd_ne hpm fun _ ↦ hsnd_p
        have hpw_le : T.dist p w ≤ r := hpr ▸ hT.connected.dist_le_toNat_eccent p w
        omega
  have hecc_m_lt : (T.eccent m).toNat < r := by
    obtain ⟨w, hw⟩ := hT.connected.exists_dist_eq_toNat_eccent m
    rw [← hw]
    exact hm_lt w
  have hr_le : r ≤ (T.eccent m).toNat := hT.connected.toNat_radius_le_toNat_eccent m
  omega

/-- **Jordan center dichotomy**: for every finite tree `T`, the center `T.center` is either
a singleton `{p}` or a pair `{p, q}` of adjacent vertices. -/
theorem IsTree.exists_center_singleton_or_adj_pair [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (∃ p : V, T.center = {p}) ∨ (∃ p q : V, T.Adj p q ∧ T.center = {p, q}) := by
  obtain ⟨p, hp_mem, _⟩ := hT.connected.exists_mem_center_toNat_eccent_eq
  by_cases hall : ∀ q ∈ T.center, q = p
  · left
    refine ⟨p, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ hp_mem⟩
  · push Not at hall
    obtain ⟨q, hq_mem, hqp⟩ := hall
    have hdist_le : T.dist p q ≤ 1 := hT.dist_le_one_of_mem_center hp_mem hq_mem
    have hadj : T.Adj p q := by
      rw [← dist_eq_one_iff_adj]
      have hpos : 0 < T.dist p q := hT.connected.pos_dist_of_ne (Ne.symm hqp)
      omega
    right
    refine ⟨p, q, hadj, ?_⟩
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hz_mem ↦ ?_, fun hz ↦ ?_⟩
    · by_contra! hne
      have hpz : T.Adj p z := by
        rw [← dist_eq_one_iff_adj]
        have hd1 := hT.dist_le_one_of_mem_center hp_mem hz_mem
        have hd2 := hT.connected.pos_dist_of_ne (Ne.symm hne.1)
        omega
      have hqz : T.Adj q z := by
        rw [← dist_eq_one_iff_adj]
        have hd1 := hT.dist_le_one_of_mem_center hq_mem hz_mem
        have hd2 := hT.connected.pos_dist_of_ne (Ne.symm hne.2)
        omega
      let hwalk : T.Walk p p := .cons hadj (.cons hqz (.cons hpz.symm .nil))
      have hcyc : hwalk.IsCycle := by
        simp [Walk.cons_isCycle_iff, hwalk, hadj.ne, hqz.ne, hpz.ne, hpz.ne.symm, hqp]
      exact hT.isAcyclic hwalk hcyc
    · rcases hz with rfl | rfl
      · exact hp_mem
      · exact hq_mem

/-- In a finite tree `T`, the eccentricity of any vertex `v` equals `T.radius` plus the shortest
distance from `v` to `T.center`. -/
theorem IsTree.toNat_eccent_eq_toNat_radius_add_sInf [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    (T.eccent v).toNat = (T.radius).toNat + sInf {d : ℕ | ∃ c ∈ T.center, T.dist v c = d} := by
  classical
  let S : Set ℕ := {d : ℕ | ∃ c ∈ T.center, T.dist v c = d}
  have hSne : S.Nonempty := by
    obtain ⟨c₀, hc₀, _⟩ := hT.connected.exists_mem_center_toNat_eccent_eq
    exact ⟨T.dist v c₀, c₀, hc₀, rfl⟩
  obtain ⟨c, hc_mem, hvc_eq⟩ := Nat.sInf_mem hSne
  have hcr : (T.eccent c).toNat = (T.radius).toNat := congrArg ENat.toNat hc_mem
  change (T.eccent v).toNat = (T.radius).toNat + sInf S
  rw [← hvc_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := hT.connected.exists_dist_eq_toNat_eccent v
    rw [← hw]
    have htri : T.dist v w ≤ T.dist v c + T.dist c w := hT.dist_triangle' v c w
    have hcw : T.dist c w ≤ (T.radius).toNat := hcr ▸ hT.connected.dist_le_toNat_eccent c w
    omega
  · rcases eq_or_ne v c with rfl | hvc_ne
    · rw [dist_self, add_zero]
      exact hT.connected.toNat_radius_le_toNat_eccent v
    · let cv : T.Walk c v := hT.uniquePath c v
      let u : V := cv.snd
      have hcu : T.Adj c u := cv.adj_snd (Walk.not_nil_of_ne (Ne.symm hvc_ne))
      have huv_dist : 1 + T.dist u v = T.dist c v := by
        have hsplit := hT.dist_add_dist_eq_of_mem_uniquePath_support
          (u := c) (v := u) (w := v) (walk_snd_mem_support cv)
        rw [dist_eq_one_iff_adj.mpr hcu] at hsplit
        exact hsplit
      have hu_not_center : u ∉ T.center := by
        intro hu_mem
        have hle : sInf S ≤ T.dist v u := Nat.sInf_le ⟨u, hu_mem, rfl⟩
        rw [← hvc_eq, T.dist_comm (u := v) (v := u), T.dist_comm (u := v) (v := c)] at hle
        omega
      have hu_gt : (T.radius).toNat + 1 ≤ (T.eccent u).toNat := by
        have hge := hT.connected.toNat_radius_le_toNat_eccent u
        have hne_r : (T.eccent u).toNat ≠ (T.radius).toNat := by
          intro heq
          apply hu_not_center
          change T.eccent u = T.radius
          rw [← hT.connected.coe_toNat_eccent u, ← hT.connected.coe_toNat_radius, heq]
        omega
      obtain ⟨w, hw⟩ := hT.connected.exists_dist_eq_toNat_eccent u
      have hbr_cu : T.IsBridge s(c, u) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hcu
      have hbr_uc : T.IsBridge s(u, c) := by rwa [Sym2.eq_swap]
      have hv_br : v ∈ T.bridgeReachSet u c := by
        have hdrop : cv.dropUntil u (walk_snd_mem_support cv) = hT.uniquePath u v :=
          hT.uniquePath_eq_of_isPath
            ((hT.uniquePath_isPath c v).dropUntil (walk_snd_mem_support cv))
        have hc_not_uv : c ∉ (hT.uniquePath u v).support := by
          have hnodup : cv.support.Nodup := (hT.uniquePath_isPath c v).support_nodup
          cases hcv_eq : cv with
          | nil => exact (hvc_ne rfl).elim
          | @cons _ u' _ hadj rest =>
            have hu_eq : u = u' := by simp [u, hcv_eq]
            subst hu_eq
            simp only [hcv_eq, dropUntil_cons_snd] at hdrop
            rw [← hdrop]
            rw [hcv_eq, Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1
        rw [mem_bridgeReachSet]
        refine ⟨(hT.uniquePath u v).toDeleteEdges _ fun e he hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        exact hc_not_uv (Walk.snd_mem_support_of_mem_edges (hT.uniquePath u v) he)
      have hw_not_uc : w ∉ T.bridgeReachSet u c := by
        intro hw_uc
        have hcw_eq := hbr_cu.dist_eq_add_one_add_of_adj hcu (T.self_mem_bridgeReachSet c u) hw_uc
        rw [dist_self, zero_add] at hcw_eq
        have hcw_le : T.dist c w ≤ (T.radius).toNat := hcr ▸ hT.connected.dist_le_toNat_eccent c w
        omega
      have hw_br : w ∈ T.bridgeReachSet c u :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_uc w).mpr hw_not_uc
      have hvw_dist := hbr_uc.dist_eq_add_one_add_of_adj hcu.symm hv_br hw_br
      have huw_dist :=
        hbr_uc.dist_eq_add_one_add_of_adj hcu.symm (T.self_mem_bridgeReachSet u c) hw_br
      rw [dist_self, zero_add] at huw_dist
      have hvw_le : T.dist v w ≤ (T.eccent v).toNat := hT.connected.dist_le_toNat_eccent v w
      rw [T.dist_comm (u := v) (v := u), T.dist_comm (u := v) (v := c)] at *
      omega

/-- In a finite tree `T` with singleton center `{p}`, every vertex `v` has eccentricity
`(T.radius).toNat + T.dist v p`. -/
theorem IsTree.toNat_eccent_eq_of_center_eq_singleton [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {p : V} (hp : T.center = {p}) (v : V) :
    (T.eccent v).toNat = (T.radius).toNat + T.dist v p := by
  rw [hT.toNat_eccent_eq_toNat_radius_add_sInf v]
  congr 1
  have hset : {d : ℕ | ∃ c ∈ T.center, T.dist v c = d} = {T.dist v p} := by
    ext d
    simp [hp, eq_comm]
  rw [hset, csInf_singleton]

/-- In a finite tree `T` with two-vertex center `{p, q}`, every vertex `v` has eccentricity
`(T.radius).toNat + min (T.dist v p) (T.dist v q)`. -/
theorem IsTree.toNat_eccent_eq_of_center_eq_pair [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {p q : V} (hpq : T.center = {p, q}) (v : V) :
    (T.eccent v).toNat = (T.radius).toNat + min (T.dist v p) (T.dist v q) := by
  rw [hT.toNat_eccent_eq_toNat_radius_add_sInf v]
  congr 1
  let S : Set ℕ := {d : ℕ | ∃ c ∈ T.center, T.dist v c = d}
  have hSne : S.Nonempty := ⟨T.dist v p, p, by simp [hpq], rfl⟩
  refine le_antisymm ?_ ?_
  · apply Nat.sInf_le
    rcases le_total (T.dist v p) (T.dist v q) with hle | hle
    · rw [min_eq_left hle]; exact ⟨p, by simp [hpq], rfl⟩
    · rw [min_eq_right hle]; exact ⟨q, by simp [hpq], rfl⟩
  · refine le_csInf hSne ?_
    rintro d ⟨c, hc, rfl⟩
    rw [hpq] at hc
    rcases Set.mem_insert_iff.mp hc with rfl | hc'
    · exact min_le_left _ _
    · rw [Set.mem_singleton_iff.mp hc']
      exact min_le_right _ _

/-- **Dankelmann's formula (unicentral case)**: if `T` is a finite tree with singleton center `{p}`,
then `ε(T) = Tr_T(p) + |V| * rad(T)`. -/
theorem IsTree.totalEccentricity_eq_transmission_center [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {p : V} (hp : T.center = {p}) :
    T.totalEccentricity = T.transmission p + Fintype.card V * (T.radius).toNat := by
  rw [totalEccentricity_def, transmission_def]
  simp_rw [hT.toNat_eccent_eq_of_center_eq_singleton hp]
  have hcomm : ∀ v : V, T.dist v p = T.dist p v := fun v ↦ T.dist_comm (u := v) (v := p)
  simp_rw [hcomm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, add_comm]

/-- **Dankelmann's formula (bicentral case)**: if `T` is a finite tree with adjacent center
`{p, q}`, then `2 * ε(T) + |V| = Tr_T(p) + Tr_T(q) + 2 * |V| * rad(T)`. -/
theorem IsTree.two_mul_totalEccentricity_eq_transmission_center [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {p q : V} (hadj : T.Adj p q) (hpq : T.center = {p, q}) :
    2 * T.totalEccentricity + Fintype.card V =
      T.transmission p + T.transmission q + 2 * Fintype.card V * (T.radius).toNat := by
  have hbr : T.IsBridge s(p, q) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hmin_add : ∀ v : V, 2 * min (T.dist v p) (T.dist v q) + 1 = T.dist p v + T.dist q v := by
    intro v
    rw [T.dist_comm (u := p) (v := v), T.dist_comm (u := q) (v := v)]
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p q v
      with hvp | hvq
    · have hd := hbr.dist_eq_add_one_add_of_adj hadj hvp (T.self_mem_bridgeReachSet q p)
      rw [dist_self, add_zero] at hd
      omega
    · have hd := hbr.dist_eq_add_one_add_of_adj hadj (T.self_mem_bridgeReachSet p q) hvq
      rw [dist_self, zero_add, T.dist_comm (u := p) (v := v),
        T.dist_comm (u := q) (v := v)] at hd
      omega
  have hsum_v : ∀ v : V, 2 * (T.eccent v).toNat + 1 =
      T.dist p v + T.dist q v + 2 * (T.radius).toNat := by
    intro v
    rw [hT.toNat_eccent_eq_of_center_eq_pair hpq v]
    have hm := hmin_add v
    omega
  rw [totalEccentricity_def, transmission_def, transmission_def]
  have h1 : 2 * (∑ v : V, (T.eccent v).toNat) + Fintype.card V =
      ∑ v : V, (2 * (T.eccent v).toNat + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  rw [h1]
  simp_rw [hsum_v]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  ring

end TreeCenter

end SimpleGraph
