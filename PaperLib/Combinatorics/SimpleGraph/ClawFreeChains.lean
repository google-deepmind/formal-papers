module

public import PaperLib.Combinatorics.SimpleGraph.ClawFreeUnits
public import PaperLib.Combinatorics.SimpleGraph.DiamondNecklace

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Diamond-Necklace Classification and Maximal Diamond Chains in Claw-Free Cubic Graphs

Establishes the global chain and necklace structure of the unit decomposition of connected
claw-free $3$-regular graphs $G \not\cong K_4$ built on `SimpleGraph.triangleEdgeSubgraph` and
`SimpleGraph.triangleUnitGraph`.

## Main declarations

- `SimpleGraph.exists_iso_diamondNecklace_of_forall_isDiamondUnit`: if every unit of a connected
  claw-free $3$-regular graph is a diamond unit, then the graph is isomorphic to a diamond-necklace
  `diamondNecklace m` with `m ≥ 2`.
- `SimpleGraph.exists_maximal_diamondChain_of_diamond`: when at least one triangle unit exists,
  every diamond unit extends to a maximal diamond chain attached at its two ends to distinct
  vertices of triangle units, with every neighbor of the chain lying in the chain or its two
  boundary triangle units.
- `SimpleGraph.exists_nonCut_triangleUnit_or_looping_diamondChain`: when at least one triangle
  unit exists, either there is a non-cut triangle unit of `G.triangleUnitGraph`, or there is a
  maximal diamond chain whose two endpoints attach to distinct vertices of a single triangle unit
  and whose removal leaves `G.triangleUnitGraph` connected.
-/

public section

namespace SimpleGraph

section PrivateHelpers

private lemma walk_lift_induce {U : Type*} {K : SimpleGraph U} {S : Set U}
    {u v : U} (p : K.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) :
    (K.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hab p' ih =>
    have ha : a ∈ S := hp a (Walk.start_mem_support _)
    have hp' : ∀ w ∈ p'.support, w ∈ S := fun w hw ↦ hp w (by simp [hw])
    have hadj : (K.induce S).Adj ⟨a, ha⟩ ⟨b, hp' b p'.start_mem_support⟩ := hab
    exact hadj.reachable.trans (ih hp')

private lemma ncard_three_set {V : Type*} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set V).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
    Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]

private lemma neighborSet_eq_triple_of_reg3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {v a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) :
    G.neighborSet v = {a, b, c} := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact (Set.eq_of_subset_of_ncard_le hsub
    (by rw [G.ncard_neighborSet v, hreg v, ncard_three_set hab hac hbc])
    (Set.toFinite _)).symm

private lemma walk_stays_in_closed_set {V : Type*} {H : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S) {u v : V} (p : H.Walk u v) (hu : u ∈ S) :
    v ∈ S := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

private lemma mem_supp_eq {V : Type*} {H : SimpleGraph V} {u : V} {C : H.ConnectedComponent}
    (h : u ∈ C.supp) : H.connectedComponentMk u = C := by
  rwa [ConnectedComponent.mem_supp_iff] at h

private lemma self_mem_supp {V : Type*} {H : SimpleGraph V} (u : V) :
    u ∈ (H.connectedComponentMk u).supp := by
  rw [ConnectedComponent.mem_supp_iff]

private lemma iterate_comp_invol_ne {α : Type*} (f g : α → α)
    (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hfn : ∀ x, f x ≠ x) (hgn : ∀ x, g x ≠ x) (x : α) (n : ℕ) :
    (f ∘ g)^[n] x ≠ f x := by
  let s := f ∘ g
  let t := g ∘ f
  have hts : ∀ k y, t^[k] (s^[k] y) = y := fun k ↦ by
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have h1 : t (s (s^[k] y)) = s^[k] y := by
        change g (f (f (g (s^[k] y)))) = s^[k] y
        rw [hf, hg]
      rw [h1, ih]
  have hconj : ∀ k y, f (s^[k] y) = t^[k] (f y) := fun k ↦ by
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      change f (f (g (s^[k] y))) = g (f (f (s^[k] y)))
      rw [hf, hf]
  intro heq
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : f (s^[k] x) = s^[k] x := by
      rw [hconj k x, ← heq, show 2 * k = k + k by omega, Function.iterate_add_apply, hts]
    exact hfn (s^[k] x) h1
  · have h1 : f (s^[k] x) = f (g (s^[k] x)) := by
      rw [hconj k x, ← heq, show 2 * k + 1 = k + (k + 1) by omega, Function.iterate_add_apply,
        hts, Function.iterate_succ_apply']
      rfl
    exact hgn (s^[k] x) (hf.injective h1).symm

private lemma exists_minimal_period {α : Type*} [Finite α] (s : α → α)
    (hs : Function.Injective s) (x : α) :
    ∃ m : ℕ, 0 < m ∧ s^[m] x = x ∧ ∀ i j : ℕ, i < j → j < m → s^[i] x ≠ s^[j] x := by
  classical
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ s^[n] x)
  have hex : ∃ m : ℕ, 0 < m ∧ s^[m] x = x := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, Nat.sub_pos_of_lt hlt, hs.iterate a ?_⟩
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hfab]
    · refine ⟨a - b, Nat.sub_pos_of_lt hgt, hs.iterate b ?_⟩
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, hfab]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i j hij hjm hEq ↦ ?_⟩
  have hper : s^[j - i] x = x := hs.iterate i (by
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, hEq])
  exact Nat.find_min hex (show j - i < Nat.find hex by omega) ⟨Nat.sub_pos_of_lt hij, hper⟩

private lemma diamondUnit_portal_data {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    {C : G.triangleEdgeSubgraph.ConnectedComponent} (hD : G.IsDiamondUnit C.supp)
    {x : V} (hxC : x ∈ C.supp) (hxp : G.IsClawFreePortal x) :
    ∃ y a b : V, x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ a ≠ b ∧
      C.supp = {x, y, a, b} ∧ ¬ G.Adj x y ∧
      G.Adj x a ∧ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b ∧ G.Adj a b ∧
      G.IsClawFreePortal y ∧
      (∀ z ∈ C.supp, G.IsClawFreePortal z ↔ z = x ∨ z = y) := by
  obtain ⟨p, q, a, b, hpq, hpa, hpb, hqa, hqb, hab, hC, hnpq,
    hpa', hpb', hqa', hqb', hab'⟩ := isDiamondUnit_iff.mp hD
  have hspec := diamondUnit_portals_spec hcf hreg hpq hpa hpb hqa hqb hab hC hnpq
    hpa' hpb' hqa' hqb' hab'
  have hp_port : G.IsClawFreePortal p := by
    obtain ⟨p', ⟨hp'1, hp'2, _⟩, _⟩ := hspec.2.2.1
    exact isClawFreePortal_iff.mpr ⟨p', by rw [mem_supp_eq (by rw [hC]; simp)]; exact hp'1, hp'2⟩
  have hq_port : G.IsClawFreePortal q := by
    obtain ⟨q', ⟨hq'1, hq'2, _⟩, _⟩ := hspec.2.2.2.1
    exact isClawFreePortal_iff.mpr ⟨q', by rw [mem_supp_eq (by rw [hC]; simp)]; exact hq'1, hq'2⟩
  have ha_nport : ¬ G.IsClawFreePortal a := by
    intro h
    obtain ⟨y, hy1, hy2⟩ := isClawFreePortal_iff.mp h
    rw [mem_supp_eq (by rw [hC]; simp)] at hy1
    have hy3 : y ∈ ({p, q, b} : Set V) := hspec.1 ▸ hy2
    exact hy1 (by rw [hC]; rcases hy3 with rfl | rfl | rfl <;> simp)
  have hb_nport : ¬ G.IsClawFreePortal b := by
    intro h
    obtain ⟨y, hy1, hy2⟩ := isClawFreePortal_iff.mp h
    rw [mem_supp_eq (by rw [hC]; simp)] at hy1
    have hy3 : y ∈ ({p, q, a} : Set V) := hspec.2.1 ▸ hy2
    exact hy1 (by rw [hC]; rcases hy3 with rfl | rfl | rfl <;> simp)
  have hport_iff : ∀ z ∈ C.supp, G.IsClawFreePortal z ↔ z = p ∨ z = q := by
    intro z hz
    rw [hC] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp [hp_port, hq_port, ha_nport, hb_nport, hpa.symm, hpb.symm, hqa.symm, hqb.symm]
  have hx_mem : x ∈ ({p, q, a, b} : Set V) := hC ▸ hxC
  rcases hx_mem with rfl | rfl | rfl | rfl
  · exact ⟨q, a, b, hpq, hpa, hpb, hqa, hqb, hab, hC, hnpq, hpa', hpb', hqa', hqb', hab',
      hq_port, hport_iff⟩
  · refine ⟨p, a, b, hpq.symm, hqa, hqb, hpa, hpb, hab, ?_, fun h ↦ hnpq h.symm,
      hqa', hqb', hpa', hpb', hab', hp_port, fun z hz ↦ (hport_iff z hz).trans or_comm⟩
    rw [hC]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · exact absurd hxp ha_nport
  · exact absurd hxp hb_nport

private lemma existsUnique_ext_of_diamond {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    {x : V} (hD : G.IsDiamondUnit (G.triangleEdgeSubgraph.connectedComponentMk x).supp)
    (hx : G.IsClawFreePortal x) :
    ∃! y, y ∉ (G.triangleEdgeSubgraph.connectedComponentMk x).supp ∧ G.Adj x y := by
  obtain ⟨y, a, b, hxy, hxa, hxb, hya, hyb, hab, hC, hnxy, hxa', hxb', hya', hyb', hab', _⟩ :=
    diamondUnit_portal_data hcf hreg hD (self_mem_supp x) hx
  have hspec := diamondUnit_portals_spec hcf hreg hxy hxa hxb hya hyb hab hC hnxy
    hxa' hxb' hya' hyb' hab'
  obtain ⟨p', ⟨hp'1, hp'2, _⟩, huniq⟩ := hspec.2.2.1
  refine ⟨p', ⟨hp'1, hp'2⟩, fun z ⟨hz1, hz2⟩ ↦ huniq z ⟨hz1, hz2, ?_⟩⟩
  exact neighborSet_eq_triple_of_reg3 hreg hab
    (fun h ↦ hz1 (by rw [hC]; simp [h])) (fun h ↦ hz1 (by rw [hC]; simp [h])) hxa' hxb' hz2

private lemma walk_adj_support_getElem {U : Type*} {K : SimpleGraph U} {u v : U}
    (p : K.Walk u v) (i : ℕ) (hi : i + 1 < p.support.length) :
    K.Adj p.support[i] p.support[i + 1] := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons a b c hab p' ih =>
    cases i with
    | zero =>
      simp only [Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      cases p' <;> exact hab
    | succ k =>
      simp only [Walk.support_cons, List.getElem_cons_succ]
      exact ih k (by simpa using hi)

private lemma not_mem_support_of_isPath_of_boundary_singleton {U : Type*} {K : SimpleGraph U}
    {u v b : U} {p : K.Walk u v} (hp : p.IsPath) {S : Set U} (hu : u ∉ S) (hv : v ∉ S)
    (hbd : ∀ x ∈ S, ∀ y ∉ S, K.Adj x y → y ∈ p.support → y = b) :
    ∀ x ∈ p.support, x ∉ S := by
  classical
  intro x hx hxS
  have hnodup : p.support.Nodup := hp.support_nodup
  have hlen : 0 < p.support.length := by simp
  have h0 : p.support[0]'hlen = u := by simp
  have hlast : p.support[p.support.length - 1]'(Nat.sub_lt hlen (by omega)) = v := by
    have h1 : p.support.getLast (List.ne_nil_of_length_pos hlen) = v := Walk.getLast_support p
    rwa [List.getLast_eq_getElem] at h1
  let idxSet : Finset (Fin p.support.length) := Finset.univ.filter fun i ↦ p.support[i.val] ∈ S
  have hidx_ne : idxSet.Nonempty := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩⟩
  let t₁ : Fin p.support.length := idxSet.min' hidx_ne
  let t₂ : Fin p.support.length := idxSet.max' hidx_ne
  have ht₁_mem : p.support[t₁.val] ∈ S := (Finset.mem_filter.mp (Finset.min'_mem idxSet hidx_ne)).2
  have ht₂_mem : p.support[t₂.val] ∈ S := (Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)).2
  have ht₁_pos : 0 < t₁.val := by
    by_contra h
    have heq : t₁.val = 0 := by omega
    have hmem0 : p.support[0]'hlen ∈ S := by convert ht₁_mem using 2; exact heq.symm
    exact hu (h0 ▸ hmem0)
  have ht₂_lt : t₂.val + 1 < p.support.length := by
    by_contra h
    have heq : t₂.val = p.support.length - 1 := by omega
    have hmemL : p.support[p.support.length - 1]'(Nat.sub_lt hlen (by omega)) ∈ S := by
      convert ht₂_mem using 2; exact heq.symm
    exact hv (hlast ▸ hmemL)
  have ht₁_prev_not : p.support[t₁.val - 1]'(by omega) ∉ S := fun hmem ↦ by
    have hle : t₁ ≤ ⟨t₁.val - 1, by omega⟩ :=
      Finset.min'_le idxSet ⟨t₁.val - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have hval : t₁.val ≤ t₁.val - 1 := hle
    omega
  have ht₂_next_not : p.support[t₂.val + 1]'ht₂_lt ∉ S := fun hmem ↦ by
    have hle : ⟨t₂.val + 1, ht₂_lt⟩ ≤ t₂ :=
      Finset.le_max' idxSet ⟨t₂.val + 1, ht₂_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have hval : t₂.val + 1 ≤ t₂.val := hle
    omega
  have hadj₁ : K.Adj p.support[t₁.val] (p.support[t₁.val - 1]'(by omega)) := by
    have h := walk_adj_support_getElem p (t₁.val - 1) (by omega)
    have hidx : t₁.val - 1 + 1 = t₁.val := by omega
    exact (by convert h using 2; exact hidx.symm : K.Adj (p.support[t₁.val - 1]'(by omega))
      p.support[t₁.val]).symm
  have hadj₂ : K.Adj p.support[t₂.val] (p.support[t₂.val + 1]'ht₂_lt) :=
    walk_adj_support_getElem p t₂.val ht₂_lt
  have hb₁ : p.support[t₁.val - 1]'(by omega) = b :=
    hbd _ ht₁_mem _ ht₁_prev_not hadj₁ (List.getElem_mem (by omega))
  have hb₂ : p.support[t₂.val + 1]'ht₂_lt = b :=
    hbd _ ht₂_mem _ ht₂_next_not hadj₂ (List.getElem_mem ht₂_lt)
  have ht₁_le_t₂ : t₁.val ≤ t₂.val :=
    Finset.min'_le idxSet t₂ (Finset.max'_mem idxSet hidx_ne)
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
    (a₁ := ⟨t₁.val - 1, by omega⟩) (a₂ := ⟨t₂.val + 1, ht₂_lt⟩) (hb₁.trans hb₂.symm)
  have hval := congrArg Fin.val hinj
  dsimp at hval
  omega

end PrivateHelpers

/-! ### 1. Diamond-Necklace Classification -/

section DiamondNecklaceClassification

/-- If every component of `G.triangleEdgeSubgraph` in a connected claw-free $3$-regular graph is a
diamond unit, then there are at least two components and `G` is isomorphic to the diamond-necklace
on that number of units. -/
theorem exists_iso_diamondNecklace_of_forall_isDiamondUnit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    [Fintype G.triangleEdgeSubgraph.ConnectedComponent]
    (hD : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent, G.IsDiamondUnit C.supp) :
    2 ≤ Fintype.card G.triangleEdgeSubgraph.ConnectedComponent ∧
    Nonempty (G ≃g diamondNecklace (Fintype.card G.triangleEdgeSubgraph.ConnectedComponent)) := by
  classical
  let P := {x : V // G.IsClawFreePortal x}
  have hother_ex : ∀ x : P, ∃ y : P,
      y.val ∈ (G.triangleEdgeSubgraph.connectedComponentMk x.val).supp ∧
      y.val ≠ x.val ∧ ¬ G.Adj x.val y.val := fun x ↦ by
    obtain ⟨y, _, _, hxy, _, _, _, _, _, hC, hnxy, _, _, _, _, _, hyp, _⟩ :=
      diamondUnit_portal_data hcf hreg (hD _) (self_mem_supp x.val) x.property
    exact ⟨⟨y, hyp⟩, by rw [hC]; simp, hxy.symm, hnxy⟩
  let other : P → P := fun x ↦ Classical.choose (hother_ex x)
  have hother_spec : ∀ x : P, (other x).val ∈
      (G.triangleEdgeSubgraph.connectedComponentMk x.val).supp ∧
      (other x).val ≠ x.val ∧ ¬ G.Adj x.val (other x).val :=
          fun x ↦ Classical.choose_spec (hother_ex x)
  have hother_comp : ∀ x : P, G.triangleEdgeSubgraph.connectedComponentMk (other x).val =
      G.triangleEdgeSubgraph.connectedComponentMk x.val := fun x ↦ mem_supp_eq (hother_spec x).1
  have hother_uniq : ∀ x y : P,
      y.val ∈ (G.triangleEdgeSubgraph.connectedComponentMk x.val).supp → y ≠ x → y = other x := by
    intro x y hyC hne
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hport⟩ :=
      diamondUnit_portal_data hcf hreg (hD _) (self_mem_supp x.val) x.property
    have h1 := ((hport y.val hyC).mp y.property).resolve_left (fun h ↦ hne (Subtype.ext h))
    have h2 := ((hport (other x).val (hother_spec x).1).mp (other x).property).resolve_left
      (hother_spec x).2.1
    exact Subtype.ext (h1.trans h2.symm)
  have hother_invol : Function.Involutive other := fun x ↦
    (hother_uniq (other x) x (by rw [hother_comp x]; exact self_mem_supp x.val)
      (fun h ↦ (hother_spec x).2.1 (congrArg Subtype.val h).symm)).symm
  have hext_ex : ∀ x : P, ∃ y : P,
      y.val ∉ (G.triangleEdgeSubgraph.connectedComponentMk x.val).supp ∧ G.Adj x.val y.val :=
          fun x ↦ by
    obtain ⟨y, ⟨hy1, hy2⟩, _⟩ := existsUnique_ext_of_diamond hcf hreg (hD _) x.property
    exact ⟨⟨y, (externalNeighbor_isClawFreePortal hy1 hy2).1⟩, hy1, hy2⟩
  let ext : P → P := fun x ↦ Classical.choose (hext_ex x)
  have hext_spec : ∀ x : P, (ext x).val ∉ (G.triangleEdgeSubgraph.connectedComponentMk x.val).supp ∧
      G.Adj x.val (ext x).val := fun x ↦ Classical.choose_spec (hext_ex x)
  have hext_uniq : ∀ x : P, ∀ y : V,
      y ∉ (G.triangleEdgeSubgraph.connectedComponentMk x.val).supp → G.Adj x.val y →
        y = (ext x).val := by
    intro x y hy1 hy2
    obtain ⟨_, _, huniq⟩ := existsUnique_ext_of_diamond hcf hreg (hD _) x.property
    exact (huniq y ⟨hy1, hy2⟩).trans (huniq (ext x).val (hext_spec x)).symm
  have hext_invol : Function.Involutive ext := fun x ↦
    Subtype.ext (hext_uniq (ext x) x.val
      (externalNeighbor_isClawFreePortal (hext_spec x).1 (hext_spec x).2).2
      (hext_spec x).2.symm).symm
  let step : P → P := other ∘ ext
  have hstep_inj : Function.Injective step := hother_invol.injective.comp hext_invol.injective
  have hother_ne : ∀ x : P, other x ≠ x := fun x h ↦ (hother_spec x).2.1 (congrArg Subtype.val h)
  have hext_ne : ∀ x : P, ext x ≠ x := fun x h ↦
    (hext_spec x).1 (by rw [congrArg Subtype.val h]; exact self_mem_supp x.val)
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨p₀, q₀, a₀, b₀, hpq₀, hpa₀, hpb₀, hqa₀, hqb₀, hab₀, hC₀, hnpq₀,
    hpa₀', hpb₀', hqa₀', hqb₀', hab₀'⟩ :=
      isDiamondUnit_iff.mp (hD (G.triangleEdgeSubgraph.connectedComponentMk v₀))
  have hp₀_port : G.IsClawFreePortal p₀ := by
    obtain ⟨p', ⟨hp'1, hp'2, _⟩, _⟩ := (diamondUnit_portals_spec hcf hreg hpq₀ hpa₀ hpb₀ hqa₀ hqb₀
      hab₀ hC₀ hnpq₀ hpa₀' hpb₀' hqa₀' hqb₀' hab₀').2.2.1
    exact isClawFreePortal_iff.mpr ⟨p', by rw [mem_supp_eq (by rw [hC₀]; simp)]; exact hp'1, hp'2⟩
  let x₀ : P := ⟨p₀, hp₀_port⟩
  obtain ⟨m, hmpos, hmper, hmdist⟩ := exists_minimal_period step hstep_inj x₀
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1, Function.iterate_one] at hmper
    have h1 : ext x₀ = other x₀ := by
      have := congrArg other hmper; simpa [step, hother_invol _] using this
    exact (hext_spec x₀).1 (by rw [congrArg Subtype.val h1]; exact (hother_spec x₀).1)
  have hcomp_inj : Function.Injective
      (fun i : Fin m ↦ G.triangleEdgeSubgraph.connectedComponentMk (step^[i.val] x₀).val) := by
    intro i j hij
    by_contra hne
    suffices ∀ a b : Fin m, a.val < b.val →
        G.triangleEdgeSubgraph.connectedComponentMk (step^[a.val] x₀).val ≠
        G.triangleEdgeSubgraph.connectedComponentMk (step^[b.val] x₀).val by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact this i j hlt hij
      · exact this j i hgt hij.symm
    intro a b hab hce
    have hmem : (step^[b.val] x₀).val ∈
        (G.triangleEdgeSubgraph.connectedComponentMk (step^[a.val] x₀).val).supp := by
      rw [ConnectedComponent.mem_supp_iff]; exact hce.symm
    have heq_other : step^[b.val] x₀ = other (step^[a.val] x₀) :=
      hother_uniq _ _ hmem (hmdist a.val b.val hab b.isLt).symm
    have hshift : step^[b.val - a.val] (step^[a.val] x₀) = other (step^[a.val] x₀) := by
      rw [← Function.iterate_add_apply, show b.val - a.val + a.val = b.val by omega, heq_other]
    exact iterate_comp_invol_ne other ext hother_invol hext_invol hother_ne hext_ne
      (step^[a.val] x₀) (b.val - a.val) hshift
  have hmod : ∀ n : ℕ, step^[n % m] x₀ = step^[n] x₀ := fun n ↦ by
    have hmul : ∀ k : ℕ, step^[k * m] x₀ = x₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hmper, ih]
    calc step^[n % m] x₀ = step^[n % m] (step^[n / m * m] x₀) := by rw [hmul]
      _ = step^[n % m + n / m * m] x₀ := (Function.iterate_add_apply _ _ _ _).symm
      _ = step^[n] x₀ := by rw [add_comm, mul_comm, Nat.div_add_mod]
  let U : Set V := ⋃ i : Fin m,
    (G.triangleEdgeSubgraph.connectedComponentMk (step^[i.val] x₀).val).supp
  have hU_closed : ∀ u ∈ U, ∀ w, G.Adj u w → w ∈ U := by
    intro u hu w huw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    by_cases hw : w ∈ (G.triangleEdgeSubgraph.connectedComponentMk (step^[i.val] x₀).val).supp
    · exact Set.mem_iUnion.mpr ⟨i, hw⟩
    · have hucomp := mem_supp_eq hi
      have hup : G.IsClawFreePortal u :=
        isClawFreePortal_iff.mpr ⟨w, by rw [hucomp]; exact hw, huw⟩
      have hw_ext : w = (ext ⟨u, hup⟩).val := hext_uniq ⟨u, hup⟩ w (by rw [hucomp]; exact hw) huw
      by_cases h1 : (⟨u, hup⟩ : P) = step^[i.val] x₀
      · rw [hw_ext, h1]
        refine Set.mem_iUnion.mpr ⟨⟨(i.val + 1) % m, Nat.mod_lt _ hmpos⟩, ?_⟩
        rw [hmod (i.val + 1), Function.iterate_succ_apply']
        have hstep1 : ext (step^[i.val] x₀) = other (step (step^[i.val] x₀)) := by
          change _ = other (other (ext _)); rw [hother_invol]
        rw [hstep1]; exact (hother_spec _).1
      · have h2 : (⟨u, hup⟩ : P) = other (step^[i.val] x₀) := hother_uniq _ ⟨u, hup⟩ hi h1
        rw [hw_ext, h2]
        let j : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hmpos⟩
        have hjstep : step (step^[j.val] x₀) = step^[i.val] x₀ := by
          rw [← Function.iterate_succ_apply' step, ← hmod (j.val + 1)]
          have hmod1 : (j.val + 1) % m = i.val := by
            dsimp [j]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + m - 1 + 1 = i.val + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt i.isLt]
          rw [hmod1]
        have heq : ext (other (step^[i.val] x₀)) = step^[j.val] x₀ := by
          rw [← hjstep]; change ext (other (other (ext _))) = _; rw [hother_invol, hext_invol]
        rw [heq]; exact Set.mem_iUnion.mpr ⟨j, self_mem_supp _⟩
  have hU_all : ∀ v : V, v ∈ U := fun v ↦
    let ⟨p⟩ := hconn x₀.val v
    walk_stays_in_closed_set hU_closed p (Set.mem_iUnion.mpr ⟨⟨0, hmpos⟩, self_mem_supp x₀.val⟩)
  have hcomp_surj : Function.Surjective
      (fun i : Fin m ↦ G.triangleEdgeSubgraph.connectedComponentMk (step^[i.val] x₀).val) := by
    intro C
    obtain ⟨v, hv⟩ := C.nonempty_supp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU_all v)
    exact ⟨i, (mem_supp_eq hi).symm.trans (mem_supp_eq hv)⟩
  have hcard_eq : Fintype.card G.triangleEdgeSubgraph.ConnectedComponent = m := by
    rw [← Fintype.card_fin m]
    exact (Fintype.card_congr (Equiv.ofBijective _ ⟨hcomp_inj, hcomp_surj⟩)).symm
  rw [hcard_eq]
  refine ⟨hm2, ?_⟩
  have hdata : ∀ i : Fin m, ∃ a b : V,
      (step^[i.val] x₀).val ≠ (other (step^[i.val] x₀)).val ∧
      (step^[i.val] x₀).val ≠ a ∧ (step^[i.val] x₀).val ≠ b ∧
      (other (step^[i.val] x₀)).val ≠ a ∧ (other (step^[i.val] x₀)).val ≠ b ∧ a ≠ b ∧
      (G.triangleEdgeSubgraph.connectedComponentMk (step^[i.val] x₀).val).supp =
        {(step^[i.val] x₀).val, (other (step^[i.val] x₀)).val, a, b} ∧
      ¬ G.Adj (step^[i.val] x₀).val (other (step^[i.val] x₀)).val ∧
      G.Adj (step^[i.val] x₀).val a ∧ G.Adj (step^[i.val] x₀).val b ∧
      G.Adj (other (step^[i.val] x₀)).val a ∧ G.Adj (other (step^[i.val] x₀)).val b ∧
          G.Adj a b := by
    intro i
    obtain ⟨y, a, b, hxy, hxa, hxb, hya, hyb, hab, hC, hnxy, hxa', hxb', hya', hyb', hab',
      hyp, _⟩ := diamondUnit_portal_data hcf hreg (hD _) (self_mem_supp _)
          (step^[i.val] x₀).property
    have hy_eq : y = (other (step^[i.val] x₀)).val := congrArg Subtype.val
      (hother_uniq _ ⟨y, hyp⟩ (by rw [hC]; simp) (fun h ↦ hxy (congrArg Subtype.val h).symm))
    rw [hy_eq] at hxy hya hyb hC hnxy hya' hyb'
    exact ⟨a, b, hxy, hxa, hxb, hya, hyb, hab, hC, hnxy, hxa', hxb', hya', hyb', hab'⟩
  let aV : Fin m → V := fun i ↦ Classical.choose (hdata i)
  let bV : Fin m → V := fun i ↦ Classical.choose (Classical.choose_spec (hdata i))
  have hspecV : ∀ i : Fin m,
      (step^[i.val] x₀).val ≠ (other (step^[i.val] x₀)).val ∧
      (step^[i.val] x₀).val ≠ aV i ∧ (step^[i.val] x₀).val ≠ bV i ∧
      (other (step^[i.val] x₀)).val ≠ aV i ∧ (other (step^[i.val] x₀)).val ≠ bV i ∧ aV i ≠ bV i ∧
      (G.triangleEdgeSubgraph.connectedComponentMk (step^[i.val] x₀).val).supp =
        {(step^[i.val] x₀).val, (other (step^[i.val] x₀)).val, aV i, bV i} ∧
      ¬ G.Adj (step^[i.val] x₀).val (other (step^[i.val] x₀)).val ∧
      G.Adj (step^[i.val] x₀).val (aV i) ∧ G.Adj (step^[i.val] x₀).val (bV i) ∧
      G.Adj (other (step^[i.val] x₀)).val (aV i) ∧ G.Adj (other (step^[i.val] x₀)).val (bV i) ∧
      G.Adj (aV i) (bV i) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hdata i))
  let φ : Fin m × Fin 4 → V := fun ⟨i, t⟩ ↦
    match t with
    | 0 => (step^[i.val] x₀).val
    | 1 => (other (step^[i.val] x₀)).val
    | 2 => aV i
    | 3 => bV i
  have hφ_mem : ∀ u : Fin m × Fin 4,
      φ u ∈ (G.triangleEdgeSubgraph.connectedComponentMk (step^[u.1.val] x₀).val).supp := by
    rintro ⟨i, t⟩; rw [(hspecV i).2.2.2.2.2.2.1]; fin_cases t <;> simp [φ]
  have hφ_comp : ∀ u : Fin m × Fin 4, G.triangleEdgeSubgraph.connectedComponentMk (φ u) =
      G.triangleEdgeSubgraph.connectedComponentMk (step^[u.1.val] x₀).val :=
        fun u ↦ mem_supp_eq (hφ_mem u)
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun ⟨i, s⟩ ⟨j, t⟩ heq ↦ ?_, fun v ↦ ?_⟩
    · have hij : i = j := hcomp_inj ((hφ_comp (i, s)).symm.trans (heq ▸ hφ_comp (j, t)))
      subst hij
      obtain ⟨h01, h02, h03, h12, h13, h23, _⟩ := hspecV i
      have hst : s = t := by
        fin_cases s <;> fin_cases t <;> simp only [φ] at heq ⊢ <;>
          first | exact absurd heq h01 | exact absurd heq h02 | exact absurd heq h03 |
            exact absurd heq h12 | exact absurd heq h13 | exact absurd heq h23 |
            exact absurd heq.symm h01 | exact absurd heq.symm h02 | exact absurd heq.symm h03 |
            exact absurd heq.symm h12 | exact absurd heq.symm h13 | exact absurd heq.symm h23
      rw [hst]
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU_all v)
      rw [(hspecV i).2.2.2.2.2.2.1] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨(i, 0), rfl⟩
      · exact ⟨(i, 1), rfl⟩
      · exact ⟨(i, 2), rfl⟩
      · exact ⟨(i, 3), rfl⟩
  have hext_step : ∀ i : Fin m,
      (ext (step^[i.val] x₀)).val = (other (step^[(i.val + 1) % m] x₀)).val := fun i ↦ by
    rw [hmod (i.val + 1), Function.iterate_succ_apply']
    change (ext (step^[i.val] x₀)).val = (other (other (ext (step^[i.val] x₀)))).val
    rw [hother_invol]
  have hφ_adj : ∀ u v : Fin m × Fin 4, G.Adj (φ u) (φ v) ↔ (diamondNecklace m).Adj u v := by
    rintro ⟨i, s⟩ ⟨j, t⟩
    rw [diamondNecklace_adj]
    by_cases hij : i = j
    · subst hij
      obtain ⟨h01, h02, h03, h12, h13, h23, _, hn01, h02', h03', h12', h13', h23'⟩ := hspecV i
      have hn10 : ¬ G.Adj (other (step^[i.val] x₀)).val (step^[i.val] x₀).val := fun h ↦ hn01 h.symm
      fin_cases s <;> fin_cases t <;>
        simp [φ, hn01, hn10, h02', h02'.symm, h03', h03'.symm,
          h12', h12'.symm, h13', h13'.symm, h23', h23'.symm]
    · have hnot : φ (j, t) ∉
          (G.triangleEdgeSubgraph.connectedComponentMk (step^[i.val] x₀).val).supp :=
        fun hmem ↦ hij (hcomp_inj ((hφ_comp (j, t)).symm.trans (mem_supp_eq hmem))).symm
      obtain ⟨h01, h02, h03, h12, h13, h23, hCi, hn01, h02', h03', h12', h13', h23'⟩ := hspecV i
      have hds := diamondUnit_portals_spec hcf hreg h01 h02 h03 h12 h13 h23 hCi hn01
        h02' h03' h12' h13' h23'
      have hna : ¬ G.Adj (aV i) (φ (j, t)) := fun hadj ↦ by
        have hmem :
            φ (j, t) ∈ ({(step^[i.val] x₀).val, (other (step^[i.val] x₀)).val, bV i} : Set V) :=
          hds.1 ▸ hadj
        exact hnot (by rw [hCi]; rcases hmem with h | h | h <;> rw [h] <;> simp)
      have hnb : ¬ G.Adj (bV i) (φ (j, t)) := fun hadj ↦ by
        have hmem :
            φ (j, t) ∈ ({(step^[i.val] x₀).val, (other (step^[i.val] x₀)).val, aV i} : Set V) :=
          hds.2.1 ▸ hadj
        exact hnot (by rw [hCi]; rcases hmem with h | h | h <;> rw [h] <;> simp)
      have h0_iff : G.Adj (step^[i.val] x₀).val (φ (j, t)) ↔ t = 1 ∧ j.val = (i.val + 1) % m := by
        constructor
        · intro hadj
          have h1 := hext_uniq (step^[i.val] x₀) (φ (j, t)) hnot hadj
          rw [hext_step i] at h1
          have hpair : (j, t) = (⟨(i.val + 1) % m, Nat.mod_lt _ hmpos⟩, (1 : Fin 4)) :=
            hφ_bij.1 (a₁ := (j, t)) (a₂ := (⟨(i.val + 1) % m, Nat.mod_lt _ hmpos⟩, 1)) h1
          exact ⟨congrArg Prod.snd hpair, congrArg Fin.val (congrArg Prod.fst hpair)⟩
        · rintro ⟨rfl, hjval⟩
          rw [show j = ⟨(i.val + 1) % m, Nat.mod_lt _ hmpos⟩ from Fin.ext hjval]
          change G.Adj (step^[i.val] x₀).val (other (step^[(i.val + 1) % m] x₀)).val
          rw [← hext_step i]; exact (hext_spec _).2
      have h1_iff : G.Adj (other (step^[i.val] x₀)).val (φ (j, t)) ↔
          t = 0 ∧ i.val = (j.val + 1) % m := by
        constructor
        · intro hadj
          have hnot' : (other (step^[i.val] x₀)).val ∉
              (G.triangleEdgeSubgraph.connectedComponentMk (step^[j.val] x₀).val).supp := fun hmem ↦
            hij (hcomp_inj ((hφ_comp (i, 1)).symm.trans (mem_supp_eq hmem)))
          have hportj : G.IsClawFreePortal (φ (j, t)) := isClawFreePortal_iff.mpr
            ⟨(other (step^[i.val] x₀)).val, by rw [hφ_comp (j, t)]; exact hnot', hadj.symm⟩
          have hxt :=
            hext_uniq ⟨φ (j, t), hportj⟩ _ (by rw [hφ_comp (j, t)]; exact hnot') hadj.symm
          by_cases hc : (⟨φ (j, t), hportj⟩ : P) = step^[j.val] x₀
          · rw [hc, hext_step j] at hxt
            have h0pair : (j, t) = (j, (0 : Fin 4)) :=
              hφ_bij.1 (a₁ := (j, t)) (a₂ := (j, 0)) (congrArg Subtype.val hc)
            have ht0 : t = 0 := congrArg Prod.snd h0pair
            have hi1pair : (i, (1 : Fin 4)) =
                (⟨(j.val + 1) % m, Nat.mod_lt _ hmpos⟩, (1 : Fin 4)) :=
              hφ_bij.1 (a₁ := (i, 1)) (a₂ := (⟨(j.val + 1) % m, Nat.mod_lt _ hmpos⟩, 1)) hxt
            exact ⟨ht0, congrArg Fin.val (congrArg Prod.fst hi1pair)⟩
          · exfalso
            have hc2 : (⟨φ (j, t), hportj⟩ : P) = other (step^[j.val] x₀) :=
              hother_uniq _ _ (hφ_mem (j, t)) hc
            have h10 : step (other (step^[i.val] x₀)) = step^[j.val] x₀ := by
              have hsr : ext (other (step^[j.val] x₀)) = other (step^[i.val] x₀) :=
                Subtype.ext (hc2 ▸ hxt.symm)
              rw [← hsr]; change other (ext (ext (other _))) = _; rw [hext_invol, hother_invol]
            have h11 : step^[(j.val + m - 1) % m] x₀ = other (step^[i.val] x₀) := by
              apply hstep_inj
              rw [h10, ← Function.iterate_succ_apply' step, ← hmod ((j.val + m - 1) % m + 1)]
              have hmod1 : ((j.val + m - 1) % m + 1) % m = j.val := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show j.val + m - 1 + 1 = j.val + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt j.isLt]
              rw [hmod1]
            let d : ℕ := ((j.val + m - 1) % m + m - i.val) % m
            have h12 : step^[d] (step^[i.val] x₀) = other (step^[i.val] x₀) := by
              rw [← Function.iterate_add_apply, ← hmod (d + i.val)]
              have hd : (d + i.val) % m = (j.val + m - 1) % m := by
                dsimp [d]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  Nat.sub_add_cancel (by omega : i.val ≤ (j.val + m - 1) % m + m),
                  Nat.add_mod_right, Nat.mod_mod]
              rw [hd, h11]
            exact iterate_comp_invol_ne other ext hother_invol hext_invol hother_ne hext_ne
              (step^[i.val] x₀) d h12
        · rintro ⟨rfl, hival⟩
          rw [show i = ⟨(j.val + 1) % m, Nat.mod_lt _ hmpos⟩ from Fin.ext hival]
          change G.Adj (other (step^[(j.val + 1) % m] x₀)).val (step^[j.val] x₀).val
          rw [← hext_step j]; exact (hext_spec _).2.symm
      fin_cases s
      · simpa [hij] using h0_iff
      · simpa [hij] using h1_iff
      · simpa [hij] using hna
      · simpa [hij] using hnb
  let eqv := Equiv.ofBijective φ hφ_bij
  exact ⟨{ toEquiv := eqv.symm
           map_rel_iff' := fun {u v} ↦ by
             have h1 := (hφ_adj (eqv.symm u) (eqv.symm v)).symm
             have hu : φ (eqv.symm u) = u := eqv.apply_symm_apply u
             have hv : φ (eqv.symm v) = v := eqv.apply_symm_apply v
             rwa [hu, hv] at h1 }⟩

end DiamondNecklaceClassification

/-! ### 2. Maximal Diamond Chains and Non-Cut / Looping Dichotomy -/

section DiamondChains

/-- In a connected claw-free $3$-regular graph $G \not\cong K_4$ having at least one triangle unit,
every diamond unit `D₀` extends to a maximal diamond chain `E` attached at its two ends to distinct
vertices `xa ∈ Ta` and `xb ∈ Tb` of triangle units, such that every neighbor of a unit in `E` in
`G.triangleUnitGraph` lies in `E ∪ {Ta, Tb}`. -/
theorem exists_maximal_diamondChain_of_diamond {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (D₀ : G.triangleEdgeSubgraph.ConnectedComponent)
    (hD₀ : G.IsDiamondUnit D₀.supp)
    (hT : ∃ T : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit T.supp) :
    ∃ (E : List G.triangleEdgeSubgraph.ConnectedComponent)
      (p q : Fin E.length → V)
      (Ta Tb : G.triangleEdgeSubgraph.ConnectedComponent) (xa xb : V),
      E ≠ [] ∧ E.Nodup ∧ D₀ ∈ E ∧
      (∀ C ∈ E, G.IsDiamondUnit C.supp) ∧
      G.IsTriangleUnit Ta.supp ∧ G.IsTriangleUnit Tb.supp ∧
      Ta ∉ E ∧ Tb ∉ E ∧
      xa ∈ Ta.supp ∧ xb ∈ Tb.supp ∧ xa ≠ xb ∧
      (∀ j : Fin E.length,
        p j ∈ E[j].supp ∧ q j ∈ E[j].supp ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j)) ∧
      (∃ hpos : 0 < E.length,
        G.Adj (p ⟨0, hpos⟩) xa ∧
        G.Adj (q ⟨E.length - 1, Nat.sub_lt hpos (by omega)⟩) xb) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < E.length,
        G.Adj (q ⟨j, by omega⟩) (p ⟨j + 1, hj⟩)) ∧
      (∀ (j : Fin E.length) (Y : G.triangleEdgeSubgraph.ConnectedComponent),
        G.triangleUnitGraph.Adj E[j] Y → Y ∈ E ∨ Y = Ta ∨ Y = Tb) := by
  classical
  let IsDP (u : V) : Prop :=
    G.IsDiamondUnit (G.triangleEdgeSubgraph.connectedComponentMk u).supp ∧ G.IsClawFreePortal u
  let ext : V → V := fun u ↦
    if hu : G.IsClawFreePortal u then
      Classical.choose (existsUnique_externalNeighbor_of_isClawFreePortal hconn hcf hreg hneK4 hu)
    else u
  have hext_spec : ∀ u, G.IsClawFreePortal u →
      ext u ∉ (G.triangleEdgeSubgraph.connectedComponentMk u).supp ∧ G.Adj u (ext u) :=
        fun u hu ↦ by
    have heq : ext u = Classical.choose
        (existsUnique_externalNeighbor_of_isClawFreePortal hconn hcf hreg hneK4 hu) := by
      dsimp [ext]; split_ifs; rfl
    rw [heq]
    exact (Classical.choose_spec
      (existsUnique_externalNeighbor_of_isClawFreePortal hconn hcf hreg hneK4 hu)).1
  have hext_uniq : ∀ u y, G.IsClawFreePortal u →
      y ∉ (G.triangleEdgeSubgraph.connectedComponentMk u).supp → G.Adj u y → y = ext u :=
    fun u y hu hy1 hy2 ↦ by
      have heq : ext u = Classical.choose
          (existsUnique_externalNeighbor_of_isClawFreePortal hconn hcf hreg hneK4 hu) := by
        dsimp [ext]; split_ifs; rfl
      rw [heq]
      exact (Classical.choose_spec
        (existsUnique_externalNeighbor_of_isClawFreePortal hconn hcf hreg hneK4 hu)).2 y ⟨hy1, hy2⟩
  have hext_port : ∀ u, G.IsClawFreePortal u → G.IsClawFreePortal (ext u) := fun u hu ↦
    (externalNeighbor_isClawFreePortal (hext_spec u hu).1 (hext_spec u hu).2).1
  have hext_invol : ∀ u, G.IsClawFreePortal u → ext (ext u) = u := fun u hu ↦ by
    have h1 := externalNeighbor_isClawFreePortal (hext_spec u hu).1 (hext_spec u hu).2
    exact (hext_uniq (ext u) u h1.1 h1.2 (hext_spec u hu).2.symm).symm
  have hother_ex : ∀ u, IsDP u → ∃ y,
      y ∈ (G.triangleEdgeSubgraph.connectedComponentMk u).supp ∧ y ≠ u ∧ ¬ G.Adj u y ∧
      G.IsClawFreePortal y := fun u ⟨hDu, hpu⟩ ↦ by
    obtain ⟨y, _, _, huy, _, _, _, _, _, hC, hnuy, _, _, _, _, _, hyp, _⟩ :=
      diamondUnit_portal_data hcf hreg hDu (self_mem_supp u) hpu
    exact ⟨y, by rw [hC]; simp, huy.symm, hnuy, hyp⟩
  let other : V → V := fun u ↦ if hu : IsDP u then Classical.choose (hother_ex u hu) else u
  have hother_spec : ∀ u, IsDP u →
      other u ∈ (G.triangleEdgeSubgraph.connectedComponentMk u).supp ∧
      other u ≠ u ∧ ¬ G.Adj u (other u) ∧ G.IsClawFreePortal (other u) := fun u hu ↦ by
    have heq : other u = Classical.choose (hother_ex u hu) := by dsimp [other]; split_ifs; rfl
    rw [heq]; exact Classical.choose_spec (hother_ex u hu)
  have hother_comp : ∀ u, IsDP u → G.triangleEdgeSubgraph.connectedComponentMk (other u) =
      G.triangleEdgeSubgraph.connectedComponentMk u := fun u hu ↦ mem_supp_eq (hother_spec u hu).1
  have hother_dp : ∀ u, IsDP u → IsDP (other u) := fun u hu ↦
    ⟨by rw [hother_comp u hu]; exact hu.1, (hother_spec u hu).2.2.2⟩
  have hother_uniq : ∀ u y, IsDP u → y ∈ (G.triangleEdgeSubgraph.connectedComponentMk u).supp →
      G.IsClawFreePortal y → y ≠ u → y = other u := fun u y hu hy hyp hne ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hport⟩ :=
      diamondUnit_portal_data hcf hreg hu.1 (self_mem_supp u) hu.2
    have h1 := ((hport y hy).mp hyp).resolve_left hne
    have h2 := ((hport (other u) (hother_spec u hu).1).mp (hother_spec u hu).2.2.2).resolve_left
      (hother_spec u hu).2.1
    exact h1.trans h2.symm
  have hother_invol : ∀ u, IsDP u → other (other u) = u := fun u hu ↦
    (hother_uniq (other u) u (hother_dp u hu)
      (by rw [hother_comp u hu]; exact self_mem_supp u) hu.2 (hother_spec u hu).2.1.symm).symm
  let step : V → V := fun u ↦ other (ext u)
  let invStep : V → V := fun u ↦ ext (other u)
  have hstep_dp : ∀ u, IsDP u →
      G.IsDiamondUnit (G.triangleEdgeSubgraph.connectedComponentMk (ext u)).supp →
      IsDP (step u) ∧ other (step u) = ext u ∧ invStep (step u) = u := fun u hu hDe ↦ by
    have he_dp : IsDP (ext u) := ⟨hDe, hext_port u hu.2⟩
    refine ⟨hother_dp _ he_dp, hother_invol _ he_dp, ?_⟩
    change ext (other (other (ext u))) = u
    rw [hother_invol _ he_dp, hext_invol u hu.2]
  have hexists_stop : ∀ u, IsDP u →
      ∃ k : ℕ,
        G.IsTriangleUnit (G.triangleEdgeSubgraph.connectedComponentMk (ext (step^[k] u))).supp := by
    intro u hu
    by_contra hall
    push Not at hall
    have hdia_all : ∀ k : ℕ, IsDP (step^[k] u) ∧
        G.IsDiamondUnit (G.triangleEdgeSubgraph.connectedComponentMk (ext (step^[k] u))).supp := by
      intro k
      induction k with
      | zero =>
        refine ⟨hu, (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
          hconn hcf hreg hneK4 _).resolve_left (hall 0)⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hdp := (hstep_dp _ ih.1 ih.2).1
        refine ⟨hdp, (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
          hconn hcf hreg hneK4 _).resolve_left ?_⟩
        simpa only [Function.iterate_succ_apply'] using hall (k + 1)
    have hinv_all : ∀ k : ℕ, invStep (step^[k + 1] u) = step^[k] u := fun k ↦ by
      rw [Function.iterate_succ_apply']; exact (hstep_dp _ (hdia_all k).1 (hdia_all k).2).2.2
    obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ step^[k] u)
    have hper_ex : ∃ m : ℕ, 0 < m ∧ step^[m] u = u := by
      have hcancel : ∀ d c : ℕ, step^[c] u = step^[c + d] u → step^[d] u = u := fun d c ↦ by
        induction c with
        | zero => intro h; simpa using h.symm
        | succ c ih =>
          intro h
          have h1 := congrArg invStep h
          rw [hinv_all c, show c + 1 + d = (c + d) + 1 by omega, hinv_all (c + d)] at h1
          exact ih h1
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨b - a, Nat.sub_pos_of_lt hlt, hcancel (b - a) a ?_⟩
        rw [show a + (b - a) = b by omega]; exact hfab
      · refine ⟨a - b, Nat.sub_pos_of_lt hgt, hcancel (a - b) b ?_⟩
        rw [show b + (a - b) = a by omega]; exact hfab.symm
    obtain ⟨m, hmpos, hmper⟩ := hper_ex
    let U : Set V := ⋃ k : Fin m,
      (G.triangleEdgeSubgraph.connectedComponentMk (step^[k.val] u)).supp
    have hU_closed : ∀ w ∈ U, ∀ z, G.Adj w z → z ∈ U := by
      intro w hw z hwz
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw
      by_cases hz : z ∈ (G.triangleEdgeSubgraph.connectedComponentMk (step^[k.val] u)).supp
      · exact Set.mem_iUnion.mpr ⟨k, hz⟩
      · have hwcomp := mem_supp_eq hk
        have hwp : G.IsClawFreePortal w :=
          isClawFreePortal_iff.mpr ⟨z, by rw [hwcomp]; exact hz, hwz⟩
        have hz_ext : z = ext w := hext_uniq w z hwp (by rw [hwcomp]; exact hz) hwz
        by_cases h1 : w = step^[k.val] u
        · rw [hz_ext, h1]
          have hdp := hdia_all k.val
          have hst : ext (step^[k.val] u) = other (step^[k.val + 1] u) := by
            rw [Function.iterate_succ_apply']; exact (hstep_dp _ hdp.1 hdp.2).2.1.symm
          by_cases hlt : k.val + 1 < m
          · refine Set.mem_iUnion.mpr ⟨⟨k.val + 1, hlt⟩, ?_⟩
            rw [hst]; exact (hother_spec _ (hdia_all (k.val + 1)).1).1
          · have hkeq : k.val + 1 = m := by omega
            refine Set.mem_iUnion.mpr ⟨⟨0, hmpos⟩, ?_⟩
            rw [hst, hkeq, hmper]; exact (hother_spec _ hu).1
        · have h2 : w = other (step^[k.val] u) := hother_uniq _ w (hdia_all k.val).1 hk hwp h1
          rw [hz_ext, h2]
          by_cases hk0 : k.val = 0
          · have hinv0 : invStep (step^[0] u) = step^[m - 1] u := by
              have h := hinv_all (m - 1)
              rw [show m - 1 + 1 = m by omega, hmper] at h
              simpa using h
            refine Set.mem_iUnion.mpr ⟨⟨m - 1, Nat.sub_lt hmpos (by omega)⟩, ?_⟩
            change invStep (step^[k.val] u) ∈ _
            rw [hk0, hinv0]; exact self_mem_supp _
          · refine Set.mem_iUnion.mpr ⟨⟨k.val - 1, by omega⟩, ?_⟩
            change invStep (step^[k.val] u) ∈ _
            have h := hinv_all (k.val - 1); rw [show k.val - 1 + 1 = k.val by omega] at h
            rw [h]; exact self_mem_supp _
    obtain ⟨T, hTT⟩ := hT
    obtain ⟨vT, hvT⟩ := T.nonempty_supp
    have hvU : vT ∈ U :=
      let ⟨p⟩ := hconn u vT
      walk_stays_in_closed_set hU_closed p (Set.mem_iUnion.mpr ⟨⟨0, hmpos⟩, self_mem_supp u⟩)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hvU
    have hTeq : T = G.triangleEdgeSubgraph.connectedComponentMk (step^[k.val] u) :=
      (mem_supp_eq hvT).symm.trans (mem_supp_eq hk)
    exact not_isTriangleUnit_and_isDiamondUnit ⟨hTeq ▸ hTT, (hdia_all k.val).1.1⟩
  have hD₀' : G.IsDiamondUnit D₀.supp := hD₀
  obtain ⟨p₀, q₀, a₀, b₀, hpq₀, hpa₀, hpb₀, hqa₀, hqb₀, hab₀, hC₀, hnpq₀,
    hpa₀', hpb₀', hqa₀', hqb₀', hab₀'⟩ := isDiamondUnit_iff.mp hD₀
  have hspec₀ := diamondUnit_portals_spec hcf hreg hpq₀ hpa₀ hpb₀ hqa₀ hqb₀ hab₀ hC₀ hnpq₀
    hpa₀' hpb₀' hqa₀' hqb₀' hab₀'
  have hcp₀ : G.triangleEdgeSubgraph.connectedComponentMk p₀ = D₀ :=
    mem_supp_eq (by rw [hC₀]; simp)
  have hcq₀ : G.triangleEdgeSubgraph.connectedComponentMk q₀ = D₀ :=
    mem_supp_eq (by rw [hC₀]; simp)
  have hp₀_dp : IsDP p₀ := by
    obtain ⟨p', ⟨hp'1, hp'2, _⟩, _⟩ := hspec₀.2.2.1
    exact ⟨hcp₀.symm ▸ hD₀',
      isClawFreePortal_iff.mpr ⟨p', by rw [hcp₀]; exact hp'1, hp'2⟩⟩
  have hq₀_dp : IsDP q₀ := by
    obtain ⟨q', ⟨hq'1, hq'2, _⟩, _⟩ := hspec₀.2.2.2.1
    exact ⟨hcq₀.symm ▸ hD₀',
      isClawFreePortal_iff.mpr ⟨q', by rw [hcq₀]; exact hq'1, hq'2⟩⟩
  have hother_p₀ : other p₀ = q₀ :=
    (hother_uniq p₀ q₀ hp₀_dp (by rw [hcp₀, hC₀]; simp) hq₀_dp.2 hpq₀.symm).symm
  let mR := Nat.find (hexists_stop q₀ hq₀_dp)
  let mL := Nat.find (hexists_stop p₀ hp₀_dp)
  have hmR_spec : G.IsTriangleUnit
      (G.triangleEdgeSubgraph.connectedComponentMk (ext (step^[mR] q₀))).supp :=
    Nat.find_spec (hexists_stop q₀ hq₀_dp)
  have hmL_spec : G.IsTriangleUnit
      (G.triangleEdgeSubgraph.connectedComponentMk (ext (step^[mL] p₀))).supp :=
    Nat.find_spec (hexists_stop p₀ hp₀_dp)
  have hray_dp : ∀ u, (hu : IsDP u) → ∀ k ≤ Nat.find (hexists_stop u hu),
      IsDP (step^[k] u) ∧ (k < Nat.find (hexists_stop u hu) →
        G.IsDiamondUnit (G.triangleEdgeSubgraph.connectedComponentMk (ext (step^[k] u))).supp) := by
    intro u hu k hk
    induction k with
    | zero =>
      refine ⟨hu, fun hlt ↦ (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
        hconn hcf hreg hneK4 _).resolve_left (Nat.find_min (hexists_stop u hu) hlt)⟩
    | succ k ih =>
      have hprev := ih (by omega)
      have hdp := (hstep_dp _ hprev.1 (hprev.2 (by omega))).1
      rw [Function.iterate_succ_apply']
      refine ⟨hdp, fun hlt ↦
        (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
          hconn hcf hreg hneK4 _).resolve_left ?_⟩
      simpa only [Function.iterate_succ_apply'] using Nat.find_min (hexists_stop u hu) hlt
  let p_start : V := step^[mL] p₀
  have hp_start_dp : IsDP p_start := (hray_dp p₀ hp₀_dp mL (le_refl _)).1
  let q_start : V := other p_start
  let N : ℕ := mL + mR + 1
  have hrev : ∀ r ≤ mL, step^[r] q_start = other (step^[mL - r] p₀) ∧ IsDP (step^[r] q_start) := by
    intro r hr
    induction r with
    | zero => exact ⟨rfl, hother_dp p_start hp_start_dp⟩
    | succ r ih =>
      obtain ⟨heq, _⟩ := ih (by omega)
      have hlt : mL - (r + 1) < mL := by omega
      have hprev := hray_dp p₀ hp₀_dp (mL - (r + 1)) (by omega)
      have hst : step^[mL - r] p₀ = step (step^[mL - (r + 1)] p₀) := by
        rw [← Function.iterate_succ_apply' step, show (mL - (r + 1)).succ = mL - r by omega]
      have hstep_eq : step (step^[r] q_start) = other (step^[mL - (r + 1)] p₀) := by
        rw [heq, hst]
        have h1 := (hstep_dp _ hprev.1 (hprev.2 hlt)).2.1
        change other (ext (other (step (step^[mL - (r + 1)] p₀)))) = _
        rw [h1, hext_invol _ hprev.1.2]
      rw [Function.iterate_succ_apply', hstep_eq]
      exact ⟨rfl, hother_dp _ hprev.1⟩
  have hq_mid : step^[mL] q_start = q₀ := by
    have h := (hrev mL (le_refl _)).1
    rwa [Nat.sub_self, Function.iterate_zero_apply, hother_p₀] at h
  have hq_right : ∀ s ≤ mR, step^[mL + s] q_start = step^[s] q₀ := fun s _ ↦ by
    rw [add_comm, Function.iterate_add_apply, hq_mid]
  have hq_dp : ∀ j < N, IsDP (step^[j] q_start) := fun j hj ↦ by
    by_cases hle : j ≤ mL
    · exact (hrev j hle).2
    · have hs : j = mL + (j - mL) := by omega
      rw [hs, hq_right (j - mL) (by omega)]
      exact (hray_dp q₀ hq₀_dp (j - mL) (by omega)).1
  have hq_step : ∀ j, j + 1 < N →
      G.IsDiamondUnit (G.triangleEdgeSubgraph.connectedComponentMk (ext (step^[j] q_start))).supp ∧
      other (step^[j + 1] q_start) = ext (step^[j] q_start) ∧
      invStep (step^[j + 1] q_start) = step^[j] q_start := fun j hj ↦ by
    have hDe : G.IsDiamondUnit
        (G.triangleEdgeSubgraph.connectedComponentMk (ext (step^[j] q_start))).supp := by
      by_cases hlt : j < mL
      · have heq := (hrev j (by omega)).1
        have hprev := hray_dp p₀ hp₀_dp (mL - (j + 1)) (by omega)
        have hst : step^[mL - j] p₀ = step (step^[mL - (j + 1)] p₀) := by
          rw [← Function.iterate_succ_apply' step, show (mL - (j + 1)).succ = mL - j by omega]
        have hext_eq : ext (step^[j] q_start) = step^[mL - (j + 1)] p₀ := by
          rw [heq, hst, (hstep_dp _ hprev.1 (hprev.2 (by omega))).2.1, hext_invol _ hprev.1.2]
        rw [hext_eq]; exact hprev.1.1
      · have hs : j = mL + (j - mL) := by omega
        rw [hs, hq_right (j - mL) (by omega)]
        exact (hray_dp q₀ hq₀_dp (j - mL) (by omega)).2 (by omega)
    have hst := hstep_dp (step^[j] q_start) (hq_dp j (by omega)) hDe
    rw [Function.iterate_succ_apply']
    exact ⟨hDe, hst.2.1, hst.2.2⟩
  let qf : Fin N → V := fun j ↦ step^[j.val] q_start
  let pf : Fin N → V := fun j ↦ other (qf j)
  let E : List G.triangleEdgeSubgraph.ConnectedComponent :=
    List.ofFn fun j : Fin N ↦ G.triangleEdgeSubgraph.connectedComponentMk (qf j)
  have hE_len : E.length = N := List.length_ofFn
  have hE_pos : 0 < E.length := by omega
  let xa : V := ext p_start
  let xb : V := ext (step^[mR] q₀)
  let Ta : G.triangleEdgeSubgraph.ConnectedComponent :=
    G.triangleEdgeSubgraph.connectedComponentMk xa
  let Tb : G.triangleEdgeSubgraph.ConnectedComponent :=
    G.triangleEdgeSubgraph.connectedComponentMk xb
  have hp0_eq : pf ⟨0, by omega⟩ = p_start := by
    dsimp [pf, qf, q_start]; exact hother_invol p_start hp_start_dp
  have hqlast_eq : qf ⟨N - 1, by omega⟩ = step^[mR] q₀ := by
    dsimp [qf]; rw [show N - 1 = mL + mR by omega]; exact hq_right mR (le_refl _)
  have hE_inj : ∀ i j : Fin N,
      G.triangleEdgeSubgraph.connectedComponentMk (qf i) =
      G.triangleEdgeSubgraph.connectedComponentMk (qf j) → i = j := by
    suffices ∀ a b : Fin N, a.val < b.val →
        G.triangleEdgeSubgraph.connectedComponentMk (qf a) ≠
        G.triangleEdgeSubgraph.connectedComponentMk (qf b) by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact this i j hlt hij
      · exact this j i hgt hij.symm
    intro a b hab hce
    have hmem : qf b ∈ (G.triangleEdgeSubgraph.connectedComponentMk (qf a)).supp := by
      rw [ConnectedComponent.mem_supp_iff]; exact hce.symm
    by_cases hqq : qf b = qf a
    · have hback : ∀ t ≤ a.val, qf ⟨b.val - t, by omega⟩ = qf ⟨a.val - t, by omega⟩ :=
        fun t ht ↦ by
        induction t with
        | zero => simp only [Nat.sub_zero]; exact hqq
        | succ t ih =>
          have h1 := congrArg invStep (ih (by omega))
          have hb1 : invStep (qf ⟨b.val - t, by omega⟩) = qf ⟨b.val - (t + 1), by omega⟩ := by
            have := (hq_step (b.val - (t + 1)) (by omega)).2.2
            rwa [show b.val - (t + 1) + 1 = b.val - t by omega] at this
          have ha1 : invStep (qf ⟨a.val - t, by omega⟩) = qf ⟨a.val - (t + 1), by omega⟩ := by
            have := (hq_step (a.val - (t + 1)) (by omega)).2.2
            rwa [show a.val - (t + 1) + 1 = a.val - t by omega] at this
          rw [hb1, ha1] at h1; exact h1
      have h0 := hback a.val (le_refl _)
      simp only [Nat.sub_self] at h0
      have hext_eq : ext (qf ⟨b.val - a.val - 1, by omega⟩) = p_start := by
        have h1 := (hq_step (b.val - a.val - 1) (by omega)).2.1
        rw [show b.val - a.val - 1 + 1 = b.val - a.val by omega] at h1
        rw [← h1]; change other (qf ⟨b.val - a.val, by omega⟩) = p_start
        rw [h0]; exact hp0_eq
      have hxa_eq : qf ⟨b.val - a.val - 1, by omega⟩ = xa := by
        dsimp only [qf] at hext_eq ⊢
        rw [← hext_invol _ (hq_dp (b.val - a.val - 1) (by omega)).2, hext_eq]
      have hDxa : G.IsDiamondUnit (G.triangleEdgeSubgraph.connectedComponentMk xa).supp := by
        rw [← hxa_eq]; exact (hq_dp (b.val - a.val - 1) (by omega)).1
      exact not_isTriangleUnit_and_isDiamondUnit ⟨hmL_spec, hDxa⟩
    · have hqp : qf b = pf a := hother_uniq (qf a) (qf b) (hq_dp a.val a.isLt) hmem
        (hq_dp b.val b.isLt).2 hqq
      have hpal : ∀ t, (hle : a.val + t ≤ b.val - t) →
          qf ⟨b.val - t, by omega⟩ = pf ⟨a.val + t, by omega⟩ := fun t ↦ by
        induction t with
        | zero => intro _; simp only [Nat.sub_zero, Nat.add_zero]; exact hqp
        | succ t ih =>
          intro hle
          have h1 := ih (by omega)
          have h2 : pf ⟨b.val - t, by omega⟩ = qf ⟨a.val + t, by omega⟩ := by
            dsimp [pf]; rw [h1, hother_invol _ (hq_dp (a.val + t) (by omega))]
          have h3 := (hq_step (b.val - (t + 1)) (by omega)).2.2
          rw [show b.val - (t + 1) + 1 = b.val - t by omega] at h3
          have h4 := (hq_step (a.val + t) (by omega)).2.1
          change ext (pf ⟨b.val - t, by omega⟩) = qf ⟨b.val - (t + 1), by omega⟩ at h3
          rw [← h3, h2, ← h4]; rfl
      rcases Nat.even_or_odd' (b.val - a.val) with ⟨t, ht | ht⟩
      · have h1 := hpal t (by omega)
        have hidx : (⟨b.val - t, by omega⟩ : Fin N) = ⟨a.val + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact (hother_spec _ (hq_dp (a.val + t) (by omega))).2.1 h1.symm
      · have h1 := hpal t (by omega)
        have hidx : (⟨b.val - t, by omega⟩ : Fin N) = ⟨a.val + t + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        have h2 : pf ⟨a.val + t + 1, by omega⟩ = qf ⟨a.val + t, by omega⟩ := by
          dsimp [pf]; rw [h1, hother_invol _ (hq_dp (a.val + t) (by omega))]
        have h3 := (hq_step (a.val + t) (by omega)).2.1
        have h4 : ext (qf ⟨a.val + t, by omega⟩) = qf ⟨a.val + t, by omega⟩ := h3.symm.trans h2
        exact (hext_spec _ (hq_dp (a.val + t) (by omega)).2).1 (h4 ▸ self_mem_supp _)
  have hE_nodup : E.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [E, List.getElem_ofFn] at heq
    have h1 := hE_inj ⟨i, by omega⟩ ⟨j, by omega⟩ heq
    exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h1)
  have hE_dia : ∀ C ∈ E, G.IsDiamondUnit C.supp := by
    intro C hC
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hC
    simp only [E, List.getElem_ofFn]; exact (hq_dp k (by omega)).1
  have hD₀_in_E : D₀ ∈ E := by
    have h := List.getElem_mem (l := E) (n := mL) (by omega)
    simp only [E, List.getElem_ofFn] at h
    have h1 : qf ⟨mL, by omega⟩ = q₀ := hq_mid
    rwa [h1, hcq₀] at h
  have hTa_not : Ta ∉ E := fun h ↦ not_isTriangleUnit_and_isDiamondUnit ⟨hmL_spec, hE_dia Ta h⟩
  have hTb_not : Tb ∉ E := fun h ↦ not_isTriangleUnit_and_isDiamondUnit ⟨hmR_spec, hE_dia Tb h⟩
  have hxa_ne_xb : xa ≠ xb := fun heq ↦ by
    have h1 := externalNeighbor_isClawFreePortal
      (hext_spec p_start hp_start_dp.2).1 (hext_spec p_start hp_start_dp.2).2
    have hqR_dp := hray_dp q₀ hq₀_dp mR (le_refl _)
    have h2 := externalNeighbor_isClawFreePortal
      (hext_spec _ hqR_dp.1.2).1 (hext_spec _ hqR_dp.1.2).2
    have hpq_eq : p_start = step^[mR] q₀ :=
      (hext_uniq xa p_start h1.1 h1.2 (hext_spec p_start hp_start_dp.2).2.symm).trans
        (hext_uniq xa (step^[mR] q₀) h1.1 (heq ▸ h2.2)
          (heq ▸ (hext_spec _ hqR_dp.1.2).2.symm)).symm
    rw [← hp0_eq, ← hqlast_eq] at hpq_eq
    by_cases hN1 : N = 1
    · have h0 : (⟨N - 1, by omega⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h0] at hpq_eq
      exact (hother_spec _ (hq_dp 0 (by omega))).2.1 hpq_eq
    · have hceq : G.triangleEdgeSubgraph.connectedComponentMk (qf ⟨0, by omega⟩) =
          G.triangleEdgeSubgraph.connectedComponentMk (qf ⟨N - 1, by omega⟩) := by
        rw [← hpq_eq]; exact (hother_comp _ (hq_dp 0 (by omega))).symm
      have hval := congrArg Fin.val (hE_inj ⟨0, by omega⟩ ⟨N - 1, by omega⟩ hceq)
      dsimp at hval; omega
  have hmemE : ∀ j : Fin N, G.triangleEdgeSubgraph.connectedComponentMk (qf j) ∈ E := fun j ↦ by
    have h := List.getElem_mem (l := E) (n := j.val) (by omega)
    simpa only [E, List.getElem_ofFn] using h
  have hE_nbr : ∀ j : Fin N, ∀ Y : G.triangleEdgeSubgraph.ConnectedComponent,
      G.triangleUnitGraph.Adj (G.triangleEdgeSubgraph.connectedComponentMk (qf j)) Y →
      Y ∈ E ∨ Y = Ta ∨ Y = Tb := by
    intro j Y hadj
    obtain ⟨hne, u, hu, v, hv, huv⟩ := triangleUnitGraph_adj.mp hadj
    have hdpj := hq_dp j.val j.isLt
    have hv_not : v ∉ (G.triangleEdgeSubgraph.connectedComponentMk (qf j)).supp := fun hmem ↦
      hne ((mem_supp_eq hmem).symm.trans (mem_supp_eq hv))
    have hu_comp := mem_supp_eq hu
    have hup : G.IsClawFreePortal u :=
      isClawFreePortal_iff.mpr ⟨v, by rw [hu_comp]; exact hv_not, huv⟩
    have hYeq : Y = G.triangleEdgeSubgraph.connectedComponentMk v := (mem_supp_eq hv).symm
    by_cases huq : u = qf j
    · rw [huq] at huv
      have hv_eq : v = ext (qf j) := hext_uniq (qf j) v hdpj.2 hv_not huv
      by_cases hlast : j.val + 1 < N
      · left
        have hY : Y = G.triangleEdgeSubgraph.connectedComponentMk (qf ⟨j.val + 1, hlast⟩) := by
          rw [hYeq, hv_eq, ← (hq_step j.val hlast).2.1]
          exact hother_comp _ (hq_dp (j.val + 1) hlast)
        exact hY ▸ hmemE ⟨j.val + 1, hlast⟩
      · right; right
        have hjlast : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hYeq, hv_eq, hjlast, hqlast_eq]
    · have hup' : u = pf j := hother_uniq (qf j) u hdpj hu hup huq
      rw [hup'] at huv
      have hcomp_p : G.triangleEdgeSubgraph.connectedComponentMk (pf j) =
          G.triangleEdgeSubgraph.connectedComponentMk (qf j) := hother_comp _ hdpj
      have hv_eq : v = ext (pf j) :=
        hext_uniq (pf j) v (hother_dp _ hdpj).2 (hcomp_p.symm ▸ hv_not) huv
      by_cases h0 : j.val = 0
      · right; left
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hYeq, hv_eq, hj0, hp0_eq]
      · left
        have hs := (hq_step (j.val - 1) (by omega)).2.2
        rw [show j.val - 1 + 1 = j.val by omega] at hs
        change ext (pf j) = qf ⟨j.val - 1, by omega⟩ at hs
        have hY : Y = G.triangleEdgeSubgraph.connectedComponentMk (qf ⟨j.val - 1, by omega⟩) := by
          rw [hYeq, hv_eq, hs]
        exact hY ▸ hmemE ⟨j.val - 1, by omega⟩
  let p : Fin E.length → V := fun j ↦ pf ⟨j.val, by omega⟩
  let q : Fin E.length → V := fun j ↦ qf ⟨j.val, by omega⟩
  refine ⟨E, p, q, Ta, Tb, xa, xb, List.ne_nil_of_length_pos hE_pos, hE_nodup, hD₀_in_E, hE_dia,
    hmL_spec, hmR_spec, hTa_not, hTb_not, self_mem_supp xa, self_mem_supp xb, hxa_ne_xb,
    fun j ↦ ?_, ⟨hE_pos, ?_, ?_⟩, fun j hj ↦ ?_, fun j Y hadj ↦ ?_⟩
  · have hdpj := hq_dp j.val (by omega)
    have hEj : E[j] = G.triangleEdgeSubgraph.connectedComponentMk (qf ⟨j.val, by omega⟩) := by
      change (List.ofFn fun j : Fin N ↦ G.triangleEdgeSubgraph.connectedComponentMk (qf j))[j.val] =
        _
      rw [List.getElem_ofFn]
    rw [hEj]
    exact ⟨(hother_spec _ hdpj).1, self_mem_supp _, (hother_spec _ hdpj).2.1,
      fun h ↦ (hother_spec _ hdpj).2.2.1 h.symm⟩
  · change G.Adj (pf ⟨0, by omega⟩) xa
    rw [hp0_eq]; exact (hext_spec p_start hp_start_dp.2).2
  · dsimp [q]
    have hidx : (⟨E.length - 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hqlast_eq]
    exact (hext_spec _ (hray_dp q₀ hq₀_dp mR (le_refl _)).1.2).2
  · dsimp [p, q]
    have h1 := (hq_step j (by omega)).2.1
    change pf ⟨j + 1, by omega⟩ = ext (qf ⟨j, by omega⟩) at h1
    rw [h1]
    exact (hext_spec _ (hq_dp j (by omega)).2).2
  · have hEj : E[j] = G.triangleEdgeSubgraph.connectedComponentMk (qf ⟨j.val, by omega⟩) := by
      change (List.ofFn fun j : Fin N ↦ G.triangleEdgeSubgraph.connectedComponentMk (qf j))[j.val] =
        _
      rw [List.getElem_ofFn]
    rw [hEj] at hadj
    exact hE_nbr ⟨j.val, by omega⟩ Y hadj

/-- In a connected claw-free $3$-regular graph $G \not\cong K_4$ having at least one triangle unit,
either there exists a non-cut triangle unit of `G.triangleUnitGraph`, or there exists a maximal
diamond chain `E` whose two ends attach to distinct vertices of a single triangle unit `T` such that
removing `E` from `G.triangleUnitGraph` leaves a connected induced subgraph. -/
theorem exists_nonCut_triangleUnit_or_looping_diamondChain {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hT : ∃ T : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit T.supp) :
    (∃ T : G.triangleEdgeSubgraph.ConnectedComponent,
      G.IsTriangleUnit T.supp ∧ (G.triangleUnitGraph.induce {C | C ≠ T}).Connected) ∨
    (∃ (E : List G.triangleEdgeSubgraph.ConnectedComponent)
      (p q : Fin E.length → V)
      (T : G.triangleEdgeSubgraph.ConnectedComponent) (xa xb : V),
      E ≠ [] ∧ E.Nodup ∧
      (∀ C ∈ E, G.IsDiamondUnit C.supp) ∧
      G.IsTriangleUnit T.supp ∧ T ∉ E ∧
      xa ∈ T.supp ∧ xb ∈ T.supp ∧ xa ≠ xb ∧
      (∀ j : Fin E.length,
        p j ∈ E[j].supp ∧ q j ∈ E[j].supp ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j)) ∧
      (∃ hpos : 0 < E.length,
        G.Adj (p ⟨0, hpos⟩) xa ∧
        G.Adj (q ⟨E.length - 1, Nat.sub_lt hpos (by omega)⟩) xb) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < E.length,
        G.Adj (q ⟨j, by omega⟩) (p ⟨j + 1, hj⟩)) ∧
      (G.triangleUnitGraph.induce {C | C ∉ E}).Connected) := by
  classical
  have : Fintype G.triangleEdgeSubgraph.ConnectedComponent :=
    Fintype.ofSurjective G.triangleEdgeSubgraph.connectedComponentMk
      (fun C ↦ let ⟨v, hv⟩ := C.nonempty_supp; ⟨v, mem_supp_eq hv⟩)
  let Tri := {C : G.triangleEdgeSubgraph.ConnectedComponent // G.IsTriangleUnit C.supp}
  obtain ⟨T₁, hT₁⟩ := hT
  have hcard_tri : 2 ≤ Fintype.card Tri := by
    have heven := even_card_triangleUnits hconn hcf hreg hneK4
    have hcard_eq : Fintype.card Tri =
        (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
          G.IsTriangleUnit C.supp).card := Fintype.card_subtype _
    have hpos : 0 < Fintype.card Tri := Fintype.card_pos_iff.mpr ⟨⟨T₁, hT₁⟩⟩
    rw [Nat.even_iff] at heven
    omega
  let H : SimpleGraph Tri :=
    { Adj T₁ T₂ := T₁ ≠ T₂ ∧ ∃ w : G.triangleUnitGraph.Walk T₁.val T₂.val,
        ∀ C ∈ w.support, C ≠ T₁.val → C ≠ T₂.val → G.IsDiamondUnit C.supp
      symm := ⟨fun T₁ T₂ ⟨hne, w, hw⟩ ↦ ⟨hne.symm, w.reverse, fun C hC h1 h2 ↦
        hw C (by simpa [Walk.support_reverse] using hC) h2 h1⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hH_conn : H.Connected := by
    have hreach_of_walk : ∀ n : ℕ, ∀ A B : Tri,
        ∀ w : G.triangleUnitGraph.Walk A.val B.val, w.length ≤ n → H.Reachable A B := by
      intro n
      induction n with
      | zero =>
        intro A B w hw
        generalize ha : A.val = a at w
        generalize hb : B.val = b at w
        cases w with
        | nil =>
          have hAB : A = B := Subtype.ext (ha.trans hb.symm)
          rw [hAB]
        | cons _ _ => simp at hw
      | succ n ih =>
        intro A B w hw
        by_cases hAB : A = B
        · rw [hAB]
        · by_cases hint : ∀ C ∈ w.support, C ≠ A.val → C ≠ B.val → G.IsDiamondUnit C.supp
          · exact SimpleGraph.Adj.reachable ⟨hAB, w, hint⟩
          · push Not at hint
            obtain ⟨C, hCw, hCA, hCB, hnotD⟩ := hint
            have hCT : G.IsTriangleUnit C.supp :=
              (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
                hconn hcf hreg hneK4 C).resolve_right hnotD
            have hsplit := congrArg Walk.length (w.take_spec hCw)
            rw [Walk.length_append] at hsplit
            have htake_pos : 1 ≤ (w.takeUntil C hCw).length := by
              cases hq : w.takeUntil C hCw with
              | nil => exact absurd rfl hCA.symm
              | cons _ _ => simp
            have hdrop_pos : 1 ≤ (w.dropUntil C hCw).length := by
              cases hq : w.dropUntil C hCw with
              | nil => exact absurd rfl hCB
              | cons _ _ => simp
            exact (ih A ⟨C, hCT⟩ (w.takeUntil C hCw) (by omega)).trans
              (ih ⟨C, hCT⟩ B (w.dropUntil C hCw) (by omega))
    refine { nonempty := ⟨⟨T₁, hT₁⟩⟩, preconnected := fun A B ↦ ?_ }
    obtain ⟨w⟩ := connected_triangleUnitGraph hconn A.val B.val
    exact hreach_of_walk w.length A B w le_rfl
  obtain ⟨T, hT_noncut⟩ := exists_nonCutVertex_of_connected hH_conn hcard_tri
  by_cases hT_conn : (G.triangleUnitGraph.induce {C | C ≠ T.val}).Connected
  · exact Or.inl ⟨T.val, T.property, hT_conn⟩
  · right
    obtain ⟨⟨T₀, hT₀_ne⟩⟩ := hT_noncut.nonempty
    have hT₀_ne1 : T₀.val ≠ T.val := fun h ↦ hT₀_ne (Subtype.ext h)
    let UGraph := G.triangleUnitGraph.induce {C | C ≠ T.val}
    have hTri_lift : ∀ {A B : {S : Tri | S ≠ T}},
        (H.induce {S | S ≠ T}).Walk A B →
        UGraph.Reachable ⟨A.val.val, fun h ↦ A.property (Subtype.ext h)⟩
          ⟨B.val.val, fun h ↦ B.property (Subtype.ext h)⟩ := by
      intro A B p
      induction p with
      | nil => exact Reachable.rfl
      | @cons A B _ hAB _ ih =>
        obtain ⟨_, w, hw⟩ := hAB
        have hA_ne : A.val.val ≠ T.val := fun h ↦ A.property (Subtype.ext h)
        have hB_ne : B.val.val ≠ T.val := fun h ↦ B.property (Subtype.ext h)
        have h_avoid : ∀ X ∈ w.support, X ≠ T.val := by
          intro X hXw hXT
          by_cases hXA : X = A.val.val
          · exact hA_ne (hXA.symm.trans hXT)
          · by_cases hXB : X = B.val.val
            · exact hB_ne (hXB.symm.trans hXT)
            · exact not_isTriangleUnit_and_isDiamondUnit ⟨T.property, hXT ▸ hw X hXw hXA hXB⟩
        exact (walk_lift_induce w h_avoid).trans ih
    have hTri_reach : ∀ S : Tri, (hST : S ≠ T) →
        UGraph.Reachable ⟨T₀.val, hT₀_ne1⟩ ⟨S.val, fun h ↦ hST (Subtype.ext h)⟩ := by
      intro S hST
      obtain ⟨p⟩ := hT_noncut ⟨T₀, hT₀_ne⟩ ⟨S, hST⟩
      exact hTri_lift p
    have hex_unreach : ∃ (D₀ : G.triangleEdgeSubgraph.ConnectedComponent) (hD₀_ne : D₀ ≠ T.val),
        ¬ UGraph.Reachable ⟨T₀.val, hT₀_ne1⟩ ⟨D₀, hD₀_ne⟩ := by
      by_contra hall
      push Not at hall
      apply hT_conn
      exact { nonempty := ⟨⟨T₀.val, hT₀_ne1⟩⟩
              preconnected := fun a b ↦ (hall a.val a.property).symm.trans (hall b.val b.property) }
    obtain ⟨D₀, hD₀_ne, hD₀_unreach⟩ := hex_unreach
    have hD₀ : G.IsDiamondUnit D₀.supp := by
      refine (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
        hconn hcf hreg hneK4 D₀).resolve_left fun hD₀T ↦ ?_
      exact hD₀_unreach (hTri_reach ⟨D₀, hD₀T⟩ (fun h ↦ hD₀_ne (congrArg Subtype.val h)))
    obtain ⟨E, p, q, Ta, Tb, xa, xb, hE_ne, hE_nodup, hD₀_mem, hE_dia, hTa, hTb, hTa_not, hTb_not,
      hxa, hxb, hxa_ne_xb, hpq, ⟨hpos, hadj_a, hadj_b⟩, hstep, hbd⟩ :=
      exists_maximal_diamondChain_of_diamond hconn hcf hreg hneK4 D₀ hD₀ ⟨T₁, hT₁⟩
    have hE_ne_T : ∀ C ∈ E, C ≠ T.val := fun C hCE hCT ↦
      not_isTriangleUnit_and_isDiamondUnit ⟨T.property, hCT ▸ hE_dia C hCE⟩
    have hE_reach : ∀ (k : ℕ) (hk : k < E.length),
        UGraph.Reachable ⟨E[0]'hpos, hE_ne_T _ (List.getElem_mem hpos)⟩
          ⟨E[k]'hk, hE_ne_T _ (List.getElem_mem hk)⟩ := by
      intro k hk
      induction k with
      | zero => exact Reachable.rfl
      | succ k ih =>
        have hklt : k < E.length := by omega
        have hne_adj : E[k]'hklt ≠ E[k + 1]'hk := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp hE_nodup
            (a₁ := ⟨k, hklt⟩) (a₂ := ⟨k + 1, hk⟩) heq
          have hval := congrArg Fin.val hinj
          dsimp at hval; omega
        have hadj_step : UGraph.Adj ⟨E[k]'hklt, hE_ne_T _ (List.getElem_mem hklt)⟩
            ⟨E[k + 1]'hk, hE_ne_T _ (List.getElem_mem hk)⟩ :=
          triangleUnitGraph_adj.mpr ⟨hne_adj, q ⟨k, hklt⟩, (hpq ⟨k, hklt⟩).2.1,
            p ⟨k + 1, hk⟩, (hpq ⟨k + 1, hk⟩).1, hstep k hk⟩
        exact (ih hklt).trans hadj_step.reachable
    obtain ⟨k₀, hk₀, hEk₀⟩ := List.mem_iff_getElem.mp hD₀_mem
    have hE0_to_D0 : UGraph.Reachable ⟨E[0]'hpos, hE_ne_T _ (List.getElem_mem hpos)⟩
        ⟨D₀, hD₀_ne⟩ := by
      have h := hE_reach k₀ hk₀
      convert h using 2
      exact hEk₀.symm
    have hTa_eq : Ta = T.val := by
      by_contra hTa_ne
      have h1 : UGraph.Reachable ⟨T₀.val, hT₀_ne1⟩ ⟨Ta, hTa_ne⟩ :=
        hTri_reach ⟨Ta, hTa⟩ (fun h ↦ hTa_ne (congrArg Subtype.val h))
      have hne_a : Ta ≠ E[0]'hpos := fun h ↦ hTa_not (h ▸ List.getElem_mem hpos)
      have hadj_Ta : UGraph.Adj ⟨Ta, hTa_ne⟩ ⟨E[0]'hpos, hE_ne_T _ (List.getElem_mem hpos)⟩ :=
        triangleUnitGraph_adj.mpr ⟨hne_a, xa, hxa, p ⟨0, hpos⟩, (hpq ⟨0, hpos⟩).1, hadj_a.symm⟩
      exact hD₀_unreach ((h1.trans hadj_Ta.reachable).trans hE0_to_D0)
    have hTb_eq : Tb = T.val := by
      by_contra hTb_ne
      have h1 : UGraph.Reachable ⟨T₀.val, hT₀_ne1⟩ ⟨Tb, hTb_ne⟩ :=
        hTri_reach ⟨Tb, hTb⟩ (fun h ↦ hTb_ne (congrArg Subtype.val h))
      have hlast : E.length - 1 < E.length := Nat.sub_lt hpos (by omega)
      have hne_b : Tb ≠ E[E.length - 1]'hlast := fun h ↦ hTb_not (h ▸ List.getElem_mem hlast)
      have hadj_Tb : UGraph.Adj ⟨Tb, hTb_ne⟩
          ⟨E[E.length - 1]'hlast, hE_ne_T _ (List.getElem_mem hlast)⟩ :=
        triangleUnitGraph_adj.mpr
          ⟨hne_b, xb, hxb, q ⟨E.length - 1, hlast⟩, (hpq ⟨E.length - 1, hlast⟩).2.1, hadj_b.symm⟩
      exact hD₀_unreach
        (((h1.trans hadj_Tb.reachable).trans (hE_reach (E.length - 1) hlast).symm).trans hE0_to_D0)
    have hind_conn : (G.triangleUnitGraph.induce {C | C ∉ E}).Connected := by
      refine { nonempty := ⟨⟨T.val, hTa_eq ▸ hTa_not⟩⟩, preconnected := ?_ }
      rintro ⟨A, hA⟩ ⟨B, hB⟩
      obtain ⟨w₀⟩ := connected_triangleUnitGraph hconn A B
      let w : G.triangleUnitGraph.Walk A B := w₀.toPath.val
      have hw_avoid : ∀ C ∈ w.support, C ∉ E :=
        not_mem_support_of_isPath_of_boundary_singleton (b := T.val) (S := {C | C ∈ E})
          w₀.toPath.property hA hB (fun X hXE Y hYnot hadj _ ↦ by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hXE
            rcases hbd ⟨j, hj⟩ Y hadj with hYE | rfl | rfl
            · exact absurd hYE hYnot
            · exact hTa_eq
            · exact hTb_eq)
      exact walk_lift_induce w hw_avoid
    exact ⟨E, p, q, T.val, xa, xb, hE_ne, hE_nodup, hE_dia, T.property, hTa_eq ▸ hTa_not,
      hTa_eq ▸ hxa, hTb_eq ▸ hxb, hxa_ne_xb, hpq, ⟨hpos, hadj_a, hadj_b⟩, hstep, hind_conn⟩

end DiamondChains

end SimpleGraph
