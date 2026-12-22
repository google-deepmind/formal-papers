module

public import PaperLib.Combinatorics.GrundyDomination.DiamondNecklaceForcing
public import PaperLib.Combinatorics.SimpleGraph.ClawFreeChains

import Mathlib.Data.Set.Card

/-!
# Zero Forcing Upper Bounds for Claw-Free Cubic Graphs

Establishes upper bounds on the zero forcing number of connected claw-free $3$-regular graphs
$G \not\cong K_4$ in terms of the number of triangle and diamond units of their canonical unit
decomposition `G.triangleEdgeSubgraph.ConnectedComponent`.

All proofs use only standard Lean axioms.

## Main Results

- `SimpleGraph.zeroForcingNumber_le_card_units_add_one_of_exists_triangleUnit`: if $G$ is a
  connected claw-free $3$-regular graph not isomorphic to $K_4$ that contains at least one
  triangle unit, then $Z(G) \le u(G) + 1$, where $u(G)$ is the number of units of $G$.
- `SimpleGraph.zeroForcingNumber_le_card_units_of_forall_isTriangleUnit`: if $G$ is a connected
  claw-free $3$-regular graph not isomorphic to $K_4$ whose units are all triangle units and
  $u(G) \ge 4$, then $Z(G) \le u(G)$.
-/

public section

namespace SimpleGraph

private lemma mk_eq_of_mem_supp {V : Type*} {G : SimpleGraph V}
    {C : G.triangleEdgeSubgraph.ConnectedComponent} {x : V} (hx : x ∈ C.supp) :
    G.triangleEdgeSubgraph.connectedComponentMk x = C :=
  (ConnectedComponent.mem_supp_iff C x).mp hx

private lemma mk_ne_of_not_mem_supp {V : Type*} {G : SimpleGraph V}
    {C : G.triangleEdgeSubgraph.ConnectedComponent} {x : V} (hx : x ∉ C.supp) :
    G.triangleEdgeSubgraph.connectedComponentMk x ≠ C :=
  fun h ↦ hx ((ConnectedComponent.mem_supp_iff C x).mpr h)

private lemma not_mem_supp_of_ne {V : Type*} {G : SimpleGraph V}
    {C₁ C₂ : G.triangleEdgeSubgraph.ConnectedComponent} {x : V}
    (hne : C₁ ≠ C₂) (hx : x ∈ C₁.supp) : x ∉ C₂.supp :=
  fun h ↦ hne ((mk_eq_of_mem_supp hx).symm.trans (mk_eq_of_mem_supp h))

private lemma not_mem_supp_mk_of_not_mem {V : Type*} {G : SimpleGraph V}
    {C : G.triangleEdgeSubgraph.ConnectedComponent} {x u : V}
    (hx : x ∈ C.supp) (hu : u ∉ C.supp) :
    x ∉ (G.triangleEdgeSubgraph.connectedComponentMk u).supp :=
  fun h ↦ hu ((ConnectedComponent.mem_supp_iff C u).mpr
    ((mk_eq_of_mem_supp h).symm.trans (mk_eq_of_mem_supp hx)))

private lemma zeroForcingNumber_le_of_forall_unit_subset {V : Type*}
    {G : SimpleGraph V} {B : Finset V} {k : ℕ} (hcard : B.card ≤ k)
    (hcov : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent,
      C.supp ⊆ G.zeroForcingClosure (B : Set V)) :
    G.zeroForcingNumber ≤ k := by
  have hzf : G.IsZeroForcingSet (B : Set V) := by
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
    intro v
    exact hcov (G.triangleEdgeSubgraph.connectedComponentMk v)
      ((ConnectedComponent.mem_supp_iff _ v).mpr rfl)
  calc G.zeroForcingNumber ≤ (B : Set V).ncard := zeroForcingNumber_le_of_isZeroForcingSet hzf
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ k := hcard

/-- Primitive A: any unit (triangle or diamond) can be forced from at most three initial vertices
placed inside the zero forcing closure. -/
private lemma exists_start_finset_of_unit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (U : G.triangleEdgeSubgraph.ConnectedComponent) :
    ∃ S₀ : Finset V, S₀.card ≤ 3 ∧
      ∀ B : Set V, (S₀ : Set V) ⊆ G.zeroForcingClosure B → U.supp ⊆ G.zeroForcingClosure B := by
  classical
  rcases connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
      hconn hcf hreg hneK4 U with hT | hD
  · obtain ⟨a, b, c, _, _, _, hU, _, _, _⟩ := isTriangleUnit_iff.mp hT
    refine ⟨{a, b, c}, ?_, fun B hsub ↦ ?_⟩
    · calc ({a, b, c} : Finset V).card ≤ ({b, c} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c} : Finset V).card + 1 + 1 := by grw [Finset.card_insert_le]
        _ = 3 := by simp
    · rw [hU]
      intro v hv
      exact hsub (by simpa using hv)
  · obtain ⟨p, q, a, b, hpq, hpa, hpb, hqa, hqb, hab, hU, hnpq,
        hpa', hpb', hqa', hqb', hab'⟩ := isDiamondUnit_iff.mp hD
    have hNa : G.neighborSet a = {p, q, b} :=
      (diamondUnit_portals_spec hcf hreg hpq hpa hpb hqa hqb hab hU hnpq
        hpa' hpb' hqa' hqb' hab').1
    refine ⟨{p, a, b}, ?_, fun B hsub ↦ ?_⟩
    · calc ({p, a, b} : Finset V).card ≤ ({a, b} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({b} : Finset V).card + 1 + 1 := by grw [Finset.card_insert_le]
        _ = 3 := by simp
    · have hpK : p ∈ G.zeroForcingClosure B := hsub (by simp)
      have haK : a ∈ G.zeroForcingClosure B := hsub (by simp)
      have hbK : b ∈ G.zeroForcingClosure B := hsub (by simp)
      have hqK : q ∈ G.zeroForcingClosure B := by
        refine mem_zeroForcingClosure_of_forall_adj_ne_mem haK hqa'.symm fun w haw hwq ↦ ?_
        have hw : w ∈ ({p, q, b} : Set V) := hNa ▸ haw
        rcases hw with rfl | rfl | rfl
        · exact hpK
        · exact absurd rfl hwq
        · exact hbK
      rw [hU]
      intro v hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption

/-- Primitive B: if the entire unit of `u` lies in the zero forcing closure and `v` is an external
neighbor of `u`, then `u` forces `v` into the zero forcing closure. -/
private lemma portal_mem_closure_of_unit_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    {B : Set V} {u v : V}
    (hv : v ∉ (G.triangleEdgeSubgraph.connectedComponentMk u).supp) (huv : G.Adj u v)
    (hsub : (G.triangleEdgeSubgraph.connectedComponentMk u).supp ⊆ G.zeroForcingClosure B) :
    v ∈ G.zeroForcingClosure B := by
  have huK : u ∈ G.zeroForcingClosure B := hsub ((ConnectedComponent.mem_supp_iff _ u).mpr rfl)
  have hportal : G.IsClawFreePortal u := isClawFreePortal_iff.mpr ⟨v, hv, huv⟩
  obtain ⟨y, _, huniq⟩ :=
    existsUnique_externalNeighbor_of_isClawFreePortal hconn hcf hreg hneK4 hportal
  have hvy : v = y := huniq v ⟨hv, huv⟩
  refine mem_zeroForcingClosure_of_forall_adj_ne_mem huK huv fun w huw hwv ↦ ?_
  by_cases hw : w ∈ (G.triangleEdgeSubgraph.connectedComponentMk u).supp
  · exact hsub hw
  · exact absurd ((huniq w ⟨hw, huw⟩).trans hvy.symm) hwv

private lemma diamond_step_of_portal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    {U : G.triangleEdgeSubgraph.ConnectedComponent} {p q a b u : V}
    (hU : U.supp = {p, q, a, b}) (hpb' : G.Adj p b) (hqa' : G.Adj q a)
    (hNa : G.neighborSet a = {p, q, b}) (hNp : G.neighborSet p = {a, b, u})
    (hu : u ∉ U.supp) (hup : G.Adj u p) :
    ∀ B : Set V,
      (G.triangleEdgeSubgraph.connectedComponentMk u).supp ⊆ G.zeroForcingClosure B →
      a ∈ G.zeroForcingClosure B → U.supp ⊆ G.zeroForcingClosure B := by
  intro B hsub_u haK
  have hp_not_u : p ∉ (G.triangleEdgeSubgraph.connectedComponentMk u).supp :=
    not_mem_supp_mk_of_not_mem (by rw [hU]; simp) hu
  have huK : u ∈ G.zeroForcingClosure B := hsub_u ((ConnectedComponent.mem_supp_iff _ u).mpr rfl)
  have hpK : p ∈ G.zeroForcingClosure B :=
    portal_mem_closure_of_unit_subset hconn hcf hreg hneK4 hp_not_u hup hsub_u
  have hbK : b ∈ G.zeroForcingClosure B := by
    refine mem_zeroForcingClosure_of_forall_adj_ne_mem hpK hpb' fun w hpw hwb ↦ ?_
    have hw : w ∈ ({a, b, u} : Set V) := hNp ▸ hpw
    rcases hw with rfl | rfl | rfl
    · exact haK
    · exact absurd rfl hwb
    · exact huK
  have hqK : q ∈ G.zeroForcingClosure B := by
    refine mem_zeroForcingClosure_of_forall_adj_ne_mem haK hqa'.symm fun w haw hwq ↦ ?_
    have hw : w ∈ ({p, q, b} : Set V) := hNa ▸ haw
    rcases hw with rfl | rfl | rfl
    · exact hpK
    · exact absurd rfl hwq
    · exact hbK
  rw [hU]
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

/-- Primitive C: entering any unit `U` along an external edge `u — x` (`x ∈ U.supp`,
`u ∉ U.supp`) requires adding at most one vertex `y ∈ U.supp` to force all of `U`. -/
private lemma exists_step_vertex_of_unit_portal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (U : G.triangleEdgeSubgraph.ConnectedComponent) {x u : V}
    (hx : x ∈ U.supp) (hu : u ∉ U.supp) (hux : G.Adj u x) :
    ∃ y ∈ U.supp, ∀ B : Set V,
      (G.triangleEdgeSubgraph.connectedComponentMk u).supp ⊆ G.zeroForcingClosure B →
      y ∈ G.zeroForcingClosure B → U.supp ⊆ G.zeroForcingClosure B := by
  have hmk_x : G.triangleEdgeSubgraph.connectedComponentMk x = U := mk_eq_of_mem_supp hx
  have hx_not_u : x ∉ (G.triangleEdgeSubgraph.connectedComponentMk u).supp :=
    not_mem_supp_mk_of_not_mem hx hu
  rcases connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
      hconn hcf hreg hneK4 U with hT | hD
  · have hNx : G.neighborSet x = (U.supp \ {x}) ∪ {u} :=
      (triangleUnit_portals_spec hreg hT).2.1 x hx u hu hux.symm
    obtain ⟨a, b, c, hab, hac, hbc, hU, hab', hac', hbc'⟩ := isTriangleUnit_iff.mp hT
    have htri : ∃ y z : V, y ∈ U.supp ∧ U.supp = {x, y, z} ∧ G.Adj x z := by
      rw [hU] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact ⟨b, c, by simp, rfl, hac'⟩
      · exact ⟨a, c, by simp, by ext w; simp; tauto, hbc'⟩
      · exact ⟨a, b, by simp, by ext w; simp; tauto, hbc'.symm⟩
    obtain ⟨y, z, hyU, hUxyz, hxz⟩ := htri
    refine ⟨y, hyU, fun B hsub_u hyK ↦ ?_⟩
    have huK : u ∈ G.zeroForcingClosure B := hsub_u ((ConnectedComponent.mem_supp_iff _ u).mpr rfl)
    have hxK : x ∈ G.zeroForcingClosure B :=
      portal_mem_closure_of_unit_subset hconn hcf hreg hneK4 hx_not_u hux hsub_u
    have hzK : z ∈ G.zeroForcingClosure B := by
      refine mem_zeroForcingClosure_of_forall_adj_ne_mem hxK hxz fun w hxw hwz ↦ ?_
      have hw : w ∈ (U.supp \ {x}) ∪ {u} := hNx ▸ hxw
      rcases hw with ⟨hwU, hwx⟩ | rfl
      · rw [hUxyz] at hwU
        rcases hwU with rfl | rfl | rfl
        · exact absurd rfl hwx
        · exact hyK
        · exact absurd rfl hwz
      · exact huK
    rw [hUxyz]
    intro v hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · obtain ⟨p, q, a, b, hpq, hpa, hpb, hqa, hqb, hab, hU, hnpq,
        hpa', hpb', hqa', hqb', hab'⟩ := isDiamondUnit_iff.mp hD
    have hspec := diamondUnit_portals_spec hcf hreg hpq hpa hpb hqa hqb hab hU hnpq
      hpa' hpb' hqa' hqb' hab'
    have hx_mem : x ∈ ({p, q, a, b} : Set V) := hU ▸ hx
    rcases hx_mem with rfl | rfl | rfl | rfl
    · obtain ⟨p', ⟨hp'not, hpp', hNp'⟩, _⟩ := hspec.2.2.1
      have hportal : G.IsClawFreePortal x :=
        isClawFreePortal_iff.mpr ⟨u, hmk_x.symm ▸ hu, hux.symm⟩
      obtain ⟨w, _, huniq⟩ :=
        existsUnique_externalNeighbor_of_isClawFreePortal hconn hcf hreg hneK4 hportal
      have hup' : u = p' :=
        (huniq u ⟨hmk_x.symm ▸ hu, hux.symm⟩).trans (huniq p' ⟨hmk_x.symm ▸ hp'not, hpp'⟩).symm
      exact ⟨a, by rw [hU]; simp, diamond_step_of_portal hconn hcf hreg hneK4
        hU hpb' hqa' hspec.1 (hup' ▸ hNp') hu hux⟩
    · obtain ⟨q', ⟨hq'not, hqq', hNq'⟩, _⟩ := hspec.2.2.2.1
      have hportal : G.IsClawFreePortal x :=
        isClawFreePortal_iff.mpr ⟨u, hmk_x.symm ▸ hu, hux.symm⟩
      obtain ⟨w, _, huniq⟩ :=
        existsUnique_externalNeighbor_of_isClawFreePortal hconn hcf hreg hneK4 hportal
      have huq' : u = q' :=
        (huniq u ⟨hmk_x.symm ▸ hu, hux.symm⟩).trans (huniq q' ⟨hmk_x.symm ▸ hq'not, hqq'⟩).symm
      have hU' : U.supp = {x, p, a, b} := by rw [hU]; ext w; simp; tauto
      have hNa' : G.neighborSet a = {x, p, b} := by rw [hspec.1]; ext w; simp; tauto
      exact ⟨a, by rw [hU]; simp, diamond_step_of_portal hconn hcf hreg hneK4
        hU' hqb' hpa' hNa' (huq' ▸ hNq') hu hux⟩
    · have hu_in : u ∈ ({p, q, b} : Set V) := hspec.1 ▸ hux.symm
      exact absurd (by rw [hU]; rcases hu_in with rfl | rfl | rfl <;> simp) hu
    · have hu_in : u ∈ ({p, q, a} : Set V) := hspec.2.1 ▸ hux.symm
      exact absurd (by rw [hU]; rcases hu_in with rfl | rfl | rfl <;> simp) hu

/-- Primitive D: a triangle unit `T` is forced for free once two distinct vertices of `T` have
external neighbors in already-forced units. -/
private lemma triangleUnit_subset_closure_of_two_external {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    {T : G.triangleEdgeSubgraph.ConnectedComponent} (hT : G.IsTriangleUnit T.supp)
    {B : Set V} {x y ux uy : V}
    (hx : x ∈ T.supp) (hy : y ∈ T.supp) (hxy : x ≠ y)
    (hux_not : ux ∉ T.supp) (huy_not : uy ∉ T.supp)
    (hux : G.Adj x ux) (huy : G.Adj y uy)
    (hsub_ux : (G.triangleEdgeSubgraph.connectedComponentMk ux).supp ⊆ G.zeroForcingClosure B)
    (hsub_uy : (G.triangleEdgeSubgraph.connectedComponentMk uy).supp ⊆ G.zeroForcingClosure B) :
    T.supp ⊆ G.zeroForcingClosure B := by
  have hx_not_ux : x ∉ (G.triangleEdgeSubgraph.connectedComponentMk ux).supp :=
    not_mem_supp_mk_of_not_mem hx hux_not
  have hy_not_uy : y ∉ (G.triangleEdgeSubgraph.connectedComponentMk uy).supp :=
    not_mem_supp_mk_of_not_mem hy huy_not
  have huxK : ux ∈ G.zeroForcingClosure B :=
    hsub_ux ((ConnectedComponent.mem_supp_iff _ ux).mpr rfl)
  have hxK : x ∈ G.zeroForcingClosure B :=
    portal_mem_closure_of_unit_subset hconn hcf hreg hneK4 hx_not_ux hux.symm hsub_ux
  have hyK : y ∈ G.zeroForcingClosure B :=
    portal_mem_closure_of_unit_subset hconn hcf hreg hneK4 hy_not_uy huy.symm hsub_uy
  have hNx : G.neighborSet x = (T.supp \ {x}) ∪ {ux} :=
    (triangleUnit_portals_spec hreg hT).2.1 x hx ux hux_not hux
  obtain ⟨a, b, c, _, _, _, hTsupp, hab', hac', hbc'⟩ := isTriangleUnit_iff.mp hT
  have hthird : ∀ z ∈ T.supp, z ≠ x → z ≠ y →
      G.Adj x z ∧ ∀ w ∈ T.supp, w ≠ x → w ≠ z → w = y := by
    intro z hz hzx hzy
    rw [hTsupp] at hx hy hz
    constructor
    · rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      · exact absurd rfl hzx
      · exact hab'
      · exact hac'
      · exact hab'.symm
      · exact absurd rfl hzx
      · exact hbc'
      · exact hac'.symm
      · exact hbc'.symm
      · exact absurd rfl hzx
    · intro w hw hwx hwz
      rw [hTsupp] at hw
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl hxy | exact absurd rfl hzx | exact absurd rfl hzy |
          exact absurd rfl hwx | exact absurd rfl hwz
  intro z hz
  by_cases hzx : z = x
  · exact hzx ▸ hxK
  by_cases hzy : z = y
  · exact hzy ▸ hyK
  obtain ⟨hxz, huniq⟩ := hthird z hz hzx hzy
  refine mem_zeroForcingClosure_of_forall_adj_ne_mem hxK hxz fun w hxw hwz ↦ ?_
  have hw : w ∈ (T.supp \ {x}) ∪ {ux} := hNx ▸ hxw
  rcases hw with ⟨hwT, hwx⟩ | rfl
  · exact (huniq w hwT hwx hwz) ▸ hyK
  · exact huxK

/-- Corollary of Primitive D: if every unit other than a triangle unit `T` already lies in the
zero forcing closure, then `T` also lies in the zero forcing closure. -/
private lemma triangleUnit_subset_closure_of_all_other_units {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    {T : G.triangleEdgeSubgraph.ConnectedComponent} (hT : G.IsTriangleUnit T.supp)
    {B : Set V}
    (hother : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent,
      C ≠ T → C.supp ⊆ G.zeroForcingClosure B) :
    T.supp ⊆ G.zeroForcingClosure B := by
  obtain ⟨a, b, _, hab, _, _, hTsupp, _, _, _⟩ := isTriangleUnit_iff.mp hT
  have haT : a ∈ T.supp := by rw [hTsupp]; simp
  have hbT : b ∈ T.supp := by rw [hTsupp]; simp
  obtain ⟨ua, ⟨hua_not, haua⟩, _⟩ := (triangleUnit_portals_spec hreg hT).1 a haT
  obtain ⟨ub, ⟨hub_not, hbub⟩, _⟩ := (triangleUnit_portals_spec hreg hT).1 b hbT
  exact triangleUnit_subset_closure_of_two_external hconn hcf hreg hneK4 hT
    haT hbT hab hua_not hub_not haua hbub
    (hother _ (mk_ne_of_not_mem_supp hua_not)) (hother _ (mk_ne_of_not_mem_supp hub_not))

/-- Primitive E: given a connected induced set of units `S` containing a root `r ∈ Free ⊆ S`
whose units in `Free` are already forced by `B₀`, adding at most `|S \ Free|` vertices forces
all units in `S`. -/
private lemma exists_forcing_extension_of_connected_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    [DecidableEq G.triangleEdgeSubgraph.ConnectedComponent]
    (S Free : Finset G.triangleEdgeSubgraph.ConnectedComponent)
    (hS : (G.triangleUnitGraph.induce (S : Set _)).Connected)
    (r : G.triangleEdgeSubgraph.ConnectedComponent) (hrS : r ∈ S) (hrFree : r ∈ Free)
    (B₀ : Finset V)
    (hFree : ∀ C ∈ Free, C.supp ⊆ G.zeroForcingClosure (B₀ : Set V)) :
    ∃ B₁ : Finset V,
      B₁.card ≤ (S \ Free).card ∧
      ∀ C ∈ S, C.supp ⊆ G.zeroForcingClosure ((B₀ ∪ B₁ : Finset V) : Set V) := by
  classical
  obtain ⟨e, he0, hprev⟩ := exists_connectedPrefixOrder_of_connected hS ⟨r, hrS⟩
  let n := Fintype.card (S : Set G.triangleEdgeSubgraph.ConnectedComponent)
  have hstep : ∀ i : Fin n, 0 < i.val →
      ∃ j : Fin n, j.val < i.val ∧ ∃ y : V,
        ∀ B : Set V, (e j).val.supp ⊆ G.zeroForcingClosure B →
          y ∈ G.zeroForcingClosure B → (e i).val.supp ⊆ G.zeroForcingClosure B := by
    intro i hi
    obtain ⟨j, hji, hadj⟩ := hprev i hi
    obtain ⟨hne, u, hu, x, hx, hux⟩ := triangleUnitGraph_adj.mp hadj
    obtain ⟨y, _, hy_spec⟩ := exists_step_vertex_of_unit_portal hconn hcf hreg hneK4 (e i).val
      hx (not_mem_supp_of_ne hne hu) hux
    exact ⟨j, hji, y, fun B hj hy ↦ hy_spec B ((mk_eq_of_mem_supp hu).symm ▸ hj) hy⟩
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ (e i).val ∉ Free
  let defaultV : V := hconn.nonempty.some
  let stepV : Fin n → V := fun i ↦
    if hi : 0 < i.val then (hstep i hi).choose_spec.2.choose else defaultV
  let B₁ : Finset V := I.image stepV
  have hI_card : I.card ≤ (S \ Free).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ (e i).val) ?_ ?_
    · intro i hi
      simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨(e i).property, hi⟩)
    · intro i₁ _ i₂ _ heq
      exact e.injective (Subtype.ext heq)
  have hB₁_card : B₁.card ≤ (S \ Free).card := Finset.card_image_le.trans hI_card
  have hB₀_sub : (B₀ : Set V) ⊆ ((B₀ ∪ B₁ : Finset V) : Set V) := fun v hv ↦ by simp [hv]
  have hcov_fin : ∀ k : ℕ, ∀ i : Fin n, i.val = k →
      (e i).val.supp ⊆ G.zeroForcingClosure ((B₀ ∪ B₁ : Finset V) : Set V) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hik
      by_cases hiFree : (e i).val ∈ Free
      · exact (hFree (e i).val hiFree).trans (G.zeroForcingClosure_mono hB₀_sub)
      · have hi_pos : 0 < i.val := by
          by_contra h0
          have hi0 : i = ⟨0, Fintype.card_pos_iff.mpr hS.nonempty⟩ :=
            Fin.ext (Nat.eq_zero_of_not_pos h0)
          have heq : (e i).val = r := by rw [hi0, he0]
          exact hiFree (heq ▸ hrFree)
        have hiI : i ∈ I := by simp [I, hiFree]
        have hstep_mem : stepV i ∈ G.zeroForcingClosure ((B₀ ∪ B₁ : Finset V) : Set V) :=
          G.subset_zeroForcingClosure _ (Finset.mem_coe.mpr
            (Finset.mem_union_right B₀ (Finset.mem_image_of_mem stepV hiI)))
        set j := (hstep i hi_pos).choose
        have hji : j.val < i.val := (hstep i hi_pos).choose_spec.1
        have hspec := (hstep i hi_pos).choose_spec.2.choose_spec
        have hj_cov : (e j).val.supp ⊆ G.zeroForcingClosure ((B₀ ∪ B₁ : Finset V) : Set V) :=
          ih j.val (hik ▸ hji) j rfl
        have hstep_eq : stepV i = (hstep i hi_pos).choose_spec.2.choose := by
          simp [stepV, hi_pos]
        exact hspec ((B₀ ∪ B₁ : Finset V) : Set V) hj_cov (hstep_eq ▸ hstep_mem)
  refine ⟨B₁, hB₁_card, fun C hCS ↦ ?_⟩
  let i : Fin n := e.symm ⟨C, hCS⟩
  have hei : (e i).val = C := by simp [i]
  simpa [hei] using hcov_fin i.val i rfl

private lemma two_le_card_units_of_exists_triangleUnit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    [Fintype G.triangleEdgeSubgraph.ConnectedComponent]
    (hT : ∃ T : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit T.supp) :
    2 ≤ Fintype.card G.triangleEdgeSubgraph.ConnectedComponent := by
  classical
  obtain ⟨T, hTT⟩ := hT
  have heven := even_card_triangleUnits hconn hcf hreg hneK4
  let tri : Finset G.triangleEdgeSubgraph.ConnectedComponent :=
    Finset.univ.filter fun C ↦ G.IsTriangleUnit C.supp
  change Even tri.card at heven
  have hpos : 0 < tri.card := Finset.card_pos.mpr ⟨T, by simp [tri, hTT]⟩
  have hle : tri.card ≤ Fintype.card G.triangleEdgeSubgraph.ConnectedComponent :=
    Finset.card_le_univ tri
  rw [Nat.even_iff] at heven
  omega

/-- If a connected claw-free $3$-regular graph $G \not\cong K_4$ contains at least one triangle
unit, then its zero forcing number is at most the number of units plus one. -/
theorem zeroForcingNumber_le_card_units_add_one_of_exists_triangleUnit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    [Fintype G.triangleEdgeSubgraph.ConnectedComponent]
    (hT : ∃ T : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit T.supp) :
    G.zeroForcingNumber ≤ Fintype.card G.triangleEdgeSubgraph.ConnectedComponent + 1 := by
  classical
  set m := Fintype.card G.triangleEdgeSubgraph.ConnectedComponent
  have hm2 : 2 ≤ m := two_le_card_units_of_exists_triangleUnit hconn hcf hreg hneK4 hT
  rcases exists_nonCut_triangleUnit_or_looping_diamondChain hconn hcf hreg hneK4 hT with
    ⟨T, hTT, hconn_S⟩ |
    ⟨E, p, q, T, xa, xb, _, hEnodup, _, hTT, hTnotE, hxa, hxb, hxab,
      hpq_spec, ⟨hpos, hadj0, hadjlast⟩, hchain, hconn_notE⟩
  · let S : Finset G.triangleEdgeSubgraph.ConnectedComponent := Finset.univ.erase T
    have hS_coe : (S : Set G.triangleEdgeSubgraph.ConnectedComponent) = {C | C ≠ T} := by
      ext C; simp [S]
    have hS_conn : (G.triangleUnitGraph.induce (S : Set _)).Connected := hS_coe ▸ hconn_S
    have hS_card : S.card = m - 1 := by simp [S, m]
    obtain ⟨r, hrS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨B₀, hB₀_card, hB₀_spec⟩ := exists_start_finset_of_unit hconn hcf hreg hneK4 r
    have hr_cov : r.supp ⊆ G.zeroForcingClosure (B₀ : Set V) :=
      hB₀_spec (B₀ : Set V) (G.subset_zeroForcingClosure _)
    obtain ⟨B₁, hB₁_card, hB₁_cov⟩ := exists_forcing_extension_of_connected_induce
      hconn hcf hreg hneK4 S {r} hS_conn r hrS (by simp) B₀
      (fun C hC ↦ by rw [Finset.mem_singleton.mp hC]; exact hr_cov)
    have hdiff_card : (S \ {r}).card = m - 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hrS),
        Finset.card_singleton, hS_card]
      omega
    have hcard : (B₀ ∪ B₁).card ≤ m + 1 := by
      calc (B₀ ∪ B₁).card ≤ B₀.card + B₁.card := Finset.card_union_le B₀ B₁
        _ ≤ 3 + (m - 2) := by omega
        _ = m + 1 := by omega
    refine zeroForcingNumber_le_of_forall_unit_subset hcard fun C ↦ ?_
    by_cases hCT : C = T
    · subst hCT
      exact triangleUnit_subset_closure_of_all_other_units hconn hcf hreg hneK4 hTT
        fun C' hC' ↦ hB₁_cov C' (by simp [S, hC'])
    · exact hB₁_cov C (by simp [S, hCT])
  · obtain ⟨S₀, hS₀_card, hS₀_spec⟩ :=
      exists_start_finset_of_unit hconn hcf hreg hneK4 E[0]
    have hstepE : ∀ j : Fin (E.length - 1),
        ∃ y : V, ∀ B : Set V,
          E[j.val].supp ⊆ G.zeroForcingClosure B →
          y ∈ G.zeroForcingClosure B →
          E[j.val + 1].supp ⊆ G.zeroForcingClosure B := by
      intro j
      let j0 : Fin E.length := ⟨j.val, by omega⟩
      let j1 : Fin E.length := ⟨j.val + 1, by omega⟩
      have hne : E[j0] ≠ E[j1] := fun heq ↦ by
        have hidx : j0.val = j1.val := (List.Nodup.getElem_inj_iff hEnodup).mp heq
        simp [j0, j1] at hidx
      have hq_mem : q j0 ∈ E[j0].supp := (hpq_spec j0).2.1
      have hp_mem : p j1 ∈ E[j1].supp := (hpq_spec j1).1
      obtain ⟨y, _, hy_spec⟩ := exists_step_vertex_of_unit_portal hconn hcf hreg hneK4 E[j1]
        hp_mem (not_mem_supp_of_ne hne hq_mem) (hchain j.val (by omega))
      exact ⟨y, fun B hj hy ↦ hy_spec B ((mk_eq_of_mem_supp hq_mem).symm ▸ hj) hy⟩
    let stepE : Fin (E.length - 1) → V := fun j ↦ (hstepE j).choose
    let B_E : Finset V := S₀ ∪ Finset.univ.image stepE
    have hBE_card : B_E.card ≤ E.length + 2 := by
      have himg : (Finset.univ.image stepE).card ≤ E.length - 1 := by
        calc (Finset.univ.image stepE).card ≤ (Finset.univ : Finset (Fin (E.length - 1))).card :=
              Finset.card_image_le
          _ = E.length - 1 := by simp
      calc B_E.card ≤ S₀.card + (Finset.univ.image stepE).card := Finset.card_union_le _ _
        _ ≤ 3 + (E.length - 1) := by omega
        _ = E.length + 2 := by omega
    have hE_cov : ∀ k : ℕ, ∀ hk : k < E.length,
        E[k].supp ⊆ G.zeroForcingClosure (B_E : Set V) := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact hS₀_spec (B_E : Set V)
          ((by intro v hv; simp [B_E, hv] : (S₀ : Set V) ⊆ (B_E : Set V)).trans
            (G.subset_zeroForcingClosure _))
      | succ k ih =>
        intro hk
        have hstep_mem : stepE ⟨k, by omega⟩ ∈ G.zeroForcingClosure (B_E : Set V) :=
          G.subset_zeroForcingClosure _ (Finset.mem_coe.mpr
            (Finset.mem_union_right S₀ (Finset.mem_image_of_mem stepE (Finset.mem_univ _))))
        exact (hstepE ⟨k, by omega⟩).choose_spec (B_E : Set V) (ih (by omega)) hstep_mem
    have hT_cov : T.supp ⊆ G.zeroForcingClosure (B_E : Set V) := by
      let i0 : Fin E.length := ⟨0, hpos⟩
      let il : Fin E.length := ⟨E.length - 1, Nat.sub_lt hpos (by omega)⟩
      have h0_ne : E[i0] ≠ T := fun h ↦ hTnotE (h ▸ List.getElem_mem _)
      have hl_ne : E[il] ≠ T := fun h ↦ hTnotE (h ▸ List.getElem_mem _)
      have hp0_mem : p i0 ∈ E[i0].supp := (hpq_spec i0).1
      have hql_mem : q il ∈ E[il].supp := (hpq_spec il).2.1
      exact triangleUnit_subset_closure_of_two_external hconn hcf hreg hneK4 hTT
        hxa hxb hxab (not_mem_supp_of_ne h0_ne hp0_mem) (not_mem_supp_of_ne hl_ne hql_mem)
        hadj0.symm hadjlast.symm
        ((mk_eq_of_mem_supp hp0_mem).symm ▸ hE_cov 0 hpos)
        ((mk_eq_of_mem_supp hql_mem).symm ▸ hE_cov (E.length - 1) (Nat.sub_lt hpos (by omega)))
    let S : Finset G.triangleEdgeSubgraph.ConnectedComponent := Finset.univ.filter fun C ↦ C ∉ E
    have hS_coe : (S : Set G.triangleEdgeSubgraph.ConnectedComponent) = {C | C ∉ E} := by
      ext C; simp [S]
    have hS_conn : (G.triangleUnitGraph.induce (S : Set _)).Connected := hS_coe ▸ hconn_notE
    have hTS : T ∈ S := by simp [S, hTnotE]
    obtain ⟨B₁, hB₁_card, hB₁_cov⟩ := exists_forcing_extension_of_connected_induce
      hconn hcf hreg hneK4 S {T} hS_conn T hTS (by simp) B_E
      (fun C hC ↦ by rw [Finset.mem_singleton.mp hC]; exact hT_cov)
    have hS_card : S.card = m - E.length := by
      have hS_eq : S = Finset.univ \ E.toFinset := by ext C; simp [S]
      rw [hS_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        List.toFinset_card_of_nodup hEnodup]
      rfl
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨T, hTS⟩
    have hdiff_card : (S \ {T}).card = m - E.length - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hTS),
        Finset.card_singleton, hS_card]
    have hcard : (B_E ∪ B₁).card ≤ m + 1 := by
      calc (B_E ∪ B₁).card ≤ B_E.card + B₁.card := Finset.card_union_le B_E B₁
        _ ≤ (E.length + 2) + (m - E.length - 1) := by omega
        _ = m + 1 := by omega
    have hBE_sub : (B_E : Set V) ⊆ ((B_E ∪ B₁ : Finset V) : Set V) := fun v hv ↦ by simp [hv]
    refine zeroForcingNumber_le_of_forall_unit_subset hcard fun C ↦ ?_
    by_cases hCE : C ∈ E
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hCE
      exact (hE_cov k hk).trans (G.zeroForcingClosure_mono hBE_sub)
    · exact hB₁_cov C (by simp [S, hCE])

private lemma connected_induce_erase_two {U : Type*} {K : SimpleGraph U}
    {a b : U} (hab : b ≠ a)
    (hH : ((K.induce {u : U | u ≠ a}).induce {u : {u : U | u ≠ a} | u ≠ ⟨b, hab⟩}).Connected) :
    (K.induce {u : U | u ≠ a ∧ u ≠ b}).Connected := by
  let f : {u : {u : U | u ≠ a} | u ≠ ⟨b, hab⟩} → {u : U | u ≠ a ∧ u ≠ b} :=
    fun x ↦ ⟨x.val.val, x.val.property, fun h ↦ x.property (Subtype.ext h)⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨u, hua, hub⟩
    exact ⟨⟨⟨u, hua⟩, fun h ↦ hub (congrArg Subtype.val h)⟩, rfl⟩
  refine { nonempty := ⟨f hH.nonempty.some⟩, preconnected := fun x y ↦ ?_ }
  obtain ⟨x', rfl⟩ := hf_surj x
  obtain ⟨y', rfl⟩ := hf_surj y
  obtain ⟨p⟩ := hH x' y'
  exact ⟨p.map ⟨f, fun h ↦ h⟩⟩

/-- If every unit of a connected claw-free $3$-regular graph $G \not\cong K_4$ is a triangle unit
and $G$ has at least four units, then its zero forcing number is at most the number of units. -/
theorem zeroForcingNumber_le_card_units_of_forall_isTriangleUnit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    [Fintype G.triangleEdgeSubgraph.ConnectedComponent]
    (hT : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit C.supp)
    (hcard : 4 ≤ Fintype.card G.triangleEdgeSubgraph.ConnectedComponent) :
    G.zeroForcingNumber ≤ Fintype.card G.triangleEdgeSubgraph.ConnectedComponent := by
  classical
  set t := Fintype.card G.triangleEdgeSubgraph.ConnectedComponent
  have hconn_unit : G.triangleUnitGraph.Connected := connected_triangleUnitGraph hconn
  by_cases hpar : ∃ (T₁ T₂ : G.triangleEdgeSubgraph.ConnectedComponent), T₁ ≠ T₂ ∧
      ∃ a₁ b₁ a₂ b₂ : V, a₁ ∈ T₁.supp ∧ b₁ ∈ T₁.supp ∧ a₁ ≠ b₁ ∧
        a₂ ∈ T₂.supp ∧ b₂ ∈ T₂.supp ∧ G.Adj a₁ a₂ ∧ G.Adj b₁ b₂
  · obtain ⟨T₁, T₂, hT12, a₁, b₁, a₂, b₂, ha1, hb1, hab1, ha2, hb2, h12a, h12b⟩ := hpar
    have ha1_not2 : a₁ ∉ T₂.supp := not_mem_supp_of_ne hT12 ha1
    have hb1_not2 : b₁ ∉ T₂.supp := not_mem_supp_of_ne hT12 hb1
    have ha2_not1 : a₂ ∉ T₁.supp := not_mem_supp_of_ne hT12.symm ha2
    have hb2_not1 : b₂ ∉ T₁.supp := not_mem_supp_of_ne hT12.symm hb2
    have hab2 : a₂ ≠ b₂ := by
      intro heq
      subst heq
      obtain ⟨y, _, huniq⟩ := (triangleUnit_portals_spec hreg (hT T₂)).1 a₂ ha2
      exact hab1 ((huniq a₁ ⟨ha1_not2, h12a.symm⟩).trans (huniq b₁ ⟨hb1_not2, h12b.symm⟩).symm)
    obtain ⟨u, v, w, _, _, _, hT1_supp, _, _, _⟩ := isTriangleUnit_iff.mp (hT T₁)
    have hex_c1 : ∃ c₁ ∈ T₁.supp, T₁.supp = {a₁, b₁, c₁} := by
      rw [hT1_supp] at ha1 hb1 ⊢
      rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl
      · exact absurd rfl hab1
      · exact ⟨w, by simp, rfl⟩
      · exact ⟨v, by simp, by ext z; simp; tauto⟩
      · exact ⟨w, by simp, by ext z; simp; tauto⟩
      · exact absurd rfl hab1
      · exact ⟨u, by simp, by ext z; simp; tauto⟩
      · exact ⟨v, by simp, by ext z; simp; tauto⟩
      · exact ⟨u, by simp, by ext z; simp; tauto⟩
      · exact absurd rfl hab1
    obtain ⟨c₁, hc1, hT1_abc⟩ := hex_c1
    obtain ⟨c₂, ⟨hc2_not1, hc12⟩, _⟩ := (triangleUnit_portals_spec hreg (hT T₁)).1 c₁ hc1
    let T₃ := G.triangleEdgeSubgraph.connectedComponentMk c₂
    have hW_exists : ∃ W : G.triangleEdgeSubgraph.ConnectedComponent,
        W ≠ T₁ ∧ ¬ G.triangleUnitGraph.Adj T₁ W := by
      have hcard3 : ({T₁, T₂, T₃} : Finset G.triangleEdgeSubgraph.ConnectedComponent).card ≤ 3 := by
        calc ({T₁, T₂, T₃} : Finset _).card ≤ ({T₂, T₃} : Finset _).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ({T₃} : Finset _).card + 1 + 1 := by grw [Finset.card_insert_le]
          _ = 3 := by simp
      have hne : (Finset.univ \ ({T₁, T₂, T₃} : Finset _)).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
        have : (Finset.univ : Finset G.triangleEdgeSubgraph.ConnectedComponent).card = t := rfl
        omega
      obtain ⟨W, hW⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hW
      refine ⟨W, hW.1, fun hadj ↦ ?_⟩
      obtain ⟨h1W, x, hx1, y, hyW, hxy⟩ := triangleUnitGraph_adj.mp hadj
      have hy_not1 : y ∉ T₁.supp := not_mem_supp_of_ne h1W.symm hyW
      have hmk_y : G.triangleEdgeSubgraph.connectedComponentMk y = W := mk_eq_of_mem_supp hyW
      rw [hT1_abc] at hx1
      rcases hx1 with rfl | rfl | rfl
      · obtain ⟨z, _, huniq⟩ := (triangleUnit_portals_spec hreg (hT T₁)).1 x ha1
        have hya2 : y = a₂ := (huniq y ⟨hy_not1, hxy⟩).trans (huniq a₂ ⟨ha2_not1, h12a⟩).symm
        exact hW.2.1 (hmk_y.symm.trans (hya2 ▸ mk_eq_of_mem_supp ha2))
      · obtain ⟨z, _, huniq⟩ := (triangleUnit_portals_spec hreg (hT T₁)).1 x hb1
        have hyb2 : y = b₂ := (huniq y ⟨hy_not1, hxy⟩).trans (huniq b₂ ⟨hb2_not1, h12b⟩).symm
        exact hW.2.1 (hmk_y.symm.trans (hyb2 ▸ mk_eq_of_mem_supp hb2))
      · obtain ⟨z, _, huniq⟩ := (triangleUnit_portals_spec hreg (hT T₁)).1 x hc1
        have hyc2 : y = c₂ := (huniq y ⟨hy_not1, hxy⟩).trans (huniq c₂ ⟨hc2_not1, hc12⟩).symm
        exact hW.2.2 (hmk_y.symm.trans (hyc2 ▸ rfl))
    obtain ⟨W, hW_ne1, hW_nadj⟩ := hW_exists
    have hdist_W : 2 ≤ G.triangleUnitGraph.dist T₁ W := by
      have hne0 : G.triangleUnitGraph.dist T₁ W ≠ 0 := fun h0 ↦
        hW_ne1 (((G.triangleUnitGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (hconn_unit T₁ W))).symm)
      have hne1 : G.triangleUnitGraph.dist T₁ W ≠ 1 := fun h1 ↦
        hW_nadj (G.triangleUnitGraph.dist_eq_one_iff_adj.mp h1)
      omega
    obtain ⟨Tlast, hlast_ne1, hmax, hconn_last⟩ :=
      exists_nonCutVertex_maxDist_of_connected hconn_unit (by omega) T₁
    have hdist12 : G.triangleUnitGraph.dist T₁ T₂ = 1 :=
      G.triangleUnitGraph.dist_eq_one_iff_adj.mpr
        (triangleUnitGraph_adj.mpr ⟨hT12, a₁, ha1, a₂, ha2, h12a⟩)
    have hlast_ne2 : Tlast ≠ T₂ := fun heq ↦ by
      have hle := hmax W
      rw [heq, hdist12] at hle
      omega
    obtain ⟨B₀, hB₀_card, hB₀_spec⟩ := exists_start_finset_of_unit hconn hcf hreg hneK4 T₁
    have hT1_cov : T₁.supp ⊆ G.zeroForcingClosure (B₀ : Set V) :=
      hB₀_spec (B₀ : Set V) (G.subset_zeroForcingClosure _)
    have hT2_cov : T₂.supp ⊆ G.zeroForcingClosure (B₀ : Set V) :=
      triangleUnit_subset_closure_of_two_external hconn hcf hreg hneK4 (hT T₂)
        ha2 hb2 hab2 ha1_not2 hb1_not2 h12a.symm h12b.symm
        ((mk_eq_of_mem_supp ha1).symm ▸ hT1_cov) ((mk_eq_of_mem_supp hb1).symm ▸ hT1_cov)
    let S : Finset G.triangleEdgeSubgraph.ConnectedComponent := Finset.univ.erase Tlast
    have hS_coe : (S : Set G.triangleEdgeSubgraph.ConnectedComponent) = {C | C ≠ Tlast} := by
      ext C; simp [S]
    have hS_conn : (G.triangleUnitGraph.induce (S : Set _)).Connected := hS_coe ▸ hconn_last
    let Free : Finset G.triangleEdgeSubgraph.ConnectedComponent := {T₁, T₂}
    have hFree_sub : Free ⊆ S := by
      intro C hC
      simp only [Free, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · simp [S, hlast_ne1.symm]
      · simp [S, hlast_ne2.symm]
    obtain ⟨B₁, hB₁_card, hB₁_cov⟩ := exists_forcing_extension_of_connected_induce
      hconn hcf hreg hneK4 S Free hS_conn T₁ (by simp [S, hlast_ne1.symm]) (by simp [Free]) B₀
      (fun C hC ↦ by
        simp only [Free, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact hT1_cov
        · exact hT2_cov)
    have hdiff_card : (S \ Free).card = t - 3 := by
      have hS_card : S.card = t - 1 := by simp [S, t]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFree_sub, hS_card, Finset.card_pair hT12]
      omega
    have hcard_tot : (B₀ ∪ B₁).card ≤ t := by
      calc (B₀ ∪ B₁).card ≤ B₀.card + B₁.card := Finset.card_union_le B₀ B₁
        _ ≤ 3 + (t - 3) := by omega
        _ = t := by omega
    refine zeroForcingNumber_le_of_forall_unit_subset hcard_tot fun C ↦ ?_
    by_cases hC : C = Tlast
    · subst hC
      exact triangleUnit_subset_closure_of_all_other_units hconn hcf hreg hneK4 (hT C)
        fun C' hC' ↦ hB₁_cov C' (by simp [S, hC'])
    · exact hB₁_cov C (by simp [S, hC])
  · obtain ⟨T₁, hH1⟩ := exists_nonCutVertex_of_connected hconn_unit (by omega)
    have hcard_H1 : 2 ≤ Fintype.card {C : G.triangleEdgeSubgraph.ConnectedComponent | C ≠ T₁} := by
      have hcard_eq : Fintype.card {C : G.triangleEdgeSubgraph.ConnectedComponent | C ≠ T₁} =
          (Finset.univ.erase T₁).card := by
        rw [Fintype.card_subtype]
        congr 1; ext C; simp
      rw [hcard_eq, Finset.card_erase_of_mem (Finset.mem_univ T₁)]
      change 2 ≤ t - 1
      omega
    obtain ⟨⟨T₂, hT2_ne1⟩, hH2⟩ := exists_nonCutVertex_of_connected hH1 hcard_H1
    have hT2_ne1' : T₂ ≠ T₁ := hT2_ne1
    let S : Finset G.triangleEdgeSubgraph.ConnectedComponent := (Finset.univ.erase T₁).erase T₂
    have hS_coe : (S : Set G.triangleEdgeSubgraph.ConnectedComponent) =
        {C | C ≠ T₁ ∧ C ≠ T₂} := by
      ext C; simp [S]
    have hS_conn : (G.triangleUnitGraph.induce (S : Set _)).Connected :=
      hS_coe ▸ connected_induce_erase_two hT2_ne1' hH2
    have hS_card : S.card = t - 2 := by
      rw [Finset.card_erase_of_mem (by simp [hT2_ne1']),
        Finset.card_erase_of_mem (Finset.mem_univ T₁)]
      change t - 1 - 1 = t - 2
      omega
    obtain ⟨r, hrS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨B₀, hB₀_card, hB₀_spec⟩ := exists_start_finset_of_unit hconn hcf hreg hneK4 r
    have hr_cov : r.supp ⊆ G.zeroForcingClosure (B₀ : Set V) :=
      hB₀_spec (B₀ : Set V) (G.subset_zeroForcingClosure _)
    obtain ⟨B₁, hB₁_card, hB₁_cov⟩ := exists_forcing_extension_of_connected_induce
      hconn hcf hreg hneK4 S {r} hS_conn r hrS (by simp) B₀
      (fun C hC ↦ by rw [Finset.mem_singleton.mp hC]; exact hr_cov)
    have hdiff_card : (S \ {r}).card = t - 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hrS),
        Finset.card_singleton, hS_card]
      omega
    have hcard_tot : (B₀ ∪ B₁).card ≤ t := by
      calc (B₀ ∪ B₁).card ≤ B₀.card + B₁.card := Finset.card_union_le B₀ B₁
        _ ≤ 3 + (t - 3) := by omega
        _ = t := by omega
    have hT1_cov : T₁.supp ⊆ G.zeroForcingClosure ((B₀ ∪ B₁ : Finset V) : Set V) := by
      obtain ⟨a, b, c, hab, hac, hbc, hT1_supp, _, _, _⟩ := isTriangleUnit_iff.mp (hT T₁)
      have ha1 : a ∈ T₁.supp := by rw [hT1_supp]; simp
      have hb1 : b ∈ T₁.supp := by rw [hT1_supp]; simp
      have hc1 : c ∈ T₁.supp := by rw [hT1_supp]; simp
      obtain ⟨ua, ⟨hua_not1, haua⟩, _⟩ := (triangleUnit_portals_spec hreg (hT T₁)).1 a ha1
      obtain ⟨ub, ⟨hub_not1, hbub⟩, _⟩ := (triangleUnit_portals_spec hreg (hT T₁)).1 b hb1
      obtain ⟨uc, ⟨huc_not1, hcuc⟩, _⟩ := (triangleUnit_portals_spec hreg (hT T₁)).1 c hc1
      have hmk_cov : ∀ u, u ∉ T₁.supp → u ∉ T₂.supp →
          (G.triangleEdgeSubgraph.connectedComponentMk u).supp ⊆
            G.zeroForcingClosure ((B₀ ∪ B₁ : Finset V) : Set V) := fun u hu1 hu2 ↦
        hB₁_cov (G.triangleEdgeSubgraph.connectedComponentMk u)
          (by simp [S, mk_ne_of_not_mem_supp hu1, mk_ne_of_not_mem_supp hu2])
      by_cases hua2 : ua ∈ T₂.supp
      · by_cases hub2 : ub ∈ T₂.supp
        · exact absurd ⟨T₁, T₂, hT2_ne1'.symm, a, b, ua, ub, ha1, hb1, hab, hua2, hub2,
            haua, hbub⟩ hpar
        · have huc2 : uc ∉ T₂.supp := fun huc2 ↦ hpar
            ⟨T₁, T₂, hT2_ne1'.symm, a, c, ua, uc, ha1, hc1, hac, hua2, huc2, haua, hcuc⟩
          exact triangleUnit_subset_closure_of_two_external hconn hcf hreg hneK4 (hT T₁)
            hb1 hc1 hbc hub_not1 huc_not1 hbub hcuc
            (hmk_cov ub hub_not1 hub2) (hmk_cov uc huc_not1 huc2)
      · by_cases hub2 : ub ∈ T₂.supp
        · have huc2 : uc ∉ T₂.supp := fun huc2 ↦ hpar
            ⟨T₁, T₂, hT2_ne1'.symm, b, c, ub, uc, hb1, hc1, hbc, hub2, huc2, hbub, hcuc⟩
          exact triangleUnit_subset_closure_of_two_external hconn hcf hreg hneK4 (hT T₁)
            ha1 hc1 hac hua_not1 huc_not1 haua hcuc
            (hmk_cov ua hua_not1 hua2) (hmk_cov uc huc_not1 huc2)
        · exact triangleUnit_subset_closure_of_two_external hconn hcf hreg hneK4 (hT T₁)
            ha1 hb1 hab hua_not1 hub_not1 haua hbub
            (hmk_cov ua hua_not1 hua2) (hmk_cov ub hub_not1 hub2)
    have hT2_cov : T₂.supp ⊆ G.zeroForcingClosure ((B₀ ∪ B₁ : Finset V) : Set V) := by
      refine triangleUnit_subset_closure_of_all_other_units hconn hcf hreg hneK4 (hT T₂)
        fun C hC ↦ ?_
      by_cases hC1 : C = T₁
      · exact hC1 ▸ hT1_cov
      · exact hB₁_cov C (by simp [S, hC, hC1])
    refine zeroForcingNumber_le_of_forall_unit_subset hcard_tot fun C ↦ ?_
    by_cases hC1 : C = T₁
    · exact hC1 ▸ hT1_cov
    by_cases hC2 : C = T₂
    · exact hC2 ▸ hT2_cov
    exact hB₁_cov C (by simp [S, hC1, hC2])

end SimpleGraph
