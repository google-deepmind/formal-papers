module

public import PaperLib.Combinatorics.SimpleGraph.ClawFreeUnits
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Coloring and Independence Bounds for Claw-Free Cubic Graphs

Establishes $3$-colorability and sharp independence-number lower bounds for connected claw-free
$3$-regular graphs $G \not\cong K_4$ using the triangle-unit and diamond-unit decomposition from
`PaperLib.Combinatorics.SimpleGraph.ClawFreeUnits`.

## Main declarations

- `SimpleGraph.colorable_three_of_exists_isDiamondUnit`: every connected claw-free $3$-regular
  graph $G \not\cong K_4$ containing at least one diamond unit is $3$-colorable.
- `SimpleGraph.card_le_three_mul_indepNum_of_exists_isDiamondUnit`: consequently,
  $|V(G)| \le 3\,\alpha(G)$ whenever $G$ contains a diamond unit.
- `SimpleGraph.card_units_le_indepNum_of_forall_isTriangleUnit`: if every unit of $G$ is a
  triangle unit, then the number of units is at most $\alpha(G)$ (so $|V(G)| \le 3\,\alpha(G)$
  holds in the all-triangle-units case as well).
-/

public section

namespace SimpleGraph

section ColoringAndIndependence

private lemma exists_diamond_colors (fp fq : Fin 3) :
    ∃ cp ca cb : Fin 3, cp ≠ ca ∧ cp ≠ cb ∧ ca ≠ cb ∧ cp ≠ fp ∧ cp ≠ fq := by
  revert fp fq
  decide

private lemma exists_triangle_colors (fy fz : Fin 3) :
    ∃ cx cy cz : Fin 3, cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz ∧ cy ≠ fy ∧ cz ≠ fz := by
  revert fy fz
  decide

private lemma extend_coloring_diamondUnit {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    {U : G.triangleEdgeSubgraph.ConnectedComponent} (hDU : G.IsDiamondUnit U.supp)
    {T : Set V} (hdisj : Disjoint U.supp T) {c : V → Fin 3}
    (hc : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → c u ≠ c v) :
    ∃ c' : V → Fin 3, ∀ u ∈ U.supp ∪ T, ∀ v ∈ U.supp ∪ T, G.Adj u v → c' u ≠ c' v := by
  classical
  obtain ⟨p, q, a, b, hpq, hpa, hpb, hqa, hqb, hab, hU, hnpq,
    hpa', hpb', hqa', hqb', hab'⟩ := (isDiamondUnit_iff).mp hDU
  have hspec := diamondUnit_portals_spec hcf hreg hpq hpa hpb hqa hqb hab hU hnpq
    hpa' hpb' hqa' hqb' hab'
  obtain ⟨p', ⟨hp'not, _, hNp⟩, _⟩ := hspec.2.2.1
  obtain ⟨q', ⟨hq'not, _, hNq⟩, _⟩ := hspec.2.2.2.1
  obtain ⟨cp, ca, cb, hcpa, hcpb, hcab, hcpfp, hcpfq⟩ := exists_diamond_colors (c p') (c q')
  let c' : V → Fin 3 := fun v ↦
    if v = p ∨ v = q then cp else if v = a then ca else if v = b then cb else c v
  have hc'p : c' p = cp := by simp [c']
  have hc'q : c' q = cp := by simp [c']
  have hc'a : c' a = ca := by simp [c', hpa.symm, hqa.symm]
  have hc'b : c' b = cb := by simp [c', hpb.symm, hqb.symm, hab.symm]
  have hc'_out : ∀ v, v ∉ U.supp → c' v = c v := by
    intro v hv
    rw [hU] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    simp [c', hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  have hcross : ∀ u ∈ U.supp, ∀ v ∈ T, G.Adj u v → c' u ≠ c' v := by
    intro u hu v hv huv
    have hvnot : v ∉ U.supp := Set.disjoint_right.mp hdisj hv
    rw [hc'_out v hvnot]
    rw [hU] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have hvN : v ∈ ({a, b, p'} : Set V) := hNp ▸ huv
      rcases hvN with rfl | rfl | rfl
      · exact absurd (by rw [hU]; simp) hvnot
      · exact absurd (by rw [hU]; simp) hvnot
      · rw [hc'p]; exact hcpfp
    · have hvN : v ∈ ({a, b, q'} : Set V) := hNq ▸ huv
      rcases hvN with rfl | rfl | rfl
      · exact absurd (by rw [hU]; simp) hvnot
      · exact absurd (by rw [hU]; simp) hvnot
      · rw [hc'q]; exact hcpfq
    · have hvN : v ∈ ({p, q, b} : Set V) := hspec.1 ▸ huv
      rcases hvN with rfl | rfl | rfl <;> exact absurd (by rw [hU]; simp) hvnot
    · have hvN : v ∈ ({p, q, a} : Set V) := hspec.2.1 ▸ huv
      rcases hvN with rfl | rfl | rfl <;> exact absurd (by rw [hU]; simp) hvnot
  refine ⟨c', fun u hu v hv huv ↦ ?_⟩
  rcases hu with huU | huT <;> rcases hv with hvU | hvT
  · rw [hU] at huU hvU
    rcases huU with rfl | rfl | rfl | rfl <;> rcases hvU with rfl | rfl | rfl | rfl
    · exact absurd huv (G.loopless.irrefl _)
    · exact absurd huv hnpq
    · rw [hc'p, hc'a]; exact hcpa
    · rw [hc'p, hc'b]; exact hcpb
    · exact absurd huv.symm hnpq
    · exact absurd huv (G.loopless.irrefl _)
    · rw [hc'q, hc'a]; exact hcpa
    · rw [hc'q, hc'b]; exact hcpb
    · rw [hc'a, hc'p]; exact hcpa.symm
    · rw [hc'a, hc'q]; exact hcpa.symm
    · exact absurd huv (G.loopless.irrefl _)
    · rw [hc'a, hc'b]; exact hcab
    · rw [hc'b, hc'p]; exact hcpb.symm
    · rw [hc'b, hc'q]; exact hcpb.symm
    · rw [hc'b, hc'a]; exact hcab.symm
    · exact absurd huv (G.loopless.irrefl _)
  · exact hcross u huU v hvT huv
  · exact (hcross v hvU u huT huv.symm).symm
  · rw [hc'_out u (Set.disjoint_right.mp hdisj huT), hc'_out v (Set.disjoint_right.mp hdisj hvT)]
    exact hc u huT v hvT huv

private lemma extend_coloring_triangleUnit {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {U : G.triangleEdgeSubgraph.ConnectedComponent} (hTU : G.IsTriangleUnit U.supp)
    {T : Set V} (hdisj : Disjoint U.supp T)
    {x₀ : V} (hx₀U : x₀ ∈ U.supp) (hx₀T : ∀ w ∈ T, ¬ G.Adj x₀ w)
    {c : V → Fin 3} (hc : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → c u ≠ c v) :
    ∃ c' : V → Fin 3, ∀ u ∈ U.supp ∪ T, ∀ v ∈ U.supp ∪ T, G.Adj u v → c' u ≠ c' v := by
  classical
  obtain ⟨a, b, d, hab, had, hbd, hU₀, _, _, _⟩ := (isTriangleUnit_iff).mp hTU
  have htriple : ∃ y z : V, x₀ ≠ y ∧ x₀ ≠ z ∧ y ≠ z ∧ U.supp = {x₀, y, z} := by
    rw [hU₀] at hx₀U ⊢
    rcases hx₀U with rfl | rfl | rfl
    · exact ⟨b, d, hab, had, hbd, rfl⟩
    · refine ⟨a, d, hab.symm, hbd, had, ?_⟩
      ext w; simp; tauto
    · refine ⟨a, b, had.symm, hbd.symm, hab, ?_⟩
      ext w; simp; tauto
  obtain ⟨y, z, hxy, hxz, hyz, hU⟩ := htriple
  have hyU : y ∈ U.supp := by rw [hU]; simp
  have hzU : z ∈ U.supp := by rw [hU]; simp
  have hspec := triangleUnit_portals_spec hreg hTU
  obtain ⟨y', ⟨hy'not, hyy'⟩, _⟩ := hspec.1 y hyU
  obtain ⟨z', ⟨hz'not, hzz'⟩, _⟩ := hspec.1 z hzU
  have hNy : G.neighborSet y = (U.supp \ {y}) ∪ {y'} := hspec.2.1 y hyU y' hy'not hyy'
  have hNz : G.neighborSet z = (U.supp \ {z}) ∪ {z'} := hspec.2.1 z hzU z' hz'not hzz'
  obtain ⟨cx, cy, cz, hcxy, hcxz, hcyz, hcyfy, hczfz⟩ := exists_triangle_colors (c y') (c z')
  let c' : V → Fin 3 := fun v ↦
    if v = x₀ then cx else if v = y then cy else if v = z then cz else c v
  have hc'x : c' x₀ = cx := by simp [c']
  have hc'y : c' y = cy := by simp [c', hxy.symm]
  have hc'z : c' z = cz := by simp [c', hxz.symm, hyz.symm]
  have hc'_out : ∀ v, v ∉ U.supp → c' v = c v := by
    intro v hv
    rw [hU] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    simp [c', hv.1, hv.2.1, hv.2.2]
  have hcross : ∀ u ∈ U.supp, ∀ v ∈ T, G.Adj u v → c' u ≠ c' v := by
    intro u hu v hv huv
    have hvnot : v ∉ U.supp := Set.disjoint_right.mp hdisj hv
    rw [hc'_out v hvnot]
    rw [hU] at hu
    rcases hu with hu | hu | hu <;> rw [hu] at huv ⊢
    · exact absurd huv (hx₀T v hv)
    · have hvN : v ∈ (U.supp \ {y}) ∪ {y'} := hNy ▸ huv
      rcases hvN with ⟨hvU, _⟩ | rfl
      · exact absurd hvU hvnot
      · rw [hc'y]; exact hcyfy
    · have hvN : v ∈ (U.supp \ {z}) ∪ {z'} := hNz ▸ huv
      rcases hvN with ⟨hvU, _⟩ | rfl
      · exact absurd hvU hvnot
      · rw [hc'z]; exact hczfz
  refine ⟨c', fun u hu v hv huv ↦ ?_⟩
  rcases hu with huU | huT <;> rcases hv with hvU | hvT
  · rw [hU] at huU hvU
    rcases huU with rfl | rfl | rfl <;> rcases hvU with rfl | rfl | rfl
    · exact absurd huv (G.loopless.irrefl _)
    · rw [hc'x, hc'y]; exact hcxy
    · rw [hc'x, hc'z]; exact hcxz
    · rw [hc'y, hc'x]; exact hcxy.symm
    · exact absurd huv (G.loopless.irrefl _)
    · rw [hc'y, hc'z]; exact hcyz
    · rw [hc'z, hc'x]; exact hcxz.symm
    · rw [hc'z, hc'y]; exact hcyz.symm
    · exact absurd huv (G.loopless.irrefl _)
  · exact hcross u huU v hvT huv
  · exact (hcross v hvU u huT huv.symm).symm
  · rw [hc'_out u (Set.disjoint_right.mp hdisj huT), hc'_out v (Set.disjoint_right.mp hdisj hvT)]
    exact hc u huT v hvT huv

/-- Every connected claw-free $3$-regular graph $G \not\cong K_4$ that contains at least one
diamond unit is $3$-colorable. -/
theorem colorable_three_of_exists_isDiamondUnit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hD : ∃ D : G.triangleEdgeSubgraph.ConnectedComponent, G.IsDiamondUnit D.supp) :
    G.Colorable 3 := by
  classical
  obtain ⟨D₀, hD₀⟩ := hD
  have hUconn : G.triangleUnitGraph.Connected := connected_triangleUnitGraph hconn
  let m := Fintype.card G.triangleEdgeSubgraph.ConnectedComponent
  have hmpos : 0 < m := Fintype.card_pos_iff.mpr hUconn.nonempty
  obtain ⟨e, he0, hprefix⟩ := exists_connectedPrefixOrder_of_connected hUconn D₀
  let S : ℕ → Set V := fun r ↦ ⋃ (j : Fin m) (_ : m - r ≤ j.val), (e j).supp
  have hS_step : ∀ r, r < m →
      S (r + 1) = (e ⟨m - 1 - r, by omega⟩).supp ∪ S r := by
    intro r hr
    ext v
    simp only [S, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨j, hj, hv⟩
      by_cases hjeq : j.val = m - 1 - r
      · left
        have hj' : j = ⟨m - 1 - r, by omega⟩ := Fin.ext hjeq
        rwa [← hj']
      · right
        exact ⟨j, by omega, hv⟩
    · rintro (hv | ⟨j, hj, hv⟩)
      · exact ⟨⟨m - 1 - r, by omega⟩, by simp; omega, hv⟩
      · exact ⟨j, by omega, hv⟩
  have hS_disj : ∀ r (hr : r < m), Disjoint (e ⟨m - 1 - r, by omega⟩).supp (S r) := by
    intro r hr
    rw [Set.disjoint_left]
    intro v hvU hvS
    simp only [S, Set.mem_iUnion] at hvS
    obtain ⟨j, hj, hvj⟩ := hvS
    rw [ConnectedComponent.mem_supp_iff] at hvU hvj
    have heq : e ⟨m - 1 - r, by omega⟩ = e j := hvU.symm.trans hvj
    have hfin := congrArg Fin.val (e.injective heq)
    dsimp at hfin
    omega
  have hind : ∀ r, r ≤ m →
      ∃ c : V → Fin 3, ∀ u ∈ S r, ∀ v ∈ S r, G.Adj u v → c u ≠ c v := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, fun u hu ↦ ?_⟩
      simp only [S, Nat.sub_zero, Set.mem_iUnion] at hu
      obtain ⟨j, hj, _⟩ := hu
      omega
    | succ r ih =>
      intro hrle
      have hr : r < m := by omega
      obtain ⟨c, hc⟩ := ih (by omega)
      rw [hS_step r hr]
      let i : Fin m := ⟨m - 1 - r, by omega⟩
      have hdisj : Disjoint (e i).supp (S r) := hS_disj r hr
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, hmpos⟩ := Fin.ext hi0
        have hDU : G.IsDiamondUnit (e i).supp := by
          rw [hi_eq, he0]
          exact hD₀
        exact extend_coloring_diamondUnit hcf hreg hDU hdisj hc
      · rcases connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
            hconn hcf hreg hneK4 (e i) with hTU | hDU
        · obtain ⟨j, hji, hadj⟩ := hprefix i (Nat.pos_of_ne_zero hi0)
          obtain ⟨hne, w, hwj, x₀, hx₀U, hwx₀⟩ := triangleUnitGraph_adj.mp hadj
          have hwnot : w ∉ (e i).supp := by
            intro hwi
            rw [ConnectedComponent.mem_supp_iff] at hwj hwi
            exact hne (hwj.symm.trans hwi)
          have hx₀S : ∀ v ∈ S r, ¬ G.Adj x₀ v := by
            intro v hvS hx₀v
            have hvnot : v ∉ (e i).supp := Set.disjoint_right.mp hdisj hvS
            obtain ⟨y, _, huniq⟩ := (triangleUnit_portals_spec hreg hTU).1 x₀ hx₀U
            have hvw : v = w := (huniq v ⟨hvnot, hx₀v⟩).trans (huniq w ⟨hwnot, hwx₀.symm⟩).symm
            rw [hvw] at hvS
            simp only [S, Set.mem_iUnion] at hvS
            obtain ⟨k, hk, hwk⟩ := hvS
            rw [ConnectedComponent.mem_supp_iff] at hwj hwk
            have hjk := congrArg Fin.val (e.injective (hwj.symm.trans hwk))
            dsimp [i] at hji
            omega
          exact extend_coloring_triangleUnit hreg hTU hdisj hx₀U hx₀S hc
        · exact extend_coloring_diamondUnit hcf hreg hDU hdisj hc
  obtain ⟨c, hc⟩ := hind m le_rfl
  have hSm : ∀ v : V, v ∈ S m := by
    intro v
    simp only [S, Nat.sub_self, Nat.zero_le, Set.iUnion_true, Set.mem_iUnion]
    refine ⟨e.symm (G.triangleEdgeSubgraph.connectedComponentMk v), ?_⟩
    rw [Equiv.apply_symm_apply, ConnectedComponent.mem_supp_iff]
  exact (Coloring.mk c fun huv ↦ hc _ (hSm _) _ (hSm _) huv).colorable

/-- If a connected claw-free $3$-regular graph $G \not\cong K_4$ contains at least one diamond
unit, then $|V(G)| \le 3\,\alpha(G)$. -/
theorem card_le_three_mul_indepNum_of_exists_isDiamondUnit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hD : ∃ D : G.triangleEdgeSubgraph.ConnectedComponent, G.IsDiamondUnit D.supp) :
    Fintype.card V ≤ 3 * G.indepNum := by
  classical
  obtain ⟨C⟩ := colorable_three_of_exists_isDiamondUnit hconn hcf hreg hneK4 hD
  have hpart : Fintype.card V = ∑ i : Fin 3, (Finset.univ.filter fun v : V ↦ C v = i).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f :=
      C) (fun _ _ ↦ Finset.mem_univ _)]
  have hclass : ∀ i : Fin 3, (Finset.univ.filter fun v : V ↦ C v = i).card ≤ G.indepNum := by
    intro i
    apply IsIndepSet.card_le_indepNum
    intro u hu v hv _ huv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    exact C.valid huv (hu.trans hv.symm)
  calc Fintype.card V
      = ∑ i : Fin 3, (Finset.univ.filter fun v : V ↦ C v = i).card := hpart
    _ ≤ ∑ _i : Fin 3, G.indepNum := Finset.sum_le_sum fun i _ ↦ hclass i
    _ = 3 * G.indepNum := by simp

/-- If every triangle-edge component of a connected claw-free $3$-regular graph $G \not\cong K_4$
is a triangle unit, then the number of units is at most the independence number $\alpha(G)$. -/
theorem card_units_le_indepNum_of_forall_isTriangleUnit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    [Fintype G.triangleEdgeSubgraph.ConnectedComponent]
    (hT : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit C.supp) :
    Fintype.card G.triangleEdgeSubgraph.ConnectedComponent ≤ G.indepNum := by
  classical
  let t := Fintype.card G.triangleEdgeSubgraph.ConnectedComponent
  have hUconn : G.triangleUnitGraph.Connected := connected_triangleUnitGraph hconn
  have htpos : 0 < t := Fintype.card_pos_iff.mpr hUconn.nonempty
  have hteven : Even t := by
    have he := even_card_triangleUnits hconn hcf hreg hneK4
    have hfilt : (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
        G.IsTriangleUnit C.supp) = Finset.univ := by
      ext C; simp [hT C]
    rwa [hfilt, Finset.card_univ] at he
  have ht2 : 2 ≤ t := by
    rw [Nat.even_iff] at hteven
    omega
  obtain ⟨U₀, hHconn⟩ := exists_nonCutVertex_of_connected hUconn ht2
  obtain ⟨a₀, b₀, _, hab₀, _, _, hU₀supp, _, _, _⟩ := (isTriangleUnit_iff).mp (hT U₀)
  have ha₀U₀ : a₀ ∈ U₀.supp := by rw [hU₀supp]; simp
  have hb₀U₀ : b₀ ∈ U₀.supp := by rw [hU₀supp]; simp
  obtain ⟨x₁, ⟨hx₁not, ha₀x₁⟩, _⟩ := (triangleUnit_portals_spec hreg (hT U₀)).1 a₀ ha₀U₀
  let U₁ := G.triangleEdgeSubgraph.connectedComponentMk x₁
  have hx₁U₁ : x₁ ∈ U₁.supp := by rw [ConnectedComponent.mem_supp_iff]
  have hU₁ne : U₁ ≠ U₀ := fun h ↦ hx₁not (h ▸ hx₁U₁)
  let m := Fintype.card {C : G.triangleEdgeSubgraph.ConnectedComponent | C ≠ U₀}
  have hm_eq : m = t - 1 := by
    rw [show m = Fintype.card {C : G.triangleEdgeSubgraph.ConnectedComponent // C ≠ U₀} from rfl,
      Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
        C ≠ U₀) = Finset.univ.erase U₀ := by
      ext C; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ U₀), Finset.card_univ]
  have hmpos : 0 < m := by omega
  obtain ⟨e, he0, hprefix⟩ := exists_connectedPrefixOrder_of_connected hHconn ⟨U₁, hU₁ne⟩
  have hchoose : ∀ k : Fin m, 0 < k.val →
      ∃ x : V, x ∈ (e k).val.supp ∧ ∃ j : Fin m, j.val < k.val ∧
          ∃ y ∈ (e j).val.supp, G.Adj x y := by
    intro k hk
    obtain ⟨j, hjk, hadj⟩ := hprefix k hk
    obtain ⟨_, y, hy, x, hx, hyx⟩ := triangleUnitGraph_adj.mp hadj
    exact ⟨x, hx, j, hjk, y, hy, hyx.symm⟩
  let unitOf : Fin t → G.triangleEdgeSubgraph.ConnectedComponent := fun p ↦
    if hp0 : p.val = 0 then U₀ else (e ⟨p.val - 1, by omega⟩).val
  let f : Fin t → V := fun p ↦
    if hp0 : p.val = 0 then b₀
    else if hp1 : p.val = 1 then x₁
    else Classical.choose (hchoose ⟨p.val - 1, by omega⟩ (by dsimp; omega))
  have hunit_inj : Function.Injective unitOf := by
    intro p q hpq
    by_cases hp0 : p.val = 0 <;> by_cases hq0 : q.val = 0
    · exact Fin.ext (hp0.trans hq0.symm)
    · simp only [unitOf, hp0, hq0, ↓reduceDIte] at hpq
      exact absurd hpq.symm (e ⟨q.val - 1, by omega⟩).property
    · simp only [unitOf, hp0, hq0, ↓reduceDIte] at hpq
      exact absurd hpq (e ⟨p.val - 1, by omega⟩).property
    · simp only [unitOf, hp0, hq0, ↓reduceDIte] at hpq
      have hval := congrArg Fin.val (e.injective (Subtype.ext hpq))
      dsimp at hval
      exact Fin.ext (by omega)
  have hunit1 : ∀ p : Fin t, p.val = 1 → unitOf p = U₁ := by
    intro p hp1
    have hp0 : p.val ≠ 0 := by omega
    simp only [unitOf, hp0, ↓reduceDIte]
    have hzero : (⟨p.val - 1, by omega⟩ : Fin m) = ⟨0, hmpos⟩ := Fin.ext (by dsimp; omega)
    rw [hzero, he0]
  have hf_mem : ∀ p : Fin t, f p ∈ (unitOf p).supp := by
    intro p
    by_cases hp0 : p.val = 0
    · simp only [f, unitOf, hp0, ↓reduceDIte]; exact hb₀U₀
    · by_cases hp1 : p.val = 1
      · rw [hunit1 p hp1]
        have hfp : f p = x₁ := by simp [f, hp1]
        rw [hfp]; exact hx₁U₁
      · simp only [f, unitOf, hp0, hp1, ↓reduceDIte]
        exact (Classical.choose_spec (hchoose ⟨p.val - 1, by omega⟩ (by dsimp; omega))).1
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have hp := hf_mem p
    have hq := hf_mem q
    rw [hpq] at hp
    rw [ConnectedComponent.mem_supp_iff] at hp hq
    exact hunit_inj (hp.symm.trans hq)
  have hext1 : ∀ r : Fin t, r.val = 1 → ∀ w, w ∉ (unitOf r).supp → G.Adj (f r) w → w = a₀ := by
    intro r hr1 w hwnot hrw
    have hfr : f r = x₁ := by simp [f, hr1]
    have hur : unitOf r = U₁ := hunit1 r hr1
    have ha₀not : a₀ ∉ U₁.supp := by
      intro hmem
      rw [ConnectedComponent.mem_supp_iff] at hmem ha₀U₀
      exact hU₁ne (hmem.symm.trans ha₀U₀)
    obtain ⟨y, _, huniq⟩ := (triangleUnit_portals_spec hreg (hT U₁)).1 x₁ hx₁U₁
    exact (huniq w ⟨hur ▸ hwnot, hfr ▸ hrw⟩).trans (huniq a₀ ⟨ha₀not, ha₀x₁.symm⟩).symm
  have hext2 : ∀ r : Fin t, 2 ≤ r.val → ∀ w, w ∉ (unitOf r).supp → G.Adj (f r) w →
      ∃ j : Fin m, j.val < r.val - 1 ∧ w ∈ (e j).val.supp := by
    intro r hr2 w hwnot hrw
    have hr0 : r.val ≠ 0 := by omega
    have hr1 : r.val ≠ 1 := by omega
    have hfr : f r = Classical.choose (hchoose ⟨r.val - 1, by omega⟩ (by dsimp; omega)) := by
      simp [f, hr0, hr1]
    have hur : unitOf r = (e ⟨r.val - 1, by omega⟩).val := by simp [unitOf, hr0]
    obtain ⟨_, j, hjk, z, hzj, hrz⟩ :=
      Classical.choose_spec (hchoose ⟨r.val - 1, by omega⟩ (by dsimp; omega))
    have hznot : z ∉ (unitOf r).supp := by
      intro hmem
      rw [hur, ConnectedComponent.mem_supp_iff] at hmem
      rw [ConnectedComponent.mem_supp_iff] at hzj
      have hjeq := congrArg Fin.val (e.injective (Subtype.ext (hzj.symm.trans hmem)))
      dsimp at hjeq hjk
      omega
    obtain ⟨y, _, huniq⟩ := (triangleUnit_portals_spec hreg (hT (unitOf r))).1 (f r) (hf_mem r)
    have hwz : w = z := (huniq w ⟨hwnot, hrw⟩).trans (huniq z ⟨hznot, hfr ▸ hrz⟩).symm
    exact ⟨j, by dsimp at hjk; omega, hwz ▸ hzj⟩
  have hnotadj : ∀ p q : Fin t, p.val < q.val → ¬ G.Adj (f p) (f q) := by
    intro p q hpq hadj
    have hne_unit : unitOf p ≠ unitOf q := hunit_inj.ne (Fin.ne_of_lt hpq)
    have hfp_not : f p ∉ (unitOf q).supp := fun hmem ↦ by
      have h1 := hf_mem p
      rw [ConnectedComponent.mem_supp_iff] at h1 hmem
      exact hne_unit (h1.symm.trans hmem)
    have hfq_not : f q ∉ (unitOf p).supp := fun hmem ↦ by
      have h1 := hf_mem q
      rw [ConnectedComponent.mem_supp_iff] at h1 hmem
      exact hne_unit (hmem.symm.trans h1)
    by_cases hp0 : p.val = 0
    · have hfp_eq : f p = b₀ := by simp [f, hp0]
      by_cases hq1 : q.val = 1
      · exact hab₀ (hfp_eq ▸ hext1 q hq1 (f p) hfp_not hadj.symm).symm
      · obtain ⟨j, _, hmem⟩ := hext2 q (by omega) (f p) hfp_not hadj.symm
        rw [hfp_eq, ConnectedComponent.mem_supp_iff] at hmem
        rw [ConnectedComponent.mem_supp_iff] at hb₀U₀
        exact (e j).property (hmem.symm.trans hb₀U₀)
    · have hq0 : q.val ≠ 0 := by omega
      have huq : unitOf q = (e ⟨q.val - 1, by omega⟩).val := by simp [unitOf, hq0]
      by_cases hp1 : p.val = 1
      · have hfqa : f q = a₀ := hext1 p hp1 (f q) hfq_not hadj
        have hmem := hf_mem q
        rw [hfqa, huq, ConnectedComponent.mem_supp_iff] at hmem
        rw [ConnectedComponent.mem_supp_iff] at ha₀U₀
        exact (e ⟨q.val - 1, by omega⟩).property (hmem.symm.trans ha₀U₀)
      · obtain ⟨j, hjlt, hzj⟩ := hext2 p (by omega) (f q) hfq_not hadj
        have hmem := hf_mem q
        rw [huq, ConnectedComponent.mem_supp_iff] at hmem
        rw [ConnectedComponent.mem_supp_iff] at hzj
        have hjeq := congrArg Fin.val (e.injective (Subtype.ext (hmem.symm.trans hzj)))
        dsimp at hjeq
        omega
  have hind : G.IsIndepSet ((Finset.univ.image f : Finset V) : Set V) := by
    intro u hu v hv huv hadj
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨q, rfl⟩ := hv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne fun h ↦ huv (congrArg f h)) with hlt | hgt
    · exact hnotadj p q hlt hadj
    · exact hnotadj q p hgt hadj.symm
  have hcard := hind.card_le_indepNum
  rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hcard

end ColoringAndIndependence

end SimpleGraph
