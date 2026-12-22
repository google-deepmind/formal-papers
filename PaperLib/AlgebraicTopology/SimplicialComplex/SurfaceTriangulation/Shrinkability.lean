module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.EdgeShrink

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Shrinkability and Combinatorial Cables on Surface Triangulations

Preservation of closed and once-punctured surface triangulations and combinatorial orientability
under shrinking a combinatorial cable, together with the fundamental shrinkability
characterizations equating shrinkable edges with combinatorial cables for both closed and
once-punctured surface triangulations.

## Main declarations

- `IsSurfaceTriangulation.isNonCollidingShrink_of_isCombinatorialCable`,
  `IsClosedSurfaceTriangulation.edgeShrink_of_isCombinatorialCable`,
  `IsOncePuncturedSurfaceTriangulation.edgeShrink_of_isCombinatorialCable`,
  `IsSurfaceTriangulation.edgeShrink_isCombinatoriallyOrientable_iff`.
- `IsClosedSurfaceTriangulation.isCombinatorialCable_of_edgeShrink`,
  `IsClosedSurfaceTriangulation.isShrinkableClosed_iff_isCombinatorialCable`,
  `IsOncePuncturedSurfaceTriangulation.isShrinkable_iff_isCombinatorialCable`.
-/

public section

namespace AbstractSimplicialComplex

section Shrinkability

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

private lemma triple_swap12 [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {b, a, c} := by ext; simp [or_left_comm]

private lemma triple_swap23 [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {a, c, b} := by ext; simp [or_comm]

private lemma triple_swap13 [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {c, b, a} := by ext; simp [or_comm, or_left_comm]

private lemma triple_rot [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {b, c, a} := by ext; simp [or_comm, or_left_comm]

private lemma triple_rot2 [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {c, a, b} := by ext; simp [or_comm, or_left_comm]

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_third_of_card_three [DecidableEq ι] {a b : ι} {σ : Finset ι}
    (hab : a ≠ b) (hsub : ({a, b} : Finset ι) ⊆ σ) (hcard : σ.card = 3) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset ι) = σ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab] :
      (σ \ {a, b}).card = 1)
  obtain ⟨hcσ, hcnot⟩ := Finset.mem_sdiff.mp (hc.symm ▸ Finset.mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hcnot (by simp [h])
  have hcb : c ≠ b := fun h ↦ hcnot (by simp [h])
  refine ⟨c, hca, hcb, Finset.eq_of_subset_of_card_le ?_
    (by rw [hcard, card_triple hab hca.symm hcb.symm])⟩
  rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
  exact ⟨hsub.1, hsub.2, hcσ⟩

private lemma adj_of_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b)
    (h : ({a, b, c} : Finset ι) ∈ K) : K.oneSkeleton.Adj a b :=
  oneSkeleton_adj.mpr ⟨hab, (K.isRelLowerSet_faces h).2
    (Finset.insert_subset_iff.mpr ⟨by simp, Finset.singleton_subset_iff.mpr (by simp)⟩)
    (Finset.insert_nonempty a {b})⟩

private lemma natCard_ne_add_one [Finite ι] (b : ι) :
    Nat.card {y : ι // y ≠ b} + 1 = Nat.card ι := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_option, Fintype.card_congr (Equiv.optionSubtypeNe b)]

private lemma link_three_cycle_eq {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle ∨ L.IsLinkPath) {x y z : ι}
    (hxy : L.oneSkeleton.Adj x y) (hyz : L.oneSkeleton.Adj y z) (hxz : L.oneSkeleton.Adj x z) :
    L.IsLinkCycle ∧ L.vertices = {x, y, z} := by
  have hfin : L.IsFinite := hL.elim
    (fun h ↦ (PreAbstractSimplicialComplex.isLinkCycle_iff.mp h).1)
    (fun h ↦ (PreAbstractSimplicialComplex.isLinkPath_iff.mp h).1)
  have hreach := hL.elim (fun h ↦ (PreAbstractSimplicialComplex.isLinkCycle_iff.mp h).2.2.2.1)
    (fun h ↦ (PreAbstractSimplicialComplex.isLinkPath_iff.mp h).2.2.2.1)
  have hdeg_le : ∀ v ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj v w}).ncard ≤ 2 := fun v hv ↦ by
    rcases hL with hc | hp
    · exact ((PreAbstractSimplicialComplex.isLinkCycle_iff.mp hc).2.2.2.2 v hv).le
    · rcases (PreAbstractSimplicialComplex.isLinkPath_iff.mp hp).2.2.2.2.1 v hv with h1 | h2 <;>
        omega
  have hnb : ∀ a b c : ι, b ≠ c → L.oneSkeleton.Adj a b → L.oneSkeleton.Adj a c →
      {w : ι | L.oneSkeleton.Adj a w} = {b, c} := fun a b c hbc hab hac ↦
    (Set.eq_of_subset_of_ncard_le
      (fun w (hw : w ∈ ({b, c} : Set ι)) ↦
        hw.elim (· ▸ hab) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hac))
      (by
        rw [Set.ncard_pair hbc]
        exact hdeg_le a (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hab.symm))
      (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfin a)).symm
  have hnx := hnb x y z hyz.ne hxy hxz
  have hny := hnb y x z hxz.ne hxy.symm hyz
  have hnz := hnb z x y hxy.ne hxz.symm hyz.symm
  have hclosed : ∀ v ∈ ({x, y, z} : Set ι), ∀ w,
      L.oneSkeleton.Adj v w → w ∈ ({x, y, z} : Set ι) := by
    rintro v (rfl | rfl | hv) w hvw
    · exact (hnx ▸ hvw : w ∈ ({y, z} : Set ι)).elim
        (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
    · exact (hny ▸ hvw : w ∈ ({x, z} : Set ι)).elim Or.inl (fun h ↦ Or.inr (Or.inr h))
    · rw [Set.mem_singleton_iff.mp hv] at hvw
      exact (hnz ▸ hvw : w ∈ ({x, y} : Set ι)).elim Or.inl
        (fun h ↦ Or.inr (Or.inl (Set.mem_singleton_iff.mp h)))
  have hx_v := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hxy.symm
  have hverts : L.vertices = {x, y, z} := Set.ext fun v ↦
    ⟨fun hv ↦ ((SimpleGraph.reachable_iff_reflTransGen x v).mp (hreach x hx_v v hv)).rec
        (Or.inl rfl) fun _ hs ih ↦ hclosed _ ih _ hs,
     fun hv ↦ hv.elim (· ▸ hx_v) fun h ↦
       h.elim (· ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hxy)
         (fun h' ↦ Set.mem_singleton_iff.mp h' ▸
           PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hxz)⟩
  refine ⟨hL.resolve_right fun hp ↦ ?_, hverts⟩
  have hemp : {v ∈ L.vertices | ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v ⟨hv, h1⟩ ↦ by
      rw [hverts] at hv; rcases hv with rfl | rfl | hv
      · rw [hnx, Set.ncard_pair hyz.ne] at h1; omega
      · rw [hny, Set.ncard_pair hxz.ne] at h1; omega
      · rw [Set.mem_singleton_iff.mp hv, hnz, Set.ncard_pair hxy.ne] at h1; omega
  have h2 := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hp).2.2.2.2.2
  rw [hemp, Set.ncard_empty] at h2; omega

private lemma no_K4_of_surfaceTriangulation [DecidableEq ι] (hK : K.IsSurfaceTriangulation)
    {a b y z : ι} (hab : a ≠ b) (hay : a ≠ y) (haz : a ≠ z)
    (hby : b ≠ y) (hbz : b ≠ z) (hyz : y ≠ z)
    (h1 : ({a, b, y} : Finset ι) ∈ K) (h2 : ({a, b, z} : Finset ι) ∈ K)
    (h3 : ({a, y, z} : Finset ι) ∈ K) (h4 : ({b, y, z} : Finset ι) ∈ K) :
    K.IsClosedSurfaceTriangulation ∧ Nat.card ι = 4 := by
  have hadj : ∀ p q r s : ι, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      ({p, q, r} : Finset ι) ∈ K → ({p, q, s} : Finset ι) ∈ K → ({p, r, s} : Finset ι) ∈ K →
      K.IsInteriorVertex p ∧ {w : ι | K.oneSkeleton.Adj p w} = {q, r, s} :=
    fun p q r s hpq hpr hps hqr hqs hrs m1 m2 m3 ↦ by
      have hc := link_three_cycle_eq (hK.vertexLink_isLinkCycle_or_isLinkPath p)
        (oneSkeleton_vertexLink_adj_iff.mpr ⟨hqr, hpq, hpr, m1⟩)
        (oneSkeleton_vertexLink_adj_iff.mpr ⟨hrs, hpr, hps, m3⟩)
        (oneSkeleton_vertexLink_adj_iff.mpr ⟨hqs, hpq, hps, m2⟩)
      exact ⟨isInteriorVertex_iff.mpr hc.1,
        (Set.ext fun _ ↦ mem_vertices_vertexLink_iff).symm.trans hc.2⟩
  have ha := hadj a b y z hab hay haz hby hbz hyz h1 h2 h3
  have hb := hadj b a y z hab.symm hby hbz hay haz hyz
    (triple_swap12 a b y ▸ h1) (triple_swap12 a b z ▸ h2) h4
  have hy := hadj y a b z hay.symm hby.symm hyz hab haz hbz (triple_rot2 a b y ▸ h1)
    (triple_swap12 a y z ▸ h3) (triple_swap12 b y z ▸ h4)
  have hz := hadj z a b y haz.symm hbz.symm hyz.symm hab hay hby (triple_rot2 a b z ▸ h2)
    (triple_rot2 a y z ▸ h3) (triple_rot2 b y z ▸ h4)
  have hclosed : ∀ v ∈ ({a, b, y, z} : Set ι), ∀ w,
      K.oneSkeleton.Adj v w → w ∈ ({a, b, y, z} : Set ι) := by
    rintro v (rfl | rfl | rfl | hv) w hvw
    · rcases (ha.2 ▸ hvw : w ∈ ({b, y, z} : Set ι)) with rfl | rfl | h' <;>
        [simp; simp; simp [Set.mem_singleton_iff.mp h']]
    · rcases (hb.2 ▸ hvw : w ∈ ({a, y, z} : Set ι)) with rfl | rfl | h' <;>
        [simp; simp; simp [Set.mem_singleton_iff.mp h']]
    · rcases (hy.2 ▸ hvw : w ∈ ({a, b, z} : Set ι)) with rfl | rfl | h' <;>
        [simp; simp; simp [Set.mem_singleton_iff.mp h']]
    · rw [Set.mem_singleton_iff.mp hv] at hvw
      rcases (hz.2 ▸ hvw : w ∈ ({a, b, y} : Set ι)) with rfl | rfl | h' <;>
        [simp; simp; simp [Set.mem_singleton_iff.mp h']]
  have hall : ∀ v : ι, v ∈ ({a, b, y, z} : Set ι) := fun v ↦
    ((SimpleGraph.reachable_iff_reflTransGen a v).mp
      (hK.oneSkeleton_connected.preconnected a v)).rec
      (Or.inl rfl) fun _ hs ih ↦ hclosed _ ih _ hs
  refine ⟨isClosedSurfaceTriangulation_iff.mpr ⟨hK, fun v ↦ by
    rcases hall v with rfl | rfl | rfl | hv
    · exact ha.1
    · exact hb.1
    · exact hy.1
    · exact Set.mem_singleton_iff.mp hv ▸ hz.1⟩, ?_⟩
  have _ : Finite ι := hK.finite
  have huniv : (Set.univ : Set ι) = ↑({a, b, y, z} : Finset ι) :=
    Set.ext fun v ↦ by simpa [Finset.mem_insert, Finset.mem_singleton] using hall v
  rw [← Set.ncard_univ, huniv, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (by simp [hab, hay, haz]), card_triple hby hbz hyz]

/-- Shrinking a combinatorial cable of a surface triangulation is non-colliding on $2$-simplices. -/
theorem IsSurfaceTriangulation.isNonCollidingShrink_of_isCombinatorialCable
    (hK : K.IsSurfaceTriangulation) {a b : ι} (hc : K.IsCombinatorialCable a b) :
    K.IsNonCollidingShrink a b := by
  classical
  obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
  refine isNonCollidingShrink_iff_finset.mpr fun c d hcd hca hda hcb hdb h1 h2 ↦ ?_
  have hfac : ∀ z : ι, z ≠ a → z ≠ b → K.oneSkeleton.Adj a z → K.oneSkeleton.Adj b z →
      ({a, b, z} : Finset ι) ∈ K := fun z hza hzb haz hbz ↦ by
    by_contra hnm
    exact hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inl (inNonfacialTriangle_iff.mpr
      ⟨z, isNonfacialTriangle_iff_not_mem.mpr ⟨hadj.ne, hzb.symm, hza.symm, hadj, hbz, haz, hnm⟩⟩)⟩)
  have h1' := hfac c hca hcb (adj_of_triple hca.symm h1) (adj_of_triple hcb.symm h2)
  have h2' := hfac d hda hdb (adj_of_triple hda.symm (triple_swap23 a c d ▸ h1))
    (adj_of_triple hdb.symm (triple_swap23 b c d ▸ h2))
  have ⟨hclosed, hcard4⟩ := no_K4_of_surfaceTriangulation hK hadj.ne hca.symm hda.symm
    hcb.symm hdb.symm hcd h1' h2' h1 h2
  exact hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inr (Or.inr (Or.inr ⟨hclosed, by omega⟩))⟩)

private lemma reachable_neighbor_avoiding {α : Type*} {G : SimpleGraph α} {b x : α}
    (hx : x ≠ b) (hr : G.Reachable x b) :
    ∃ u, G.Adj b u ∧ Relation.ReflTransGen (fun y z ↦ y ≠ b ∧ z ≠ b ∧ G.Adj y z) x u := by
  obtain ⟨p⟩ := hr; induction p with
  | nil => exact (hx rfl).elim
  | @cons a c d hac q ih =>
    by_cases hc : c = d
    · subst hc; exact ⟨a, hac.symm, .refl⟩
    · obtain ⟨u, hdu, hrt⟩ := ih hc
      exact ⟨u, hdu, Relation.ReflTransGen.head ⟨hx, hc, hac⟩ hrt⟩

private lemma isLinkCycle_reachable_avoiding {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) {a u w : ι} (huw : u ≠ w)
    (hu : L.oneSkeleton.Adj a u) (hw : L.oneSkeleton.Adj a w) :
    Relation.ReflTransGen (fun x y ↦ x ≠ a ∧ y ≠ a ∧ L.oneSkeleton.Adj x y) u w := by
  classical
  obtain ⟨hfin, -, -, -, hdegL⟩ := PreAbstractSimplicialComplex.isLinkCycle_iff.mp hL
  have ha_nb : {x : ι | L.oneSkeleton.Adj a x} = {u, w} :=
    (Set.eq_of_subset_of_ncard_le
      (fun x (hx : x ∈ ({u, w} : Set ι)) ↦
        hx.elim (· ▸ hu) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hw))
      (by
        rw [Set.ncard_pair huw,
          hdegL a (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hu.symm)])
      (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfin a)).symm
  let V := {x : ι // x ∈ L.vertices ∧ x ≠ a}
  have _ : Finite V := (hfin.subset fun _ h ↦ h.1 : {x | x ∈ L.vertices ∧ x ≠ a}.Finite)
  let _ := Fintype.ofFinite V
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ L.oneSkeleton.Adj x.val y.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ L.oneSkeleton.loopless.irrefl x.val h⟩ }
  let uV : V := ⟨u, PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hu, hu.ne.symm⟩
  let wV : V := ⟨w, PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hw, hw.ne.symm⟩
  have hHdeg : ∀ x : V, H.degree x = if x = uV ∨ x = wV then 1 else 2 := fun x ↦ by
    have hcard : H.degree x = ({y : ι | L.oneSkeleton.Adj x.val y} \ {a}).ncard := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      have himg : ({y : ι | L.oneSkeleton.Adj x.val y} \ {a}) =
          Subtype.val '' (H.neighborFinset x : Set V) := by
        ext y; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_image,
          Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨h, hya⟩ ↦
            ⟨⟨y, PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h, hya⟩, h, rfl⟩,
          fun ⟨z, hz, hzy⟩ ↦ hzy ▸ ⟨hz, z.property.2⟩⟩
      rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hnb_fin := PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfin x.val
    rw [hcard]; by_cases hxa : L.oneSkeleton.Adj x.val a
    · have hxu : x = uV ∨ x = wV := (ha_nb ▸ hxa.symm : x.val ∈ ({u, w} : Set ι)).elim
        (fun h ↦ Or.inl (Subtype.ext h))
        (fun h ↦ Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h)))
      simp only [hxu, ↓reduceIte]
      have := Set.ncard_insert_of_notMem (a := a)
        (s := {y | L.oneSkeleton.Adj x.val y} \ {a}) (by simp) hnb_fin.sdiff
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxa, hdegL x.val x.property.1] at this;
          omega
    · have hnot : ¬ (x = uV ∨ x = wV) := fun hc ↦ hxa (hc.elim (· ▸ hu.symm) (· ▸ hw.symm))
      simp only [hnot, ↓reduceIte]; rw [Set.sdiff_singleton_eq_self hxa, hdegL x.val x.property.1]
  have hreach : H.Reachable uV wV := by
    by_contra hnr
    let C := H.connectedComponentMk uV
    have huC : uV ∈ C.supp := (C.mem_supp_iff uV).mpr rfl
    have hwC : wV ∉ C.supp := fun hw' ↦
      hnr (SimpleGraph.ConnectedComponent.exact ((C.mem_supp_iff wV).mp hw').symm)
    have hdegC : ∀ z : C.supp, C.toSimpleGraph.degree z = H.degree z.val := fun z ↦ by
      simp only [SimpleGraph.degree]
      refine Finset.card_bij (fun y _ ↦ y.val)
        (fun y hy ↦ (H.mem_neighborFinset z.val y.val).mpr
          ((C.toSimpleGraph.mem_neighborFinset z y).mp hy))
        (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun y hy ↦ ?_)
      have hyH : H.Adj z.val y := (H.mem_neighborFinset z.val y).mp hy
      have hyC : y ∈ C.supp := (C.mem_supp_iff y).mpr
        ((SimpleGraph.ConnectedComponent.eq.mpr hyH.symm.reachable).trans
          ((C.mem_supp_iff z.val).mp z.property))
      exact ⟨⟨y, hyC⟩, (C.toSimpleGraph.mem_neighborFinset z ⟨y, hyC⟩).mpr hyH, rfl⟩
    have hsum_odd : (∑ z : C.supp, C.toSimpleGraph.degree z) % 2 = 1 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset C.supp)
        (fun z ↦ C.toSimpleGraph.degree z) (Finset.mem_univ ⟨uV, huC⟩)
      have hrest : ∀ z ∈ (Finset.univ : Finset C.supp).erase ⟨uV, huC⟩,
          C.toSimpleGraph.degree z = 2 := fun z hz ↦ by
        have hzu : z.val ≠ uV := fun h ↦ (Finset.ne_of_mem_erase hz) (Subtype.ext h)
        have hzw : z.val ≠ wV := fun h ↦ hwC (h ▸ z.property)
        rw [hdegC z, hHdeg z.val]; simp [hzu, hzw]
      rw [← hsplit, hdegC ⟨uV, huC⟩, hHdeg uV, ite_eq_left (Or.inl rfl),
        Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul]; omega
    have hsum_eq : (∑ z : C.supp, C.toSimpleGraph.degree z) =
        2 * C.toSimpleGraph.edgeFinset.card := by
      convert C.toSimpleGraph.sum_degrees_eq_twice_card_edges
    omega
  suffices ∀ x y : V, Relation.ReflTransGen H.Adj x y →
      Relation.ReflTransGen (fun p q ↦ p ≠ a ∧ q ≠ a ∧ L.oneSkeleton.Adj p q) x.val y.val from
    this uV wV ((SimpleGraph.reachable_iff_reflTransGen uV wV).mp hreach)
  intro x y hxy; induction hxy with
  | refl => exact .refl
  | @tail p q _ hs ih => exact ih.tail ⟨p.property.2, q.property.2, hs⟩

private lemma orient_along_link_path [DecidableEq ι] {q₀ : ι} {G : SimpleGraph ι}
    (hG : G ≤ (K.vertexLink q₀).oneSkeleton) {o : ι → ι → ι → Bool}
    (halt : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
      o b a c = !o a b c ∧ o a c b = !o a b c)
    (hcompat : ∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
      ({a, b, c} : Finset ι) ∈ K → ({a, b, d} : Finset ι) ∈ K → o a b c ≠ o a b d)
    {u w : ι} (p : G.Walk u w) (hp : p.IsPath) (hne : u ≠ w) :
    ∃ x ∈ p.support, ∃ y ∈ p.support, G.Adj u x ∧ G.Adj w y ∧ o q₀ u x = !o q₀ w y := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab q ih =>
    obtain ⟨hne_ab, hq₀a, hq₀b, hmem_ab⟩ := oneSkeleton_vertexLink_adj_iff.mp (hG hab)
    by_cases hbc : b = c
    · subst hbc; exact ⟨b, by simp, a, by simp, hab, hab.symm, by
        rw [(halt q₀ a b hq₀a hne_ab hq₀b hmem_ab).2, Bool.not_not]⟩
    · obtain ⟨x, hx, y, hy, hbx, hcy, hor⟩ := ih hp.of_cons hbc
      have hax : a ≠ x := fun h ↦ (List.nodup_cons.mp hp.support_nodup).1 (h ▸ hx)
      obtain ⟨hne_bx, _, hq₀x, hmem_bx⟩ := oneSkeleton_vertexLink_adj_iff.mp (hG hbx)
      have hcomp := hcompat q₀ b a x hq₀b hq₀a hne_ab.symm hq₀x hne_bx hax
        (triple_swap23 q₀ a b ▸ hmem_ab) hmem_bx
      have hflip : o q₀ b a = !o q₀ b x := by
        cases h1 : o q₀ b a <;> cases h2 : o q₀ b x <;> simp_all
      exact ⟨b, by simp, y, List.mem_cons_of_mem a hy, hab, hcy, by
        rw [← Bool.not_not (o q₀ a b), ← (halt q₀ a b hq₀a hne_ab hq₀b hmem_ab).2,
          hflip, Bool.not_not, hor]⟩

private lemma edgeShrink_link_q0 (hK : K.IsSurfaceTriangulation)
    (hcop : K.IsClosedSurfaceTriangulation ∨ K.IsOncePuncturedSurfaceTriangulation)
    {a b : ι} (hab : a ≠ b) (hc : K.IsCombinatorialCable a b)
    (hnc : K.IsNonCollidingShrink a b) (hnnf : ¬ K.InNonfacialTriangle a b)
    (hno_both : ∀ z : ι, ¬ (K.IsBoundaryEdge a z ∧ K.IsBoundaryEdge b z)) :
    (K.IsInteriorVertex a ∧ K.IsInteriorVertex b →
        (K.edgeShrink a b hab).IsInteriorVertex ⟨a, hab⟩) ∧
      ((K.IsBoundaryVertex a ∨ K.IsBoundaryVertex b) →
        (K.edgeShrink a b hab).IsBoundaryVertex ⟨a, hab⟩) := by
  classical
  have _ : Finite ι := hK.finite
  let q := edgeShrinkMap a b hab
  let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  let K' := K.edgeShrink a b hab
  obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
  have hdeg_val := @edgeShrink_deg_val ι K hK a b hab hadj hnc hnnf hno_both
  have hlink_pure := edgeShrink_vertexLink_isPure_one hK hab hadj hnc hnnf hno_both q₀
  have hlift : ∀ (p o_p : ι), (p = a ∧ o_p = b) ∨ (p = b ∧ o_p = a) → ∀ x y : ι,
      Relation.ReflTransGen
        (fun s t ↦ s ≠ o_p ∧ t ≠ o_p ∧ (K.vertexLink p).oneSkeleton.Adj s t) x y →
        (K'.vertexLink q₀).oneSkeleton.Reachable (q x) (q y) := fun p o_p hp x y hrt ↦ by
    induction hrt with
    | refl => exact SimpleGraph.Reachable.refl (q x)
    | @tail s t _ hs ih =>
      obtain ⟨hsne, htne, hst⟩ := hs
      obtain ⟨hne_st, hps, hpt, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hst
      have hqp : q p = q₀ := by rcases hp with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;> simp [q, q₀, hp1]
      have ⟨hsnb, htnb, hsna, htna⟩ : s ≠ b ∧ t ≠ b ∧ s ≠ a ∧ t ≠ a :=
        hp.elim (fun ⟨hp1, ho1⟩ ↦ ⟨ho1 ▸ hsne, ho1 ▸ htne, (hp1 ▸ hps).symm, (hp1 ▸ hpt).symm⟩)
          (fun ⟨hp1, ho1⟩ ↦ ⟨(hp1 ▸ hps).symm, (hp1 ▸ hpt).symm, ho1 ▸ hsne, ho1 ▸ htne⟩)
      exact ih.trans (SimpleGraph.Adj.reachable (oneSkeleton_vertexLink_adj_iff.mpr
        ⟨fun h ↦ hne_st (by simpa [q, hsnb, htnb, Subtype.ext_iff] using h),
         fun h ↦ hsna (by simpa [q, q₀, hsnb, Subtype.ext_iff] using h.symm),
         fun h ↦ htna (by simpa [q, q₀, htnb, Subtype.ext_iff] using h.symm),
         edgeShrink_triple_mem_iff.mpr ⟨p, s, t, hqp, rfl, rfl, hmem⟩⟩))
  have hne_bot : K'.vertexLink q₀ ≠ ⊥ := by
    rw [← PreAbstractSimplicialComplex.vertices_nonempty_iff]
    obtain ⟨u, hua, hub, hu⟩ : ∃ u, u ≠ a ∧ u ≠ b ∧ ({a, b, u} : Finset ι) ∈ K := by
      rcases hK.exists_facial_neighbors hadj with
        ⟨_, u, hua, hub, hu, _⟩ | ⟨_, u, _, _, hua, hub, _, _, hu, _, _⟩
      · exact ⟨u, hua, hub, hu⟩
      · exact ⟨u, hua, hub, hu⟩
    exact ⟨⟨u, hub⟩, mem_vertices_vertexLink_iff.mpr
      ((edgeShrink_adj_left_iff (fun h ↦ hua (congrArg Subtype.val h))).mpr
        (Or.inl (adj_of_triple hua.symm (triple_swap23 a b u ▸ hu))))⟩
  have hconn_q0 : ∀ x ∈ (K'.vertexLink q₀).vertices, ∀ y ∈ (K'.vertexLink q₀).vertices,
      (K'.vertexLink q₀).oneSkeleton.Reachable x y := by
    have hto_fac : ∀ x ∈ (K'.vertexLink q₀).vertices,
        ∃ u, u ≠ a ∧ u ≠ b ∧ ({a, b, u} : Finset ι) ∈ K ∧
          (K'.vertexLink q₀).oneSkeleton.Reachable x (q u) := fun x hx ↦ by
      have hq0x := mem_vertices_vertexLink_iff.mp hx
      have hxa : x.val ≠ a := fun h ↦ hq0x.ne (Subtype.ext h.symm)
      rcases (edgeShrink_adj_left_iff hq0x.ne.symm).mp hq0x with hax | hbx
      · have hrx := (hK.vertexLink_isLinkCycle_or_isLinkPath a).elim
          (fun h ↦ (PreAbstractSimplicialComplex.isLinkCycle_iff.mp h).2.2.2.1 x.val
            (mem_vertices_vertexLink_iff.mpr hax) b (mem_vertices_vertexLink_iff.mpr hadj))
          (fun h ↦ (PreAbstractSimplicialComplex.isLinkPath_iff.mp h).2.2.2.1 x.val
            (mem_vertices_vertexLink_iff.mpr hax) b (mem_vertices_vertexLink_iff.mpr hadj))
        obtain ⟨u, hbu, hrt⟩ := reachable_neighbor_avoiding x.property hrx
        obtain ⟨hbu', _, hau, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hbu
        exact ⟨u, hau.symm, hbu'.symm, hmem, by
          simpa [q, edgeShrinkMap_of_ne hab x.property] using hlift a b
              (Or.inl ⟨rfl, rfl⟩) x.val u hrt⟩
      · have hrx := (hK.vertexLink_isLinkCycle_or_isLinkPath b).elim
          (fun h ↦ (PreAbstractSimplicialComplex.isLinkCycle_iff.mp h).2.2.2.1 x.val
            (mem_vertices_vertexLink_iff.mpr hbx) a (mem_vertices_vertexLink_iff.mpr hadj.symm))
          (fun h ↦ (PreAbstractSimplicialComplex.isLinkPath_iff.mp h).2.2.2.1 x.val
            (mem_vertices_vertexLink_iff.mpr hbx) a (mem_vertices_vertexLink_iff.mpr hadj.symm))
        obtain ⟨u, hau, hrt⟩ := reachable_neighbor_avoiding hxa hrx
        obtain ⟨hau', _, hbu, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hau
        exact ⟨u, hau'.symm, hbu.symm, triple_swap12 b a u ▸ hmem, by
          simpa [q, edgeShrinkMap_of_ne hab x.property] using hlift b a
              (Or.inr ⟨rfl, rfl⟩) x.val u hrt⟩
    intro x hx y hy
    obtain ⟨u₁, hu1a, hu1b, h1, hr1⟩ := hto_fac x hx
    obtain ⟨u₂, hu2a, hu2b, h2, hr2⟩ := hto_fac y hy
    refine hr1.trans (SimpleGraph.Reachable.trans ?_ hr2.symm)
    by_cases heq : u₁ = u₂
    · exact heq ▸ SimpleGraph.Reachable.refl (q u₁)
    · rcases hK.exists_facial_neighbors hadj with ⟨_, _, _, _, _, huniq⟩ | ⟨hnbe, _⟩
      · exact (heq ((huniq u₁ hu1a hu1b h1).trans (huniq u₂ hu2a hu2b h2).symm)).elim
      · rcases hK.vertexLink_isLinkCycle_or_isLinkPath a with ha | ha
        · exact hlift a b (Or.inl ⟨rfl, rfl⟩) u₁ u₂ (isLinkCycle_reachable_avoiding ha heq
            (oneSkeleton_vertexLink_adj_iff.mpr ⟨hu1b.symm, hab, hu1a.symm, h1⟩)
            (oneSkeleton_vertexLink_adj_iff.mpr ⟨hu2b.symm, hab, hu2a.symm, h2⟩))
        · rcases hK.vertexLink_isLinkCycle_or_isLinkPath b with hb | hb
          · exact hlift b a (Or.inr ⟨rfl, rfl⟩) u₁ u₂ (isLinkCycle_reachable_avoiding hb heq
              (oneSkeleton_vertexLink_adj_iff.mpr
                ⟨hu1a.symm, hab.symm, hu1b.symm, triple_swap12 a b u₁ ▸ h1⟩)
              (oneSkeleton_vertexLink_adj_iff.mpr
                ⟨hu2a.symm, hab.symm, hu2b.symm, triple_swap12 a b u₂ ▸ h2⟩))
          · exact (hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inr (Or.inl (isBoundaryChord_iff.mpr
              ⟨hadj, isBoundaryVertex_iff.mpr ha, isBoundaryVertex_iff.mpr hb, hnbe⟩))⟩)).elim
  refine ⟨fun ⟨ha, hb⟩ ↦ isInteriorVertex_iff.mpr (PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
    ⟨Set.toFinite _, hlink_pure, hne_bot, hconn_q0, fun y hy ↦
      (hdeg_val (mem_vertices_vertexLink_iff.mp hy)).1.resolve_left fun h1 ↦ by
        rcases (hdeg_val (mem_vertices_vertexLink_iff.mp hy)).2.mp h1 with
          ⟨h0, _⟩ | ⟨_, h⟩ | ⟨hy0, _⟩
        · exact h0 rfl
        · exact h.elim (hK.not_isBoundaryEdge_of_isInteriorVertex ha)
            (hK.not_isBoundaryEdge_of_isInteriorVertex hb)
        · exact (mem_vertices_vertexLink_iff.mp hy).ne hy0.symm⟩),
    fun hbv_ab ↦ isBoundaryVertex_iff.mpr (PreAbstractSimplicialComplex.isLinkPath_iff.mpr
      ⟨Set.toFinite _, hlink_pure, hne_bot, hconn_q0,
        fun y hy ↦ (hdeg_val (mem_vertices_vertexLink_iff.mp hy)).1, ?_⟩)⟩
  let Ba := {z : ι | K.IsBoundaryEdge a z} \ {b}
  let Bb := {z : ι | K.IsBoundaryEdge b z} \ {a}
  have himg : Subtype.val '' {y ∈ (K'.vertexLink q₀).vertices |
        ({w | (K'.vertexLink q₀).oneSkeleton.Adj y w}).ncard = 1} = Ba ∪ Bb := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff, mem_vertices_vertexLink_iff, Ba, Bb]; constructor
    · rintro ⟨y, ⟨hq0y, h1⟩, rfl⟩
      rcases (hdeg_val hq0y).2.mp h1 with ⟨h0, _⟩ | ⟨_, h⟩ | ⟨hy0, _⟩
      · exact (h0 rfl).elim
      · exact h.elim (fun h' ↦ Or.inl ⟨h', y.property⟩)
          (fun h' ↦ Or.inr ⟨h', fun h'' ↦ hq0y.ne (Subtype.ext h''.symm)⟩)
      · exact (hq0y.ne hy0.symm).elim
    · rintro (⟨hbe, hzb⟩ | ⟨hbe, hza⟩)
      · have hz'q : (⟨z, hzb⟩ : {w : ι // w ≠ b}) ≠ q₀ :=
          fun h ↦ (isBoundaryEdge_iff.mp hbe).1.ne (congrArg Subtype.val h).symm
        have hq0z := (edgeShrink_adj_left_iff hz'q).mpr (Or.inl (isBoundaryEdge_iff.mp hbe).1)
        exact ⟨⟨z, hzb⟩, ⟨hq0z, (hdeg_val hq0z).2.mpr (Or.inr (Or.inl ⟨rfl, Or.inl hbe⟩))⟩, rfl⟩
      · have hzb : z ≠ b := (isBoundaryEdge_iff.mp hbe).1.ne.symm
        have hz'q : (⟨z, hzb⟩ : {w : ι // w ≠ b}) ≠ q₀ := fun h ↦ hza (congrArg Subtype.val h)
        have hq0z := (edgeShrink_adj_left_iff hz'q).mpr (Or.inr (isBoundaryEdge_iff.mp hbe).1)
        exact ⟨⟨z, hzb⟩, ⟨hq0z, (hdeg_val hq0z).2.mpr (Or.inr (Or.inl ⟨rfl, Or.inr hbe⟩))⟩, rfl⟩
  have hcard_B : ∀ p, K.IsBoundaryVertex p → {z : ι | K.IsBoundaryEdge p z}.ncard = 2 :=
    fun p hbp ↦ by
      have hop := hcop.resolve_left fun hcl ↦ hcl.not_isBoundaryVertex p hbp
      have h2 := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
        hop.pseudomanifoldBoundary_isLinkCycle).2.2.2.2 p (hK.mem_vertices_boundary_iff.mpr hbp)
      rwa [show {z : ι | K.IsBoundaryEdge p z} =
          {z : ι | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj p z} from
        Set.ext fun _ ↦ hK.boundary_oneSkeleton_adj_iff.symm]
  have hdisjB : Disjoint Ba Bb := Set.disjoint_left.mpr fun z h1 h2 ↦ hno_both z ⟨h1.1, h2.1⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_union_eq hdisjB (Set.toFinite _) (Set.toFinite _)]
  rcases hK.vertexLink_isLinkCycle_or_isLinkPath a with ha | ha <;>
    rcases hK.vertexLink_isLinkCycle_or_isLinkPath b with hb | hb
  · exact (hbv_ab.elim (isInteriorVertex_iff.mpr ha).not_isBoundaryVertex
      (isInteriorVertex_iff.mpr hb).not_isBoundaryVertex).elim
  · rw [show Ba = ∅ from Set.eq_empty_of_forall_notMem fun z hz ↦
        hK.not_isBoundaryEdge_of_isInteriorVertex (isInteriorVertex_iff.mpr ha) hz.1,
      Set.ncard_empty, zero_add, show Bb = {z : ι | K.IsBoundaryEdge b z} from
        Set.sdiff_singleton_eq_self fun h ↦ hK.not_isBoundaryEdge_of_isInteriorVertex
          (isInteriorVertex_iff.mpr ha) (isBoundaryEdge_comm.mp h),
      hcard_B b (isBoundaryVertex_iff.mpr hb)]
  · rw [show Bb = ∅ from Set.eq_empty_of_forall_notMem fun z hz ↦
        hK.not_isBoundaryEdge_of_isInteriorVertex (isInteriorVertex_iff.mpr hb) hz.1,
      Set.ncard_empty, add_zero, show Ba = {z : ι | K.IsBoundaryEdge a z} from
        Set.sdiff_singleton_eq_self fun h ↦ hK.not_isBoundaryEdge_of_isInteriorVertex
          (isInteriorVertex_iff.mpr hb) (isBoundaryEdge_comm.mp h),
      hcard_B a (isBoundaryVertex_iff.mpr ha)]
  · have hbe : K.IsBoundaryEdge a b := by
      by_contra hnot
      exact hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inr (Or.inl (isBoundaryChord_iff.mpr
        ⟨hadj, isBoundaryVertex_iff.mpr ha, isBoundaryVertex_iff.mpr hb, hnot⟩))⟩)
    have hBa1 : Ba.ncard + 1 = 2 := by
      rw [← Set.ncard_insert_of_notMem (a := b) (by simp [Ba]) (Set.toFinite _),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hbe,
        hcard_B a (isBoundaryVertex_iff.mpr ha)]
    have hBb1 : Bb.ncard + 1 = 2 := by
      rw [← Set.ncard_insert_of_notMem (a := a) (by simp [Bb]) (Set.toFinite _),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem (isBoundaryEdge_comm.mp hbe),
        hcard_B b (isBoundaryVertex_iff.mpr hb)]
    omega

private lemma edgeShrink_isSurface_of_cable (hK : K.IsSurfaceTriangulation)
    (hcop : K.IsClosedSurfaceTriangulation ∨ K.IsOncePuncturedSurfaceTriangulation)
    {a b : ι} (hab : a ≠ b) (hc : K.IsCombinatorialCable a b) :
    (K.edgeShrink a b hab).IsSurfaceTriangulation ∧
    (K.IsClosedSurfaceTriangulation → (K.edgeShrink a b hab).IsClosedSurfaceTriangulation) ∧
    (K.IsOncePuncturedSurfaceTriangulation →
      (K.edgeShrink a b hab).IsOncePuncturedSurfaceTriangulation) := by
  classical
  have _ : Finite ι := hK.finite
  let q := edgeShrinkMap a b hab
  let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  let K' := K.edgeShrink a b hab
  obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
  have hnc := hK.isNonCollidingShrink_of_isCombinatorialCable hc
  have hnnf : ¬ K.InNonfacialTriangle a b :=
    fun h ↦ hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inl h⟩)
  have hno_both : ∀ z : ι, ¬ (K.IsBoundaryEdge a z ∧ K.IsBoundaryEdge b z) := fun z ⟨haz, hbz⟩ ↦ by
    have ha_bv := hK.mem_vertices_boundary_iff.mp
      (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
        (hK.boundary_oneSkeleton_adj_iff.mpr haz).symm)
    have hb_bv := hK.mem_vertices_boundary_iff.mp
      (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
        (hK.boundary_oneSkeleton_adj_iff.mpr hbz).symm)
    have hop := hcop.resolve_left fun hcl ↦ hcl.not_isBoundaryVertex a ha_bv
    by_cases hbe : K.IsBoundaryEdge a b
    · have hcyc := link_three_cycle_eq (Or.inl hop.pseudomanifoldBoundary_isLinkCycle)
        (hK.boundary_oneSkeleton_adj_iff.mpr hbe) (hK.boundary_oneSkeleton_adj_iff.mpr hbz)
        (hK.boundary_oneSkeleton_adj_iff.mpr haz)
      have h3 : K.IsBoundaryThreeCycle := by
        rw [isBoundaryThreeCycle_iff, show {v : ι | K.IsBoundaryVertex v} = {a, b, z} from
          (Set.ext fun _ ↦ hK.mem_vertices_boundary_iff.symm).trans hcyc.2,
          show ({a, b, z} : Set ι) = ↑({a, b, z} : Finset ι) by simp, Set.ncard_coe_finset,
          card_triple hab (isBoundaryEdge_iff.mp haz).1.ne (isBoundaryEdge_iff.mp hbz).1.ne]
      exact hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inr (Or.inr (Or.inl ⟨hbe, h3⟩))⟩)
    · exact hnrod (isCombinatorialRod_iff.mpr
        ⟨hadj, Or.inr (Or.inl (isBoundaryChord_iff.mpr ⟨hadj, ha_bv, hb_bv, hbe⟩))⟩)
  have hlink_ne := fun v (hv : v ≠ q₀) ↦ edgeShrink_link_ne hK hab hadj hnc hnnf hno_both hv
  have hlink_q0 := edgeShrink_link_q0 hK hcop hab hc hnc hnnf hno_both
  have hconn : K'.oneSkeleton.Connected := by
    have _ : Nonempty {y : ι // y ≠ b} := ⟨q₀⟩
    refine ⟨fun x y ↦ ?_⟩
    suffices ∀ u v : ι, Relation.ReflTransGen K.oneSkeleton.Adj u v →
        K'.oneSkeleton.Reachable (q u) (q v) by
      simpa [q, edgeShrinkMap_of_ne hab x.property, edgeShrinkMap_of_ne hab y.property] using
        this x.val y.val ((SimpleGraph.reachable_iff_reflTransGen x.val y.val).mp
          (hK.oneSkeleton_connected.preconnected x.val y.val))
    intro u v huv; induction huv with
    | refl => exact SimpleGraph.Reachable.refl (q u)
    | @tail c d _ hcd ih =>
      by_cases hqeq : q c = q d
      · exact hqeq ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable
          (edgeShrink_oneSkeleton_adj_iff.mpr ⟨hqeq, c, d, rfl, rfl, hcd⟩))
  have hsurf' : K'.IsSurfaceTriangulation :=
    isSurfaceTriangulation_iff.mpr ⟨inferInstance, hconn, fun v ↦ by
      by_cases hv : v = q₀
      · subst hv; rcases hK.vertexLink_isLinkCycle_or_isLinkPath a with ha | ha <;>
          rcases hK.vertexLink_isLinkCycle_or_isLinkPath b with hb | hb
        · exact Or.inl (isInteriorVertex_iff.mp
            (hlink_q0.1 ⟨isInteriorVertex_iff.mpr ha, isInteriorVertex_iff.mpr hb⟩))
        · exact Or.inr (isBoundaryVertex_iff.mp (hlink_q0.2 (Or.inr (isBoundaryVertex_iff.mpr hb))))
        · exact Or.inr (isBoundaryVertex_iff.mp (hlink_q0.2 (Or.inl (isBoundaryVertex_iff.mpr ha))))
        · exact Or.inr (isBoundaryVertex_iff.mp (hlink_q0.2 (Or.inl (isBoundaryVertex_iff.mpr ha))))
      · exact (hK.vertexLink_isLinkCycle_or_isLinkPath v.val).imp
          (fun h ↦ isInteriorVertex_iff.mp ((hlink_ne v hv).1 (isInteriorVertex_iff.mpr h)))
          (fun h ↦ isBoundaryVertex_iff.mp ((hlink_ne v hv).2 (isBoundaryVertex_iff.mpr h)))⟩
  refine ⟨hsurf', fun hcl ↦ isClosedSurfaceTriangulation_iff.mpr ⟨hsurf', fun v ↦ by
      by_cases hv : v = q₀
      · exact hv ▸ hlink_q0.1 ⟨hcl.isInteriorVertex a, hcl.isInteriorVertex b⟩
      · exact (hlink_ne v hv).1 (hcl.isInteriorVertex v.val)⟩,
    fun hop ↦ isOncePuncturedSurfaceTriangulation_iff.mpr ⟨hsurf', ?_⟩⟩
  have hbdry_verts :
      (K'.pseudomanifoldBoundary 2).vertices = q '' (K.pseudomanifoldBoundary 2).vertices := by
    ext x; rw [hsurf'.mem_vertices_boundary_iff]
    simp only [Set.mem_image, hK.mem_vertices_boundary_iff]
    by_cases hx : x = q₀
    · subst hx; refine ⟨fun hbv ↦ ?_, fun ⟨u, hu, huq⟩ ↦
        hlink_q0.2 ((eq_or_eq_of_edgeShrinkMap_eq_left huq).elim
          (fun h ↦ Or.inl (h ▸ hu)) (fun h ↦ Or.inr (h ▸ hu)))⟩
      by_contra hnone; push Not at hnone
      exact (hlink_q0.1 ⟨isInteriorVertex_iff.mpr
          ((hK.vertexLink_isLinkCycle_or_isLinkPath a).resolve_right
            fun h ↦ hnone a (isBoundaryVertex_iff.mpr h) (edgeShrinkMap_left a b hab)),
        isInteriorVertex_iff.mpr ((hK.vertexLink_isLinkCycle_or_isLinkPath b).resolve_right
          fun h ↦ hnone b (isBoundaryVertex_iff.mpr h) (edgeShrinkMap_right a b hab))⟩
        ).not_isBoundaryVertex hbv
    · exact ⟨fun hbv ↦ ⟨x.val, isBoundaryVertex_iff.mpr
          ((hK.vertexLink_isLinkCycle_or_isLinkPath x.val).resolve_left
            fun hi ↦ ((hlink_ne x hx).1 (isInteriorVertex_iff.mpr hi)).not_isBoundaryVertex hbv),
          edgeShrinkMap_of_ne hab x.property⟩,
        fun ⟨u, hu, huq⟩ ↦ (hlink_ne x hx).2 (eq_of_edgeShrinkMap_eq_ne hx huq ▸ hu)⟩
  have hbdry_deg : ∀ x ∈ (K'.pseudomanifoldBoundary 2).vertices,
      ({y | (K'.pseudomanifoldBoundary 2).oneSkeleton.Adj x y}).ncard = 2 := fun x hx ↦ by
    have heq : {y | (K'.pseudomanifoldBoundary 2).oneSkeleton.Adj x y} =
        {y ∈ (K'.vertexLink x).vertices |
          ({z | (K'.vertexLink x).oneSkeleton.Adj y z}).ncard = 1} := by
      ext y; simp only [Set.mem_ofPred_eq, hsurf'.boundary_oneSkeleton_adj_iff,
        mem_vertices_vertexLink_iff]
      exact ⟨fun h ↦ ⟨(isBoundaryEdge_iff.mp h).1,
          (hsurf'.isBoundaryEdge_iff_link_deg_one (isBoundaryEdge_iff.mp h).1).mp h⟩,
        fun ⟨h1, h2⟩ ↦ (hsurf'.isBoundaryEdge_iff_link_deg_one h1).mpr h2⟩
    rw [heq]; exact (PreAbstractSimplicialComplex.isLinkPath_iff.mp
      (isBoundaryVertex_iff.mp (hsurf'.mem_vertices_boundary_iff.mp hx))).2.2.2.2.2
  refine PreAbstractSimplicialComplex.isLinkCycle_iff.mpr ⟨Set.toFinite _,
    isPure_one_of_card_le_two (L := K'.pseudomanifoldBoundary 2) (fun σ hσ ↦ by
      rw [← pseudomanifoldBoundary_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff] at hσ
      obtain ⟨_, ρ, hρ, hsub⟩ := hσ
      exact (Finset.card_le_card hsub).trans (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ).1).2.le)
      (fun x hx ↦ by
        obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero
          (s := {y | (K'.pseudomanifoldBoundary 2).oneSkeleton.Adj x y})
          (by rw [hbdry_deg x hx]; decide)
        exact ⟨w, hw⟩),
    by rw [← PreAbstractSimplicialComplex.vertices_nonempty_iff, hbdry_verts]
       exact (PreAbstractSimplicialComplex.vertices_nonempty_iff.mpr
         (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
           hop.pseudomanifoldBoundary_isLinkCycle).2.2.1).image q,
    fun x hx y hy ↦ ?_, hbdry_deg⟩
  obtain ⟨u, hu, rfl⟩ := hbdry_verts ▸ hx; obtain ⟨v, hv, rfl⟩ := hbdry_verts ▸ hy
  have hrt := (SimpleGraph.reachable_iff_reflTransGen u v).mp
    ((PreAbstractSimplicialComplex.isLinkCycle_iff.mp
      hop.pseudomanifoldBoundary_isLinkCycle).2.2.2.1 u hu v hv)
  clear hx hy hu hv; induction hrt with
  | refl => exact SimpleGraph.Reachable.refl (q u)
  | @tail c d _ hcd ih =>
    by_cases hqcd : q c = q d
    · exact hqcd ▸ ih
    · have hbe := hK.boundary_oneSkeleton_adj_iff.mp hcd
      have hqadj : K'.oneSkeleton.Adj (q c) (q d) :=
        edgeShrink_oneSkeleton_adj_iff.mpr ⟨hqcd, c, d, rfl, rfl, (isBoundaryEdge_iff.mp hbe).1⟩
      have hbe' : K'.IsBoundaryEdge (q c) (q d) :=
        (hsurf'.isBoundaryEdge_iff_link_deg_one hqadj).mpr
          ((edgeShrink_deg_val hK hab hadj hnc hnnf hno_both hqadj).2.mpr (by
            by_cases hc0 : q c = q₀
            · have hd0 : q d ≠ q₀ := fun h ↦ hqcd (hc0.trans h.symm)
              have hdv := eq_of_edgeShrinkMap_eq_ne hd0 rfl
              exact Or.inr (Or.inl ⟨hc0, (eq_or_eq_of_edgeShrinkMap_eq_left hc0).elim
                (fun h ↦ Or.inl (hdv ▸ h ▸ hbe)) (fun h ↦ Or.inr (hdv ▸ h ▸ hbe))⟩)
            · by_cases hd0 : q d = q₀
              · have hcv := eq_of_edgeShrinkMap_eq_ne hc0 rfl
                exact Or.inr (Or.inr ⟨hd0, (eq_or_eq_of_edgeShrinkMap_eq_left hd0).elim
                  (fun h ↦ Or.inl (hcv ▸ isBoundaryEdge_comm.mp (h ▸ hbe)))
                  (fun h ↦ Or.inr (hcv ▸ isBoundaryEdge_comm.mp (h ▸ hbe)))⟩)
              · exact Or.inl ⟨hc0, hd0,
                  eq_of_edgeShrinkMap_eq_ne hc0 rfl ▸ eq_of_edgeShrinkMap_eq_ne hd0 rfl ▸ hbe⟩))
      exact ih.trans (SimpleGraph.Adj.reachable (hsurf'.boundary_oneSkeleton_adj_iff.mpr hbe'))

/-- Shrinking a combinatorial cable of a closed surface triangulation yields a closed surface
triangulation. -/
theorem IsClosedSurfaceTriangulation.edgeShrink_of_isCombinatorialCable
    (hK : K.IsClosedSurfaceTriangulation) {a b : ι} (hab : a ≠ b)
    (hc : K.IsCombinatorialCable a b) : (K.edgeShrink a b hab).IsClosedSurfaceTriangulation :=
  (edgeShrink_isSurface_of_cable hK.isSurfaceTriangulation (Or.inl hK) hab hc).2.1 hK

/-- Shrinking a combinatorial cable of a once-punctured surface triangulation yields a
once-punctured surface triangulation. -/
theorem IsOncePuncturedSurfaceTriangulation.edgeShrink_of_isCombinatorialCable
    (hK : K.IsOncePuncturedSurfaceTriangulation) {a b : ι} (hab : a ≠ b)
    (hc : K.IsCombinatorialCable a b) :
    (K.edgeShrink a b hab).IsOncePuncturedSurfaceTriangulation :=
  (edgeShrink_isSurface_of_cable hK.isSurfaceTriangulation (Or.inr hK) hab hc).2.2 hK

private lemma edgeShrink_orientable_of_orientable
    {a b : ι} (hab : a ≠ b) (hadj : K.oneSkeleton.Adj a b) (hnc : K.IsNonCollidingShrink a b)
    (hnnf : ¬ K.InNonfacialTriangle a b)
    (hK : K.IsCombinatoriallyOrientable) : (K.edgeShrink a b hab).IsCombinatoriallyOrientable := by
  classical
  have hfac : ∀ z : ι, K.oneSkeleton.Adj a z → K.oneSkeleton.Adj b z →
      ({a, b, z} : Finset ι) ∈ K := fun z haz hbz ↦ by
    by_contra hnm
    exact hnnf (inNonfacialTriangle_iff.mpr
      ⟨z, isNonfacialTriangle_iff_not_mem.mpr ⟨hab, hbz.ne, haz.ne, hadj, hbz, haz, hnm⟩⟩)
  let q := edgeShrinkMap a b hab
  let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  let K' := K.edgeShrink a b hab
  obtain ⟨o, halt, hcompat⟩ := isCombinatoriallyOrientable_iff_finset.mp hK
  let unq (s : Finset {w : ι // w ≠ b}) (x : {w : ι // w ≠ b}) : ι :=
    if x = q₀ then if insert a ((s.erase q₀).image Subtype.val) ∈ K then a else b else x.val
  let lift (x y z : {w : ι // w ≠ b}) : Bool :=
    o (unq {x, y, z} x) (unq {x, y, z} y) (unq {x, y, z} z)
  have hunq1 : ∀ u v w : ι, q u ≠ q v → q v ≠ q w → q u ≠ q w → ({u, v, w} : Finset ι) ∈ K →
      unq {q u, q v, q w} (q u) = u := fun u v w huv hvw huw hm ↦ by
    by_cases hu0 : q u = q₀
    · have hv0 : q v ≠ q₀ := fun h ↦ huv (hu0.trans h.symm)
      have hw0 : q w ≠ q₀ := fun h ↦ huw (hu0.trans h.symm)
      have hve := eq_of_edgeShrinkMap_eq_ne hv0 rfl
      have hwe := eq_of_edgeShrinkMap_eq_ne hw0 rfl
      have hvb : v ≠ b := hve ▸ (q v).property; have hwb : w ≠ b := hwe ▸ (q w).property
      have hva : v ≠ a := fun h ↦ hv0 (h ▸ edgeShrinkMap_left a b hab)
      have hwa : w ≠ a := fun h ↦ hw0 (h ▸ edgeShrinkMap_left a b hab)
      have her : (({q₀, q v, q w} : Finset _).erase q₀).image Subtype.val = {v, w} := by
        rw [Finset.erase_insert (by simp [hv0.symm, hw0.symm]), Finset.image_insert,
          Finset.image_singleton, ← hve, ← hwe]
      simp only [unq, hu0, ↓reduceIte, her]
      rcases eq_or_eq_of_edgeShrinkMap_eq_left hu0 with hua | hub
      · rw [hua]; exact ite_eq_left (hua ▸ hm)
      · rw [hub]; exact ite_eq_right fun ha ↦
          (isNonCollidingShrink_iff_finset.mp hnc) v w (fun h ↦ hvw (h ▸ rfl))
            hva hwa hvb hwb ha (hub ▸ hm)
    · simp only [unq, hu0, ↓reduceIte]; exact (eq_of_edgeShrinkMap_eq_ne hu0 rfl).symm
  have hlift : ∀ u v w : ι, q u ≠ q v → q v ≠ q w → q u ≠ q w → ({u, v, w} : Finset ι) ∈ K →
      lift (q u) (q v) (q w) = o u v w := fun u v w h1 h2 h3 hm ↦ by
    simp only [lift, hunq1 u v w h1 h2 h3 hm,
      triple_swap12 (q u) (q v) (q w) ▸ hunq1 v u w h1.symm h3 h2 (triple_swap12 u v w ▸ hm),
      triple_swap13 (q u) (q v) (q w) ▸ hunq1 w v u h2.symm h1.symm h3.symm
        (triple_swap13 u v w ▸ hm)]
  have hcpair : ∀ u v₁ v₂ w₁ w₂ : ι, u ≠ v₁ → u ≠ w₁ → v₁ ≠ w₁ → u ≠ v₂ → u ≠ w₂ → v₂ ≠ w₂ →
      v₁ ≠ v₂ → w₁ ≠ v₂ → w₂ ≠ v₁ → ({u, v₁, w₁} : Finset ι) ∈ K → ({u, v₂, w₂} : Finset ι) ∈ K →
      ({u, v₁, v₂} : Finset ι) ∈ K → o u v₁ w₁ ≠ o u v₂ w₂ :=
    fun u v₁ v₂ w₁ w₂ h1 h2 h3 h4 h5 h6 hv12 hw1v2 hw2v1 m1 m2 mf ↦ by
      have c1 := hcompat u v₁ w₁ v₂ h1 h2 h3 h4 hv12 hw1v2 m1 mf
      have c2 := hcompat u v₂ w₂ v₁ h4 h5 h6 h1 hv12.symm hw2v1 m2 (triple_swap23 u v₁ v₂ ▸ mf)
      have fl := (halt u v₁ v₂ h1 hv12 h4 mf).2
      revert c1 c2 fl
      generalize o u v₁ w₁ = b1; generalize o u v₂ w₂ = b2
      generalize o u v₁ v₂ = b3; generalize o u v₂ v₁ = b4
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  refine isCombinatoriallyOrientable_iff_finset.mpr ⟨lift, fun x y z hxy hyz hxz hm ↦ by
    obtain ⟨u, v, w, rfl, rfl, rfl, hKm⟩ := edgeShrink_triple_mem_iff.mp hm
    rw [hlift u v w hxy hyz hxz hKm,
      hlift v u w hxy.symm hxz hyz (triple_swap12 u v w ▸ hKm),
      hlift u w v hxz hyz.symm hxy (triple_swap23 u v w ▸ hKm)]
    exact halt u v w (fun h ↦ hxy (h ▸ rfl)) (fun h ↦ hyz (h ▸ rfl)) (fun h ↦ hxz (h ▸ rfl)) hKm,
    fun x y c d hxy hxc hyc hxd hyd hcd h1 h2 ↦ ?_⟩
  obtain ⟨u₁, v₁, w₁, hu1, hv1, hw1, hm1⟩ := edgeShrink_triple_mem_iff.mp h1
  obtain ⟨u₂, v₂, w₂, hu2, hv2, hw2, hm2⟩ := edgeShrink_triple_mem_iff.mp h2
  rw [show lift x y c = o u₁ v₁ w₁ from by
    rw [← hu1, ← hv1, ← hw1]; exact hlift u₁ v₁ w₁ (hu1.trans_ne (hxy.trans_eq hv1.symm))
      (hv1.trans_ne (hyc.trans_eq hw1.symm)) (hu1.trans_ne (hxc.trans_eq hw1.symm)) hm1,
    show lift x y d = o u₂ v₂ w₂ from by
    rw [← hu2, ← hv2, ← hw2]; exact hlift u₂ v₂ w₂ (hu2.trans_ne (hxy.trans_eq hv2.symm))
      (hv2.trans_ne (hyd.trans_eq hw2.symm)) (hu2.trans_ne (hxd.trans_eq hw2.symm)) hm2]
  have n1 : u₁ ≠ v₁ ∧ u₁ ≠ w₁ ∧ v₁ ≠ w₁ :=
    ⟨fun h ↦ hxy (hu1.symm.trans (h ▸ hv1)), fun h ↦ hxc (hu1.symm.trans (h ▸ hw1)),
      fun h ↦ hyc (hv1.symm.trans (h ▸ hw1))⟩
  have n2 : u₂ ≠ v₂ ∧ u₂ ≠ w₂ ∧ v₂ ≠ w₂ :=
    ⟨fun h ↦ hxy (hu2.symm.trans (h ▸ hv2)), fun h ↦ hxd (hu2.symm.trans (h ▸ hw2)),
      fun h ↦ hyd (hv2.symm.trans (h ▸ hw2))⟩
  have hwne : w₁ ≠ w₂ := fun h ↦ hcd (hw1.symm.trans (h ▸ hw2))
  by_cases hu_eq : u₁ = u₂
  · subst hu_eq; by_cases hv_eq : v₁ = v₂
    · subst hv_eq; exact hcompat u₁ v₁ w₁ w₂ n1.1 n1.2.1 n1.2.2 n2.2.1 n2.2.2 hwne hm1 hm2
    · have hvab := ((edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp (hv1.trans hv2.symm)).resolve_left
        hv_eq
      have hmf : ({u₁, v₁, v₂} : Finset ι) ∈ K := by
        rcases hvab with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1'] at n1 hm1 ⊢ <;> rw [h2'] at n2 hm2 ⊢
        · exact triple_rot2 a b u₁ ▸ hfac u₁
            (adj_of_triple n1.1.symm (triple_swap12 u₁ a w₁ ▸ hm1))
            (adj_of_triple n2.1.symm (triple_swap12 u₁ b w₂ ▸ hm2))
        · exact triple_swap23 u₁ b a ▸ triple_rot2 a b u₁ ▸ hfac u₁
            (adj_of_triple n2.1.symm (triple_swap12 u₁ a w₂ ▸ hm2))
            (adj_of_triple n1.1.symm (triple_swap12 u₁ b w₁ ▸ hm1))
      exact hcpair u₁ v₁ v₂ w₁ w₂ n1.1 n1.2.1 n1.2.2 n2.1 n2.2.1 n2.2.2 hv_eq
        (fun h ↦ hyc (hv2.symm.trans (h ▸ hw1))) (fun h ↦ hyd (hv1.symm.trans (h ▸ hw2)))
        hm1 hm2 hmf
  · have huab := ((edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp (hu1.trans hu2.symm)).resolve_left
      hu_eq
    have hx0 : x = q₀ := by
      rcases huab with ⟨h1', _⟩ | ⟨h1', _⟩ <;> rw [← hu1, h1'] <;> simp [q₀]
    have hy0 : y ≠ q₀ := fun h ↦ hxy (hx0.trans h.symm)
    have hv_eq : v₁ = v₂ :=
      (eq_of_edgeShrinkMap_eq_ne hy0 hv1).trans (eq_of_edgeShrinkMap_eq_ne hy0 hv2).symm
    subst hv_eq
    have hmf : ({v₁, u₁, u₂} : Finset ι) ∈ K := by
      rcases huab with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1'] at n1 hm1 ⊢ <;> rw [h2'] at n2 hm2 ⊢
      · exact triple_rot2 a b v₁ ▸ hfac v₁ (adj_of_triple n1.1 hm1) (adj_of_triple n2.1 hm2)
      · exact triple_swap23 v₁ b a ▸ triple_rot2 a b v₁ ▸
          hfac v₁ (adj_of_triple n2.1 hm2) (adj_of_triple n1.1 hm1)
    have hneq := hcpair v₁ u₁ u₂ w₁ w₂ n1.1.symm n1.2.2 n1.2.1 n2.1.symm n2.2.2 n2.2.1 hu_eq
      (fun h ↦ hxc (hu2.symm.trans (h ▸ hw1))) (fun h ↦ hxd (hu1.symm.trans (h ▸ hw2)))
      (triple_swap12 u₁ v₁ w₁ ▸ hm1) (triple_swap12 u₂ v₁ w₂ ▸ hm2) hmf
    rw [(halt u₁ v₁ w₁ n1.1 n1.2.2 n1.2.1 hm1).1,
      (halt u₂ v₁ w₂ n2.1 n2.2.2 n2.2.1 hm2).1] at hneq
    exact fun h ↦ hneq (congrArg (!·) h)

private lemma orientable_of_edgeShrink_orientable (hK : K.IsSurfaceTriangulation)
    {a b : ι} (hab : a ≠ b) (hc : K.IsCombinatorialCable a b)
    (hnc : K.IsNonCollidingShrink a b) (hsurf' : (K.edgeShrink a b hab).IsSurfaceTriangulation)
    (hK' : (K.edgeShrink a b hab).IsCombinatoriallyOrientable) : K.IsCombinatoriallyOrientable := by
  classical
  let q := edgeShrinkMap a b hab
  let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  let K' := K.edgeShrink a b hab
  obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
  obtain ⟨o', halt', hcompat'⟩ := isCombinatoriallyOrientable_iff_finset.mp hK'
  have hother : ∀ u : ι, u ≠ a → u ≠ b → ({a, b, u} : Finset ι) ∈ K →
      ∃ p z : ι, (p = a ∨ p = b) ∧ z ≠ a ∧ z ≠ b ∧ z ≠ u ∧ ({p, u, z} : Finset ι) ∈ K :=
    fun u hua hub hm ↦ by
      have hq0u : K'.oneSkeleton.Adj q₀ ⟨u, hub⟩ :=
        (edgeShrink_adj_left_iff (fun h ↦ hua (congrArg Subtype.val h))).mpr
          (Or.inl (adj_of_triple hua.symm (triple_swap23 a b u ▸ hm)))
      obtain ⟨z', hz'⟩ := Set.nonempty_of_ncard_ne_zero
        (s := {z | (K'.vertexLink q₀).oneSkeleton.Adj ⟨u, hub⟩ z})
        (by
          rcases hsurf'.link_deg_one_or_two hq0u with h | h
          · rw [h]; decide
          · rw [h]; decide)
      obtain ⟨huz', _, hq0z', hK'm⟩ := oneSkeleton_vertexLink_adj_iff.mp hz'
      exact ((edgeShrink_triple_left_iff (fun h ↦ hua (congrArg Subtype.val h))
          hq0z'.symm).mp hK'm).elim
        (fun ha ↦ ⟨a, z'.val, Or.inl rfl, fun h ↦ hq0z' (Subtype.ext h.symm), z'.property,
          fun h ↦ huz' (Subtype.ext h.symm), ha⟩)
        (fun hb ↦ ⟨b, z'.val, Or.inr rfl, fun h ↦ hq0z' (Subtype.ext h.symm), z'.property,
          fun h ↦ huz' (Subtype.ext h.symm), hb⟩)
  let colVal : ι → Bool := fun u ↦ if h : u ≠ a ∧ u ≠ b ∧ ({a, b, u} : Finset ι) ∈ K then
    if (hother u h.1 h.2.1 h.2.2).choose = a
    then o' q₀ (q u) (q (hother u h.1 h.2.1 h.2.2).choose_spec.choose)
    else !o' q₀ (q u) (q (hother u h.1 h.2.1 h.2.2).choose_spec.choose) else false
  have hcol : ∀ (p u z : ι), (p = a ∨ p = b) → u ≠ a → u ≠ b → z ≠ a → z ≠ b → z ≠ u →
      ({a, b, u} : Finset ι) ∈ K → ({p, u, z} : Finset ι) ∈ K →
      colVal u = if p = a then o' q₀ (q u) (q z) else !o' q₀ (q u) (q z) := by
    intro p u z hp hua hub hza hzb hzu hm h1
    simp only [colVal,
      dite_eq_left (⟨hua, hub, hm⟩ : u ≠ a ∧ u ≠ b ∧ ({a, b, u} : Finset ι) ∈ K)]
    generalize_proofs hex
    set p' := hex.choose with hp'_def
    set z' := hex.choose_spec.choose with hz'_def
    obtain ⟨hp'ab, hz'a, hz'b, hz'u, h2⟩ := hex.choose_spec.choose_spec
    have hqp : q p = q₀ := by rcases hp with rfl | rfl <;> simp [q, q₀]
    have hqp' : q p' = q₀ := by rcases hp'ab with h | h <;> rw [hp'_def, h] <;> simp [q, q₀]
    have h1' : ({q₀, q u, q z} : Finset _) ∈ K' :=
      edgeShrink_triple_mem_iff.mpr ⟨p, u, z, hqp, rfl, rfl, h1⟩
    have h2' : ({q₀, q u, q z'} : Finset _) ∈ K' :=
      edgeShrink_triple_mem_iff.mpr ⟨p', u, z', hqp', rfl, rfl, h2⟩
    by_cases hpp : p' = p
    · have hz_eq : z' = z := by
        have hpu := adj_of_triple (hp.elim (fun h ↦ h ▸ hua.symm) (fun h ↦ h ▸ hub.symm)) h1
        have hmem_p : ({p, u, if p = a then b else a} : Finset ι) ∈ K := by
          rcases hp with hpa | hpb
          · rw [hpa, ite_eq_left rfl]; exact triple_swap23 a b u ▸ hm
          · rw [hpb, ite_eq_right hab.symm]
            exact triple_swap23 b a u ▸ triple_swap12 a b u ▸ hm
        rcases hK.exists_facial_neighbors hpu with
          ⟨_, _, _, _, _, hu1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hu2⟩
        · exact (hu1 z' (hp.elim (fun h ↦ h ▸ hz'a) (fun h ↦ h ▸ hz'b)) hz'u (hpp ▸ h2)).trans
            (hu1 z (hp.elim (fun h ↦ h ▸ hza) (fun h ↦ h ▸ hzb)) hzu h1).symm
        · rcases hp with hpa | hpb
          · rw [ite_eq_left hpa] at hmem_p
            have hfb := hu2 b (hpa.symm ▸ hab.symm) hub.symm hmem_p
            have hf1 := hu2 z (hpa.symm ▸ hza) hzu h1
            have hf2 := hu2 z' (hpa.symm ▸ hz'a) hz'u (hpp ▸ h2)
            rcases hfb with h' | h' <;> rcases hf1 with h1'' | h1'' <;> rcases hf2 with h2'' | h2''
            all_goals first | exact h2''.trans h1''.symm | exact (hzb (h1''.trans h'.symm)).elim |
              exact (hz'b (h2''.trans h'.symm)).elim
          · rw [ite_eq_right (hpb ▸ hab.symm)] at hmem_p
            have hfb := hu2 a (hpb.symm ▸ hab) hua.symm hmem_p
            have hf1 := hu2 z (hpb.symm ▸ hzb) hzu h1
            have hf2 := hu2 z' (hpb.symm ▸ hz'b) hz'u (hpp ▸ h2)
            rcases hfb with h' | h' <;> rcases hf1 with h1'' | h1'' <;> rcases hf2 with h2'' | h2''
            all_goals first | exact h2''.trans h1''.symm | exact (hza (h1''.trans h'.symm)).elim |
              exact (hz'a (h2''.trans h'.symm)).elim
      rw [← hp'_def, hpp, hz_eq]
    · have hzz' : z ≠ z' := fun h ↦ by
        rcases hp with hpa | hpb <;> rcases hp'ab with hp'a | hp'b
        · exact hpp (hp'a.trans hpa.symm)
        · exact (isNonCollidingShrink_iff_finset.mp hnc) u z hzu.symm hua hza hub hzb
            (hpa ▸ h1) (hp'b ▸ h ▸ h2)
        · exact (isNonCollidingShrink_iff_finset.mp hnc) u z hzu.symm hua hza hub hzb
            (hp'a ▸ h ▸ h2) (hpb ▸ h1)
        · exact hpp (hp'b.trans hpb.symm)
      have hqne0 : ∀ r, r ≠ a → r ≠ b → q₀ ≠ q r := fun r hra hrb h ↦
        hra (by simpa [q, q₀, hrb, Subtype.ext_iff] using h.symm)
      have hqne2 : ∀ r s, r ≠ b → s ≠ b → r ≠ s → q r ≠ q s := fun r s hrb hsb hrs h ↦
        hrs (by simpa [q, hrb, hsb, Subtype.ext_iff] using h)
      have hcomp := hcompat' q₀ (q u) (q z) (q z')
        (hqne0 u hua hub) (hqne0 z hza hzb) (hqne2 u z hub hzb hzu.symm)
        (hqne0 z' hz'a hz'b) (hqne2 u z' hub hz'b hz'u.symm) (hqne2 z z' hzb hz'b hzz') h1' h2'
      rcases hp with hpa | hpb <;> rcases hp'ab with hp'a | hp'b
      · exact (hpp (hp'a.trans hpa.symm)).elim
      · rw [hpa, hp'b, ite_eq_left rfl, ite_eq_right hab.symm]
        revert hcomp; generalize o' q₀ (q u) (q z) = x; generalize o' q₀ (q u) (q z') = y
        cases x <;> cases y <;> decide
      · rw [hpb, hp'a, ite_eq_left rfl, ite_eq_right hab.symm]
        revert hcomp; generalize o' q₀ (q u) (q z) = x; generalize o' q₀ (q u) (q z') = y
        cases x <;> cases y <;> decide
      · exact (hpp (hp'b.trans hpb.symm)).elim
  let o : ι → ι → ι → Bool := fun x y z ↦
    if x = a ∧ y = b then colVal z else if x = b ∧ y = a then !colVal z
    else if x = a ∧ z = b then !colVal y else if x = b ∧ z = a then colVal y
    else if y = a ∧ z = b then colVal x else if y = b ∧ z = a then !colVal x
    else o' (q x) (q y) (q z)
  have ho_eq : ∀ r s t, ¬ ((r = a ∧ s = b) ∨ (r = b ∧ s = a)) →
      ¬ ((r = a ∧ t = b) ∨ (r = b ∧ t = a)) →
      ¬ ((s = a ∧ t = b) ∨ (s = b ∧ t = a)) → o r s t = o' (q r) (q s) (q t) :=
    fun r s t h1 h2 h3 ↦ by
      simp only [o, not_or.mp h1 |>.1, not_or.mp h1 |>.2, not_or.mp h2 |>.1, not_or.mp h2 |>.2,
        not_or.mp h3 |>.1, not_or.mp h3 |>.2, ↓reduceIte]
  have hqne : ∀ r s, r ≠ s → ¬ ((r = a ∧ s = b) ∨ (r = b ∧ s = a)) → q r ≠ q s :=
    fun r s hrs hnab hq ↦ by
      rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hq with h | h | h <;> tauto
  have halt_o : ∀ x y z : ι, x ≠ y → y ≠ z → x ≠ z → ({x, y, z} : Finset ι) ∈ K →
      o y x z = !o x y z ∧ o x z y = !o x y z := fun x y z hxy hyz hxz hmem ↦ by
    by_cases h1 : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨ ((x = a ∧ z = b) ∨ (x = b ∧ z = a)) ∨
        ((y = a ∧ z = b) ∨ (y = b ∧ z = a))
    · rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [o, hab, hab.symm, hxy, hyz, hxz, hxy.symm, hyz.symm, hxz.symm]
    · have hxy' : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := (not_or.mp h1).1
      have hxz' : ¬ ((x = a ∧ z = b) ∨ (x = b ∧ z = a)) := (not_or.mp (not_or.mp h1).2).1
      have hyz' : ¬ ((y = a ∧ z = b) ∨ (y = b ∧ z = a)) := (not_or.mp (not_or.mp h1).2).2
      rw [ho_eq x y z hxy' hxz' hyz',
        ho_eq y x z (fun h ↦ hxy' (h.elim (fun ⟨p, q⟩ ↦ Or.inr ⟨q, p⟩)
          (fun ⟨p, q⟩ ↦ Or.inl ⟨q, p⟩))) hyz' hxz',
        ho_eq x z y hxz' hxy' (fun h ↦ hyz' (h.elim (fun ⟨p, q⟩ ↦ Or.inr ⟨q, p⟩)
          (fun ⟨p, q⟩ ↦ Or.inl ⟨q, p⟩)))]
      exact halt' (q x) (q y) (q z) (hqne x y hxy hxy') (hqne y z hyz hyz') (hqne x z hxz hxz')
        (edgeShrink_triple_mem_iff.mpr ⟨x, y, z, rfl, rfl, rfl, hmem⟩)
  have hcol_ne : ∀ u w : ι, u ≠ w → u ≠ a → u ≠ b → w ≠ a → w ≠ b →
      ({a, b, u} : Finset ι) ∈ K → ({a, b, w} : Finset ι) ∈ K → colVal u ≠ colVal w :=
    fun u w huw hua hub hwa hwb hu_m hw_m ↦ by
      have hnbe : ¬ K.IsBoundaryEdge a b := fun hbe ↦ by
        rcases hK.exists_facial_neighbors hadj with ⟨_, _, _, _, _, huniq⟩ | ⟨h', _⟩
        · exact huw ((huniq u hua hub hu_m).trans (huniq w hwa hwb hw_m).symm)
        · exact h' hbe
      have hside : ∀ (p o_p : ι), (p = a ∧ o_p = b) ∨ (p = b ∧ o_p = a) →
          K.IsInteriorVertex p → colVal u ≠ colVal w := by
        intro p o_p hp hpint
        have hqp : q p = q₀ := by rcases hp with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;> simp [q, q₀, hp1]
        let G : SimpleGraph {y : ι // y ≠ b} :=
          { Adj := fun x y ↦ x ≠ q₀ ∧ y ≠ q₀ ∧ (K.vertexLink p).oneSkeleton.Adj x.val y.val
            symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
            loopless := ⟨fun x h ↦ (K.vertexLink p).oneSkeleton.loopless.irrefl x.val h.2.2⟩ }
        have hGle : G ≤ (K'.vertexLink q₀).oneSkeleton := fun x y ⟨hx, hy, hxy⟩ ↦ by
          obtain ⟨h1, _, _, hm⟩ := oneSkeleton_vertexLink_adj_iff.mp hxy
          exact oneSkeleton_vertexLink_adj_iff.mpr ⟨fun h ↦ h1 (congrArg Subtype.val h),
            hx.symm, hy.symm, edgeShrink_triple_mem_iff.mpr
              ⟨p, x.val, y.val, hqp, edgeShrinkMap_of_ne hab x.property, edgeShrinkMap_of_ne hab
                  y.property, hm⟩⟩
        have hadj_u : (K.vertexLink p).oneSkeleton.Adj o_p u := oneSkeleton_vertexLink_adj_iff.mpr
          (by rcases hp with ⟨hp1, ho1⟩ | ⟨hp1, ho1⟩ <;> rw [hp1, ho1]
              · exact ⟨hub.symm, hab, hua.symm, hu_m⟩
              · exact ⟨hua.symm, hab.symm, hub.symm, triple_swap12 a b u ▸ hu_m⟩)
        have hadj_w : (K.vertexLink p).oneSkeleton.Adj o_p w := oneSkeleton_vertexLink_adj_iff.mpr
          (by rcases hp with ⟨hp1, ho1⟩ | ⟨hp1, ho1⟩ <;> rw [hp1, ho1]
              · exact ⟨hwb.symm, hab, hwa.symm, hw_m⟩
              · exact ⟨hwa.symm, hab.symm, hwb.symm, triple_swap12 a b w ▸ hw_m⟩)
        have hliftG : ∀ x y : ι, Relation.ReflTransGen
            (fun s t ↦ s ≠ o_p ∧ t ≠ o_p ∧ (K.vertexLink p).oneSkeleton.Adj s t) x y →
            G.Reachable (q x) (q y) := fun x y hr ↦ by
          induction hr with
          | refl => exact SimpleGraph.Reachable.refl (q x)
          | @tail s t _ hs ih =>
            obtain ⟨hso, hto, hst⟩ := hs
            obtain ⟨_, hps, hpt, _⟩ := oneSkeleton_vertexLink_adj_iff.mp hst
            have ⟨hsnb, htnb, hsna, htna⟩ : s ≠ b ∧ t ≠ b ∧ s ≠ a ∧ t ≠ a := by
              rcases hp with ⟨hp1, ho1⟩ | ⟨hp1, ho1⟩ <;> rw [hp1] at hps hpt <;> rw [ho1] at hso hto
              · exact ⟨hso, hto, hps.symm, hpt.symm⟩
              · exact ⟨hps.symm, hpt.symm, hso, hto⟩
            exact ih.trans (SimpleGraph.Adj.reachable ⟨by simp [q, q₀, hsnb, hsna, Subtype.ext_iff],
              by simp [q, q₀, htnb, htna, Subtype.ext_iff], by simpa [q, hsnb, htnb] using hst⟩)
        obtain ⟨pth⟩ := hliftG u w
          (isLinkCycle_reachable_avoiding (isInteriorVertex_iff.mp hpint) huw hadj_u hadj_w)
        obtain ⟨x, _, y, _, ⟨_, hx0, hux⟩, ⟨_, hy0, hwy⟩, hor⟩ :=
          orient_along_link_path hGle halt' hcompat'
            pth.toPath.val pth.toPath.property (by simp [q, hub, hwb, Subtype.ext_iff, huw])
        obtain ⟨hux', _, _, hmux⟩ := oneSkeleton_vertexLink_adj_iff.mp hux
        obtain ⟨hwy', _, _, hmwy⟩ := oneSkeleton_vertexLink_adj_iff.mp hwy
        rw [show (q u).val = u by simp [q, hub]] at hux' hmux
        rw [show (q w).val = w by simp [q, hwb]] at hwy' hmwy
        have hcu := hcol p u x.val (hp.imp And.left And.left) hua hub
          (fun h ↦ hx0 (Subtype.ext h)) x.property hux'.symm hu_m hmux
        have hcw := hcol p w y.val (hp.imp And.left And.left) hwa hwb
          (fun h ↦ hy0 (Subtype.ext h)) y.property hwy'.symm hw_m hmwy
        have hqx : q x.val = x := edgeShrinkMap_of_ne hab x.property
        have hqy : q y.val = y := edgeShrinkMap_of_ne hab y.property
        rw [hcu, hcw, hqx, hqy, hor]
        rcases hp with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;> rw [hp1] <;> simp [hab.symm]
      rcases hK.vertexLink_isLinkCycle_or_isLinkPath a with ha | ha
      · exact hside a b (Or.inl ⟨rfl, rfl⟩) (isInteriorVertex_iff.mpr ha)
      · rcases hK.vertexLink_isLinkCycle_or_isLinkPath b with hb | hb
        · exact hside b a (Or.inr ⟨rfl, rfl⟩) (isInteriorVertex_iff.mpr hb)
        · exact (hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inr (Or.inl (isBoundaryChord_iff.mpr
            ⟨hadj, isBoundaryVertex_iff.mpr ha, isBoundaryVertex_iff.mpr hb, hnbe⟩))⟩)).elim
  have hcase_col : ∀ p o_p u z : ι, (p = a ∧ o_p = b) ∨ (p = b ∧ o_p = a) →
      p ≠ u → u ≠ o_p → p ≠ z → z ≠ o_p → z ≠ u →
      ({p, u, o_p} : Finset ι) ∈ K → ({p, u, z} : Finset ι) ∈ K →
      o p u o_p ≠ o p u z := fun p o_p u z hp hpu huo hpz hzo hzu hm1 hm2 ↦ by
    have ⟨hua, hub, hza, hzb⟩ : u ≠ a ∧ u ≠ b ∧ z ≠ a ∧ z ≠ b := by
      rcases hp with ⟨hp1, ho1⟩ | ⟨hp1, ho1⟩ <;> rw [hp1] at hpu hpz <;> rw [ho1] at huo hzo
      · exact ⟨hpu.symm, huo, hpz.symm, hzo⟩
      · exact ⟨huo, hpu.symm, hzo, hpz.symm⟩
    have h1' : ({a, b, u} : Finset ι) ∈ K := by
      rcases hp with ⟨hp1, ho1⟩ | ⟨hp1, ho1⟩ <;> rw [hp1, ho1] at hm1
      · exact triple_swap23 a u b ▸ hm1
      · exact triple_swap12 b a u ▸ triple_swap23 b u a ▸ hm1
    have hc_eq := hcol p u z (hp.imp And.left And.left) hua hub hza hzb hzu h1' hm2
    rcases hp with ⟨hp1, ho1⟩ | ⟨hp1, ho1⟩ <;> rw [hp1] at hc_eq ⊢ <;> rw [ho1]
    · simp only [↓reduceIte] at hc_eq
      rw [show o a u b = !colVal u by simp [o, hab, hub],
        show o a u z = o' q₀ (q u) (q z) by simp [o, hzb, hza, hub, hab, q, q₀], hc_eq]
      cases o' q₀ (q u) (q z) <;> decide
    · simp only [hab.symm, ↓reduceIte] at hc_eq
      rw [show o b u a = colVal u by simp [o, hab.symm, hua],
        show o b u z = o' q₀ (q u) (q z) by simp [o, hzb, hza, hua, hab.symm, q, q₀], hc_eq]
      cases o' q₀ (q u) (q z) <;> decide
  refine isCombinatoriallyOrientable_iff_finset.mpr
    ⟨o, halt_o, fun x y c d hxy hxc hyc hxd hyd hcd h1 h2 ↦ ?_⟩
  have hswap : ∀ r s t w : ι, r ≠ s → r ≠ t → s ≠ t → r ≠ w → s ≠ w →
      ({r, s, t} : Finset ι) ∈ K → ({r, s, w} : Finset ι) ∈ K →
      (o r s t ≠ o r s w ↔ o s r t ≠ o s r w) :=
    fun r s t w hrs hrt hst hrw hsw ht hw ↦ by
      rw [(halt_o r s t hrs hst hrt ht).1, (halt_o r s w hrs hsw hrw hw).1]
      cases o r s t <;> cases o r s w <;> decide
  by_cases hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rcases hxy_ab with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]; simp only [o, and_self, ↓reduceIte]
      exact hcol_ne c d hcd (hx ▸ hxc).symm (hy ▸ hyc).symm (hx ▸ hxd).symm (hy ▸ hyd).symm
        (hx ▸ hy ▸ h1) (hx ▸ hy ▸ h2)
    · rw [hx, hy]; simp only [o, hab.symm, false_and, true_and, ↓reduceIte]
      have hne := hcol_ne c d hcd (hy ▸ hyc).symm (hx ▸ hxc).symm (hy ▸ hyd).symm (hx ▸ hxd).symm
        (triple_swap12 b a c ▸ hx ▸ hy ▸ h1) (triple_swap12 b a d ▸ hx ▸ hy ▸ h2)
      intro h; exact hne (by revert h; cases colVal c <;> cases colVal d <;> decide)
  · by_cases hxc_ab : (x = a ∧ c = b) ∨ (x = b ∧ c = a)
    · exact hcase_col x c y d hxc_ab hxy hyc hxd hcd.symm hyd.symm h1 h2
    · by_cases hxd_ab : (x = a ∧ d = b) ∨ (x = b ∧ d = a)
      · exact (hcase_col x d y c hxd_ab hxy hyd hxc hcd hyc.symm h2 h1).symm
      · by_cases hyc_ab : (y = a ∧ c = b) ∨ (y = b ∧ c = a)
        · rw [hswap x y c d hxy hxc hyc hxd hyd h1 h2]
          exact hcase_col y c x d hyc_ab hxy.symm hxc hyd hcd.symm hxd.symm
            (triple_swap12 x y c ▸ h1) (triple_swap12 x y d ▸ h2)
        · by_cases hyd_ab : (y = a ∧ d = b) ∨ (y = b ∧ d = a)
          · rw [hswap x y c d hxy hxc hyc hxd hyd h1 h2]
            exact (hcase_col y d x c hyd_ab hxy.symm hxd hyc hcd hxc.symm
              (triple_swap12 x y d ▸ h2) (triple_swap12 x y c ▸ h1)).symm
          · rw [ho_eq x y c hxy_ab hxc_ab hyc_ab, ho_eq x y d hxy_ab hxd_ab hyd_ab]
            have hqcd : q c ≠ q d := fun hq ↦ by
              rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hq with
                h | ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩
              · exact hcd h
              · exact (isNonCollidingShrink_iff_finset.mp hnc) x y hxy
                  (hc1 ▸ hxc) (hc1 ▸ hyc) (hd1 ▸ hxd) (hd1 ▸ hyd)
                  (hc1 ▸ triple_rot2 x y c ▸ h1) (hd1 ▸ triple_rot2 x y d ▸ h2)
              · exact (isNonCollidingShrink_iff_finset.mp hnc) x y hxy
                  (hd1 ▸ hxd) (hd1 ▸ hyd) (hc1 ▸ hxc) (hc1 ▸ hyc)
                  (hd1 ▸ triple_rot2 x y d ▸ h2) (hc1 ▸ triple_rot2 x y c ▸ h1)
            exact hcompat' (q x) (q y) (q c) (q d) (hqne x y hxy hxy_ab) (hqne x c hxc hxc_ab)
              (hqne y c hyc hyc_ab) (hqne x d hxd hxd_ab) (hqne y d hyd hyd_ab) hqcd
              (edgeShrink_triple_mem_iff.mpr ⟨x, y, c, rfl, rfl, rfl, h1⟩)
              (edgeShrink_triple_mem_iff.mpr ⟨x, y, d, rfl, rfl, rfl, h2⟩)

/-- Shrinking a combinatorial cable of a surface triangulation preserves combinatorial
orientability whenever the contracted complex is a surface triangulation. -/
theorem IsSurfaceTriangulation.edgeShrink_isCombinatoriallyOrientable_iff
    (hK : K.IsSurfaceTriangulation) {a b : ι} (hab : a ≠ b)
    (hc : K.IsCombinatorialCable a b) (hK' : (K.edgeShrink a b hab).IsSurfaceTriangulation) :
    (K.edgeShrink a b hab).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable := by
  obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
  have hnc := hK.isNonCollidingShrink_of_isCombinatorialCable hc
  have hnnf : ¬ K.InNonfacialTriangle a b :=
    fun h ↦ hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inl h⟩)
  exact ⟨orientable_of_edgeShrink_orientable hK hab hc hnc hK',
    edgeShrink_orientable_of_orientable hab hadj hnc hnnf⟩

/-- If shrinking an edge `{a, b}` of a closed surface triangulation yields a closed surface
triangulation, then `{a, b}` is a combinatorial cable. -/
theorem IsClosedSurfaceTriangulation.isCombinatorialCable_of_edgeShrink
    (hK : K.IsClosedSurfaceTriangulation) {a b : ι} (hab : a ≠ b)
    (hadj : K.oneSkeleton.Adj a b) (hK' : (K.edgeShrink a b hab).IsClosedSurfaceTriangulation) :
    K.IsCombinatorialCable a b := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  refine isCombinatorialCable_iff.mpr ⟨hadj, fun hrod ↦ ?_⟩
  have hcard5 : 5 ≤ Nat.card ι := by
    have := hK'.four_le_natCard; have := natCard_ne_add_one b; omega
  obtain ⟨c, hc⟩ :=
    inNonfacialTriangle_iff.mp ((hK.isCombinatorialRod_iff_inNonfacialTriangle hcard5).mp hrod)
  obtain ⟨_, hbc, hac, _, hbcA, hacA, hnm⟩ := isNonfacialTriangle_iff_not_mem.mp hc
  let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  let c' : {y : ι // y ≠ b} := ⟨c, hbc.symm⟩
  have hc'q : c' ≠ q₀ := fun h ↦ hac (congrArg Subtype.val h).symm
  let Na := {w : ι | (K.vertexLink c).oneSkeleton.Adj a w}
  let Nb := {w : ι | (K.vertexLink c).oneSkeleton.Adj b w}
  have hNa2 : Na.ncard = 2 := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
    (isInteriorVertex_iff.mp (hK.isInteriorVertex c))).2.2.2.2 a
    (mem_vertices_vertexLink_iff.mpr hacA.symm)
  have hNb2 : Nb.ncard = 2 := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
    (isInteriorVertex_iff.mp (hK.isInteriorVertex c))).2.2.2.2 b
    (mem_vertices_vertexLink_iff.mpr hbcA.symm)
  have himg : Subtype.val '' {z | ((K.edgeShrink a b hab).vertexLink c').oneSkeleton.Adj q₀ z} =
      Na ∪ Nb := by
    ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union,
      oneSkeleton_vertexLink_adj_iff, Na, Nb]; constructor
    · rintro ⟨z, ⟨hq0z, _, hc'z, hmem⟩, rfl⟩
      exact ((edgeShrink_triple_left_iff hc'q hq0z.symm).mp (triple_swap12 c' q₀ z ▸ hmem)).imp
        (fun ha ↦ ⟨fun h ↦ hq0z (Subtype.ext h), hac.symm, fun h ↦ hc'z (Subtype.ext h),
          triple_swap12 a c z.val ▸ ha⟩)
        (fun hb ↦ ⟨z.property.symm, hbc.symm, fun h ↦ hc'z (Subtype.ext h),
          triple_swap12 b c z.val ▸ hb⟩)
    · rintro (⟨haw, _, hcw, hKm⟩ | ⟨hbw, _, hcw, hKm⟩)
      · have hwb : w ≠ b := fun h ↦ by
          rw [h] at hKm; exact hnm (triple_rot2 a b c ▸ hKm)
        have hzq : (⟨w, hwb⟩ : {y : ι // y ≠ b}) ≠ q₀ := fun h ↦ haw (congrArg Subtype.val h).symm
        exact ⟨⟨w, hwb⟩, ⟨hzq.symm, hc'q, fun h ↦ hcw (congrArg Subtype.val h),
          triple_swap12 q₀ c' ⟨w, hwb⟩ ▸
            (edgeShrink_triple_left_iff hc'q hzq).mpr (Or.inl (triple_swap12 c a w ▸ hKm))⟩, rfl⟩
      · have hwa : w ≠ a := fun h ↦ by
          rw [h] at hKm; exact hnm (triple_swap13 a b c ▸ hKm)
        have hzq : (⟨w, hbw.symm⟩ : {y : ι // y ≠ b}) ≠ q₀ :=
          fun h ↦ hwa (congrArg Subtype.val h)
        exact ⟨⟨w, hbw.symm⟩, ⟨hzq.symm, hc'q, fun h ↦ hcw (congrArg Subtype.val h),
          triple_swap12 q₀ c' ⟨w, hbw.symm⟩ ▸
            (edgeShrink_triple_left_iff hc'q hzq).mpr (Or.inr (triple_swap12 c b w ▸ hKm))⟩, rfl⟩
  have hq0_deg : ({z | ((K.edgeShrink a b hab).vertexLink c').oneSkeleton.Adj q₀ z}).ncard = 2 :=
    (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
      (isInteriorVertex_iff.mp (hK'.isInteriorVertex c'))).2.2.2.2 q₀
      (mem_vertices_vertexLink_iff.mpr ((edgeShrink_adj_left_iff hc'q).mpr (Or.inl hacA)).symm)
  have hU2 : (Na ∪ Nb).ncard = 2 := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, hq0_deg]
  have hNa_eq : Na = Na ∪ Nb :=
    Set.eq_of_subset_of_ncard_le Set.subset_union_left (by rw [hU2, hNa2]) (Set.toFinite _)
  have hNb_eq : Nb = Na ∪ Nb :=
    Set.eq_of_subset_of_ncard_le Set.subset_union_right (by rw [hU2, hNb2]) (Set.toFinite _)
  obtain ⟨x, hxNa⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Na.ncard ≠ 0)
  have hxNb : x ∈ Nb := hNb_eq ▸ hNa_eq ▸ hxNa
  obtain ⟨hax, _, hcx, hKax⟩ := oneSkeleton_vertexLink_adj_iff.mp hxNa
  obtain ⟨hbx, _, _, _⟩ := oneSkeleton_vertexLink_adj_iff.mp hxNb
  have hx_nb : {w | (K.vertexLink c).oneSkeleton.Adj x w} = {a, b} :=
    (Set.eq_of_subset_of_ncard_le
      (fun w (hw : w ∈ ({a, b} : Set ι)) ↦ by
        rcases hw with hwa | hwb
        · rw [hwa]; exact SimpleGraph.Adj.symm (Set.mem_ofPred_eq.mp hxNa)
        · rw [Set.mem_singleton_iff.mp hwb]; exact SimpleGraph.Adj.symm (Set.mem_ofPred_eq.mp hxNb))
      (by rw [Set.ncard_pair hab, (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
        (isInteriorVertex_iff.mp (hK.isInteriorVertex c))).2.2.2.2 x
        (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hxNa)])
      (Set.toFinite _)).symm
  let x' : {y : ι // y ≠ b} := ⟨x, hbx.symm⟩
  have hx'q : x' ≠ q₀ := fun h ↦ hax (congrArg Subtype.val h).symm
  have hx'_nb : {z | ((K.edgeShrink a b hab).vertexLink c').oneSkeleton.Adj x' z} = {q₀} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, oneSkeleton_vertexLink_adj_iff]
    constructor
    · rintro ⟨hxz, _, hcz, hmem⟩; by_contra hzq
      exact ((hx_nb ▸ oneSkeleton_vertexLink_adj_iff.mpr ⟨fun h ↦ hxz (Subtype.ext h), hcx,
        fun h ↦ hcz (Subtype.ext h), (edgeShrink_triple_ne_iff hc'q hx'q hzq).mp hmem⟩ :
        z.val ∈ ({a, b} : Set ι))).elim
        (fun h ↦ hzq (Subtype.ext h)) (fun h ↦ z.property (Set.mem_singleton_iff.mp h))
    · rintro rfl
      exact ⟨hx'q, fun h ↦ hcx (congrArg Subtype.val h), hc'q,
        triple_rot q₀ c' x' ▸
          (edgeShrink_triple_left_iff hc'q hx'q).mpr (Or.inl (triple_swap12 c a x ▸ hKax))⟩
  have hx'_deg := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
    (isInteriorVertex_iff.mp (hK'.isInteriorVertex c'))).2.2.2.2 x'
    (mem_vertices_vertexLink_iff.mpr ((edgeShrink_adj_ne_iff hc'q hx'q).mpr
      (mem_vertices_vertexLink_iff.mp
        (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hxNa))))
  rw [hx'_nb, Set.ncard_singleton] at hx'_deg; omega

/-- Fundamental shrinkability characterization for closed surface triangulations: an edge `{a, b}`
is shrinkable iff it is a combinatorial cable. -/
theorem IsClosedSurfaceTriangulation.isShrinkableClosed_iff_isCombinatorialCable
    (hK : K.IsClosedSurfaceTriangulation) {a b : ι} :
    K.IsShrinkableClosed a b ↔ K.IsCombinatorialCable a b := by
  classical
  rw [isShrinkableClosed_iff]; constructor
  · rintro ⟨hab, hadj, hK', -, -⟩; exact hK.isCombinatorialCable_of_edgeShrink hab hadj hK'
  · intro hc; obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
    have hK' := hK.edgeShrink_of_isCombinatorialCable hadj.ne hc
    have hnc := hK.isSurfaceTriangulation.isNonCollidingShrink_of_isCombinatorialCable hc
    exact ⟨hadj.ne, hadj, hK',
      (edgeShrink_eulerChar_eq_iff hK.isSurfaceTriangulation hadj.ne hadj hnc
        hK'.isSurfaceTriangulation).mpr
        (fun h ↦ hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inl h⟩)),
      hK.isSurfaceTriangulation.edgeShrink_isCombinatoriallyOrientable_iff hadj.ne hc
        hK'.isSurfaceTriangulation⟩

/-- Fundamental shrinkability characterization for once-punctured surface triangulations: an edge
`{a, b}` is shrinkable (non-colliding on $2$-simplices, preserving the once-punctured surface
type, Euler characteristic, and orientability) iff it is a combinatorial cable. -/
theorem IsOncePuncturedSurfaceTriangulation.isShrinkable_iff_isCombinatorialCable
    (hK : K.IsOncePuncturedSurfaceTriangulation) {a b : ι} :
    K.IsShrinkableOncePunctured a b ↔ K.IsCombinatorialCable a b := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  rw [isShrinkableOncePunctured_iff, isCombinatorialCable_iff]; constructor
  · rintro ⟨hab, hadj, hnc, hK', hχ, -⟩
    refine ⟨hadj, fun hrod ↦ ?_⟩
    have hnnf := (edgeShrink_eulerChar_eq_iff hK.isSurfaceTriangulation hab hadj hnc
      hK'.isSurfaceTriangulation).mp hχ
    have hfac : ∀ z : ι, K.oneSkeleton.Adj a z → K.oneSkeleton.Adj b z →
        ({a, b, z} : Finset ι) ∈ K := fun z haz hbz ↦ by
      by_contra hnm; exact hnnf (inNonfacialTriangle_iff.mpr
        ⟨z, isNonfacialTriangle_iff_not_mem.mpr ⟨hab, hbz.ne, haz.ne, hadj, hbz, haz, hnm⟩⟩)
    let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩; let K' := K.edgeShrink a b hab
    have hno_both : ∀ c : ι, ¬ (K.IsBoundaryEdge a c ∧ K.IsBoundaryEdge b c) :=
      fun c ⟨hac, hbc⟩ ↦ by
        have hacA := (isBoundaryEdge_iff.mp hac).1; have hbcA := (isBoundaryEdge_iff.mp hbc).1
        have hmem := hfac c hacA hbcA
        have hc'q : (⟨c, hbcA.ne.symm⟩ : {y : ι // y ≠ b}) ≠ q₀ :=
          fun h ↦ hacA.ne (congrArg Subtype.val h).symm
        have hc' := (edgeShrink_adj_left_iff hc'q).mpr (Or.inl hacA)
        obtain ⟨σ, hσK', hsub, hσc⟩ :=
          hK'.isSurfaceTriangulation.isPure_two.exists_coface (oneSkeleton_adj.mp hc').2
        obtain ⟨z', hz'q, hz'c, hσeq⟩ := exists_third_of_card_three hc'.ne hsub hσc
        rcases (edgeShrink_triple_left_iff hc'q hz'q).mp (hσeq ▸ hσK') with ha | hb
        · rcases hK.isSurfaceTriangulation.exists_facial_neighbors hacA with
            ⟨_, _, _, _, _, hu⟩ | ⟨h', _⟩
          · exact z'.property ((hu z'.val (fun h ↦ hz'q (Subtype.ext h)) (fun h ↦ hz'c
              (Subtype.ext h))
              ha).trans (hu b hab.symm hbcA.ne (triple_swap23 a b c ▸ hmem)).symm)
          · exact h' hac
        · rcases hK.isSurfaceTriangulation.exists_facial_neighbors hbcA with
            ⟨_, _, _, _, _, hu⟩ | ⟨h', _⟩
          · exact (fun h ↦ hz'q (Subtype.ext h)) ((hu z'.val z'.property (fun h ↦ hz'c
              (Subtype.ext h))
              hb).trans (hu a hab hacA.ne (triple_rot a b c ▸ hmem)).symm)
          · exact h' hbc
    rcases (hK.isCombinatorialRod_iff.mp hrod).2 with hnf | hch | ⟨hbe, h3⟩
    · exact hnnf hnf
    · obtain ⟨-, ha_bv, hb_bv, hnbe⟩ := isBoundaryChord_iff.mp hch
      have hdeg_bdry : ∀ p, K.IsBoundaryVertex p → {z | K.IsBoundaryEdge p z}.ncard = 2 :=
        fun p hp ↦ by
          have h2 := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
            hK.pseudomanifoldBoundary_isLinkCycle).2.2.2.2 p
            (hK.isSurfaceTriangulation.mem_vertices_boundary_iff.mpr hp)
          rwa [show {z | K.IsBoundaryEdge p z} =
              {z | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj p z} from
            Set.ext fun _ ↦ hK.isSurfaceTriangulation.boundary_oneSkeleton_adj_iff.symm]
      let Ba := {z : ι | K.IsBoundaryEdge a z}; let Bb := {z : ι | K.IsBoundaryEdge b z}
      have h4 : (Ba ∪ Bb).ncard = 4 := by
        rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun z h1 h2 ↦ hno_both z ⟨h1, h2⟩)
          (Set.toFinite _) (Set.toFinite _), hdeg_bdry a ha_bv, hdeg_bdry b hb_bv]
      have hsub : Ba ∪ Bb ⊆
          Subtype.val '' {z | (K'.pseudomanifoldBoundary 2).oneSkeleton.Adj q₀ z} := fun z hz ↦ by
        have hza : z ≠ a := hz.elim (fun h ↦ (isBoundaryEdge_iff.mp h).1.ne.symm)
          (fun h h' ↦ hnbe (isBoundaryEdge_comm.mp (h' ▸ h)))
        have hzb : z ≠ b := hz.elim (fun h h' ↦ hnbe (h' ▸ h))
          (fun h ↦ (isBoundaryEdge_iff.mp h).1.ne.symm)
        have hzq : (⟨z, hzb⟩ : {y : ι // y ≠ b}) ≠ q₀ := fun h ↦ hza (congrArg Subtype.val h)
        have hq0z := (edgeShrink_adj_left_iff hzq).mpr
          (hz.imp (fun h ↦ (isBoundaryEdge_iff.mp h).1) (fun h ↦ (isBoundaryEdge_iff.mp h).1))
        exact ⟨⟨z, hzb⟩, hK'.isSurfaceTriangulation.boundary_oneSkeleton_adj_iff.mpr
          ((hK'.isSurfaceTriangulation.isBoundaryEdge_iff_link_deg_one hq0z).mpr
            ((edgeShrink_deg_val hK.isSurfaceTriangulation hab hadj hnc hnnf hno_both hq0z).2.mpr
              (Or.inr (Or.inl ⟨rfl, hz⟩)))), rfl⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [h4, Set.ncard_image_of_injective _ Subtype.val_injective] at hle
      obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero
        (by omega : ({z | (K'.pseudomanifoldBoundary 2).oneSkeleton.Adj q₀ z}).ncard ≠ 0)
      have h2 := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
        hK'.pseudomanifoldBoundary_isLinkCycle).2.2.2.2 q₀
        (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hz.symm)
      dsimp only [K', q₀] at hle h2; omega
    · have hcyc := hK.pseudomanifoldBoundary_isLinkCycle
      have hab_bdry := hK.isSurfaceTriangulation.boundary_oneSkeleton_adj_iff.mpr hbe
      have ha_bdry := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hab_bdry.symm
      have hb_bdry := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hab_bdry
      have hsub_a : ({w | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj a w} \ {b}).ncard = 1 := by
        have := Set.ncard_insert_of_notMem (a := b) (by simp)
          (Set.toFinite ({w | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj a w} \ {b}))
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hab_bdry,
          (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc).2.2.2.2 a ha_bdry] at this; omega
      obtain ⟨c, hca_bdry, hcb⟩ := Set.nonempty_of_ncard_ne_zero
        (by omega : ({w | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj a w} \ {b}).ncard ≠ 0)
      have hcb' : c ≠ b := fun h ↦ hcb (Set.mem_singleton_iff.mpr h)
      have hverts : (K.pseudomanifoldBoundary 2).vertices = {a, b, c} := by
        have hcard3 : (K.pseudomanifoldBoundary 2).vertices.ncard = 3 := by
          rw [show (K.pseudomanifoldBoundary 2).vertices = {v : ι | K.IsBoundaryVertex v} from
            Set.ext fun _ ↦ hK.isSurfaceTriangulation.mem_vertices_boundary_iff]
          exact isBoundaryThreeCycle_iff.mp h3
        exact (Set.eq_of_subset_of_ncard_le
          (fun x (hx : x ∈ ({a, b, c} : Set ι)) ↦ hx.elim (· ▸ ha_bdry) fun h ↦
            h.elim (· ▸ hb_bdry) fun h' ↦ Set.mem_singleton_iff.mp h' ▸
              PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hca_bdry)
          (by rw [show ({a, b, c} : Set ι) = ↑({a, b, c} : Finset ι) by simp, Set.ncard_coe_finset,
            card_triple hab (Set.mem_ofPred_eq.mp hca_bdry).ne hcb'.symm, hcard3])
          (Set.toFinite _)).symm
      have hsub_b : ({w | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj b w} \ {a}).ncard = 1 := by
        have := Set.ncard_insert_of_notMem (a := a) (by simp)
          (Set.toFinite ({w | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj b w} \ {a}))
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hab_bdry.symm,
          (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc).2.2.2.2 b hb_bdry] at this; omega
      obtain ⟨d, hbd_bdry, hda⟩ := Set.nonempty_of_ncard_ne_zero
        (by omega : ({w | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj b w} \ {a}).ncard ≠ 0)
      have hdc : d = c := by
        rcases (hverts ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hbd_bdry :
          d ∈ ({a, b, c} : Set ι)) with rfl | hdb | h'
        · exact (hda (Set.mem_singleton_iff.mpr rfl)).elim
        · exact ((K.pseudomanifoldBoundary 2).oneSkeleton.loopless.irrefl b (hdb ▸ hbd_bdry)).elim
        · exact Set.mem_singleton_iff.mp h'
      exact hno_both c ⟨hK.isSurfaceTriangulation.boundary_oneSkeleton_adj_iff.mp hca_bdry,
        hK.isSurfaceTriangulation.boundary_oneSkeleton_adj_iff.mp (hdc ▸ hbd_bdry)⟩
  · intro ⟨hadj, hnrod⟩
    have hc : K.IsCombinatorialCable a b := isCombinatorialCable_iff.mpr ⟨hadj, hnrod⟩
    have hK' := hK.edgeShrink_of_isCombinatorialCable hadj.ne hc
    have hnc := hK.isSurfaceTriangulation.isNonCollidingShrink_of_isCombinatorialCable hc
    exact ⟨hadj.ne, hadj, hnc, hK',
      (edgeShrink_eulerChar_eq_iff hK.isSurfaceTriangulation hadj.ne hadj hnc
        hK'.isSurfaceTriangulation).mpr
        (fun h ↦ hnrod (AbstractSimplicialComplex.isCombinatorialRod_iff.mpr ⟨hadj, Or.inl h⟩)),
      hK.isSurfaceTriangulation.edgeShrink_isCombinatoriallyOrientable_iff hadj.ne hc
        hK'.isSurfaceTriangulation⟩

end Shrinkability

end AbstractSimplicialComplex
