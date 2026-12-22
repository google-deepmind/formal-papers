module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.CircuitReduction

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Planar $\mathcal{R}_2$-Connectivity (`IsMConnected`) and Laman-Basis Helpers

This module develops the foundations of spanning $M$-connected graphs in the planar rigidity
matroid (`SimpleGraph.IsMConnected`), together with the Laman-basis and rank-gluing helpers
needed for Jackson–Jordán's ear decomposition and lobe-reduction theorems:

1. **Characterization & Basic Properties**: `isMConnected_iff_rk_add_ge`, `four_le_card`,
   `three_le_degree`, `rigidityRank_eq`, `isRedundantlyRigidGraph`, `isVertexConnected_two`,
   and equivalence with $3$-connected redundant rigidity.
2. **Matroid-Rank & Laman-Basis Helpers**: basis extension for `IsLamanSparse` edge sets,
   vertex-degree rank increments, Laman gluing across edges and triangles, the edge-glue
   rank dichotomy, and the $1$-extension Laman swap lemma.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition and Basic Properties of `IsMConnected` -/

section MConnDefs

variable {V : Type*} [Fintype V]

/-- A finite graph `G` on `V` is *spanning $M$-connected* (`IsMConnected`) if it is
$\mathcal{R}_2$-connected (`G.IsRigidityConnected 2`) and has no isolated vertices. -/
def IsMConnected (G : SimpleGraph V) : Prop :=
  G.IsRigidityConnected 2 ∧ ∀ v : V, ∃ u : V, G.Adj v u

/-- Expansion lemma for `SimpleGraph.IsMConnected`. -/
@[simp] theorem isMConnected_iff {G : SimpleGraph V} :
    G.IsMConnected ↔ G.IsRigidityConnected 2 ∧ ∀ v : V, ∃ u : V, G.Adj v u :=
  Iff.rfl

/-- Graph isomorphisms preserve `IsMConnected`. -/
theorem Iso.isMConnected_iff {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) : G.IsMConnected ↔ H.IsMConnected := by
  refine ⟨fun ⟨hR, hno⟩ ↦ ⟨(σ.isRigidityConnected_iff 2).mp hR, fun w ↦ ?_⟩,
    fun ⟨hR, hno⟩ ↦ ⟨(σ.isRigidityConnected_iff 2).mpr hR, fun v ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := hno (σ.symm w)
    exact ⟨σ u, by simpa using (σ.map_rel_iff).mpr hu⟩
  · obtain ⟨w, hw⟩ := hno (σ v)
    exact ⟨σ.symm w, (σ.map_rel_iff).mp (by simpa using hw)⟩

/-- In a graph without isolated vertices, `edgeVertices G.edgeFinset = Finset.univ`. -/
theorem edgeVertices_edgeFinset_eq_univ [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ∀ v : V, ∃ u : V, G.Adj v u) :
    edgeVertices G.edgeFinset = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨u, huv⟩ := hno v
  exact mem_edgeVertices.mpr ⟨s(v, u), mem_edgeFinset.mpr huv, by simp⟩

/-- Every `IsMConnected` graph has at least $4$ vertices. -/
theorem IsMConnected.four_le_card {G : SimpleGraph V} (h : G.IsMConnected) :
    4 ≤ Fintype.card V := by
  classical
  have hsp := isRigidOn_edgeVertices_of_isRigidityConnected h.1
  rw [edgeVertices_edgeFinset_eq_univ h.2, Finset.card_univ] at hsp
  exact hsp.1

/-- Every `IsMConnected` graph is generically $2$-rigid on `Finset.univ`. -/
theorem IsMConnected.isRigidOn_univ {G : SimpleGraph V} (h : G.IsMConnected) :
    G.IsRigidOn Finset.univ := by
  classical
  have hsp := isRigidOn_edgeVertices_of_isRigidityConnected h.1
  rw [edgeVertices_edgeFinset_eq_univ h.2] at hsp
  exact hsp.2

/-- Every `IsMConnected` graph has planar rigidity rank `2 * |V| - 3`. -/
theorem IsMConnected.rigidityRank_eq {G : SimpleGraph V} (h : G.IsMConnected) :
    G.rigidityRank 2 = 2 * Fintype.card V - 3 := by
  classical
  have hrig := h.isRigidOn_univ
  have hrank := hrig.2
  rw [Finset.card_univ] at hrank
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [← hiso.rigidityRank_eq 2]
  exact hrank

/-- Every `IsMConnected` graph is redundantly $2$-rigid. -/
theorem IsMConnected.isRedundantlyRigidGraph {G : SimpleGraph V} (h : G.IsMConnected) :
    G.IsRedundantlyRigidGraph 2 := by
  have h4 := h.four_le_card
  have hrk := h.rigidityRank_eq
  refine IsRedundantlyRigidGraph.of_isRigidityConnected (by omega) ?_ h.1
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [hch]
  omega

/-- Every `IsMConnected` graph has minimum degree at least $3$. -/
theorem IsMConnected.three_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsMConnected) (v : V) : 3 ≤ G.degree v := by
  classical
  have h4 := h.four_le_card
  have hred := h.isRedundantlyRigidGraph
  by_contra hlt
  have hdeg2 : G.degree v ≤ 2 := by omega
  obtain ⟨u, huv⟩ := h.2 v
  let G' := G.deleteEdges {s(v, u)}
  have hG'rk : G'.rigidityRank 2 = 2 * Fintype.card V - 3 := by
    have h1 := (isRedundantlyRigidGraph_two_iff.mp hred).2.2 s(v, u) (G.mem_edgeSet.mpr huv)
    change (G.deleteEdges {s(v, u)}).rigidityRank 2 = 2 * Fintype.card V - 3
    omega
  obtain ⟨B, hB⟩ := (G'.rigidityMatroid 2).exists_isBasis' G'.edgeSet
  have hB_fin : B.Finite := Set.toFinite B
  let Bf : Finset (Sym2 V) := hB_fin.toFinset
  have hB_eq : (Bf : Set (Sym2 V)) = B := Set.Finite.coe_toFinset hB_fin
  have hBf_sub : (Bf : Set (Sym2 V)) ⊆ G'.edgeSet := hB_eq.symm ▸ hB.subset
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet B
  have hH_le : H ≤ G' := fromEdgeSet_le_of_subset hB.subset
  have hH_es : H.edgeSet = B := by
    change (SimpleGraph.fromEdgeSet B).edgeSet = B
    rw [← hB_eq]
    exact edgeFinset_fromEdgeSet_eq_of_subset (G := G') (F := Bf) hBf_sub
  have hH_sp : H.IsLamanSparse := by
    have hind : H.IsRigidityIndep 2 := by
      rw [isRigidityIndep_def, ← rigidityMatroid_restrict_of_le hH_le 2,
        Matroid.restrict_indep_iff, hH_es]
      exact ⟨hB.indep, Set.Subset.rfl⟩
    exact (isRigidityIndep_two_iff_isLamanSparse H).mp hind
  have hBcard : Bf.card = 2 * Fintype.card V - 3 := by
    have h1 : (G'.rigidityMatroid 2).rk G'.edgeSet = Bf.card := by
      rw [hB.rk_eq_ncard, ← hB_eq, Set.ncard_coe_finset]
    rw [← G'.rigidityMatroid_ground 2, Matroid.rk_ground, ← rigidityRank_def] at h1
    omega
  have hH_ef : H.edgeFinset = Bf := by
    ext e; simp [mem_edgeFinset, hH_es, ← hB_eq]
  let S : Finset V := ({v} : Finset V)ᶜ
  have hS_card : S.card = Fintype.card V - 1 := by simp [S, Finset.card_compl]
  have hS_le : (H.edgeFinsetOn S).card ≤ 2 * S.card - 3 :=
    (isLamanSparse_iff_edgeFinsetOn H).mp hH_sp S (by omega)
  have hsub_Bf : H.edgeFinsetOn S ⊆ Bf := fun e he ↦ by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : H.Adj a b := (edgeFinsetOn_mk_mem.mp he).1
      have heH : s(a, b) ∈ H.edgeSet := H.mem_edgeSet.mpr hab
      rw [hH_es, ← hB_eq] at heH
      exact Finset.mem_coe.mp heH
  have hinc_le : (Bf \ H.edgeFinsetOn S).card ≤ 1 := by
    have hsub_inc : Bf \ H.edgeFinsetOn S ⊆
        (G'.neighborFinset v).image (fun w ↦ s(v, w)) := by
      intro e he
      obtain ⟨heBf, henotS⟩ := Finset.mem_sdiff.mp he
      have heH : e ∈ H.edgeFinset := hH_ef.symm ▸ heBf
      induction e using Sym2.inductionOn with
      | _ a b =>
        have habH : H.Adj a b := mem_edgeFinset.mp heH
        have habG' : G'.Adj a b := hH_le habH
        by_cases hav : a = v
        · subst hav
          exact Finset.mem_image.mpr ⟨b, (G'.mem_neighborFinset a b).mpr habG', rfl⟩
        · by_cases hbv : b = v
          · subst hbv
            exact Finset.mem_image.mpr
              ⟨a, (G'.mem_neighborFinset b a).mpr habG'.symm, Sym2.eq_swap⟩
          · exfalso
            exact henotS (edgeFinsetOn_mk_mem.mpr
              ⟨habH, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hav),
                Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hbv)⟩)
    have hcard_nb : (G'.neighborFinset v).card ≤ 1 := by
      have hsub_nb : G'.neighborFinset v ⊆ (G.neighborFinset v).erase u := by
        intro w hw
        have hvw : G'.Adj v w := (G'.mem_neighborFinset v w).mp hw
        have hvwG : G.Adj v w := G.deleteEdges_le _ hvw
        have hne : w ≠ u := by
          intro hwu; subst hwu
          have : s(v, w) ∈ G'.edgeSet := G'.mem_edgeSet.mpr hvw
          rw [edgeSet_deleteEdges] at this
          exact this.2 (Set.mem_singleton _)
        exact Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset v w).mpr hvwG⟩
      have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv
      have her := Finset.card_erase_of_mem hu_mem
      have hle1 := Finset.card_le_card hsub_nb
      have hGdeg : (G.neighborFinset v).card ≤ 2 := by
        rw [G.card_neighborFinset_eq_degree]; convert hdeg2
      omega
    exact (Finset.card_le_card hsub_inc).trans (Finset.card_image_le.trans hcard_nb)
  have h1 := Finset.card_sdiff_add_card_eq_card hsub_Bf
  omega

omit [Fintype V] in
private lemma fromEdgeSet_edgeSet_and_isLamanSparse_of_indep [Finite V] {G : SimpleGraph V}
    {I : Set (Sym2 V)} (hI : (G.rigidityMatroid 2).Indep I) :
    (SimpleGraph.fromEdgeSet I).edgeSet = I ∧ (SimpleGraph.fromEdgeSet I).IsLamanSparse := by
  classical
  cases nonempty_fintype V
  have hIf : I.Finite := Set.toFinite I
  have hIG : I ⊆ G.edgeSet := by
    simpa [G.rigidityMatroid_ground 2] using hI.subset_ground
  have hH_le : SimpleGraph.fromEdgeSet I ≤ G := fromEdgeSet_le_of_subset hIG
  have hH_es : (SimpleGraph.fromEdgeSet I).edgeSet = I := by
    have h1 := edgeFinset_fromEdgeSet_eq_of_subset (G := G) (F := hIf.toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact hIG)
    simpa [Set.Finite.coe_toFinset] using h1
  refine ⟨hH_es, (isRigidityIndep_two_iff_isLamanSparse _).mp ?_⟩
  rw [isRigidityIndep_def, ← rigidityMatroid_restrict_of_le hH_le 2,
    Matroid.restrict_indep_iff, hH_es]
  exact ⟨hI, Set.Subset.rfl⟩

/-- Every `IsMConnected` graph is $2$-vertex-connected. -/
theorem IsMConnected.isVertexConnected_two {G : SimpleGraph V} (h : G.IsMConnected) :
    G.IsVertexConnected 2 := by
  classical
  have h4 := h.four_le_card
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 2 < Fintype.card V),
    fun K hK ↦ ?_⟩
  have hKf : K.Finite := Set.toFinite K
  have hKcard : hKf.toFinset.card ≤ 1 := by
    have h1 : (hKf.toFinset.card : ENat) < 2 := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    have h2 : hKf.toFinset.card < 2 := by exact_mod_cast h1
    omega
  let G' := G.induce Kᶜ
  by_contra hnotconn
  have hG'not : ¬ G'.Preconnected := hnotconn
  rw [SimpleGraph.Preconnected] at hG'not
  push Not at hG'not
  obtain ⟨u, w, hnoreach⟩ := hG'not
  let C₁ : Finset V := Finset.univ.filter fun x ↦ ∃ hx : x ∈ Kᶜ, G'.Reachable u ⟨x, hx⟩
  let A : Finset V := C₁ ∪ hKf.toFinset
  let B : Finset V := Finset.univ \ C₁
  have huC₁ : u.val ∈ C₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property, SimpleGraph.Reachable.refl u⟩
  have hwC₁ : w.val ∉ C₁ := fun hw ↦ by
    obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hw; exact hnoreach hr
  have hAB_union : A ∪ B = Finset.univ := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  have hAB_inter : A ∩ B = hKf.toFinset := by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1 | h2, h3⟩
      · exact (h3 h1).elim
      · exact h2
    · intro hK'
      refine ⟨Or.inr hK', fun hC ↦ ?_⟩
      obtain ⟨_, hx, _⟩ := Finset.mem_filter.mp hC
      exact hx (hKf.mem_toFinset.mp hK')
  have hno_cross : ∀ x ∈ C₁, ∀ y ∈ B \ hKf.toFinset, ¬ G.Adj x y := by
    intro x hx y hy hadj
    obtain ⟨_, hx', hrx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyB, hyK⟩ := Finset.mem_sdiff.mp hy
    have hy' : y ∈ Kᶜ := fun h' ↦ hyK (hKf.mem_toFinset.mpr h')
    have hreach : G'.Reachable u ⟨y, hy'⟩ :=
      hrx.trans (SimpleGraph.Adj.reachable (by change G.Adj x y; exact hadj))
    exact (Finset.mem_sdiff.mp hyB).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy', hreach⟩)
  let EA : Set (Sym2 V) := (G.edgeFinsetOn A : Set (Sym2 V))
  let EB : Set (Sym2 V) := (G.edgeFinsetOn B : Set (Sym2 V))
  have hEA_sub : EA ⊆ G.edgeSet := fun e he ↦
    mem_edgeFinset.mp (G.edgeFinsetOn_subset_edgeFinset A (Finset.mem_coe.mp he))
  have hEB_sub : EB ⊆ G.edgeSet := fun e he ↦
    mem_edgeFinset.mp (G.edgeFinsetOn_subset_edgeFinset B (Finset.mem_coe.mp he))
  have hE_union : EA ∪ EB = G.edgeSet := by
    refine Set.Subset.antisymm (Set.union_subset hEA_sub hEB_sub) fun e he ↦ ?_
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeSet.mp he
      by_cases hxC : x ∈ C₁
      · by_cases hyC : y ∈ C₁
        · exact Or.inl (Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
            ⟨hxy, Finset.mem_union_left _ hxC, Finset.mem_union_left _ hyC⟩))
        · by_cases hyK : y ∈ hKf.toFinset
          · exact Or.inl (Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
              ⟨hxy, Finset.mem_union_left _ hxC, Finset.mem_union_right _ hyK⟩))
          · exact (hno_cross x hxC y (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩, hyK⟩) hxy).elim
      · by_cases hyC : y ∈ C₁
        · by_cases hxK : x ∈ hKf.toFinset
          · exact Or.inl (Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
              ⟨hxy, Finset.mem_union_right _ hxK, Finset.mem_union_left _ hyC⟩))
          · exact (hno_cross y hyC x (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxC⟩, hxK⟩) hxy.symm).elim
        · exact Or.inr (Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
            ⟨hxy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxC⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩⟩))
  have hE_disj : Disjoint EA EB := by
    rw [Set.disjoint_iff]
    rintro e ⟨heA, heB⟩
    have hmem : e ∈ G.edgeFinsetOn A ∩ G.edgeFinsetOn B :=
      Finset.mem_inter.mpr ⟨Finset.mem_coe.mp heA, Finset.mem_coe.mp heB⟩
    rw [← G.edgeFinsetOn_inter A B, hAB_inter] at hmem
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hx, hy⟩ := edgeFinsetOn_mk_mem.mp hmem
      have h2 := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy.ne⟩
      omega
  have hEA_ne : EA.Nonempty := by
    obtain ⟨v', hv'⟩ := h.2 u.val
    refine ⟨s(u.val, v'), ?_⟩
    have hv'A : v' ∈ A := by
      by_cases hv'C : v' ∈ C₁
      · exact Finset.mem_union_left _ hv'C
      · by_cases hv'K : v' ∈ hKf.toFinset
        · exact Finset.mem_union_right _ hv'K
        · exact (hno_cross u.val huC₁ v' (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv'C⟩, hv'K⟩) hv').elim
    exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨hv', Finset.mem_union_left _ huC₁, hv'A⟩)
  have hEB_ne : EB.Nonempty := by
    obtain ⟨v', hv'⟩ := h.2 w.val
    refine ⟨s(w.val, v'), ?_⟩
    have hwB : w.val ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC₁⟩
    have hwK : w.val ∉ hKf.toFinset := fun h' ↦ w.property (hKf.mem_toFinset.mp h')
    have hv'B : v' ∈ B := by
      by_contra hv'B'
      have hv'C : v' ∈ C₁ := by simpa [B] using hv'B'
      exact hno_cross v' hv'C w.val (Finset.mem_sdiff.mpr ⟨hwB, hwK⟩) hv'.symm
    exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨hv', hwB, hv'B⟩)
  have hcompl : (G.rigidityMatroid 2).E \ EA = EB := by
    rw [G.rigidityMatroid_ground 2, ← hE_union]
    exact Set.union_sdiff_cancel_left (Set.disjoint_iff.mp hE_disj)
  have hpos := (Matroid.connected_iff_forall_tutteConn_pos.mp h.1.2)
    (by rwa [G.rigidityMatroid_ground 2]) hEA_ne (hcompl ▸ hEB_ne)
  have hadd := (G.rigidityMatroid 2).tutteConn_add_rank EA
  rw [hcompl, ← rigidityRank_def, h.rigidityRank_eq] at hadd
  have hA2 : 2 ≤ A.card := by
    obtain ⟨e, he⟩ := hEA_ne
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hx, hy⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp he)
      exact Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy.ne⟩
  have hB2 : 2 ≤ B.card := by
    obtain ⟨e, he⟩ := hEB_ne
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hx, hy⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp he)
      exact Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy.ne⟩
  have hrk_on : ∀ S : Finset V, 2 ≤ S.card →
      (G.rigidityMatroid 2).rk (G.edgeFinsetOn S : Set (Sym2 V)) ≤ 2 * S.card - 3 := by
    intro S hS2
    obtain ⟨I, hI⟩ := (G.rigidityMatroid 2).exists_isBasis' (G.edgeFinsetOn S : Set (Sym2 V))
    have hIf : I.Finite := Set.toFinite I
    let H := SimpleGraph.fromEdgeSet I
    obtain ⟨hH_es, hH_sp⟩ := fromEdgeSet_edgeSet_and_isLamanSparse_of_indep hI.indep
    have hsub : hIf.toFinset ⊆ H.edgeFinsetOn S := by
      intro e he
      have heI : e ∈ I := hIf.mem_toFinset.mp he
      have heS : e ∈ G.edgeFinsetOn S := Finset.mem_coe.mp (hI.subset heI)
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨_, hx, hy⟩ := edgeFinsetOn_mk_mem.mp heS
        exact edgeFinsetOn_mk_mem.mpr ⟨H.mem_edgeSet.mp (hH_es.symm ▸ heI), hx, hy⟩
    have hcard :
        (G.rigidityMatroid 2).rk (G.edgeFinsetOn S : Set (Sym2 V)) = hIf.toFinset.card := by
      rw [hI.rk_eq_ncard, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hcard]
    exact (Finset.card_le_card hsub).trans ((isLamanSparse_iff_edgeFinsetOn H).mp hH_sp S hS2)
  have hrkA : (G.rigidityMatroid 2).rk EA ≤ 2 * A.card - 3 := hrk_on A hA2
  have hrkB : (G.rigidityMatroid 2).rk EB ≤ 2 * B.card - 3 := hrk_on B hB2
  have hcu := Finset.card_union_add_card_inter A B
  rw [hAB_union, hAB_inter, Finset.card_univ] at hcu
  omega

/-- Every planar circuit is `IsMConnected`. -/
theorem IsPlanarCircuit.isMConnected {G : SimpleGraph V}
    (h : G.IsPlanarCircuit) : G.IsMConnected := by
  classical
  refine ⟨h.isRigidityConnected, fun v ↦ ?_⟩
  have h3 := h.three_le_degree v
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (G.mem_neighborFinset v u).mp hu⟩

/-- Every $3$-vertex-connected, redundantly $2$-rigid finite graph is `IsMConnected`. -/
theorem isMConnected_of_isVertexConnected_three_of_isRedundantlyRigidGraph {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hred : G.IsRedundantlyRigidGraph 2) :
    G.IsMConnected := by
  classical
  refine ⟨isRigidityConnected_of_isVertexConnected_of_isRedundantlyRigidGraph h3 hred, fun v ↦ ?_⟩
  have h4 : 4 ≤ Fintype.card V := by
    have hcard := (SimpleGraph.isVertexConnected_iff.mp h3).1
    rw [ENat.card_eq_coe_fintype_card] at hcard; exact_mod_cast hcard
  have hconn : G.Preconnected := by
    have h0 := (SimpleGraph.isVertexConnected_iff.mp h3).2 (by simp : (∅ : Set V).encard < 3)
    intro x y
    obtain ⟨w⟩ := h0 ⟨x, Set.notMem_empty x⟩ ⟨y, Set.notMem_empty y⟩
    exact ⟨w.map (Embedding.induce _).toHom⟩
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨w⟩ := hconn v u
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ b _ hvb _ => exact ⟨b, hvb⟩

end MConnDefs

/-! ### 2. Matroid-Rank and Laman-Basis Helpers -/

section LamanRankHelpers

variable {V : Type*}

/-- For any graph `G` on at least `2` vertices, `G.rigidityRank 2 ≤ 2 * |V| - 3`. -/
theorem rigidityRank_two_le [Fintype V] (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) :
    G.rigidityRank 2 ≤ 2 * Fintype.card V - 3 := by
  classical
  obtain ⟨I, hI⟩ := (G.rigidityMatroid 2).exists_isBasis' G.edgeSet
  let H := SimpleGraph.fromEdgeSet I
  obtain ⟨hH_es, hH_sp⟩ := fromEdgeSet_edgeSet_and_isLamanSparse_of_indep hI.indep
  have hcard : G.rigidityRank 2 = H.edgeFinset.card := by
    rw [rigidityRank_def, ← Matroid.rk_ground, G.rigidityMatroid_ground 2, hI.rk_eq_ncard]
    have h2' : I = (H.edgeFinset : Set (Sym2 V)) := by
      ext e; simp [H, hH_es]
    rw [← Set.ncard_coe_finset H.edgeFinset]
    congr 1
  have hsub : H.edgeFinset ⊆ H.edgeFinsetOn Finset.univ := fun e he ↦ by
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact edgeFinsetOn_mk_mem.mpr ⟨mem_edgeFinset.mp he, Finset.mem_univ _, Finset.mem_univ _⟩
  rw [hcard]
  have hle := (Finset.card_le_card hsub).trans
    ((isLamanSparse_iff_edgeFinsetOn H).mp hH_sp Finset.univ (by simpa))
  simpa using hle

/-- The rigidity-matroid rank of an edge subset `F ⊆ G.edgeSet` lying inside a vertex set `S`
(`2 ≤ S.card`) is at most `2 * S.card - 3`. -/
theorem rk_le_two_mul_card_sub_three [Finite V] {G : SimpleGraph V} {F : Set (Sym2 V)}
    {S : Finset V} (_hFG : F ⊆ G.edgeSet) (hS2 : 2 ≤ S.card)
    (hFS : ∀ e ∈ F, ∀ u ∈ e, u ∈ S) :
    (G.rigidityMatroid 2).rk F ≤ 2 * S.card - 3 := by
  classical
  cases nonempty_fintype V
  obtain ⟨I, hI⟩ := (G.rigidityMatroid 2).exists_isBasis' F
  have hIf : I.Finite := Set.toFinite I
  let H := SimpleGraph.fromEdgeSet I
  obtain ⟨hH_es, hH_sp⟩ := fromEdgeSet_edgeSet_and_isLamanSparse_of_indep hI.indep
  have hsub : hIf.toFinset ⊆ H.edgeFinsetOn S := by
    intro e he
    have heI : e ∈ I := hIf.mem_toFinset.mp he
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact edgeFinsetOn_mk_mem.mpr ⟨H.mem_edgeSet.mp (hH_es.symm ▸ heI),
        hFS _ (hI.subset heI) x (by simp), hFS _ (hI.subset heI) y (by simp)⟩
  have hcard : (G.rigidityMatroid 2).rk F = hIf.toFinset.card := by
    rw [hI.rk_eq_ncard, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hcard]
  exact (Finset.card_le_card hsub).trans ((isLamanSparse_iff_edgeFinsetOn H).mp hH_sp S hS2)

/-- A graph `G` on `V` (`4 ≤ |V|`, no isolated vertices) is `IsMConnected` iff for every
nonempty proper subset `X ⊂ G.edgeSet`, `2 * |V| - 2 ≤ rk X + rk (G.edgeSet \ X)`. -/
theorem isMConnected_iff_rk_add_ge [Fintype V] {G : SimpleGraph V} (h4 : 4 ≤ Fintype.card V)
    (hno : ∀ v : V, ∃ u : V, G.Adj v u) :
    G.IsMConnected ↔
      ∀ X : Set (Sym2 V), X ⊆ G.edgeSet → X.Nonempty → (G.edgeSet \ X).Nonempty →
        2 * Fintype.card V - 2 ≤
          (G.rigidityMatroid 2).rk X + (G.rigidityMatroid 2).rk (G.edgeSet \ X) := by
  classical
  constructor
  · intro hM X hXE hXne hCne
    have hpos := (Matroid.connected_iff_forall_tutteConn_pos.mp hM.1.2)
      (by rwa [G.rigidityMatroid_ground 2]) hXne (by rwa [G.rigidityMatroid_ground 2])
    have hadd := (G.rigidityMatroid 2).tutteConn_add_rank X
    rw [G.rigidityMatroid_ground 2, ← rigidityRank_def, hM.rigidityRank_eq] at hadd
    omega
  · intro hrk
    have hE2 : 2 ≤ Nat.card G.edgeSet := by
      have hcard_le : Fintype.card V ≤ 2 * G.edgeFinset.card := by
        have h1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
          obtain ⟨u, huv⟩ := hno v
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv⟩
        have hsum : Fintype.card V ≤ ∑ v : V, G.degree v := by
          calc Fintype.card V = ∑ _v : V, 1 := by simp
            _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ h1 v
        rw [G.sum_degrees_eq_twice_card_edges] at hsum
        exact hsum
      rw [Nat.card_eq_fintype_card, card_edgeSet]
      omega
    refine ⟨⟨hE2, Matroid.connected_iff_forall_tutteConn_pos.mpr fun X hXE hXne hCne ↦ ?_⟩, hno⟩
    rw [G.rigidityMatroid_ground 2] at hXE hCne
    have hadd := (G.rigidityMatroid 2).tutteConn_add_rank X
    rw [G.rigidityMatroid_ground 2, ← rigidityRank_def] at hadd
    have hle := rigidityRank_two_le G (by omega)
    have hge := hrk X hXE hXne hCne
    omega

/-- Equivalence between `Indep` in `G.rigidityMatroid 2` and `IsLamanSparse` for edge subsets. -/
theorem indep_rigidityMatroid_two_iff_isLamanSparse [Finite V] {G : SimpleGraph V}
    {I : Finset (Sym2 V)} (hIG : (I : Set (Sym2 V)) ⊆ G.edgeSet) :
    (G.rigidityMatroid 2).Indep (I : Set (Sym2 V)) ↔
      (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse := by
  classical
  cases nonempty_fintype V
  let HI := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
  have hHI_le : HI ≤ G := fromEdgeSet_le_of_subset hIG
  have hHI_es : HI.edgeSet = (I : Set (Sym2 V)) :=
    edgeFinset_fromEdgeSet_eq_of_subset (G := G) (F := I) hIG
  rw [← isRigidityIndep_two_iff_isLamanSparse HI, isRigidityIndep_def,
    ← rigidityMatroid_restrict_of_le hHI_le 2, Matroid.restrict_indep_iff, hHI_es]
  exact ⟨fun h ↦ ⟨h, Set.Subset.rfl⟩, fun h ↦ h.1⟩

/-- Any `IsLamanSparse` subset `J ⊆ F ⊆ G.edgeSet` extends to a finite `IsLamanSparse` basis
`I` of `F` in `G.rigidityMatroid 2` with `I.card = rk F`. -/
theorem exists_lamanSparse_basis_superset [Finite V] {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hFG : F ⊆ G.edgeSet) {J : Finset (Sym2 V)} (hJF : (J : Set (Sym2 V)) ⊆ F)
    (hJsp : (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsLamanSparse) :
    ∃ I : Finset (Sym2 V), J ⊆ I ∧ (I : Set (Sym2 V)) ⊆ F ∧
      (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse ∧
      I.card = (G.rigidityMatroid 2).rk F := by
  classical
  have hJind : (G.rigidityMatroid 2).Indep (J : Set (Sym2 V)) :=
    (indep_rigidityMatroid_two_iff_isLamanSparse (hJF.trans hFG)).mpr hJsp
  obtain ⟨B, hB, hJB⟩ := hJind.subset_isBasis_of_subset hJF
  have hBf : B.Finite := Set.toFinite B
  let I : Finset (Sym2 V) := hBf.toFinset
  have hI_coe : (I : Set (Sym2 V)) = B := Set.Finite.coe_toFinset hBf
  have hJI : J ⊆ I := fun e he ↦ hBf.mem_toFinset.mpr (hJB he)
  have hIF : (I : Set (Sym2 V)) ⊆ F := hI_coe.symm ▸ hB.subset
  have hIsp : (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse :=
    (indep_rigidityMatroid_two_iff_isLamanSparse (hIF.trans hFG)).mp (hI_coe.symm ▸ hB.indep)
  have hIcard : I.card = (G.rigidityMatroid 2).rk F := by
    rw [hB.rk_eq_ncard, ← hI_coe, Set.ncard_coe_finset]
  exact ⟨I, hJI, hIF, hIsp, hIcard⟩

/-- Any `IsLamanSparse` subset `I ⊆ F ⊆ G.edgeSet` satisfies `I.card ≤ rk F`. -/
theorem card_le_rk_of_lamanSparse [Finite V] {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hFG : F ⊆ G.edgeSet) {I : Finset (Sym2 V)} (hIF : (I : Set (Sym2 V)) ⊆ F)
    (hIsp : (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse) :
    I.card ≤ (G.rigidityMatroid 2).rk F := by
  obtain ⟨B, hIB, _, _, hBcard⟩ := exists_lamanSparse_basis_superset hFG hIF hIsp
  rw [← hBcard]
  exact Finset.card_le_card hIB

/-- Characterization of `(fromEdgeSet I).IsLamanSparse` directly via filtered subsets of `I`. -/
theorem isLamanSparse_fromEdgeSet_iff [DecidableEq V] {G : SimpleGraph V} {I : Finset (Sym2 V)}
    (hIG : (I : Set (Sym2 V)) ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse ↔
      ∀ U : Finset V, 2 ≤ U.card → (I.filter fun e ↦ e.toFinset ⊆ U).card ≤ 2 * U.card - 3 := by
  classical
  let H := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
  have hH_es : H.edgeSet = (I : Set (Sym2 V)) := by
    change (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).edgeSet = (I : Set (Sym2 V))
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, and_iff_left_iff_imp]
    intro heI hd
    exact G.not_isDiag_of_mem_edgeSet (hIG heI) hd
  rw [isLamanSparse_iff]
  refine forall₂_congr fun U _ ↦ ?_
  have hcard :
      Nat.card (H.induce (U : Set V)).edgeSet = (I.filter fun e ↦ e.toFinset ⊆ U).card := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet, induce_adj] at he
        have heI : s(u.val, v.val) ∈ I := by
          have hmem : s(u.val, v.val) ∈ H.edgeSet := H.mem_edgeSet.mpr he
          rw [hH_es] at hmem
          exact Finset.mem_coe.mp hmem
        refine Finset.mem_filter.mpr ⟨heI, fun x hx ↦ ?_⟩
        simp only [Sym2.mem_toFinset, Sym2.mem_map] at hx
        rcases hx with ⟨y, _, rfl⟩
        exact y.property
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      obtain ⟨heI, heU⟩ := Finset.mem_filter.mp he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : H.Adj u v := H.mem_edgeSet.mp (hH_es.symm ▸ Finset.mem_coe.mpr heI)
        have hu : u ∈ U := heU (Sym2.mem_toFinset.mpr (by simp))
        have hv : v ∈ U := heU (Sym2.mem_toFinset.mpr (by simp))
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr huv, rfl⟩
  rw [hcard]

/-- Private adapter for `isLamanSparse_fromEdgeSet_iff` using `∀ x ∈ e, x ∈ U`. -/
private lemma isLamanSparse_fromEdgeSet_forall_iff {G : SimpleGraph V} {I : Finset (Sym2 V)}
    (hIG : (I : Set (Sym2 V)) ⊆ G.edgeSet)
    [∀ (U : Finset V) (e : Sym2 V), Decidable (∀ x ∈ e, x ∈ U)] :
    (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse ↔
      ∀ U : Finset V, 2 ≤ U.card → (I.filter fun e ↦ ∀ x ∈ e, x ∈ U).card ≤ 2 * U.card - 3 := by
  classical
  rw [isLamanSparse_fromEdgeSet_iff hIG]
  refine forall₂_congr fun U _ ↦ ?_
  have hfeq : (I.filter fun e ↦ e.toFinset ⊆ U) = (I.filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
    ext e; simp [Finset.subset_iff, Sym2.mem_toFinset]
  rw [hfeq]

/-- A set of at most `3` edges without loops is Laman-sparse. -/
theorem isLamanSparse_fromEdgeSet_of_card_le_three {G : SimpleGraph V} {I : Finset (Sym2 V)}
    (hIG : (I : Set (Sym2 V)) ⊆ G.edgeSet) (hcard : I.card ≤ 3) :
    (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse := by
  classical
  rw [isLamanSparse_fromEdgeSet_forall_iff hIG]
  intro U hU2
  by_cases hU3 : 3 ≤ U.card
  · exact (Finset.card_filter_le _ _).trans (by omega)
  · have hUeq : U.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hUeq
    have hsub : (I.filter fun e ↦ ∀ x ∈ e, x ∈ ({a, b} : Finset V)) ⊆ {s(a, b)} := by
      intro e he
      obtain ⟨heI, heU⟩ := Finset.mem_filter.mp he
      have hne : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hIG heI)
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : x ≠ y := by simpa using hne
        have hx := heU x (by simp)
        have hy := heU y (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        simp only [Finset.mem_singleton, Sym2.eq_iff]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    have : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
    omega

/-- Any star of edges incident to a single vertex `v` is Laman-sparse. -/
theorem isLamanSparse_fromEdgeSet_star {G : SimpleGraph V} {I : Finset (Sym2 V)} {v : V}
    (hIG : (I : Set (Sym2 V)) ⊆ G.edgeSet) (hstar : ∀ e ∈ I, v ∈ e) :
    (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse := by
  classical
  rw [isLamanSparse_fromEdgeSet_forall_iff hIG]
  intro U hU2
  by_cases hv : v ∈ U
  · have hsub : (I.filter fun e ↦ ∀ x ∈ e, x ∈ U) ⊆ (U.erase v).image (fun w ↦ s(v, w)) := by
      intro e he
      obtain ⟨heI, heU⟩ := Finset.mem_filter.mp he
      have hne : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hIG heI)
      have hvI : v ∈ e := hstar e heI
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : x ≠ y := by simpa using hne
        simp only [Sym2.mem_iff] at hvI
        rcases hvI with rfl | rfl
        · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, heU y (by simp)⟩, rfl⟩
        · exact Finset.mem_image.mpr
            ⟨x, Finset.mem_erase.mpr ⟨hxy, heU x (by simp)⟩, Sym2.eq_swap⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hv] at hle
    omega
  · have hemp : (I.filter fun e ↦ ∀ x ∈ e, x ∈ U) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact hv ((Finset.mem_filter.mp he).2 v (hstar e (Finset.mem_filter.mp he).1))
    rw [hemp, Finset.card_empty]
    omega

/-- Adding at most `2` edges incident to a vertex `v` to a Laman-sparse edge set avoiding `v`
preserves Laman sparsity. -/
theorem isLamanSparse_union_inc_le_two [DecidableEq V] {G : SimpleGraph V}
    {I D : Finset (Sym2 V)} {v : V}
    (hIG : (I : Set (Sym2 V)) ⊆ G.edgeSet) (hDG : (D : Set (Sym2 V)) ⊆ G.edgeSet)
    (hIsp : (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse)
    (hI_notv : ∀ e ∈ I, v ∉ e) (hD_v : ∀ e ∈ D, v ∈ e) (hD2 : D.card ≤ 2) :
    (SimpleGraph.fromEdgeSet ((I ∪ D : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse := by
  classical
  have hUG : ((I ∪ D : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [Finset.coe_union]; exact Set.union_subset hIG hDG
  rw [isLamanSparse_fromEdgeSet_forall_iff hUG]
  rw [isLamanSparse_fromEdgeSet_forall_iff hIG] at hIsp
  intro U hU2
  have hdisj : Disjoint (I.filter fun e ↦ ∀ x ∈ e, x ∈ U) (D.filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
    rw [Finset.disjoint_left]
    intro e heI heD
    exact hI_notv e (Finset.mem_filter.mp heI).1 (hD_v e (Finset.mem_filter.mp heD).1)
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  by_cases hv : v ∈ U
  · by_cases hU3 : 3 ≤ U.card
    · have hIsub : (I.filter fun e ↦ ∀ x ∈ e, x ∈ U) ⊆
          (I.filter fun e ↦ ∀ x ∈ e, x ∈ U.erase v) := by
        intro e he
        obtain ⟨heI, heU⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨heI, fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxv ↦ hI_notv e heI (hxv ▸ hx), heU x hx⟩⟩
      have hcard_er : (U.erase v).card = U.card - 1 := Finset.card_erase_of_mem hv
      have hI_le := (Finset.card_le_card hIsub).trans (hIsp (U.erase v) (by omega))
      have hD_le := (Finset.card_filter_le D (fun e ↦ ∀ x ∈ e, x ∈ U)).trans hD2
      omega
    · have hI0 : (I.filter fun e ↦ ∀ x ∈ e, x ∈ U).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heI, heU⟩ := Finset.mem_filter.mp he
        have hne : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hIG heI)
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hxy : x ≠ y := by simpa using hne
          have hxv : x ≠ v := fun h ↦ hI_notv _ heI (h ▸ by simp)
          have hyv : y ≠ v := fun h ↦ hI_notv _ heI (h ▸ by simp)
          have hsub3 : ({v, x, y} : Finset V) ⊆ U := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | hzx | hzy
            · exact hv
            · exact hzx ▸ heU x (by simp)
            · exact hzy ▸ heU y (by simp)
          have hc3 : ({v, x, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxv.symm, hyv.symm]), Finset.card_pair hxy]
          have := hc3 ▸ Finset.card_le_card hsub3
          omega
      have hD1 := (isLamanSparse_fromEdgeSet_forall_iff hDG).mp
        (isLamanSparse_fromEdgeSet_star hDG hD_v) U hU2
      omega
  · have hD0 : (D.filter fun e ↦ ∀ x ∈ e, x ∈ U).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact hv ((Finset.mem_filter.mp he).2 v (hD_v e (Finset.mem_filter.mp he).1))
    rw [hD0, add_zero]
    exact hIsp U hU2

/-- Rank increment from adding `D` (edges incident to `v`) to `H` (edges avoiding `v`):
`rk H + min D.card 2 ≤ rk (H ∪ D)`. -/
theorem rk_add_inc_ge [Finite V] {G : SimpleGraph V} {H D : Set (Sym2 V)} {v : V}
    (hHG : H ⊆ G.edgeSet) (hDG : D ⊆ G.edgeSet)
    (hH_notv : ∀ e ∈ H, v ∉ e) (hD_v : ∀ e ∈ D, v ∈ e) :
    (G.rigidityMatroid 2).rk H + min (Set.toFinite D).toFinset.card 2 ≤
      (G.rigidityMatroid 2).rk (H ∪ D) := by
  classical
  have hemp_sp : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
    isLamanSparse_fromEdgeSet_of_card_le_three (G := G) (by simp) (by simp)
  obtain ⟨I, _, hIH, hIsp, hIcard⟩ :=
    exists_lamanSparse_basis_superset hHG (J := ∅) (by simp) hemp_sp
  let Df := (Set.toFinite D).toFinset
  have hDf_coe : (Df : Set (Sym2 V)) = D := Set.Finite.coe_toFinset _
  obtain ⟨D₀, hD₀_sub, hD₀_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left Df.card 2)
  have hD₀G : (D₀ : Set (Sym2 V)) ⊆ G.edgeSet :=
    (Finset.coe_subset.mpr hD₀_sub).trans (hDf_coe.symm ▸ hDG)
  have hsp := isLamanSparse_union_inc_le_two (hIH.trans hHG) hD₀G hIsp
    (fun e he ↦ hH_notv e (hIH he))
    (fun e he ↦ hD_v e (hDf_coe ▸ Finset.mem_coe.mpr (hD₀_sub he))) (by omega)
  have hdisj : Disjoint I D₀ := by
    rw [Finset.disjoint_left]
    intro e heI heD
    exact hH_notv e (hIH heI) (hD_v e (hDf_coe ▸ Finset.mem_coe.mpr (hD₀_sub heD)))
  have hsub : ((I ∪ D₀ : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ H ∪ D := by
    rw [Finset.coe_union]
    exact Set.union_subset_union hIH ((Finset.coe_subset.mpr hD₀_sub).trans (by rw [hDf_coe]))
  have hle := card_le_rk_of_lamanSparse (Set.union_subset hHG hDG) hsub hsp
  rw [Finset.card_union_of_disjoint hdisj, hIcard, hD₀_card] at hle
  exact hle

/-- **Triangle-Glue Lemma**: if `I_B` is Laman-sparse on `B` and `I_S` is Laman-sparse on `S`
with `B ∩ S = {p, q, z}` and `T := {s(p,q), s(z,p), s(z,q)} ⊆ I_S`, then `I_B ∪ (I_S \ T)` is
Laman-sparse. -/
theorem isLamanSparse_triangle_glue [DecidableEq V] {G : SimpleGraph V}
    {B S : Finset V} {p q z : V} (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (hinter : B ∩ S = {p, q, z})
    {IB IS : Finset (Sym2 V)}
    (hIB_G : (IB : Set (Sym2 V)) ⊆ G.edgeSet)
    (hIS_G : (IS : Set (Sym2 V)) ⊆ G.edgeSet)
    (hIB_B : ∀ e ∈ IB, ∀ u ∈ e, u ∈ B)
    (hIS_S : ∀ e ∈ IS, ∀ u ∈ e, u ∈ S)
    (hIB_sp : (SimpleGraph.fromEdgeSet (IB : Set (Sym2 V))).IsLamanSparse)
    (hIS_sp : (SimpleGraph.fromEdgeSet (IS : Set (Sym2 V))).IsLamanSparse)
    (hpq_IS : s(p, q) ∈ IS) (hzp_IS : s(z, p) ∈ IS) (hzq_IS : s(z, q) ∈ IS) :
    let T : Finset (Sym2 V) := {s(p, q), s(z, p), s(z, q)}
    (SimpleGraph.fromEdgeSet
      (((IB ∪ (IS \ T) : Finset (Sym2 V))) : Set (Sym2 V))).IsLamanSparse := by
  classical
  intro T
  have hUG : (((IB ∪ (IS \ T) : Finset (Sym2 V))) : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [Finset.coe_union]
    exact Set.union_subset hIB_G ((Finset.coe_subset.mpr Finset.sdiff_subset).trans hIS_G)
  rw [isLamanSparse_fromEdgeSet_forall_iff hUG]
  rw [isLamanSparse_fromEdgeSet_forall_iff hIB_G] at hIB_sp
  rw [isLamanSparse_fromEdgeSet_forall_iff hIS_G] at hIS_sp
  intro U hU2
  have hdisj : Disjoint (IB.filter fun e ↦ ∀ x ∈ e, x ∈ U)
      ((IS \ T).filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
    rw [Finset.disjoint_left]
    intro e heB heS
    have heIB := (Finset.mem_filter.mp heB).1
    obtain ⟨heIS, henotT⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp heS).1
    have hne : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hIB_G heIB)
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := by simpa using hne
      have ha : a ∈ ({p, q, z} : Finset V) :=
        hinter ▸ Finset.mem_inter.mpr ⟨hIB_B _ heIB a (by simp), hIS_S _ heIS a (by simp)⟩
      have hb : b ∈ ({p, q, z} : Finset V) :=
        hinter ▸ Finset.mem_inter.mpr ⟨hIB_B _ heIB b (by simp), hIS_S _ heIS b (by simp)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      apply henotT
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> tauto
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  let UB := U ∩ B
  let US := U ∩ S
  have hIB_eq : (IB.filter fun e ↦ ∀ x ∈ e, x ∈ U) = (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) := by
    ext e; simp only [Finset.mem_filter, UB, Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, hIB_B e h1 x hx⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1⟩⟩
  have hIS_eq : ((IS \ T).filter fun e ↦ ∀ x ∈ e, x ∈ U) =
      ((IS.filter fun e ↦ ∀ x ∈ e, x ∈ US) \ (T.filter fun e ↦ ∀ x ∈ e, x ∈ US)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, US, Finset.mem_inter]
    constructor
    · rintro ⟨⟨heIS, heT⟩, heU⟩
      exact ⟨⟨heIS, fun x hx ↦ ⟨heU x hx, hIS_S e heIS x hx⟩⟩, fun ⟨hT, _⟩ ↦ heT hT⟩
    · rintro ⟨⟨heIS, heUS⟩, hnot⟩
      exact ⟨⟨heIS, fun hT ↦ hnot ⟨hT, heUS⟩⟩, fun x hx ↦ (heUS x hx).1⟩
  have hT_sub : (T.filter fun e ↦ ∀ x ∈ e, x ∈ US) ⊆ (IS.filter fun e ↦ ∀ x ∈ e, x ∈ US) := by
    intro e he
    obtain ⟨heT, heUS⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨?_, heUS⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
    rcases heT with rfl | rfl | rfl <;> assumption
  rw [hIB_eq, hIS_eq, Finset.card_sdiff_of_subset hT_sub]
  have hcard_inter : UB.card + US.card ≤ U.card + (U ∩ {p, q, z}).card := by
    have h1 := Finset.card_union_add_card_inter UB US
    have hsub : UB ∪ US ⊆ U := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hinter' : UB ∩ US = U ∩ {p, q, z} := by
      ext x; simp only [UB, US, Finset.mem_inter]
      have hx : x ∈ B ∧ x ∈ S ↔ x ∈ ({p, q, z} : Finset V) := by rw [← Finset.mem_inter, hinter]
      tauto
    have hle := Finset.card_le_card hsub
    rw [hinter'] at h1
    omega
  have hzero : ∀ (F : Finset (Sym2 V)), (F : Set (Sym2 V)) ⊆ G.edgeSet →
      ∀ W : Finset V, W.card ≤ 1 → (F.filter fun e ↦ ∀ x ∈ e, x ∈ W).card = 0 := by
    intro F hFG W hW1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heF, heW⟩ := Finset.mem_filter.mp he
    have hne := G.not_isDiag_of_mem_edgeSet (hFG heF)
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := by simpa using hne
      have h2 := Finset.one_lt_card.mpr ⟨a, heW a (by simp), b, heW b (by simp), hab⟩
      omega
  have hpS : p ∈ S :=
    (Finset.mem_inter.mp (hinter.symm ▸ (by simp : p ∈ ({p, q, z} : Finset V)))).2
  have hqS : q ∈ S :=
    (Finset.mem_inter.mp (hinter.symm ▸ (by simp : q ∈ ({p, q, z} : Finset V)))).2
  have hzS : z ∈ S :=
    (Finset.mem_inter.mp (hinter.symm ▸ (by simp : z ∈ ({p, q, z} : Finset V)))).2
  have hk_le : (U ∩ {p, q, z}).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le q {z}; simp at this ⊢; omega))
  by_cases hUB2 : 2 ≤ UB.card
  · by_cases hUS2 : 2 ≤ US.card
    · have hB_le := hIB_sp UB hUB2
      have hS_le := hIS_sp US hUS2
      have hT_le : (T.filter fun e ↦ ∀ x ∈ e, x ∈ US).card ≤
          (IS.filter fun e ↦ ∀ x ∈ e, x ∈ US).card := Finset.card_le_card hT_sub
      by_cases hk3 : (U ∩ {p, q, z}).card = 3
      · have h3sub : ({p, q, z} : Finset V) ⊆ U := by
          have hc3 : ({p, q, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hpq, hpz]), Finset.card_pair hqz]
          have heq := Finset.eq_of_subset_of_card_le (s := U ∩ {p, q, z}) (t := {p, q, z})
            Finset.inter_subset_right (by omega)
          exact heq ▸ Finset.inter_subset_left
        have hT3 : (T.filter fun e ↦ ∀ x ∈ e, x ∈ US).card = 3 := by
          have heq : (T.filter fun e ↦ ∀ x ∈ e, x ∈ US) = T := by
            rw [Finset.filter_eq_self]
            intro e he
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> intro x hx <;>
              simp only [Sym2.mem_iff] at hx <;> rcases hx with rfl | rfl <;>
              exact Finset.mem_inter.mpr ⟨h3sub (by simp), by assumption⟩
          rw [heq]
          have h1 : s(p, q) ≠ s(z, p) := by
            intro h; simp only [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hpz h1
            · exact hqz h2
          have h2 : s(p, q) ≠ s(z, q) := by
            intro h; simp only [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hpz h1
            · exact hpq h1
          have h3' : s(z, p) ≠ s(z, q) := by
            intro h; simp only [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hpq h2
            · exact hqz h1.symm
          rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
        omega
      · by_cases hk2 : (U ∩ {p, q, z}).card = 2
        · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hk2
          have ha : a ∈ U ∩ {p, q, z} := hpair.symm ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ U ∩ {p, q, z} :=
            hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          have hT1 : 1 ≤ (T.filter fun e ↦ ∀ x ∈ e, x ∈ US).card := by
            refine Finset.card_pos.mpr ⟨s(a, b), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
            · have ha' := (Finset.mem_inter.mp ha).2
              have hb' := (Finset.mem_inter.mp hb).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
              simp only [T, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
              rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
              · exact (hab rfl).elim
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
              · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
              · exact (hab rfl).elim
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact (hab rfl).elim
            · intro x hx
              simp only [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
                  (Finset.mem_inter.mp (hinter.symm ▸ (Finset.mem_inter.mp ha).2)).2⟩
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb).1,
                  (Finset.mem_inter.mp (hinter.symm ▸ (Finset.mem_inter.mp hb).2)).2⟩
          omega
        · omega
    · have hS0 := hzero IS hIS_G US (by omega)
      have hB_le := hIB_sp UB hUB2
      have hUB_le : UB.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
      omega
  · have hB0 := hzero IB hIB_G UB (by omega)
    by_cases hUS2 : 2 ≤ US.card
    · have hS_le := hIS_sp US hUS2
      have hUS_le : US.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
      omega
    · have hS0 := hzero IS hIS_G US (by omega)
      omega

/-- **Edge-Glue Lemma**: if `I_A` is Laman-sparse on `A` and `I_B` is Laman-sparse on `B` with
`A ∩ B ⊆ {p, q}` and `s(p, q) ∈ I_B`, then `I_A ∪ (I_B.erase s(p, q))` is Laman-sparse. -/
theorem isLamanSparse_edge_glue [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {p q : V} (hpq : p ≠ q)
    (hinter : A ∩ B ⊆ {p, q})
    {IA IB : Finset (Sym2 V)}
    (hIA_G : (IA : Set (Sym2 V)) ⊆ G.edgeSet)
    (hIB_G : (IB : Set (Sym2 V)) ⊆ G.edgeSet)
    (hIA_A : ∀ e ∈ IA, ∀ u ∈ e, u ∈ A)
    (hIB_B : ∀ e ∈ IB, ∀ u ∈ e, u ∈ B)
    (hIA_sp : (SimpleGraph.fromEdgeSet (IA : Set (Sym2 V))).IsLamanSparse)
    (hIB_sp : (SimpleGraph.fromEdgeSet (IB : Set (Sym2 V))).IsLamanSparse)
    (hpq_IB : s(p, q) ∈ IB) :
    (SimpleGraph.fromEdgeSet
      ((IA ∪ IB.erase s(p, q) : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse := by
  classical
  have hUG : ((IA ∪ IB.erase s(p, q) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [Finset.coe_union]
    exact Set.union_subset hIA_G ((Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hIB_G)
  rw [isLamanSparse_fromEdgeSet_forall_iff hUG]
  rw [isLamanSparse_fromEdgeSet_forall_iff hIA_G] at hIA_sp
  rw [isLamanSparse_fromEdgeSet_forall_iff hIB_G] at hIB_sp
  intro U hU2
  have hdisj : Disjoint (IA.filter fun e ↦ ∀ x ∈ e, x ∈ U)
      ((IB.erase s(p, q)).filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have heIA := (Finset.mem_filter.mp heA).1
    obtain ⟨hne_pq, heIB⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp heB).1
    have hne : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hIA_G heIA)
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := by simpa using hne
      have ha : a ∈ ({p, q} : Finset V) :=
        hinter (Finset.mem_inter.mpr ⟨hIA_A _ heIA a (by simp), hIB_B _ heIB a (by simp)⟩)
      have hb : b ∈ ({p, q} : Finset V) :=
        hinter (Finset.mem_inter.mpr ⟨hIA_A _ heIA b (by simp), hIB_B _ heIB b (by simp)⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      apply hne_pq
      simp only [Sym2.eq_iff]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  let UA := U ∩ A
  let UB := U ∩ B
  have hIA_eq : (IA.filter fun e ↦ ∀ x ∈ e, x ∈ U) = (IA.filter fun e ↦ ∀ x ∈ e, x ∈ UA) := by
    ext e; simp only [Finset.mem_filter, UA, Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, hIA_A e h1 x hx⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1⟩⟩
  have hIB_eq : ((IB.erase s(p, q)).filter fun e ↦ ∀ x ∈ e, x ∈ U) =
      (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB).erase s(p, q) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_erase, UB, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hne, heIB⟩, heU⟩
      exact ⟨hne, heIB, fun x hx ↦ ⟨heU x hx, hIB_B e heIB x hx⟩⟩
    · rintro ⟨hne, heIB, heUB⟩
      exact ⟨⟨hne, heIB⟩, fun x hx ↦ (heUB x hx).1⟩
  rw [hIA_eq, hIB_eq]
  have hcard_inter : UA.card + UB.card ≤ U.card + (UA ∩ UB).card := by
    have h1 := Finset.card_union_add_card_inter UA UB
    have hsub : UA ∪ UB ⊆ U := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    omega
  have hinter_sub : UA ∩ UB ⊆ {p, q} := fun x hx ↦
    hinter (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩)
  have hk_le : (UA ∩ UB).card ≤ 2 :=
    (Finset.card_le_card hinter_sub).trans (by rw [Finset.card_pair hpq])
  have hzero : ∀ (F : Finset (Sym2 V)), (F : Set (Sym2 V)) ⊆ G.edgeSet →
      ∀ W : Finset V, W.card ≤ 1 → (F.filter fun e ↦ ∀ x ∈ e, x ∈ W).card = 0 := by
    intro F hFG W hW1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heF, heW⟩ := Finset.mem_filter.mp he
    have hne := G.not_isDiag_of_mem_edgeSet (hFG heF)
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := by simpa using hne
      have h2 := Finset.one_lt_card.mpr ⟨a, heW a (by simp), b, heW b (by simp), hab⟩
      omega
  by_cases hUA2 : 2 ≤ UA.card
  · by_cases hUB2 : 2 ≤ UB.card
    · have hA_le := hIA_sp UA hUA2
      have hB_le := hIB_sp UB hUB2
      by_cases hk2 : (UA ∩ UB).card = 2
      · have heq := Finset.eq_of_subset_of_card_le hinter_sub
          (by rw [Finset.card_pair hpq]; omega)
        have hpUB : p ∈ UB := (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self p {q})).2
        have hqUB : q ∈ UB := (Finset.mem_inter.mp
          (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
        have hpq_mem : s(p, q) ∈ IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB := by
          refine Finset.mem_filter.mpr ⟨hpq_IB, fun x hx ↦ ?_⟩
          simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_erase_of_mem hpq_mem]
        omega
      · have her := Finset.card_erase_le (s := IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) (a := s(p, q))
        omega
    · have hB0 := hzero IB hIB_G UB (by omega)
      have her := Finset.card_erase_le (s := IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) (a := s(p, q))
      have hA_le := hIA_sp UA hUA2
      have hUA_le : UA.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
      omega
  · have hA0 := hzero IA hIA_G UA (by omega)
    by_cases hUB2 : 2 ≤ UB.card
    · have hB_le := hIB_sp UB hUB2
      have her := Finset.card_erase_le (s := IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) (a := s(p, q))
      have hUB_le : UB.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
      omega
    · have hB0 := hzero IB hIB_G UB (by omega)
      have her := Finset.card_erase_le (s := IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) (a := s(p, q))
      omega

/-- **Edge-Glue Dichotomy**: for two edge sets `FA` (on `A`) and `FB` (on `B`) with
`A ∩ B ⊆ {p, q}` inside `G⁺ := G.addEdge p q`, EITHER `rk FA + rk FB ≤ rk (FA ∪ FB)`, OR
BOTH `FA` and `FB` span `s(p, q)` AND `rk FA + rk FB ≤ rk (FA ∪ FB) + 1`. -/
theorem rk_union_edge_glue_dichotomy [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {p q : V} (hpq : p ≠ q)
    (hinter : A ∩ B ⊆ {p, q})
    {FA FB : Set (Sym2 V)}
    (hFA_G : FA ⊆ (G.addEdge p q).edgeSet) (hFB_G : FB ⊆ (G.addEdge p q).edgeSet)
    (hFA_A : ∀ e ∈ FA, ∀ u ∈ e, u ∈ A) (hFB_B : ∀ e ∈ FB, ∀ u ∈ e, u ∈ B)
    (hpq_notFA : s(p, q) ∉ FA) (hpq_notFB : s(p, q) ∉ FB) :
    let M := (G.addEdge p q).rigidityMatroid 2
    M.rk FA + M.rk FB ≤ M.rk (FA ∪ FB) ∨
      (M.rk (insert s(p, q) FA) = M.rk FA ∧ M.rk (insert s(p, q) FB) = M.rk FB ∧
        M.rk FA + M.rk FB ≤ M.rk (FA ∪ FB) + 1) := by
  classical
  intro M
  let Gp := G.addEdge p q
  have hpq_Gp : s(p, q) ∈ Gp.edgeSet :=
    Gp.mem_edgeSet.mpr ((G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩))
  have hemp_sp : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
    isLamanSparse_fromEdgeSet_of_card_le_three (G := Gp) (by simp) (by simp)
  obtain ⟨IA, _, hIA_F, hIA_sp, hIA_card⟩ :=
    exists_lamanSparse_basis_superset (G := Gp) hFA_G (J := ∅) (by simp) hemp_sp
  obtain ⟨IB, _, hIB_F, hIB_sp, hIB_card⟩ :=
    exists_lamanSparse_basis_superset (G := Gp) hFB_G (J := ∅) (by simp) hemp_sp
  have hIA_G : (IA : Set (Sym2 V)) ⊆ Gp.edgeSet := hIA_F.trans hFA_G
  have hIB_G : (IB : Set (Sym2 V)) ⊆ Gp.edgeSet := hIB_F.trans hFB_G
  have hdisj : Disjoint IA IB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have hne := Gp.not_isDiag_of_mem_edgeSet (hIA_G heA)
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := by simpa using hne
      have ha : a ∈ ({p, q} : Finset V) := hinter
        (Finset.mem_inter.mpr ⟨hFA_A _ (hIA_F heA) a (by simp), hFB_B _ (hIB_F heB) a (by simp)⟩)
      have hb : b ∈ ({p, q} : Finset V) := hinter
        (Finset.mem_inter.mpr ⟨hFA_A _ (hIA_F heA) b (by simp), hFB_B _ (hIB_F heB) b (by simp)⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hpq_notFA (hIA_F heA)
      · exact hpq_notFA (Sym2.eq_swap ▸ hIA_F heA)
      · exact hab rfl
  by_cases hUsp :
      (SimpleGraph.fromEdgeSet ((IA ∪ IB : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse
  · left
    have hle := card_le_rk_of_lamanSparse (G := Gp) (Set.union_subset hFA_G hFB_G)
      (by rw [Finset.coe_union]; exact Set.union_subset_union hIA_F hIB_F) hUsp
    rw [Finset.card_union_of_disjoint hdisj, hIA_card, hIB_card] at hle
    exact hle
  · right
    have hUG : ((IA ∪ IB : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Gp.edgeSet := by
      rw [Finset.coe_union]; exact Set.union_subset hIA_G hIB_G
    rw [isLamanSparse_fromEdgeSet_forall_iff hUG] at hUsp
    push Not at hUsp
    obtain ⟨U, hU2, hUgt⟩ := hUsp
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at hUgt
    let UA := U ∩ A
    let UB := U ∩ B
    have hIA_eq : (IA.filter fun e ↦ ∀ x ∈ e, x ∈ U) = (IA.filter fun e ↦ ∀ x ∈ e, x ∈ UA) := by
      ext e; simp only [Finset.mem_filter, UA, Finset.mem_inter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, hFA_A e (hIA_F h1) x hx⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1⟩⟩
    have hIB_eq : (IB.filter fun e ↦ ∀ x ∈ e, x ∈ U) = (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) := by
      ext e; simp only [Finset.mem_filter, UB, Finset.mem_inter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, hFB_B e (hIB_F h1) x hx⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1⟩⟩
    rw [hIA_eq, hIB_eq] at hUgt
    have hIA_sp' := (isLamanSparse_fromEdgeSet_forall_iff hIA_G).mp hIA_sp
    have hIB_sp' := (isLamanSparse_fromEdgeSet_forall_iff hIB_G).mp hIB_sp
    have hcard_inter : UA.card + UB.card ≤ U.card + (UA ∩ UB).card := by
      have h1 := Finset.card_union_add_card_inter UA UB
      have hsub : UA ∪ UB ⊆ U :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      omega
    have hinter_sub : UA ∩ UB ⊆ {p, q} := fun x hx ↦
      hinter (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩)
    have hk_le : (UA ∩ UB).card ≤ 2 :=
      (Finset.card_le_card hinter_sub).trans (by rw [Finset.card_pair hpq])
    have hzero : ∀ (F : Finset (Sym2 V)), (F : Set (Sym2 V)) ⊆ Gp.edgeSet →
        ∀ W : Finset V, W.card ≤ 1 → (F.filter fun e ↦ ∀ x ∈ e, x ∈ W).card = 0 := by
      intro F hFG W hW1
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heF, heW⟩ := Finset.mem_filter.mp he
      have hne := Gp.not_isDiag_of_mem_edgeSet (hFG heF)
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : a ≠ b := by simpa using hne
        have h2 := Finset.one_lt_card.mpr ⟨a, heW a (by simp), b, heW b (by simp), hab⟩
        omega
    have hUA2 : 2 ≤ UA.card := by
      by_contra hlt
      have h0 := hzero IA hIA_G UA (by omega)
      by_cases hUB2 : 2 ≤ UB.card
      · have := hIB_sp' UB hUB2
        have : UB.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
        omega
      · have := hzero IB hIB_G UB (by omega); omega
    have hUB2 : 2 ≤ UB.card := by
      by_contra hlt
      have h0 := hzero IB hIB_G UB (by omega)
      have := hIA_sp' UA hUA2
      have : UA.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have hA_le := hIA_sp' UA hUA2
    have hB_le := hIB_sp' UB hUB2
    have hk2 : (UA ∩ UB).card = 2 := by omega
    have heq_pq := Finset.eq_of_subset_of_card_le hinter_sub
      (by rw [Finset.card_pair hpq]; omega)
    have hpUA : p ∈ UA := (Finset.mem_inter.mp (heq_pq.symm ▸ Finset.mem_insert_self p {q})).1
    have hqUA : q ∈ UA :=
      (Finset.mem_inter.mp (heq_pq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    have hpUB : p ∈ UB := (Finset.mem_inter.mp (heq_pq.symm ▸ Finset.mem_insert_self p {q})).2
    have hqUB : q ∈ UB :=
      (Finset.mem_inter.mp (heq_pq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
    have hA_tight : (IA.filter fun e ↦ ∀ x ∈ e, x ∈ UA).card = 2 * UA.card - 3 := by omega
    have hB_tight : (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB).card = 2 * UB.card - 3 := by omega
    have hspan_from_tight : ∀ (I : Finset (Sym2 V)) (F : Set (Sym2 V)) (W : Finset V),
        (I : Set (Sym2 V)) ⊆ F → F ⊆ Gp.edgeSet →
        (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse →
        s(p, q) ∉ F → 2 ≤ W.card → p ∈ W → q ∈ W →
        (I.filter fun e ↦ ∀ x ∈ e, x ∈ W).card = 2 * W.card - 3 →
        M.rk (insert s(p, q) F) = M.rk F := by
      intro I F W hIF hFG hIsp hnotF hW2 hpW hqW htight
      have hIind : M.Indep (I : Set (Sym2 V)) :=
        (indep_rigidityMatroid_two_iff_isLamanSparse (hIF.trans hFG)).mpr hIsp
      have hnot_ind : ¬ M.Indep (insert s(p, q) (I : Set (Sym2 V))) := by
        intro hind
        have hI'G : ((insert s(p, q) I : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Gp.edgeSet := by
          rw [Finset.coe_insert]; exact Set.insert_subset hpq_Gp (hIF.trans hFG)
        have hsp' := (indep_rigidityMatroid_two_iff_isLamanSparse hI'G).mp
          (by rwa [Finset.coe_insert])
        have hle' := (isLamanSparse_fromEdgeSet_forall_iff hI'G).mp hsp' W hW2
        have hnotI : s(p, q) ∉ I := fun hm ↦ hnotF (hIF hm)
        have hpqW : ∀ x ∈ s(p, q), x ∈ W := fun x hx ↦ by
          simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
        have hfilt : ((insert s(p, q) I).filter fun e ↦ ∀ x ∈ e, x ∈ W) =
            insert s(p, q) (I.filter fun e ↦ ∀ x ∈ e, x ∈ W) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (Or.inl ·) (fun hI ↦ Or.inr ⟨hI, h2⟩),
            fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hpqW⟩) (fun ⟨hI, h2⟩ ↦ ⟨Or.inr hI, h2⟩)⟩
        rw [hfilt, Finset.card_insert_of_notMem (fun hm ↦ hnotI (Finset.mem_filter.mp hm).1),
          htight] at hle'
        omega
      have hmem_cl : s(p, q) ∈ M.closure (I : Set (Sym2 V)) := by
        rw [← hIind.notMem_closure_iff_of_notMem (fun hm ↦ hnotF (hIF hm))
          (by rwa [Gp.rigidityMatroid_ground 2])] at hnot_ind
        exact not_not.mp hnot_ind
      have hmem_clF : s(p, q) ∈ M.closure F := M.closure_subset_closure hIF hmem_cl
      have hcl_eq : M.closure (insert s(p, q) F) = M.closure F :=
        M.closure_insert_eq_of_mem_closure hmem_clF
      rw [← M.rk_closure_eq (insert s(p, q) F), hcl_eq, M.rk_closure_eq]
    have hspA := hspan_from_tight IA FA UA hIA_F hFA_G hIA_sp hpq_notFA hUA2 hpUA hqUA hA_tight
    have hspB := hspan_from_tight IB FB UB hIB_F hFB_G hIB_sp hpq_notFB hUB2 hpUB hqUB hB_tight
    -- Swap s(p,q) into a basis IB' of insert s(p,q) FB, then apply Edge-Glue
    have hsing_sp :
        (SimpleGraph.fromEdgeSet (({s(p, q)} : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
      isLamanSparse_fromEdgeSet_of_card_le_three (G := Gp)
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hpq_Gp) (by simp)
    obtain ⟨IB', hpq_IB', hIB'_F, hIB'_sp, hIB'_card⟩ :=
      exists_lamanSparse_basis_superset (G := Gp) (Set.insert_subset hpq_Gp hFB_G)
        (J := {s(p, q)})
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        hsing_sp
    have hpq_mem_IB' : s(p, q) ∈ IB' := hpq_IB' (Finset.mem_singleton_self _)
    have hIB'_er_sub : ((IB'.erase s(p, q) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ FB := by
      intro e he
      obtain ⟨hne, heB'⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp he)
      exact (Set.mem_insert_iff.mp (hIB'_F heB')).resolve_left hne
    have hIB'_B : ∀ e ∈ IB', ∀ u ∈ e, u ∈ B := by
      intro e he u hu
      rcases Set.mem_insert_iff.mp (hIB'_F he) with rfl | heFB
      · simp only [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact (Finset.mem_inter.mp hpUB).2
        · exact (Finset.mem_inter.mp hqUB).2
      · exact hFB_B e heFB u hu
    have hglue_sp := isLamanSparse_edge_glue (G := Gp) hpq hinter hIA_G
      (hIB'_F.trans (Set.insert_subset hpq_Gp hFB_G))
      (fun e he ↦ hFA_A e (hIA_F he)) hIB'_B hIA_sp hIB'_sp hpq_mem_IB'
    have hdisj' : Disjoint IA (IB'.erase s(p, q)) := by
      rw [Finset.disjoint_left]
      intro e heA heB
      have heFB := hIB'_er_sub (Finset.mem_coe.mpr heB)
      have hne := Gp.not_isDiag_of_mem_edgeSet (hIA_G heA)
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : a ≠ b := by simpa using hne
        have ha : a ∈ ({p, q} : Finset V) :=
          hinter (Finset.mem_inter.mpr ⟨hFA_A _ (hIA_F heA) a (by simp), hFB_B _ heFB a (by simp)⟩)
        have hb : b ∈ ({p, q} : Finset V) :=
          hinter (Finset.mem_inter.mpr ⟨hFA_A _ (hIA_F heA) b (by simp), hFB_B _ heFB b (by simp)⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hpq_notFA (hIA_F heA)
        · exact hpq_notFA (Sym2.eq_swap ▸ hIA_F heA)
        · exact hab rfl
    have hle := card_le_rk_of_lamanSparse (G := Gp) (Set.union_subset hFA_G hFB_G)
      (by rw [Finset.coe_union]; exact Set.union_subset_union hIA_F hIB'_er_sub) hglue_sp
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_erase_of_mem hpq_mem_IB',
      hIA_card, hIB'_card] at hle
    have h1 : 1 ≤ M.rk FB := by
      change 1 ≤ (Gp.rigidityMatroid 2).rk FB
      rw [← hspB]
      change 1 ≤ (Gp.rigidityMatroid 2).rk (insert s(p, q) FB)
      rw [← hIB'_card]
      exact Finset.card_pos.mpr ⟨s(p, q), hpq_mem_IB'⟩
    have hspB' : (Gp.rigidityMatroid 2).rk (insert s(p, q) FB) =
        (Gp.rigidityMatroid 2).rk FB := hspB
    refine ⟨hspA, hspB, ?_⟩
    change (Gp.rigidityMatroid 2).rk FA + (Gp.rigidityMatroid 2).rk FB ≤
      (Gp.rigidityMatroid 2).rk (FA ∪ FB) + 1
    change 1 ≤ (Gp.rigidityMatroid 2).rk FB at h1
    omega

/-- **1-Extension Laman Swap Lemma**: if `I` is Laman-sparse on `V \ {v}` containing `s(x, y)`,
where `x, y, z` are neighbors of `v` in `G`, then
`(I.erase s(x, y)) ∪ {s(v, x), s(v, y), s(v, z)}` is Laman-sparse. -/
theorem isLamanSparse_oneExt_swap [DecidableEq V] {G : SimpleGraph V} {v x y z : V}
    {I : Finset (Sym2 V)}
    (hIG : (I : Set (Sym2 V)) ⊆ (G.addEdge x y).edgeSet)
    (hI_notv : ∀ e ∈ I, v ∉ e)
    (hIsp : (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse)
    (hxy_I : s(x, y) ∈ I)
    (hvxG : G.Adj v x) (hvyG : G.Adj v y) (hvzG : G.Adj v z) :
    let D : Finset (Sym2 V) := {s(v, x), s(v, y), s(v, z)}
    (SimpleGraph.fromEdgeSet
      (((I.erase s(x, y) ∪ D : Finset (Sym2 V))) : Set (Sym2 V))).IsLamanSparse := by
  classical
  intro D
  let Gp := G.addEdge x y
  have hGp_le : G ≤ Gp := fun _ _ h ↦ (G.addEdge_adj x y _ _).mpr (Or.inl h)
  have hDG : (D : Set (Sym2 V)) ⊆ Gp.edgeSet := by
    intro e he
    simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact Gp.mem_edgeSet.mpr (hGp_le hvxG)
    · exact Gp.mem_edgeSet.mpr (hGp_le hvyG)
    · exact Gp.mem_edgeSet.mpr (hGp_le hvzG)
  have hUG : (((I.erase s(x, y) ∪ D : Finset (Sym2 V))) : Set (Sym2 V)) ⊆ Gp.edgeSet := by
    rw [Finset.coe_union]
    exact Set.union_subset ((Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hIG) hDG
  rw [isLamanSparse_fromEdgeSet_forall_iff hUG]
  rw [isLamanSparse_fromEdgeSet_forall_iff hIG] at hIsp
  have hD_v : ∀ e ∈ D, v ∈ e := by
    intro e he
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  intro U hU2
  have hdisj : Disjoint ((I.erase s(x, y)).filter fun e ↦ ∀ a ∈ e, a ∈ U)
      (D.filter fun e ↦ ∀ a ∈ e, a ∈ U) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hI_notv e (Finset.mem_of_mem_erase (Finset.mem_filter.mp he1).1)
      (hD_v e (Finset.mem_filter.mp he2).1)
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  by_cases hvU : v ∈ U
  · by_cases hU3 : 3 ≤ U.card
    · let U' := U.erase v
      have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem hvU
      have hU'2 : 2 ≤ U'.card := by omega
      have hI_eq : ((I.erase s(x, y)).filter fun e ↦ ∀ a ∈ e, a ∈ U) =
          (I.filter fun e ↦ ∀ a ∈ e, a ∈ U').erase s(x, y) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_erase, U']
        constructor
        · rintro ⟨⟨hne, heI⟩, heU⟩
          exact ⟨hne, heI, fun a ha ↦ ⟨fun hav ↦ hI_notv e heI (hav ▸ ha), heU a ha⟩⟩
        · rintro ⟨hne, heI, heU'⟩
          exact ⟨⟨hne, heI⟩, fun a ha ↦ (heU' a ha).2⟩
      rw [hI_eq]
      have hIsp' := hIsp U' hU'2
      by_cases hxyU' : x ∈ U' ∧ y ∈ U'
      · have hxy_mem : s(x, y) ∈ I.filter fun e ↦ ∀ a ∈ e, a ∈ U' := by
          refine Finset.mem_filter.mpr ⟨hxy_I, fun a ha ↦ ?_⟩
          simp only [Sym2.mem_iff] at ha
          rcases ha with rfl | rfl <;> [exact hxyU'.1; exact hxyU'.2]
        rw [Finset.card_erase_of_mem hxy_mem]
        have hD3 : (D.filter fun e ↦ ∀ a ∈ e, a ∈ U).card ≤ 3 := by
          refine (Finset.card_filter_le D (fun e ↦ ∀ a ∈ e, a ∈ U)).trans ?_
          dsimp only [D]
          have h1 := Finset.card_insert_le s(v, x) {s(v, y), s(v, z)}
          have h2 := Finset.card_insert_le s(v, y) {s(v, z)}
          simp only [Finset.card_singleton] at h2
          omega
        omega
      · have hD2 : (D.filter fun e ↦ ∀ a ∈ e, a ∈ U).card ≤ 2 := by
          by_cases hxU : x ∈ U
          · have hyU : y ∉ U := fun hy ↦ hxyU'
              ⟨Finset.mem_erase.mpr ⟨hvxG.ne.symm, hxU⟩, Finset.mem_erase.mpr ⟨hvyG.ne.symm, hy⟩⟩
            have hsub : (D.filter fun e ↦ ∀ a ∈ e, a ∈ U) ⊆ {s(v, x), s(v, z)} := by
              intro e he
              obtain ⟨heD, heU⟩ := Finset.mem_filter.mp he
              simp only [D, Finset.mem_insert, Finset.mem_singleton] at heD ⊢
              rcases heD with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact (hyU (heU y (by simp))).elim
              · exact Or.inr rfl
            exact (Finset.card_le_card hsub).trans
              ((Finset.card_insert_le _ _).trans (by simp))
          · have hsub : (D.filter fun e ↦ ∀ a ∈ e, a ∈ U) ⊆ {s(v, y), s(v, z)} := by
              intro e he
              obtain ⟨heD, heU⟩ := Finset.mem_filter.mp he
              simp only [D, Finset.mem_insert, Finset.mem_singleton] at heD ⊢
              rcases heD with rfl | rfl | rfl
              · exact (hxU (heU x (by simp))).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            exact (Finset.card_le_card hsub).trans
              ((Finset.card_insert_le _ _).trans (by simp))
        have her := Finset.card_erase_le (s := I.filter fun e ↦ ∀ a ∈ e, a ∈ U') (a := s(x, y))
        omega
    · have hI0 : ((I.erase s(x, y)).filter fun e ↦ ∀ a ∈ e, a ∈ U).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heI', heU⟩ := Finset.mem_filter.mp he
        have heI := Finset.mem_of_mem_erase heI'
        have hne : ¬ e.IsDiag := Gp.not_isDiag_of_mem_edgeSet (hIG heI)
        induction e using Sym2.inductionOn with
        | _ a b =>
          have hab : a ≠ b := by simpa using hne
          have hav : a ≠ v := fun h ↦ hI_notv _ heI (h ▸ by simp)
          have hbv : b ≠ v := fun h ↦ hI_notv _ heI (h ▸ by simp)
          have hsub3 : ({v, a, b} : Finset V) ⊆ U := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | hwa | hwb
            · exact hvU
            · exact hwa ▸ heU a (by simp)
            · exact hwb ▸ heU b (by simp)
          have hc3 : ({v, a, b} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab]
          have := hc3 ▸ Finset.card_le_card hsub3
          omega
      have hD1 := (isLamanSparse_fromEdgeSet_forall_iff hDG).mp
        (isLamanSparse_fromEdgeSet_star hDG hD_v) U hU2
      omega
  · have hD0 : (D.filter fun e ↦ ∀ a ∈ e, a ∈ U).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact hvU ((Finset.mem_filter.mp he).2 v (hD_v e (Finset.mem_filter.mp he).1))
    rw [hD0, add_zero]
    have hsub : ((I.erase s(x, y)).filter fun e ↦ ∀ a ∈ e, a ∈ U) ⊆
        (I.filter fun e ↦ ∀ a ∈ e, a ∈ U) :=
      Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    exact (Finset.card_le_card hsub).trans (hIsp U hU2)

end LamanRankHelpers

end SimpleGraph
