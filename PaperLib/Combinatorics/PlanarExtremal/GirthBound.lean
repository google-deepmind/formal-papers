module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Topology.Path.Arc
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Topology.ConnectedComponents

/-!
# Euler Planar Girth Edge Bounds

Develops the general Euler planar girth edge bound $(g - 2) |E(G)| \le g (|V(G)| - 2)$ for all
$g \ge 3$ on finite topologically planar simple graphs, in cycle-length lower bound, girth
equality, real-division, and extended-girth (`egirth`) formulations, together with sharp
attainment and junk-value witnesses.

## Main declarations

* `SimpleGraph.IsTopologicallyPlanar.mul_ncard_edgeSet_le_of_forall_isCycle_length`,
  `SimpleGraph.IsTopologicallyPlanar.mul_ncard_edgeSet_le_of_girth_eq`,
  `SimpleGraph.IsTopologicallyPlanar.ncard_edgeSet_le_div_of_girth_eq`,
  `SimpleGraph.IsTopologicallyPlanar.mul_ncard_edgeSet_le_of_le_egirth`:
  sharp Euler planar edge bounds for arbitrary girth lower bounds $g \ge 3$.
* `SimpleGraph.girth_bound_eq_cycleGraph`,
  `SimpleGraph.girth_eq_zero_and_not_mul_ncard_edgeSet_le_completeGraph_fin2`:
  positive attainment witness on `cycleGraph g` and sharpness/junk-value witness on $K_2$.

## References

* Daniel W. Cranston, Bernard Lidický, Xiaonan Liu, Abhinav Shantanam, *Planar Tur\'{a}n Numbers
  of Cycles: A Counterexample*, arXiv:2110.02043 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Set Topology

/-! ### 1. Euler's Planar Girth Edge Bound (`g ≥ 3`) -/

section PlanarGirthBound

variable {V : Type*}

private lemma length_le_natCard_of_isCycle [Finite V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) : c.length ≤ Nat.card V :=
  HasCycleOfLength.le_natCard ⟨v, c, hc, rfl⟩

private lemma bridgeless_girth_bound [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hconn : G.Connected) (hnot_acyc : ¬ G.IsAcyclic)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) {g : ℕ} (hg : 3 ≤ g)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → g ≤ c.length) :
    (g - 2) * G.edgeSet.ncard ≤ g * (Nat.card V - 2) := by
  classical
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  let D := planarDrawingSet G ν γ
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hF_fin : Finite (ConnectedComponents ↥Dᶜ) := hD.finite_connectedComponents_compl
  have hEuler : Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) = G.edgeSet.ncard + 2 := by
    have h1 : Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) =
        G.edgeSet.ncard + 1 + Nat.card G.ConnectedComponent := hD.euler_formula
    have hc : Nat.card G.ConnectedComponent = 1 :=
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
    omega
  have hV_le_E : Nat.card V ≤ G.edgeSet.ncard := by
    have h1 := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at h1
    by_contra hlt
    have hEq : Nat.card G.edgeSet + 1 = Nat.card V := by
      rw [Nat.card_coe_set_eq]; omega
    exact hnot_acyc ((SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hEq⟩).isAcyclic)
  have hF_ge_two : 2 ≤ Nat.card (ConnectedComponents ↥Dᶜ) := by omega
  let _ : Fintype (ConnectedComponents ↥Dᶜ) := Fintype.ofFinite _
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let Inc : ConnectedComponents ↥Dᶜ → G.edgeSet → Prop :=
    fun f e ↦ (edgeInterior γ e.val ∩ frontier (faceSet D f)).Nonempty
  have hedge_deg : ∀ e : G.edgeSet, (Finset.univ.filter fun f ↦ Inc f e).card = 2 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨f₁, f₂, hne, _, hinc⟩ := hD.cycle_edge_faces he (hbr s(u, v) he)
    have hset : (Finset.univ.filter fun f ↦ Inc f ⟨s(u, v), he⟩) = {f₁, f₂} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Inc]
      exact hinc f
    rw [hset, Finset.card_pair hne]
  have hface_cycle : ∀ f : ConnectedComponents ↥Dᶜ,
      ∃ (H : SimpleGraph V) (_ : H ≤ G) (v : V) (c : H.Walk v v),
        c.IsCycle ∧ c.length ≤ (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card := by
    intro f
    let Ef : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, Inc f ⟨e, he⟩}
    let H : SimpleGraph V := G.deleteEdges (G.edgeSet \ Ef)
    have hH_le : H ≤ G := deleteEdges_le _
    have hH_edges : H.edgeSet = Ef := by
      rw [edgeSet_deleteEdges]
      refine sdiff_sdiff_eq_self fun e ⟨he, _⟩ ↦ he
    let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h' ↦ γ (hH_le h')
    have hDH : H.IsPlanarDrawing ν γH := hD.mono hH_le
    have hfr_sub : frontier (faceSet D f) ⊆ planarDrawingSet H ν γH := by
      intro z hz
      have hzD : z ∈ D := frontier_faceSet_subset hD_closed f hz
      rw [mem_planarDrawingSet_iff] at hzD ⊢
      rcases hzD with hv | ⟨a, b, hab, hz_ab⟩
      · exact Or.inl hv
      · by_cases hza : z = ν a
        · exact Or.inl ⟨a, hza.symm⟩
        · by_cases hzb : z = ν b
          · exact Or.inl ⟨b, hzb.symm⟩
          · have hzioo : z ∈ γ hab '' Ioo (0 : unitInterval) 1 := by
              rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc hab)]
              exact ⟨hz_ab, fun hm ↦ hm.elim hza hzb⟩
            have hinc_ab : Inc f ⟨s(a, b), hab⟩ :=
              ⟨z, (hD.edgeInterior_mk hab).symm ▸ hzioo, hz⟩
            have hH_adj : H.Adj a b := by
              change s(a, b) ∈ H.edgeSet
              rw [hH_edges]
              exact ⟨hab, hinc_ab⟩
            exact Or.inr ⟨a, b, hH_adj, hz_ab⟩
    have hH_not_acyc : ¬ H.IsAcyclic := by
      intro hacyc
      have hH_euler := hDH.euler_formula
      have hH_forest := hacyc.ncard_edgeSet_add_card_connectedComponent
      have hFH_one : Nat.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) = 1 := by omega
      have hFH_sub : Subsingleton (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
        (Nat.card_eq_one_iff_unique.mp hFH_one).1
      obtain ⟨f', hf'⟩ : ∃ f' : ConnectedComponents ↥Dᶜ, f' ≠ f := by
        have hnt : Nontrivial (ConnectedComponents ↥Dᶜ) := by
          rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; omega
        exact exists_ne f
      obtain ⟨x, hx⟩ := nonempty_faceSet f
      obtain ⟨y, hy⟩ := nonempty_faceSet f'
      have hcompl_sub : Dᶜ ⊆ (planarDrawingSet H ν γH)ᶜ :=
        compl_subset_compl.mpr (planarDrawingSet_mono hH_le)
      have hxH : x ∈ (planarDrawingSet H ν γH)ᶜ := hcompl_sub (faceSet_subset_compl f hx)
      have hyH : y ∈ (planarDrawingSet H ν γH)ᶜ := hcompl_sub (faceSet_subset_compl f' hy)
      have hcomp_eq : connectedComponentIn (planarDrawingSet H ν γH)ᶜ x =
          connectedComponentIn (planarDrawingSet H ν γH)ᶜ y :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxH hyH).mp
          (Subsingleton.elim _ _)
      have hy_in_comp : y ∈ connectedComponentIn (planarDrawingSet H ν γH)ᶜ x :=
        hcomp_eq ▸ mem_connectedComponentIn hyH
      have hcomp_sub_f : connectedComponentIn (planarDrawingSet H ν γH)ᶜ x ⊆ faceSet D f := by
        refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
          (isOpen_faceSet hD_closed f) ⟨x, mem_connectedComponentIn hxH, hx⟩ ?_
        intro z ⟨hzcl, hzcomp⟩
        rw [closure_eq_self_union_frontier] at hzcl
        rcases hzcl with hzf | hzfr
        · exact hzf
        · exact (connectedComponentIn_subset _ _ hzcomp (hfr_sub hzfr)).elim
      have hy_in_f : y ∈ faceSet D f := hcomp_sub_f hy_in_comp
      obtain ⟨xf, hxf, rfl, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
      obtain ⟨xf', hxf', rfl, hf'eq⟩ := exists_faceSet_eq_connectedComponentIn f'
      rw [hfeq] at hy_in_f
      rw [hf'eq] at hy
      exact hf' (faceSet_injective (by
        rw [hfeq, hf'eq]
        exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy_in_f).symm))
    obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hH_not_acyc
    refine ⟨H, hH_le, v, c, hc, ?_⟩
    have hcard_c : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
    rw [← hcard_c]
    have hsub_fin : c.edges.toFinset ⊆
        (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).image Subtype.val := by
      intro e he
      rw [List.mem_toFinset] at he
      have heH : e ∈ H.edgeSet := c.edges_subset_edgeSet he
      rw [hH_edges] at heH
      obtain ⟨heG, hinc⟩ := heH
      exact Finset.mem_image.mpr ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
    exact (Finset.card_le_card hsub_fin).trans Finset.card_image_le
  have hdouble :
      ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card =
        2 * G.edgeSet.ncard := by
    have hcomm :
        ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card =
          ∑ e : G.edgeSet, (Finset.univ.filter fun f : ConnectedComponents ↥Dᶜ ↦ Inc f e).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    simp only [hedge_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum : ∑ _f : ConnectedComponents ↥Dᶜ, g ≤
      ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card :=
    Finset.sum_le_sum fun f _ ↦ by
      obtain ⟨H, hH_le, v, c, hc, hle⟩ := hface_cycle f
      have hcG : (c.mapLe hH_le).IsCycle := hc.mapLe hH_le
      have hlen : g ≤ c.length := by simpa using hcyc v (c.mapLe hH_le) hcG
      exact hlen.trans hle
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    hdouble, mul_comm] at hsum
  have hV_ge_3 : 3 ≤ Nat.card V := by
    obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
    exact hg.trans ((hcyc v c hc).trans (length_le_natCard_of_isCycle hc))
  zify [(by omega : 2 ≤ g), (by omega : 2 ≤ Nat.card V)] at hEuler hsum ⊢
  nlinarith

private lemma ncard_edgeSet_partition [Finite V] {H : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ S ↔ b ∈ S)) :
    H.edgeSet.ncard = (H.induce S).edgeSet.ncard + (H.induce Sᶜ).edgeSet.ncard := by
  let ES : Set (Sym2 V) := {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ S}
  let ESc : Set (Sym2 V) := {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ Sᶜ}
  have hunion : ES ∪ ESc = H.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_union, mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff, mem_compl_iff, ES, ESc]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hab
      by_cases ha : a ∈ S
      · left; exact ⟨hab, fun x hx ↦ hx.elim (fun h ↦ h ▸ ha) fun h ↦ h ▸ (hS hab).mp ha⟩
      · right; exact ⟨hab, fun x hx ↦
          hx.elim (fun h ↦ h ▸ ha) fun h hb ↦ ha ((hS hab).mpr (h ▸ hb))⟩
  have hdisj : Disjoint ES ESc := by
    refine Set.disjoint_left.mpr fun e h1 h2 ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    exact h2.2 a (Sym2.mem_mk_left a b) (h1.2 a (Sym2.mem_mk_left a b))
  have hcard_eq : ∀ (T : Set V), (H.induce T).edgeSet.ncard =
      ({e ∈ H.edgeSet | ∀ x ∈ e, x ∈ T} : Set (Sym2 V)).ncard := by
    intro T
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    let f : (H.induce T).edgeSet → {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ T} := fun ⟨e, he⟩ ↦
      ⟨Sym2.map Subtype.val e, by
        induction e using Sym2.ind with | _ a b =>
        refine ⟨he, fun x hx ↦ ?_⟩
        obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
        exact y.property⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ hEq ↦ Subtype.ext ?_, fun ⟨e, heH, heT⟩ ↦ ?_⟩
      · exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq)
      · induction e using Sym2.ind with | _ a b =>
        have ha : a ∈ T := heT a (Sym2.mem_mk_left a b)
        have hb : b ∈ T := heT b (Sym2.mem_mk_right a b)
        exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), heH⟩, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite ES) (Set.toFinite ESc),
    hcard_eq S, hcard_eq Sᶜ]

private lemma isAcyclic_of_forall_adj_cross_le_one {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).IsAcyclic) (hSc : (G.induce Sᶜ).IsAcyclic)
    (hcross : ∀ ⦃a₁ b₁ a₂ b₂ : V⦄, a₁ ∈ S → b₁ ∉ S → a₂ ∈ S → b₂ ∉ S →
      G.Adj a₁ b₁ → G.Adj a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    G.IsAcyclic := by
  intro v c hc
  by_cases hallS : ∀ x ∈ c.support, x ∈ S
  · exact hS (c.induce S hallS)
      (Walk.IsCycle.of_map (f := (Embedding.induce S).toHom) (by rwa [c.map_induce hallS]))
  · by_cases hallSc : ∀ x ∈ c.support, x ∈ Sᶜ
    · exact hSc (c.induce Sᶜ hallSc)
        (Walk.IsCycle.of_map (f := (Embedding.induce Sᶜ).toHom) (by rwa [c.map_induce hallSc]))
    · classical
      push Not at hallS hallSc
      obtain ⟨x, hx_mem, hxS⟩ := hallSc
      replace hxS : x ∈ S := not_not.mp hxS
      obtain ⟨y, hy_mem, hySc⟩ := hallS
      let c' := c.rotate x hx_mem
      have hc' : c'.IsCycle := hc.rotate hx_mem
      have hy_mem' : y ∈ c'.support := (c.mem_support_rotate_iff x hx_mem).mpr hy_mem
      let p : G.Walk x y := c'.takeUntil y hy_mem'
      let q : G.Walk y x := c'.dropUntil y hy_mem'
      obtain ⟨d₁, hd₁_mem, hd₁S, hd₁Sc⟩ := p.exists_boundary_dart S hxS hySc
      obtain ⟨d₂, hd₂_mem, hd₂Sc, hd₂S⟩ :=
        q.exists_boundary_dart Sᶜ hySc (fun h ↦ h hxS)
      replace hd₂S : d₂.snd ∈ S := not_not.mp hd₂S
      obtain ⟨ha_eq, hb_eq⟩ := hcross hd₁S hd₁Sc hd₂S hd₂Sc d₁.adj d₂.adj.symm
      have hedge_eq : d₁.edge = d₂.edge := by
        simp only [ ← Dart.sym2Mk_fst_snd, ha_eq, hb_eq, Sym2.eq_swap]
      have hp_edges : d₁.edge ∈ p.edges := List.mem_map_of_mem hd₁_mem
      have hq_edges : d₂.edge ∈ q.edges := List.mem_map_of_mem hd₂_mem
      have hdisj := hc'.isTrail.disjoint_edges_takeUntil_dropUntil hy_mem'
      exact hdisj hp_edges (hedge_eq ▸ hq_edges)

private lemma mul_ncard_edgeSet_le_aux (g : ℕ) (hg : 3 ≤ g) :
    ∀ (n : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → g ≤ n → G.IsTopologicallyPlanar →
      (∀ (v : V) (c : G.Walk v v), c.IsCycle → g ≤ c.length) →
      (g - 2) * G.edgeSet.ncard ≤ g * (n - 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hgn hG hcyc
    have hneV : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
    by_cases hacyc : G.IsAcyclic
    · have hforest : G.edgeSet.ncard + 1 ≤ n := hcard ▸ hacyc.ncard_edgeSet_add_one_le_card
      have hmul : (g - 2) * G.edgeSet.ncard ≤ (g - 2) * (n - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hrhs : (g - 2) * (n - 1) ≤ g * (n - 2) := by
        zify [hg, (by omega : 2 ≤ g), (by omega : 1 ≤ n), (by omega : 2 ≤ n)]
        nlinarith
      exact hmul.trans hrhs
    · have hsplit : ∀ (S : Set V) (k : ℕ), S.Nonempty → Sᶜ.Nonempty → k ≤ 1 →
          (∀ ⦃a₁ b₁ a₂ b₂ : V⦄, a₁ ∈ S → b₁ ∉ S → a₂ ∈ S → b₂ ∉ S →
            G.Adj a₁ b₁ → G.Adj a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) →
          G.edgeSet.ncard = (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + k →
          (g - 2) * G.edgeSet.ncard ≤ g * (n - 2) := by
        intro S k hSne hScne hk hcross hedge
        have hsumV : Nat.card S + Nat.card (Sᶜ : Set V) = n := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hcard]
          exact Set.ncard_add_ncard_compl S
        have hS_pos : 0 < Nat.card S := by
          rw [Nat.card_coe_set_eq]
          exact (Set.ncard_pos (Set.toFinite S)).mpr hSne
        have hSc_pos : 0 < Nat.card (Sᶜ : Set V) := by
          rw [Nat.card_coe_set_eq]
          exact (Set.ncard_pos (Set.toFinite Sᶜ)).mpr hScne
        have hS_lt : Nat.card S < n := by omega
        have hSc_lt : Nat.card (Sᶜ : Set V) < n := by omega
        have hcyc_ind : ∀ (T : Set V) (v : T) (c : (G.induce T).Walk v v),
            c.IsCycle → g ≤ c.length := fun T v c hc ↦ by
          rw [← c.length_map (Embedding.induce T).toHom]
          exact hcyc v.val _ (hc.map Subtype.val_injective)
        have hacyc_small : ∀ (T : Set V), Nat.card T < g → (G.induce T).IsAcyclic := by
          intro T hlt v c hc
          have h1 : g ≤ c.length := hcyc_ind T v c hc
          have h2 : c.length ≤ Nat.card T := length_le_natCard_of_isCycle hc
          omega
        by_cases hSg : g ≤ Nat.card S <;> by_cases hScg : g ≤ Nat.card (Sᶜ : Set V)
        · have b1 := ih (Nat.card S) hS_lt rfl hSg (hG.induce S) (hcyc_ind S)
          have b2 := ih (Nat.card (Sᶜ : Set V)) hSc_lt rfl hScg (hG.induce Sᶜ) (hcyc_ind Sᶜ)
          zify [(by omega : 2 ≤ g), (by omega : 2 ≤ Nat.card S),
            (by omega : 2 ≤ Nat.card (Sᶜ : Set V)), (by omega : 2 ≤ n)] at b1 b2 hsumV hk hg ⊢
          rw [hedge]; push_cast; nlinarith
        · have b1 := ih (Nat.card S) hS_lt rfl hSg (hG.induce S) (hcyc_ind S)
          have _ : Nonempty (Sᶜ : Set V) := hScne.to_subtype
          have b2 := (hacyc_small Sᶜ (by omega)).ncard_edgeSet_add_one_le_card
          zify [(by omega : 2 ≤ g), (by omega : 2 ≤ Nat.card S),
            (by omega : 2 ≤ n)] at b1 b2 hsumV hk hg ⊢
          rw [hedge]; push_cast; nlinarith
        · have b2 := ih (Nat.card (Sᶜ : Set V)) hSc_lt rfl hScg (hG.induce Sᶜ) (hcyc_ind Sᶜ)
          have _ : Nonempty S := hSne.to_subtype
          have b1 := (hacyc_small S (by omega)).ncard_edgeSet_add_one_le_card
          zify [(by omega : 2 ≤ g), (by omega : 2 ≤ Nat.card (Sᶜ : Set V)),
            (by omega : 2 ≤ n)] at b1 b2 hsumV hk hg ⊢
          rw [hedge]; push_cast; nlinarith
        · exact (hacyc (isAcyclic_of_forall_adj_cross_le_one
            (hacyc_small S (by omega)) (hacyc_small Sᶜ (by omega)) hcross)).elim
      by_cases hconn : G.Connected
      · by_cases hbr : ∃ e ∈ G.edgeSet, G.IsBridge e
        · obtain ⟨e, he, hbe⟩ := hbr
          induction e using Sym2.ind with | _ u v =>
          let H := G.deleteEdges {s(u, v)}
          let S : Set V := {w : V | H.Reachable u w}
          have hnot_reach : ¬ H.Reachable u v := (isBridge_iff (G := G)).mp hbe
          have hS_closed : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ S ↔ b ∈ S) := fun _ _ hab ↦
            ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
          have hHS : H.induce S = G.induce S := by
            ext ⟨a, ha⟩ ⟨b, hb⟩
            simp only [induce_adj, H, deleteEdges_adj, mem_singleton_iff, and_iff_left_iff_imp]
            intro _ heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot_reach hb
            · exact hnot_reach ha
          have hHSc : H.induce Sᶜ = G.induce Sᶜ := by
            ext ⟨a, ha⟩ ⟨b, hb⟩
            simp only [induce_adj, H, deleteEdges_adj, mem_singleton_iff, and_iff_left_iff_imp]
            intro _ heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ha (SimpleGraph.Reachable.refl _)
            · exact hb (SimpleGraph.Reachable.refl _)
          have hedge : G.edgeSet.ncard =
              (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + 1 := by
            have h1 : H.edgeSet = G.edgeSet \ {s(u, v)} := edgeSet_deleteEdges {s(u, v)}
            have h2 := Set.ncard_sdiff_singleton_add_one he (Set.toFinite G.edgeSet)
            rwa [← h1, ncard_edgeSet_partition hS_closed, hHS, hHSc, eq_comm] at h2
          have hcross : ∀ ⦃a₁ b₁ a₂ b₂ : V⦄, a₁ ∈ S → b₁ ∉ S → a₂ ∈ S → b₂ ∉ S →
              G.Adj a₁ b₁ → G.Adj a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
            intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hadj₁ hadj₂
            have he₁ : s(a₁, b₁) = s(u, v) := by
              by_contra hne₁
              exact hb₁ (ha₁.trans (deleteEdges_adj.mpr ⟨hadj₁, hne₁⟩).reachable)
            have he₂ : s(a₂, b₂) = s(u, v) := by
              by_contra hne₂
              exact hb₂ (ha₂.trans (deleteEdges_adj.mpr ⟨hadj₂, hne₂⟩).reachable)
            rcases Sym2.eq_iff.mp he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases Sym2.eq_iff.mp he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact (hnot_reach ha₂).elim
            · exact (hnot_reach ha₁).elim
          exact hsplit S 1 ⟨u, SimpleGraph.Reachable.refl u⟩ ⟨v, hnot_reach⟩ le_rfl hcross hedge
        · push Not at hbr
          exact hcard ▸ bridgeless_girth_bound hG hconn hacyc hbr hg hcyc
      · obtain ⟨v₀⟩ := hneV
        let S : Set V := {w : V | G.Reachable v₀ w}
        have hScne : Sᶜ.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
          refine hconn (@SimpleGraph.Connected.mk _ G (fun a b ↦ ?_) ⟨v₀⟩)
          have ha : G.Reachable v₀ a := by change a ∈ S; rw [hempty]; trivial
          have hb : G.Reachable v₀ b := by change b ∈ S; rw [hempty]; trivial
          exact ha.symm.trans hb
        have hS_closed : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ S ↔ b ∈ S) := fun _ _ hab ↦
          ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
        have hedge : G.edgeSet.ncard =
            (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + 0 := by
          rw [add_zero]; exact ncard_edgeSet_partition hS_closed
        exact hsplit S 0 ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ hScne (Nat.zero_le 1)
          (fun _ _ _ _ ha₁ hb₁ _ _ hadj₁ _ ↦ (hb₁ ((hS_closed hadj₁).mp ha₁)).elim) hedge

/-- **Euler's Planar Girth Edge Bound** (cycle-length lower bound form): if `G` is a finite
topologically planar simple graph on at least `g ≥ 3` vertices and every cycle in `G` has length
at least `g`, then `(g - 2) * |E(G)| ≤ g * (|V(G)| - 2)`. -/
theorem IsTopologicallyPlanar.mul_ncard_edgeSet_le_of_forall_isCycle_length [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) {g : ℕ} (hg : 3 ≤ g)
    (hcard : g ≤ Nat.card V) (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → g ≤ c.length) :
    (g - 2) * G.edgeSet.ncard ≤ g * (Nat.card V - 2) :=
  mul_ncard_edgeSet_le_aux g hg (Nat.card V) rfl hcard hG hcyc

/-- **Euler's Planar Girth Edge Bound** (`girth` equality form): if `G` is a finite topologically
planar simple graph of girth `G.girth = g` with `3 ≤ g`, then
`(g - 2) * |E(G)| ≤ g * (|V(G)| - 2)`. -/
theorem IsTopologicallyPlanar.mul_ncard_edgeSet_le_of_girth_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {g : ℕ} (hg : 3 ≤ g) (hgirth : G.girth = g) :
    (g - 2) * G.edgeSet.ncard ≤ g * (Nat.card V - 2) := by
  have hnot_acyc : ¬ G.IsAcyclic := by
    rw [← girth_eq_zero]
    omega
  obtain ⟨v, c, hc, hlen⟩ := exists_girth_eq_length.mpr hnot_acyc
  have hcard : g ≤ Nat.card V := by
    rw [← hgirth, hlen]
    exact length_le_natCard_of_isCycle hc
  exact hG.mul_ncard_edgeSet_le_of_forall_isCycle_length hg hcard fun u w hw ↦
    hgirth ▸ hw.girth_le_length

/-- Real-division formulation of Euler's planar girth edge bound: if `G` is a finite topologically
planar simple graph with `3 ≤ g` and `G.girth = g`, then
`|E(G)| ≤ (g / (g - 2)) * (|V(G)| - 2)`. -/
theorem IsTopologicallyPlanar.ncard_edgeSet_le_div_of_girth_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {g : ℕ} (hg : 3 ≤ g) (hgirth : G.girth = g) :
    (G.edgeSet.ncard : ℝ) ≤ (g : ℝ) / ((g : ℝ) - 2) * ((Nat.card V : ℝ) - 2) := by
  have hnot_acyc : ¬ G.IsAcyclic := by
    rw [← girth_eq_zero]
    omega
  obtain ⟨v, c, hc, hlen⟩ := exists_girth_eq_length.mpr hnot_acyc
  have hcard : g ≤ Nat.card V := by
    rw [← hgirth, hlen]
    exact length_le_natCard_of_isCycle hc
  have hnat := hG.mul_ncard_edgeSet_le_of_girth_eq hg hgirth
  have hreal : (((g - 2) * G.edgeSet.ncard : ℕ) : ℝ) ≤ ((g * (Nat.card V - 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ g),
    Nat.cast_sub (by omega : 2 ≤ Nat.card V)] at hreal
  have hg_pos : (0 : ℝ) < (g : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos, mul_comm]
  exact hreal

/-- Extended-girth (`egirth`) formulation of Euler's planar girth edge bound: if `G` is a finite
topologically planar simple graph with `3 ≤ g ≤ Nat.card V` and `(g : ℕ∞) ≤ G.egirth`, then
`(g - 2) * |E(G)| ≤ g * (|V(G)| - 2)`. -/
theorem IsTopologicallyPlanar.mul_ncard_edgeSet_le_of_le_egirth [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {g : ℕ} (hg : 3 ≤ g) (hcard : g ≤ Nat.card V)
    (heg : (g : ℕ∞) ≤ G.egirth) :
    (g - 2) * G.edgeSet.ncard ≤ g * (Nat.card V - 2) :=
  hG.mul_ncard_edgeSet_le_of_forall_isCycle_length hg hcard fun _ _ hc ↦
    Nat.cast_le.mp (heg.trans hc.egirth_le_length)

/-- Positive attainment witness: for every `g ≥ 3`, the planar cycle graph `cycleGraph g` on
`Fin g` has girth `g` and satisfies `(g - 2) * |E(C_g)| = g * (g - 2) = g * (|V(C_g)| - 2)`. -/
theorem girth_bound_eq_cycleGraph {g : ℕ} (hg : 3 ≤ g) :
    (cycleGraph g).IsTopologicallyPlanar ∧
      (cycleGraph g).girth = g ∧
      (g - 2) * (cycleGraph g).edgeSet.ncard = g * (Nat.card (Fin g) - 2) := by
  refine ⟨isTopologicallyPlanar_cycleGraph g, girth_cycleGraph_of_three_le hg, ?_⟩
  rw [← (cycleGraph g).coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cycleGraph hg,
    Nat.card_fin, mul_comm]

/-- Sharpness and junk-value guard witness: the acyclic planar complete graph $K_2$ on `Fin 2` has
junk girth `0`, `1` edge, and `2` vertices, violating `(g - 2) * |E| ≤ g * (|V| - 2)` at `g = 6`
(`4 * 1 > 6 * 0`), which justifies the `g ≤ Nat.card V` / `G.girth = g` hypothesis. -/
theorem girth_eq_zero_and_not_mul_ncard_edgeSet_le_completeGraph_fin2 :
    (completeGraph (Fin 2)).IsTopologicallyPlanar ∧
      (completeGraph (Fin 2)).girth = 0 ∧
      ¬ (6 - 2) * (completeGraph (Fin 2)).edgeSet.ncard ≤ 6 * (Nat.card (Fin 2) - 2) := by
  refine ⟨isTopologicallyPlanar_of_card_le_four (completeGraph (Fin 2)) (by simp),
    (IsAcyclic.of_card_le_two (by simp)).girth_eq_zero, ?_⟩
  rw [← (completeGraph (Fin 2)).coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]
  have hedge : (completeGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [hedge]
  omega

end PlanarGirthBound

end SimpleGraph
