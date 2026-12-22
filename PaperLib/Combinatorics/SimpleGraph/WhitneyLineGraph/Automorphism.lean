/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.WhitneyLineGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.WhitneyLineGraph.Lifting
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Whitney's Full Automorphism Theorem and Sharpness Witnesses

This module assembles connected Whitney lifting across connected components to establish,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
Whitney's full line-graph automorphism theorem for finite simple graphs, its specialization to
connected graphs on at least `5` vertices, and sharpness witnesses for every excluded exceptional
configuration.

## Main definitions

- `SimpleGraph.Iso.lineGraphMulEquiv`: canonical group isomorphism
  `(G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph)` for finite exception-free simple graphs `G`.
- `SimpleGraph.Iso.lineGraphMulEquivOfConnected`: specialization of `Iso.lineGraphMulEquiv` to
  connected finite simple graphs on at least `5` vertices.

## Main results

- `SimpleGraph.surjective_lineGraphHom_of_no_exceptions`,
  `SimpleGraph.bijective_lineGraphHom_of_no_exceptions`, `SimpleGraph.Iso.lineGraphMulEquiv_apply`,
  `SimpleGraph.Iso.coe_lineGraphMulEquiv`: surjectivity, bijectivity, and evaluation lemmas for
  `Iso.lineGraphHom` on finite graphs avoiding `K_2`, `K_4`, `diamondGraph`, `panGraph 3`,
  multiple isolated vertices, and simultaneous `K_3` and `K_{1,3}` components.
- `SimpleGraph.bijective_lineGraphHom_of_connected`,
  `SimpleGraph.Iso.lineGraphMulEquivOfConnected_apply`,
  `SimpleGraph.Iso.coe_lineGraphMulEquivOfConnected`: connected five-vertex specialization.
- `SimpleGraph.bijective_lineGraphHom_cycleGraph_five`,
  `SimpleGraph.nontrivial_aut_cycleGraph_five`: positive witness on `cycleGraph 5`.
- `SimpleGraph.not_injective_lineGraphHom_top_fin_two`,
  `SimpleGraph.not_injective_lineGraphHom_bot_fin_two`,
  `SimpleGraph.not_surjective_lineGraphHom_top_fin_four`,
  `SimpleGraph.not_surjective_lineGraphHom_diamondGraph`,
  `SimpleGraph.not_surjective_lineGraphHom_panGraph_three`,
  `SimpleGraph.not_surjective_lineGraphHom_top_fin_three_sum_star_four`: sharpness counterexamples
  for every excluded configuration.

## References

- H. Whitney, *Congruent Graphs and the Connectivity of Graphs*, Amer. J. Math. **54** (1932),
  150–168, `doi:10.2307/2371086`.
- F. Harary and C. St. J. A. Nash-Williams, *On Eulerian and Hamiltonian Graphs and Line Graphs*,
  Canad. Math. Bull. **8** (1965), 701–709, `doi:10.4153/cmb-1965-051-3`.
- H. A. Jung, *Zu einem Isomorphiesatz von H. Whitney für Graphen*, Math. Ann. **164** (1966),
  270–271, `doi:10.1007/bf01360250`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Vol. 244,
  Springer, 2008, `doi:10.1007/978-1-84628-970-5`.
- L. W. Beineke and J. S. Bagga, *Line Graphs and Line Digraphs*, Springer, 2021,
  `doi:10.1007/978-3-030-81386-4`.

## Tags

simple graph, line graph, Whitney theorem, automorphism group
-/

public section

namespace SimpleGraph

/-! ### 1. Component Assembly and Full Whitney Automorphism Theorem -/

section WhitneyAutomorphism

private def componentEdgeToEdge {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet) : G.edgeSet :=
  ⟨e.val.map Subtype.val, by rcases e with ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huv⟩; exact huv⟩

private lemma componentEdgeToEdge_injective {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) : Function.Injective (componentEdgeToEdge G c) := fun _ _ hEq ↦
  Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq))

private lemma componentEdgeToEdge_adj_iff {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (e₁ e₂ : c.toSimpleGraph.edgeSet) :
    G.lineGraph.Adj (componentEdgeToEdge G c e₁) (componentEdgeToEdge G c e₂) ↔
      c.toSimpleGraph.lineGraph.Adj e₁ e₂ := by
  rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists,
    (componentEdgeToEdge_injective G c).ne_iff]
  refine and_congr Iff.rfl ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ?_, fun ⟨u, hu₁, hu₂⟩ ↦ ?_⟩
  · obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp hv₁
    obtain ⟨u₂, hu₂, hu_eq⟩ := Sym2.mem_map.mp hv₂
    exact ⟨u₁, hu₁, (Subtype.ext hu_eq.symm) ▸ hu₂⟩
  · exact ⟨u.val, Sym2.mem_map.mpr ⟨u, hu₁, rfl⟩, Sym2.mem_map.mpr ⟨u, hu₂, rfl⟩⟩

private def compOf {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) : G.ConnectedComponent :=
  (G.edgeSetEquivSigmaConnectedComponent e).1

private lemma compOf_componentEdgeToEdge {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (e : c.toSimpleGraph.edgeSet) :
    compOf G (componentEdgeToEdge G c e) = c := by
  have h1 : G.edgeSetEquivSigmaConnectedComponent.symm ⟨c, e⟩ = componentEdgeToEdge G c e := rfl
  have h2 : G.edgeSetEquivSigmaConnectedComponent (componentEdgeToEdge G c e) = ⟨c, e⟩ := by
    rw [← h1, G.edgeSetEquivSigmaConnectedComponent.apply_symm_apply]
  exact congrArg Sigma.fst h2

private lemma mem_supp_of_compOf_eq {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {c : G.ConnectedComponent} (hc : compOf G e = c) {v : V} (hv : v ∈ e.val) : v ∈ c.supp := by
  have hsymm := G.edgeSetEquivSigmaConnectedComponent.symm_apply_apply e
  rcases hEq : G.edgeSetEquivSigmaConnectedComponent e with ⟨c', e'⟩
  have he_eq : e = componentEdgeToEdge G c' e' :=
    hsymm.symm.trans (congrArg G.edgeSetEquivSigmaConnectedComponent.symm hEq)
  have hc' : c' = c := by simpa [compOf, hEq] using hc
  obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp (he_eq ▸ hv : v ∈ (componentEdgeToEdge G c' e').val)
  exact hc' ▸ hw ▸ w.property

private lemma compOf_eq_of_mem_supp {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {c : G.ConnectedComponent} {v : V} (hv_e : v ∈ e.val) (hv_c : v ∈ c.supp) :
    compOf G e = c :=
  ConnectedComponent.eq_of_common_vertex (mem_supp_of_compOf_eq rfl hv_e) hv_c

private noncomputable def toVertSub {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (v : V) : c.supp := by
  classical
  exact if hv : v ∈ c.supp then ⟨v, hv⟩ else ⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩

private lemma toVertSub_val_of_mem {V : Type*} {G : SimpleGraph V} (c : G.ConnectedComponent)
    {v : V} (hv : v ∈ c.supp) : (toVertSub c v).val = v := by
  simp [toVertSub, hv]

private noncomputable def edgeToComponentEdge {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (e : G.edgeSet) (he : compOf G e = c) :
    c.toSimpleGraph.edgeSet :=
  ⟨e.val.map (toVertSub c), by
    rcases e with ⟨e, huv⟩
    induction e using Sym2.ind with | _ u v =>
    have hu := mem_supp_of_compOf_eq he (Sym2.mem_mk_left u v)
    have hv := mem_supp_of_compOf_eq he (Sym2.mem_mk_right u v)
    change G.Adj (toVertSub c u).val (toVertSub c v).val
    rw [toVertSub_val_of_mem c hu, toVertSub_val_of_mem c hv]
    exact (mem_edgeSet _).mp huv⟩

private lemma componentEdgeToEdge_edgeToComponentEdge {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (e : G.edgeSet) (he : compOf G e = c) :
    componentEdgeToEdge G c (edgeToComponentEdge c e he) = e := by
  refine Subtype.ext ?_
  rcases e with ⟨e, huv⟩
  induction e using Sym2.ind with | _ u v =>
  have hu := mem_supp_of_compOf_eq he (Sym2.mem_mk_left u v)
  have hv := mem_supp_of_compOf_eq he (Sym2.mem_mk_right u v)
  change (s(toVertSub c u, toVertSub c v)).map Subtype.val = s(u, v)
  simp [Sym2.map_mk, toVertSub_val_of_mem c hu, toVertSub_val_of_mem c hv]

private lemma edgeToComponentEdge_componentEdgeToEdge {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (e : c.toSimpleGraph.edgeSet)
    (he : compOf G (componentEdgeToEdge G c e) = c) :
    edgeToComponentEdge c (componentEdgeToEdge G c e) he = e :=
  componentEdgeToEdge_injective G c (componentEdgeToEdge_edgeToComponentEdge c _ he)

private lemma lineGraph_reachable_of_walk {V : Type*} {G : SimpleGraph V} {f : G.edgeSet}
    {x y : V} :
    ∀ {e : G.edgeSet}, x ∈ e.val → y ∈ f.val → G.Walk x y → G.lineGraph.Reachable e f
  | e, hx, hy, .nil => by
    by_cases h : e = f
    · exact h ▸ Reachable.refl e
    · exact (lineGraph_adj_iff_exists.mpr ⟨h, _, hx, hy⟩).reachable
  | e, hx, hy, .cons hxw q =>
    let e' : G.edgeSet := ⟨s(_, _), hxw⟩
    have h₁ : G.lineGraph.Reachable e e' := by
      by_cases h : e = e'
      · exact h ▸ Reachable.refl e
      · exact (lineGraph_adj_iff_exists.mpr ⟨h, _, hx, Sym2.mem_mk_left _ _⟩).reachable
    h₁.trans (lineGraph_reachable_of_walk (Sym2.mem_mk_right _ _) hy q)

private lemma reachable_lineGraph_iff_compOf_eq {V : Type*} {G : SimpleGraph V}
    (e₁ e₂ : G.edgeSet) :
    G.lineGraph.Reachable e₁ e₂ ↔ compOf G e₁ = compOf G e₂ := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b d hab _ ih =>
      obtain ⟨-, v, hva, hvb⟩ := lineGraph_adj_iff_exists.mp hab
      have h1 := compOf_eq_of_mem_supp hva (ConnectedComponent.connectedComponentMk_mem (G := G))
      have h2 := compOf_eq_of_mem_supp hvb (ConnectedComponent.connectedComponentMk_mem (G := G))
      exact (h1.trans h2.symm).trans ih
  · intro hEq
    let c := compOf G e₁
    let e₁' := edgeToComponentEdge c e₁ rfl
    let e₂' := edgeToComponentEdge c e₂ hEq.symm
    obtain ⟨p⟩ : c.toSimpleGraph.lineGraph.Reachable e₁' e₂' := by
      rcases e₁' with ⟨a₁, ha₁⟩; rcases e₂' with ⟨a₂, ha₂⟩
      induction a₁ using Sym2.ind with | _ u₁ v₁ =>
      induction a₂ using Sym2.ind with | _ u₂ v₂ =>
      obtain ⟨w⟩ := c.connected_toSimpleGraph u₁ u₂
      exact lineGraph_reachable_of_walk (Sym2.mem_mk_left u₁ v₁) (Sym2.mem_mk_left u₂ v₂) w
    let hom : c.toSimpleGraph.lineGraph →g G.lineGraph :=
      { toFun := componentEdgeToEdge G c
        map_rel' := (componentEdgeToEdge_adj_iff G c _ _).mpr }
    rw [← componentEdgeToEdge_edgeToComponentEdge c e₁ rfl,
      ← componentEdgeToEdge_edgeToComponentEdge c e₂ hEq.symm]
    exact ⟨p.map hom⟩

private def componentIsoOfEq {V : Type*} {G : SimpleGraph V}
    {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) :
    c₁.toSimpleGraph ≃g c₂.toSimpleGraph where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def glueComponentIsos {V : Type*} {G : SimpleGraph V}
    (π : G.ConnectedComponent ≃ G.ConnectedComponent)
    (η : ∀ c : G.ConnectedComponent, c.toSimpleGraph ≃g (π c).toSimpleGraph) : G ≃g G := by
  have hη_congr : ∀ {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) (x : c₁.supp),
      (η c₁ x).val = (η c₂ ⟨x.val, h ▸ x.property⟩).val := fun h x ↦ by subst h; rfl
  let φFun : V → V := fun v ↦ (η (G.connectedComponentMk v) ⟨v, rfl⟩).val
  have hφ_inj : Function.Injective φFun := fun u v hEq ↦ by
    have hv_supp : φFun u ∈ (π (G.connectedComponentMk v)).supp := by
      rw [hEq]
      exact (η (G.connectedComponentMk v) ⟨v, rfl⟩).property
    have hcu := π.injective (ConnectedComponent.eq_of_common_vertex
      (η (G.connectedComponentMk u) ⟨u, rfl⟩).property hv_supp)
    have h1 : (η (G.connectedComponentMk u) ⟨u, rfl⟩).val =
        (η (G.connectedComponentMk u) ⟨v, hcu ▸ rfl⟩).val :=
      hEq.trans (hη_congr hcu.symm ⟨v, rfl⟩)
    exact congrArg Subtype.val ((η (G.connectedComponentMk u)).injective (Subtype.ext h1))
  have hφ_surj : Function.Surjective φFun := fun w ↦ by
    let c := π.symm (G.connectedComponentMk w)
    have hw_mem : w ∈ (π c).supp :=
      (π.apply_symm_apply _) ▸ ConnectedComponent.connectedComponentMk_mem
    let u := (η c).symm ⟨w, hw_mem⟩
    refine ⟨u.val, ?_⟩
    change (η (G.connectedComponentMk u.val) ⟨u.val, rfl⟩).val = w
    rw [hη_congr u.property]
    exact congrArg Subtype.val ((η c).apply_symm_apply ⟨w, hw_mem⟩)
  exact
    { toEquiv := Equiv.ofBijective φFun ⟨hφ_inj, hφ_surj⟩
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (φFun u) (φFun v) ↔ G.Adj u v
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
        · have hv_supp : φFun v ∈ (π (G.connectedComponentMk u)).supp :=
            ((π (G.connectedComponentMk u)).mem_supp_congr_adj hadj).mp
              (η (G.connectedComponentMk u) ⟨u, rfl⟩).property
          have hcu := π.injective (ConnectedComponent.eq_of_common_vertex
            hv_supp (η (G.connectedComponentMk v) ⟨v, rfl⟩).property)
          have hadj' : G.Adj (η (G.connectedComponentMk u) ⟨u, rfl⟩).val
              (η (G.connectedComponentMk u) ⟨v, hcu ▸ rfl⟩).val := by
            rw [← hη_congr hcu.symm ⟨v, rfl⟩]
            exact hadj
          exact (η (G.connectedComponentMk u)).map_rel_iff.mp hadj'
        · have hcu := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          have hadj_im := (η (G.connectedComponentMk u)).map_rel_iff.mpr
            (show (G.connectedComponentMk u).toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hcu ▸ rfl⟩ from hadj)
          change G.Adj (φFun u) (η (G.connectedComponentMk u) ⟨v, hcu ▸ rfl⟩).val at hadj_im
          rwa [← hη_congr hcu.symm ⟨v, rfl⟩] at hadj_im }

private lemma glueComponentIsos_apply {V : Type*} {G : SimpleGraph V}
    (π : G.ConnectedComponent ≃ G.ConnectedComponent)
    (η : ∀ c : G.ConnectedComponent, c.toSimpleGraph ≃g (π c).toSimpleGraph) (v : V) :
    glueComponentIsos π η v = (η (G.connectedComponentMk v) ⟨v, rfl⟩).val := rfl

/-- **Surjectivity of the Line-Graph Homomorphism**: for any finite graph `G` with no connected
component isomorphic to `K_4`, `diamondGraph`, or `panGraph 3` and not containing both a `K_3`
component and a `K_{1,3}` component, every automorphism of `G.lineGraph` is induced by an
automorphism of `G`. -/
theorem surjective_lineGraphHom_of_no_exceptions {V : Type*} [Finite V] {G : SimpleGraph V}
    (hK4 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 4))))
    (hDiam : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g diamondGraph))
    (hPan : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g panGraph 3))
    (hK3Star :
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 3)))) ∨
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g starGraph (0 : Fin 4)))) :
    Function.Surjective (Iso.lineGraphHom G) := by
  classical
  intro θ
  -- Step 1: Induce a permutation `π` on the edge-bearing connected components of `G`.
  let NEComp := {c : G.ConnectedComponent // Nonempty c.toSimpleGraph.edgeSet}
  have compOf_map_eq : ∀ (θ' : G.lineGraph ≃g G.lineGraph) (e₁ e₂ : G.edgeSet),
      compOf G e₁ = compOf G e₂ → compOf G (θ' e₁) = compOf G (θ' e₂) := fun θ' e₁ e₂ hEq ↦ by
    rw [← reachable_lineGraph_iff_compOf_eq, θ'.reachable_iff, reachable_lineGraph_iff_compOf_eq]
    exact hEq
  let πFun : NEComp → NEComp := fun c ↦
    let e' := θ (componentEdgeToEdge G c.val c.property.some)
    ⟨compOf G e', ⟨edgeToComponentEdge (compOf G e') e' rfl⟩⟩
  let πInv : NEComp → NEComp := fun d ↦
    let e' := θ.symm (componentEdgeToEdge G d.val d.property.some)
    ⟨compOf G e', ⟨edgeToComponentEdge (compOf G e') e' rfl⟩⟩
  have hπ_prop : ∀ (c : NEComp) (e : c.val.toSimpleGraph.edgeSet),
      compOf G (θ (componentEdgeToEdge G c.val e)) = (πFun c).val := fun c e ↦
    compOf_map_eq θ _ _
      ((compOf_componentEdgeToEdge G c.val e).trans
          (compOf_componentEdgeToEdge G c.val c.property.some).symm)
  have hπInv_prop : ∀ (d : NEComp) (e : d.val.toSimpleGraph.edgeSet),
      compOf G (θ.symm (componentEdgeToEdge G d.val e)) = (πInv d).val := fun d e ↦
    compOf_map_eq θ.symm _ _
      ((compOf_componentEdgeToEdge G d.val e).trans
          (compOf_componentEdgeToEdge G d.val d.property.some).symm)
  let π : NEComp ≃ NEComp :=
    { toFun := πFun, invFun := πInv
      left_inv := fun c ↦ Subtype.ext (by
        let e₁ := θ (componentEdgeToEdge G c.val c.property.some)
        have hcomp := hπInv_prop (πFun c)
          (edgeToComponentEdge (πFun c).val e₁ (hπ_prop c c.property.some))
        rw [componentEdgeToEdge_edgeToComponentEdge, θ.symm_apply_apply,
          compOf_componentEdgeToEdge] at hcomp
        exact hcomp.symm)
      right_inv := fun d ↦ Subtype.ext (by
        let e₁ := θ.symm (componentEdgeToEdge G d.val d.property.some)
        have hcomp := hπ_prop (πInv d)
          (edgeToComponentEdge (πInv d).val e₁ (hπInv_prop d d.property.some))
        rw [componentEdgeToEdge_edgeToComponentEdge, θ.apply_symm_apply,
          compOf_componentEdgeToEdge] at hcomp
        exact hcomp.symm) }
  -- Step 2: Restrict `θ` to line-graph isomorphisms `θ_comp c : L(c) ≃g L(π c)`.
  let θ_comp : ∀ c : NEComp, c.val.toSimpleGraph.lineGraph ≃g (π c).val.toSimpleGraph.lineGraph :=
    fun c ↦
      { toFun := fun e ↦ edgeToComponentEdge (π c).val (θ (componentEdgeToEdge G c.val e))
          (hπ_prop c e)
        invFun := fun f ↦ edgeToComponentEdge c.val (θ.symm (componentEdgeToEdge G (π c).val f))
          ((hπInv_prop (π c) f).trans (congrArg Subtype.val (π.left_inv c)))
        left_inv := fun e ↦ by
          dsimp
          apply componentEdgeToEdge_injective G c.val
          rw [componentEdgeToEdge_edgeToComponentEdge]
          have h1 := componentEdgeToEdge_edgeToComponentEdge (π c).val
            (θ (componentEdgeToEdge G c.val e)) (hπ_prop c e)
          rw [h1, θ.symm_apply_apply]
        right_inv := fun f ↦ by
          dsimp
          apply componentEdgeToEdge_injective G (π c).val
          rw [componentEdgeToEdge_edgeToComponentEdge]
          have h1 := componentEdgeToEdge_edgeToComponentEdge c.val
            (θ.symm (componentEdgeToEdge G (π c).val f))
            ((hπInv_prop (π c) f).trans (congrArg Subtype.val (π.left_inv c)))
          rw [h1, θ.apply_symm_apply]
        map_rel_iff' := fun {e₁ e₂} ↦ by
          dsimp
          rw [← componentEdgeToEdge_adj_iff G (π c).val, componentEdgeToEdge_edgeToComponentEdge,
            componentEdgeToEdge_edgeToComponentEdge, θ.map_rel_iff, componentEdgeToEdge_adj_iff] }
  -- Step 3: Lift each `θ_comp c` via connected Whitney lifting and extend to edgeless components.
  have hlift : ∀ c : NEComp, ∃ η : c.val.toSimpleGraph ≃g (π c).val.toSimpleGraph,
      η.lineGraph = θ_comp c := fun c ↦ by
    refine exists_iso_of_lineGraph_iso_of_connected
      c.val.connected_toSimpleGraph (π c).val.connected_toSimpleGraph
      (hK4 c.val) (hK4 (π c).val) (hDiam c.val) (hDiam (π c).val) (hPan c.val) (hPan (π c).val) ?_
      (θ_comp c)
    rcases hK3Star with hnoK3 | hnoStar
    · exact Or.inl ⟨hnoK3 c.val, hnoK3 (π c).val⟩
    · exact Or.inr ⟨hnoStar c.val, hnoStar (π c).val⟩
  let ηNE : ∀ c : NEComp, c.val.toSimpleGraph ≃g (π c).val.toSimpleGraph :=
    fun c ↦ Classical.choose (hlift c)
  have hηNE_eq : ∀ c : NEComp, (ηNE c).lineGraph = θ_comp c :=
    fun c ↦ Classical.choose_spec (hlift c)
  let πAllFun : G.ConnectedComponent → G.ConnectedComponent := fun c ↦
    if hc : Nonempty c.toSimpleGraph.edgeSet then (π ⟨c, hc⟩).val else c
  let πAllInv : G.ConnectedComponent → G.ConnectedComponent := fun d ↦
    if hd : Nonempty d.toSimpleGraph.edgeSet then (π.symm ⟨d, hd⟩).val else d
  let πAll : G.ConnectedComponent ≃ G.ConnectedComponent :=
    { toFun := πAllFun, invFun := πAllInv
      left_inv := fun c ↦ by
        dsimp [πAllFun, πAllInv]
        by_cases hc : Nonempty c.toSimpleGraph.edgeSet
        · rw [dite_eq_left hc, dite_eq_left (π ⟨c, hc⟩).property]
          exact congrArg Subtype.val (π.left_inv ⟨c, hc⟩)
        · rw [dite_eq_right hc, dite_eq_right hc]
      right_inv := fun d ↦ by
        dsimp [πAllFun, πAllInv]
        by_cases hd : Nonempty d.toSimpleGraph.edgeSet
        · rw [dite_eq_left hd, dite_eq_left (π.symm ⟨d, hd⟩).property]
          exact congrArg Subtype.val (π.right_inv ⟨d, hd⟩)
        · rw [dite_eq_right hd, dite_eq_right hd] }
  let ηAll : ∀ c : G.ConnectedComponent, c.toSimpleGraph ≃g (πAll c).toSimpleGraph := fun c ↦
    if hc : Nonempty c.toSimpleGraph.edgeSet then
      (ηNE ⟨c, hc⟩).trans (componentIsoOfEq (by dsimp [πAll, πAllFun]; rw [dite_eq_left hc]))
    else
      componentIsoOfEq (by dsimp [πAll, πAllFun]; rw [dite_eq_right hc])
  have hηAll_congr : ∀ {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) (x : c₁.supp),
      (ηAll c₁ x).val = (ηAll c₂ ⟨x.val, h ▸ x.property⟩).val := fun h x ↦ by subst h; rfl
  -- Step 4: Glue the component isomorphisms into `φ : G ≃g G` and check `φ.lineGraph = θ`.
  let φ : G ≃g G := glueComponentIsos πAll ηAll
  refine ⟨φ, RelIso.ext fun ⟨e, huv⟩ ↦ Subtype.ext ?_⟩
  induction e using Sym2.ind with | _ u v =>
  let c := G.connectedComponentMk u
  have hv_mem : v ∈ c.supp := (c.mem_supp_congr_adj ((mem_edgeSet _).mp huv)).mp rfl
  let ec : c.toSimpleGraph.edgeSet := ⟨s(⟨u, rfl⟩, ⟨v, hv_mem⟩), (mem_edgeSet _).mp huv⟩
  have hcNE : Nonempty c.toSimpleGraph.edgeSet := ⟨ec⟩
  have hη_u : (ηNE ⟨c, hcNE⟩ ⟨u, rfl⟩).val = φ u := by
    rw [glueComponentIsos_apply]
    dsimp [ηAll]; rw [dite_eq_left hcNE]; rfl
  have hη_v : (ηNE ⟨c, hcNE⟩ ⟨v, hv_mem⟩).val = φ v := by
    have h1 : (ηAll (G.connectedComponentMk v) ⟨v, rfl⟩).val = (ηAll c ⟨v, hv_mem⟩).val :=
      hηAll_congr (ConnectedComponent.connectedComponentMk_eq_of_adj ((mem_edgeSet _).mp huv)).symm
        ⟨v, rfl⟩
    rw [glueComponentIsos_apply, h1]
    dsimp [ηAll]; rw [dite_eq_left hcNE]; rfl
  have hline : ((Iso.lineGraphHom G φ) ⟨s(u, v), huv⟩).val =
      ((ηNE ⟨c, hcNE⟩).lineGraph ec).val.map Subtype.val := by
    rw [Iso.lineGraphHom_apply_val]
    change (s(u, v)).map φ = ((s(⟨u, rfl⟩, ⟨v, hv_mem⟩)).map (ηNE ⟨c, hcNE⟩)).map Subtype.val
    simp [Sym2.map_mk, hη_u, hη_v]
  rw [hline, hηNE_eq ⟨c, hcNE⟩]
  have hce : componentEdgeToEdge G c ec = ⟨s(u, v), huv⟩ :=
    Subtype.ext (by simp [componentEdgeToEdge, ec, Sym2.map_mk])
  change (componentEdgeToEdge G (π ⟨c, hcNE⟩).val (θ_comp ⟨c, hcNE⟩ ec)).val =
    (θ ⟨s(u, v), huv⟩).val
  dsimp [θ_comp]; rw [componentEdgeToEdge_edgeToComponentEdge, hce]

/-- **Full Whitney Automorphism Theorem**: for any finite graph `G` with at most one isolated vertex
and no connected component isomorphic to `K_2`, `K_4`, `diamondGraph`, or `panGraph 3` and not
containing both a `K_3` component and a `K_{1,3}` component, `Iso.lineGraphHom G` is a bijection
`(G ≃g G) →* (G.lineGraph ≃g G.lineGraph)`. -/
theorem bijective_lineGraphHom_of_no_exceptions {V : Type*} [Finite V] {G : SimpleGraph V}
    (hIso : ∀ u v : V, G.IsIsolated u → G.IsIsolated v → u = v)
    (hK2 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))))
    (hK4 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 4))))
    (hDiam : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g diamondGraph))
    (hPan : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g panGraph 3))
    (hK3Star :
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 3)))) ∨
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g starGraph (0 : Fin 4)))) :
    Function.Bijective (Iso.lineGraphHom G) :=
  ⟨injective_lineGraphHom hIso hK2,
    surjective_lineGraphHom_of_no_exceptions hK4 hDiam hPan hK3Star⟩

/-- **Whitney Automorphism Group Isomorphism**: under the hypotheses of
`bijective_lineGraphHom_of_no_exceptions`, the automorphism group `G ≃g G` is canonically
isomorphic to `G.lineGraph ≃g G.lineGraph`. -/
@[expose]
noncomputable def Iso.lineGraphMulEquiv {V : Type*} [Finite V] (G : SimpleGraph V)
    (hIso : ∀ u v : V, G.IsIsolated u → G.IsIsolated v → u = v)
    (hK2 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))))
    (hK4 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 4))))
    (hDiam : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g diamondGraph))
    (hPan : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g panGraph 3))
    (hK3Star :
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 3)))) ∨
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g starGraph (0 : Fin 4)))) :
    (G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph) :=
  MulEquiv.ofBijective (Iso.lineGraphHom G)
    (bijective_lineGraphHom_of_no_exceptions hIso hK2 hK4 hDiam hPan hK3Star)

/-- Application of `Iso.lineGraphMulEquiv` equals `Iso.lineGraphHom`. -/
@[simp, grind =]
theorem Iso.lineGraphMulEquiv_apply {V : Type*} [Finite V] (G : SimpleGraph V)
    (hIso : ∀ u v : V, G.IsIsolated u → G.IsIsolated v → u = v)
    (hK2 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))))
    (hK4 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 4))))
    (hDiam : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g diamondGraph))
    (hPan : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g panGraph 3))
    (hK3Star :
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 3)))) ∨
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g starGraph (0 : Fin 4))))
    (φ : G ≃g G) :
    Iso.lineGraphMulEquiv G hIso hK2 hK4 hDiam hPan hK3Star φ = Iso.lineGraphHom G φ := rfl

/-- Coercion of `Iso.lineGraphMulEquiv` to functions equals `Iso.lineGraphHom`. -/
theorem Iso.coe_lineGraphMulEquiv {V : Type*} [Finite V] (G : SimpleGraph V)
    (hIso : ∀ u v : V, G.IsIsolated u → G.IsIsolated v → u = v)
    (hK2 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))))
    (hK4 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 4))))
    (hDiam : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g diamondGraph))
    (hPan : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g panGraph 3))
    (hK3Star :
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 3)))) ∨
      (∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g starGraph (0 : Fin 4)))) :
    (Iso.lineGraphMulEquiv G hIso hK2 hK4 hDiam hPan hK3Star :
      (G ≃g G) → (G.lineGraph ≃g G.lineGraph)) = Iso.lineGraphHom G := rfl

private lemma card_component_eq_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (c : G.ConnectedComponent) :
    Nat.card c = Fintype.card V := by
  have hsupp : c.supp = Set.univ := by
    ext v; simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    obtain ⟨w, rfl⟩ := c.exists_rep; exact ConnectedComponent.sound (hG v w)
  have heq : c ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, show v ∈ c.supp from hsupp ▸ Set.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr heq).trans (Nat.card_eq_fintype_card)

private lemma isEmpty_component_iso_of_card_lt {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W)
    (hlt : Fintype.card W < Fintype.card V) (c : G.ConnectedComponent) :
    IsEmpty (c.toSimpleGraph ≃g H) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hcard : Nat.card c = Fintype.card W :=
    (Nat.card_congr ψ.toEquiv).trans Nat.card_eq_fintype_card
  rw [card_component_eq_of_connected hG c] at hcard; omega

/-- **Connected Whitney Automorphism Theorem**: for every connected finite graph `G` with
`5 ≤ Fintype.card V`, `Iso.lineGraphHom G` is a bijection. -/
theorem bijective_lineGraphHom_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) :
    Function.Bijective (Iso.lineGraphHom G) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine bijective_lineGraphHom_of_no_exceptions
    (fun u _ hu ↦ (hG.preconnected.not_isIsolated u hu).elim)
    (isEmpty_component_iso_of_card_lt hG (⊤ : SimpleGraph (Fin 2)) (by simp; omega))
    (isEmpty_component_iso_of_card_lt hG (⊤ : SimpleGraph (Fin 4)) (by simp; omega))
    (isEmpty_component_iso_of_card_lt hG diamondGraph (by simp; omega))
    (isEmpty_component_iso_of_card_lt hG (panGraph 3) (by simp; omega))
    (Or.inl (isEmpty_component_iso_of_card_lt hG (⊤ : SimpleGraph (Fin 3)) (by simp; omega)))

/-- **Connected Whitney Automorphism Group Isomorphism**: for every connected finite graph `G`
with `5 ≤ Fintype.card V`, `(G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph)`. -/
@[expose]
noncomputable def Iso.lineGraphMulEquivOfConnected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) :
    (G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph) :=
  MulEquiv.ofBijective (Iso.lineGraphHom G) (bijective_lineGraphHom_of_connected hG hcard)

/-- Application of `Iso.lineGraphMulEquivOfConnected` equals `Iso.lineGraphHom`. -/
@[simp, grind =]
theorem Iso.lineGraphMulEquivOfConnected_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) (φ : G ≃g G) :
    Iso.lineGraphMulEquivOfConnected G hG hcard φ = Iso.lineGraphHom G φ := rfl

/-- Coercion of `Iso.lineGraphMulEquivOfConnected` to functions equals `Iso.lineGraphHom`. -/
theorem Iso.coe_lineGraphMulEquivOfConnected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) :
    (Iso.lineGraphMulEquivOfConnected G hG hcard :
      (G ≃g G) → (G.lineGraph ≃g G.lineGraph)) = Iso.lineGraphHom G := rfl

end WhitneyAutomorphism

/-! ### 2. Positive Witness and Sharpness Counterexamples -/

section Witnesses

/-- Positive witness: `Iso.lineGraphHom (cycleGraph 5)` is bijective (`cycleGraph 5` is connected
on `5` vertices). -/
theorem bijective_lineGraphHom_cycleGraph_five :
    Function.Bijective (Iso.lineGraphHom (cycleGraph 5)) :=
  bijective_lineGraphHom_of_connected (connected_cycleGraph_add_one (n := 4)) (by simp)

/-- The automorphism group of `cycleGraph 5` is nontrivial (`i ↦ i + 1` is non-identity). -/
theorem nontrivial_aut_cycleGraph_five : Nontrivial (cycleGraph 5 ≃g cycleGraph 5) := by
  let rot : cycleGraph 5 ≃g cycleGraph 5 :=
    { toEquiv := Equiv.addRight (1 : Fin 5)
      map_rel_iff' := fun {a b} ↦ by
        simp [cycleGraph_adj] }
  refine ⟨⟨rot, 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun φ : cycleGraph 5 ≃g cycleGraph 5 ↦ φ 0) h
  simp [rot, RelIso.one_def] at h0

/-- Sharpness (`K_2`): `Iso.lineGraphHom (⊤ : SimpleGraph (Fin 2))` is not injective. -/
theorem not_injective_lineGraphHom_top_fin_two :
    ¬ Function.Injective (Iso.lineGraphHom (⊤ : SimpleGraph (Fin 2))) := by
  intro hinj
  let φ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    Iso.completeGraph (Equiv.swap (0 : Fin 2) 1)
  have h1 : Iso.lineGraphHom (⊤ : SimpleGraph (Fin 2)) φ = 1 := by
    refine RelIso.ext fun ⟨e, he⟩ ↦ Subtype.ext ?_
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := (mem_edgeSet _).mp he
    rw [Iso.lineGraphHom_apply_val]
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · change s(φ 0, φ 1) = s(0, 1)
      rw [show φ 0 = 1 by decide, show φ 1 = 0 by decide, Sym2.eq_swap]
    · change s(φ 1, φ 0) = s(1, 0)
      rw [show φ 1 = 0 by decide, show φ 0 = 1 by decide, Sym2.eq_swap]
    · exact absurd rfl hab
  have h0 := congrArg (fun ψ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) ↦ ψ 0)
    (hinj (h1.trans (map_one _).symm))
  exact absurd h0 (by decide)

/-- Sharpness (two isolated vertices): `Iso.lineGraphHom (⊥ : SimpleGraph (Fin 2))` is not
injective. -/
theorem not_injective_lineGraphHom_bot_fin_two :
    ¬ Function.Injective (Iso.lineGraphHom (⊥ : SimpleGraph (Fin 2))) := by
  intro hinj
  let φ : (⊥ : SimpleGraph (Fin 2)) ≃g (⊥ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.swap (0 : Fin 2) 1, map_rel_iff' := by simp }
  have h1 : Iso.lineGraphHom (⊥ : SimpleGraph (Fin 2)) φ = 1 :=
    RelIso.ext fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ a b => exact (he : (⊥ : SimpleGraph (Fin 2)).Adj a b).elim
  have h0 := congrArg (fun ψ : (⊥ : SimpleGraph (Fin 2)) ≃g (⊥ : SimpleGraph (Fin 2)) ↦ ψ 0)
    (hinj (h1.trans (map_one _).symm))
  exact absurd h0 (by decide)

private def lineGraphIsoOfInvolutive {V : Type*} {G : SimpleGraph V}
    (f : G.edgeSet → G.edgeSet) (hf : Function.Involutive f)
    (hadj : ∀ e₁ e₂ : G.edgeSet,
      (f e₁ ≠ f e₂ ∧ ∃ v, v ∈ (f e₁).val ∧ v ∈ (f e₂).val) ↔
        (e₁ ≠ e₂ ∧ ∃ v, v ∈ e₁.val ∧ v ∈ e₂.val)) :
    G.lineGraph ≃g G.lineGraph where
  toEquiv := hf.toPerm f
  map_rel_iff' {e₁ e₂} := by
    rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
    exact hadj e₁ e₂

private lemma mem_edge_of_lineGraphHom_eq {V : Type*} {G : SimpleGraph V}
    {φ : G ≃g G} {θ : G.lineGraph ≃g G.lineGraph}
    (hφ : Iso.lineGraphHom G φ = θ) {e : G.edgeSet} {v : V} (hv : v ∈ e.val)
    {s : Sym2 V} (hθ : (θ e).val = s) : φ v ∈ s := by
  have hEq := congrArg (fun g ↦ (g e).val) hφ
  rw [Iso.lineGraphHom_apply_val, hθ] at hEq
  exact hEq ▸ Sym2.mem_map.mpr ⟨v, hv, rfl⟩

private def swapK4Edge (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    (⊤ : SimpleGraph (Fin 4)).edgeSet :=
  if e.val = s(0, 1) then ⟨s(2, 3), by decide⟩
  else if e.val = s(2, 3) then ⟨s(0, 1), by decide⟩
  else e

private lemma k4_edge_cases (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    e = ⟨s(0, 1), by decide⟩ ∨ e = ⟨s(0, 2), by decide⟩ ∨ e = ⟨s(0, 3), by decide⟩ ∨
      e = ⟨s(1, 2), by decide⟩ ∨ e = ⟨s(1, 3), by decide⟩ ∨ e = ⟨s(2, 3), by decide⟩ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  have hne : a ≠ b := (mem_edgeSet _).mp he
  fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap] at hne ⊢

private lemma swapK4Edge_involutive : Function.Involutive swapK4Edge := fun e ↦ by
  rcases k4_edge_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma swapK4Edge_adj (e₁ e₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    (swapK4Edge e₁ ≠ swapK4Edge e₂ ∧ ∃ v, v ∈ (swapK4Edge e₁).val ∧ v ∈ (swapK4Edge e₂).val) ↔
      (e₁ ≠ e₂ ∧ ∃ v, v ∈ e₁.val ∧ v ∈ e₂.val) := by
  rcases k4_edge_cases e₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases k4_edge_cases e₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Sharpness (`K_4`): `Iso.lineGraphHom (⊤ : SimpleGraph (Fin 4))` is not surjective. -/
theorem not_surjective_lineGraphHom_top_fin_four :
    ¬ Function.Surjective (Iso.lineGraphHom (⊤ : SimpleGraph (Fin 4))) := by
  intro hsurj
  let θ := lineGraphIsoOfInvolutive swapK4Edge swapK4Edge_involutive swapK4Edge_adj
  obtain ⟨φ, hφ⟩ := hsurj θ
  have h1 : φ 0 ∈ (s(2, 3) : Sym2 (Fin 4)) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(0, 1), by decide⟩) (Sym2.mem_mk_left 0 1) (by decide)
  have h2 : φ 0 ∈ (s(0, 2) : Sym2 (Fin 4)) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(0, 2), by decide⟩) (Sym2.mem_mk_left 0 2) (by decide)
  have h3 : φ 0 ∈ (s(0, 3) : Sym2 (Fin 4)) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(0, 3), by decide⟩) (Sym2.mem_mk_left 0 3) (by decide)
  exact (by decide : ∀ x : Fin 4, ¬ (x ∈ s(2, 3) ∧ x ∈ s(0, 2) ∧ x ∈ s(0, 3)))
    (φ 0) ⟨h1, h2, h3⟩

private def swapDiamondEdge (e : diamondGraph.edgeSet) : diamondGraph.edgeSet :=
  if e.val = s(0, 2) then ⟨s(1, 3), by decide⟩
  else if e.val = s(1, 3) then ⟨s(0, 2), by decide⟩
  else e

private lemma diamond_edge_cases (e : diamondGraph.edgeSet) :
    e = ⟨s(0, 1), by decide⟩ ∨ e = ⟨s(0, 2), by decide⟩ ∨ e = ⟨s(1, 2), by decide⟩ ∨
      e = ⟨s(1, 3), by decide⟩ ∨ e = ⟨s(2, 3), by decide⟩ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  have hadj : diamondGraph.Adj a b := (mem_edgeSet _).mp he
  fin_cases a <;> fin_cases b <;>
    simp [diamondGraph_adj, Sym2.eq_swap] at hadj ⊢

private lemma swapDiamondEdge_involutive : Function.Involutive swapDiamondEdge := fun e ↦ by
  rcases diamond_edge_cases e with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma swapDiamondEdge_adj (e₁ e₂ : diamondGraph.edgeSet) :
    (swapDiamondEdge e₁ ≠ swapDiamondEdge e₂ ∧
        ∃ v, v ∈ (swapDiamondEdge e₁).val ∧ v ∈ (swapDiamondEdge e₂).val) ↔
      (e₁ ≠ e₂ ∧ ∃ v, v ∈ e₁.val ∧ v ∈ e₂.val) := by
  rcases diamond_edge_cases e₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases diamond_edge_cases e₂ with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Sharpness (`diamondGraph`): `Iso.lineGraphHom diamondGraph` is not surjective. -/
theorem not_surjective_lineGraphHom_diamondGraph :
    ¬ Function.Surjective (Iso.lineGraphHom diamondGraph) := by
  intro hsurj
  let θ := lineGraphIsoOfInvolutive swapDiamondEdge swapDiamondEdge_involutive swapDiamondEdge_adj
  obtain ⟨φ, hφ⟩ := hsurj θ
  have hφ0_1 : φ 0 ∈ (s(0, 1) : Sym2 (Fin 4)) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(0, 1), by decide⟩) (Sym2.mem_mk_left 0 1) (by decide)
  have hφ0_2 : φ 0 ∈ (s(1, 3) : Sym2 (Fin 4)) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(0, 2), by decide⟩) (Sym2.mem_mk_left 0 2) (by decide)
  have hφ3_1 : φ 3 ∈ (s(0, 2) : Sym2 (Fin 4)) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(1, 3), by decide⟩) (Sym2.mem_mk_right 1 3) (by decide)
  have hφ3_2 : φ 3 ∈ (s(2, 3) : Sym2 (Fin 4)) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(2, 3), by decide⟩) (Sym2.mem_mk_right 2 3) (by decide)
  have hφ0 : φ 0 = 1 :=
    (by decide : ∀ x : Fin 4, x ∈ s(0, 1) → x ∈ s(1, 3) → x = 1) (φ 0) hφ0_1 hφ0_2
  have hφ3 : φ 3 = 2 :=
    (by decide : ∀ y : Fin 4, y ∈ s(0, 2) → y ∈ s(2, 3) → y = 2) (φ 3) hφ3_1 hφ3_2
  have hadj12 : diamondGraph.Adj (φ 0) (φ 3) := by rw [hφ0, hφ3]; decide
  exact absurd (φ.map_rel_iff.mp hadj12) (by decide)

private def swapPan3Edge (e : (panGraph 3).edgeSet) : (panGraph 3).edgeSet :=
  if e.val = s(none, some 0) then ⟨s(some 1, some 2), by decide⟩
  else if e.val = s(some 1, some 2) then ⟨s(none, some 0), by decide⟩
  else e

private lemma pan3_edge_cases (e : (panGraph 3).edgeSet) :
    e = ⟨s(none, some 0), by decide⟩ ∨ e = ⟨s(some 0, some 1), by decide⟩ ∨
      e = ⟨s(some 0, some 2), by decide⟩ ∨ e = ⟨s(some 1, some 2), by decide⟩ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  have hadj : (panGraph 3).Adj a b := (mem_edgeSet _).mp he
  rcases a with _ | i <;> rcases b with _ | j
  · simp at hadj
  · fin_cases j <;> simp at hadj ⊢
  · fin_cases i <;> simp [Sym2.eq_swap] at hadj ⊢
  · fin_cases i <;> fin_cases j <;> simp at hadj ⊢

private lemma swapPan3Edge_involutive : Function.Involutive swapPan3Edge := fun e ↦ by
  rcases pan3_edge_cases e with rfl | rfl | rfl | rfl <;> decide

private lemma swapPan3Edge_adj (e₁ e₂ : (panGraph 3).edgeSet) :
    (swapPan3Edge e₁ ≠ swapPan3Edge e₂ ∧
        ∃ v, v ∈ (swapPan3Edge e₁).val ∧ v ∈ (swapPan3Edge e₂).val) ↔
      (e₁ ≠ e₂ ∧ ∃ v, v ∈ e₁.val ∧ v ∈ e₂.val) := by
  rcases pan3_edge_cases e₁ with rfl | rfl | rfl | rfl <;>
    rcases pan3_edge_cases e₂ with rfl | rfl | rfl | rfl <;> decide

/-- Sharpness (`panGraph 3`): `Iso.lineGraphHom (panGraph 3)` is not surjective. -/
theorem not_surjective_lineGraphHom_panGraph_three :
    ¬ Function.Surjective (Iso.lineGraphHom (panGraph 3)) := by
  intro hsurj
  let θ := lineGraphIsoOfInvolutive swapPan3Edge swapPan3Edge_involutive swapPan3Edge_adj
  obtain ⟨φ, hφ⟩ := hsurj θ
  have ha : φ (some 0) ∈ (s(some 1, some 2) : Sym2 (Option (Fin 3))) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(none, some 0), by decide⟩)
      (Sym2.mem_mk_right none (some 0)) (by decide)
  have hb : φ (some 0) ∈ (s(some 0, some 1) : Sym2 (Option (Fin 3))) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(some 0, some 1), by decide⟩)
      (Sym2.mem_mk_left (some 0) (some 1)) (by decide)
  have hc : φ (some 0) ∈ (s(some 0, some 2) : Sym2 (Option (Fin 3))) :=
    mem_edge_of_lineGraphHom_eq hφ (e := ⟨s(some 0, some 2), by decide⟩)
      (Sym2.mem_mk_left (some 0) (some 2)) (by decide)
  rcases h : φ (some 0) with _ | i
  · simp [h] at ha
  · fin_cases i <;> simp_all

/-- Sharpness (`K_3 ⊕g K_{1,3}`): `Iso.lineGraphHom ((⊤ : SimpleGraph (Fin 3)) ⊕g starGraph 0)`
is not surjective. -/
theorem not_surjective_lineGraphHom_top_fin_three_sum_star_four :
    ¬ Function.Surjective
      (Iso.lineGraphHom ((⊤ : SimpleGraph (Fin 3)) ⊕g starGraph (0 : Fin 4))) := by
  intro hsurj
  let G := (⊤ : SimpleGraph (Fin 3)) ⊕g starGraph (0 : Fin 4)
  have hl01 : G.Adj (.inl 0) (.inl 1) := by simp [G]
  have hl02 : G.Adj (.inl 0) (.inl 2) := by simp [G]
  have hl12 : G.Adj (.inl 1) (.inl 2) := by simp [G]
  have hr01 : G.Adj (.inr 0) (.inr 1) := by simp [G, starGraph_adj]
  have hr02 : G.Adj (.inr 0) (.inr 2) := by simp [G, starGraph_adj]
  have hr03 : G.Adj (.inr 0) (.inr 3) := by simp [G, starGraph_adj]
  let idxToEdge : Fin 3 ⊕ Fin 3 → G.edgeSet := fun
    | .inl 0 => ⟨s(.inl 0, .inl 1), hl01⟩
    | .inl 1 => ⟨s(.inl 0, .inl 2), hl02⟩
    | .inl 2 => ⟨s(.inl 1, .inl 2), hl12⟩
    | .inr 0 => ⟨s(.inr 0, .inr 1), hr01⟩
    | .inr 1 => ⟨s(.inr 0, .inr 2), hr02⟩
    | .inr 2 => ⟨s(.inr 0, .inr 3), hr03⟩
  let pairToIdx : (Fin 3 ⊕ Fin 4) → (Fin 3 ⊕ Fin 4) → Fin 3 ⊕ Fin 3
    | .inl a, .inl b => .inl (if a ≠ 0 ∧ b ≠ 0 then 2 else if a = 1 ∨ b = 1 then 0 else 1)
    | .inr a, .inr b => .inr (if a = 1 ∨ b = 1 then 0 else if a = 2 ∨ b = 2 then 1 else 2)
    | _, _ => .inl 0
  let edgeToIdx : G.edgeSet → Fin 3 ⊕ Fin 3 := fun e ↦
    Sym2.lift ⟨pairToIdx, fun x y ↦ by
      rcases x with a | a <;> rcases y with b | b <;> simp [pairToIdx, or_comm, and_comm]⟩ e.val
  let edgeEquiv : Fin 3 ⊕ Fin 3 ≃ G.edgeSet :=
    { toFun := idxToEdge, invFun := edgeToIdx
      left_inv := fun x ↦ by
        rcases x with i | i <;> fin_cases i <;> simp [edgeToIdx, idxToEdge, pairToIdx]
      right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
        induction e using Sym2.ind with | _ x y =>
        rcases x with a | a <;> rcases y with b | b
        · fin_cases a <;> fin_cases b <;>
            simp [G, edgeToIdx, idxToEdge, pairToIdx, Sym2.eq_swap] at he ⊢
        · exact absurd he (by simp [G])
        · exact absurd he (by simp [G])
        · fin_cases a <;> fin_cases b <;>
            simp [G, starGraph_adj, edgeToIdx, idxToEdge, pairToIdx, Sym2.eq_swap] at he ⊢) }
  let lineIso : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ≃g G.lineGraph :=
    { toEquiv := edgeEquiv
      map_rel_iff' := fun {x y} ↦ by
        rw [lineGraph_adj_iff_exists, edgeEquiv.injective.ne_iff]
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [edgeEquiv, idxToEdge, G] }
  let θ : G.lineGraph ≃g G.lineGraph := (lineIso.symm.trans Iso.sumComm).trans lineIso
  obtain ⟨φ, hφ⟩ := hsurj θ
  have h1_im : (θ ⟨s(.inl 0, .inl 1), hl01⟩).val = s(.inr 0, .inr 1) := by
    dsimp [θ]; simp [lineIso, edgeEquiv, edgeToIdx, pairToIdx, idxToEdge]
  have h2_im : (θ ⟨s(.inl 0, .inl 2), hl02⟩).val = s(.inr 0, .inr 2) := by
    dsimp [θ]; simp [lineIso, edgeEquiv, edgeToIdx, pairToIdx, idxToEdge]
  have h3_im : (θ ⟨s(.inl 1, .inl 2), hl12⟩).val = s(.inr 0, .inr 3) := by
    dsimp [θ]; simp [lineIso, edgeEquiv, edgeToIdx, pairToIdx, idxToEdge]
  let x := φ.symm (.inr 0)
  have hx_mem : ∀ {u v : Fin 3} (huv : G.Adj (.inl u) (.inl v)) {w : Fin 4},
      (θ ⟨s(.inl u, .inl v), huv⟩).val = s(.inr 0, .inr w) →
      x ∈ (s(.inl u, .inl v) : Sym2 (Fin 3 ⊕ Fin 4)) := by
    intro u v huv w hw
    have hEq := congrArg (fun g ↦ (g ⟨s(.inl u, .inl v), huv⟩).val) hφ
    rw [Iso.lineGraphHom_apply_val, hw] at hEq
    have hmem : φ x ∈ (s(.inl u, .inl v) : Sym2 (Fin 3 ⊕ Fin 4)).map φ := by
      rw [hEq]; simp [x]
    obtain ⟨y, hy, hyEq⟩ := Sym2.mem_map.mp hmem
    exact (φ.injective hyEq) ▸ hy
  have ha := hx_mem hl01 h1_im; have hb := hx_mem hl02 h2_im; have hc := hx_mem hl12 h3_im
  rcases x with i | i
  · fin_cases i <;> simp_all
  · simp at ha

end Witnesses

end SimpleGraph
