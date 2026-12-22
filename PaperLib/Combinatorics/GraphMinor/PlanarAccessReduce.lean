module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators

/-!
# Connected-Component and Block Reductions for Planar Vertex-Accessibility

Under standard Lean axioms, reduction lemmas for vertex-accessibility of locally finite
quasi-transitive
Wagner-planar simple graphs:

1. **Isomorphism invariance** of `SimpleGraph.IsVertexAccessible` and induced-subgraph
   inheritance of `LocallyFinite` and `SimpleGraph.IsWagnerPlanar`.
2. **Connected-component reduction**: a locally finite quasi-transitive graph is vertex-accessible
   if every connected component is vertex-accessible, and each connected component inherits
   connectedness, local finiteness, quasi-transitivity, and Wagner-planarity.
3. **Bounded degree**: every locally finite quasi-transitive graph has uniformly bounded vertex
   degree.

## Main declarations

* `SimpleGraph.Iso.isVertexAccessible_iff`
* `SimpleGraph.IsQuasiTransitive.connectedComponent_isQuasiTransitive`
* `SimpleGraph.isVertexAccessible_of_forall_connectedComponent`
* `SimpleGraph.IsQuasiTransitive.exists_degree_le`
-/

@[expose] public section

namespace SimpleGraph

universe u

section BasicInvariance

variable {V W : Type*}

/-- Transport of graph ends along a graph isomorphism. -/
def Iso.paMapE {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.GraphEnd → H.GraphEnd :=
  Quotient.map (e.mapRay) fun r₁ r₂ h K hK ↦ by
    classical
    obtain ⟨N₁, hN₁⟩ := (e.mapRay r₁).eventually_mem_endComponent hK
    obtain ⟨N₂, hN₂⟩ := (e.mapRay r₂).eventually_mem_endComponent hK
    have hK' : (e.symm '' K).Finite := hK.image e.symm
    have heq := h hK'
    obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent hK'
    obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent hK'
    let n := max (max N₁ N₂) (max M₁ M₂)
    obtain ⟨ha₁, hc₁⟩ := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
    obtain ⟨ha₂, hc₂⟩ := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
    obtain ⟨hb₁, hd₁⟩ := hM₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
    obtain ⟨hb₂, hd₂⟩ := hM₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
    have hreach : (G.induce (e.symm '' K)ᶜ).Reachable ⟨r₁.val n, hb₁⟩ ⟨r₂.val n, hb₂⟩ :=
      ConnectedComponent.exact (hd₁.trans (heq.trans hd₂.symm))
    obtain ⟨p⟩ := hreach
    let φ : G.induce (e.symm '' K)ᶜ →g H.induce Kᶜ :=
      { toFun := fun x ↦ ⟨e x.val, fun hmem ↦ x.property ⟨e x.val, hmem, e.symm_apply_apply x.val⟩⟩
        map_rel' := fun {a b} hab ↦ e.map_rel_iff.mpr hab }
    have hp : (H.induce Kᶜ).Reachable ⟨(e.mapRay r₁).val n, ha₁⟩ ⟨(e.mapRay r₂).val n, ha₂⟩ :=
      ⟨(p.map φ).copy rfl rfl⟩
    exact hc₁.symm.trans ((ConnectedComponent.sound hp).trans hc₂)

/-- `Iso.paMapE` is bijective with inverse `e.symm.paMapE`. -/
@[simp]
theorem Iso.mapEnd_symm_mapEnd {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (ω : G.GraphEnd) : e.symm.paMapE (e.paMapE ω) = ω := by
  induction ω using GraphEnd.ind with
  | h r =>
    change (e.symm.mapRay (e.mapRay r)).toEnd = r.toEnd
    have hEq : e.symm.mapRay (e.mapRay r) = r := by
      ext n; exact e.symm_apply_apply (r.val n)
    rw [hEq]

/-- `Iso.paMapE` is injective. -/
theorem Iso.mapEnd_injective {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Function.Injective e.paMapE :=
  Function.LeftInverse.injective e.mapEnd_symm_mapEnd

/-- `Iso.paMapE` is surjective. -/
theorem Iso.mapEnd_surjective {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Function.Surjective e.paMapE :=
  fun ω ↦ ⟨e.symm.paMapE ω, e.symm.mapEnd_symm_mapEnd ω⟩

/-- Vertex-accessibility transfers forward along a graph isomorphism. -/
theorem Iso.isVertexAccessible {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsVertexAccessible) : H.IsVertexAccessible := by
  classical
  rcases hG with ⟨k, hk⟩
  refine ⟨k, fun ω₁ ω₂ hne ↦ ?_⟩
  have hne' : e.symm.paMapE ω₁ ≠ e.symm.paMapE ω₂ := fun h ↦ hne (e.symm.mapEnd_injective h)
  obtain ⟨K, hK, hcard, hsep⟩ := hk hne'
  refine ⟨e '' K, hK.image e, (Set.ncard_image_le hK).trans hcard, fun heq ↦ hsep ?_⟩
  induction ω₁ using GraphEnd.ind with
  | h r₁ =>
    induction ω₂ using GraphEnd.ind with
    | h r₂ =>
      obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent (hK.image e)
      obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent (hK.image e)
      obtain ⟨M₁, hM₁⟩ := (e.symm.mapRay r₁).eventually_mem_endComponent hK
      obtain ⟨M₂, hM₂⟩ := (e.symm.mapRay r₂).eventually_mem_endComponent hK
      let n := max (max N₁ N₂) (max M₁ M₂)
      obtain ⟨_, hc₁⟩ := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
      obtain ⟨_, hc₂⟩ := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
      obtain ⟨hb₁, hd₁⟩ := hM₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
      obtain ⟨hb₂, hd₂⟩ := hM₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
      obtain ⟨p⟩ := ConnectedComponent.exact (hc₁.trans (heq.trans hc₂.symm))
      let φ : H.induce (e '' K)ᶜ →g G.induce Kᶜ :=
        { toFun := fun x ↦ ⟨e.symm x.val, fun hmem ↦ x.property ⟨e.symm x.val, hmem,
            e.apply_symm_apply x.val⟩⟩
          map_rel' := fun {a b} hab ↦ e.symm.map_rel_iff.mpr hab }
      have hp : (G.induce Kᶜ).Reachable ⟨(e.symm.mapRay r₁).val n, hb₁⟩
          ⟨(e.symm.mapRay r₂).val n, hb₂⟩ :=
        ⟨(p.map φ).copy rfl rfl⟩
      exact hd₁.symm.trans ((ConnectedComponent.sound hp).trans hd₂)

/-- Graph isomorphism invariance of `SimpleGraph.IsVertexAccessible`. -/
theorem Iso.isVertexAccessible_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsVertexAccessible ↔ H.IsVertexAccessible :=
  ⟨e.isVertexAccessible, e.symm.isVertexAccessible⟩

/-- Induced subgraphs inherit Wagner-planarity. -/
theorem IsWagnerPlanar.induce {G : SimpleGraph V} (hplan : G.IsWagnerPlanar) (s : Set V) :
    (G.induce s).IsWagnerPlanar :=
  hplan.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)

/-- Every induced subgraph of a locally finite graph is locally finite. -/
@[instance_reducible]
noncomputable def paLocFinInduce {G : SimpleGraph V} [G.LocallyFinite] (s : Set V) :
    (G.induce s).LocallyFinite := by
  classical
  intro v
  have hsub : ((G.induce s).neighborSet v).Finite := by
    refine ((G.neighborFinset v.val).finite_toSet.preimage Subtype.val_injective.injOn).subset ?_
    intro w hw
    exact (G.mem_neighborFinset v.val w.val).mpr hw
  exact hsub.fintype

end BasicInvariance

section ConnectedComponentReduction

variable {V : Type u}

/-- Any graph automorphism mapping component `c₁` to `c₂` induces a graph isomorphism between
`G.induce c₁.supp` and `G.induce c₂.supp`. -/
def Iso.mapConnectedComponentOfEq {G : SimpleGraph V} (f : G ≃g G)
    {c₁ c₂ : G.ConnectedComponent} (hmap : c₁.map f.toHom = c₂) :
    G.induce c₁.supp ≃g G.induce c₂.supp where
  toFun v := ⟨f v.val, by
    change G.connectedComponentMk (f v.val) = c₂
    exact (ConnectedComponent.map_mk f.toHom v.val).symm.trans
      ((congrArg (ConnectedComponent.map f.toHom) v.property).trans hmap)⟩
  invFun w := ⟨f.symm w.val, by
    change G.connectedComponentMk (f.symm w.val) = c₁
    rcases c₁.exists_rep with ⟨u, rfl⟩
    have hw : G.connectedComponentMk w.val = G.connectedComponentMk (f u) :=
      w.property.trans (hmap.symm.trans (ConnectedComponent.map_mk f.toHom u))
    have hstep := congrArg (ConnectedComponent.map f.symm.toHom) hw
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk] at hstep
    change G.connectedComponentMk (f.symm w.val) = G.connectedComponentMk (f.symm (f u)) at hstep
    rwa [f.symm_apply_apply] at hstep⟩
  left_inv v := Subtype.ext (f.symm_apply_apply v.val)
  right_inv w := Subtype.ext (f.apply_symm_apply w.val)
  map_rel_iff' := f.map_rel_iff

/-- Extend an automorphism of a single connected component to the ambient graph by fixing all
vertices outside the component. -/
noncomputable def extendConnectedComponentIso {G : SimpleGraph V} (c : G.ConnectedComponent)
    (e : G.induce c.supp ≃g G.induce c.supp) : G ≃g G := by
  classical
  refine
    { toFun := fun v ↦ if hv : v ∈ c.supp then (e ⟨v, hv⟩).val else v
      invFun := fun v ↦ if hv : v ∈ c.supp then (e.symm ⟨v, hv⟩).val else v
      left_inv := fun v ↦ by
        by_cases hv : v ∈ c.supp
        · simp [hv, (e ⟨v, hv⟩).property]
        · simp [hv]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ c.supp
        · simp [hv, (e.symm ⟨v, hv⟩).property]
        · simp [hv]
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (if hv : a ∈ c.supp then (e ⟨a, hv⟩).val else a)
          (if hv : b ∈ c.supp then (e ⟨b, hv⟩).val else b) ↔ G.Adj a b
        by_cases ha : a ∈ c.supp <;> by_cases hb : b ∈ c.supp
        · rw [dite_eq_left ha, dite_eq_left hb]
          exact e.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
        · rw [dite_eq_left ha, dite_eq_right hb]
          refine ⟨fun hadj ↦ (hb ?_).elim, fun hadj ↦ (hb ?_).elim⟩
          · exact (ConnectedComponent.sound hadj.symm.reachable).trans (e ⟨a, ha⟩).property
          · exact (ConnectedComponent.sound hadj.symm.reachable).trans ha
        · rw [dite_eq_right ha, dite_eq_left hb]
          refine ⟨fun hadj ↦ (ha ?_).elim, fun hadj ↦ (ha ?_).elim⟩
          · exact (ConnectedComponent.sound hadj.reachable).trans (e ⟨b, hb⟩).property
          · exact (ConnectedComponent.sound hadj.reachable).trans hb
        · rw [dite_eq_right ha, dite_eq_right hb] }

private lemma extendConnectedComponentIso_apply_mem {G : SimpleGraph V} (c : G.ConnectedComponent)
    (e : G.induce c.supp ≃g G.induce c.supp) {v : V} (hv : v ∈ c.supp) :
    extendConnectedComponentIso c e v = (e ⟨v, hv⟩).val := by
  classical
  change (if h : v ∈ c.supp then (e ⟨v, h⟩).val else v) = (e ⟨v, hv⟩).val
  rw [dite_eq_left hv]

/-- Every connected component of a quasi-transitive graph is quasi-transitive. -/
theorem IsQuasiTransitive.connectedComponent_isQuasiTransitive {G : SimpleGraph V}
    (hqt : G.IsQuasiTransitive) (c : G.ConnectedComponent) :
    (G.induce c.supp).IsQuasiTransitive := by
  classical
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let ι : MulAction.orbitRel.Quotient (G.induce c.supp ≃g G.induce c.supp) c.supp →
      MulAction.orbitRel.Quotient (G ≃g G) V :=
    Quotient.lift (fun v ↦ Quotient.mk _ v.val) fun v₁ v₂ ⟨e, he⟩ ↦ by
      refine Quotient.sound ⟨extendConnectedComponentIso c e, ?_⟩
      change extendConnectedComponentIso c e v₂.val = v₁.val
      rw [extendConnectedComponentIso_apply_mem c e v₂.property]
      exact congrArg Subtype.val he
  refine Finite.of_injective ι ?_
  intro q₁ q₂ hq
  induction q₁ using Quotient.ind with
  | _ v₁ =>
    induction q₂ using Quotient.ind with
    | _ v₂ =>
      obtain ⟨f, hf⟩ := Quotient.exact hq
      change f v₂.val = v₁.val at hf
      have hmap : c.map f.toHom = c := by
        have hv₂ : c = G.connectedComponentMk v₂.val := v₂.property.symm
        rw [hv₂, ConnectedComponent.map_mk]
        change G.connectedComponentMk (f v₂.val) = G.connectedComponentMk v₂.val
        rw [hf]
        exact v₁.property.trans hv₂
      exact Quotient.sound ⟨Iso.mapConnectedComponentOfEq f hmap, Subtype.ext hf⟩

/-- Every connected component of a graph induces a connected simple graph. -/
theorem connected_induce_paComp {G : SimpleGraph V} (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  classical
  rcases c.exists_rep with ⟨u, rfl⟩
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u, rfl⟩⟩⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (x.property.trans y.property.symm)
  refine ⟨p.induce (G.connectedComponentMk u).supp fun z hz ↦ ?_⟩
  exact (ConnectedComponent.sound ⟨p.takeUntil z hz⟩).symm.trans x.property

/-- A ray lies entirely in a single connected component of `G`. -/
theorem Ray.connectedComponentMk_eq {G : SimpleGraph V} (r : G.Ray) (n : ℕ) :
    G.connectedComponentMk (r.val n) = G.connectedComponentMk (r.val 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ConnectedComponent.sound (r.adj n).symm.reachable).trans ih

/-- Lift a ray of `G` into the connected component containing its starting vertex. -/
def Ray.toConnectedComponent {G : SimpleGraph V} (r : G.Ray) :
    (G.induce (G.connectedComponentMk (r.val 0)).supp).Ray :=
  ⟨fun n ↦ ⟨r.val n, r.connectedComponentMk_eq n⟩,
    fun _ _ h ↦ r.injective (congrArg Subtype.val h), fun n ↦ r.adj n⟩

/-- Two equivalent rays in `G` lie in the same connected component of `G`. -/
theorem RayEquiv.connectedComponentMk_eq {G : SimpleGraph V} {r₁ r₂ : G.Ray}
    (h : G.RayEquiv r₁ r₂) :
    G.connectedComponentMk (r₁.val 0) = G.connectedComponentMk (r₂.val 0) := by
  obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent Set.finite_empty
  obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent Set.finite_empty
  obtain ⟨_, hc₁⟩ := hN₁ N₁ le_rfl
  obtain ⟨_, hc₂⟩ := (h Set.finite_empty) ▸ hN₂ N₂ le_rfl
  obtain ⟨p⟩ := ConnectedComponent.exact (hc₁.trans hc₂.symm)
  have hmid : G.connectedComponentMk (r₁.val N₁) = G.connectedComponentMk (r₂.val N₂) :=
    ConnectedComponent.sound (p.map (Embedding.induce (∅ : Set V)ᶜ).toHom).reachable
  exact (r₁.connectedComponentMk_eq N₁).symm.trans (hmid.trans (r₂.connectedComponentMk_eq N₂))

/-- A quasi-transitive graph is vertex-accessible if every connected component is
vertex-accessible. -/
theorem isVertexAccessible_of_forall_connectedComponent {G : SimpleGraph V}
    (hqt : G.IsQuasiTransitive)
    (hcomp : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsVertexAccessible) :
    G.IsVertexAccessible := by
  classical
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let finQ : Fintype (MulAction.orbitRel.Quotient (G ≃g G) V) := Fintype.ofFinite _
  let kOf : MulAction.orbitRel.Quotient (G ≃g G) V → ℕ := fun q ↦
    (hcomp (G.connectedComponentMk q.out)).choose
  let Kmax : ℕ := finQ.elems.sup kOf
  refine ⟨Kmax, fun ω₁ ω₂ hne ↦ ?_⟩
  induction ω₁ using GraphEnd.ind with
  | h r₁ =>
    induction ω₂ using GraphEnd.ind with
    | h r₂ =>
      let c₁ := G.connectedComponentMk (r₁.val 0)
      let c₂ := G.connectedComponentMk (r₂.val 0)
      by_cases hc : c₁ ≠ c₂
      · refine ⟨∅, Set.finite_empty, by simp, fun heq ↦ hc ?_⟩
        have heq' : r₁.endComponent Set.finite_empty = r₂.endComponent Set.finite_empty := heq
        obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent Set.finite_empty
        obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent Set.finite_empty
        obtain ⟨_, ha₁⟩ := hN₁ N₁ le_rfl
        obtain ⟨_, ha₂⟩ := hN₂ N₂ le_rfl
        obtain ⟨p⟩ := ConnectedComponent.exact (ha₁.trans (heq'.trans ha₂.symm))
        have hmid : G.connectedComponentMk (r₁.val N₁) = G.connectedComponentMk (r₂.val N₂) :=
          ConnectedComponent.sound (p.map (Embedding.induce (∅ : Set V)ᶜ).toHom).reachable
        exact (r₁.connectedComponentMk_eq N₁).symm.trans
          (hmid.trans (r₂.connectedComponentMk_eq N₂))
      · push Not at hc
        let q := Quotient.mk (MulAction.orbitRel (G ≃g G) V) (r₁.val 0)
        have hrel : MulAction.orbitRel (G ≃g G) V q.out (r₁.val 0) :=
          Quotient.exact (Quotient.out_eq q)
        obtain ⟨f, hf⟩ := hrel
        change f (r₁.val 0) = q.out at hf
        let c₀ := G.connectedComponentMk q.out
        have hmap : c₁.map f.toHom = c₀ := by
          change (G.connectedComponentMk (r₁.val 0)).map f.toHom = G.connectedComponentMk q.out
          rw [ConnectedComponent.map_mk]
          change G.connectedComponentMk (f (r₁.val 0)) = G.connectedComponentMk q.out
          rw [hf]
        let e : G.induce c₁.supp ≃g G.induce c₀.supp := Iso.mapConnectedComponentOfEq f hmap
        have he_val : ∀ x : c₁.supp, (e x).val = f x.val := fun _ ↦ rfl
        have hk₀ := (hcomp c₀).choose_spec
        let r₁' : (G.induce c₁.supp).Ray := r₁.toConnectedComponent
        let r₂' : (G.induce c₁.supp).Ray :=
          ⟨fun n ↦ ⟨r₂.val n, (r₂.connectedComponentMk_eq n).trans hc.symm⟩,
            fun _ _ h ↦ r₂.injective (congrArg Subtype.val h), fun n ↦ r₂.adj n⟩
        have hne' : (e.mapRay r₁').toEnd ≠ (e.mapRay r₂').toEnd := by
          intro heq
          apply hne
          rw [Ray.toEnd_eq_iff]
          intro K hK
          let K' : Set c₀.supp := Subtype.val ⁻¹' (f '' K)
          have hK' : K'.Finite := (hK.image f).preimage Subtype.val_injective.injOn
          have heq' := (Ray.toEnd_eq_iff.mp heq) hK'
          obtain ⟨N₁, hN₁⟩ := (e.mapRay r₁').eventually_mem_endComponent hK'
          obtain ⟨N₂, hN₂⟩ := (e.mapRay r₂').eventually_mem_endComponent hK'
          obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent hK
          obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent hK
          let n := max (max N₁ N₂) (max M₁ M₂)
          obtain ⟨_, ha₁⟩ := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
          obtain ⟨_, ha₂⟩ := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
          obtain ⟨hb₁, hd₁⟩ := hM₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
          obtain ⟨hb₂, hd₂⟩ := hM₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
          obtain ⟨p⟩ := ConnectedComponent.exact (ha₁.trans (heq'.trans ha₂.symm))
          let φ : (G.induce c₀.supp).induce K'ᶜ →g G.induce Kᶜ :=
            { toFun := fun x ↦ ⟨f.symm x.val.val, fun hmem ↦ x.property ⟨f.symm x.val.val, hmem,
                f.apply_symm_apply x.val.val⟩⟩
              map_rel' := fun {a b} hab ↦ f.symm.map_rel_iff.mpr hab }
          have hstart : f.symm ((e.mapRay r₁').val n).val = r₁.val n := by
            change f.symm (e (r₁'.val n)).val = r₁.val n
            rw [he_val]
            exact f.symm_apply_apply (r₁.val n)
          have hend : f.symm ((e.mapRay r₂').val n).val = r₂.val n := by
            change f.symm (e (r₂'.val n)).val = r₂.val n
            rw [he_val]
            exact f.symm_apply_apply (r₂.val n)
          have hp : (G.induce Kᶜ).Reachable ⟨r₁.val n, hb₁⟩ ⟨r₂.val n, hb₂⟩ :=
            ⟨(p.map φ).copy (Subtype.ext hstart) (Subtype.ext hend)⟩
          exact hd₁.symm.trans ((ConnectedComponent.sound hp).trans hd₂)
        obtain ⟨K₀, hK₀, hcard₀, hsep₀⟩ := hk₀ hne'
        let K : Set V := f.symm '' (Subtype.val '' K₀)
        have hK : K.Finite := (hK₀.image Subtype.val).image f.symm
        have hcard : K.ncard ≤ Kmax := by
          have h1 : K.ncard ≤ (hcomp c₀).choose :=
            ((Set.ncard_image_le (hK₀.image Subtype.val)).trans
              (Set.ncard_image_le hK₀)).trans hcard₀
          exact h1.trans (Finset.le_sup (f := kOf) (finQ.complete q))
        refine ⟨K, hK, hcard, fun heq ↦ hsep₀ ?_⟩
        obtain ⟨N₁, hN₁⟩ := (e.mapRay r₁').eventually_mem_endComponent hK₀
        obtain ⟨N₂, hN₂⟩ := (e.mapRay r₂').eventually_mem_endComponent hK₀
        obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent hK
        obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent hK
        let n := max (max N₁ N₂) (max M₁ M₂)
        obtain ⟨ha₁, hc₁⟩ := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
        obtain ⟨ha₂, hc₂⟩ := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
        obtain ⟨_, hd₁⟩ := hM₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
        obtain ⟨_, hd₂⟩ := hM₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
        obtain ⟨p⟩ := ConnectedComponent.exact (hd₁.trans (heq.trans hd₂.symm))
        have hsupp : ∀ z ∈ p.support, z.val ∈ c₁.supp := fun z hz ↦ by
          have hreach : G.Reachable (r₁.val n) z.val :=
            ((p.takeUntil z hz).map (Embedding.induce Kᶜ).toHom).reachable
          exact (ConnectedComponent.sound hreach.symm).trans (r₁.connectedComponentMk_eq n)
        let p_ind := p.induce {z : (Kᶜ : Set V) | z.val ∈ c₁.supp} fun z hz ↦ hsupp z hz
        let ψ : (G.induce Kᶜ).induce {z : (Kᶜ : Set V) | z.val ∈ c₁.supp} →g
            (G.induce c₀.supp).induce K₀ᶜ :=
          { toFun := fun x ↦ ⟨e ⟨x.val.val, x.property⟩, fun hmem ↦
              x.val.property ⟨(e ⟨x.val.val, x.property⟩).val, ⟨_, hmem, rfl⟩, by
                rw [he_val]; exact f.symm_apply_apply x.val.val⟩⟩
            map_rel' := fun {a b} hab ↦ e.map_rel_iff.mpr hab }
        let p' : ((G.induce c₀.supp).induce K₀ᶜ).Walk ⟨(e.mapRay r₁').val n, ha₁⟩
            ⟨(e.mapRay r₂').val n, ha₂⟩ :=
          (p_ind.map ψ).copy rfl rfl
        exact hc₁.symm.trans ((ConnectedComponent.sound ⟨p'⟩).trans hc₂)

end ConnectedComponentReduction

section BoundedDegree

variable {V : Type u}

/-- Every locally finite quasi-transitive graph has uniformly bounded vertex degrees. -/
theorem IsQuasiTransitive.exists_degree_le {G : SimpleGraph V} [G.LocallyFinite]
    (hqt : G.IsQuasiTransitive) : ∃ Δ : ℕ, ∀ v : V, G.degree v ≤ Δ := by
  classical
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let finQ : Fintype (MulAction.orbitRel.Quotient (G ≃g G) V) := Fintype.ofFinite _
  let degOf : MulAction.orbitRel.Quotient (G ≃g G) V → ℕ := fun q ↦ G.degree q.out
  refine ⟨finQ.elems.sup degOf, fun v ↦ ?_⟩
  let q : MulAction.orbitRel.Quotient (G ≃g G) V := Quotient.mk _ v
  obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq q)
  change f v = q.out at hf
  have hdeg : G.degree v = G.degree q.out := by
    rw [← hf]
    exact (f.degree_eq v).symm
  rw [hdeg]
  exact Finset.le_sup (f := degOf) (finQ.complete q)

end BoundedDegree

section BlockReduction

variable {V : Type u}

/-- In any (possibly infinite) simple graph, every connected induced subgraph without cut vertices
is contained in a block, proved via Zorn's lemma. -/
theorem exists_paBlock_superset_inf {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (hcut : ∀ v, ¬ (G.induce B).IsCutVertex v) :
    ∃ C, G.IsBlock C ∧ B ⊆ C := by
  let P : Set (Set V) :=
    {C | (G.induce C).Connected ∧ ∀ v, ¬ (G.induce C).IsCutVertex v}
  have hBP : B ∈ P := ⟨hconn, hcut⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hne
      obtain ⟨⟨v₀, hv₀⟩⟩ := (hcP hs₀).1.nonempty
      refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨v₀, Set.mem_sUnion.mpr ⟨s₀, hs₀, hv₀⟩⟩⟩⟩
      obtain ⟨sx, hsx, hx⟩ := Set.mem_sUnion.mp x.property
      obtain ⟨sy, hsy, hy⟩ := Set.mem_sUnion.mp y.property
      obtain ⟨s, hs, hxs, hys⟩ : ∃ s ∈ c, x.val ∈ s ∧ y.val ∈ s := by
        rcases eq_or_ne sx sy with rfl | hne_s
        · exact ⟨sx, hsx, hx, hy⟩
        · rcases hch hsx hsy hne_s with hsub | hsub
          · exact ⟨sy, hsy, hsub hx, hy⟩
          · exact ⟨sx, hsx, hx, hsub hy⟩
      obtain ⟨p⟩ := (hcP hs).1.preconnected ⟨x.val, hxs⟩ ⟨y.val, hys⟩
      let ι : G.induce s →g G.induce (⋃₀ c) :=
        { toFun := fun z ↦ ⟨z.val, Set.mem_sUnion.mpr ⟨s, hs, z.property⟩⟩
          map_rel' := id }
      exact ⟨(p.map ι).copy rfl rfl⟩
    · intro v hcv
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcv
      obtain ⟨x, y, hxv, hyv, -, hall⟩ := hcv
      obtain ⟨sv, hsv, hv⟩ := Set.mem_sUnion.mp v.property
      obtain ⟨sx, hsx, hx⟩ := Set.mem_sUnion.mp x.property
      obtain ⟨sy, hsy, hy⟩ := Set.mem_sUnion.mp y.property
      have hex2 : ∀ {s₁ s₂ : Set V}, s₁ ∈ c → s₂ ∈ c → ∃ s ∈ c, s₁ ⊆ s ∧ s₂ ⊆ s := by
        intro s₁ s₂ h₁ h₂
        rcases eq_or_ne s₁ s₂ with rfl | hne_s
        · exact ⟨s₁, h₁, subset_rfl, subset_rfl⟩
        · rcases hch h₁ h₂ hne_s with h | h
          · exact ⟨s₂, h₂, h, subset_rfl⟩
          · exact ⟨s₁, h₁, subset_rfl, h⟩
      obtain ⟨s₁, hs₁, hsv₁, hsx₁⟩ := hex2 hsv hsx
      obtain ⟨s, hs, hs₁s, hsys⟩ := hex2 hs₁ hsy
      have hvs : v.val ∈ s := hs₁s (hsv₁ hv)
      have hxs : x.val ∈ s := hs₁s (hsx₁ hx)
      have hys : y.val ∈ s := hsys hy
      have hreach := (hcP hs).1.preconnected ⟨x.val, hxs⟩ ⟨y.val, hys⟩
      obtain ⟨p, hp⟩ := hreach.exists_walk_notMem_support_of_not_isCutVertex
        ((hcP hs).2 ⟨v.val, hvs⟩) (fun h ↦ hxv (Subtype.ext (congrArg (fun a : s ↦ a.val) h)))
        (fun h ↦ hyv (Subtype.ext (congrArg (fun a : s ↦ a.val) h)))
      let ι : G.induce s →g G.induce (⋃₀ c) :=
        { toFun := fun z ↦ ⟨z.val, Set.mem_sUnion.mpr ⟨s, hs, z.property⟩⟩
          map_rel' := id }
      have hmem := hall ((p.map ι).copy rfl rfl)
      rw [Walk.support_copy, Walk.support_map] at hmem
      obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hmem
      have hzeq : z = ⟨v.val, hvs⟩ := Subtype.ext (congrArg (fun a : ⋃₀ c ↦ a.val) hzv)
      exact hp (hzeq ▸ hz)
  obtain ⟨C, hBC, hmax⟩ := zorn_subset_nonempty P hchain B hBP
  refine ⟨C, isBlock_iff.mpr ⟨hmax.prop.1, hmax.prop.2, fun {D} hDc hDcut hCD ↦ ?_⟩, hBC⟩
  exact hmax.eq_of_subset ⟨hDc, hDcut⟩ hCD

/-- Every edge of an arbitrary simple graph has both endpoints in a unique block. -/
theorem Adj.existsUnique_isBlock_superset_pair_infinite {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : ∃! B, G.IsBlock B ∧ {u, v} ⊆ B := by
  obtain ⟨B, hB, huvB⟩ := exists_paBlock_superset_inf
    (G.induce_pair_connected_of_adj h) (G.not_isCutVertex_induce_pair u v)
  refine ⟨B, ⟨hB, huvB⟩, fun C ⟨hC, huvC⟩ ↦ ?_⟩
  exact hC.eq_of_adj_mem hB h (huvC (by simp)) (huvC (by simp)) (huvB (by simp)) (huvB (by simp))

/-- Transport of an induced subgraph along a graph isomorphism. -/
def Iso.paIndImg {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : Set V) : G.induce s ≃g H.induce (e '' s) where
  toFun x := ⟨e x.val, x.val, x.property, rfl⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨x, hx, hxy⟩ := y.property
    rw [← hxy, e.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff

/-- In a locally finite graph, only finitely many blocks contain a given vertex. -/
theorem finite_isBlock_mem {G : SimpleGraph V} [G.LocallyFinite] (v : V) :
    {B : Set V | G.IsBlock B ∧ v ∈ B}.Finite := by
  classical
  by_cases hiso : G.IsIsolated v
  · refine (Set.finite_singleton ({v} : Set V)).subset ?_
    rintro B ⟨hB, hvB⟩
    rw [Set.mem_singleton_iff]
    exact ((G.isBlock_singleton_iff_isIsolated v).mpr hiso).eq_of_subset hB.connected
      hB.not_isCutVertex (Set.singleton_subset_iff.mpr hvB) |>.symm
  · let f : G.neighborSet v → Set V := fun w ↦
      (w.property.existsUnique_isBlock_superset_pair_infinite).choose
    refine (Set.finite_univ (α := G.neighborSet v)).image f |>.subset ?_
    rintro B ⟨hB, hvB⟩
    obtain ⟨w, hwB, hvw⟩ := hB.exists_adj_of_not_isIsolated_mem hiso hvB
    refine ⟨⟨w, hvw⟩, trivial, ?_⟩
    have huniq := (hvw.existsUnique_isBlock_superset_pair_infinite).choose_spec
    exact (huniq.2 B ⟨hB, Set.pair_subset hvB hwB⟩).symm

/-- Every block of a locally finite quasi-transitive graph induces a quasi-transitive graph. -/
theorem IsBlock.isQuasiTransitive {G : SimpleGraph V} [G.LocallyFinite]
    (hqt : G.IsQuasiTransitive) {B : Set V} (hB : G.IsBlock B) :
    (G.induce B).IsQuasiTransitive := by
  classical
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let Q := MulAction.orbitRel.Quotient (G ≃g G) V
  let Pair : Type u := Σ q : Q, {C : Set V // G.IsBlock C ∧ q.out ∈ C}
  have _ : ∀ q : Q, Finite {C : Set V // G.IsBlock C ∧ q.out ∈ C} := fun q ↦
    (finite_isBlock_mem q.out).to_subtype
  have _ : Finite Pair := Finite.instSigma
  let chooseIso (v : V) : G ≃g G :=
    (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (G ≃g G) V) v))).choose
  have hchooseIso (v : V) :
      chooseIso v v = (Quotient.mk (MulAction.orbitRel (G ≃g G) V) v).out :=
    (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (G ≃g G) V) v))).choose_spec
  let mapPair (v : B) : Pair :=
    ⟨Quotient.mk _ v.val, ⟨chooseIso v.val '' B, hB.image (chooseIso v.val),
      ⟨v.val, v.property, hchooseIso v.val⟩⟩⟩
  let ι : MulAction.orbitRel.Quotient (G.induce B ≃g G.induce B) B → Pair :=
    fun o ↦ mapPair o.out
  refine Finite.of_injective ι ?_
  intro o₁ o₂ heq
  have hq : Quotient.mk (MulAction.orbitRel (G ≃g G) V) o₁.out.val =
      Quotient.mk (MulAction.orbitRel (G ≃g G) V) o₂.out.val := congrArg Sigma.fst heq
  have hC : chooseIso o₁.out.val '' B = chooseIso o₂.out.val '' B :=
    congrArg (fun p : Pair ↦ p.2.val) heq
  let g : G ≃g G := (chooseIso o₂.out.val).trans (chooseIso o₁.out.val).symm
  have hgB : g '' B = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hmem : chooseIso o₂.out.val y ∈ chooseIso o₁.out.val '' B := hC ▸ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hmem
      have : g y = z := by
        change (chooseIso o₁.out.val).symm (chooseIso o₂.out.val y) = z
        rw [← hzy, RelIso.symm_apply_apply]
      exact this ▸ hz
    · intro hx
      have hmem : chooseIso o₁.out.val x ∈ chooseIso o₂.out.val '' B := hC.symm ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hmem
      refine ⟨y, hy, ?_⟩
      change (chooseIso o₁.out.val).symm (chooseIso o₂.out.val y) = x
      rw [hyx, RelIso.symm_apply_apply]
  have hgv : g o₂.out.val = o₁.out.val := by
    change (chooseIso o₁.out.val).symm (chooseIso o₂.out.val o₂.out.val) = o₁.out.val
    rw [hchooseIso o₂.out.val, ← hq, ← hchooseIso o₁.out.val, RelIso.symm_apply_apply]
  let e : G.induce B ≃g G.induce B :=
    { toFun := fun x ↦ ⟨g x.val, by
        have hx : g x.val ∈ g '' B := ⟨x.val, x.property, rfl⟩
        rwa [hgB] at hx⟩
      invFun := fun y ↦ ⟨g.symm y.val, by
        have hy : y.val ∈ g '' B := by rw [hgB]; exact y.property
        obtain ⟨z, hz, hzy⟩ := hy
        rw [← hzy, g.symm_apply_apply]
        exact hz⟩
      left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (g.apply_symm_apply y.val)
      map_rel_iff' := g.map_rel_iff }
  have hout : Quotient.mk (MulAction.orbitRel (G.induce B ≃g G.induce B) B) o₁.out =
      Quotient.mk (MulAction.orbitRel (G.induce B ≃g G.induce B) B) o₂.out :=
    Quotient.sound ⟨e, Subtype.ext hgv⟩
  rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
  exact hout

/-- A ray cannot leave a block and later return to it. -/
theorem Ray.block_convex {G : SimpleGraph V} (r : G.Ray) {B : Set V} (hB : G.IsBlock B)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hi : r.val i ∈ B) (hk : r.val k ∈ B) :
    r.val j ∈ B := by
  classical
  by_contra hj
  have hex : ∃ m, i ≤ m ∧ m < k ∧ r.val m ∈ B ∧ r.val (m + 1) ∉ B := by
    have hS : {m | m ≤ j ∧ r.val m ∈ B}.Finite := (Set.finite_Iic j).subset fun m hm ↦ hm.1
    have hne : {m | m ≤ j ∧ r.val m ∈ B}.Nonempty := ⟨i, hij, hi⟩
    let m := hS.toFinset.max' (hS.toFinset_nonempty.mpr hne)
    have hm_mem : m ≤ j ∧ r.val m ∈ B := (hS.mem_toFinset).mp (Finset.max'_mem _ _)
    have hm_ge : i ≤ m := Finset.le_max' _ i ((hS.mem_toFinset).mpr ⟨hij, hi⟩)
    have hmj : m < j := lt_of_le_of_ne hm_mem.1 (fun heq ↦ hj (heq ▸ hm_mem.2))
    have hm1 : r.val (m + 1) ∉ B := fun hmem ↦ by
      have hle : m + 1 ≤ m := Finset.le_max' _ (m + 1) ((hS.mem_toFinset).mpr ⟨hmj, hmem⟩)
      omega
    exact ⟨m, hm_ge, lt_of_lt_of_le hmj hjk, hm_mem.2, hm1⟩
  obtain ⟨m, _, hmk, hmB, hm1B⟩ := hex
  obtain ⟨C, ⟨hC, hm1C⟩, _⟩ := (r.adj m).existsUnique_isBlock_superset_pair_infinite
  have hBC : B ≠ C := fun heq ↦ hm1B (heq ▸ hm1C (by simp))
  have hwalk : ∀ (d : ℕ), ∃ p : G.Walk (r.val (m + 1)) (r.val (m + 1 + d)),
      ∀ z ∈ p.support, ∃ t, m + 1 ≤ t ∧ z = r.val t := by
    intro d
    induction d with
    | zero => exact ⟨.nil, fun z hz ↦ ⟨m + 1, le_rfl, List.mem_singleton.mp hz⟩⟩
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.concat (r.adj (m + 1 + d)), fun z hz ↦ ?_⟩
      rw [Walk.support_concat] at hz
      rcases List.mem_append.mp hz with h | h
      · exact hp z h
      · exact ⟨m + 1 + d + 1, by omega, List.mem_singleton.mp h⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmk)
  obtain ⟨p, hp⟩ := hwalk d
  have hmem : r.val m ∈ p.support :=
    hC.mem_support_of_ne hB hBC.symm (hm1C (by simp)) hmB (hm1C (by simp)) (hd ▸ hk) p
  obtain ⟨t, ht, hrt⟩ := hp (r.val m) hmem
  have : m = t := r.injective hrt
  omega

/-- Every walk between two vertices of a block `B` avoiding a set `S ⊆ B` can be replaced by a walk
inside `G.induce (B \ S)`. -/
theorem reachable_induce_sdiff_of_walk_block {G : SimpleGraph V} {B S : Set V}
    (hB : G.IsBlock B) {u v : V} (huB : u ∈ B) (hvB : v ∈ B)
    (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∉ S) :
    (G.induce (B \ S)).Reachable ⟨u, huB, hp u p.start_mem_support⟩
      ⟨v, hvB, hp v p.end_mem_support⟩ := by
  classical
  suffices hstrong : ∀ (n : ℕ) {a b : V} (haB : a ∈ B) (hbB : b ∈ B)
      (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∉ S), q.length = n →
      (G.induce (B \ S)).Reachable ⟨a, haB, hq a q.start_mem_support⟩
        ⟨b, hbB, hq b q.end_mem_support⟩ from
    hstrong p.length huB hvB p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b haB hbB q hq hlen
    cases q with
    | nil => exact .refl _
    | @cons _ y _ hxy q' =>
      by_cases hyB : y ∈ B
      · have hadj : (G.induce (B \ S)).Adj ⟨a, haB, hq a (Walk.start_mem_support _)⟩
            ⟨y, hyB, hq y (List.mem_cons_of_mem a q'.start_mem_support)⟩ := hxy
        have htail := ih q'.length (by simp [← hlen]) hyB hbB q'
          (fun w hw ↦ hq w (List.mem_cons_of_mem a hw)) rfl
        exact hadj.reachable.trans htail
      · obtain ⟨C, ⟨hC, hxyC⟩, _⟩ := hxy.existsUnique_isBlock_superset_pair_infinite
        have hBC : B ≠ C := fun heq ↦ hyB (heq ▸ hxyC (by simp))
        have hxmem : a ∈ q'.support :=
          hC.mem_support_of_ne hB hBC.symm (hxyC (by simp)) haB (hxyC (by simp)) hbB q'
        let q'' := q'.dropUntil a hxmem
        have hlt : q''.length < n := by
          have hle : q''.length ≤ q'.length := q'.length_dropUntil_le_length hxmem
          simp only [Walk.length_cons] at hlen
          omega
        exact ih q''.length hlt haB hbB q'' (fun w hw ↦
          hq w (List.mem_cons_of_mem a (q'.support_dropUntil_subset_support hxmem hw))) rfl

/-- Connected-to-2-connected reduction for vertex-accessibility: a connected locally finite
quasi-transitive graph is vertex-accessible if every 2-vertex-connected block is
vertex-accessible. -/
theorem isVertexAccessible_of_forall_isBlock_twoConnected {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive)
    (hblock : ∀ B : Set V, G.IsBlock B → (G.induce B).IsVertexConnected 2 →
      (G.induce B).IsVertexAccessible) : G.IsVertexAccessible := by
  classical
  have hblock_all : ∀ B : Set V, G.IsBlock B → (G.induce B).IsVertexAccessible := by
    intro B hB
    by_cases h3 : 3 ≤ B.encard
    · exact hblock B hB (hB.isVertexConnected_two h3)
    · have hlt3 : B.encard < 3 := lt_of_not_ge h3
      have hfin : B.Finite := Set.encard_lt_top_iff.mp (lt_trans hlt3 (by decide))
      have _ : Finite B := hfin.to_subtype
      have _ : Subsingleton (G.induce B).GraphEnd := by
        have _ : IsEmpty (G.induce B).GraphEnd := isEmpty_graphEnd_of_finite (G.induce B)
        infer_instance
      exact ⟨0, fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim⟩
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let Q := MulAction.orbitRel.Quotient (G ≃g G) V
  let Pair : Type u := Σ q : Q, {C : Set V // G.IsBlock C ∧ q.out ∈ C}
  have _ : ∀ q : Q, Finite {C : Set V // G.IsBlock C ∧ q.out ∈ C} := fun q ↦
    (finite_isBlock_mem q.out).to_subtype
  let finP : Fintype Pair := Fintype.ofFinite Pair
  let kOf : Pair → ℕ := fun p ↦ (hblock_all p.2.val p.2.property.1).choose
  let Kmax : ℕ := max 1 (finP.elems.sup kOf)
  have hKmax_block : ∀ B : Set V, G.IsBlock B →
      ∃ k ≤ Kmax, ∀ {ω₁ ω₂ : (G.induce B).GraphEnd}, ω₁ ≠ ω₂ →
        ∃ (K : Set B) (hK : K.Finite), K.ncard ≤ k ∧
          ω₁.endComponent hK ≠ ω₂.endComponent hK := fun B hB ↦ by
    obtain ⟨v₀, hv₀⟩ := hB.nonempty
    let q : Q := Quotient.mk _ v₀
    obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq q)
    change f v₀ = q.out at hf
    let B₀ : Set V := f '' B
    have hB₀ : G.IsBlock B₀ := hB.image f
    have hqB₀ : q.out ∈ B₀ := ⟨v₀, hv₀, hf⟩
    let p : Pair := ⟨q, ⟨B₀, hB₀, hqB₀⟩⟩
    have hacc₀ : (G.induce B₀).IsVertexAccessible := hblock_all B₀ hB₀
    have hk₀ := hacc₀.choose_spec
    refine ⟨hacc₀.choose, (Finset.le_sup (f := kOf) (finP.complete p)).trans (le_max_right 1 _),
      ?_⟩
    intro ω₁ ω₂ hne
    let e : G.induce B ≃g G.induce B₀ := f.paIndImg B
    have hne' : e.paMapE ω₁ ≠ e.paMapE ω₂ := fun h ↦ hne (e.mapEnd_injective h)
    obtain ⟨K₀, hK₀, hcard₀, hsep₀⟩ := hk₀ hne'
    refine ⟨e.symm '' K₀, hK₀.image e.symm, (Set.ncard_image_le hK₀).trans hcard₀, fun heq ↦ ?_⟩
    apply hsep₀
    induction ω₁ using GraphEnd.ind with
    | h r₁ =>
      induction ω₂ using GraphEnd.ind with
      | h r₂ =>
        have heq' : r₁.endComponent (hK₀.image e.symm) = r₂.endComponent (hK₀.image e.symm) := heq
        obtain ⟨N₁, hN₁⟩ := (e.mapRay r₁).eventually_mem_endComponent hK₀
        obtain ⟨N₂, hN₂⟩ := (e.mapRay r₂).eventually_mem_endComponent hK₀
        obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent (hK₀.image e.symm)
        obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent (hK₀.image e.symm)
        let n := max (max N₁ N₂) (max M₁ M₂)
        obtain ⟨ha₁, hc₁⟩ := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
        obtain ⟨ha₂, hc₂⟩ := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
        obtain ⟨_, hd₁⟩ := hM₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
        obtain ⟨_, hd₂⟩ := hM₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
        obtain ⟨w⟩ := ConnectedComponent.exact (hd₁.trans (heq'.trans hd₂.symm))
        let φ : (G.induce B).induce (e.symm '' K₀)ᶜ →g (G.induce B₀).induce K₀ᶜ :=
          { toFun := fun x ↦ ⟨e x.val, fun hmem ↦ x.property ⟨e x.val, hmem, e.symm_apply_apply
              x.val⟩⟩
            map_rel' := fun {a b} hab ↦ e.map_rel_iff.mpr hab }
        have hw : ((G.induce B₀).induce K₀ᶜ).Reachable ⟨(e.mapRay r₁).val n, ha₁⟩
            ⟨(e.mapRay r₂).val n, ha₂⟩ := ⟨(w.map φ).copy rfl rfl⟩
        exact hc₁.symm.trans ((ConnectedComponent.sound hw).trans hc₂)
  refine ⟨Kmax, fun ω₁ ω₂ hne ↦ ?_⟩
  induction ω₁ using GraphEnd.ind with
  | h r₁ =>
    induction ω₂ using GraphEnd.ind with
    | h r₂ =>
      have hsep_of_untrapped : ∀ (ra rb : G.Ray), ra.toEnd ≠ rb.toEnd →
          (∀ B : Set V, G.IsBlock B → ¬ ∃ N, ∀ n ≥ N, ra.val n ∈ B) →
          ∃ v : V, ra.toEnd.endComponent (Set.finite_singleton v) ≠
            rb.toEnd.endComponent (Set.finite_singleton v) := by
        intro ra rb hrne huntrapped
        obtain ⟨p₀⟩ := hconn.preconnected (ra.val 0) (rb.val 0)
        have hnot_inf : ¬ ∀ N, ∃ n ≥ N, ra.val n ∈ Set.range rb.val := by
          intro hinf
          apply hrne
          rw [Ray.toEnd_eq_iff]
          intro K hK
          obtain ⟨N₁, hN₁⟩ := ra.eventually_mem_endComponent hK
          obtain ⟨N₂, hN₂⟩ := rb.eventually_mem_endComponent hK
          have hfin_pre : {m : ℕ | ∃ t < N₂, ra.val m = rb.val t}.Finite := by
            refine ((Set.finite_Iio N₂).image rb.val).preimage ra.injective.injOn |>.subset ?_
            rintro m ⟨t, ht, hEq⟩
            exact ⟨t, ht, hEq.symm⟩
          obtain ⟨M, hM⟩ := hfin_pre.bddAbove
          obtain ⟨n, hn, t, ht⟩ := hinf (max N₁ (M + 1))
          have htN₂ : N₂ ≤ t := by
            by_contra hlt
            have hle := hM ⟨t, Nat.lt_of_not_ge hlt, ht.symm⟩
            have : M + 1 ≤ n := le_trans (le_max_right _ _) hn
            omega
          obtain ⟨_, hc₁⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
          obtain ⟨_, hc₂⟩ := hN₂ t htN₂
          have hpt : (⟨ra.val n, (hN₁ n (le_trans (le_max_left _ _) hn)).1⟩ : (Kᶜ : Set V)) =
              ⟨rb.val t, (hN₂ t htN₂).1⟩ := Subtype.ext ht.symm
          exact hc₁.symm.trans ((congrArg (G.induce Kᶜ).connectedComponentMk hpt).trans hc₂)
        push Not at hnot_inf
        obtain ⟨N_disj, hN_disj⟩ := hnot_inf
        have hfin_p₀ : {m : ℕ | ra.val m ∈ p₀.support}.Finite :=
          p₀.support.finite_toSet.preimage ra.injective.injOn
        obtain ⟨M_p, hMp⟩ := (hfin_p₀.insert 0).bddAbove
        let N₀ := max N_disj (M_p + 1)
        obtain ⟨B₀, ⟨hB₀, h01⟩, _⟩ := (ra.adj N₀).existsUnique_isBlock_superset_pair_infinite
        have hnot_stay := huntrapped B₀ hB₀
        push Not at hnot_stay
        obtain ⟨k, hk, hkB₀⟩ := hnot_stay (N₀ + 1)
        have hex_exit : ∃ m, N₀ ≤ m ∧ m < k ∧ ra.val m ∈ B₀ ∧ ra.val (m + 1) ∉ B₀ := by
          have hS : {m | m ≤ k ∧ ra.val m ∈ B₀}.Finite := (Set.finite_Iic k).subset fun m hm ↦ hm.1
          have hneS : {m | m ≤ k ∧ ra.val m ∈ B₀}.Nonempty :=
            ⟨N₀, by omega, h01 (by simp)⟩
          let m := hS.toFinset.max' (hS.toFinset_nonempty.mpr hneS)
          have hm_mem : m ≤ k ∧ ra.val m ∈ B₀ := (hS.mem_toFinset).mp (Finset.max'_mem _ _)
          have hm_ge : N₀ ≤ m :=
            Finset.le_max' _ N₀ ((hS.mem_toFinset).mpr ⟨by omega, h01 (by simp)⟩)
          have hmk : m < k := lt_of_le_of_ne hm_mem.1 (fun heq ↦ hkB₀ (heq ▸ hm_mem.2))
          have hm1 : ra.val (m + 1) ∉ B₀ := fun hmem ↦ by
            have hle : m + 1 ≤ m := Finset.le_max' _ (m + 1) ((hS.mem_toFinset).mpr ⟨hmk, hmem⟩)
            omega
          exact ⟨m, hm_ge, hmk, hm_mem.2, hm1⟩
        obtain ⟨m, hmN₀, _, hmB₀, hm1B₀⟩ := hex_exit
        obtain ⟨C, ⟨hC, hmC⟩, _⟩ := (ra.adj m).existsUnique_isBlock_superset_pair_infinite
        have hB₀C : B₀ ≠ C := fun heq ↦ hm1B₀ (heq ▸ hmC (by simp))
        have hvm_ne_zero : m ≠ 0 := by omega
        have hvm_notin_p₀ : ra.val m ∉ p₀.support := fun hmem ↦ by
          have hle := hMp (Set.mem_insert_of_mem 0 hmem)
          omega
        have hvm_notin_rb : ∀ t, rb.val t ≠ ra.val m := fun t ht ↦
          hN_disj m (le_trans (le_max_left _ _) hmN₀) ⟨t, ht⟩
        refine ⟨ra.val m, fun heq ↦ ?_⟩
        obtain ⟨N₁, hN₁⟩ := ra.eventually_mem_endComponent (Set.finite_singleton (ra.val m))
        obtain ⟨N₂, hN₂⟩ := rb.eventually_mem_endComponent (Set.finite_singleton (ra.val m))
        let n₁ := max N₁ (m + 1)
        obtain ⟨ha₁, hc₁⟩ := hN₁ n₁ (le_max_left _ _)
        obtain ⟨ha₂, hc₂⟩ := hN₂ N₂ le_rfl
        obtain ⟨w⟩ := ConnectedComponent.exact (hc₁.trans (heq.trans hc₂.symm))
        have hwalk_ra : ∀ (a b : ℕ), a ≤ b → ∃ q : G.Walk (ra.val a) (ra.val b),
            ∀ z ∈ q.support, ∃ t, a ≤ t ∧ t ≤ b ∧ z = ra.val t := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => exact ⟨.nil, fun z hz ↦ ⟨a, le_rfl, le_rfl, List.mem_singleton.mp hz⟩⟩
          | succ d ih =>
            obtain ⟨q, hq⟩ := ih (by omega)
            refine ⟨q.concat (ra.adj (a + d)), fun z hz ↦ ?_⟩
            rw [Walk.support_concat] at hz
            rcases List.mem_append.mp hz with h | h
            · obtain ⟨t, h1, h2, rfl⟩ := hq z h
              exact ⟨t, h1, by omega, rfl⟩
            · exact ⟨a + d + 1, by omega, le_rfl, List.mem_singleton.mp h⟩
        have hwalk_rb : ∀ (b : ℕ), ∃ q : G.Walk (rb.val 0) (rb.val b),
            ∀ z ∈ q.support, ∃ t, z = rb.val t := by
          intro b
          induction b with
          | zero => exact ⟨.nil, fun z hz ↦ ⟨0, List.mem_singleton.mp hz⟩⟩
          | succ b ih =>
            obtain ⟨q, hq⟩ := ih
            refine ⟨q.concat (rb.adj b), fun z hz ↦ ?_⟩
            rw [Walk.support_concat] at hz
            rcases List.mem_append.mp hz with h | h
            · exact hq z h
            · exact ⟨b + 1, List.mem_singleton.mp h⟩
        obtain ⟨q_tail, hq_tail⟩ := hwalk_ra (m + 1) n₁ (le_max_right _ _)
        obtain ⟨q_rb, hq_rb⟩ := hwalk_rb N₂
        obtain ⟨q_head, hq_head⟩ := hwalk_ra 0 N₀ (Nat.zero_le _)
        have hN₀_lt_m : N₀ < m := by
          by_contra hle
          have hm_eq : m = N₀ := by omega
          rw [hm_eq] at hm1B₀
          exact hm1B₀ (h01 (by simp))
        let wG : G.Walk (ra.val n₁) (rb.val N₂) :=
            w.map (Embedding.induce ({ra.val m} : Set V)ᶜ).toHom
        let full : G.Walk (ra.val (m + 1)) (ra.val N₀) :=
          ((q_tail.append wG).append q_rb.reverse).append (p₀.reverse.append q_head)
        have hmem := hC.mem_support_of_ne hB₀ hB₀C.symm (hmC (by simp)) hmB₀
          (hmC (by simp)) (h01 (by simp)) full
        simp only [full, Walk.mem_support_append_iff, Walk.support_reverse,
          List.mem_reverse] at hmem
        rcases hmem with (((h | h) | h) | (h | h))
        · obtain ⟨t, ht1, _, hrt⟩ := hq_tail (ra.val m) h
          have := ra.injective hrt; omega
        · have h' : ra.val m ∈ (w.map (Embedding.induce ({ra.val m} : Set V)ᶜ).toHom).support := h
          rw [Walk.support_map] at h'
          obtain ⟨⟨z, hz⟩, -, rfl⟩ := List.mem_map.mp h'
          exact hz rfl
        · obtain ⟨t, ht⟩ := hq_rb (ra.val m) h
          exact hvm_notin_rb t ht.symm
        · exact hvm_notin_p₀ h
        · obtain ⟨t, _, ht2, hrt⟩ := hq_head (ra.val m) h
          have := ra.injective hrt; omega
      by_cases h1 : ∃ B : Set V, G.IsBlock B ∧ ∃ N, ∀ n ≥ N, r₁.val n ∈ B
      · by_cases h2 : ∃ B : Set V, G.IsBlock B ∧ ∃ N, ∀ n ≥ N, r₂.val n ∈ B
        · obtain ⟨B₁, hB₁, N₁, hN₁⟩ := h1
          obtain ⟨B₂, hB₂, N₂, hN₂⟩ := h2
          by_cases hBeq : B₁ = B₂
          · subst hBeq
            obtain ⟨k, hk, haccB⟩ := hKmax_block B₁ hB₁
            let r₁' : (G.induce B₁).Ray :=
              ⟨fun n ↦ ⟨r₁.val (N₁ + n), hN₁ (N₁ + n) (Nat.le_add_right _ _)⟩,
                fun _ _ h ↦ Nat.add_left_cancel (r₁.injective (congrArg Subtype.val h)),
                fun n ↦ r₁.adj (N₁ + n)⟩
            let r₂' : (G.induce B₁).Ray :=
              ⟨fun n ↦ ⟨r₂.val (N₂ + n), hN₂ (N₂ + n) (Nat.le_add_right _ _)⟩,
                fun _ _ h ↦ Nat.add_left_cancel (r₂.injective (congrArg Subtype.val h)),
                fun n ↦ r₂.adj (N₂ + n)⟩
            have hne' : r₁'.toEnd ≠ r₂'.toEnd := by
              intro heq
              apply hne
              rw [Ray.toEnd_eq_iff]
              intro K hK
              let K' : Set B₁ := Subtype.val ⁻¹' K
              have hK' : K'.Finite := hK.preimage Subtype.val_injective.injOn
              have heq' := (Ray.toEnd_eq_iff.mp heq) hK'
              obtain ⟨A₁, hA₁⟩ := r₁'.eventually_mem_endComponent hK'
              obtain ⟨A₂, hA₂⟩ := r₂'.eventually_mem_endComponent hK'
              obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent hK
              obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent hK
              let n := max (max A₁ A₂) (max M₁ M₂)
              obtain ⟨_, ha₁⟩ := hA₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
              obtain ⟨_, ha₂⟩ := hA₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
              obtain ⟨hb₁, hd₁⟩ := hM₁ (N₁ + n) (le_trans (le_trans (le_max_left _ _)
                (le_max_right _ _)) (Nat.le_add_left _ _))
              obtain ⟨hb₂, hd₂⟩ := hM₂ (N₂ + n) (le_trans (le_trans (le_max_right _ _)
                (le_max_right _ _)) (Nat.le_add_left _ _))
              obtain ⟨p⟩ := ConnectedComponent.exact (ha₁.trans (heq'.trans ha₂.symm))
              let φ : (G.induce B₁).induce K'ᶜ →g G.induce Kᶜ :=
                { toFun := fun x ↦ ⟨x.val.val, x.property⟩
                  map_rel' := id }
              have hp : (G.induce Kᶜ).Reachable ⟨r₁.val (N₁ + n), hb₁⟩ ⟨r₂.val (N₂ + n), hb₂⟩ :=
                ⟨(p.map φ).copy rfl rfl⟩
              exact hd₁.symm.trans ((ConnectedComponent.sound hp).trans hd₂)
            obtain ⟨K₀, hK₀, hcard₀, hsep₀⟩ := haccB hne'
            let K : Set V := Subtype.val '' K₀
            have hK : K.Finite := hK₀.image Subtype.val
            refine ⟨K, hK, ((Set.ncard_image_le hK₀).trans hcard₀).trans hk, fun heq ↦ hsep₀ ?_⟩
            obtain ⟨A₁, hA₁⟩ := r₁'.eventually_mem_endComponent hK₀
            obtain ⟨A₂, hA₂⟩ := r₂'.eventually_mem_endComponent hK₀
            obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent hK
            obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent hK
            let n := max (max A₁ A₂) (max M₁ M₂)
            obtain ⟨ha₁, hc₁⟩ := hA₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
            obtain ⟨ha₂, hc₂⟩ := hA₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
            obtain ⟨_, hd₁⟩ := hM₁ (N₁ + n) (le_trans (le_trans (le_max_left _ _)
              (le_max_right _ _)) (Nat.le_add_left _ _))
            obtain ⟨_, hd₂⟩ := hM₂ (N₂ + n) (le_trans (le_trans (le_max_right _ _)
              (le_max_right _ _)) (Nat.le_add_left _ _))
            obtain ⟨p⟩ := ConnectedComponent.exact (hd₁.trans (heq.trans hd₂.symm))
            have hp_avoid : ∀ z ∈ (p.map (Embedding.induce Kᶜ).toHom).support, z ∉ K := by
              intro z hz
              rw [Walk.support_map] at hz
              obtain ⟨⟨w, hw⟩, -, rfl⟩ := List.mem_map.mp hz
              exact hw
            have hreach := reachable_induce_sdiff_of_walk_block hB₁
              (hN₁ (N₁ + n) (Nat.le_add_right _ _)) (hN₂ (N₂ + n) (Nat.le_add_right _ _))
              (p.map (Embedding.induce Kᶜ).toHom) hp_avoid
            obtain ⟨w⟩ := hreach
            let ψ : G.induce (B₁ \ K) →g (G.induce B₁).induce K₀ᶜ :=
              { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, fun hmem ↦ x.property.2 ⟨⟨x.val,
                  x.property.1⟩, hmem, rfl⟩⟩
                map_rel' := id }
            have hw : ((G.induce B₁).induce K₀ᶜ).Reachable ⟨r₁'.val n, ha₁⟩ ⟨r₂'.val n, ha₂⟩ :=
              ⟨(w.map ψ).copy rfl rfl⟩
            exact hc₁.symm.trans ((ConnectedComponent.sound hw).trans hc₂)
          · -- Distinct blocks B₁ ≠ B₂: find a single cut vertex separating them.
            have hnot_all : r₂.val (N₂ + 1) ∉ B₁ ∨ r₂.val N₂ ∉ B₁ := by
              by_contra hboth
              push Not at hboth
              exact hBeq (hB₁.eq_of_adj_mem hB₂ (r₂.adj N₂) hboth.2 hboth.1
                (hN₂ N₂ le_rfl) (hN₂ (N₂ + 1) (Nat.le_succ _)))
            obtain ⟨x₂, hx₂B₂, hx₂nB₁⟩ : ∃ x₂ ∈ B₂, x₂ ∉ B₁ := by
              rcases hnot_all with h | h
              · exact ⟨r₂.val (N₂ + 1), hN₂ (N₂ + 1) (Nat.le_succ _), h⟩
              · exact ⟨r₂.val N₂, hN₂ N₂ le_rfl, h⟩
            obtain ⟨p'⟩ := hconn.preconnected (r₁.val N₁) x₂
            have hex_last : ∀ (len : ℕ) {a b : V} (q : G.Walk a b),
                q.length = len → a ∈ B₁ → b ∉ B₁ →
                ∃ (v w : V) (q₂ : G.Walk w b),
                  v ∈ B₁ ∧ w ∉ B₁ ∧ G.Adj v w ∧ ∀ z ∈ q₂.support, z ∉ B₁ := by
              intro len
              induction len using Nat.strong_induction_on with
              | ind len ih =>
                intro a b q hlen ha hb
                cases q with
                | nil => exact (hb ha).elim
                | @cons _ y _ hxy q' =>
                  by_cases hy : y ∈ B₁
                  · exact ih q'.length (by simp [← hlen]) q' rfl hy hb
                  · by_cases hret : ∃ z ∈ q'.support, z ∈ B₁
                    · obtain ⟨z, hz, hzB⟩ := hret
                      let q'' := q'.dropUntil z hz
                      have hlt : q''.length < len := by
                        have hle : q''.length ≤ q'.length := q'.length_dropUntil_le_length hz
                        simp only [Walk.length_cons] at hlen
                        omega
                      exact ih q''.length hlt q'' rfl hzB hb
                    · push Not at hret
                      exact ⟨a, y, q', ha, hy, hxy, hret⟩
            obtain ⟨v, w, q₂, hvB₁, hwB₁, hvw, hq₂⟩ :=
              hex_last p'.length p' rfl (hN₁ N₁ le_rfl) hx₂nB₁
            obtain ⟨C, ⟨hC, hvwC⟩, _⟩ := hvw.existsUnique_isBlock_superset_pair_infinite
            have hB₁C : B₁ ≠ C := fun heq ↦ hwB₁ (heq ▸ hvwC (by simp))
            refine ⟨{v}, Set.finite_singleton v, by simp [Kmax], fun heq ↦ ?_⟩
            obtain ⟨A₁, hA₁⟩ := r₁.eventually_mem_endComponent (Set.finite_singleton v)
            obtain ⟨A₂, hA₂⟩ := r₂.eventually_mem_endComponent (Set.finite_singleton v)
            let m₁ := max A₁ N₁
            let m₂ := max A₂ N₂
            obtain ⟨_, hc₁⟩ := hA₁ m₁ (le_max_left _ _)
            obtain ⟨ha₂, hc₂⟩ := hA₂ m₂ (le_max_left _ _)
            obtain ⟨p_avoid⟩ := ConnectedComponent.exact (hc₁.trans (heq.trans hc₂.symm))
            have hv_ne_r2 : r₂.val m₂ ≠ v := ha₂
            have hv_ne_x2 : x₂ ≠ v := fun h ↦ hx₂nB₁ (h ▸ hvB₁)
            have hr2m₂B₂ : r₂.val m₂ ∈ B₂ := hN₂ m₂ (le_max_right _ _)
            have hreach_B₂ : ∃ qB : G.Walk (r₂.val m₂) x₂, v ∉ qB.support := by
              by_cases hvB₂ : v ∈ B₂
              · obtain ⟨qB, hqB⟩ :=
                  (hB₂.connected.preconnected ⟨r₂.val m₂, hr2m₂B₂⟩ ⟨x₂, hx₂B₂⟩)
                  |>.exists_walk_notMem_support_of_not_isCutVertex (hB₂.not_isCutVertex ⟨v, hvB₂⟩)
                    (fun h ↦ hv_ne_r2 (congrArg Subtype.val h))
                    (fun h ↦ hv_ne_x2 (congrArg Subtype.val h))
                refine ⟨qB.map (Embedding.induce B₂).toHom, fun hmem ↦ ?_⟩
                have hmem' : v ∈ (qB.map (Embedding.induce B₂).toHom).support := hmem
                rw [Walk.support_map] at hmem'
                obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hmem'
                exact hqB (Subtype.ext (show z.val = (⟨v, hvB₂⟩ : B₂).val from hzv) ▸ hz)
              · obtain ⟨qB⟩ := hB₂.connected.preconnected ⟨r₂.val m₂, hr2m₂B₂⟩ ⟨x₂, hx₂B₂⟩
                refine ⟨qB.map (Embedding.induce B₂).toHom, fun hmem ↦ ?_⟩
                have hmem' : v ∈ (qB.map (Embedding.induce B₂).toHom).support := hmem
                rw [Walk.support_map] at hmem'
                obtain ⟨z, -, hzv⟩ := List.mem_map.mp hmem'
                exact hvB₂ ((show z.val = v from hzv) ▸ z.property)
            obtain ⟨qB, hqB⟩ := hreach_B₂
            let pG : G.Walk (r₁.val m₁) (r₂.val m₂) :=
              p_avoid.map (Embedding.induce ({v} : Set V)ᶜ).toHom
            let full : G.Walk (r₁.val m₁) w := (pG.append qB).append q₂.reverse
            have hmem := hB₁.mem_support_of_ne hC hB₁C hvB₁ (hvwC (by simp))
              (hN₁ m₁ (le_max_right _ _)) (hvwC (by simp)) full
            simp only [full, Walk.mem_support_append_iff, Walk.support_reverse,
              List.mem_reverse] at hmem
            rcases hmem with ((h | h) | h)
            · have h' : v ∈ (p_avoid.map (Embedding.induce ({v} : Set V)ᶜ).toHom).support := h
              rw [Walk.support_map] at h'
              obtain ⟨⟨z, hz⟩, -, hzv⟩ := List.mem_map.mp h'
              exact hz hzv
            · exact hqB h
            · exact hq₂ v h hvB₁
        · obtain ⟨v, hv⟩ := hsep_of_untrapped r₂ r₁ hne.symm (fun B hB hstay ↦ h2 ⟨B, hB, hstay⟩)
          exact ⟨{v}, Set.finite_singleton v, by simp [Kmax], hv.symm⟩
      · obtain ⟨v, hv⟩ := hsep_of_untrapped r₁ r₂ hne (fun B hB hstay ↦ h1 ⟨B, hB, hstay⟩)
        exact ⟨{v}, Set.finite_singleton v, by simp [Kmax], hv⟩

end BlockReduction

end SimpleGraph

