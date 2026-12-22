module

public import PaperLib.Combinatorics.EdgeColoring.ListTotalColoring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.CutCapacity
public import TauCeti.Combinatorics.Graph.Orientation.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Indegree
public import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph

import Mathlib.Tactic.FinCases

/-!
# Normal Factor Graphs, Gauge Invariance, and Subdivision Graphs

This module develops normal factor graphs (Forney-style factor graphs on simple graphs), the
Chertkov--Chernyak / Valiant holographic gauge transformation theorem, half-edge and degree
equivalences on bipartite graph subdivisions (`SimpleGraph.subdivisionGraph`), and the canonical
orientation bijection for `Graph.ofSimpleGraph`.

## Main declarations

- `SimpleGraph.NormalFactorGraph`, `SimpleGraph.edgeRestrict`,
  `SimpleGraph.NormalFactorGraph.partitionFun`, `SimpleGraph.NormalFactorGraph.gaugeTransform`,
  `SimpleGraph.NormalFactorGraph.partitionFun_gaugeTransform`
- `SimpleGraph.perfectMatchingNFG`, `SimpleGraph.perfectMatchingNFG_def`,
  `SimpleGraph.perfectMatchingNFG_weight`, `SimpleGraph.hadamardTwo`,
  `SimpleGraph.partitionFun_perfectMatchingNFG_cycleGraph_four`,
  `SimpleGraph.partitionFun_gaugeTransform_perfectMatchingNFG_cycleGraph_four`
- `SimpleGraph.subdivisionGraphEdgeSetEquiv`,
  `SimpleGraph.subdivisionGraphEdgeFinsetEquiv`,
  `SimpleGraph.degree_subdivisionGraph_inl`, `SimpleGraph.degree_subdivisionGraph_inr`
- `SimpleGraph.orientationEquivEdgeBool`, `SimpleGraph.orientationEquivEdgeSign`,
  `SimpleGraph.NormalFactorGraph.instFintypeOfSimpleGraphOrientation`,
  `SimpleGraph.outdegree_add_indegree_eq_degree`

## References

* Ferenc Bencs, Márton Borbényi, Péter Csikvári, *Number of Eulerian orientations for
  Benjamini--Schramm convergent graph sequences*, arXiv:2409.18012 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

/-! ### 1. Normal Factor Graphs and Gauge Invariance -/

section NFGDefs

/-- A normal factor graph on a simple graph `G` with edge-state alphabet `𝒳` and weight ring `R`
assigns a local factor `weight v` to the incident edge states `G.neighborSet v → 𝒳` at each
vertex `v`. -/
@[ext]
structure NormalFactorGraph {V : Type*} (G : SimpleGraph V) (𝒳 R : Type*) where
  /-- The local factor weight at vertex `v` evaluated on incident edge states. -/
  weight : (v : V) → (G.neighborSet v → 𝒳) → R

/-- Restrict an edge configuration `σ : G.edgeSet → 𝒳` to the edges incident to vertex `v`. -/
def edgeRestrict {V : Type*} {G : SimpleGraph V} {𝒳 : Type*}
    (σ : G.edgeSet → 𝒳) (v : V) : G.neighborSet v → 𝒳 :=
  fun u ↦ σ ⟨s(v, u.val), u.property⟩

@[simp, grind =]
theorem edgeRestrict_apply {V : Type*} {G : SimpleGraph V} {𝒳 : Type*}
    (σ : G.edgeSet → 𝒳) (v : V) (u : G.neighborSet v) :
    edgeRestrict σ v u = σ ⟨s(v, u.val), u.property⟩ := rfl

private lemma edgeSet_out_adj {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj e.val.out.1 e.val.out.2 := by
  have he := e.property
  rw [← Sym2.mk_fst_out_snd_out e.val, mem_edgeSet] at he
  exact he

private lemma edgeSet_out_ne {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    e.val.out.1 ≠ e.val.out.2 :=
  (edgeSet_out_adj e).ne

private lemma edgeSet_mk_out {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    (⟨s(e.val.out.1, e.val.out.2), edgeSet_out_adj e⟩ : G.edgeSet) = e :=
  Subtype.ext (Sym2.mk_fst_out_snd_out e.val)

private lemma edgeSet_mk_out_symm {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    (⟨s(e.val.out.2, e.val.out.1), (edgeSet_out_adj e).symm⟩ : G.edgeSet) = e :=
  Subtype.ext (Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out e.val))

private lemma cfg_congr {V : Type*} {G : SimpleGraph V} {𝒳 : Type*}
    (cfg : (v : V) → G.neighborSet v → 𝒳) {v v' : V} (hv : v = v')
    {u : G.neighborSet v} {u' : G.neighborSet v'} (hu : u.val = u'.val) :
    cfg v u = cfg v' u' := by
  subst hv
  congr 1
  exact Subtype.ext hu

private lemma T_congr {V 𝒳 𝒴 R : Type*} {G : SimpleGraph V}
    (T : ∀ u v : V, G.Adj u v → Matrix 𝒴 𝒳 R)
    (τ : G.edgeSet → 𝒴) (cfg : (v : V) → G.neighborSet v → 𝒳)
    {v v' : V} (hv : v = v') {u : G.neighborSet v} {u' : G.neighborSet v'} (hu : u.val = u'.val)
    {e : G.edgeSet} (he : e.val = s(v, u.val)) :
    T v u.val u.property (τ ⟨s(v, u.val), u.property⟩) (cfg v u) =
        T v' u'.val u'.property (τ e) (cfg v' u') := by
  subst hv
  have hu' : u = u' := Subtype.ext hu
  subst hu'
  have he' : (⟨s(v, u.val), u.property⟩ : G.edgeSet) = e := Subtype.ext he.symm
  subst he'
  rfl

namespace NormalFactorGraph

section PartitionAndGauge

variable {V : Type*} {G : SimpleGraph V} {𝒳 R : Type*}

/-- The partition function of a normal factor graph `H`: the sum over all edge configurations
`σ : G.edgeSet → 𝒳` of the product of all vertex factors `H.weight v (edgeRestrict σ v)`. -/
def partitionFun [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype 𝒳] [CommSemiring R]
    (H : NormalFactorGraph G 𝒳 R) : R :=
  ∑ σ : G.edgeSet → 𝒳, ∏ v : V, H.weight v (edgeRestrict σ v)

/-- Definitional expansion of `NormalFactorGraph.partitionFun`. -/
theorem partitionFun_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype 𝒳]
    [CommSemiring R] (H : NormalFactorGraph G 𝒳 R) :
    H.partitionFun = ∑ σ : G.edgeSet → 𝒳, ∏ v : V, H.weight v (edgeRestrict σ v) := rfl

/-- The holographic (Chertkov--Chernyak / Valiant) gauge transformation of a normal factor graph
`H` by edge-end matrices `T u v h : Matrix 𝒴 𝒳 R`. At each vertex `v`, incident edges are
contracted against `T v u.1 u.2`. -/
def gaugeTransform [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype 𝒳] [CommSemiring R]
    (H : NormalFactorGraph G 𝒳 R) {𝒴 : Type*}
    (T : ∀ u v : V, G.Adj u v → Matrix 𝒴 𝒳 R) : NormalFactorGraph G 𝒴 R where
  weight v τ :=
    ∑ σ : G.neighborSet v → 𝒳,
      (∏ u : G.neighborSet v, T v u.val u.property (τ u) (σ u)) * H.weight v σ

/-- Evaluation formula for the local weights of a gauge-transformed normal factor graph. -/
@[simp]
theorem gaugeTransform_weight [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype 𝒳]
    [CommSemiring R] (H : NormalFactorGraph G 𝒳 R) {𝒴 : Type*}
    (T : ∀ u v : V, G.Adj u v → Matrix 𝒴 𝒳 R) (v : V) (τ : G.neighborSet v → 𝒴) :
    (H.gaugeTransform T).weight v τ =
      ∑ σ : G.neighborSet v → 𝒳,
        (∏ u : G.neighborSet v, T v u.val u.property (τ u) (σ u)) * H.weight v σ := rfl

private lemma sigmaNeighbor_ext {V : Type*} {G : SimpleGraph V}
    {v v' : V} {u : G.neighborSet v} (u' : V) (hvu' : G.Adj v' u')
    (hv : v = v') (hu : u.val = u') :
    (⟨v, u⟩ : Σ w : V, G.neighborSet w) = ⟨v', ⟨u', hvu'⟩⟩ := by
  subst hv
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hu))

private noncomputable def sigmaNeighborEquivEdgeProdBool [DecidableEq V] (G : SimpleGraph V) :
    (Σ v : V, G.neighborSet v) ≃ G.edgeSet × Bool where
  toFun d := (⟨s(d.1, d.2.val), d.2.property⟩, decide (d.1 = s(d.1, d.2.val).out.1))
  invFun p := match p.2 with
    | true => ⟨p.1.val.out.1, ⟨p.1.val.out.2, edgeSet_out_adj p.1⟩⟩
    | false => ⟨p.1.val.out.2, ⟨p.1.val.out.1, (edgeSet_out_adj p.1).symm⟩⟩
  left_inv := by
    rintro ⟨v, ⟨u, hvu⟩⟩
    dsimp only
    have hmk : s(v, u).out.1 = v ∨ s(v, u).out.1 = u ∧ s(v, u).out.2 = v := by
      have h := Sym2.mk_fst_out_snd_out s(v, u)
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2⟩
    by_cases hv : v = s(v, u).out.1
    · rw [decide_eq_true hv]
      have hu : s(v, u).out.2 = u := by
        have h := Sym2.mk_fst_out_snd_out s(v, u)
        rw [← hv] at h
        exact Sym2.congr_right.mp h
      exact sigmaNeighbor_ext _ hvu hv.symm hu
    · rw [decide_eq_false hv]
      have hpair : s(v, u).out.1 = u ∧ s(v, u).out.2 = v :=
        hmk.resolve_left (fun h ↦ hv h.symm)
      exact sigmaNeighbor_ext _ hvu hpair.2 hpair.1
  right_inv := by
    rintro ⟨e, b⟩
    cases b with
    | true =>
      have hmk := edgeSet_mk_out e
      have hmk1 : s(e.val.out.1, e.val.out.2) = e.val := Sym2.mk_fst_out_snd_out e.val
      refine Prod.ext hmk ?_
      dsimp only
      rw [hmk1, decide_eq_true_eq]
    | false =>
      have hmk := edgeSet_mk_out_symm e
      have hmk1 : s(e.val.out.2, e.val.out.1) = e.val :=
          Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out e.val)
      have hne : e.val.out.2 ≠ e.val.out.1 := (edgeSet_out_ne e).symm
      refine Prod.ext hmk ?_
      dsimp only
      rw [hmk1, decide_eq_false hne]

private noncomputable def compatibleDartEquivEdgeCfg (G : SimpleGraph V) (𝒳 : Type*) :
    {cfg : (v : V) → G.neighborSet v → 𝒳 //
      ∀ e : G.edgeSet,
        cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩ =
          cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩} ≃ (G.edgeSet → 𝒳) where
  toFun cfg e := cfg.val e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩
  invFun σ := ⟨edgeRestrict σ, fun e ↦ by simp [Sym2.eq_swap]⟩
  left_inv := by
    rintro ⟨cfg, hcfg⟩
    ext v u
    dsimp only [edgeRestrict]
    have hmk : s(s(v, u.val).out.1, s(v, u.val).out.2) = s(v, u.val) := Sym2.mk_fst_out_snd_out _
    rw [Sym2.eq_iff] at hmk
    rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact cfg_congr cfg h1 h2
    · exact (hcfg ⟨s(v, u.val), u.property⟩).trans (cfg_congr cfg h2 h1)
  right_inv σ := by
    ext e
    simp [edgeRestrict, edgeSet_mk_out]

private lemma gaugeTransform_prod_eq [Fintype V] [DecidableRel G.Adj]
    [CommSemiring R] {𝒴 : Type*}
    (T : ∀ u v : V, G.Adj u v → Matrix 𝒴 𝒳 R)
    (τ : G.edgeSet → 𝒴) (cfg : (v : V) → G.neighborSet v → 𝒳) :
    (∏ v : V, ∏ u : G.neighborSet v, T v u.val u.property (τ ⟨s(v, u.val), u.property⟩) (cfg v u)) =
      ∏ e : G.edgeSet,
        T e.val.out.1 e.val.out.2 (edgeSet_out_adj e) (τ e)
          (cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩) *
        T e.val.out.2 e.val.out.1 (edgeSet_out_adj e).symm (τ e)
          (cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩) := by
  classical
  rw [← Fintype.prod_sigma']
  have heq := Fintype.prod_equiv (sigmaNeighborEquivEdgeProdBool G)
    (fun d : Σ v : V, G.neighborSet v ↦
      T d.1 d.2.val d.2.property (τ ⟨s(d.1, d.2.val), d.2.property⟩) (cfg d.1 d.2))
    (fun p : G.edgeSet × Bool ↦
      match p.2 with
      | true => T p.1.val.out.1 p.1.val.out.2 (edgeSet_out_adj p.1) (τ p.1)
          (cfg p.1.val.out.1 ⟨p.1.val.out.2, edgeSet_out_adj p.1⟩)
      | false => T p.1.val.out.2 p.1.val.out.1 (edgeSet_out_adj p.1).symm (τ p.1)
          (cfg p.1.val.out.2 ⟨p.1.val.out.1, (edgeSet_out_adj p.1).symm⟩))
    (fun d ↦ by
      rcases d with ⟨v, ⟨u, hvu⟩⟩
      dsimp only [sigmaNeighborEquivEdgeProdBool, Equiv.coe_fn_mk]
      cases hb : decide (v = s(v, u).out.1)
      · have hneq := of_decide_eq_false hb
        have hm : s(v, u).out.1 = u ∧ s(v, u).out.2 = v := by
          have hmk := Sym2.mk_fst_out_snd_out s(v, u)
          rw [Sym2.eq_iff] at hmk
          exact hmk.resolve_left (fun h ↦ hneq h.1.symm)
        change T v u hvu (τ ⟨s(v, u), hvu⟩) (cfg v ⟨u, hvu⟩) =
          T s(v, u).out.2 s(v, u).out.1 (edgeSet_out_adj ⟨s(v, u), hvu⟩).symm
            (τ ⟨s(v, u), hvu⟩)
            (cfg s(v, u).out.2 ⟨s(v, u).out.1, (edgeSet_out_adj ⟨s(v, u), hvu⟩).symm⟩)
        exact T_congr T τ cfg (u := ⟨u, hvu⟩)
          (u' := ⟨s(v, u).out.1, (edgeSet_out_adj ⟨s(v, u), hvu⟩).symm⟩)
          (e := ⟨s(v, u), hvu⟩) hm.2.symm hm.1.symm rfl
      · have heqv := of_decide_eq_true hb
        have hm : s(v, u).out.2 = u := by
          have hmk := Sym2.mk_fst_out_snd_out s(v, u)
          rw [← heqv] at hmk
          exact Sym2.congr_right.mp hmk
        change T v u hvu (τ ⟨s(v, u), hvu⟩) (cfg v ⟨u, hvu⟩) =
          T s(v, u).out.1 s(v, u).out.2 (edgeSet_out_adj ⟨s(v, u), hvu⟩)
            (τ ⟨s(v, u), hvu⟩)
            (cfg s(v, u).out.1 ⟨s(v, u).out.2, edgeSet_out_adj ⟨s(v, u), hvu⟩⟩)
        exact T_congr T τ cfg (u := ⟨u, hvu⟩)
          (u' := ⟨s(v, u).out.2, edgeSet_out_adj ⟨s(v, u), hvu⟩⟩)
          (e := ⟨s(v, u), hvu⟩) heqv hm.symm rfl)
  rw [heq, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Fintype.prod_bool]

private lemma gaugeTransform_entry [DecidableEq 𝒳] {𝒴 : Type*} [Fintype 𝒴] [CommSemiring R]
    (T : ∀ u v : V, G.Adj u v → Matrix 𝒴 𝒳 R)
    (hT : ∀ u v (h : G.Adj u v), (T u v h)ᵀ * T v u h.symm = 1)
    (cfg : (v : V) → G.neighborSet v → 𝒳) (e : G.edgeSet) :
    (∑ y : 𝒴,
      T e.val.out.1 e.val.out.2 (edgeSet_out_adj e) y
        (cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩) *
      T e.val.out.2 e.val.out.1 (edgeSet_out_adj e).symm y
        (cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩)) =
      if cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩ =
          cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩
        then (1 : R) else 0 := by
  have hM := congrArg (fun M : Matrix 𝒳 𝒳 R ↦
    M (cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩)
      (cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩))
    (hT e.val.out.1 e.val.out.2 (edgeSet_out_adj e))
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hM

private lemma gaugeTransform_inner [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq 𝒳] {𝒴 : Type*} [Fintype 𝒴] [CommSemiring R]
    (T : ∀ u v : V, G.Adj u v → Matrix 𝒴 𝒳 R)
    (hT : ∀ u v (h : G.Adj u v), (T u v h)ᵀ * T v u h.symm = 1)
    (cfg : (v : V) → G.neighborSet v → 𝒳) :
    (∑ τ : G.edgeSet → 𝒴,
      ∏ v : V, ∏ u : G.neighborSet v, T v u.val u.property (τ ⟨s(v, u.val), u.property⟩)
          (cfg v u)) =
      if ∀ e : G.edgeSet,
          cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩ =
            cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩
        then (1 : R) else 0 := by
  classical
  simp_rw [gaugeTransform_prod_eq T _ cfg]
  rw [← Fintype.prod_sum (fun e y ↦
    T e.val.out.1 e.val.out.2 (edgeSet_out_adj e) y
      (cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩) *
    T e.val.out.2 e.val.out.1 (edgeSet_out_adj e).symm y
      (cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩))]
  simp_rw [gaugeTransform_entry T hT cfg, Fintype.prod_boole]

/-- **Gauge invariance theorem (Chertkov--Chernyak / Valiant holographic reduction)**:
if `(T u v h)ᵀ * T v u h.symm = 1` for every oriented edge `h : G.Adj u v`, then the gauge
transformation preserves the partition function:
`(H.gaugeTransform T).partitionFun = H.partitionFun`. -/
theorem partitionFun_gaugeTransform [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype 𝒳] [DecidableEq 𝒳] {𝒴 : Type*} [Fintype 𝒴] [CommSemiring R]
    (H : NormalFactorGraph G 𝒳 R)
    (T : ∀ u v : V, G.Adj u v → Matrix 𝒴 𝒳 R)
    (hT : ∀ u v (h : G.Adj u v), (T u v h)ᵀ * T v u h.symm = 1) :
    (H.gaugeTransform T).partitionFun = H.partitionFun := by
  rw [partitionFun_def]
  simp only [gaugeTransform_weight, edgeRestrict_apply]
  have h1 :
      ∑ τ : G.edgeSet → 𝒴,
          ∏ v : V, ∑ σv : G.neighborSet v → 𝒳,
            (∏ u : G.neighborSet v, T v u.val u.property (τ ⟨s(v, u.val), u.property⟩)
                (σv u)) * H.weight v σv =
        ∑ cfg : (v : V) → G.neighborSet v → 𝒳,
          (∑ τ : G.edgeSet → 𝒴,
            ∏ v : V, ∏ u : G.neighborSet v, T v u.val u.property (τ ⟨s(v, u.val), u.property⟩)
                (cfg v u)) *
          (∏ v : V, H.weight v (cfg v)) := by
    trans ∑ τ : G.edgeSet → 𝒴, ∑ cfg : (v : V) → G.neighborSet v → 𝒳,
        (∏ v : V, ∏ u : G.neighborSet v, T v u.val u.property (τ ⟨s(v, u.val), u.property⟩)
            (cfg v u)) *
        (∏ v : V, H.weight v (cfg v))
    · refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun cfg _ ↦ ?_
      rw [Finset.prod_mul_distrib]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cfg _ ↦ ?_
      rw [Finset.sum_mul]
  rw [h1]
  have hinner :
      (∑ cfg : (v : V) → G.neighborSet v → 𝒳,
          (∑ τ : G.edgeSet → 𝒴,
            ∏ v : V, ∏ u : G.neighborSet v, T v u.val u.property (τ ⟨s(v, u.val), u.property⟩)
                (cfg v u)) *
          (∏ v : V, H.weight v (cfg v))) =
        ∑ cfg : (v : V) → G.neighborSet v → 𝒳,
          (if ∀ e : G.edgeSet,
              cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩ =
                cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩
            then (1 : R) else 0) * (∏ v : V, H.weight v (cfg v)) := by
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    rw [gaugeTransform_inner T hT cfg]
  rw [hinner]
  classical
  simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  let P : ((v : V) → G.neighborSet v → 𝒳) → Prop := fun cfg ↦
    ∀ e : G.edgeSet,
      cfg e.val.out.1 ⟨e.val.out.2, edgeSet_out_adj e⟩ =
        cfg e.val.out.2 ⟨e.val.out.1, (edgeSet_out_adj e).symm⟩
  let eSub : ↥(Finset.univ.filter P) ≃ {cfg // P cfg} :=
    { toFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
      invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub :
      (∑ cfg ∈ Finset.univ.filter P, ∏ v : V, H.weight v (cfg v)) =
        ∑ cfg : {cfg // P cfg}, ∏ v : V, H.weight v (cfg.val v) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter P) (fun cfg ↦ ∏ v : V, H.weight v (cfg v))]
    exact Fintype.sum_equiv eSub
      (fun x : ↥(Finset.univ.filter P) ↦ ∏ v : V, H.weight v (x.val v))
      (fun cfg : {cfg // P cfg} ↦ ∏ v : V, H.weight v (cfg.val v)) (fun _ ↦ rfl)
  change (∑ cfg ∈ Finset.univ.filter P, ∏ v : V, H.weight v (cfg v)) = H.partitionFun
  rw [hsub]
  refine Fintype.sum_equiv (compatibleDartEquivEdgeCfg G 𝒳) _ _ fun cfg ↦ ?_
  refine Finset.prod_congr rfl fun v _ ↦ congrArg (H.weight v) ?_
  ext u
  dsimp only [edgeRestrict, compatibleDartEquivEdgeCfg]
  have hmk : s(s(v, u.val).out.1, s(v, u.val).out.2) = s(v, u.val) := Sym2.mk_fst_out_snd_out _
  rw [Sym2.eq_iff] at hmk
  rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (cfg_congr cfg.val h1 h2).symm
  · exact ((cfg.property ⟨s(v, u.val), u.property⟩).trans (cfg_congr cfg.val h2 h1)).symm

end PartitionAndGauge

end NormalFactorGraph

end NFGDefs

/-! ### 2. Concrete NFG Witness: Perfect Matchings on `C₄` under Orthogonal Hadamard Gauge -/

section ConcreteWitness

/-- The perfect-matching normal factor graph on `G` over `Fin 2`: a binary edge assignment has
weight `1` at every vertex iff exactly one incident edge carries state `1`, so `partitionFun`
counts the perfect matchings of `G`. -/
def perfectMatchingNFG {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] : NormalFactorGraph G (Fin 2) R where
  weight v σ := if ∑ u : G.neighborSet v, (σ u).val = 1 then 1 else 0

/-- Definitional equality for `SimpleGraph.perfectMatchingNFG`. -/
theorem perfectMatchingNFG_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] :
    perfectMatchingNFG G R =
      ⟨fun v σ ↦ if ∑ u : G.neighborSet v, (σ u).val = 1 then 1 else 0⟩ := rfl

/-- Evaluation of the local factor weight of `SimpleGraph.perfectMatchingNFG`. -/
@[simp, grind =]
theorem perfectMatchingNFG_weight {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] (v : V) (σ : G.neighborSet v → Fin 2) :
    (perfectMatchingNFG G R).weight v σ =
      if ∑ u : G.neighborSet v, (σ u).val = 1 then 1 else 0 := rfl

/-- The real `2 × 2` orthogonal Hadamard matrix `1 / √2 * [[1, 1], [1, -1]]`. -/
noncomputable def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • Matrix.of ![![1, 1], ![1, -1]]

/-- `hadamardTwo` is orthogonal: `hadamardTwoᵀ * hadamardTwo = 1`. -/
theorem hadamardTwo_transpose_mul_self : hadamardTwoᵀ * hadamardTwo = 1 := by
  ext i j
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
      (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
    calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
        = 2 / (Real.sqrt 2 ^ 2) := by ring
      _ = 2 / 2 := by rw [hsq]
      _ = 1 := by norm_num
  fin_cases i <;> fin_cases j <;>
    simp only [hadamardTwo, Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Matrix.smul_of,
      Matrix.smul_cons, smul_eq_mul, mul_one, Matrix.smul_empty, mul_neg, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simpa using hhalf
  · ring
  · ring
  · ring_nf; rw [inv_pow, hsq]; norm_num

private def cycleFourEdgeEquiv : (cycleGraph 4).edgeSet ≃ Fin 4 where
  toFun e :=
    if e.val = s(0, 1) then 0
    else if e.val = s(1, 2) then 1
    else if e.val = s(2, 3) then 2
    else 3
  invFun i := match i with
    | 0 => ⟨s(0, 1), by decide⟩
    | 1 => ⟨s(1, 2), by decide⟩
    | 2 => ⟨s(2, 3), by decide⟩
    | 3 => ⟨s(3, 0), by decide⟩
  left_inv e := by
    rcases e with ⟨⟨a, b⟩, he⟩
    fin_cases a <;> fin_cases b <;> revert he <;> decide
  right_inv i := by
    fin_cases i <;> decide

private def cycleFourNeighEquiv (v : Fin 4) : (cycleGraph 4).neighborSet v ≃ Fin 2 where
  toFun u := if u.val = v - 1 then 0 else 1
  invFun i := match i with
    | 0 => ⟨v - 1, by fin_cases v <;> decide⟩
    | 1 => ⟨v + 1, by fin_cases v <;> decide⟩
  left_inv u := by
    rcases u with ⟨w, hw⟩
    fin_cases v <;> fin_cases w <;> revert hw <;> decide
  right_inv i := by
    fin_cases i <;> fin_cases v <;> decide

/-- The cycle `C₄` has exactly `2` perfect matchings (`partitionFun = 2`). -/
theorem partitionFun_perfectMatchingNFG_cycleGraph_four :
    (perfectMatchingNFG (cycleGraph 4) ℝ).partitionFun = 2 := by
  rw [NormalFactorGraph.partitionFun_def]
  let heq : ((cycleGraph 4).edgeSet → Fin 2) ≃ (Fin 4 → Fin 2) :=
    Equiv.arrowCongr cycleFourEdgeEquiv (Equiv.refl (Fin 2))
  let term : (Fin 4 → Fin 2) → ℝ := fun f ↦
    (if (f 3).val + (f 0).val = 1 then (1 : ℝ) else 0) *
    (if (f 0).val + (f 1).val = 1 then 1 else 0) *
    (if (f 1).val + (f 2).val = 1 then 1 else 0) *
    (if (f 2).val + (f 3).val = 1 then 1 else 0)
  rw [Fintype.sum_equiv heq _ term]
  · let he4 : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun f ↦ (f 0, f 1, f 2, f 3)
        invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    let termP : Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦
      (if p.2.2.2.val + p.1.val = 1 then (1 : ℝ) else 0) *
      (if p.1.val + p.2.1.val = 1 then 1 else 0) *
      (if p.2.1.val + p.2.2.1.val = 1 then 1 else 0) *
      (if p.2.2.1.val + p.2.2.2.val = 1 then 1 else 0)
    have h4 : ∑ x : Fin 4 → Fin 2, term x =
        ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2, termP p :=
      Fintype.sum_equiv he4 term termP (fun _ ↦ rfl)
    rw [h4]
    simp only [termP, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    norm_num
  · intro σ
    rw [Fin.prod_univ_four]
    have hsum : ∀ v : Fin 4,
        (∑ u : (cycleGraph 4).neighborSet v, (edgeRestrict σ v u).val) =
          (σ ⟨s(v, v - 1), by fin_cases v <;> decide⟩).val +
          (σ ⟨s(v, v + 1), by fin_cases v <;> decide⟩).val := fun v ↦ by
      rw [Fintype.sum_equiv (cycleFourNeighEquiv v) _
        (fun i : Fin 2 ↦ (edgeRestrict σ v ((cycleFourNeighEquiv v).symm i)).val)
        (fun u ↦ by simp)]
      rw [Fin.sum_univ_two]
      rfl
    have h0 : (∑ u : (cycleGraph 4).neighborSet 0, (edgeRestrict σ 0 u).val) =
        (σ (cycleFourEdgeEquiv.symm 3)).val + (σ (cycleFourEdgeEquiv.symm 0)).val := by
      simpa [cycleFourEdgeEquiv, Sym2.eq_swap, show (0 : Fin 4) - 1 = 3 by decide,
        show (0 : Fin 4) + 1 = 1 by decide] using hsum 0
    have h1 : (∑ u : (cycleGraph 4).neighborSet 1, (edgeRestrict σ 1 u).val) =
        (σ (cycleFourEdgeEquiv.symm 0)).val + (σ (cycleFourEdgeEquiv.symm 1)).val := by
      simpa [cycleFourEdgeEquiv, Sym2.eq_swap, show (1 : Fin 4) - 1 = 0 by decide,
        show (1 : Fin 4) + 1 = 2 by decide] using hsum 1
    have h2 : (∑ u : (cycleGraph 4).neighborSet 2, (edgeRestrict σ 2 u).val) =
        (σ (cycleFourEdgeEquiv.symm 1)).val + (σ (cycleFourEdgeEquiv.symm 2)).val := by
      simpa [cycleFourEdgeEquiv, Sym2.eq_swap, show (2 : Fin 4) - 1 = 1 by decide,
        show (2 : Fin 4) + 1 = 3 by decide] using hsum 2
    have h3 : (∑ u : (cycleGraph 4).neighborSet 3, (edgeRestrict σ 3 u).val) =
        (σ (cycleFourEdgeEquiv.symm 2)).val + (σ (cycleFourEdgeEquiv.symm 3)).val := by
      simpa [cycleFourEdgeEquiv, Sym2.eq_swap, show (3 : Fin 4) - 1 = 2 by decide,
        show (3 : Fin 4) + 1 = 0 by decide] using hsum 3
    change _ = term (heq σ)
    simp only [term, heq, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
      perfectMatchingNFG]
    rw [h0, h1, h2, h3]

/-- Under the orthogonal Hadamard gauge `hadamardTwo`, the perfect-matching normal factor graph
on `C₄` retains partition function `2`. -/
theorem partitionFun_gaugeTransform_perfectMatchingNFG_cycleGraph_four :
    ((perfectMatchingNFG (cycleGraph 4) ℝ).gaugeTransform
      (fun _ _ _ ↦ hadamardTwo)).partitionFun = 2 := by
  rw [NormalFactorGraph.partitionFun_gaugeTransform _ _
    (fun _ _ _ ↦ hadamardTwo_transpose_mul_self)]
  exact partitionFun_perfectMatchingNFG_cycleGraph_four

end ConcreteWitness

/-! ### 3. Graph Subdivision and Orientations -/

section SubdivisionAndOrientation

namespace NormalFactorGraph

/-- Scoped decidability instance for adjacency in `SimpleGraph.subdivisionGraph`. -/
scoped instance instDecidableRelSubdivisionGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] : DecidableRel (subdivisionGraph G).Adj
  | .inl v, .inr e => decidable_of_iff (v ∈ e.val) subdivisionGraph_adj_inl_inr.symm
  | .inr e, .inl v => decidable_of_iff (v ∈ e.val) subdivisionGraph_adj_inr_inl.symm
  | .inl _, .inl _ => decidable_of_iff False subdivisionGraph_adj_inl_inl.symm
  | .inr _, .inr _ => decidable_of_iff False subdivisionGraph_adj_inr_inr.symm

end NormalFactorGraph

open scoped NormalFactorGraph

/-- Canonical bijection between the edges of `subdivisionGraph G` and the half-edges (incidences)
`{p : V × G.edgeSet // p.1 ∈ p.2.1}` of `G`. -/
noncomputable def subdivisionGraphEdgeSetEquiv {V : Type*} (G : SimpleGraph V) :
    (subdivisionGraph G).edgeSet ≃ {p : V × G.edgeSet // p.1 ∈ p.2.val} where
  toFun e :=
    let hex : ∃ p : V × G.edgeSet, p.1 ∈ p.2.val ∧ e.val = s(.inl p.1, .inr p.2) := by
      have hadj : (subdivisionGraph G).Adj e.val.out.1 e.val.out.2 := by
        have he := e.property; rwa [← Sym2.mk_fst_out_snd_out e.val, mem_edgeSet] at he
      rcases h1 : e.val.out.1 with v | f <;> rcases h2 : e.val.out.2 with u | g
      · exact False.elim (by simp [h1, h2] at hadj)
      · exact ⟨(v, g), by simpa [h1, h2] using hadj, by
          rw [← Sym2.mk_fst_out_snd_out e.val, h1, h2]⟩
      · exact ⟨(u, f), by simpa [h1, h2] using hadj, by
          rw [← Sym2.mk_fst_out_snd_out e.val, h1, h2, Sym2.eq_swap]⟩
      · exact False.elim (by simp [h1, h2] at hadj)
    ⟨hex.choose, hex.choose_spec.1⟩
  invFun p := ⟨s(.inl p.val.1, .inr p.val.2), p.property⟩
  left_inv e := by
    apply Subtype.ext
    dsimp only
    generalize_proofs h
    exact h.choose_spec.2.symm
  right_inv p := by
    apply Subtype.ext
    dsimp only
    generalize_proofs h
    have hs := h.choose_spec.2.symm
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1

/-- Evaluation of `subdivisionGraphEdgeSetEquiv` on a canonical half-edge
`s(.inl v, .inr e)`. -/
@[simp]
theorem subdivisionGraphEdgeSetEquiv_mk {V : Type*} (G : SimpleGraph V)
    (v : V) (e : G.edgeSet) (hv : v ∈ e.val) :
    (subdivisionGraphEdgeSetEquiv G ⟨s(.inl v, .inr e), hv⟩).val = (v, e) :=
  congrArg Subtype.val ((subdivisionGraphEdgeSetEquiv G).right_inv ⟨(v, e), hv⟩)

/-- Canonical bijection between the finite edge set `(subdivisionGraph G).edgeFinset` and the
finite set of half-edges `{p : V × G.edgeFinset // p.1 ∈ p.2.1}`. -/
noncomputable def subdivisionGraphEdgeFinsetEquiv {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (subdivisionGraph G).edgeFinset ≃ {p : V × G.edgeFinset // p.1 ∈ p.2.val} :=
  (Equiv.subtypeEquivRight (fun _ ↦ mem_edgeFinset)).trans <|
    (subdivisionGraphEdgeSetEquiv G).trans
      { toFun := fun p ↦ ⟨(p.val.1, ⟨p.val.2.val, mem_edgeFinset.mpr p.val.2.property⟩), p.property⟩
        invFun := fun p ↦ ⟨(p.val.1, ⟨p.val.2.val, mem_edgeFinset.mp p.val.2.property⟩), p.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- Neighbors of `.inl v` in `subdivisionGraph G` correspond to edges of `G` incident to `v`. -/
def subdivisionNeighborInlEdgeEquiv {V : Type*} (G : SimpleGraph V) (v : V) :
    (subdivisionGraph G).neighborSet (.inl v) ≃ {e : G.edgeSet // v ∈ e.val} where
  toFun w := match hw : w.val with
    | .inr e => ⟨e, by simpa [hw] using w.property⟩
    | .inl _ => False.elim (by simpa [hw] using w.property)
  invFun e := ⟨.inr e.val, (mem_neighborSet _ _ _).2 (subdivisionGraph_adj_inl_inr.2 e.property)⟩
  left_inv w := by
    rcases w with ⟨u | e, hw⟩
    · exact False.elim hw
    · rfl
  right_inv _ := rfl

@[simp]
theorem subdivisionNeighborInlEdgeEquiv_apply {V : Type*} (G : SimpleGraph V) (v : V)
    (e : G.edgeSet) (hw : .inr e ∈ (subdivisionGraph G).neighborSet (.inl v)) :
    subdivisionNeighborInlEdgeEquiv G v ⟨.inr e, hw⟩ = ⟨e, by simpa using hw⟩ := rfl

@[simp]
theorem subdivisionNeighborInlEdgeEquiv_symm_apply {V : Type*} (G : SimpleGraph V) (v : V)
    (e : {e : G.edgeSet // v ∈ e.val}) :
    ((subdivisionNeighborInlEdgeEquiv G v).symm e).val = .inr e.val := rfl

/-- Neighbors of `.inl v` in `subdivisionGraph G` correspond bijectively to `G.neighborSet v`. -/
noncomputable def subdivisionNeighborInlEquiv {V : Type*} (G : SimpleGraph V) (v : V) :
    (subdivisionGraph G).neighborSet (.inl v) ≃ G.neighborSet v where
  toFun w := match hw : w.val with
    | .inr e =>
      have hv : v ∈ e.val := by simpa [hw] using w.property
      ⟨Sym2.Mem.other hv, by
        rw [mem_neighborSet, ← mem_edgeSet, Sym2.other_spec hv]
        exact e.property⟩
    | .inl _ => False.elim (by simpa [hw] using w.property)
  invFun u := ⟨.inr ⟨s(v, u.val), u.property⟩,
    (mem_neighborSet _ _ _).2 (subdivisionGraph_adj_inl_inr.2 (Sym2.mem_mk_left v u.val))⟩
  left_inv w := by
    rcases w with ⟨u | e, hw⟩
    · exact False.elim hw
    · apply Subtype.ext
      dsimp only
      congr 1
      exact Subtype.ext (Sym2.other_spec (by simpa using hw))
  right_inv u := by
    apply Subtype.ext
    dsimp only
    exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left v u.val))

/-- The two neighbors of `.inr e` in `subdivisionGraph G` correspond to `Fin 2` via `e.1.out`. -/
noncomputable def subdivisionNeighborInrEquiv {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (e : G.edgeSet) : (subdivisionGraph G).neighborSet (.inr e) ≃ Fin 2 where
  toFun w := if w.val = .inl e.val.out.1 then 0 else 1
  invFun i := match i with
    | 0 => ⟨.inl e.val.out.1,
        (mem_neighborSet _ _ _).2 (subdivisionGraph_adj_inr_inl.2 (Sym2.out_fst_mem e.val))⟩
    | 1 => ⟨.inl e.val.out.2,
        (mem_neighborSet _ _ _).2 (subdivisionGraph_adj_inr_inl.2 (Sym2.out_snd_mem e.val))⟩
  left_inv w := by
    rcases w with ⟨v | f, hw⟩
    · have hv : v ∈ s(e.val.out.1, e.val.out.2) := by
        rw [Sym2.mk_fst_out_snd_out]
        exact hw
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · simp
      · simp [(edgeSet_out_ne e).symm]
    · exact False.elim hw
  right_inv i := by
    fin_cases i
    · simp
    · simp [(edgeSet_out_ne e).symm]

@[simp]
theorem subdivisionNeighborInrEquiv_symm_zero {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (e : G.edgeSet) :
    ((subdivisionNeighborInrEquiv G e).symm 0).val = .inl e.val.out.1 := rfl

@[simp]
theorem subdivisionNeighborInrEquiv_symm_one {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (e : G.edgeSet) :
    ((subdivisionNeighborInrEquiv G e).symm 1).val = .inl e.val.out.2 := rfl

@[simp]
theorem subdivisionNeighborInrEquiv_inl_fst {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (e : G.edgeSet) (hw : .inl e.val.out.1 ∈ (subdivisionGraph G).neighborSet (.inr e)) :
    subdivisionNeighborInrEquiv G e ⟨.inl e.val.out.1, hw⟩ = 0 := by
  simp [subdivisionNeighborInrEquiv]

@[simp]
theorem subdivisionNeighborInrEquiv_inl_snd {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (e : G.edgeSet) (hw : .inl e.val.out.2 ∈ (subdivisionGraph G).neighborSet (.inr e)) :
    subdivisionNeighborInrEquiv G e ⟨.inl e.val.out.2, hw⟩ = 1 := by
  simp [subdivisionNeighborInrEquiv, (edgeSet_out_ne e).symm]

/-- In `subdivisionGraph G`, every original vertex `.inl v` retains its degree `G.degree v`. -/
theorem degree_subdivisionGraph_inl {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (subdivisionGraph G).degree (.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (subdivisionNeighborInlEquiv G v)

/-- In `subdivisionGraph G`, every edge-node `.inr e` has degree `2`. -/
theorem degree_subdivisionGraph_inr {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (e : G.edgeSet) :
    (subdivisionGraph G).degree (.inr e) = 2 := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (subdivisionNeighborInrEquiv G e),
    Fintype.card_fin]

/-- Canonical equivalence between orientations of `Graph.ofSimpleGraph G` and sign assignments
`G.edgeSet → Bool` (`true` selects `e.1.out.1` as tail, `false` selects `e.1.out.2`). -/
noncomputable def orientationEquivEdgeBool {V : Type*} (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).Orientation ≃ (G.edgeSet → Bool) where
  toFun o e := by
    classical
    exact decide ((o.tail ⟨e.val, (Set.ext_iff.mp
        (Graph.edgeSet_ofSimpleGraph G) e.val).mpr e.property⟩).val =
      e.val.out.1)
  invFun f :=
    { tail := fun e ↦
        match f ⟨e.val, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.val).mp e.property⟩ with
        | true => ⟨e.val.out.1, Set.mem_univ _⟩
        | false => ⟨e.val.out.2, Set.mem_univ _⟩
      head := fun e ↦
        match f ⟨e.val, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.val).mp e.property⟩ with
        | true => ⟨e.val.out.2, Set.mem_univ _⟩
        | false => ⟨e.val.out.1, Set.mem_univ _⟩
      isLink := fun e ↦ by
        rw [Graph.ofSimpleGraph_isLink]
        have he : e.val ∈ G.edgeSet :=
            (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.val).mp e.property
        cases f ⟨e.val, he⟩
        · exact ⟨(Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out e.val)).symm, he⟩
        · exact ⟨(Sym2.mk_fst_out_snd_out e.val).symm, he⟩ }
  left_inv o := by
    classical
    ext e
    dsimp only
    have hlink := o.isLink e
    rw [Graph.ofSimpleGraph_isLink] at hlink
    have hmk : e.val = s((o.tail e).val, (o.head e).val) := hlink.1
    rw [← Sym2.mk_fst_out_snd_out e.val, Sym2.eq_iff] at hmk
    cases hb : decide ((o.tail e).val = e.val.out.1)
    · have ht := of_decide_eq_false hb
      have ht2 : (o.tail e).val = e.val.out.2 := by
        rcases hmk with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (ht h1.symm).elim
        · exact h2.symm
      exact ht2.symm
    · have ht := of_decide_eq_true hb
      exact ht.symm
  right_inv f := by
    classical
    ext e
    dsimp only
    rcases Bool.dichotomy (f e) with hf | hf
    · have hf' : f ⟨e.val, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.val).mp
          ((Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.val).mpr e.property)⟩ = false := hf
      simp [hf', (edgeSet_out_ne e).symm]
    · have hf' : f ⟨e.val, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.val).mp
          ((Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.val).mpr e.property)⟩ = true := hf
      simp [hf']

@[simp]
theorem orientationEquivEdgeBool_eq_true_iff {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (e : G.edgeSet) :
    orientationEquivEdgeBool G o e = true ↔
      (o.tail ⟨e.val, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.val).mpr e.property⟩).val =
        e.val.out.1 := by
  classical
  dsimp only [orientationEquivEdgeBool, Equiv.coe_fn_mk]
  exact decide_eq_true_iff

/-- Canonical equivalence between orientations of `Graph.ofSimpleGraph G` and edge-finset
sign assignments `G.edgeFinset → Bool`. -/
noncomputable def orientationEquivEdgeSign {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] :
    (Graph.ofSimpleGraph G).Orientation ≃ (G.edgeFinset → Bool) :=
  (orientationEquivEdgeBool G).trans
    (Equiv.arrowCongr (Equiv.subtypeEquivRight (fun _ ↦ mem_edgeFinset.symm)) (Equiv.refl Bool))

namespace NormalFactorGraph

/-- Scoped `Fintype` instance for orientations of `Graph.ofSimpleGraph G`. -/
noncomputable scoped instance instFintypeOfSimpleGraphOrientation {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Fintype (Graph.ofSimpleGraph G).Orientation :=
  Fintype.ofEquiv (G.edgeFinset → Bool) (orientationEquivEdgeSign G).symm

end NormalFactorGraph

/-- For every orientation `o` of `Graph.ofSimpleGraph G` and vertex `v`, the sum of outdegree
and indegree at `v` equals `G.degree v.1`. -/
theorem outdegree_add_indegree_eq_degree {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (o : (Graph.ofSimpleGraph G).Orientation) (v : (Graph.ofSimpleGraph G).vertexSet) :
    o.outdegree v + o.indegree v = G.degree v.val := by
  classical
  rw [Graph.Orientation.outdegree_def, Graph.Orientation.indegree_def]
  have hdisj : Disjoint (Finset.univ.filter fun e : (Graph.ofSimpleGraph G).edgeSet ↦ o.tail e = v)
      (Finset.univ.filter fun e : (Graph.ofSimpleGraph G).edgeSet ↦ o.head e = v) := by
    rw [Finset.disjoint_filter]
    intro e _ htail hhead
    have hlink := o.isLink e
    rw [Graph.ofSimpleGraph_isLink] at hlink
    have hloop := hlink.2
    rw [hlink.1, htail, hhead, mem_edgeSet] at hloop
    exact G.irrefl hloop
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun e : (Graph.ofSimpleGraph G).edgeSet ↦ o.tail e = v) ∪
      (Finset.univ.filter fun e : (Graph.ofSimpleGraph G).edgeSet ↦ o.head e = v) =
      Finset.univ.filter fun e : (Graph.ofSimpleGraph G).edgeSet ↦ v.val ∈ e.val := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlink := o.isLink e
    rw [Graph.ofSimpleGraph_isLink] at hlink
    constructor
    · rintro (ht | hh)
      · rw [hlink.1, ht]; exact Sym2.mem_mk_left _ _
      · rw [hlink.1, hh]; exact Sym2.mem_mk_right _ _
    · intro hv
      rw [hlink.1, Sym2.mem_iff] at hv
      rcases hv with h | h
      · exact Or.inl (Subtype.ext h.symm)
      · exact Or.inr (Subtype.ext h.symm)
  rw [hunion, ← Fintype.card_coe]
  simp_rw [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  have heq : {e : (Graph.ofSimpleGraph G).edgeSet // v.val ∈ e.val} ≃
      {e : G.edgeSet // v.val ∈ e.val} :=
    { toFun := fun e ↦
        ⟨⟨e.val.val, (Set.ext_iff.mp
            (Graph.edgeSet_ofSimpleGraph G) e.val.val).mp e.val.property⟩, e.property⟩
      invFun := fun e ↦
        ⟨⟨e.val.val, (Set.ext_iff.mp
            (Graph.edgeSet_ofSimpleGraph G) e.val.val).mpr e.val.property⟩, e.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact heq.trans ((subdivisionNeighborInlEdgeEquiv G v.val).symm.trans
    (subdivisionNeighborInlEquiv G v.val))

end SubdivisionAndOrientation

end SimpleGraph
