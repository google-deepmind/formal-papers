module

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
public import TauCeti.Combinatorics.Graph.LineGraph
public import TauCeti.Combinatorics.Graph.Simple

import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Rainbow Cycles in Edge-Colored Simple Graphs and Multigraphs

This module develops rainbow cycles in edge-colored simple graphs (`SimpleGraph V`) and edge-labeled
multigraphs (`Graph V E`), symmetric-difference endpoint cancellation along walks, base cases and
sharpness constructions, and the multigraph-to-simple-graph reduction:

1. **Simple-graph rainbow cycles (`PaperLib.SimpleGraph.HasRainbowCycle`)**: defines
   `HasRainbowCycle G c` as the existence of a cycle `p : G.Walk u u` that is rainbow under
   `c : G.EdgeLabeling α`, proves equivalence with the existence of a non-nil rainbow closed walk
   via vertex-bypass shortcutting
   (`PaperLib.SimpleGraph.hasRainbowCycle_iff_exists_closed_not_nil`), establishes functoriality
   under injective color relabelings, subgraph inclusions, injective homomorphisms, and graph
   isomorphisms, and proves symmetric-difference cancellation of edge endpoint pairs along open and
   closed walks (`PaperLib.SimpleGraph.Walk.foldr_symmDiff_edges`,
   `PaperLib.SimpleGraph.Walk.foldr_symmDiff_edges_closed`).
2. **Base cases and sharpness constructions**:
   - *Base case on $K_3$*: `HasRainbowCycle (⊤ : SimpleGraph (Fin 3)) topFinThreeEdgeColoring`
     (`PaperLib.SimpleGraph.hasRainbowCycle_topFinThree`).
   - *Order obstruction ($|V| \le 2$)*: no simple graph on at most $2$ vertices has a rainbow cycle
     (`PaperLib.SimpleGraph.not_hasRainbowCycle_of_card_le_two`).
   - *Properness sharpness*: under any subsingleton-valued (monochromatic) edge labeling, no
     simple graph—even dense complete graphs `⊤ : SimpleGraph (Fin n)`—contains a rainbow cycle
     (`PaperLib.SimpleGraph.not_hasRainbowCycle_of_subsingleton_color`,
     `PaperLib.SimpleGraph.not_hasRainbowCycle_const_top_fin`).
   - *Hypercube direction coloring*: on the $d$-dimensional Boolean hypercube `hypercubeGraph d`
     ($n = 2^d$ vertices, $2|E| = d 2^d = n \log_2 n$), the coordinate-direction coloring
     `PaperLib.SimpleGraph.hypercubeDirColoring d` is a proper $d$-edge-coloring
     (`PaperLib.SimpleGraph.isProperEdgeColoring_hypercubeDirColoring`) with zero rainbow cycles
     (`PaperLib.SimpleGraph.not_hasRainbowCycle_hypercubeDirColoring`).
3. **Multigraph rainbow walks, parallel-edge digons, and simple-graph bridge (`Graph`)**: defines
   `PaperLib.Graph.Walk.IsRainbow` and `PaperLib.Graph.HasRainbowCycle`, proves non-nil closed walk
   shortcutting, shows that any loopless non-simple multigraph (`¬ G.Simple`) under a proper edge
   coloring `c : G.EdgeColoring α` contains a rainbow $2$-cycle
   (`PaperLib.Graph.hasRainbowCycle_of_not_simple`), bridges `[G.Simple]` multigraphs to
   `G.toSimpleGraph` (`PaperLib.Graph.hasRainbowCycle_iff_toSimpleGraph`), proves
   symmetric-difference endpoint cancellation along closed walks in loopless multigraphs
   (`PaperLib.Graph.Walk.foldr_symmDiff_edgeEnds_closed`), and records concrete parallel-digon vs.
   single-edge multigraph witnesses (`PaperLib.Graph.hasRainbowCycle_banana_fin_two`,
   `PaperLib.Graph.not_hasRainbowCycle_banana_singleton_fin_two`).

## Main declarations

- `PaperLib.SimpleGraph.HasRainbowCycle`, `PaperLib.SimpleGraph.hasRainbowCycle_iff`,
  `PaperLib.SimpleGraph.hasRainbowCycle_iff_exists_closed_not_nil`,
  `PaperLib.SimpleGraph.HasRainbowCycle.compRight_of_injective`,
  `PaperLib.SimpleGraph.hasRainbowCycle_compRight_iff_of_injective`,
  `PaperLib.SimpleGraph.HasRainbowCycle.map_of_injective`,
  `PaperLib.SimpleGraph.HasRainbowCycle.mono`,
  `PaperLib.SimpleGraph.Iso.hasRainbowCycle_pullback_iff`
- `PaperLib.SimpleGraph.Walk.foldr_symmDiff_edges`,
  `PaperLib.SimpleGraph.Walk.foldr_symmDiff_edges_closed`
- `PaperLib.SimpleGraph.hasRainbowCycle_topFinThree`,
  `PaperLib.SimpleGraph.not_hasRainbowCycle_of_card_le_two`,
  `PaperLib.SimpleGraph.not_hasRainbowCycle_of_subsingleton_color`,
  `PaperLib.SimpleGraph.not_hasRainbowCycle_const_top_fin`
- `PaperLib.SimpleGraph.two_mul_ncard_edgeSet_hypercubeGraph`,
  `PaperLib.SimpleGraph.hypercubeDirColoring`,
  `PaperLib.SimpleGraph.hypercubeDirColoring_eq_iff`,
  `PaperLib.SimpleGraph.hypercubeDirColoring_mk`,
  `PaperLib.SimpleGraph.isProperEdgeColoring_hypercubeDirColoring`,
  `PaperLib.SimpleGraph.Walk.even_count_hypercubeDirColoring_iff`,
  `PaperLib.SimpleGraph.not_hasRainbowCycle_hypercubeDirColoring`
- `PaperLib.Graph.Walk.IsRainbow`, `PaperLib.Graph.Walk.IsRainbow.isTrail`,
  `PaperLib.Graph.Walk.IsRainbow.bypass`,
  `PaperLib.Graph.HasRainbowCycle`,
  `PaperLib.Graph.hasRainbowCycle_iff_exists_closed_not_nil`,
  `PaperLib.Graph.hasRainbowCycle_of_not_simple`,
  `PaperLib.Graph.hasRainbowCycle_banana_fin_two`,
  `PaperLib.Graph.not_hasRainbowCycle_banana_singleton_fin_two`,
  `PaperLib.Graph.hasRainbowCycle_iff_toSimpleGraph`,
  `PaperLib.Graph.Walk.foldr_symmDiff_edgeEnds`,
  `PaperLib.Graph.Walk.foldr_symmDiff_edgeEnds_closed`

## References

* Omar Alrabiah, Venkatesan Guruswami, *Near-Tight Bounds for 3-Query Locally Correctable Binary
  Linear Codes via Rainbow Cycles*, arXiv:2404.05864 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### Rainbow Cycles in Simple Graphs -/

section RainbowCycle

variable {V W α β : Type*} {G H : SimpleGraph V}

/-- A simple graph `G` *has a rainbow cycle* under an edge labeling `c : G.EdgeLabeling α` if it
contains a cycle `p : G.Walk u u` whose edges receive pairwise distinct colors. -/
def HasRainbowCycle (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.IsRainbow c

/-- Definitional expansion of `PaperLib.SimpleGraph.HasRainbowCycle`. -/
lemma hasRainbowCycle_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    HasRainbowCycle G c = ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.IsRainbow c := by
  rfl

@[grind =]
theorem hasRainbowCycle_iff {c : G.EdgeLabeling α} :
    HasRainbowCycle G c ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.IsRainbow c := Iff.rfl

open List in
/-- A simple graph `G` has a rainbow cycle under `c` if and only if it admits a non-nil rainbow
closed walk: bypassing repeated vertices in the tail of any non-nil rainbow closed walk produces a
rainbow cycle. -/
theorem hasRainbowCycle_iff_exists_closed_not_nil {c : G.EdgeLabeling α} :
    HasRainbowCycle G c ↔ ∃ (u : V) (p : G.Walk u u), ¬ p.Nil ∧ p.IsRainbow c := by
  classical
  refine ⟨fun ⟨u, p, hpC, hpR⟩ ↦ ⟨u, p, hpC.not_nil, hpR⟩, fun ⟨u, p, hnnil, hpR⟩ ↦ ?_⟩
  cases p with
  | nil => exact (hnnil _root_.SimpleGraph.Walk.Nil.nil).elim
  | @cons _ v _ h q =>
    let r : G.Walk u u := _root_.SimpleGraph.Walk.cons h q.bypass
    have hsub : r.edgeList <+ (_root_.SimpleGraph.Walk.cons h q).edgeList := by
      simpa [r] using List.Sublist.cons_cons ⟨s(u, v), h⟩ q.edgeList_bypass_sublist
    have hrR : r.IsRainbow c := hpR.sublist (hsub.map (c ·))
    have hnotmem : s(u, v) ∉ q.bypass.edges := (List.nodup_cons.mp hrR.isTrail.edges_nodup).1
    exact ⟨u, r, (_root_.SimpleGraph.Walk.cons_isCycle_iff q.bypass h).mpr
      ⟨q.bypass_isPath, hnotmem⟩, hrR⟩

/-- The edgeless graph `⊥` contains no rainbow cycles under any edge labeling. -/
@[simp]
theorem not_hasRainbowCycle_bot (c : (⊥ : SimpleGraph V).EdgeLabeling α) :
    ¬ HasRainbowCycle (⊥ : SimpleGraph V) c := by
  rintro ⟨u, p, hpC, -⟩
  cases p with
  | nil => exact hpC.not_nil _root_.SimpleGraph.Walk.Nil.nil
  | cons h _ => exact h

/-- Post-composing an edge labeling with an injective color map preserves rainbow cycles. -/
theorem HasRainbowCycle.compRight_of_injective {c : G.EdgeLabeling α}
    (hc : HasRainbowCycle G c) {f : α → β} (hf : Function.Injective f) :
    HasRainbowCycle G (c.compRight f) :=
  let ⟨u, p, hpC, hpR⟩ := hc
  ⟨u, p, hpC, hpR.compRight_of_injective hf⟩

/-- Post-composing an edge labeling with an injective color map preserves and reflects rainbow
cycles. -/
@[simp]
theorem hasRainbowCycle_compRight_iff_of_injective {c : G.EdgeLabeling α} {f : α → β}
    (hf : Function.Injective f) :
    HasRainbowCycle G (c.compRight f) ↔ HasRainbowCycle G c := by
  simp only [hasRainbowCycle_iff,
    _root_.SimpleGraph.Walk.isRainbow_compRight_iff_of_injective _ _ hf]

/-- Pushing a rainbow cycle forward along an injective graph homomorphism `f : G →g G'` yields a
rainbow cycle in `G'`. -/
theorem HasRainbowCycle.map_of_injective {G' : SimpleGraph W} {f : G →g G'}
    (hf : Function.Injective f) {c' : G'.EdgeLabeling α}
    (h : HasRainbowCycle G (c'.pullback f)) : HasRainbowCycle G' c' := by
  obtain ⟨u, p, hpC, hpR⟩ := h
  exact ⟨f u, p.map f, hpC.map hf, hpR.map⟩

/-- If a subgraph `G ≤ H` has a rainbow cycle under the restricted labeling
`c.pullback (.ofLE h)`, then `H` has a rainbow cycle under `c`. -/
theorem HasRainbowCycle.mono (h : G ≤ H) {c : H.EdgeLabeling α}
    (hc : HasRainbowCycle G (c.pullback (.ofLE h))) : HasRainbowCycle H c :=
  hc.map_of_injective Function.injective_id

/-- Graph isomorphisms preserve and reflect rainbow cycles under pullback. -/
theorem Iso.hasRainbowCycle_pullback_iff {G' : SimpleGraph W} (e : G ≃g G')
    (c' : G'.EdgeLabeling α) :
    HasRainbowCycle G (c'.pullback e.toHom) ↔ HasRainbowCycle G' c' := by
  refine ⟨fun h ↦ h.map_of_injective e.injective, fun h ↦ ?_⟩
  have hpb : (c'.pullback e.toHom).pullback e.symm.toHom = c' := by
    funext ⟨x, hx⟩
    change c' (e.mapEdgeSet (e.mapEdgeSet.symm ⟨x, hx⟩)) = c' ⟨x, hx⟩
    rw [Equiv.apply_symm_apply]
  exact (hpb ▸ h).map_of_injective e.symm.injective

end RainbowCycle

/-! ### Symmetric-Difference Cancellation Along Simple-Graph Walks -/

namespace Walk

section SymmDiff

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Folding `symmDiff` over the `2`-element endpoint finsets of the edges along any walk
`p : G.Walk u v` telescopes to `symmDiff {u} {v}`. -/
theorem foldr_symmDiff_edges {u v : V} (p : G.Walk u v) :
    (p.edges.map Sym2.toFinset).foldr symmDiff ∅ = symmDiff ({u} : Finset V) {v} := by
  induction p with
  | nil => simp
  | @cons u w v h q ih =>
    have huw : u ≠ w := G.ne_of_adj h
    simp only [_root_.SimpleGraph.Walk.edges_cons, List.map_cons, List.foldr_cons,
      Sym2.toFinset_mk_eq, ih]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- Along any closed walk `p : G.Walk u u`, the iterated symmetric difference of its edge endpoint
finsets vanishes (`= ∅`). -/
theorem foldr_symmDiff_edges_closed {u : V} (p : G.Walk u u) :
    (p.edges.map Sym2.toFinset).foldr symmDiff ∅ = ∅ := by
  rw [foldr_symmDiff_edges p, symmDiff_self, Finset.bot_eq_empty]

end SymmDiff

end Walk

/-! ### Base Cases and Sharpness Constructions -/

section BaseCasesAndSharpness

/-- **Base case ($n = 3$)**: the complete graph `⊤ : SimpleGraph (Fin 3)` under its canonical
proper $3$-edge-coloring `topFinThreeEdgeColoring` contains a rainbow triangle. -/
theorem hasRainbowCycle_topFinThree :
    HasRainbowCycle (⊤ : SimpleGraph (Fin 3)) topFinThreeEdgeColoring := by
  rw [hasRainbowCycle_iff_exists_closed_not_nil]
  refine ⟨0,
    _root_.SimpleGraph.Walk.cons (v := 1) (by decide)
      (_root_.SimpleGraph.Walk.cons (v := 2) (by decide)
        (_root_.SimpleGraph.Walk.cons (by decide) .nil)),
    nofun, ?_⟩
  rw [_root_.SimpleGraph.Walk.isRainbow_iff]
  simp only [_root_.SimpleGraph.Walk.edgeList_cons, _root_.SimpleGraph.Walk.edgeList_nil,
    List.map_cons, List.map_nil, ← EdgeLabeling.get_eq, topFinThreeEdgeColoring_get]
  decide

/-- **Low-order obstruction ($|V| \le 2$)**: no simple graph on at most $2$ vertices contains a
rainbow cycle under any edge labeling, since every simple-graph cycle visits at least $3$ distinct
vertices. -/
theorem not_hasRainbowCycle_of_card_le_two {V α : Type*} [Fintype V] (hV : Fintype.card V ≤ 2)
    (G : SimpleGraph V) (c : G.EdgeLabeling α) : ¬ HasRainbowCycle G c := by
  rintro ⟨u, p, hpC, -⟩
  have h3 : 3 ≤ p.length := hpC.three_le_length
  have htail_len : p.support.tail.length = p.length := by
    have hsup := p.length_support
    cases hlist : p.support with
    | nil => exact (p.support_ne_nil hlist).elim
    | cons _ tl =>
      simp only [hlist, List.length_cons, List.tail_cons] at hsup ⊢
      omega
  have hle : p.support.tail.length ≤ Fintype.card V := hpC.support_nodup.length_le_card
  omega

/-- **Sharpness of `IsProperEdgeColoring`**: under any subsingleton-valued (monochromatic) color
palette, no simple graph has a rainbow cycle, because every rainbow walk has length at most $1$
whereas every cycle has length at least $3$. -/
theorem not_hasRainbowCycle_of_subsingleton_color {V α : Type*} [Subsingleton α]
    (G : SimpleGraph V) (c : G.EdgeLabeling α) : ¬ HasRainbowCycle G c := by
  rintro ⟨u, p, hpC, hpR⟩
  have h3 : 3 ≤ p.length := hpC.three_le_length
  have h1 : p.length ≤ 1 := hpR.length_le_one_of_subsingleton
  omega

/-- Monochromatic complete graphs `⊤ : SimpleGraph (Fin n)` contain zero rainbow cycles when
properness of the edge coloring is omitted. -/
theorem not_hasRainbowCycle_const_top_fin {α : Type*} (n : ℕ) (a : α) :
    ¬ HasRainbowCycle (⊤ : SimpleGraph (Fin n)) (fun _ ↦ a) := by
  rintro ⟨u, p, hpC, hpR⟩
  have h3 : 3 ≤ p.length := hpC.three_le_length
  cases p with
  | nil => simp at h3
  | cons h₁ q =>
    cases q with
    | nil => simp at h3
    | cons h₂ r =>
      have hnd :=
        (_root_.SimpleGraph.Walk.isRainbow_cons h₁ (_root_.SimpleGraph.Walk.cons h₂ r)
          (fun _ ↦ a)).mp hpR
      exact hnd.1 (by simp)

end BaseCasesAndSharpness

/-! ### Boolean Hypercube Direction Coloring (`Ω(n log n)` Rainbow-Cycle-Free Construction) -/

section HypercubeSharpness

/-- Twice the number of edges of the $d$-dimensional Boolean hypercube `hypercubeGraph d` equals
$d \cdot 2^d$ (so $|E(Q_d)| = \frac{1}{2} n \log_2 n$ for $n = 2^d$). -/
theorem two_mul_ncard_edgeSet_hypercubeGraph (d : ℕ) :
    2 * (hypercubeGraph d).edgeSet.ncard = d * 2 ^ d := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_hypercubeGraph]
  rcases d with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

/-- The *direction edge coloring* of the $d$-dimensional Boolean hypercube `hypercubeGraph d`,
assigning to each edge `s(u, v)` the unique coordinate `i : Fin d` at which `u i ≠ v i`. -/
noncomputable def hypercubeDirColoring (d : ℕ) : (hypercubeGraph d).EdgeLabeling (Fin d) :=
  EdgeLabeling.mk
    (fun _ _ h ↦ (hypercubeGraph_adj_iff_existsUnique.mp h).choose)
    (fun _ _ h ↦
      (hypercubeGraph_adj_iff_existsUnique.mp h).unique
        (Ne.symm (hypercubeGraph_adj_iff_existsUnique.mp h.symm).choose_spec.1)
        (hypercubeGraph_adj_iff_existsUnique.mp h).choose_spec.1)

/-- Definitional expansion of `PaperLib.SimpleGraph.hypercubeDirColoring`. -/
lemma hypercubeDirColoring_def (d : ℕ) :
    hypercubeDirColoring d =
      EdgeLabeling.mk
        (fun _ _ h ↦ (hypercubeGraph_adj_iff_existsUnique.mp h).choose)
        (fun _ _ h ↦
          (hypercubeGraph_adj_iff_existsUnique.mp h).unique
            (Ne.symm (hypercubeGraph_adj_iff_existsUnique.mp h.symm).choose_spec.1)
            (hypercubeGraph_adj_iff_existsUnique.mp h).choose_spec.1) := by
  rfl

/-- An edge `s(u, v)` of `hypercubeGraph d` receives direction color `i` if and only if `u` and `v`
differ at coordinate `i`. -/
theorem hypercubeDirColoring_eq_iff {d : ℕ} {u v : Fin d → Bool}
    (h : (hypercubeGraph d).Adj u v) (i : Fin d) :
    hypercubeDirColoring d ⟨s(u, v), h⟩ = i ↔ u i ≠ v i := by
  have hget : hypercubeDirColoring d ⟨s(u, v), h⟩ =
      (hypercubeGraph_adj_iff_existsUnique.mp h).choose :=
    EdgeLabeling.get_mk _ _ u v h
  rw [hget]
  have hspec := (hypercubeGraph_adj_iff_existsUnique.mp h).choose_spec
  exact ⟨fun heq ↦ heq ▸ hspec.1, fun hne ↦ (hspec.2 i hne).symm⟩

/-- Flipping coordinate `i` of `u : Fin d → Bool` produces an edge of `hypercubeGraph d` colored
with direction `i`. -/
@[simp, grind =]
theorem hypercubeDirColoring_mk {d : ℕ} (u : Fin d → Bool) (i : Fin d)
    (h : (hypercubeGraph d).Adj u (Function.update u i (!u i))) :
    hypercubeDirColoring d ⟨s(u, Function.update u i (!u i)), h⟩ = i :=
  (hypercubeDirColoring_eq_iff h i).mpr (by simp)

/-- The coordinate-direction coloring `hypercubeDirColoring d` is a proper $d$-edge-coloring of
`hypercubeGraph d`. -/
theorem isProperEdgeColoring_hypercubeDirColoring (d : ℕ) :
    (hypercubeGraph d).IsProperEdgeColoring (hypercubeDirColoring d) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  set i : Fin d := hypercubeDirColoring d ⟨s(v, w₁), h₁⟩
  have hw₁ : v i ≠ w₁ i := (hypercubeDirColoring_eq_iff h₁ i).mp rfl
  have hw₂ : v i ≠ w₂ i := (hypercubeDirColoring_eq_iff h₂ i).mp hcol.symm
  obtain ⟨j₁, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp h₁
  obtain ⟨j₂, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp h₂
  have hj₁ : j₁ = i := by
    by_contra hne
    exact hw₁ (by simp [Function.update_of_ne (Ne.symm hne)])
  have hj₂ : j₂ = i := by
    by_contra hne
    exact hw₂ (by simp [Function.update_of_ne (Ne.symm hne)])
  rw [hj₁, hj₂]

/-- Along any walk `p : (hypercubeGraph d).Walk u v`, endpoints `u` and `v` agree at coordinate `i`
if and only if direction color `i` appears an even number of times along `p`. -/
theorem Walk.even_count_hypercubeDirColoring_iff {d : ℕ} {u v : Fin d → Bool}
    (p : (hypercubeGraph d).Walk u v) (i : Fin d) :
    u i = v i ↔ Even ((p.edgeList.map (hypercubeDirColoring d ·)).count i) := by
  induction p with
  | nil => simp
  | @cons u w v h q ih =>
    let e : (hypercubeGraph d).edgeSet := ⟨s(u, w), h⟩
    have hcons : ((_root_.SimpleGraph.Walk.cons h q).edgeList.map (hypercubeDirColoring d ·)) =
        hypercubeDirColoring d e :: q.edgeList.map (hypercubeDirColoring d ·) := rfl
    rw [hcons]
    by_cases hi : hypercubeDirColoring d e = i
    · have hne : u i ≠ w i := (hypercubeDirColoring_eq_iff h i).mp hi
      have hbool : (u i = v i) ↔ ¬ (w i = v i) := by
        cases hu : u i <;> cases hw : w i <;> cases hv : v i <;> simp_all
      rw [hi, List.count_cons_self, Nat.even_add_one, hbool, ih]
    · have heq : u i = w i := not_ne_iff.mp (mt (hypercubeDirColoring_eq_iff h i).mpr hi)
      rw [List.count_cons_of_ne hi, heq, ih]

/-- **Superlinear threshold sharpness (`Ω(n log n)` obstruction)**: the $d$-dimensional Boolean
hypercube `hypercubeGraph d` under its proper coordinate-direction coloring `hypercubeDirColoring d`
contains no rainbow cycles, because every coordinate flipped along a closed walk must be flipped an
even number of times. -/
theorem not_hasRainbowCycle_hypercubeDirColoring (d : ℕ) :
    ¬ HasRainbowCycle (hypercubeGraph d) (hypercubeDirColoring d) := by
  rw [hasRainbowCycle_iff_exists_closed_not_nil]
  rintro ⟨u, p, hnnil, hpR⟩
  cases p with
  | nil => exact hnnil _root_.SimpleGraph.Walk.Nil.nil
  | @cons _ w _ h q =>
    let i : Fin d := hypercubeDirColoring d ⟨s(u, w), h⟩
    have heven : Even (((_root_.SimpleGraph.Walk.cons h q).edgeList.map
        (hypercubeDirColoring d ·)).count i) :=
      (Walk.even_count_hypercubeDirColoring_iff (_root_.SimpleGraph.Walk.cons h q) i).mp rfl
    have hnotmem : i ∉ q.edgeList.map (hypercubeDirColoring d ·) :=
      ((_root_.SimpleGraph.Walk.isRainbow_cons h q (hypercubeDirColoring d)).mp hpR).1
    have hcount : ((_root_.SimpleGraph.Walk.cons h q).edgeList.map
        (hypercubeDirColoring d ·)).count i = 1 := by
      change (i :: q.edgeList.map (hypercubeDirColoring d ·)).count i = 1
      rw [List.count_cons_self, List.count_eq_zero.mpr hnotmem]
    rw [hcount] at heven
    exact Nat.not_even_one heven

end HypercubeSharpness

end SimpleGraph

/-! ### Rainbow Walks and Rainbow Cycles in Multigraphs (`Graph`) -/

namespace Graph

open _root_.Graph
open scoped _root_.Graph

namespace Walk

section MultigraphRainbowWalk

variable {V E α β : Type*} {G : Graph V E}

open List in
private lemma sublist_of_map_sublist {A B : Type*} {f : A → B} (hf : Function.Injective f) :
    ∀ {l₁ l₂ : List A}, l₁.map f <+ l₂.map f → l₁ <+ l₂
  | l₁, [], h => by
    have hnil : l₁.map f = [] := List.sublist_nil.mp h
    cases l₁ <;> simp_all
  | l₁, b :: bs, h => by
    simp only [List.map_cons, List.sublist_cons_iff] at h
    rcases h with hsub | ⟨r, heq, hr⟩
    · exact List.Sublist.cons b (sublist_of_map_sublist hf hsub)
    · cases l₁ with
      | nil => simp at heq
      | cons a as =>
        simp only [List.map_cons, List.cons.injEq] at heq
        obtain ⟨hab, rfl⟩ := heq
        obtain rfl := hf hab
        exact List.Sublist.cons_cons a (sublist_of_map_sublist hf hr)

private lemma edgesAttach_map_val {x y : V} (p : G.Walk x y) :
    p.edgesAttach.map Subtype.val = p.edges := by
  induction p with
  | nil => simp
  | cons e h q ih => simp [ih]

open List in
private lemma edgesAttach_sublist_of_edges_sublist {x y u v : V} {p : G.Walk x y} {q : G.Walk u v}
    (h : p.edges <+ q.edges) : p.edgesAttach <+ q.edgesAttach := by
  rw [← edgesAttach_map_val p, ← edgesAttach_map_val q] at h
  exact sublist_of_map_sublist Subtype.val_injective h

/-- A multigraph walk `p : G.Walk x y` is *rainbow* under an edge labeling `c : E(G) → α` if the
colors assigned to the traversed actual edges `p.edgesAttach` are pairwise distinct. -/
def IsRainbow {x y : V} (p : G.Walk x y) (c : E(G) → α) : Prop :=
  (p.edgesAttach.map c).Nodup

/-- Definitional expansion of `PaperLib.Graph.Walk.IsRainbow`. -/
lemma isRainbow_def {x y : V} (p : G.Walk x y) (c : E(G) → α) :
    IsRainbow p c = (p.edgesAttach.map c).Nodup := by
  rfl

@[grind =]
theorem isRainbow_iff {x y : V} {p : G.Walk x y} {c : E(G) → α} :
    IsRainbow p c ↔ (p.edgesAttach.map c).Nodup := Iff.rfl

@[simp]
theorem isRainbow_nil {x : V} (c : E(G) → α) :
    IsRainbow (_root_.Graph.Walk.nil : G.Walk x x) c := by
  simp [isRainbow_iff]

@[simp]
theorem isRainbow_cons {x y z : V} (e : E) (h : G.IsLink e x y) (p : G.Walk y z) (c : E(G) → α) :
    IsRainbow (_root_.Graph.Walk.cons e h p) c ↔
      c ⟨e, h.edge_mem⟩ ∉ p.edgesAttach.map c ∧ IsRainbow p c := by
  simp [isRainbow_iff]

@[simp]
theorem isRainbow_copy {x y x' y' : V} (p : G.Walk x y) (hx : x = x') (hy : y = y')
    (c : E(G) → α) : IsRainbow (p.copy hx hy) c ↔ IsRainbow p c := by
  subst hx
  subst hy
  simp

/-- Every rainbow multigraph walk is a trail (it traverses no actual edge identity more than
once). -/
theorem IsRainbow.isTrail {x y : V} {p : G.Walk x y} {c : E(G) → α}
    (hp : IsRainbow p c) : p.IsTrail := by
  rw [_root_.Graph.Walk.isTrail_def, ← edgesAttach_map_val p,
    List.nodup_map_iff Subtype.val_injective]
  exact hp.of_map

/-- Bypassing repeated vertices in a rainbow multigraph walk produces a rainbow path. -/
theorem IsRainbow.bypass [DecidableEq V] {x y : V} {p : G.Walk x y} {c : E(G) → α}
    (hp : IsRainbow p c) : IsRainbow p.bypass c :=
  hp.sublist ((edgesAttach_sublist_of_edges_sublist p.edges_bypass_sublist_edges).map c)

/-- Post-composing an edge labeling with an injective color map preserves and reflects rainbow
multigraph walks. -/
@[simp]
theorem isRainbow_comp_iff_of_injective {x y : V} (p : G.Walk x y) (c : E(G) → α)
    {f : α → β} (hf : Function.Injective f) :
    IsRainbow p (f ∘ c) ↔ IsRainbow p c := by
  rw [isRainbow_iff, isRainbow_iff, ← List.map_map, List.nodup_map_iff hf]

end MultigraphRainbowWalk

/-! ### Symmetric-Difference Cancellation Along Multigraph Walks -/

section MultigraphSymmDiff

variable {V E : Type*} [DecidableEq V] {G : Graph V E}

/-- In a loopless multigraph, folding `symmDiff` over the `2`-element endpoint finsets of the
edges traversed along `p : G.Walk u v` telescopes to `symmDiff {u} {v}`. -/
theorem foldr_symmDiff_edgeEnds [G.Loopless] {u v : V} (p : G.Walk u v) :
    (p.edgesAttach.map fun e ↦ ((G.edgeEnds e).map Subtype.val).toFinset).foldr symmDiff ∅ =
      symmDiff ({u} : Finset V) {v} := by
  induction p with
  | nil => simp
  | @cons u w v e h q ih =>
    have huw : u ≠ w := h.ne
    let u' : V(G) := ⟨u, h.left_mem⟩
    let w' : V(G) := ⟨w, h.right_mem⟩
    have hends : G.edgeEnds ⟨e, h.edge_mem⟩ = s(u', w') :=
      (G.edgeEnds_eq_iff_isLink ⟨e, h.edge_mem⟩ u' w').mpr h
    have hpair : ((G.edgeEnds ⟨e, h.edge_mem⟩).map Subtype.val).toFinset = {u, w} := by
      rw [hends]
      ext z
      simp [Sym2.mem_toFinset, u', w']
    simp only [_root_.Graph.Walk.edgesAttach_cons, List.map_cons, List.foldr_cons, hpair, ih]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- Along any closed walk `p : G.Walk u u` in a loopless multigraph, the iterated symmetric
difference of its edge endpoint finsets vanishes (`= ∅`). -/
theorem foldr_symmDiff_edgeEnds_closed [G.Loopless] {u : V} (p : G.Walk u u) :
    (p.edgesAttach.map fun e ↦ ((G.edgeEnds e).map Subtype.val).toFinset).foldr symmDiff ∅ =
      ∅ := by
  rw [foldr_symmDiff_edgeEnds p, symmDiff_self, Finset.bot_eq_empty]

end MultigraphSymmDiff

end Walk

/-! ### Multigraph Rainbow Cycles, Parallel-Edge Digons, and Simple-Graph Bridge -/

section MultigraphRainbowCycle

variable {V E α : Type*} {G : Graph V E}

/-- A multigraph `G` *has a rainbow cycle* under `c : E(G) → α` if it contains a multigraph cycle
`p : G.Walk u u` whose traversed edges receive pairwise distinct colors. -/
def HasRainbowCycle (G : Graph V E) (c : E(G) → α) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Walk.IsRainbow p c

/-- Definitional expansion of `PaperLib.Graph.HasRainbowCycle`. -/
lemma hasRainbowCycle_def (G : Graph V E) (c : E(G) → α) :
    HasRainbowCycle G c = ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Walk.IsRainbow p c := by
  rfl

@[grind =]
theorem hasRainbowCycle_iff {c : E(G) → α} :
    HasRainbowCycle G c ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Walk.IsRainbow p c := Iff.rfl

open List in
/-- A multigraph `G` has a rainbow cycle under `c` if and only if it admits a non-nil rainbow
closed walk. -/
theorem hasRainbowCycle_iff_exists_closed_not_nil {c : E(G) → α} :
    HasRainbowCycle G c ↔ ∃ (u : V) (p : G.Walk u u), ¬ p.Nil ∧ Walk.IsRainbow p c := by
  classical
  refine ⟨fun ⟨u, p, hpC, hpR⟩ ↦ ⟨u, p, hpC.not_nil, hpR⟩, fun ⟨u, p, hnnil, hpR⟩ ↦ ?_⟩
  cases p with
  | nil => exact (hnnil _root_.Graph.Walk.Nil.nil).elim
  | @cons _ v _ e h q =>
    let r : G.Walk u u := _root_.Graph.Walk.cons e h q.bypass
    have hsub : r.edges <+ (_root_.Graph.Walk.cons e h q).edges := by
      simpa [r] using List.Sublist.cons_cons e q.edges_bypass_sublist_edges
    have hrR : Walk.IsRainbow r c :=
      hpR.sublist ((Walk.edgesAttach_sublist_of_edges_sublist hsub).map c)
    have hnd : (e :: q.bypass.edges).Nodup := by
      simpa [r] using (_root_.Graph.Walk.isTrail_def r).mp hrR.isTrail
    have hnotmem : e ∉ q.bypass.edges := (List.nodup_cons.mp hnd).1
    exact ⟨u, r, (_root_.Graph.Walk.cons_isCycle_iff e h q.bypass).mpr
      ⟨q.bypass_isPath, hnotmem⟩, hrR⟩

/-- **Parallel-edge length-$2$ rainbow cycle lemma**: any loopless multigraph that is not simple
(`¬ G.Simple`, i.e., has at least one pair of parallel edges) contains a rainbow $2$-cycle under
every proper edge coloring `c : G.EdgeColoring α`. -/
theorem hasRainbowCycle_of_not_simple [G.Loopless] (hns : ¬ G.Simple)
    (c : G.EdgeColoring α) : HasRainbowCycle G c := by
  have hnot_eq : ¬ ∀ ⦃e f : E⦄ ⦃x y : V⦄, G.IsLink e x y → G.IsLink f x y → e = f :=
    fun heq ↦ hns { eq_of_isLink := heq }
  push Not at hnot_eq
  obtain ⟨e, f, x, y, he, hf, hef⟩ := hnot_eq
  let p : G.Walk x x := _root_.Graph.Walk.cons e he hf.symm.toWalk
  have hpC : p.IsCycle := by
    rw [_root_.Graph.Walk.cons_isCycle_iff]
    exact ⟨hf.symm.isPath_toWalk_iff.mpr he.ne.symm, by simp [hef]⟩
  have hpR : Walk.IsRainbow p c := by
    have hne_sub : (⟨e, he.edge_mem⟩ : E(G)) ≠ ⟨f, hf.edge_mem⟩ :=
      fun h ↦ hef (congrArg Subtype.val h)
    have hne_col : c ⟨e, he.edge_mem⟩ ≠ c ⟨f, hf.edge_mem⟩ :=
      c.ne_of_inc hne_sub he.inc_left hf.inc_left
    simp [p, IsLink.toWalk_eq_cons, Walk.isRainbow_iff, hne_col]
  exact ⟨x, p, hpC, hpR⟩

private noncomputable def walkProjectSimple [G.Simple] :
    {x y : V} → (p : G.Walk x y) → (hx : x ∈ V(G)) → (hy : y ∈ V(G)) →
      G.toSimpleGraph.Walk ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, _, _ => .nil
  | _, _, .cons e h q, hx, hy =>
    .cons ((G.toSimpleGraph_adj_iff ⟨_, hx⟩ ⟨_, h.right_mem⟩).mpr ⟨e, h⟩)
      (walkProjectSimple q h.right_mem hy)

private lemma walkProjectSimple_length [G.Simple] {x y : V} (p : G.Walk x y)
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    (walkProjectSimple p hx hy).length = p.length := by
  induction p with
  | nil => simp [walkProjectSimple]
  | cons e h q ih => simp [walkProjectSimple, ih h.right_mem hy]

private lemma walkProjectSimple_edgeList [G.Simple] {x y : V} (p : G.Walk x y)
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    (walkProjectSimple p hx hy).edgeList = p.edgesAttach.map G.edgeEndsEquiv := by
  induction p with
  | nil => simp [walkProjectSimple]
  | @cons x z y e h q ih =>
    simp only [walkProjectSimple, _root_.SimpleGraph.Walk.edgeList_cons,
      _root_.Graph.Walk.edgesAttach_cons, List.map_cons, ih h.right_mem hy, List.cons.injEq,
      and_true]
    ext1
    symm
    exact (G.coe_edgeEndsEquiv_apply ⟨e, h.edge_mem⟩).trans
      ((G.edgeEnds_eq_iff_isLink ⟨e, h.edge_mem⟩ ⟨x, hx⟩ ⟨z, h.right_mem⟩).mpr h)

private lemma liftToGraph_edgesAttach [G.Simple] {x y : V(G)} (p : G.toSimpleGraph.Walk x y) :
    p.liftToGraph.edgesAttach = p.edgeList.map G.edgeEndsEquiv.symm := by
  induction p with
  | nil => simp
  | @cons x z y h q ih =>
    simp only [_root_.SimpleGraph.Walk.liftToGraph_cons, _root_.Graph.Walk.edgesAttach_cons,
      _root_.SimpleGraph.Walk.edgeList_cons, List.map_cons, ih, List.cons.injEq, and_true]
    apply G.edgeEndsEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext1
    exact (G.coe_edgeEndsEquiv_apply _).trans
      ((G.edgeEnds_eq_iff_isLink _ x z).mpr (Classical.choose_spec h.2))

/-- **Simple-multigraph rainbow cycle bridge**: when `[G.Simple]`, `G` has a rainbow cycle under
`c : E(G) → α` if and only if its underlying simple graph `G.toSimpleGraph` has a rainbow cycle
under the transported labeling `fun e ↦ c (G.edgeEndsEquiv.symm e)`. -/
theorem hasRainbowCycle_iff_toSimpleGraph [G.Simple] (c : E(G) → α) :
    HasRainbowCycle G c ↔
      PaperLib.SimpleGraph.HasRainbowCycle G.toSimpleGraph
        (fun e ↦ c (G.edgeEndsEquiv.symm e) : G.toSimpleGraph.EdgeLabeling α) := by
  let c' : G.toSimpleGraph.EdgeLabeling α := fun e ↦ c (G.edgeEndsEquiv.symm e)
  change HasRainbowCycle G c ↔ PaperLib.SimpleGraph.HasRainbowCycle G.toSimpleGraph c'
  rw [hasRainbowCycle_iff_exists_closed_not_nil,
    PaperLib.SimpleGraph.hasRainbowCycle_iff_exists_closed_not_nil]
  constructor
  · rintro ⟨u, p, hnnil, hpR⟩
    have hpos : 0 < p.length :=
      Nat.pos_of_ne_zero (mt _root_.Graph.Walk.length_eq_zero_iff.mp hnnil)
    have hu : u ∈ V(G) := p.support_subset_vertexSet_of_pos hpos u p.start_mem_support
    let p' : G.toSimpleGraph.Walk ⟨u, hu⟩ ⟨u, hu⟩ := walkProjectSimple p hu hu
    have hnnil' : ¬ p'.Nil := by
      rw [← _root_.SimpleGraph.Walk.length_eq_zero_iff, walkProjectSimple_length]
      exact mt _root_.Graph.Walk.length_eq_zero_iff.mp hnnil
    have hpR' : p'.IsRainbow c' := by
      rw [_root_.SimpleGraph.Walk.isRainbow_iff, walkProjectSimple_edgeList, List.map_map]
      have hcomp : ((c' ·) ∘ G.edgeEndsEquiv) = c := by
        funext e
        simp [c']
      rwa [hcomp]
    exact ⟨⟨u, hu⟩, p', hnnil', hpR'⟩
  · rintro ⟨u, p, hnnil, hpR⟩
    let q : G.Walk u.val u.val := p.liftToGraph
    have hnnil' : ¬ q.Nil := by
      rw [← _root_.Graph.Walk.length_eq_zero_iff, _root_.SimpleGraph.Walk.length_liftToGraph]
      exact mt _root_.SimpleGraph.Walk.length_eq_zero_iff.mp hnnil
    have hqR : Walk.IsRainbow q c := by
      rw [Walk.isRainbow_iff, liftToGraph_edgesAttach, List.map_map]
      exact hpR
    exact ⟨u.val, q, hnnil', hqR⟩

/-- The $2$-edge parallel digon `Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))` contains a
rainbow $2$-cycle under every proper edge coloring. -/
theorem hasRainbowCycle_banana_fin_two
    (c : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).EdgeColoring α) :
    HasRainbowCycle (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))) c := by
  let B := Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))
  have hloop : B.Loopless := by
    rw [loopless_iff_forall_ne_of_adj]
    intro u v ⟨e, he⟩
    rw [banana_isLink] at he
    rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hns : ¬ B.Simple := by
    intro hS
    have h0 : B.IsLink 0 0 1 := by simp [B]
    have h1 : B.IsLink 1 0 1 := by simp [B]
    exact (by decide : (0 : Fin 2) ≠ 1) (hS.eq_of_isLink h0 h1)
  exact @hasRainbowCycle_of_not_simple _ _ _ B hloop hns c

/-- The single-edge multigraph `Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 2))` has no rainbow
cycle under any edge labeling. -/
theorem not_hasRainbowCycle_banana_singleton_fin_two
    (c : E(Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 2))) → α) :
    ¬ HasRainbowCycle (Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 2))) c := by
  let B := Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 2))
  rintro ⟨u, p, hpC, -⟩
  cases p with
  | nil => exact hpC.not_nil _root_.Graph.Walk.Nil.nil
  | @cons _ v _ e₁ h₁ q =>
    cases q with
    | nil =>
      rw [banana_isLink] at h₁
      rcases h₁.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
      · exact (by decide : (0 : Fin 2) ≠ 1) (h1.symm.trans h0)
    | @cons _ w _ e₂ h₂ r =>
      have he₁ : e₁ = 0 := by simpa [B] using h₁.1
      have he₂ : e₂ = 0 := by simpa [B] using h₂.1
      have hnd : (e₁ :: e₂ :: r.edges).Nodup := by
        simpa using (_root_.Graph.Walk.isTrail_def _).mp hpC.isTrail
      rw [he₁, he₂] at hnd
      exact (List.nodup_cons.mp hnd).1 List.mem_cons_self

end MultigraphRainbowCycle

end Graph

end PaperLib
