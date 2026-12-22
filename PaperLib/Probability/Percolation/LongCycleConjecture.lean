module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# The Krivelevich–Samotij Long-Cycle Percolation Conjecture

This module formalizes the long-cycle containment predicate `SimpleGraph.HasCycleOfLengthGe` and
the Krivelevich–Samotij conjecture `SimpleGraph.KrivelevichSamotijLongCycleConjecture` on the
emergence of linearly long cycles (in the average degree) in supercritical random subgraphs,
formulated by M. Krivelevich and W. Samotij (*Long paths and cycles in random subgraphs of
$\mathcal{H}$-free graphs*, Electron. J. Combin. 21 (2014), no. 1, Paper 1.30, 18 pp.) and
investigated via isoperimetry by S. Diskin, J. Erde, M. Kang, and M. Krivelevich (*Percolation
through isoperimetry*, Ann. Inst. Henri Poincaré Probab. Stat. 62 (2026), no. 2, 900--918).

## Main declarations

- `SimpleGraph.HasCycleOfLengthGe`, `SimpleGraph.hasCycleOfLengthGe_def`,
  `SimpleGraph.hasCycleOfLengthGe_iff`,
  `SimpleGraph.hasCycleOfLengthGe_nat_iff_not_isLongCycleFree`,
  `SimpleGraph.HasCycleOfLengthGe.mono`, `SimpleGraph.HasCycleOfLengthGe.of_le`,
  `SimpleGraph.Iso.hasCycleOfLengthGe_iff`,
  `SimpleGraph.HasCycleOfLengthGe.exists_component_encard_ge`,
  `SimpleGraph.HasCycleOfLengthGe.exists_component_card_ge`,
  `SimpleGraph.not_hasCycleOfLengthGe_of_isAcyclic`: the cycle-length threshold predicate, its
  equivalence with `¬ G.IsLongCycleFree m`, isomorphism invariance, component-cardinality lower
  bounds, and acyclicity obstructions.
- `SimpleGraph.Iso.bondMeasure_real_hasCycleOfLengthGe_eq`,
  `SimpleGraph.KrivelevichSamotijLongCycleConjecture`,
  `SimpleGraph.krivelevichSamotijLongCycleConjecture_def`,
  `SimpleGraph.krivelevichSamotijLongCycleConjecture_iff`,
  `SimpleGraph.krivelevichSamotijLongCycleConjecture_iff_forall_fintype`,
  `SimpleGraph.KrivelevichSamotijLongCycleConjecture.eventually_hasCycleOfLengthGe`,
  `SimpleGraph.KrivelevichSamotijLongCycleConjecture.eventually_exists_component_card_ge`:
  isomorphism invariance of the percolation cycle-length probability, the conjecture statement as a
  canonical `Prop`, its universe-polymorphic `Type u` equivalence, and conditional component-order
  corollaries.
- `SimpleGraph.hasCycleOfLengthGe_top_of_three_le`,
  `SimpleGraph.hasCycleOfLengthGe_top_averageDegree_add_one_of_three_le`,
  `SimpleGraph.bondMeasure_one_hasCycleOfLengthGe_top_of_three_le`,
  `SimpleGraph.hasCycleOfLengthGe_cycleGraph_of_three_le`,
  `SimpleGraph.averageDegree_cycleGraph_of_three_le`,
  `SimpleGraph.IsTree.averageDegree_lt_two`,
  `SimpleGraph.bondMeasure_one_real_hasCycleOfLengthGe_of_isAcyclic`,
  `SimpleGraph.bondMeasure_zero_real_hasCycleOfLengthGe_eq_zero`,
  `SimpleGraph.exists_nontrivial_longCycle_witness_fin_three`: unconditional base, sharpness, and
  concrete witness theorems proved under standard Lean axioms.

## References

* Micha Christoph, Patryk Morawski, Yuval Wigderson, *The critical probability for percolation
  on finite graphs*, arXiv:2608.19145 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Long-cycle threshold predicate and structural properties -/

section HasCycleOfLengthGe

variable {V W : Type*}

/-- Predicate asserting that a simple graph `G` contains a cycle of length at least `L`. -/
def HasCycleOfLengthGe (G : SimpleGraph V) (L : ℝ) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ L ≤ (c.length : ℝ)

/-- Definitional equality for `SimpleGraph.HasCycleOfLengthGe`. -/
theorem hasCycleOfLengthGe_def (G : SimpleGraph V) (L : ℝ) :
    G.HasCycleOfLengthGe L =
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ L ≤ (c.length : ℝ) := by rfl

/-- Characterization of `SimpleGraph.HasCycleOfLengthGe`. -/
@[simp, grind =]
theorem hasCycleOfLengthGe_iff {G : SimpleGraph V} {L : ℝ} :
    G.HasCycleOfLengthGe L ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ L ≤ (c.length : ℝ) := Iff.rfl

/-- At a natural threshold `m : ℕ`, `G.HasCycleOfLengthGe (m : ℝ)` holds if and only if `G` is
not `IsLongCycleFree m`. -/
theorem hasCycleOfLengthGe_nat_iff_not_isLongCycleFree (G : SimpleGraph V) (m : ℕ) :
    G.HasCycleOfLengthGe (m : ℝ) ↔ ¬ G.IsLongCycleFree m := by
  rw [hasCycleOfLengthGe_iff, isLongCycleFree_def]
  push Not
  refine ⟨fun ⟨u, c, hc, hlen⟩ ↦ ⟨u, c, hc, Nat.cast_le.mp hlen⟩,
    fun ⟨u, c, hc, hlen⟩ ↦ ⟨u, c, hc, Nat.cast_le.mpr hlen⟩⟩

/-- Monotonicity of `SimpleGraph.HasCycleOfLengthGe` under spanning-subgraph inclusion. -/
theorem HasCycleOfLengthGe.mono {G H : SimpleGraph V} (hGH : G ≤ H) {L : ℝ}
    (hG : G.HasCycleOfLengthGe L) : H.HasCycleOfLengthGe L := by
  obtain ⟨u, c, hc, hlen⟩ := hasCycleOfLengthGe_iff.mp hG
  exact hasCycleOfLengthGe_iff.mpr
    ⟨u, c.map (Hom.ofLE hGH), hc.map Function.injective_id, by simpa using hlen⟩

/-- Downward monotonicity of `SimpleGraph.HasCycleOfLengthGe` in the length threshold `L`. -/
theorem HasCycleOfLengthGe.of_le {G : SimpleGraph V} {L L' : ℝ}
    (hG : G.HasCycleOfLengthGe L) (hL : L' ≤ L) : G.HasCycleOfLengthGe L' := by
  obtain ⟨u, c, hc, hlen⟩ := hasCycleOfLengthGe_iff.mp hG
  exact hasCycleOfLengthGe_iff.mpr ⟨u, c, hc, hL.trans hlen⟩

private lemma HasCycleOfLengthGe.map_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) {L : ℝ} (hG : G.HasCycleOfLengthGe L) :
    H.HasCycleOfLengthGe L := by
  obtain ⟨u, c, hc, hlen⟩ := hasCycleOfLengthGe_iff.mp hG
  exact hasCycleOfLengthGe_iff.mpr ⟨f u, c.map f, hc.map hf, by simpa using hlen⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasCycleOfLengthGe`. -/
theorem Iso.hasCycleOfLengthGe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : ℝ} : G.HasCycleOfLengthGe L ↔ H.HasCycleOfLengthGe L :=
  ⟨fun h ↦ h.map_hom e.toHom e.injective, fun h ↦ h.map_hom e.symm.toHom e.symm.injective⟩

/-- Any graph with `HasCycleOfLengthGe L` contains a cycle of length at least `max L 3`. -/
theorem HasCycleOfLengthGe.max_three {G : SimpleGraph V} {L : ℝ}
    (h : G.HasCycleOfLengthGe L) : G.HasCycleOfLengthGe (max L 3) := by
  obtain ⟨u, c, hc, hlen⟩ := hasCycleOfLengthGe_iff.mp h
  refine hasCycleOfLengthGe_iff.mpr ⟨u, c, hc, max_le hlen ?_⟩
  exact_mod_cast hc.three_le_length

/-- A cycle of length at least `L` lies inside a connected component whose extended cardinality is
bounded below by `c.length ≥ L`. -/
theorem HasCycleOfLengthGe.exists_component_encard_ge {G : SimpleGraph V} {L : ℝ}
    (h : G.HasCycleOfLengthGe L) :
    ∃ C : G.ConnectedComponent, ∃ m : ℕ, L ≤ (m : ℝ) ∧ (m : ℕ∞) ≤ C.supp.encard := by
  classical
  obtain ⟨u, c, hc, hlen⟩ := hasCycleOfLengthGe_iff.mp h
  let C : G.ConnectedComponent := G.connectedComponentMk u
  have hsub : (c.support.tail.toFinset : Set V) ⊆ C.supp := by
    intro w hw
    exact ConnectedComponent.mem_supp_of_mem_walk_support
      (ConnectedComponent.connectedComponentMk_mem)
      (List.mem_of_mem_tail (List.mem_toFinset.mp hw))
  have hcard : c.support.tail.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support,
      Nat.add_sub_cancel]
  refine ⟨C, c.length, hlen, ?_⟩
  have henc := Set.encard_mono hsub
  rwa [Set.encard_coe_eq_coe_finsetCard, hcard] at henc

/-- On a finite vertex type, a cycle of length at least `L` forces a connected component of
cardinality at least `L`. -/
theorem HasCycleOfLengthGe.exists_component_card_ge [Finite V] {G : SimpleGraph V} {L : ℝ}
    (h : G.HasCycleOfLengthGe L) :
    ∃ C : G.ConnectedComponent, L ≤ (C.supp.ncard : ℝ) := by
  obtain ⟨C, m, hLm, hmC⟩ := h.exists_component_encard_ge
  have hm : m ≤ C.supp.ncard := by
    rw [← ENat.natCast_le_natCast, (Set.toFinite C.supp).cast_ncard_eq]
    exact hmC
  exact ⟨C, hLm.trans (Nat.cast_le.mpr hm)⟩

/-- On a finite vertex type, `G.HasCycleOfLengthGe L` implies `L ≤ Nat.card V`. -/
theorem HasCycleOfLengthGe.le_card [Finite V] {G : SimpleGraph V} {L : ℝ}
    (h : G.HasCycleOfLengthGe L) : L ≤ (Nat.card V : ℝ) := by
  obtain ⟨C, hC⟩ := h.exists_component_card_ge
  have hle : C.supp.ncard ≤ Nat.card V := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ C.supp) (Set.toFinite _)
  exact hC.trans (Nat.cast_le.mpr hle)

/-- An acyclic graph has no cycle of length at least `L` for any real `L`. -/
theorem not_hasCycleOfLengthGe_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic) (L : ℝ) :
    ¬ G.HasCycleOfLengthGe L := by
  rw [hasCycleOfLengthGe_iff]
  rintro ⟨_, c, hc, _⟩
  exact hG c hc

/-- The empty graph `⊥` has no cycle of length at least `L`. -/
theorem not_hasCycleOfLengthGe_bot (L : ℝ) : ¬ (⊥ : SimpleGraph V).HasCycleOfLengthGe L :=
  not_hasCycleOfLengthGe_of_isAcyclic isAcyclic_bot L

/-- Every tree has no cycle of length at least `L`. -/
theorem IsTree.not_hasCycleOfLengthGe {T : SimpleGraph V} (hT : T.IsTree) (L : ℝ) :
    ¬ T.HasCycleOfLengthGe L :=
  not_hasCycleOfLengthGe_of_isAcyclic hT.isAcyclic L

end HasCycleOfLengthGe

/-! ### Isomorphism transfer and the Krivelevich–Samotij long-cycle conjecture -/

section LongCycleConjecture

/-- Graph isomorphisms preserve the bond-percolation probability of containing a cycle of length
at least `L`. -/
theorem Iso.bondMeasure_real_hasCycleOfLengthGe_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (p : unitInterval) (L : ℝ) :
    (G.bondMeasure p).real {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe L} =
      (H.bondMeasure p).real {η | (H.bondOpenGraph η).HasCycleOfLengthGe L} := by
  let f : (G.edgeSet → Bool) ≃ᵐ (H.edgeSet → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.mapEdgeSet
  have hf_map : (G.bondMeasure p).map f = H.bondMeasure p := by
    rw [bondMeasure_def, bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ : H.edgeSet ↦ p) e.mapEdgeSet
  have hfx : ∀ (ω : G.edgeSet → Bool) {u v : V} (huv : G.Adj u v) (huv' : H.Adj (e u) (e v)),
      f ω ⟨s(e u, e v), H.mem_edgeSet.mpr huv'⟩ =
        ω ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := by
    intro ω u v huv huv'
    have hsymm : e.mapEdgeSet.symm ⟨s(e u, e v), H.mem_edgeSet.mpr huv'⟩ =
        ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := by
      apply e.mapEdgeSet.injective
      ext : 1
      simp [SimpleGraph.Iso.mapEdgeSet]
    simp [f, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, hsymm]
  have hiso : ∀ ω : G.edgeSet → Bool, G.bondOpenGraph ω ≃g H.bondOpenGraph (f ω) := fun ω ↦
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [RelIso.coe_fn_toEquiv, bondOpenGraph_adj]
        refine ⟨fun ⟨huv, hη⟩ ↦ ⟨e.map_rel_iff.mp huv, ?_⟩,
          fun ⟨huv, hω⟩ ↦ ⟨e.map_rel_iff.mpr huv, ?_⟩⟩
        · rwa [← hfx ω (e.map_rel_iff.mp huv) huv]
        · rwa [hfx ω huv (e.map_rel_iff.mpr huv)] }
  have hpre : f ⁻¹' {η | (H.bondOpenGraph η).HasCycleOfLengthGe L} =
      {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe L} := by
    ext ω
    exact (hiso ω).hasCycleOfLengthGe_iff.symm
  rw [← hf_map]
  simp only [measureReal_def]
  rw [f.map_apply, hpre]

/-- **Krivelevich–Samotij Long-Cycle Percolation Conjecture** (2014): for every $\varepsilon > 0$,
there exist thresholds $d_0 > 0$ and $\gamma > 0$ such that for every finite graph $G$ of
sufficiently large order $|V(G)|$ with average degree $d(G) \ge d_0$ and edge retention probability
$p \ge (1 + \varepsilon)/d(G)$, the open bond percolation subgraph $G_p$ contains a cycle of length
at least $\gamma\,d(G)$ asymptotically almost surely. -/
def KrivelevichSamotijLongCycleConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ d₀ γ : ℝ, 0 < d₀ ∧ 0 < γ ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (p : unitInterval),
          N ≤ Fintype.card V →
          d₀ ≤ G.averageDegree →
          (1 + ε) / G.averageDegree ≤ (p : ℝ) →
          1 - δ ≤ (G.bondMeasure p).real
            {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe (γ * G.averageDegree)}

/-- Definitional equality for `SimpleGraph.KrivelevichSamotijLongCycleConjecture`. -/
theorem krivelevichSamotijLongCycleConjecture_def :
    KrivelevichSamotijLongCycleConjecture =
      (∀ ε : ℝ, 0 < ε →
        ∃ d₀ γ : ℝ, 0 < d₀ ∧ 0 < γ ∧
          ∀ δ : ℝ, 0 < δ →
            ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
              (p : unitInterval),
              N ≤ Fintype.card V →
              d₀ ≤ G.averageDegree →
              (1 + ε) / G.averageDegree ≤ (p : ℝ) →
              1 - δ ≤ (G.bondMeasure p).real
                {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe (γ * G.averageDegree)}) := by rfl

/-- Characterization of `SimpleGraph.KrivelevichSamotijLongCycleConjecture`. -/
@[simp, grind =]
theorem krivelevichSamotijLongCycleConjecture_iff :
    KrivelevichSamotijLongCycleConjecture ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ d₀ γ : ℝ, 0 < d₀ ∧ 0 < γ ∧
          ∀ δ : ℝ, 0 < δ →
            ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
              (p : unitInterval),
              N ≤ Fintype.card V →
              d₀ ≤ G.averageDegree →
              (1 + ε) / G.averageDegree ≤ (p : ℝ) →
              1 - δ ≤ (G.bondMeasure p).real
                {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe (γ * G.averageDegree)} := Iff.rfl

/-- Universe-polymorphic equivalence for `SimpleGraph.KrivelevichSamotijLongCycleConjecture` over
arbitrary finite vertex types `V : Type u`. -/
theorem krivelevichSamotijLongCycleConjecture_iff_forall_fintype.{u} :
    KrivelevichSamotijLongCycleConjecture ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ d₀ γ : ℝ, 0 < d₀ ∧ 0 < γ ∧
          ∀ δ : ℝ, 0 < δ →
            ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
              (p : unitInterval),
              N ≤ Fintype.card V →
              d₀ ≤ G.averageDegree →
              (1 + ε) / G.averageDegree ≤ (p : ℝ) →
              1 - δ ≤ (G.bondMeasure p).real
                {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe (γ * G.averageDegree)} := by
  rw [krivelevichSamotijLongCycleConjecture_iff]
  refine forall₂_congr fun ε _ ↦ exists₂_congr fun d₀ γ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun δ _ ↦ exists_congr fun N ↦ ⟨fun h V _ G _ p hcard havg hp ↦ ?_,
        fun h V _ G _ p hcard havg hp ↦ ?_⟩
  · classical
    obtain ⟨e⟩ := Fintype.truncEquivFin V
    let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let _ : DecidableRel G₀.Adj := fun a b ↦ ‹DecidableRel G.Adj› (e.symm a) (e.symm b)
    let iso : G₀ ≃g G := SimpleGraph.Iso.comap e.symm G
    have havg' : G₀.averageDegree = G.averageDegree := iso.averageDegree_eq
    have hbound := h (Fin (Fintype.card V)) G₀ p (by simpa using hcard) (havg' ▸ havg)
      (havg' ▸ hp)
    rwa [iso.bondMeasure_real_hasCycleOfLengthGe_eq, havg'] at hbound
  · let G' : SimpleGraph (ULift.{u} V) := G.comap Equiv.ulift.{u}
    let _ : DecidableRel G'.Adj := fun a b ↦ ‹DecidableRel G.Adj› a.down b.down
    let iso : G' ≃g G := SimpleGraph.Iso.comap Equiv.ulift.{u} G
    have havg' : G'.averageDegree = G.averageDegree := iso.averageDegree_eq
    have hbound := h (ULift.{u} V) G' p (by simpa using hcard) (havg' ▸ havg) (havg' ▸ hp)
    rwa [iso.bondMeasure_real_hasCycleOfLengthGe_eq, havg'] at hbound

/-- Universe-polymorphic instantiation helper for `KrivelevichSamotijLongCycleConjecture` at a
fixed supercritical excess `ε > 0`. -/
theorem KrivelevichSamotijLongCycleConjecture.eventually_hasCycleOfLengthGe.{u}
    (hconj : KrivelevichSamotijLongCycleConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ γ : ℝ, 0 < d₀ ∧ 0 < γ ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (p : unitInterval),
          N ≤ Fintype.card V →
          d₀ ≤ G.averageDegree →
          (1 + ε) / G.averageDegree ≤ (p : ℝ) →
          1 - δ ≤ (G.bondMeasure p).real
            {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe (γ * G.averageDegree)} :=
  krivelevichSamotijLongCycleConjecture_iff_forall_fintype.{u}.mp hconj ε hε

/-- Conditional corollary: assuming `KrivelevichSamotijLongCycleConjecture`, supercritical bond
percolation on finite graphs of large order and average degree `d₀ ≤ G.averageDegree` produces a
connected component of cardinality at least `γ * G.averageDegree` asymptotically almost surely. -/
theorem KrivelevichSamotijLongCycleConjecture.eventually_exists_component_card_ge.{u}
    (hconj : KrivelevichSamotijLongCycleConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ γ : ℝ, 0 < d₀ ∧ 0 < γ ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (p : unitInterval),
          N ≤ Fintype.card V →
          d₀ ≤ G.averageDegree →
          (1 + ε) / G.averageDegree ≤ (p : ℝ) →
          1 - δ ≤ (G.bondMeasure p).real
            {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
              γ * G.averageDegree ≤ (C.supp.ncard : ℝ)} := by
  obtain ⟨d₀, γ, hd₀, hγ, h⟩ := hconj.eventually_hasCycleOfLengthGe.{u} hε
  refine ⟨d₀, γ, hd₀, hγ, fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun V _ G _ p hcard havg hp ↦ ?_⟩
  exact (hN V G p hcard havg hp).trans <| measureReal_mono
    (fun _ hω ↦ hω.exists_component_card_ge) (measure_ne_top _ _)

end LongCycleConjecture

/-! ### Unconditional base cases, sharpness, and concrete witnesses -/

section BaseAndSharpness

private lemma bondMeasure_zero_real_eq_of_notMem {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : Set (G.edgeSet → Bool)} (hA : (fun _ ↦ false) ∉ A) :
    (G.bondMeasure 0).real A = 0 := by
  rw [bondMeasure_def, bernoulliHomMeasure_zero, measureReal_def,
    Measure.dirac_apply' _ (Set.to_countable A).measurableSet, Set.indicator_of_notMem hA]
  exact ENNReal.toReal_zero

private lemma bondMeasure_one_real_eq_of_mem {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : Set (G.edgeSet → Bool)} (hA : (fun _ ↦ true) ∈ A) :
    (G.bondMeasure 1).real A = 1 := by
  rw [bondMeasure_def, bernoulliHomMeasure_one, measureReal_def,
    Measure.dirac_apply' _ (Set.to_countable A).measurableSet, Set.indicator_of_mem hA,
    Pi.one_apply, ENNReal.toReal_one]

private lemma bondMeasure_one_real_eq_of_notMem {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : Set (G.edgeSet → Bool)} (hA : (fun _ ↦ true) ∉ A) :
    (G.bondMeasure 1).real A = 0 := by
  rw [bondMeasure_def, bernoulliHomMeasure_one, measureReal_def,
    Measure.dirac_apply' _ (Set.to_countable A).measurableSet, Set.indicator_of_notMem hA]
  exact ENNReal.toReal_zero

/-- At percolation parameter `p = 0`, no finite graph has positive probability of containing any
cycle. -/
theorem bondMeasure_zero_real_hasCycleOfLengthGe_eq_zero {V : Type*} [Finite V]
    (G : SimpleGraph V) (L : ℝ) :
    (G.bondMeasure 0).real {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe L} = 0 :=
  bondMeasure_zero_real_eq_of_notMem (by
    rw [Set.mem_ofPred_eq, bondOpenGraph_false]; exact not_hasCycleOfLengthGe_bot L)

/-- At percolation parameter `p = 1`, if `G` contains a cycle of length at least `L`, then
`G.bondOpenGraph` contains such a cycle with probability `1`. -/
theorem bondMeasure_one_real_hasCycleOfLengthGe_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {L : ℝ} (h : G.HasCycleOfLengthGe L) :
    (G.bondMeasure 1).real {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe L} = 1 :=
  bondMeasure_one_real_eq_of_mem (by rw [Set.mem_ofPred_eq, bondOpenGraph_true]; exact h)

/-- At percolation parameter `p = 1`, if `G` contains no cycle of length at least `L`, then the
event has probability `0`. -/
theorem bondMeasure_one_real_hasCycleOfLengthGe_eq_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} {L : ℝ} (h : ¬ G.HasCycleOfLengthGe L) :
    (G.bondMeasure 1).real {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe L} = 0 :=
  bondMeasure_one_real_eq_of_notMem (by rw [Set.mem_ofPred_eq, bondOpenGraph_true]; exact h)

/-- For any finite acyclic graph `G`, even at `p = 1` the probability of containing a cycle of
length at least `L` is `0`. -/
theorem bondMeasure_one_real_hasCycleOfLengthGe_of_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (L : ℝ) :
    (G.bondMeasure 1).real {ω | (G.bondOpenGraph ω).HasCycleOfLengthGe L} = 0 :=
  bondMeasure_one_real_hasCycleOfLengthGe_eq_zero (not_hasCycleOfLengthGe_of_isAcyclic hG L)

/-- Every finite tree has average degree strictly less than `2` (explaining why `d₀ ≥ 2` is
required in `KrivelevichSamotijLongCycleConjecture`). -/
theorem IsTree.averageDegree_lt_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) : T.averageDegree < 2 := by
  have _ : Nonempty V := hT.connected.nonempty
  rw [averageDegree_def, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hcard : (T.edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) := by
    exact_mod_cast hT.card_edgeFinset
  linarith

/-- On any finite type `V` with `|V| ≥ 3`, the complete graph `⊤` contains a Hamiltonian cycle of
length `|V|`. -/
theorem hasCycleOfLengthGe_top_of_three_le {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).HasCycleOfLengthGe (Fintype.card V : ℝ) := by
  classical
  have hham : (⊤ : SimpleGraph V).IsHamiltonian := by
    simpa [completeGraph_eq_top] using isHamiltonian_top hV
  obtain ⟨u, c, hc⟩ := hham (by omega)
  exact hasCycleOfLengthGe_iff.mpr ⟨u, c, hc.isCycle, by simp [hc.length_eq]⟩

/-- On any finite type `V` with `|V| ≥ 3`, the complete graph `⊤` contains a cycle of length at
least `(⊤ : SimpleGraph V).averageDegree + 1`. -/
theorem hasCycleOfLengthGe_top_averageDegree_add_one_of_three_le {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hV : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).HasCycleOfLengthGe ((⊤ : SimpleGraph V).averageDegree + 1) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have htop : (⊤ : SimpleGraph V).averageDegree = (Fintype.card V : ℝ) - 1 := by
    convert averageDegree_top (V := V)
  have havg : (⊤ : SimpleGraph V).averageDegree + 1 = (Fintype.card V : ℝ) := by
    rw [htop]; ring
  rw [havg]
  exact hasCycleOfLengthGe_top_of_three_le hV

/-- At `p = 1` on any complete graph `⊤` with `|V| ≥ 3`, `bondOpenGraph` contains a cycle of
length at least `(⊤ : SimpleGraph V).averageDegree + 1` with probability `1`. -/
theorem bondMeasure_one_hasCycleOfLengthGe_top_of_three_le {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hV : 3 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).bondMeasure 1).real
      {ω | ((⊤ : SimpleGraph V).bondOpenGraph ω).HasCycleOfLengthGe
        ((⊤ : SimpleGraph V).averageDegree + 1)} = 1 :=
  bondMeasure_one_real_hasCycleOfLengthGe_eq_one
    (hasCycleOfLengthGe_top_averageDegree_add_one_of_three_le hV)

/-- For every `n ≥ 3`, `cycleGraph n` contains a cycle of length `n`. -/
theorem hasCycleOfLengthGe_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).HasCycleOfLengthGe (n : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact hasCycleOfLengthGe_iff.mpr
    ⟨0, cycleGraph.cycle k, cycleGraph.isCycle_cycle, by simp⟩

/-- For every `n ≥ 3`, `cycleGraph n` has average degree `2`. -/
theorem averageDegree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).averageDegree = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact IsRegularOfDegree.averageDegree_eq (fun _ ↦ cycleGraph_degree_three_le)

/-- Concrete positive and negative non-vacuity witness on `Fin 3`: `cycleGraph 3 = ⊤` has average
degree `2` and achieves probability `1` at `p = 1` for a cycle of length at least `3`
(`= averageDegree + 1`), whereas `⊥` and `pathGraph 3` (a tree with `averageDegree < 2`) have
probability `0` at `p = 1`. -/
theorem exists_nontrivial_longCycle_witness_fin_three :
    (cycleGraph 3 : SimpleGraph (Fin 3)) = ⊤ ∧
      (⊤ : SimpleGraph (Fin 3)).averageDegree = 2 ∧
      ((⊤ : SimpleGraph (Fin 3)).bondMeasure 1).real
        {ω | ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).HasCycleOfLengthGe 3} = 1 ∧
      ((⊥ : SimpleGraph (Fin 3)).bondMeasure 1).real
        {ω | ((⊥ : SimpleGraph (Fin 3)).bondOpenGraph ω).HasCycleOfLengthGe 3} = 0 ∧
      (pathGraph 3).averageDegree < 2 ∧
      ((pathGraph 3).bondMeasure 1).real
        {ω | ((pathGraph 3).bondOpenGraph ω).HasCycleOfLengthGe 3} = 0 := by
  refine ⟨cycleGraph_three_eq_top, ?_, ?_, ?_, ?_, ?_⟩
  · rw [averageDegree_top, Fintype.card_fin]; norm_num
  · simpa using bondMeasure_one_real_hasCycleOfLengthGe_eq_one
      (hasCycleOfLengthGe_top_of_three_le (V := Fin 3) (by simp))
  · exact bondMeasure_one_real_hasCycleOfLengthGe_of_isAcyclic isAcyclic_bot 3
  · exact (isTree_pathGraph_add_one 2).averageDegree_lt_two
  · exact bondMeasure_one_real_hasCycleOfLengthGe_of_isAcyclic (isAcyclic_pathGraph 3) 3

end BaseAndSharpness

end SimpleGraph
