module

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Probability.Percolation.ThinningSprinkling
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Random Graph Processes, Hitting Times, Binomial Coupling, and Percolation Matchings

Canonical random graph process on a finite-edge simple graph $G$, hitting times of graph
properties, exact binomial-process coupling with bond percolation, and the percolation matching
lemma (Diskin–Erde–Kang–Krivelevich, 2024):

1. **Random graph process and hitting times**: `ProbabilityTheory.RandomGraphProcess.EdgeOrder`,
   `ProbabilityTheory.RandomGraphProcess.edgeOrderMeasure`,
   `ProbabilityTheory.RandomGraphProcess.processGraph`,
   `ProbabilityTheory.RandomGraphProcess.hittingTime`, and
   `ProbabilityTheory.RandomGraphProcess.hittingTime_minDegree_le_isVertexConnected`.
2. **Exact binomial-process coupling**:
   `ProbabilityTheory.RandomGraphProcess.map_processConfig_edgeOrderMeasure_prod_binomial`,
   `ProbabilityTheory.RandomGraphProcess.map_processGraph_edgeOrderMeasure_prod_binomial`,
   `ProbabilityTheory.RandomGraphProcess.edgeOrderMeasure_real_hittingTime_lt_ge_of_bondMeasure`,
   and
   `ProbabilityTheory.RandomGraphProcess.edgeOrderMeasure_real_hittingTime_eq_ge_of_bondMeasure`.
3. **Percolation matching lemma**:
   `ProbabilityTheory.RandomGraphProcess.bondMeasure_real_exists_matching_ge` stated over Mathlib's
   `SimpleGraph.Subgraph.IsMatching`.
4. **Concrete `[Nontrivial]` witnesses** on $K_3$ (`Fin 3`) and $C_4$ (`Fin 4`).

## Main declarations

- `ProbabilityTheory.RandomGraphProcess.EdgeOrder`,
  `ProbabilityTheory.RandomGraphProcess.edgeOrderEquiv`,
  `ProbabilityTheory.RandomGraphProcess.edgeOrderMeasure`,
  `ProbabilityTheory.RandomGraphProcess.processConfig`,
  `ProbabilityTheory.RandomGraphProcess.processGraph`,
  `ProbabilityTheory.RandomGraphProcess.hittingTime`,
  `ProbabilityTheory.RandomGraphProcess.hittingTime_minDegree_le_isVertexConnected`.
- `ProbabilityTheory.RandomGraphProcess.map_processConfig_edgeOrderMeasure_prod_binomial`,
  `ProbabilityTheory.RandomGraphProcess.map_processGraph_edgeOrderMeasure_prod_binomial`,
  `ProbabilityTheory.RandomGraphProcess.edgeOrderMeasure_real_hittingTime_lt_ge_of_bondMeasure`,
  `ProbabilityTheory.RandomGraphProcess.edgeOrderMeasure_real_hittingTime_eq_ge_of_bondMeasure`.
- `ProbabilityTheory.RandomGraphProcess.bondMeasure_real_exists_matching_ge`.
- `ProbabilityTheory.RandomGraphProcess.hittingTime_minDegree_eq_isVertexConnected_top_fin_three`,
  `ProbabilityTheory.RandomGraphProcess.exists_nontrivial_hittingTime_witness_top_three`,
  `ProbabilityTheory.RandomGraphProcess.exists_nontrivial_hittingTime_separation_cycleFour`,
  `ProbabilityTheory.RandomGraphProcess.exists_nontrivial_percolation_matching_witness_cycleFour`.

## References

* Sahar Diskin, Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually arrive
  together*, arXiv:2409.14398 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory.RandomGraphProcess

open SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### 1. Random graph process and hitting times -/

section EdgeOrderAndProcess

variable {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]

/-- An ordering (bijective enumeration) of the edge set of a finite-edge graph $G$. -/
def EdgeOrder : Type _ := Fin (Fintype.card G.edgeSet) ≃ G.edgeSet

instance instMeasurableSpaceEdgeOrder : MeasurableSpace (EdgeOrder G) := ⊤

instance instDiscreteMeasurableSpaceEdgeOrder : DiscreteMeasurableSpace (EdgeOrder G) :=
  ⟨fun _ ↦ trivial⟩

noncomputable instance instFintypeEdgeOrder : Fintype (EdgeOrder G) := by
  classical exact inferInstanceAs (Fintype (Fin (Fintype.card G.edgeSet) ≃ G.edgeSet))

noncomputable instance instDecidableEqEdgeOrder : DecidableEq (EdgeOrder G) := by
  classical exact inferInstanceAs (DecidableEq (Fin (Fintype.card G.edgeSet) ≃ G.edgeSet))

noncomputable instance instNonemptyEdgeOrder : Nonempty (EdgeOrder G) :=
  ⟨(Fintype.equivFin G.edgeSet).symm⟩

variable {G} in
/-- Underlying bijection `Fin (Fintype.card G.edgeSet) ≃ G.edgeSet` of an `EdgeOrder`. -/
def EdgeOrder.toEquiv (π : EdgeOrder G) : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet := π

/-- Construct an `EdgeOrder` from a bijection `Fin (Fintype.card G.edgeSet) ≃ G.edgeSet`. -/
def EdgeOrder.ofEquiv (e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) : EdgeOrder G := e

/-- Equivalence between `EdgeOrder G` and `Fin (Fintype.card G.edgeSet) ≃ G.edgeSet`. -/
def edgeOrderEquiv : EdgeOrder G ≃ (Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) where
  toFun := EdgeOrder.toEquiv; invFun := EdgeOrder.ofEquiv G; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem edgeOrderEquiv_apply (π : EdgeOrder G) : edgeOrderEquiv G π = π.toEquiv := rfl

@[simp] theorem edgeOrderEquiv_symm_apply (e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    ((edgeOrderEquiv G).symm e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) = e := rfl

/-- The cardinality of `EdgeOrder G` equals $|E(G)|!$. -/
@[simp] theorem card_edgeOrder :
    Fintype.card (EdgeOrder G) = (Fintype.card G.edgeSet).factorial := by
  classical
  rw [Fintype.card_congr (edgeOrderEquiv G), Fintype.card_equiv (Fintype.equivFin G.edgeSet).symm,
    Fintype.card_fin]

/-- Uniform probability measure on `EdgeOrder G`. -/
noncomputable def edgeOrderMeasure : Measure (EdgeOrder G) := ProbabilityTheory.uniformOn Set.univ

/-- Definitional expansion of `edgeOrderMeasure`. -/
theorem edgeOrderMeasure_def :
    edgeOrderMeasure G = ProbabilityTheory.uniformOn (Set.univ : Set (EdgeOrder G)) := rfl

instance instIsProbabilityMeasureEdgeOrderMeasure :
    IsProbabilityMeasure (edgeOrderMeasure G) := by
  rw [edgeOrderMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Singleton `ℝ≥0∞`-mass of `edgeOrderMeasure G`. -/
@[simp] theorem edgeOrderMeasure_singleton (π : EdgeOrder G) :
    edgeOrderMeasure G {π} = ((Fintype.card G.edgeSet).factorial : ℝ≥0∞)⁻¹ := by
  classical
  rw [edgeOrderMeasure_def, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]; simp

/-- Singleton real probability of `edgeOrderMeasure G`. -/
@[simp] theorem edgeOrderMeasure_real_singleton (π : EdgeOrder G) :
    (edgeOrderMeasure G).real {π} = ((Fintype.card G.edgeSet).factorial : ℝ)⁻¹ := by
  rw [measureReal_def, edgeOrderMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Real probability of a finset $s \subseteq \mathrm{EdgeOrder}(G)$ under `edgeOrderMeasure`. -/
theorem edgeOrderMeasure_real_finset (s : Finset (EdgeOrder G)) :
    (edgeOrderMeasure G).real (s : Set (EdgeOrder G)) =
      (#s : ℝ) / ((Fintype.card G.edgeSet).factorial : ℝ) := by
  classical
  rw [edgeOrderMeasure_def, Finset.uniformOn_univ_real_finset, card_edgeOrder]

/-- Real probability of `{π | P π}` under `edgeOrderMeasure`. -/
theorem edgeOrderMeasure_real_setOf (P : EdgeOrder G → Prop) [DecidablePred P] :
    (edgeOrderMeasure G).real {π : EdgeOrder G | P π} =
      (#(Finset.univ.filter P) : ℝ) / ((Fintype.card G.edgeSet).factorial : ℝ) := by
  rw [show {π : EdgeOrder G | P π} = ((Finset.univ.filter P : Finset (EdgeOrder G)) : Set _) by
    ext π; simp, edgeOrderMeasure_real_finset]

variable {G}

variable (G) in
/-- Boolean edge configuration retaining the first `i` edges of the ordering `π`. -/
def processConfig (π : EdgeOrder G) (i : ℕ) : G.edgeSet → Bool :=
  fun e ↦ decide ((π.toEquiv.symm e : ℕ) < i)

/-- Definitional expansion of `processConfig`. -/
theorem processConfig_def (π : EdgeOrder G) (i : ℕ) :
    processConfig G π i = fun e ↦ decide ((π.toEquiv.symm e : ℕ) < i) := rfl

/-- Evaluation of `processConfig G π i` at an edge $e \in E(G)$. -/
@[simp, grind =] theorem processConfig_apply (π : EdgeOrder G) (i : ℕ) (e : G.edgeSet) :
    processConfig G π i e = decide ((π.toEquiv.symm e : ℕ) < i) := rfl

variable (G) in
/-- Spanning subgraph $G_\pi(i)$ formed by the first `i` edges of `π : EdgeOrder G`. -/
def processGraph (π : EdgeOrder G) (i : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    {e : Sym2 V | ∃ j : Fin (Fintype.card G.edgeSet), (j : ℕ) < i ∧ (π.toEquiv j : Sym2 V) = e}

/-- Definitional expansion of `processGraph`. -/
theorem processGraph_def (π : EdgeOrder G) (i : ℕ) :
    processGraph G π i = SimpleGraph.fromEdgeSet {e : Sym2 V |
      ∃ j : Fin (Fintype.card G.edgeSet), (j : ℕ) < i ∧ (π.toEquiv j : Sym2 V) = e} := rfl

/-- Adjacency characterization in `processGraph G π i`. -/
@[simp, grind =] theorem processGraph_adj (π : EdgeOrder G) (i : ℕ) (u v : V) :
    (processGraph G π i).Adj u v ↔
      ∃ h : G.Adj u v, (π.toEquiv.symm ⟨s(u, v), G.mem_edgeSet.mpr h⟩ : ℕ) < i := by
  rw [processGraph_def, fromEdgeSet_adj]; constructor
  · rintro ⟨⟨j, hj, hje⟩, -⟩; have he : s(u, v) ∈ G.edgeSet := hje ▸ (π.toEquiv j).property
    exact ⟨G.mem_edgeSet.mp he, by simpa [← (Subtype.ext hje : π.toEquiv j = ⟨s(u, v), he⟩)]
      using hj⟩
  · rintro ⟨huv, hlt⟩
    exact ⟨⟨π.toEquiv.symm ⟨s(u, v), G.mem_edgeSet.mpr huv⟩, hlt, by simp⟩, G.ne_of_adj huv⟩

/-- `G.bondOpenGraph (processConfig G π i)` equals `processGraph G π i`. -/
@[simp] theorem bondOpenGraph_processConfig (π : EdgeOrder G) (i : ℕ) :
    G.bondOpenGraph (processConfig G π i) = processGraph G π i := by ext u v; simp

/-- Edge-set membership in `processGraph G π i`. -/
theorem mem_edgeSet_processGraph (π : EdgeOrder G) (i : ℕ) (e : Sym2 V) :
    e ∈ (processGraph G π i).edgeSet ↔
      ∃ he : e ∈ G.edgeSet, (π.toEquiv.symm ⟨e, he⟩ : ℕ) < i := by
  induction e using Sym2.ind with | _ u v => simp only [mem_edgeSet, processGraph_adj]

/-- At time `0`, the process graph is the empty graph `⊥`. -/
@[simp] theorem processGraph_zero (π : EdgeOrder G) : processGraph G π 0 = ⊥ := by ext u v; simp

/-- For `Fintype.card G.edgeSet ≤ i`, `processGraph G π i` equals `G`. -/
theorem processGraph_of_card_edgeSet_le (π : EdgeOrder G) {i : ℕ}
    (hi : Fintype.card G.edgeSet ≤ i) : processGraph G π i = G := by
  ext u v; simp only [processGraph_adj]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, lt_of_lt_of_le (Fin.isLt _) hi⟩⟩

/-- At time `Fintype.card G.edgeSet`, the process graph equals `G`. -/
theorem processGraph_card_edgeSet (π : EdgeOrder G) :
    processGraph G π (Fintype.card G.edgeSet) = G := processGraph_of_card_edgeSet_le π le_rfl

/-- Every graph in the random graph process is a spanning subgraph of `G`. -/
theorem processGraph_le (π : EdgeOrder G) (i : ℕ) : processGraph G π i ≤ G :=
  fun _ _ h ↦ (processGraph_adj π i _ _ |>.mp h).1

/-- The random graph process is monotone in the step index `i`. -/
theorem processGraph_mono (π : EdgeOrder G) : Monotone (processGraph G π) :=
  fun _ _ hij _ _ huv ↦ let ⟨h, hlt⟩ := (processGraph_adj π _ _ _).mp huv
    (processGraph_adj π _ _ _).mpr ⟨h, lt_of_lt_of_le hlt hij⟩

/-- The edge set of `processGraph G π i` has cardinality `min i (Fintype.card G.edgeSet)`. -/
theorem ncard_edgeSet_processGraph (π : EdgeOrder G) (i : ℕ) :
    (processGraph G π i).edgeSet.ncard = min i (Fintype.card G.edgeSet) := by
  classical
  let f : Fin (Fintype.card G.edgeSet) → Sym2 V := fun j ↦ (π.toEquiv j : Sym2 V)
  have hf_inj : Function.Injective f := Subtype.val_injective.comp π.toEquiv.injective
  let Fset : Finset (Fin (Fintype.card G.edgeSet)) := Finset.univ.filter fun j ↦ (j : ℕ) < i
  have himg : (processGraph G π i).edgeSet = f '' (Fset : Set _) := by
    ext e; rw [mem_edgeSet_processGraph]
    refine ⟨fun ⟨he, hlt⟩ ↦ ⟨π.toEquiv.symm ⟨e, he⟩, by simpa [Fset] using hlt, by simp [f]⟩,
      fun ⟨j, hj, hje⟩ ↦ ?_⟩
    subst hje; exact ⟨(π.toEquiv j).property, by simpa [Fset, f] using hj⟩
  have hcard : #Fset = Fintype.card (Fin (min i (Fintype.card G.edgeSet))) := by
    conv_rhs => rw [← Finset.card_univ]
    exact Finset.card_bij
      (fun j hj ↦ ⟨j.val, lt_min_iff.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun ⟨k, hk⟩ _ ↦ ⟨⟨k, lt_of_lt_of_le hk (min_le_right _ _)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hk (min_le_left _ _)⟩, rfl⟩)
  rw [himg, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, hcard, Fintype.card_fin]

variable (G) in
/-- Hitting time $\tau_G(\mathcal{P})(\pi)$ on $[0, |E(G)|]$ via `Function.hittingBtwn`. -/
noncomputable def hittingTime (P : Set (SimpleGraph V)) (π : EdgeOrder G) : ℕ :=
  Function.hittingBtwn (processGraph G π) P 0 (Fintype.card G.edgeSet)

/-- Definitional expansion of `hittingTime` via `Function.hittingBtwn`. -/
theorem hittingTime_def (P : Set (SimpleGraph V)) (π : EdgeOrder G) :
    hittingTime G P π =
      Function.hittingBtwn (processGraph G π) P 0 (Fintype.card G.edgeSet) := rfl

/-- Every hitting time is bounded above by `Fintype.card G.edgeSet`. -/
theorem hittingTime_le_card_edgeSet (P : Set (SimpleGraph V)) (π : EdgeOrder G) :
    hittingTime G P π ≤ Fintype.card G.edgeSet := by
  classical
  rw [hittingTime_def, Function.hittingBtwn_def]; split_ifs with h
  · obtain ⟨_, hj, hmem⟩ := h; exact (Nat.sInf_le (Set.mem_inter hj hmem)).trans hj.2
  · exact le_rfl

/-- If `processGraph G π i ∈ P`, then `hittingTime G P π ≤ i`. -/
theorem hittingTime_le_of_mem {P : Set (SimpleGraph V)} {π : EdgeOrder G} {i : ℕ}
    (hi : processGraph G π i ∈ P) : hittingTime G P π ≤ i := by
  classical
  rcases le_or_gt i (Fintype.card G.edgeSet) with hle | hlt
  · rw [hittingTime_def, Function.hittingBtwn_def]; split_ifs with hex
    · exact Nat.sInf_le (Set.mem_inter ⟨Nat.zero_le _, hle⟩ hi)
    · exact absurd ⟨i, ⟨Nat.zero_le _, hle⟩, hi⟩ hex
  · exact (hittingTime_le_card_edgeSet P π).trans hlt.le

/-- If `∃ i, processGraph G π i ∈ P`, then `processGraph G π (hittingTime G P π) ∈ P`. -/
theorem processGraph_hittingTime_mem {P : Set (SimpleGraph V)} {π : EdgeOrder G}
    (hP : ∃ i, processGraph G π i ∈ P) : processGraph G π (hittingTime G P π) ∈ P := by
  classical
  obtain ⟨i, hi⟩ := hP
  have hmin : min i (Fintype.card G.edgeSet) ∈ Set.Icc 0 (Fintype.card G.edgeSet) ∩
      (processGraph G π ⁻¹' P) := by
    refine Set.mem_inter ⟨Nat.zero_le _, min_le_right _ _⟩ ?_
    rcases le_total i (Fintype.card G.edgeSet) with h | h
    · rw [Set.mem_preimage, min_eq_left h]; exact hi
    · rw [Set.mem_preimage, min_eq_right h, processGraph_card_edgeSet,
        ← processGraph_of_card_edgeSet_le π h]; exact hi
  rw [hittingTime_def, Function.hittingBtwn_def]; split_ifs with hex
  · exact (Nat.sInf_mem ⟨min i (Fintype.card G.edgeSet), hmin⟩).2
  · exact absurd ⟨_, hmin.1, hmin.2⟩ hex

/-- If `G ∈ P`, then `processGraph G π (hittingTime G P π) ∈ P`. -/
theorem processGraph_hittingTime_mem_of_mem {P : Set (SimpleGraph V)} (hG : G ∈ P)
    (π : EdgeOrder G) : processGraph G π (hittingTime G P π) ∈ P :=
  processGraph_hittingTime_mem ⟨Fintype.card G.edgeSet, by rw [processGraph_card_edgeSet]; exact hG⟩

/-- If `i < Fintype.card G.edgeSet` and `processGraph G π j ∉ P` for all `j ≤ i`, then
`i < hittingTime G P π`. -/
theorem lt_hittingTime_of_forall_notMem {P : Set (SimpleGraph V)} {π : EdgeOrder G} {i : ℕ}
    (hi : i < Fintype.card G.edgeSet) (hnot : ∀ j ≤ i, processGraph G π j ∉ P) :
    i < hittingTime G P π := by
  classical
  rw [hittingTime_def, Function.hittingBtwn_def]; split_ifs with hex
  · by_contra! hle
    have hne : (Set.Icc 0 (Fintype.card G.edgeSet) ∩ (processGraph G π ⁻¹' P)).Nonempty := by
      obtain ⟨j, hj1, hj2⟩ := hex; exact ⟨j, hj1, hj2⟩
    exact hnot _ hle (Nat.sInf_mem hne).2
  · exact hi

/-- For upwards-closed `P` containing `G`, `processGraph G π i ∉ P` implies
`i < hittingTime G P π`. -/
theorem lt_hittingTime_of_notMem {P : Set (SimpleGraph V)} (hP : IsUpperSet P) (hG : G ∈ P)
    {π : EdgeOrder G} {i : ℕ} (hi : processGraph G π i ∉ P) : i < hittingTime G P π := by
  by_contra! hle
  exact hi (hP (processGraph_mono π hle) (processGraph_hittingTime_mem_of_mem hG π))

/-- Hitting time is antitone in the graph property: `Q ⊆ P` implies
`hittingTime G P π ≤ hittingTime G Q π`. -/
theorem hittingTime_le_of_subset {P Q : Set (SimpleGraph V)} (hQP : Q ⊆ P) (π : EdgeOrder G) :
    hittingTime G P π ≤ hittingTime G Q π := by
  classical
  rw [hittingTime_def, hittingTime_def, Function.hittingBtwn_def, Function.hittingBtwn_def]
  by_cases hP : ∃ j ∈ Set.Icc 0 (Fintype.card G.edgeSet), processGraph G π j ∈ P <;>
    by_cases hQ : ∃ j ∈ Set.Icc 0 (Fintype.card G.edgeSet), processGraph G π j ∈ Q
  · simp only [hP, hQ, ↓reduceIte]
    have hmem := Nat.sInf_mem (by obtain ⟨j, hj1, hj2⟩ := hQ; exact ⟨j, hj1, hj2⟩ :
      (Set.Icc 0 (Fintype.card G.edgeSet) ∩ (processGraph G π ⁻¹' Q)).Nonempty)
    exact Nat.sInf_le (Set.mem_inter hmem.1 (hQP hmem.2))
  · simp only [hP, hQ, ↓reduceIte]
    obtain ⟨j, hj1, hj2⟩ := hP; exact (Nat.sInf_le (Set.mem_inter hj1 hj2)).trans hj1.2
  · obtain ⟨j, hj1, hj2⟩ := hQ; exact absurd ⟨j, hj1, hQP hj2⟩ hP
  · simp only [hP, hQ, ↓reduceIte, le_rfl]

/-- Deterministically, the hitting time of minimum degree at least $k$ is at most the hitting time
of $k$-vertex-connectivity. -/
theorem hittingTime_minDegree_le_isVertexConnected [Fintype V] (k : ℕ) (π : EdgeOrder G) :
    hittingTime G {H : SimpleGraph V | ∀ [DecidableRel H.Adj], k ≤ H.minDegree} π ≤
      hittingTime G {H : SimpleGraph V | H.IsVertexConnected k} π := by
  refine hittingTime_le_of_subset (fun H hH ↦ ?_) π; intro _
  rcases k with _ | k
  · exact Nat.zero_le _
  · have h2 : (2 : ℕ∞) ≤ ENat.card V :=
      le_trans (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)) hH.add_one_le_card
    have _ : Nontrivial V :=
      (ENat.one_lt_card_iff_nontrivial V).mp (lt_of_lt_of_le (by norm_num) h2)
    exact_mod_cast hH.isEdgeConnected.le_minDegree

end EdgeOrderAndProcess

/-! ### 2. Exact binomial-process coupling and hitting-time inequalities -/

section BinomialProcessCoupling

private lemma card_filter_processConfig_eq {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (ω : G.edgeSet → Bool) :
    let S : Finset G.edgeSet := Finset.univ.filter fun e ↦ ω e = true
    #{π : EdgeOrder G | processConfig G π #S = ω} =
      (#S).factorial * (Fintype.card G.edgeSet - #S).factorial := by
  classical
  intro S
  have hsub (π : EdgeOrder G) : processConfig G π #S = ω ↔
      ∀ i : Fin (Fintype.card G.edgeSet), π.toEquiv i ∈ S ↔ (i : ℕ) < #S := by
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrFun h (π.toEquiv i)
      simp only [processConfig_apply, Equiv.symm_apply_apply] at h'; simp [S, ← h']
    · ext e; have he := h (π.toEquiv.symm e)
      simp only [Equiv.apply_symm_apply, S, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases hω : ω e <;> simp_all [processConfig_apply, S]
  have hflt : #{π : EdgeOrder G | processConfig G π #S = ω} = Fintype.card {π : EdgeOrder G //
      ∀ i : Fin (Fintype.card G.edgeSet), π.toEquiv i ∈ S ↔ (i : ℕ) < #S} := by
    rw [← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.subtypeEquivRight hsub)
  let eqv : {π : EdgeOrder G //
        ∀ i : Fin (Fintype.card G.edgeSet), π.toEquiv i ∈ S ↔ (i : ℕ) < #S} ≃
      ({i : Fin (Fintype.card G.edgeSet) // (i : ℕ) < #S} ≃ {e : G.edgeSet // e ∈ S}) ×
        ({i : Fin (Fintype.card G.edgeSet) // ¬ (i : ℕ) < #S} ≃ {e : G.edgeSet // e ∉ S}) :=
    { toFun := fun ⟨π, hπ⟩ ↦
        ({ toFun := fun i ↦ ⟨π.toEquiv i.val, (hπ i.val).mpr i.property⟩
           invFun := fun e ↦ ⟨π.toEquiv.symm e.val,
             (hπ _).mp (by rw [Equiv.apply_symm_apply]; exact e.property)⟩
           left_inv := fun i ↦ Subtype.ext (π.toEquiv.symm_apply_apply i.val)
           right_inv := fun e ↦ Subtype.ext (π.toEquiv.apply_symm_apply e.val) },
         { toFun := fun i ↦ ⟨π.toEquiv i.val, fun h ↦ i.property ((hπ i.val).mp h)⟩
           invFun := fun e ↦ ⟨π.toEquiv.symm e.val, fun h ↦ e.property (by
             have hm := (hπ (π.toEquiv.symm e.val)).mpr h
             rwa [Equiv.apply_symm_apply] at hm)⟩
           left_inv := fun i ↦ Subtype.ext (π.toEquiv.symm_apply_apply i.val)
           right_inv := fun e ↦ Subtype.ext (π.toEquiv.apply_symm_apply e.val) })
      invFun := fun ⟨e₁, e₂⟩ ↦ ⟨EdgeOrder.ofEquiv G
        { toFun := fun i ↦ if h : (i : ℕ) < #S then (e₁ ⟨i, h⟩).val else (e₂ ⟨i, h⟩).val
          invFun := fun e ↦
            if he : e ∈ S then (e₁.symm ⟨e, he⟩).val else (e₂.symm ⟨e, he⟩).val
          left_inv := fun i ↦ by by_cases h : (i : ℕ) < #S <;>
            [simp [h, (e₁ ⟨i, h⟩).property]; simp [h, (e₂ ⟨i, h⟩).property]]
          right_inv := fun e ↦ by by_cases he : e ∈ S <;>
            [simp [he, (e₁.symm ⟨e, he⟩).property]; simp [he, (e₂.symm ⟨e, he⟩).property]] },
        fun i ↦ by by_cases h : (i : ℕ) < #S <;> simp [EdgeOrder.toEquiv, EdgeOrder.ofEquiv, h,
          by first | exact (e₁ ⟨i, h⟩).property | exact (e₂ ⟨i, h⟩).property]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ by
        dsimp [EdgeOrder.toEquiv, EdgeOrder.ofEquiv]; split_ifs <;> rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (Equiv.ext fun i ↦ Subtype.ext (by simp [EdgeOrder.toEquiv, EdgeOrder.ofEquiv, i.property]))
        (Equiv.ext fun i ↦
          Subtype.ext (by simp [EdgeOrder.toEquiv, EdgeOrder.ofEquiv, i.property])) }
  have hcard_lt : Fintype.card {i : Fin (Fintype.card G.edgeSet) // (i : ℕ) < #S} = #S := by
    rw [Fintype.card_congr (show {i : Fin (Fintype.card G.edgeSet) // (i : ℕ) < #S} ≃ Fin #S from
      ⟨fun i ↦ ⟨i.val.val, i.property⟩,
        fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_univ S)⟩, j.isLt⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩), Fintype.card_fin]
  have hcard_S : Fintype.card {e : G.edgeSet // e ∈ S} = #S := Fintype.card_coe S
  have hcard_nlt : Fintype.card {i : Fin (Fintype.card G.edgeSet) // ¬ (i : ℕ) < #S} =
      Fintype.card G.edgeSet - #S := by rw [Fintype.card_subtype_compl, hcard_lt, Fintype.card_fin]
  have hcard_Sc : Fintype.card {e : G.edgeSet // e ∉ S} = Fintype.card G.edgeSet - #S := by
    rw [Fintype.card_subtype_compl, hcard_S]
  rw [hflt, Fintype.card_congr eqv, Fintype.card_prod,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
      (Fintype.equivOfCardEq (hcard_lt.trans hcard_S.symm)).symm), Fintype.card_perm, hcard_lt,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
      (Fintype.equivOfCardEq (hcard_nlt.trans hcard_Sc.symm)).symm), Fintype.card_perm, hcard_nlt]

private lemma card_filter_processConfig_eq_true {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (π : EdgeOrder G) {j : ℕ} (hj : j ≤ Fintype.card G.edgeSet) :
    #(Finset.univ.filter fun e : G.edgeSet ↦ processConfig G π j e = true) = j := by
  rw [Finset.card_bij (t := (Finset.univ : Finset (Fin j)))
    (fun e he ↦ ⟨(π.toEquiv.symm e).val, by
      simpa [processConfig_apply] using (Finset.mem_filter.mp he).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ π.toEquiv.symm.injective (Fin.ext (Fin.mk.inj h)))
    (fun ⟨i, hi⟩ _ ↦ ⟨π.toEquiv ⟨i, lt_of_lt_of_le hi hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [processConfig_apply, hi]⟩, by simp⟩),
    Finset.card_univ, Fintype.card_fin]

/-- **Exact configuration-level binomial-process coupling**: under `edgeOrderMeasure G × Bin(m, p)`,
the Boolean edge configuration `processConfig G π K` has exact law `G.bondMeasure p`. -/
theorem map_processConfig_edgeOrderMeasure_prod_binomial {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : unitInterval) :
    ((edgeOrderMeasure G).prod (ProbabilityTheory.binomial (Fintype.card G.edgeSet) p)).map
        (fun z ↦ processConfig G z.1 z.2) = G.bondMeasure p := by
  classical
  let m := Fintype.card G.edgeSet
  refine Measure.ext_of_measureReal_singleton fun ω ↦ ?_
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton ω)]
  let S : Finset G.edgeSet := Finset.univ.filter fun e ↦ ω e = true
  let S' : Finset G.edgeSet := Finset.univ.filter fun e ↦ ¬ ω e = true
  let k : ℕ := #S; have hk_le : k ≤ m := Finset.card_le_univ S
  have hpre : (fun z : EdgeOrder G × ℕ ↦ processConfig G z.1 z.2) ⁻¹' {ω} ∩
        (Set.univ ×ˢ (Finset.Iic m : Set ℕ)) =
      {π : EdgeOrder G | processConfig G π k = ω} ×ˢ ({k} : Set ℕ) := by
    ext ⟨π, j⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_prod, Set.mem_univ, Finset.mem_coe, Finset.mem_Iic, true_and, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hcfg, hj⟩ ↦ ?_, fun ⟨hcfg, hj⟩ ↦ ⟨hj ▸ hcfg, hj ▸ hk_le⟩⟩
    have h1 := card_filter_processConfig_eq_true G π hj
    rw [hcfg] at h1; subst h1; exact ⟨hcfg, rfl⟩
  have hae_prod : ((fun z : EdgeOrder G × ℕ ↦ processConfig G z.1 z.2) ⁻¹' {ω}) =ᵐ[
      (edgeOrderMeasure G).prod (ProbabilityTheory.binomial m p)]
      {π : EdgeOrder G | processConfig G π k = ω} ×ˢ ({k} : Set ℕ) := by
    rw [← hpre]
    have hae : ∀ᵐ j ∂ProbabilityTheory.binomial m p, j ∈ (Finset.Iic m : Set ℕ) := by
      filter_upwards
        [ProbabilityTheory.ae_le_of_hasLaw_binomial (p := p) ProbabilityTheory.HasLaw.id]
        with j hj; simpa using hj
    have hbin_null : ProbabilityTheory.binomial m p (((Finset.Iic m : Finset ℕ) : Set ℕ)ᶜ) = 0 :=
      by simpa only [Set.compl_def] using ae_iff.mp hae
    have huniv : (Set.univ ×ˢ ((Finset.Iic m : Finset ℕ) : Set ℕ) : Set (EdgeOrder G × ℕ)) =ᵐ[
        (edgeOrderMeasure G).prod (ProbabilityTheory.binomial m p)] Set.univ := by
      rw [ae_eq_univ, Set.compl_eq_univ_sdiff,
        show Set.univ \ (Set.univ ×ˢ ((Finset.Iic m : Finset ℕ) : Set ℕ)) =
          Set.univ ×ˢ (((Finset.Iic m : Finset ℕ) : Set ℕ)ᶜ) by ext ⟨π, j⟩; simp,
        Measure.prod_prod, hbin_null, mul_zero]
    filter_upwards [huniv] with z hz; exact ⟨fun h ↦ ⟨h, hz.mpr trivial⟩, fun h ↦ h.1⟩
  rw [measureReal_congr hae_prod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, edgeOrderMeasure_real_setOf,
    card_filter_processConfig_eq, ProbabilityTheory.binomial_real_singleton]
  have hfac : ((k.factorial * (m - k).factorial : ℕ) : ℝ) * (m.choose k : ℝ) = (m.factorial : ℝ) :=
    by exact_mod_cast (by
      rw [mul_comm, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk_le] :
      k.factorial * (m - k).factorial * m.choose k = m.factorial)
  have hchoose_ne : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
  have hord : ((k.factorial * (m - k).factorial : ℕ) : ℝ) / (m.factorial : ℝ) =
      ((m.choose k : ℝ))⁻¹ := by rw [← hfac, div_mul_eq_div_div, div_self (by positivity), one_div]
  change ((k.factorial * (m - k).factorial : ℕ) : ℝ) / (m.factorial : ℝ) *
      ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) = _
  rw [hord, show ((m.choose k : ℝ))⁻¹ * ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) =
      (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) by field_simp [hchoose_ne],
    G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton_pow]
  have hsplit : (∏ e : G.edgeSet, (p : ℝ) ^ (ω e).toNat * (1 - (p : ℝ)) ^ (1 - (ω e).toNat)) =
      (∏ e ∈ S, (p : ℝ)) * (∏ e ∈ S', (1 - (p : ℝ))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : G.edgeSet ↦ ω e = true)]
    congr 1
    · exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
    · exact Finset.prod_congr rfl fun e he ↦ by
        simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp he).2]
  have hS'_card : #S' = m - k := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun e : G.edgeSet ↦ ω e = true)
    rw [Finset.card_univ] at hadd; change k + #S' = m at hadd; omega
  rw [hsplit, Finset.prod_const, Finset.prod_const, hS'_card]

/-- **Exact binomial-process coupling** (`SimpleGraph V` pushforward): pushing
`edgeOrderMeasure G × Bin(|E(G)|, p)` forward by `(π, k) ↦ processGraph G π k` yields
`(G.bondMeasure p).map G.bondOpenGraph`. -/
theorem map_processGraph_edgeOrderMeasure_prod_binomial {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : unitInterval) :
    ((edgeOrderMeasure G).prod (ProbabilityTheory.binomial (Fintype.card G.edgeSet) p)).map
        (fun z ↦ processGraph G z.1 z.2) = (G.bondMeasure p).map G.bondOpenGraph := by
  have hcomp : (fun z : EdgeOrder G × ℕ ↦ processGraph G z.1 z.2) =
      G.bondOpenGraph ∘ (fun z ↦ processConfig G z.1 z.2) := by ext z u v; simp
  have hbo : Measurable G.bondOpenGraph := by
    rw [measurable_iff_adj]; intro u v; by_cases huv : G.Adj u v
    · simp only [bondOpenGraph_adj, huv, exists_true_left]
      exact (measurable_of_countable (· = true)).comp
        (measurable_pi_apply (⟨s(u, v), G.mem_edgeSet.mpr huv⟩ : G.edgeSet))
    · simp [huv]
  rw [hcomp, ← Measure.map_map hbo (measurable_of_countable _),
    map_processConfig_edgeOrderMeasure_prod_binomial]

private lemma bondMeasure_real_eq_prod_processGraph {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : unitInterval) (E : Set (SimpleGraph V)) :
    (G.bondMeasure p).real {ω | G.bondOpenGraph ω ∈ E} =
      ((edgeOrderMeasure G).prod (ProbabilityTheory.binomial (Fintype.card G.edgeSet) p)).real
        {z | processGraph G z.1 z.2 ∈ E} := by
  have hS : MeasurableSet {ω : G.edgeSet → Bool | G.bondOpenGraph ω ∈ E} := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : (fun z : EdgeOrder G × ℕ ↦ processConfig G z.1 z.2) ⁻¹'
        {ω : G.edgeSet → Bool | G.bondOpenGraph ω ∈ E} =
      {z | processGraph G z.1 z.2 ∈ E} := by ext z; simp
  rw [← map_processConfig_edgeOrderMeasure_prod_binomial G p,
    map_measureReal_apply (measurable_of_countable _) hS, hpre]

/-- **Hitting-time separation lower bound from bond percolation**: if `Q` is upwards-closed and
contains `G`, then $\mathbb{P}_{G, p}^{\mathrm{bond}}(G_\omega \in P \setminus Q) \le
\mathbb{P}_G^{\mathrm{ord}}(\tau_G(P) < \tau_G(Q))$. -/
theorem edgeOrderMeasure_real_hittingTime_lt_ge_of_bondMeasure {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : unitInterval) {P Q : Set (SimpleGraph V)}
    (hQ : IsUpperSet Q) (hGQ : G ∈ Q) :
    (G.bondMeasure p).real {ω | G.bondOpenGraph ω ∈ P ∧ G.bondOpenGraph ω ∉ Q} ≤
      (edgeOrderMeasure G).real {π | hittingTime G P π < hittingTime G Q π} := by
  change (G.bondMeasure p).real {ω | G.bondOpenGraph ω ∈ {H | H ∈ P ∧ H ∉ Q}} ≤ _
  rw [bondMeasure_real_eq_prod_processGraph]
  have hsub : {z : EdgeOrder G × ℕ | processGraph G z.1 z.2 ∈ {H | H ∈ P ∧ H ∉ Q}} ⊆
      {π : EdgeOrder G | hittingTime G P π < hittingTime G Q π} ×ˢ Set.univ := by
    rintro ⟨π, k⟩ ⟨hkP, hkQ⟩
    exact ⟨lt_of_le_of_lt (hittingTime_le_of_mem hkP)
      (lt_hittingTime_of_notMem hQ hGQ hkQ), Set.mem_univ _⟩
  refine (measureReal_mono hsub).trans_eq ?_
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]

/-- **Hitting-time equality lower bound from bond percolation**: if `P` is upwards-closed,
$Q \subseteq P$, and $G \in Q$, then $\mathbb{P}_{G, p}^{\mathrm{bond}}(G_\omega \notin P \land
\forall H,\, G_\omega \le H \le G \to H \in P \to H \in Q) \le
\mathbb{P}_G^{\mathrm{ord}}(\tau_G(P) = \tau_G(Q))$. -/
theorem edgeOrderMeasure_real_hittingTime_eq_ge_of_bondMeasure {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : unitInterval) {P Q : Set (SimpleGraph V)}
    (hP : IsUpperSet P) (hQP : Q ⊆ P) (hGQ : G ∈ Q) :
    (G.bondMeasure p).real
        {ω | G.bondOpenGraph ω ∉ P ∧
          ∀ H : SimpleGraph V, G.bondOpenGraph ω ≤ H → H ≤ G → H ∈ P → H ∈ Q} ≤
      (edgeOrderMeasure G).real {π | hittingTime G P π = hittingTime G Q π} := by
  let E : Set (SimpleGraph V) :=
    {H | H ∉ P ∧ ∀ H' : SimpleGraph V, H ≤ H' → H' ≤ G → H' ∈ P → H' ∈ Q}
  change (G.bondMeasure p).real {ω | G.bondOpenGraph ω ∈ E} ≤ _
  rw [bondMeasure_real_eq_prod_processGraph]
  have hsub : {z : EdgeOrder G × ℕ | processGraph G z.1 z.2 ∈ E} ⊆
      {π : EdgeOrder G | hittingTime G P π = hittingTime G Q π} ×ˢ Set.univ := by
    rintro ⟨π, k⟩ ⟨hkP, hkimp⟩
    have hk_lt := lt_hittingTime_of_notMem hP (hQP hGQ) hkP
    have hτP_Q := hkimp _ (processGraph_mono π hk_lt.le) (processGraph_le π _)
      (processGraph_hittingTime_mem_of_mem (hQP hGQ) π)
    exact ⟨le_antisymm (hittingTime_le_of_subset hQP π) (hittingTime_le_of_mem hτP_Q),
      Set.mem_univ _⟩
  refine (measureReal_mono hsub).trans_eq ?_
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]

end BinomialProcessCoupling

/-! ### 3. Percolation matching lemma -/

section PercolationMatching

private lemma exists_matchingSubgraph_of_finset {V : Type*} (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) {F M : Finset (Sym2 V)} (hMF : M ⊆ F)
    (hopen : ∀ e ∈ M, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true)
    (hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) :
    ∃ M' : (G.bondOpenGraph ω).Subgraph,
      M'.IsMatching ∧ M'.edgeSet ⊆ (F : Set (Sym2 V)) ∧ M'.edgeSet.ncard = #M := by
  let M' : (G.bondOpenGraph ω).Subgraph :=
    { verts := {v : V | ∃ e ∈ M, v ∈ e}
      Adj := fun u v ↦ s(u, v) ∈ M
      adj_sub := fun {u v} h ↦ by
        rcases hopen s(u, v) h with ⟨he, hω⟩
        exact ⟨G.mem_edgeSet.mp he, hω⟩
      edge_vert := fun {u v} h ↦ ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
  have hedge : M'.edgeSet = (M : Set (Sym2 V)) := by
    ext e; induction e using Sym2.ind with | _ u v => rfl
  refine ⟨M', ?_, hedge.symm ▸ Finset.coe_subset.mpr hMF, by rw [hedge, Set.ncard_coe_finset]⟩
  intro v ⟨e, heM, hve⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  refine ⟨w, heM, fun w' hw' ↦ ?_⟩
  by_contra hne
  have hne_e : s(v, w') ≠ s(v, w) := fun h ↦ hne (Sym2.congr_right.mp h)
  exact hdisj s(v, w') hw' s(v, w) heM hne_e v
    ⟨Sym2.mem_mk_left v w', Sym2.mem_mk_left v w⟩

private noncomputable def greedyAvail {V : Type*} (F R M : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical exact F.filter fun e ↦ e ∉ R ∧ ∀ e' ∈ M, ∀ v : V, ¬ (v ∈ e ∧ v ∈ e')

private lemma mem_greedyAvail {V : Type*} {F R M : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ greedyAvail F R M ↔ e ∈ F ∧ e ∉ R ∧ ∀ e' ∈ M, ∀ v : V, ¬ (v ∈ e ∧ v ∈ e') := by
  classical simp [greedyAvail]

private noncomputable def pickEdge {V : Type*} (A : Finset (Sym2 V)) : Option (Sym2 V) := by
  classical exact if h : A.Nonempty then some (Classical.choose h) else none

private lemma pickEdge_eq_some {V : Type*} {A : Finset (Sym2 V)} (h : A.Nonempty) :
    ∃ e ∈ A, pickEdge A = some e := by
  classical exact ⟨Classical.choose h, Classical.choose_spec h, by simp [pickEdge, h]⟩

private lemma pickEdge_eq_none {V : Type*} {A : Finset (Sym2 V)} (h : ¬ A.Nonempty) :
    pickEdge A = none := by classical simp [pickEdge, h]

private lemma mem_of_pickEdge_eq_some {V : Type*} {A : Finset (Sym2 V)} {e : Sym2 V}
    (h : pickEdge A = some e) : e ∈ A := by
  classical simp only [pickEdge] at h; split_ifs at h with hA
  exact (Option.some.inj h) ▸ Classical.choose_spec hA

private noncomputable def adaptiveStep {V : Type*}
    (F : Finset (Sym2 V)) (src : Sym2 V → ℕ → Bool) : ℕ → Finset (Sym2 V) × Finset (Sym2 V)
  | 0 => (∅, ∅)
  | t + 1 => by
    classical
    let st := adaptiveStep F src t
    exact match pickEdge (greedyAvail F st.1 st.2) with
      | some e => (insert e st.1, if src e t then insert e st.2 else st.2)
      | none => st

private noncomputable def adaptiveBit {V : Type*}
    (F : Finset (Sym2 V)) (src : Sym2 V → ℕ → Bool) (fb : ℕ → Bool) (t : ℕ) : Bool :=
  let st := adaptiveStep F src t
  match pickEdge (greedyAvail F st.1 st.2) with | some e => src e t | none => fb t

private lemma adaptiveStep_mono_fst {V : Type*} (F : Finset (Sym2 V)) (src : Sym2 V → ℕ → Bool)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : (adaptiveStep F src t₁).1 ⊆ (adaptiveStep F src t₂).1 := by
  classical
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    refine ih.trans ?_; dsimp only [adaptiveStep]
    cases pickEdge (greedyAvail F (adaptiveStep F src _).1 (adaptiveStep F src _).2) with
    | none => exact Finset.Subset.rfl
    | some _ => exact Finset.subset_insert _ _

private lemma adaptiveStep_snd_mono {V : Type*} (F : Finset (Sym2 V)) (src : Sym2 V → ℕ → Bool)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : (adaptiveStep F src t₁).2 ⊆ (adaptiveStep F src t₂).2 := by
  classical
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    refine ih.trans ?_; dsimp only [adaptiveStep]
    cases pickEdge (greedyAvail F (adaptiveStep F src m).1 (adaptiveStep F src m).2) with
    | none => exact Finset.Subset.rfl
    | some e =>
      dsimp only
      by_cases hb : src e m = true
      · simp only [hb, ↓reduceIte]; exact Finset.subset_insert _ _
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact Finset.Subset.rfl

private lemma card_adaptiveStep_fst_le {V : Type*} (F : Finset (Sym2 V)) (src : Sym2 V → ℕ → Bool)
    (t : ℕ) : #(adaptiveStep F src t).1 ≤ t := by
  classical
  induction t with
  | zero => simp [adaptiveStep]
  | succ t ih =>
    dsimp only [adaptiveStep]
    cases pickEdge (greedyAvail F (adaptiveStep F src t).1 (adaptiveStep F src t).2) with
    | none => exact ih.trans (Nat.le_succ t)
    | some _ => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

private lemma adaptiveStep_invariant {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (ω : G.edgeSet → Bool) (t : ℕ) :
    let src : Sym2 V → ℕ → Bool := fun e _ ↦ by
      classical exact if he : e ∈ G.edgeSet then ω ⟨e, he⟩ else false
    (adaptiveStep F src t).2 ⊆ (adaptiveStep F src t).1 ∧ (adaptiveStep F src t).1 ⊆ F ∧
      (∀ e ∈ (adaptiveStep F src t).2, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true) ∧
      (∀ e₁ ∈ (adaptiveStep F src t).2, ∀ e₂ ∈ (adaptiveStep F src t).2,
        e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) := by
  classical
  intro src
  induction t with
  | zero => simp [adaptiveStep]
  | succ t ih =>
    dsimp only [adaptiveStep]
    cases hpick : pickEdge (greedyAvail F (adaptiveStep F src t).1 (adaptiveStep F src t).2) with
    | none => exact ih
    | some e =>
      have heA := mem_greedyAvail.mp (mem_of_pickEdge_eq_some hpick)
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (hF heA.1)
      have hfst : insert e (adaptiveStep F src t).1 ⊆ F :=
        Finset.insert_subset_iff.mpr ⟨heA.1, ih.2.1⟩
      by_cases hb : src e t = true
      · have hωe : ω ⟨e, heG⟩ = true := by simpa [src, heG] using hb
        simp only [hb, ↓reduceIte]
        refine ⟨Finset.insert_subset_insert _ ih.1, hfst, fun x hx ↦ ?_,
          fun e₁ he₁ e₂ he₂ hne v ↦ ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxM; exacts [⟨heG, hωe⟩, ih.2.2.1 x hxM]
        · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp he₂ with rfl | h2
          · exact False.elim (hne rfl)
          · exact heA.2.2 e₂ h2 v
          · exact fun ⟨hv₁, hv₂⟩ ↦ heA.2.2 e₁ h1 v ⟨hv₂, hv₁⟩
          · exact ih.2.2.2 e₁ h1 e₂ h2 hne v
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ih.1.trans (Finset.subset_insert _ _), hfst, ih.2.2.1, ih.2.2.2⟩

private lemma card_sdiff_greedyAvail_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] [Fintype G.edgeSet] {F R M : Finset (Sym2 V)}
    (hF : F ⊆ G.edgeFinset) (hM : M ⊆ G.edgeFinset) {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) :
    #(F \ greedyAvail F R M) ≤ #R + 2 * d * #M := by
  classical
  let hitBy : Sym2 V → Finset (Sym2 V) := fun e' ↦ F.filter fun e ↦ ∃ v : V, v ∈ e ∧ v ∈ e'
  have hsub : F \ greedyAvail F R M ⊆ R ∪ M.biUnion hitBy := by
    intro e he; rcases Finset.mem_sdiff.mp he with ⟨heF, heA⟩
    rw [mem_greedyAvail] at heA; push Not at heA
    by_cases heR : e ∈ R
    · exact Finset.mem_union_left _ heR
    · obtain ⟨e', he'M, v, hve, hve'⟩ := heA heF heR
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e', he'M, Finset.mem_filter.mpr ⟨heF, v, hve, hve'⟩⟩)
  have hhit_le : ∀ e' ∈ M, #(hitBy e') ≤ 2 * d := by
    intro e' he'M; have he'G : e' ∈ G.edgeSet := G.mem_edgeFinset.mp (hM he'M)
    induction e' using Sym2.ind with | _ u v =>
    have hsub_inc : hitBy s(u, v) ⊆ G.incidenceFinset u ∪ G.incidenceFinset v := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨heF, w, hwe, hwu⟩
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (hF heF)
      rcases Sym2.mem_iff.mp hwu with rfl | rfl
      · exact Finset.mem_union_left _ (G.mem_incidenceFinset.mpr ⟨heG, hwe⟩)
      · exact Finset.mem_union_right _ (G.mem_incidenceFinset.mpr ⟨heG, hwe⟩)
    calc #(hitBy s(u, v)) ≤ #(G.incidenceFinset u ∪ G.incidenceFinset v) :=
          Finset.card_le_card hsub_inc
      _ ≤ #(G.incidenceFinset u) + #(G.incidenceFinset v) := Finset.card_union_le _ _
      _ = G.degree u + G.degree v := by
          rw [G.card_incidenceFinset_eq_degree u, G.card_incidenceFinset_eq_degree v]
      _ ≤ d + d := Nat.add_le_add (hdeg u) (hdeg v)
      _ = 2 * d := (two_mul d).symm
  calc #(F \ greedyAvail F R M) ≤ #(R ∪ M.biUnion hitBy) := Finset.card_le_card hsub
    _ ≤ #R + #(M.biUnion hitBy) := Finset.card_union_le _ _
    _ ≤ #R + ∑ e' ∈ M, #(hitBy e') := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ #R + ∑ _e' ∈ M, (2 * d) := Nat.add_le_add_left (Finset.sum_le_sum hhit_le) _
    _ = #R + 2 * d * #M := by simp [Finset.sum_const, mul_comm]

private lemma card_adaptiveStep_snd_eq_filter {V : Type*} (F : Finset (Sym2 V))
    (src : Sym2 V → ℕ → Bool) (fb : ℕ → Bool) (T : ℕ)
    (hnon : ∀ t : Fin T,
      (greedyAvail F (adaptiveStep F src t).1 (adaptiveStep F src t).2).Nonempty) :
    #(adaptiveStep F src T).2 =
      #((Finset.univ : Finset (Fin T)).filter fun t : Fin T ↦ adaptiveBit F src fb t = true) := by
  classical
  induction T with
  | zero => simp [adaptiveStep]
  | succ T ih =>
    have hprev := ih fun t ↦ hnon t.castSucc
    have hT' : (greedyAvail F (adaptiveStep F src T).1 (adaptiveStep F src T).2).Nonempty :=
      hnon (Fin.last T)
    obtain ⟨e, heA, hpick⟩ := pickEdge_eq_some hT'
    have hsub_step : (adaptiveStep F src T).2 ⊆ (adaptiveStep F src T).1 := by
      clear hprev ih hT' heA hpick hnon
      induction T with
      | zero => simp [adaptiveStep]
      | succ k ihk =>
        dsimp only [adaptiveStep]
        cases pickEdge (greedyAvail F (adaptiveStep F src k).1 (adaptiveStep F src k).2) with
        | none => exact ihk
        | some e' =>
          dsimp only; by_cases hb : src e' k = true
          · simp only [hb, ↓reduceIte]; exact Finset.insert_subset_insert _ ihk
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact ihk.trans (Finset.subset_insert _ _)
    have he_nmem : e ∉ (adaptiveStep F src T).2 :=
      fun h ↦ (mem_greedyAvail.mp heA).2.1 (hsub_step h)
    have hbit_split :
        #((Finset.univ : Finset (Fin (T + 1))).filter fun t : Fin (T + 1) ↦
            adaptiveBit F src fb (t : ℕ) = true) =
          #((Finset.univ : Finset (Fin T)).filter fun t : Fin T ↦
              adaptiveBit F src fb (t : ℕ) = true) +
            if adaptiveBit F src fb T = true then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
    have hstep1 : (adaptiveStep F src (T + 1)).2 =
        if src e T then insert e (adaptiveStep F src T).2 else (adaptiveStep F src T).2 := by
      dsimp only [adaptiveStep]; rw [hpick]
    have hbitT : adaptiveBit F src fb T = src e T := by dsimp only [adaptiveBit]; rw [hpick]
    rw [hbit_split, ← hprev, hstep1, hbitT]
    by_cases hst : src e T = true
    · simp [hst, Finset.card_insert_of_notMem he_nmem]
    · simp [hst]

private lemma bernoulliHomMeasure_real_image {ι κ : Type*} (θ : unitInterval) {S : Finset ι}
    (g : ι → κ) (hg : Set.InjOn g S) (f : ι → Bool) :
    (bernoulliHomMeasure κ θ).real {ω : κ → Bool | ∀ i ∈ S, ω (g i) = f i} =
      ∏ i ∈ S, if f i then (θ : ℝ) else 1 - (θ : ℝ) := by
  classical
  let fκ : κ → Bool := fun y ↦ if h : ∃ i ∈ S, g i = y then f h.choose else false
  have hfg : ∀ i ∈ S, fκ (g i) = f i := fun i hi ↦ by
    have hex : ∃ j ∈ S, g j = g i := ⟨i, hi, rfl⟩
    simp [fκ, hex, hg hex.choose_spec.1 hi hex.choose_spec.2]
  have hset : {ω : κ → Bool | ∀ i ∈ S, ω (g i) = f i} =
      ((S.image g : Finset κ) : Set κ).pi fun y ↦ ({fκ y} : Set Bool) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun h y hy ↦ ?_, fun h i hi ↦ (h _ (Finset.mem_image_of_mem _ hi)).trans (hfg i hi)⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; exact (h i hi).trans (hfg i hi).symm
  rw [hset, measureReal_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_prod,
    Finset.prod_image (fun x hx y hy hxy ↦ hg hx hy hxy)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_; rw [hfg i hi]
  cases hfi : f i
  · rw [bernoulliMeasure_apply_of_notMem_of_mem θ (measurableSet_singleton false) (by simp) rfl]
    simp
  · rw [bernoulliMeasure_apply_of_mem_of_notMem θ (measurableSet_singleton true) rfl (by simp)]
    simp

private lemma map_adaptiveBit_bondMeasure_prod_bernoulli {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (q : unitInterval)
    (T : ℕ) :
    let src : (G.edgeSet → Bool) → Sym2 V → ℕ → Bool := fun ω e _ ↦ by
      classical exact if he : e ∈ G.edgeSet then ω ⟨e, he⟩ else false
    ((G.bondMeasure q).prod (bernoulliHomMeasure (Fin T) q)).map
        (fun z (t : Fin T) ↦ adaptiveBit F (src z.1)
          (fun k ↦ if hk : k < T then z.2 ⟨k, hk⟩ else false) t) =
      bernoulliHomMeasure (Fin T) q := by
  classical
  intro src
  let τExt : (Fin T → Bool) → ℕ → Bool := fun τ k ↦ if hk : k < T then τ ⟨k, hk⟩ else false
  let φ : (G.edgeSet → Bool) × (Fin T → Bool) → (Fin T → Bool) :=
    fun z t ↦ adaptiveBit F (src z.1) (τExt z.2) t
  refine Measure.ext_of_measureReal_singleton fun β ↦ ?_
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton β)]
  let βExt : ℕ → Bool := fun k ↦ if hk : k < T then β ⟨k, hk⟩ else false
  have hagree : ∀ (ω : G.edgeSet → Bool) (τ : Fin T → Bool) (n : ℕ), n ≤ T →
      (∀ t : Fin T, (t : ℕ) < n → adaptiveBit F (src ω) (τExt τ) t = β t) →
      adaptiveStep F (src ω) n = adaptiveStep F (fun _ ↦ βExt) n := by
    intro ω τ n hn hlt; induction n with
    | zero => rfl
    | succ n ih =>
      have ihn := ih (Nat.le_of_succ_le hn) fun t ht ↦ hlt t (Nat.lt_succ_of_lt ht)
      have hbit := hlt ⟨n, hn⟩ (Nat.lt_succ_self n)
      dsimp only [adaptiveStep, adaptiveBit] at hbit ⊢; rw [ihn] at hbit ⊢
      cases hpick : pickEdge (greedyAvail F (adaptiveStep F (fun _ ↦ βExt) n).1
          (adaptiveStep F (fun _ ↦ βExt) n).2) with
      | none => rfl
      | some e =>
        rw [hpick] at hbit; dsimp only at hbit ⊢
        have hb : src ω e n = βExt n := hbit.trans (by simp [βExt, Nat.lt_of_succ_le hn])
        simp only [hb]
  let A_at : Fin T → Finset (Sym2 V) := fun t ↦
    greedyAvail F (adaptiveStep F (fun _ ↦ βExt) t).1 (adaptiveStep F (fun _ ↦ βExt) t).2
  let edgeOpt : Fin T → Option (Sym2 V) := fun t ↦ pickEdge (A_at t)
  have hpre : φ ⁻¹' {β} =
      {ω : G.edgeSet → Bool | ∀ t : Fin T, ∀ e : Sym2 V, edgeOpt t = some e →
        ∀ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = β t} ×ˢ
      {τ : Fin T → Bool | ∀ t : Fin T, edgeOpt t = none → τ t = β t} := by
    ext ⟨ω, τ⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · intro hφ; have hfor : ∀ t : Fin T, adaptiveBit F (src ω) (τExt τ) t = β t := congrFun hφ
      refine ⟨fun t e hp he ↦ ?_, fun t hp ↦ ?_⟩
      · have hst := hagree ω τ t t.isLt.le fun u _ ↦ hfor u
        have hbit := hfor t; dsimp only [adaptiveBit] at hbit; rw [hst] at hbit
        change (match edgeOpt t with | some e => src ω e t | none => τExt τ t) = β t at hbit
        rw [hp] at hbit; simpa [src, he] using hbit
      · have hst := hagree ω τ t t.isLt.le fun u _ ↦ hfor u
        have hbit := hfor t; dsimp only [adaptiveBit] at hbit; rw [hst] at hbit
        change (match edgeOpt t with | some e => src ω e t | none => τExt τ t) = β t at hbit
        rw [hp] at hbit; simpa [τExt, t.isLt] using hbit
    · rintro ⟨hω, hτ⟩; ext t
      have hall : ∀ n ≤ T, ∀ u : Fin T, (u : ℕ) < n →
          adaptiveBit F (src ω) (τExt τ) u = β u := by
        intro n hn; induction n with
        | zero => intro u hu; exact False.elim (Nat.not_lt_zero _ hu)
        | succ n ih =>
          intro u hu; rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
          · exact ih (Nat.le_of_succ_le hn) u hlt
          · have hst :=
              hagree ω τ u u.isLt.le fun v hv ↦ ih (Nat.le_of_succ_le hn) v (heq ▸ hv)
            dsimp only [adaptiveBit]; rw [hst]
            change (match edgeOpt u with | some e => src ω e u | none => τExt τ u) = β u
            cases hp : edgeOpt u with
            | none => simpa [τExt, u.isLt] using hτ u hp
            | some e =>
              have heG := G.mem_edgeFinset.mp
                (hF (mem_greedyAvail.mp (mem_of_pickEdge_eq_some hp)).1)
              simpa [src, heG] using hω u e hp heG
      exact hall T le_rfl t t.isLt
  rw [hpre, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]
  let Sω_idx : Finset (Fin T) := Finset.univ.filter fun t ↦ (A_at t).Nonempty
  let Sτ_idx : Finset (Fin T) := Finset.univ.filter fun t ↦ ¬ (A_at t).Nonempty
  let edgeAt : {t : Fin T // t ∈ Sω_idx} → G.edgeSet := fun t ↦
    let hA := (Finset.mem_filter.mp t.property).2
    ⟨(pickEdge_eq_some hA).choose, G.mem_edgeFinset.mp
      (hF (mem_greedyAvail.mp (pickEdge_eq_some hA).choose_spec.1).1)⟩
  have hedgeAt_spec : ∀ t : {t : Fin T // t ∈ Sω_idx},
      edgeOpt t.val = some (edgeAt t : Sym2 V) :=
    fun t ↦ (pickEdge_eq_some (Finset.mem_filter.mp t.property).2).choose_spec.2
  have hedgeAt_inj : Function.Injective edgeAt := by
    have hlt_ne : ∀ t₁ t₂ : {t : Fin T // t ∈ Sω_idx},
        (t₁.val : ℕ) < t₂.val → edgeAt t₁ ≠ edgeAt t₂ := by
      intro t₁ t₂ hlt heq
      have hspec1 : pickEdge (greedyAvail F (adaptiveStep F (fun _ ↦ βExt) t₁.val).1
          (adaptiveStep F (fun _ ↦ βExt) t₁.val).2) = some (edgeAt t₁ : Sym2 V) :=
        hedgeAt_spec t₁
      have hmem1 : (edgeAt t₁ : Sym2 V) ∈ (adaptiveStep F (fun _ ↦ βExt) (t₁.val + 1)).1 := by
        dsimp only [adaptiveStep]; rw [hspec1]; exact Finset.mem_insert_self _ _
      have hmem2 := adaptiveStep_mono_fst F (fun _ ↦ βExt) (Nat.succ_le_of_lt hlt) hmem1
      rw [congrArg Subtype.val heq] at hmem2
      exact (mem_greedyAvail.mp (mem_of_pickEdge_eq_some (hedgeAt_spec t₂))).2.1 hmem2
    intro t₁ t₂ heq; rcases lt_trichotomy (t₁.val : ℕ) t₂.val with hlt | heqv | hgt
    exacts [False.elim (hlt_ne t₁ t₂ hlt heq), Subtype.ext (Fin.ext heqv),
      False.elim (hlt_ne t₂ t₁ hgt heq.symm)]
  have hω_set : {ω : G.edgeSet → Bool | ∀ t : Fin T, ∀ e : Sym2 V, edgeOpt t = some e →
      ∀ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = β t} =
      {ω : G.edgeSet → Bool | ∀ t ∈ Sω_idx.attach, ω (edgeAt t) = β t.val} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_attach, forall_true_left, Subtype.forall]
    refine ⟨fun h t ht ↦ h t _ (hedgeAt_spec ⟨t, ht⟩) _, fun h t e hp he ↦ ?_⟩
    have hA : (A_at t).Nonempty := ⟨e, mem_of_pickEdge_eq_some hp⟩
    have ht : t ∈ Sω_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
    have hsub : edgeAt ⟨t, ht⟩ = ⟨e, he⟩ :=
      Subtype.ext (Option.some.inj ((hedgeAt_spec ⟨t, ht⟩).symm.trans hp))
    rw [← hsub]; exact h t ht
  have hτ_set : {τ : Fin T → Bool | ∀ t : Fin T, edgeOpt t = none → τ t = β t} =
      {τ : Fin T → Bool | ∀ t ∈ Sτ_idx, τ (id t) = β t} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Sτ_idx, Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
    refine ⟨fun h t hn ↦ h t (pickEdge_eq_none hn), fun h t hp ↦ h t fun ⟨e, he⟩ ↦ ?_⟩
    have ⟨_, _, hp'⟩ := pickEdge_eq_some ⟨e, he⟩
    dsimp only [edgeOpt] at hp; rw [hp] at hp'; cases hp'
  rw [hω_set, hτ_set, G.bondMeasure_def,
    bernoulliHomMeasure_real_image q edgeAt hedgeAt_inj.injOn (fun t ↦ β t.val),
    bernoulliHomMeasure_real_image q id Function.injective_id.injOn β,
    Finset.prod_attach Sω_idx (fun t ↦ if β t then (q : ℝ) else 1 - (q : ℝ)),
    show (∏ t ∈ Sω_idx, if β t then (q : ℝ) else 1 - (q : ℝ)) *
        (∏ t ∈ Sτ_idx, if β t then (q : ℝ) else 1 - (q : ℝ)) =
      ∏ t : Fin T, if β t then (q : ℝ) else 1 - (q : ℝ) from by
    simpa [Sω_idx, Sτ_idx] using Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun t : Fin T ↦ (A_at t).Nonempty) (fun t ↦ if β t then (q : ℝ) else 1 - (q : ℝ)),
    bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]

private lemma isUpperSet_exists_matching {V : Type*} (G : SimpleGraph V) (F : Finset (Sym2 V))
    (r : ℝ) :
    IsUpperSet {ω : G.edgeSet → Bool | ∃ M : (G.bondOpenGraph ω).Subgraph,
      M.IsMatching ∧ M.edgeSet ⊆ (F : Set (Sym2 V)) ∧ r ≤ (M.edgeSet.ncard : ℝ)} := by
  rintro ω₁ ω₂ hle ⟨M, hM, hMF, hcard⟩
  refine ⟨{ verts := M.verts
            Adj := M.Adj
            adj_sub := fun {u v} huv ↦ by
              rcases M.adj_sub huv with ⟨hG, hω₁⟩
              exact ⟨hG, Bool.eq_true_of_true_le (hω₁ ▸ hle ⟨s(u, v), G.mem_edgeSet.mpr hG⟩)⟩
            edge_vert := M.edge_vert
            symm := M.symm }, hM, hMF, hcard⟩

private lemma bondMeasure_real_exists_matching_large {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [∀ v, Fintype (G.neighborSet v)] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    {s δ₁ : ℝ} (hs0 : 0 ≤ s) (hsF : s ≤ (#F : ℝ)) (hδ₁ : 0 < δ₁)
    (hlarge : 1 < (min δ₁ 1 / 24) * s / d) :
    1 - Real.exp (-((min δ₁ 1 / 24) * s / d)) ≤
      (G.bondMeasure ⟨min δ₁ 1 / d, by positivity,
        (div_le_one (Nat.cast_pos.mpr hd)).mpr
          (by linarith [min_le_right δ₁ 1, show (1 : ℝ) ≤ d by exact_mod_cast hd])⟩).real
        {ω | ∃ M : (G.bondOpenGraph ω).Subgraph, M.IsMatching ∧
          M.edgeSet ⊆ (F : Set (Sym2 V)) ∧ (min δ₁ 1 / 24) * s / d ≤ (M.edgeSet.ncard : ℝ)} := by
  classical
  let δ₂ : ℝ := min δ₁ 1 / 24
  let q' : unitInterval := ⟨min δ₁ 1 / d, by positivity,
    (div_le_one (Nat.cast_pos.mpr hd)).mpr
      (by linarith [min_le_right δ₁ 1, show (1 : ℝ) ≤ d by exact_mod_cast hd])⟩
  let E : Set (G.edgeSet → Bool) := {ω | ∃ M : (G.bondOpenGraph ω).Subgraph,
    M.IsMatching ∧ M.edgeSet ⊆ (F : Set (Sym2 V)) ∧ δ₂ * s / d ≤ (M.edgeSet.ncard : ℝ)}
  have hE_meas : MeasurableSet E := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hδ₂_le : δ₂ ≤ 1 / 24 := by dsimp [δ₂]; linarith [min_le_right δ₁ 1]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_gt_24 : (24 : ℝ) < s := by
    have h1 : 1 < (1 / 24 : ℝ) * s / d := lt_of_lt_of_le hlarge
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδ₂_le hs0) hd_pos.le)
    have h2 : (24 : ℝ) * d < s := by have := (lt_div_iff₀ hd_pos).mp h1; linarith
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let T₀ : ℕ := Nat.floor (s / 2)
  have hT₀_le : (T₀ : ℝ) ≤ s / 2 := Nat.floor_le (by positivity)
  have hT₀_gt : (11 / 24 : ℝ) * s < (T₀ : ℝ) := by linarith [Nat.lt_floor_add_one (s / 2)]
  have hμ_gt : 11 * (δ₂ * s / d) < (T₀ : ℝ) * (q' : ℝ) := by
    have hq'_eq : (q' : ℝ) = 24 * δ₂ / d := by dsimp [q', δ₂]; ring
    rw [hq'_eq]
    have hmul := mul_lt_mul_of_pos_right hT₀_gt (by positivity : 0 < 24 * δ₂ / d)
    linarith [show (11 / 24 : ℝ) * s * (24 * δ₂ / d) = 11 * (δ₂ * s / d) by ring]
  let src : (G.edgeSet → Bool) → Sym2 V → ℕ → Bool := fun ω e _ ↦
    if he : e ∈ G.edgeSet then ω ⟨e, he⟩ else false
  let τExt : (Fin T₀ → Bool) → ℕ → Bool := fun τ k ↦ if hk : k < T₀ then τ ⟨k, hk⟩ else false
  let μ_prod := (G.bondMeasure q').prod (bernoulliHomMeasure (Fin T₀) q')
  let goodBit : (G.edgeSet → Bool) × (Fin T₀ → Bool) → Fin T₀ → Bool :=
    fun z t ↦ adaptiveBit F (src z.1) (τExt z.2) t
  have hbad_sub : Eᶜ ×ˢ (Set.univ : Set (Fin T₀ → Bool)) ⊆
      {z : (G.edgeSet → Bool) × (Fin T₀ → Bool) |
        (((Finset.univ : Finset (Fin T₀)).filter fun t ↦ goodBit z t = true).card : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * (((Finset.univ : Finset (Fin T₀)).card : ℝ) * (q' : ℝ))} := by
    rintro ⟨ω, τ⟩ ⟨hω, -⟩; simp only [Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin]
    have hM_lt : (#(adaptiveStep F (src ω) T₀).2 : ℝ) < δ₂ * s / d := by
      by_contra! hge; apply hω; have hinv := adaptiveStep_invariant G hF ω T₀
      obtain ⟨M', hM', hM'F, hM'card⟩ := exists_matchingSubgraph_of_finset G ω
        (hinv.2.1.trans' hinv.1) hinv.2.2.1 hinv.2.2.2
      exact ⟨M', hM', hM'F, by rw [hM'card]; exact hge⟩
    have hnon : ∀ t : Fin T₀,
        (greedyAvail F (adaptiveStep F (src ω) t).1 (adaptiveStep F (src ω) t).2).Nonempty := by
      intro t; have hinv_t := adaptiveStep_invariant G hF ω t
      have hM_t_lt : (#(adaptiveStep F (src ω) t).2 : ℝ) < δ₂ * s / d := lt_of_le_of_lt
        (Nat.cast_le.mpr (Finset.card_le_card (adaptiveStep_snd_mono F (src ω) t.isLt.le))) hM_lt
      have hR_t_lt : (#(adaptiveStep F (src ω) t).1 : ℝ) < s / 2 := lt_of_le_of_lt
        (Nat.cast_le.mpr (card_adaptiveStep_fst_le F (src ω) t))
        (lt_of_lt_of_le (Nat.cast_lt.mpr t.isLt) hT₀_le)
      have hsdiff : (#(F \ greedyAvail F (adaptiveStep F (src ω) t).1
          (adaptiveStep F (src ω) t).2) : ℝ) < (#F : ℝ) := by
        have hcr : (#(F \ greedyAvail F (adaptiveStep F (src ω) t).1
            (adaptiveStep F (src ω) t).2) : ℝ) ≤
            #(adaptiveStep F (src ω) t).1 + 2 * d * #(adaptiveStep F (src ω) t).2 := by
          exact_mod_cast card_sdiff_greedyAvail_le G hF
            (hinv_t.1.trans hinv_t.2.1 |>.trans hF) hdeg
        have h2dM := mul_lt_mul_of_pos_left hM_t_lt (by positivity : (0 : ℝ) < 2 * d)
        have h2d_eq : (2 : ℝ) * d * (δ₂ * s / d) = 2 * δ₂ * s := by field_simp [hd_pos.ne']
        have h2δ₂ : 2 * δ₂ * s ≤ (1 / 12 : ℝ) * s := by nlinarith [hδ₂_le, hs0]
        linarith
      have hsdiff_nat : #(F \ greedyAvail F (adaptiveStep F (src ω) t).1
          (adaptiveStep F (src ω) t).2) < #F := by exact_mod_cast hsdiff
      by_contra hA_empty; rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
      rw [hA_empty, Finset.sdiff_empty] at hsdiff_nat; exact Nat.lt_irrefl _ hsdiff_nat
    rw [← card_adaptiveStep_snd_eq_filter F (src ω) (τExt τ) T₀ hnon]; linarith
  have hchernoff := ProbabilityTheory.bernoulliHomMeasure_real_card_true_le_exp q'
    (Finset.univ : Finset (Fin T₀)) (δ := (1 / 2 : ℝ)) (by norm_num)
  have hprob_bad : (G.bondMeasure q').real Eᶜ ≤ Real.exp (-(δ₂ * s / d)) := by
    calc (G.bondMeasure q').real Eᶜ = μ_prod.real (Eᶜ ×ˢ Set.univ) := by
          dsimp only [μ_prod]; rw [measureReal_def, measureReal_def, Measure.prod_prod,
            measure_univ, mul_one]
      _ ≤ μ_prod.real (goodBit ⁻¹' {β : Fin T₀ → Bool |
            (((Finset.univ : Finset (Fin T₀)).filter fun t ↦ β t = true).card : ℝ) ≤
              (1 - (1 / 2 : ℝ)) * (((Finset.univ : Finset (Fin T₀)).card : ℝ) * (q' : ℝ))}) :=
          measureReal_mono hbad_sub
      _ = (μ_prod.map goodBit).real {β : Fin T₀ → Bool |
            (((Finset.univ : Finset (Fin T₀)).filter fun t ↦ β t = true).card : ℝ) ≤
              (1 - (1 / 2 : ℝ)) * (((Finset.univ : Finset (Fin T₀)).card : ℝ) * (q' : ℝ))} :=
          (map_measureReal_apply (measurable_of_countable _)
            (Set.Countable.measurableSet (Set.to_countable _))).symm
      _ ≤ Real.exp (-(((Finset.univ : Finset (Fin T₀)).card : ℝ) * (q' : ℝ)) *
            (1 / 2 : ℝ) ^ 2 / 2) := by
          rw [map_adaptiveBit_bondMeasure_prod_bernoulli G hF q' T₀]; exact hchernoff
      _ ≤ Real.exp (-(δ₂ * s / d)) := by
          refine Real.exp_le_exp.mpr ?_; rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have hE_compl : (G.bondMeasure q').real Eᶜ = 1 - (G.bondMeasure q').real E := by
    rw [measureReal_compl hE_meas]; simp
  linarith

/-- **Percolation matching lemma**: for any finite-edge locally finite graph $G$ with
$\forall v,\, \deg_G(v) \le d$ ($d \ge 1$), $F \subseteq E(G)$, $0 \le s \le |F|$, and
$\delta_1 > 0$, setting $\delta_2 := \min(\delta_1, 1) / 24$ and
$q := \mathrm{proj}_{[0, 1]}(\delta_1 / d)$, bond percolation at density $q$ contains an open
matching subgraph $M$ with $E(M) \subseteq F$ and $|E(M)| \ge \delta_2 s / d$ with probability at
least $1 - \exp(-\delta_2 s / d)$. -/
theorem bondMeasure_real_exists_matching_ge {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [∀ v, Fintype (G.neighborSet v)] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ d)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) {s δ₁ : ℝ} (hs0 : 0 ≤ s)
    (hsF : s ≤ (#F : ℝ)) (hδ₁ : 0 < δ₁) :
    1 - Real.exp (-((min δ₁ 1 / 24) * s / d)) ≤
      (G.bondMeasure (Set.projIcc 0 1 zero_le_one (δ₁ / d))).real
        {ω | ∃ M : (G.bondOpenGraph ω).Subgraph, M.IsMatching ∧
          M.edgeSet ⊆ (F : Set (Sym2 V)) ∧ (min δ₁ 1 / 24) * s / d ≤ (M.edgeSet.ncard : ℝ)} := by
  classical
  let δ₂ : ℝ := min δ₁ 1 / 24
  let q : unitInterval := Set.projIcc 0 1 zero_le_one (δ₁ / d)
  let E : Set (G.edgeSet → Bool) := {ω | ∃ M : (G.bondOpenGraph ω).Subgraph,
    M.IsMatching ∧ M.edgeSet ⊆ (F : Set (Sym2 V)) ∧ δ₂ * s / d ≤ (M.edgeSet.ncard : ℝ)}
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let q' : unitInterval := ⟨min δ₁ 1 / d, by positivity,
    (div_le_one hd_pos).mpr
      (by linarith [min_le_right δ₁ 1, show (1 : ℝ) ≤ d by exact_mod_cast hd])⟩
  have hq'_le_q : q' ≤ q := by
    change (q' : ℝ) ≤ (q : ℝ); dsimp [q, q']; rw [Set.coe_projIcc]
    exact le_max_of_le_right (le_min q'.property.2
      (div_le_div_of_nonneg_right (min_le_left _ _) hd_pos.le))
  have hE_meas : MeasurableSet E := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hmono_q : (G.bondMeasure q').real E ≤ (G.bondMeasure q).real E := by
    rw [G.bondMeasure_def, G.bondMeasure_def]
    exact ProbabilityTheory.bernoulliHomMeasure_real_mono_of_isUpperSet hq'_le_q
      (isUpperSet_exists_matching G F _) hE_meas
  have hlow : 1 - Real.exp (-(δ₂ * s / d)) ≤ (G.bondMeasure q').real E := by
    by_cases hsmall : δ₂ * s / d ≤ 1
    · let F_edge : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ F
      have hF_card : #F_edge = #F := Finset.card_bij (fun e _ ↦ (e : Sym2 V))
        (fun _ he ↦ (Finset.mem_filter.mp he).2) (fun _ _ _ _ heq ↦ Subtype.ext heq)
        (fun e heF ↦ ⟨⟨e, G.mem_edgeFinset.mp (hF heF)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF⟩, rfl⟩)
      have hcompl_sub : Eᶜ ⊆ {ω : G.edgeSet → Bool | ∀ e ∈ F_edge, ω e = false} := by
        intro ω hω e heF_edge; by_contra hnt; apply hω
        have he_open : ω e = true := Bool.eq_true_of_not_eq_false hnt
        have heF : (e : Sym2 V) ∈ F := (Finset.mem_filter.mp heF_edge).2
        rcases e with ⟨eVal, heG⟩
        induction eVal using Sym2.ind with | _ u v =>
        have huv : (G.bondOpenGraph ω).Adj u v := ⟨G.mem_edgeSet.mp heG, he_open⟩
        refine ⟨(G.bondOpenGraph ω).subgraphOfAdj huv,
          SimpleGraph.Subgraph.IsMatching.subgraphOfAdj huv, ?_, ?_⟩
        · rw [SimpleGraph.edgeSet_subgraphOfAdj]; exact Set.singleton_subset_iff.mpr heF
        · rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton]; simpa using hsmall
      have hprob_compl : (G.bondMeasure q').real Eᶜ ≤ (1 - (q' : ℝ)) ^ #F := by
        rw [G.bondMeasure_def]
        exact (measureReal_mono hcompl_sub).trans_eq
          (by rw [ProbabilityTheory.bernoulliHomMeasure_real_forall_false, hF_card])
      have h1q'_le_exp : (1 - (q' : ℝ)) ^ #F ≤ Real.exp (-(δ₂ * s / d)) := by
        have hbase : 1 - (q' : ℝ) ≤ Real.exp (-(q' : ℝ)) := by
          linarith [Real.add_one_le_exp (-(q' : ℝ))]
        have hnn : 0 ≤ (min δ₁ 1 / 24) * s / d := by positivity
        calc (1 - (q' : ℝ)) ^ #F ≤ (Real.exp (-(q' : ℝ))) ^ #F :=
              pow_le_pow_left₀ (sub_nonneg.mpr q'.property.2) hbase #F
          _ = Real.exp (-((#F : ℝ) * (q' : ℝ))) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ Real.exp (-(s * (q' : ℝ))) :=
              Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hsF q'.property.1))
          _ = Real.exp (-(24 * ((min δ₁ 1 / 24) * s / d))) := by congr 1; dsimp [q']; ring
          _ ≤ Real.exp (-((min δ₁ 1 / 24) * s / d)) := Real.exp_le_exp.mpr (by linarith)
      have hE_compl : (G.bondMeasure q').real Eᶜ = 1 - (G.bondMeasure q').real E := by
        rw [measureReal_compl hE_meas]; simp
      linarith
    · exact bondMeasure_real_exists_matching_large G hd hdeg hF hs0 hsF hδ₁ (lt_of_not_ge hsmall)
  exact hlow.trans hmono_q

end PercolationMatching

/-! ### 4. Concrete `[Nontrivial]` witnesses on $K_3$ and $C_4$ -/

section NonVacuityWitnesses

private lemma card_edgeSet_top_fin_three : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
  rw [card_edgeSet, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide

private lemma card_edgeSet_cycleFour : Fintype.card (cycleGraph 4).edgeSet = 4 := by
  rw [card_edgeSet]; decide

private lemma fin_three_isVertexConnected_of_minDegree {H : SimpleGraph (Fin 3)}
    (hH : ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree) : H.IsVertexConnected 1 := by
  classical
  have hdeg := hH
  rw [isVertexConnected_one]; refine ⟨⟨fun u v ↦ ?_⟩, inferInstance⟩
  rcases eq_or_ne u v with rfl | huv
  · exact Reachable.refl u
  · by_cases hadj : H.Adj u v
    · exact hadj.reachable
    · obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
      obtain ⟨x, hux⟩ := Finset.card_pos.mp (hdeg.trans (H.minDegree_le_degree u))
      have hux' : H.Adj u x := (mem_neighborFinset _ _ _).mp hux
      have hxw : x = w := by
        have hxu : x ≠ u := hux'.ne'; have hxv : x ≠ v := fun h ↦ hadj (h ▸ hux')
        exact Fin.ext (by omega)
      obtain ⟨y, hvy⟩ := Finset.card_pos.mp (hdeg.trans (H.minDegree_le_degree v))
      have hvy' : H.Adj v y := (mem_neighborFinset _ _ _).mp hvy
      have hyw : y = w := by
        have hyv : y ≠ v := hvy'.ne'; have hyu : y ≠ u := fun h ↦ hadj (h ▸ hvy').symm
        exact Fin.ext (by omega)
      exact (hxw ▸ hux').reachable.trans (hyw ▸ hvy').symm.reachable

/-- On $K_3 = \top_{\mathrm{Fin}\,3}$, every edge ordering satisfies
$\tau_{K_3}(\delta \ge 1) = \tau_{K_3}(\kappa \ge 1) = 2$. -/
theorem hittingTime_minDegree_eq_isVertexConnected_top_fin_three
    (π : EdgeOrder (⊤ : SimpleGraph (Fin 3))) :
    let K3 : SimpleGraph (Fin 3) := ⊤
    hittingTime K3 {H : SimpleGraph (Fin 3) | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} π = 2 ∧
      hittingTime K3 {H : SimpleGraph (Fin 3) | H.IsVertexConnected 1} π = 2 := by
  intro K3
  have hcard : Fintype.card K3.edgeSet = 3 := card_edgeSet_top_fin_three
  have hnot_deg : ∀ j ≤ 1, processGraph K3 π j ∉
      {H : SimpleGraph (Fin 3) | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} := by
    intro j hj hmem
    classical
    have hdeg := hmem
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (hdeg.trans ((processGraph K3 π 0).minDegree_le_degree 0))
      rw [mem_neighborFinset, processGraph_zero] at hw; exact hw
    · let e0 := (π.toEquiv ⟨0, by rw [hcard]; decide⟩ : Sym2 (Fin 3))
      obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ∉ e0 := by
        induction e0 using Sym2.ind with | _ a b =>
        obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
          fin_cases a <;> fin_cases b <;> decide
        exact ⟨c, by simp [Sym2.mem_iff, hca, hcb]⟩
      obtain ⟨w, hcw⟩ := Finset.card_pos.mp
        (hdeg.trans ((processGraph K3 π 1).minDegree_le_degree c))
      rcases (processGraph_adj π 1 c w).mp ((mem_neighborFinset _ _ _).mp hcw) with ⟨hadj, hlt⟩
      have h0 : π.toEquiv.symm ⟨s(c, w), K3.mem_edgeSet.mpr hadj⟩ =
          ⟨0, by rw [hcard]; decide⟩ := Fin.ext (Nat.lt_one_iff.mp hlt)
      have heq : s(c, w) = e0 := by
        simpa [e0] using congrArg (fun x ↦ (π.toEquiv x : Sym2 (Fin 3))) h0
      exact hc (heq ▸ Sym2.mem_mk_left c w)
  have h2_deg : processGraph K3 π 2 ∈
      {H : SimpleGraph (Fin 3) | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} := by
    intro _; refine le_minDegree_of_forall_le_degree _ _ fun u ↦ ?_
    have hdiff_card : (K3.edgeSet \ (processGraph K3 π 2).edgeSet).ncard = 1 := by
      rw [Set.ncard_sdiff (edgeSet_subset_edgeSet.mpr (processGraph_le π 2)) (Set.toFinite _),
        ← Set.fintypeCard_eq_ncard, hcard, ncard_edgeSet_processGraph, hcard]; norm_num
    obtain ⟨e_miss, he_miss⟩ := Set.ncard_eq_one.mp hdiff_card
    obtain ⟨a, ha⟩ : ∃ a : Fin 3, a ≠ u ∧ s(u, a) ≠ e_miss := by
      induction e_miss using Sym2.ind with | _ x y =>
      fin_cases u <;> fin_cases x <;> fin_cases y <;> decide
    have hua : (processGraph K3 π 2).Adj u a := by
      rw [← mem_edgeSet]; by_contra hnw
      have hm : s(u, a) ∈ K3.edgeSet \ (processGraph K3 π 2).edgeSet :=
        ⟨K3.mem_edgeSet.mpr ha.1.symm, hnw⟩
      rw [he_miss, Set.mem_singleton_iff] at hm; exact ha.2 hm
    exact Finset.card_pos.mpr ⟨a, (mem_neighborFinset _ _ _).mpr hua⟩
  have h2_conn : (processGraph K3 π 2).IsVertexConnected 1 :=
    fin_three_isVertexConnected_of_minDegree h2_deg
  have hτ_deg_ge : 2 ≤ hittingTime K3
      {H : SimpleGraph (Fin 3) | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} π :=
    Nat.succ_le_of_lt (lt_hittingTime_of_forall_notMem (by rw [hcard]; decide) hnot_deg)
  exact ⟨le_antisymm (hittingTime_le_of_mem h2_deg) hτ_deg_ge,
    le_antisymm (hittingTime_le_of_mem h2_conn)
      (hτ_deg_ge.trans (hittingTime_minDegree_le_isVertexConnected 1 π))⟩

/-- Concrete `[Nontrivial]` witness on $K_3$ (`Fin 3`): the joint hypotheses of
`edgeOrderMeasure_real_hittingTime_eq_ge_of_bondMeasure` hold with $p = 1/2$, yielding a
strictly positive bond-percolation lower bound on
$\mathbb{P}_{K_3}^{\mathrm{ord}}(\tau_1 = \tau_{1c}) = 1$. -/
theorem exists_nontrivial_hittingTime_witness_top_three :
    ∃ (p : unitInterval),
      (0 : ℝ) < ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real
        {ω | (⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω ∉
            {H : SimpleGraph (Fin 3) | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} ∧
          ∀ H : SimpleGraph (Fin 3),
            (⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω ≤ H → H ≤ (⊤ : SimpleGraph (Fin 3)) →
            (∀ [DecidableRel H.Adj], 1 ≤ H.minDegree) → H.IsVertexConnected 1} ∧
      (edgeOrderMeasure (⊤ : SimpleGraph (Fin 3))).real
        {π | hittingTime (⊤ : SimpleGraph (Fin 3))
            {H : SimpleGraph (Fin 3) | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} π =
          hittingTime (⊤ : SimpleGraph (Fin 3))
            {H : SimpleGraph (Fin 3) | H.IsVertexConnected 1} π} = 1 := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Set (SimpleGraph (Fin 3)) := {H | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree}
  let Q : Set (SimpleGraph (Fin 3)) := {H | H.IsVertexConnected 1}
  have h1 : (edgeOrderMeasure K3).real {π | hittingTime K3 P π = hittingTime K3 Q π} = 1 := by
    have huniv : {π : EdgeOrder K3 | hittingTime K3 P π = hittingTime K3 Q π} = Set.univ := by
      ext π; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (hittingTime_minDegree_eq_isVertexConnected_top_fin_three π).1.trans
        (hittingTime_minDegree_eq_isVertexConnected_top_fin_three π).2.symm
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  refine ⟨p, ?_, h1⟩
  let ω₀ : K3.edgeSet → Bool := fun _ ↦ false
  have hω₀_mem : ω₀ ∈ {ω | K3.bondOpenGraph ω ∉ P ∧ ∀ H : SimpleGraph (Fin 3),
      K3.bondOpenGraph ω ≤ H → H ≤ K3 → H ∈ P → H ∈ Q} := by
    refine ⟨fun hmem ↦ ?_, fun _ _ _ hHP ↦ fin_three_isVertexConnected_of_minDegree hHP⟩
    classical
    have h0 := hmem
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (h0.trans ((K3.bondOpenGraph ω₀).minDegree_le_degree 0))
    rw [mem_neighborFinset, K3.bondOpenGraph_false] at hw; exact hw
  have hpos_atom : (0 : ℝ) < (K3.bondMeasure p).real {ω₀} := by
    rw [K3.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    exact Finset.prod_pos fun _ _ ↦ by norm_num [ω₀, p]
  exact lt_of_lt_of_le hpos_atom (measureReal_mono (Set.singleton_subset_iff.mpr hω₀_mem))

private noncomputable def cycleFourOrder (a b c d : (cycleGraph 4).edgeSet)
    (hinj : Function.Injective ![a, b, c, d]) : EdgeOrder (cycleGraph 4) :=
  EdgeOrder.ofEquiv (cycleGraph 4)
    ((finCongr card_edgeSet_cycleFour).trans (Equiv.ofBijective ![a, b, c, d]
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by rw [Fintype.card_fin, card_edgeSet_cycleFour]⟩)))

private lemma cycleFourOrder_symm_val (a b c d : (cycleGraph 4).edgeSet)
    (hinj : Function.Injective ![a, b, c, d]) (k : Fin 4) {e : (cycleGraph 4).edgeSet}
    (he : (e : Sym2 (Fin 4)) = (![a, b, c, d] k : Sym2 (Fin 4))) :
    ((cycleFourOrder a b c d hinj).toEquiv.symm e : ℕ) = k := by
  have hsub : e = ![a, b, c, d] k := Subtype.ext he
  have hk : (cycleFourOrder a b c d hinj).toEquiv
      ⟨k, by rw [card_edgeSet_cycleFour]; exact k.isLt⟩ = e := by
    have hfin : finCongr card_edgeSet_cycleFour
        ⟨k, by rw [card_edgeSet_cycleFour]; exact k.isLt⟩ = k := rfl
    simp [cycleFourOrder, EdgeOrder.toEquiv, EdgeOrder.ofEquiv, hfin, hsub]
  rw [← hk, Equiv.symm_apply_apply]

private lemma cycleFour_processGraph_adj (a b c d : (cycleGraph 4).edgeSet)
    (hinj : Function.Injective ![a, b, c, d]) {u v : Fin 4} (hadj : (cycleGraph 4).Adj u v)
    (k : Fin 4) {j : ℕ} (hkj : (k : ℕ) < j)
    (he : s(u, v) = (![a, b, c, d] k : Sym2 (Fin 4))) :
    (processGraph (cycleGraph 4) (cycleFourOrder a b c d hinj) j).Adj u v :=
  (processGraph_adj _ _ _ _).mpr
    ⟨hadj, by rw [cycleFourOrder_symm_val a b c d hinj k he]; exact hkj⟩

private lemma cycleFour_not_adj (a b c d : (cycleGraph 4).edgeSet)
    (hinj : Function.Injective ![a, b, c, d]) {u v : Fin 4} {j : ℕ} (k : Fin 4) (hjk : j ≤ k)
    (he : s(u, v) = (![a, b, c, d] k : Sym2 (Fin 4))) :
    ¬ (processGraph (cycleGraph 4) (cycleFourOrder a b c d hinj) j).Adj u v := by
  intro hadj; rcases (processGraph_adj _ _ _ _).mp hadj with ⟨_, hlt⟩
  rw [cycleFourOrder_symm_val a b c d hinj k he] at hlt; omega

private lemma cycleFour_path_isVertexConnected {H : SimpleGraph (Fin 4)}
    (h01 : H.Adj 0 1) (h12 : H.Adj 1 2) (h23 : H.Adj 2 3) : H.IsVertexConnected 1 := by
  rw [isVertexConnected_one]; refine ⟨⟨fun u v ↦ ?_⟩, inferInstance⟩
  have hreach0 : ∀ x : Fin 4, H.Reachable 0 x := fun x ↦ by
    fin_cases x <;> [exact Reachable.refl 0; exact h01.reachable;
      exact h01.reachable.trans h12.reachable;
      exact h01.reachable.trans (h12.reachable.trans h23.reachable)]
  exact (hreach0 u).symm.trans (hreach0 v)

/-- Concrete `[Nontrivial]` separation witness on $C_4$ (`Fin 4`): the hitting times of
$\delta \ge 1$ and $1$-vertex-connectivity separate strictly with positive probability
($\mathbb{P}_{C_4}^{\mathrm{ord}}(\tau_1 < \tau_{1c}) > 0$) while also coinciding with positive
probability ($\mathbb{P}_{C_4}^{\mathrm{ord}}(\tau_1 = \tau_{1c}) > 0$). -/
theorem exists_nontrivial_hittingTime_separation_cycleFour :
    let C4 : SimpleGraph (Fin 4) := cycleGraph 4
    let P : Set (SimpleGraph (Fin 4)) := {H | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree}
    let Q : Set (SimpleGraph (Fin 4)) := {H | H.IsVertexConnected 1}
    (∃ π₁ : EdgeOrder C4, hittingTime C4 P π₁ = 2 ∧ hittingTime C4 Q π₁ = 3) ∧
    (∃ π₂ : EdgeOrder C4, hittingTime C4 P π₂ = 3 ∧ hittingTime C4 Q π₂ = 3) ∧
    (0 : ℝ) < (edgeOrderMeasure C4).real {π | hittingTime C4 P π < hittingTime C4 Q π} ∧
    (0 : ℝ) < (edgeOrderMeasure C4).real {π | hittingTime C4 P π = hittingTime C4 Q π} := by
  classical
  let C4 : SimpleGraph (Fin 4) := cycleGraph 4
  let P : Set (SimpleGraph (Fin 4)) := {H | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree}
  let Q : Set (SimpleGraph (Fin 4)) := {H | H.IsVertexConnected 1}
  have hcard : Fintype.card C4.edgeSet = 4 := card_edgeSet_cycleFour
  let e01 : C4.edgeSet := ⟨s(0, 1), by decide⟩; let e23 : C4.edgeSet := ⟨s(2, 3), by decide⟩
  let e12 : C4.edgeSet := ⟨s(1, 2), by decide⟩; let e30 : C4.edgeSet := ⟨s(3, 0), by decide⟩
  have h1_inj : Function.Injective ![e01, e23, e12, e30] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [e01, e23, e12, e30]
  have h2_inj : Function.Injective ![e01, e12, e23, e30] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [e01, e12, e23, e30]
  let π₁ := cycleFourOrder e01 e23 e12 e30 h1_inj
  let π₂ := cycleFourOrder e01 e12 e23 e30 h2_inj
  have hπ₁_P2 : processGraph C4 π₁ 2 ∈ P := by
    intro _; refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v ↦ Finset.card_pos.mpr ?_
    have hex : ∃ w, (processGraph C4 π₁ 2).Adj v w := by
      fin_cases v
      · exact ⟨1, cycleFour_processGraph_adj _ _ _ _ h1_inj (by decide) 0 (by decide) rfl⟩
      · exact ⟨0, cycleFour_processGraph_adj _ _ _ _ h1_inj (by decide) 0 (by decide) Sym2.eq_swap⟩
      · exact ⟨3, cycleFour_processGraph_adj _ _ _ _ h1_inj (by decide) 1 (by decide) rfl⟩
      · exact ⟨2, cycleFour_processGraph_adj _ _ _ _ h1_inj (by decide) 1 (by decide) Sym2.eq_swap⟩
    obtain ⟨w, hw⟩ := hex; exact ⟨w, (mem_neighborFinset _ _ _).mpr hw⟩
  have hπ₁_nP1 : ∀ j ≤ 1, processGraph C4 π₁ j ∉ P := fun j hj hmem ↦ by
    obtain ⟨w, hw⟩ :=
      Finset.card_pos.mp (hmem.trans ((processGraph C4 π₁ j).minDegree_le_degree 2))
    have hhw := (mem_neighborFinset _ _ _).mp hw
    have hadj := (processGraph_adj π₁ j 2 w).mp hhw |>.1
    fin_cases w <;> dsimp only at hhw hadj
    · exact absurd hadj (by decide)
    · exact cycleFour_not_adj _ _ _ _ h1_inj 2 (by omega) Sym2.eq_swap hhw
    · exact absurd hadj (by decide)
    · exact cycleFour_not_adj _ _ _ _ h1_inj 1 (by omega) rfl hhw
  have hπ₁_nQ2 : processGraph C4 π₁ 2 ∉ Q := by
    intro hQ; obtain ⟨p⟩ := (isVertexConnected_one.mp hQ).1.preconnected 0 2
    have hcl : ∀ x y : Fin 4, (processGraph C4 π₁ 2).Adj x y →
        (x = 0 ∨ x = 1) → y = 0 ∨ y = 1 := fun x y hxy hx ↦ by
      have hadj := (processGraph_adj π₁ 2 x y).mp hxy |>.1
      rcases hx with rfl | rfl <;> fin_cases y <;> dsimp only at hxy hadj
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hadj (by decide)
      · exact False.elim (cycleFour_not_adj _ _ _ _ h1_inj 3 (by decide) Sym2.eq_swap hxy)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (cycleFour_not_adj _ _ _ _ h1_inj 2 (by decide) rfl hxy)
      · exact absurd hadj (by decide)
    have hwalk : ∀ {a b : Fin 4} (q : (processGraph C4 π₁ 2).Walk a b),
        (a = 0 ∨ a = 1) → b = 0 ∨ b = 1 := fun q ha ↦ by
      induction q with | nil => exact ha | cons hxy _ ih => exact ih (hcl _ _ hxy ha)
    rcases hwalk p (Or.inl rfl) with h | h <;> exact absurd h (by decide)
  have hπ₁_Q3 : processGraph C4 π₁ 3 ∈ Q := cycleFour_path_isVertexConnected
    (cycleFour_processGraph_adj _ _ _ _ h1_inj (by decide) 0 (by decide) rfl)
    (cycleFour_processGraph_adj _ _ _ _ h1_inj (by decide) 2 (by decide) rfl)
    (cycleFour_processGraph_adj _ _ _ _ h1_inj (by decide) 1 (by decide) rfl)
  have hτ₁_P : hittingTime C4 P π₁ = 2 := le_antisymm (hittingTime_le_of_mem hπ₁_P2)
    (Nat.succ_le_of_lt (lt_hittingTime_of_forall_notMem (by rw [hcard]; decide) hπ₁_nP1))
  have hQ_up : IsUpperSet Q := fun _ _ hle h ↦ h.mono hle
  have hτ₁_Q : hittingTime C4 Q π₁ = 3 := le_antisymm (hittingTime_le_of_mem hπ₁_Q3)
    (Nat.succ_le_of_lt (lt_hittingTime_of_notMem hQ_up
      (isVertexConnected_one.mpr ⟨connected_cycleGraph_add_one, inferInstance⟩) hπ₁_nQ2))
  have hπ₂_nP2 : ∀ j ≤ 2, processGraph C4 π₂ j ∉ P := fun j hj hmem ↦ by
    obtain ⟨w, hw⟩ :=
      Finset.card_pos.mp (hmem.trans ((processGraph C4 π₂ j).minDegree_le_degree 3))
    have hhw := (mem_neighborFinset _ _ _).mp hw
    have hadj := (processGraph_adj π₂ j 3 w).mp hhw |>.1
    fin_cases w <;> dsimp only at hhw hadj
    · exact cycleFour_not_adj _ _ _ _ h2_inj 3 (by omega) rfl hhw
    · exact absurd hadj (by decide)
    · exact cycleFour_not_adj _ _ _ _ h2_inj 2 (by omega) Sym2.eq_swap hhw
    · exact absurd hadj (by decide)
  have hπ₂_Q3 : processGraph C4 π₂ 3 ∈ Q := cycleFour_path_isVertexConnected
    (cycleFour_processGraph_adj _ _ _ _ h2_inj (by decide) 0 (by decide) rfl)
    (cycleFour_processGraph_adj _ _ _ _ h2_inj (by decide) 1 (by decide) rfl)
    (cycleFour_processGraph_adj _ _ _ _ h2_inj (by decide) 2 (by decide) rfl)
  have hτ₂_P_ge : 3 ≤ hittingTime C4 P π₂ :=
    Nat.succ_le_of_lt (lt_hittingTime_of_forall_notMem (by rw [hcard]; decide) hπ₂_nP2)
  have hτ₂_Q : hittingTime C4 Q π₂ = 3 := le_antisymm (hittingTime_le_of_mem hπ₂_Q3)
    (hτ₂_P_ge.trans (hittingTime_minDegree_le_isVertexConnected 1 π₂))
  have hτ₂_P : hittingTime C4 P π₂ = 3 :=
    le_antisymm ((hittingTime_minDegree_le_isVertexConnected 1 π₂).trans_eq hτ₂_Q) hτ₂_P_ge
  refine ⟨⟨π₁, hτ₁_P, hτ₁_Q⟩, ⟨π₂, hτ₂_P, hτ₂_Q⟩, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (edgeOrderMeasure C4).real {π₁} := by
      rw [edgeOrderMeasure_real_singleton, hcard]; norm_num
    refine lt_of_lt_of_le hpos (measureReal_mono (Set.singleton_subset_iff.mpr ?_))
    change hittingTime C4 P π₁ < hittingTime C4 Q π₁; omega
  · have hpos : (0 : ℝ) < (edgeOrderMeasure C4).real {π₂} := by
      rw [edgeOrderMeasure_real_singleton, hcard]; norm_num
    refine lt_of_lt_of_le hpos (measureReal_mono (Set.singleton_subset_iff.mpr ?_))
    change hittingTime C4 P π₂ = hittingTime C4 Q π₂; omega

/-- Concrete `[Nontrivial]` witness on $C_4$ (`Fin 4`) for `bondMeasure_real_exists_matching_ge`
with $d = 2$, $F = E(C_4)$, $s = 4$, and $\delta_1 = 1$, showing joint consistency and strict
positivity $0 < 1 - e^{-1/12} \le \mathbb{P}_{C_4, 1/2}^{\mathrm{bond}}(\exists M,\, |M| \ge
1/12)$. -/
theorem exists_nontrivial_percolation_matching_witness_cycleFour :
    let C4 : SimpleGraph (Fin 4) := cycleGraph 4
    let δ₂ : ℝ := min (1 : ℝ) 1 / 24
    let q : unitInterval := Set.projIcc 0 1 zero_le_one ((1 : ℝ) / (2 : ℕ))
    (0 : ℝ) < 1 - Real.exp (-(δ₂ * 4 / (2 : ℕ))) ∧
    1 - Real.exp (-(δ₂ * 4 / (2 : ℕ))) ≤
      (C4.bondMeasure q).real
        {ω | ∃ M : (C4.bondOpenGraph ω).Subgraph, M.IsMatching ∧
          M.edgeSet ⊆ (C4.edgeFinset : Set (Sym2 (Fin 4))) ∧
          δ₂ * 4 / (2 : ℕ) ≤ (M.edgeSet.ncard : ℝ)} := by
  let C4 : SimpleGraph (Fin 4) := cycleGraph 4
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < (min (1 : ℝ) 1 / 24) * 4 / (2 : ℕ) := by norm_num
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)]
  · exact bondMeasure_real_exists_matching_ge C4 (d := 2) (by decide)
      (fun v ↦ (cycleGraph_degree_three_le (n := 1) (v := v)).le) Finset.Subset.rfl
      (by norm_num) (by rw [edgeFinset_card, card_edgeSet_cycleFour]; norm_num) (by norm_num)

end NonVacuityWitnesses

end ProbabilityTheory.RandomGraphProcess

