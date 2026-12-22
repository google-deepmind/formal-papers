module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Probability.Percolation.BernoulliProduct
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Event Dependency Digraphs, the Lovász Local Lemma, and Hypergraph Property B

This module develops event dependency digraphs, Spencer's asymmetric Lovász Local Lemma, the
Shearer–Spencer, Erdős–Lovász, and $4 p d \le 1$ symmetric Local Lemma criteria, and hypergraph
Property B (2-colorability) on `Hypergraph` and `TauCeti.UniformHypergraph`:

1. **Restricted out-neighborhoods and event dependency digraphs**: `Digraph.outNeighborFinsetIn`
   for distinct out-neighbors inside a finite index set,
   `ProbabilityTheory.IsEventDependencyDigraph` matching each event $A_i$ against
   $\sigma(\{A_j : j \ne i, (i, j) \notin E(D)\})$, finite-complement factorization, monotonicity,
   complete/edgeless laws, and coordinate-support construction via `TauCeti.Probability.blockSigma`.
2. **Asymmetric and symmetric Lovász Local Lemma**: Spencer's inductive bound
   $P(A_i \cap \bigcap_{j \in S} A_j^c) \le x_i P(\bigcap_{j \in S} A_j^c)$ and conditional form
   $P(A_i \mid \bigcap_{j \in S} A_j^c) \le x_i$, product avoidance lower bound
   $\prod_{i \in J} (1 - x_i) \le P(\bigcap_{i \in J} A_i^c)$, strict positivity and sample
   existence, and symmetric criteria under $p (d + 1) ((d + 1) / d)^d \le 1$,
   $e p (d + 1) \le 1$ (for all $d \in \mathbb{N}$), and $4 p d \le 1$.
3. **Hypergraph Property B**: `Hypergraph.HasPropertyB`, `Hypergraph.finsetInterDigraph`,
   `TauCeti.UniformHypergraph.hasPropertyB_toHypergraph_iff`, Erdős's global first-moment bound
   $\sum_{e \in E} 2^{1 - |e|} < 1$ (`|E| < 2 ^ (k - 1)` when $k$-uniform), Erdős–Lovász local
   intersection criteria $e (d + 1) \le 2^{k - 1}$ and $4 d \le 2^{k - 1}$, and `Fin 3` witnesses.

## Main declarations

- `Digraph.outNeighborFinsetIn`, `ProbabilityTheory.IsEventDependencyDigraph`,
  `ProbabilityTheory.IsEventDependencyDigraph.measure_inter_biInter_compl`,
  `ProbabilityTheory.IsEventDependencyDigraph.measureReal_inter_biInter_compl`,
  `ProbabilityTheory.isEventDependencyDigraph_of_blockSigma`: event dependency digraphs.
- `ProbabilityTheory.asymmetric_lovasz_local_lemma_inductive`,
  `ProbabilityTheory.asymmetric_lovasz_local_lemma_cond`,
  `ProbabilityTheory.asymmetric_lovasz_local_lemma_le`,
  `ProbabilityTheory.asymmetric_lovasz_local_lemma_pos`,
  `ProbabilityTheory.exists_forall_notMem_of_asymmetric_lovasz_local_lemma`: asymmetric Local Lemma.
- `ProbabilityTheory.symmetric_lovasz_local_lemma_poly_le`,
  `ProbabilityTheory.symmetric_lovasz_local_lemma_exp_le_of_one_le`,
  `ProbabilityTheory.symmetric_lovasz_local_lemma_exp_pos`,
  `ProbabilityTheory.exists_forall_notMem_of_symmetric_lovasz_local_lemma`,
  `ProbabilityTheory.symmetric_lovasz_local_lemma_four_mul_le`: symmetric Local Lemma.
- `Hypergraph.HasPropertyB`, `Hypergraph.finsetInterDigraph`,
  `TauCeti.UniformHypergraph.hasPropertyB_toHypergraph_iff`,
  `Hypergraph.hasPropertyB_of_sum_two_zpow_lt_one`,
  `TauCeti.UniformHypergraph.hasPropertyB_of_card_edges_lt`,
  `Hypergraph.hasPropertyB_of_local_intersection_le`,
  `TauCeti.UniformHypergraph.hasPropertyB_of_inter_degree_le`,
  `TauCeti.UniformHypergraph.hasPropertyB_of_four_mul_inter_degree_le`: Property B.

## References

* Lan Anh Pham, *On restricted colorings of $(d,s)$-edge colorable graphs*, arXiv:1904.07728
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Digraph
section OutNeighborFinsetIn
variable {ι : Type*}
/-- The finite set $\{j \in J \mid j \ne i \wedge D.\mathrm{Adj}\;i\;j\}$ of distinct out-neighbors
of $i$ within $J$. -/
noncomputable def outNeighborFinsetIn (D : Digraph ι) (J : Finset ι) (i : ι) : Finset ι :=
  @Finset.filter ι (fun j ↦ j ≠ i ∧ D.Adj i j) (Classical.decPred _) J

/-- Definitional unfolding of `Digraph.outNeighborFinsetIn`. -/
lemma outNeighborFinsetIn_def (D : Digraph ι) (J : Finset ι) (i : ι) :
    D.outNeighborFinsetIn J i =
      @Finset.filter ι (fun j ↦ j ≠ i ∧ D.Adj i j) (Classical.decPred _) J := rfl

/-- Membership characterization of `Digraph.outNeighborFinsetIn`. -/
@[simp, grind =]
theorem mem_outNeighborFinsetIn {D : Digraph ι} {J : Finset ι} {i j : ι} :
    j ∈ D.outNeighborFinsetIn J i ↔ j ∈ J ∧ j ≠ i ∧ D.Adj i j := by simp [outNeighborFinsetIn_def]

/-- Under decidable equality and adjacency, `outNeighborFinsetIn` equals
`{j ∈ J | j ≠ i ∧ D.Adj i j}`. -/
theorem outNeighborFinsetIn_eq_filter [DecidableEq ι] (D : Digraph ι) [DecidableRel D.Adj]
    (J : Finset ι) (i : ι) :
    D.outNeighborFinsetIn J i = {j ∈ J | j ≠ i ∧ D.Adj i j} := by ext j; simp

/-- Every element of `D.outNeighborFinsetIn J i` belongs to `J`. -/
theorem outNeighborFinsetIn_subset (D : Digraph ι) (J : Finset ι) (i : ι) :
    D.outNeighborFinsetIn J i ⊆ J := fun _ hj ↦ (mem_outNeighborFinsetIn.mp hj).1

/-- A vertex $i$ never belongs to its own restricted distinct out-neighborhood. -/
theorem notMem_outNeighborFinsetIn_self (D : Digraph ι) (J : Finset ι) (i : ι) :
    i ∉ D.outNeighborFinsetIn J i := fun h ↦ (mem_outNeighborFinsetIn.mp h).2.1 rfl

/-- The restricted out-neighborhood inside `∅` is empty. -/
@[simp] theorem outNeighborFinsetIn_empty (D : Digraph ι) (i : ι) :
    D.outNeighborFinsetIn ∅ i = ∅ := by ext j; simp

/-- The edgeless digraph `⊥` has empty restricted out-neighborhoods. -/
@[simp] theorem outNeighborFinsetIn_bot (J : Finset ι) (i : ι) :
    (⊥ : Digraph ι).outNeighborFinsetIn J i = ∅ := by ext j; simp

/-- `outNeighborFinsetIn` is monotone with respect to spanning subdigraph inclusion. -/
theorem outNeighborFinsetIn_mono_left {D₁ D₂ : Digraph ι} (h : D₁ ≤ D₂) (J : Finset ι) (i : ι) :
    D₁.outNeighborFinsetIn J i ⊆ D₂.outNeighborFinsetIn J i := by
  intro j hj; rw [mem_outNeighborFinsetIn] at hj ⊢; exact ⟨hj.1, hj.2.1, h hj.2.2⟩

/-- `outNeighborFinsetIn` is monotone with respect to the ambient finite index set $J$. -/
theorem outNeighborFinsetIn_mono_right (D : Digraph ι) {J₁ J₂ : Finset ι} (h : J₁ ⊆ J₂) (i : ι) :
    D.outNeighborFinsetIn J₁ i ⊆ D.outNeighborFinsetIn J₂ i := by
  intro j hj; rw [mem_outNeighborFinsetIn] at hj ⊢; exact ⟨h hj.1, hj.2.1, hj.2.2⟩

/-- Deleting self-loops does not change `outNeighborFinsetIn`. -/
@[simp] theorem outNeighborFinsetIn_loopless (D : Digraph ι) (J : Finset ι) (i : ι) :
    D.loopless.outNeighborFinsetIn J i = D.outNeighborFinsetIn J i := by
  ext j; simp only [mem_outNeighborFinsetIn, loopless_adj]
  exact ⟨fun ⟨hj, hne, hadj, _⟩ ↦ ⟨hj, hne, hadj⟩,
    fun ⟨hj, hne, hadj⟩ ↦ ⟨hj, hne, hadj, Ne.symm hne⟩⟩

end OutNeighborFinsetIn
end Digraph
namespace ProbabilityTheory
section EventDependencyDigraph
variable {Ω ι : Type*} [MeasurableSpace Ω]
/-- A digraph $D$ on $\iota$ is an **event dependency digraph** for an event family
$A : \iota \to \mathrm{Set}\;\Omega$ under $P$ if every $A_i$ is measurable and, for each
$i \in \iota$, $\sigma(\{A_i\})$ is independent under $P$ of
$\sigma(\{A_j \mid j \ne i \wedge \neg D.\mathrm{Adj}\;i\;j\})$. -/
def IsEventDependencyDigraph (D : Digraph ι) (A : ι → Set Ω) (P : Measure Ω) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧
    ∀ i, Indep (MeasurableSpace.generateFrom {A i})
      (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ ¬ D.Adj i j})) P

/-- Definitional unfolding of `ProbabilityTheory.IsEventDependencyDigraph`. -/
lemma isEventDependencyDigraph_def (D : Digraph ι) (A : ι → Set Ω) (P : Measure Ω) :
    IsEventDependencyDigraph D A P =
      ((∀ i, MeasurableSet (A i)) ∧
        ∀ i, Indep (MeasurableSpace.generateFrom {A i})
          (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ ¬ D.Adj i j})) P) := rfl

/-- Characterization of `ProbabilityTheory.IsEventDependencyDigraph` via measurability and
independence from non-out-neighbor events. -/
@[simp, grind =]
theorem isEventDependencyDigraph_iff {D : Digraph ι} {A : ι → Set Ω} {P : Measure Ω} :
    IsEventDependencyDigraph D A P ↔
      (∀ i, MeasurableSet (A i)) ∧
        ∀ i, Indep (MeasurableSpace.generateFrom {A i})
          (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ ¬ D.Adj i j})) P := .rfl

/-- Every event in a family admitting an event dependency digraph is measurable. -/
theorem IsEventDependencyDigraph.measurableSet {D : Digraph ι} {A : ι → Set Ω} {P : Measure Ω}
    (hD : IsEventDependencyDigraph D A P) (i : ι) : MeasurableSet (A i) := hD.1 i

/-- For each $i$, $\sigma(\{A_i\})$ is independent of
$\sigma(\{A_j : j \ne i, \neg D.\mathrm{Adj}\;i\;j\})$. -/
theorem IsEventDependencyDigraph.indep {D : Digraph ι} {A : ι → Set Ω} {P : Measure Ω}
    (hD : IsEventDependencyDigraph D A P) (i : ι) :
    Indep (MeasurableSpace.generateFrom {A i})
      (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ ¬ D.Adj i j})) P := hD.2 i

/-- Deleting or adding self-loops in $D$ does not affect `IsEventDependencyDigraph`. -/
theorem isEventDependencyDigraph_loopless_iff {D : Digraph ι} {A : ι → Set Ω}
    {P : Measure Ω} : IsEventDependencyDigraph D.loopless A P ↔ IsEventDependencyDigraph D A P := by
  have heq : ∀ i : ι, {j : ι | j ≠ i ∧ ¬ D.loopless.Adj i j} = {j : ι | j ≠ i ∧ ¬ D.Adj i j} := by
    intro i; ext j; simp only [Set.mem_ofPred_eq, Digraph.loopless_adj, not_and]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun hadj ↦ h hadj (Ne.symm hne)⟩,
      fun ⟨hne, hnadj⟩ ↦ ⟨hne, fun hadj _ ↦ hnadj hadj⟩⟩
  simp only [isEventDependencyDigraph_iff, heq]

/-- **Finite-complement factorization (`ℝ≥0∞`)**: $A_i$ factors out of any finite intersection of
complements $A_j^c$ over distinct non-out-neighbors $j$ of $i$. -/
theorem IsEventDependencyDigraph.measure_inter_biInter_compl {D : Digraph ι} {A : ι → Set Ω}
    {P : Measure Ω} (hD : IsEventDependencyDigraph D A P) (i : ι) (S : Finset ι)
    (hS : ∀ j ∈ S, j ≠ i ∧ ¬ D.Adj i j) :
    P (A i ∩ ⋂ j ∈ S, (A j)ᶜ) = P (A i) * P (⋂ j ∈ S, (A j)ᶜ) := by
  have hAi := MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (A i))
  have hcompl := MeasurableSet.biInter S.countable_toSet fun j hj ↦
    (MeasurableSpace.measurableSet_generateFrom
      (@Set.mem_image_of_mem _ _ A j {k | k ≠ i ∧ ¬ D.Adj i k} (hS j hj))).compl
  exact ((hD.indep i).indepSet_of_measurableSet hAi hcompl).measure_inter_eq_mul

/-- **Finite-complement factorization (`ℝ`)**: $P.\mathrm{real}$ factors $A_i$ out of
$\bigcap_{j \in S} A_j^c$ whenever $S$ contains only distinct non-out-neighbors of $i$. -/
theorem IsEventDependencyDigraph.measureReal_inter_biInter_compl {D : Digraph ι} {A : ι → Set Ω}
    {P : Measure Ω} (hD : IsEventDependencyDigraph D A P)
    (i : ι) (S : Finset ι) (hS : ∀ j ∈ S, j ≠ i ∧ ¬ D.Adj i j) :
    P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) = P.real (A i) * P.real (⋂ j ∈ S, (A j)ᶜ) := by
  rw [measureReal_def, hD.measure_inter_biInter_compl i S hS, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]

/-- Adding arcs preserves event dependency digraphs (`D₁ ≤ D₂`). -/
theorem IsEventDependencyDigraph.mono {D₁ D₂ : Digraph ι} {A : ι → Set Ω} {P : Measure Ω}
    (hle : D₁ ≤ D₂) (hD : IsEventDependencyDigraph D₁ A P) : IsEventDependencyDigraph D₂ A P :=
  ⟨hD.measurableSet, fun i ↦ indep_of_indep_of_le_right (hD.indep i) <|
    MeasurableSpace.generateFrom_mono (Set.image_mono fun _ hj ↦ ⟨hj.1, fun h₂ ↦ hj.2 (hle h₂)⟩)⟩

/-- If $j \ne i$ and $(i, j)$ is not an arc of $D$, then $A_i$ and $A_j$ are independent events. -/
theorem IsEventDependencyDigraph.indepSet_of_not_adj {D : Digraph ι} {A : ι → Set Ω}
    {P : Measure Ω} (hD : IsEventDependencyDigraph D A P) {i j : ι}
    (hne : j ≠ i) (hnadj : ¬ D.Adj i j) : IndepSet (A i) (A j) P :=
  (IndepSet_iff_Indep _ _ _).mpr <| indep_of_indep_of_le_right (hD.indep i) <|
    MeasurableSpace.generateFrom_mono (Set.singleton_subset_iff.mpr ⟨j, ⟨hne, hnadj⟩, rfl⟩)

/-- Pulling back an event family along an injection pulls back its dependency digraph. -/
theorem IsEventDependencyDigraph.comap {κ : Type*} {D : Digraph ι} {A : ι → Set Ω}
    {P : Measure Ω} (hD : IsEventDependencyDigraph D A P) {f : κ → ι}
    (hf : Function.Injective f) :
    IsEventDependencyDigraph ⟨fun a b ↦ D.Adj (f a) (f b)⟩ (fun a ↦ A (f a)) P :=
  ⟨fun a ↦ hD.measurableSet (f a), fun a ↦ indep_of_indep_of_le_right (hD.indep (f a)) <|
    MeasurableSpace.generateFrom_mono (by
      rintro _ ⟨b, ⟨hne, hn⟩, rfl⟩; exact ⟨f b, ⟨hf.ne hne, hn⟩, rfl⟩)⟩

/-- On a probability space, `⊤ : Digraph ι` is an event dependency digraph for any measurable
family of events. -/
theorem isEventDependencyDigraph_top {A : ι → Set Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (hA : ∀ i, MeasurableSet (A i)) : IsEventDependencyDigraph (⊤ : Digraph ι) A P := by
  refine ⟨hA, fun i ↦ ?_⟩
  rw [show {j : ι | j ≠ i ∧ ¬ (⊤ : Digraph ι).Adj i j} = ∅ by ext; simp,
    Set.image_empty, MeasurableSpace.generateFrom_empty]
  exact indep_bot_right _

/-- On a probability space, `(⊤ : SimpleGraph ι).toDigraph` is an event dependency digraph for any
measurable family of events. -/
theorem isEventDependencyDigraph_toDigraph_top {A : ι → Set Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (hA : ∀ i, MeasurableSet (A i)) :
    IsEventDependencyDigraph (⊤ : SimpleGraph ι).toDigraph A P := by
  rw [SimpleGraph.toDigraph_top_eq_loopless_top, isEventDependencyDigraph_loopless_iff]
  exact isEventDependencyDigraph_top P hA

/-- Any mutually independent family of measurable events admits `⊥ : Digraph ι` as an event
dependency digraph. -/
theorem isEventDependencyDigraph_bot_of_iIndepSet {A : ι → Set Ω} {P : Measure Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P) :
    IsEventDependencyDigraph (⊥ : Digraph ι) A P := by
  refine ⟨hA, fun i ↦ ?_⟩
  have h := hind.indep_generateFrom_of_disjoint hA ({i} : Set ι)
    {j : ι | j ≠ i ∧ ¬ (⊥ : Digraph ι).Adj i j} (by rw [Set.disjoint_singleton_left]; simp)
  rwa [show {t | ∃ n ∈ ({i} : Set ι), A n = t} = {A i} by ext; simp [eq_comm]] at h

/-- **Coordinate-support construction**: if $\Xi = (\Xi_v)_{v \in V}$ is a mutually independent
family of measurable random variables, each $A_i$ is measurable with respect to
`TauCeti.Probability.blockSigma Ξ (S i)`, and every pair $j \ne i$ with overlapping supports
$S_i \cap S_j \ne \emptyset$ has an arc $(i, j)$ in $D$, then $D$ is an event dependency digraph
for $A$ under $P$. -/
theorem isEventDependencyDigraph_of_blockSigma {V : Type*} {β : V → Type*}
    [∀ v, MeasurableSpace (β v)] {Ξ : ∀ v, Ω → β v} {P : Measure Ω}
    (hΞ_meas : ∀ v, Measurable (Ξ v)) (hΞ_indep : iIndepFun Ξ P)
    (S : ι → Set V) {A : ι → Set Ω}
    (hA_supp : ∀ i, MeasurableSet[TauCeti.Probability.blockSigma Ξ (S i)] (A i))
    {D : Digraph ι} (hD : ∀ i j, j ≠ i → ¬ Disjoint (S i) (S j) → D.Adj i j) :
    IsEventDependencyDigraph D A P := by
  refine ⟨fun i ↦ TauCeti.Probability.blockSigma_le (S i) (fun v _ ↦ hΞ_meas v) (A i) (hA_supp i),
    fun i ↦ ?_⟩
  have hdisj : Disjoint (S i) (⋃ j ∈ {j : ι | j ≠ i ∧ ¬ D.Adj i j}, S j) :=
    Set.disjoint_iUnion₂_right.mpr fun j hj ↦ by_contra fun hnd ↦ hj.2 (hD i j hj.1 hnd)
  refine indep_of_indep_of_le
    (TauCeti.Probability.indep_blockSigma_of_disjoint hΞ_indep hΞ_meas hdisj)
    (MeasurableSpace.generateFrom_singleton_le (hA_supp i)) ?_
  rw [MeasurableSpace.generateFrom_le_iff]
  rintro _ ⟨j, hj, rfl⟩
  exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hj) (A j) (hA_supp j)
end EventDependencyDigraph

private lemma nonempty_iInter_compl_of_measureReal_pos {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : ι → Set Ω} {J : Finset ι} (hpos : 0 < P.real (⋂ i ∈ J, (A i)ᶜ)) :
    ∃ ω : Ω, ∀ i ∈ J, ω ∉ A i := by
  have hne : (⋂ i ∈ J, (A i)ᶜ).Nonempty := by
    by_contra hempty
    exact lt_irrefl 0 ((Set.not_nonempty_iff_eq_empty.mp hempty ▸ hpos : 0 < P.real ∅).trans_eq
      measureReal_empty)
  exact let ⟨ω, hω⟩ := hne; ⟨ω, fun i hi ↦ Set.mem_iInter₂.mp hω i hi⟩
section AsymmetricLLL
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma measureReal_biInter_compl_insert_eq [DecidableEq ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (a : ι) (S : Finset ι) :
    P.real (⋂ j ∈ insert a S, (A j)ᶜ) =
      P.real (⋂ j ∈ S, (A j)ᶜ) - P.real (A a ∩ ⋂ j ∈ S, (A j)ᶜ) := by
  let E : Set Ω := ⋂ j ∈ S, (A j)ᶜ
  have hE : MeasurableSet E := MeasurableSet.biInter S.countable_toSet fun j _ ↦ (hA j).compl
  have h1 : (⋂ j ∈ insert a S, (A j)ᶜ) = E \ (A a ∩ E) := by
    ext ω; simp only [E, Set.mem_iInter, Finset.mem_insert, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_inter_iff]; grind
  rw [h1, measureReal_sdiff Set.inter_subset_right ((hA a).inter hE)]

private lemma measureReal_biInter_compl_ge_prod [DecidableEq ι] {A : ι → Set Ω} {x : ι → ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (S₂ : Finset ι) :
    ∀ S₁ : Finset ι,
      (∀ b ∈ S₁, 0 ≤ x b ∧ x b ≤ 1 ∧
        ∀ T ⊆ S₁, b ∉ T →
          P.real (A b ∩ ⋂ j ∈ T ∪ S₂, (A j)ᶜ) ≤ x b * P.real (⋂ j ∈ T ∪ S₂, (A j)ᶜ)) →
      (∏ j ∈ S₁, (1 - x j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) ≤ P.real (⋂ j ∈ S₁ ∪ S₂, (A j)ᶜ) := by
  intro S₁; induction S₁ using Finset.induction with
  | empty => simp
  | insert b T hb ih =>
    intro hStep
    obtain ⟨_, hxb1, hb_bound⟩ := hStep b (Finset.mem_insert_self b T)
    have hT_step : ∀ c ∈ T, 0 ≤ x c ∧ x c ≤ 1 ∧
        ∀ U ⊆ T, c ∉ U →
          P.real (A c ∩ ⋂ j ∈ U ∪ S₂, (A j)ᶜ) ≤ x c * P.real (⋂ j ∈ U ∪ S₂, (A j)ᶜ) :=
      fun c hc ↦
        ⟨(hStep c (Finset.mem_insert_of_mem hc)).1, (hStep c (Finset.mem_insert_of_mem hc)).2.1,
         fun U hU hcU ↦ (hStep c (Finset.mem_insert_of_mem hc)).2.2 U
           (hU.trans (Finset.subset_insert b T)) hcU⟩
    rw [Finset.insert_union b T S₂, measureReal_biInter_compl_insert_eq hA b (T ∪ S₂),
      Finset.prod_insert hb]
    have h_b_le := hb_bound T (Finset.subset_insert b T) hb
    have h2 := mul_le_mul_of_nonneg_left (ih hT_step) (sub_nonneg.mpr hxb1)
    linarith

/-- **Spencer's inductive bound for the asymmetric Lovász Local Lemma**: if $D$ is an event
dependency digraph for $(A_i)$ under $P$, $x_i \in [0, 1)$ for all $i \in J$, and
$P(A_i) \le x_i \prod_{j \in N_D^+(i) \cap (J \setminus \{i\})} (1 - x_j)$ for all $i \in J$, then
for every $S \subseteq J$ and $i \in J \setminus S$,
$P(A_i \cap \bigcap_{j \in S} A_j^c) \le x_i P(\bigcap_{j \in S} A_j^c)$. -/
theorem asymmetric_lovasz_local_lemma_inductive {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {S : Finset ι} (hSJ : S ⊆ J) {i : ι} (hiJ : i ∈ J) (hiS : i ∉ S) :
    P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ x i * P.real (⋂ j ∈ S, (A j)ᶜ) := by
  classical
  have hmain : ∀ n : ℕ, ∀ S ⊆ J, S.card = n → ∀ i ∈ J, i ∉ S →
      P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ x i * P.real (⋂ j ∈ S, (A j)ᶜ) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hSJ hcard i hiJ hiS
      let S₁ : Finset ι := {j ∈ S | D.Adj i j}
      let S₂ : Finset ι := {j ∈ S | ¬ D.Adj i j}
      have hS_union : S = S₁ ∪ S₂ := by
        ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hj ↦ by
            by_cases hadj : D.Adj i j <;> [exact .inl ⟨hj, hadj⟩; exact .inr ⟨hj, hadj⟩],
          fun h ↦ h.elim And.left And.left⟩
      have hS₂_nonadj : ∀ j ∈ S₂, j ≠ i ∧ ¬ D.Adj i j := fun j hj ↦
        ⟨fun h_eq ↦ hiS (h_eq ▸ (Finset.mem_filter.mp hj).1), (Finset.mem_filter.mp hj).2⟩
      have h_upper : P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ S₂, (A j)ᶜ) := by
        rw [← hD.measureReal_inter_biInter_compl i S₂ hS₂_nonadj, hS_union]
        exact measureReal_mono (Set.inter_subset_inter_right _
          (Set.biInter_subset_biInter_left Finset.subset_union_right))
      have hStep : ∀ b ∈ S₁, 0 ≤ x b ∧ x b ≤ 1 ∧
          ∀ T ⊆ S₁, b ∉ T →
            P.real (A b ∩ ⋂ j ∈ T ∪ S₂, (A j)ᶜ) ≤ x b * P.real (⋂ j ∈ T ∪ S₂, (A j)ᶜ) := by
        intro b hb
        have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
        have hbJ : b ∈ J := hSJ hbS
        refine ⟨(hx b hbJ).1, (hx b hbJ).2.le, fun T hT hbT ↦ ?_⟩
        have hTS₂_sub_S : T ∪ S₂ ⊆ S :=
          Finset.union_subset (hT.trans (Finset.filter_subset _ S)) (Finset.filter_subset _ S)
        have hb_not_TS₂ : b ∉ T ∪ S₂ := Finset.notMem_union.mpr
          ⟨hbT, fun hb2 ↦ (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hb).2⟩
        have h_lt : (T ∪ S₂).card < n := hcard ▸ Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset hTS₂_sub_S).mpr ⟨b, hbS, hb_not_TS₂⟩)
        exact ih (T ∪ S₂).card h_lt (T ∪ S₂) (hTS₂_sub_S.trans hSJ) rfl b hbJ hb_not_TS₂
      have h_lower := hS_union ▸ measureReal_biInter_compl_ge_prod hD.measurableSet S₂ S₁ hStep
      have hS₁_sub_out : S₁ ⊆ D.outNeighborFinsetIn J i := fun j hj ↦ by
        rw [Digraph.mem_outNeighborFinsetIn]
        exact ⟨hSJ (Finset.mem_filter.mp hj).1,
          fun h_eq ↦ hiS (h_eq ▸ (Finset.mem_filter.mp hj).1), (Finset.mem_filter.mp hj).2⟩
      have h_prod_le : ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) :=
        Finset.prod_le_prod_of_subset_of_le_one₀ hS₁_sub_out
          (fun j hj ↦ sub_nonneg.mpr (hx j (Digraph.mem_outNeighborFinsetIn.mp hj).1).2.le)
          (fun j hj _ ↦ sub_le_self 1 (hx j (Digraph.mem_outNeighborFinsetIn.mp hj).1).1)
      calc
        P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ S₂, (A j)ᶜ) := h_upper
        _ ≤ (x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
          mul_le_mul_of_nonneg_right (hA i hiJ) measureReal_nonneg
        _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_prod_le (hx i hiJ).1) measureReal_nonneg
        _ = x i * ((∏ j ∈ S₁, (1 - x j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ)) := by ring
        _ ≤ x i * P.real (⋂ j ∈ S, (A j)ᶜ) := mul_le_mul_of_nonneg_left h_lower (hx i hiJ).1
  exact hmain S.card S hSJ rfl i hiJ hiS

/-- **Conditional-probability form of Spencer's bound**: under the asymmetric Local Lemma
hypotheses, $(P[\cdot \mid \bigcap_{j \in S} A_j^c]).\mathrm{real}\;(A_i) \le x_i$ whenever
$0 < P.\mathrm{real}(\bigcap_{j \in S} A_j^c)$. -/
theorem asymmetric_lovasz_local_lemma_cond {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {S : Finset ι} (hSJ : S ⊆ J) {i : ι} (hiJ : i ∈ J) (hiS : i ∉ S)
    (hpos : 0 < P.real (⋂ j ∈ S, (A j)ᶜ)) :
    (P[|⋂ j ∈ S, (A j)ᶜ]).real (A i) ≤ x i := by
  have hmeas : MeasurableSet (⋂ j ∈ S, (A j)ᶜ) :=
    MeasurableSet.biInter S.countable_toSet fun j _ ↦ (hD.measurableSet j).compl
  rw [measureReal_def, cond_apply hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Set.inter_comm, ← measureReal_def, ← measureReal_def, inv_mul_le_iff₀ hpos, mul_comm]
  exact asymmetric_lovasz_local_lemma_inductive hD hx hA hSJ hiJ hiS

/-- **Asymmetric Lovász Local Lemma (quantitative lower bound)**: if $D$ is an event dependency
digraph for $(A_i)$ under $P$, $x_i \in [0, 1)$ for all $i \in J$, and
$P(A_i) \le x_i \prod_{j \in N_D^+(i) \cap (J \setminus \{i\})} (1 - x_j)$ for all $i \in J$, then
$\prod_{i \in J} (1 - x_i) \le P(\bigcap_{i \in J} A_i^c)$. -/
theorem asymmetric_lovasz_local_lemma_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j)) :
    ∏ i ∈ J, (1 - x i) ≤ P.real (⋂ i ∈ J, (A i)ᶜ) := by
  classical
  have hsub : ∀ S : Finset ι, S ⊆ J → ∏ i ∈ S, (1 - x i) ≤ P.real (⋂ i ∈ S, (A i)ᶜ) := by
    intro S; induction S using Finset.induction with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro haT
      have haJ : a ∈ J := haT (Finset.mem_insert_self a T)
      have hTJ : T ⊆ J := (Finset.subset_insert a T).trans haT
      have h_ind := asymmetric_lovasz_local_lemma_inductive hD hx hA hTJ haJ ha
      rw [Finset.prod_insert ha, measureReal_biInter_compl_insert_eq hD.measurableSet a T]
      have h1 := mul_le_mul_of_nonneg_left (ih hTJ) (sub_nonneg.mpr (hx a haJ).2.le)
      linarith
  exact hsub J Finset.Subset.rfl

/-- **Asymmetric Lovász Local Lemma (strict positivity)**: under the asymmetric Local Lemma
hypotheses, $0 < P(\bigcap_{i \in J} A_i^c)$. -/
theorem asymmetric_lovasz_local_lemma_pos {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j)) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) :=
  (Finset.prod_pos fun i hi ↦ sub_pos.mpr (hx i hi).2).trans_le
    (asymmetric_lovasz_local_lemma_le hD hx hA)

/-- **Asymmetric Lovász Local Lemma (sample existence)**: under the asymmetric Local Lemma
hypotheses, there exists $\omega \in \Omega$ avoiding $A_i$ for all $i \in J$. -/
theorem exists_forall_notMem_of_asymmetric_lovasz_local_lemma {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j)) :
    ∃ ω : Ω, ∀ i ∈ J, ω ∉ A i :=
  nonempty_iInter_compl_of_measureReal_pos (asymmetric_lovasz_local_lemma_pos hD hx hA)
end AsymmetricLLL
section SymmetricLLL
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma symmetric_lll_const_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p c : ℝ} {d : ℕ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d) (hpc : p ≤ c * (1 - c) ^ d) :
    (1 - c) ^ J.card ≤ P.real (⋂ i ∈ J, (A i)ᶜ) := by
  simpa [Finset.prod_const] using asymmetric_lovasz_local_lemma_le hD (J := J)
    (x := fun _ ↦ c) (fun _ _ ↦ ⟨hc0, hc1⟩) fun i hi ↦ by
      rw [Finset.prod_const]
      exact (hp i hi).trans (hpc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (sub_pos.mpr hc1).le (sub_le_self 1 hc0) (hdeg i hi)) hc0))

/-- **Shearer–Spencer sharp polynomial symmetric Lovász Local Lemma**: if $d \ge 1$, every $i \in J$
has $P(A_i) \le p$ and at most $d$ distinct out-neighbors in $J$, and
$p (d + 1) ((d + 1) / d)^d \le 1$, then $(1 - 1 / (d + 1))^{|J|} \le P(\bigcap_{i \in J} A_i^c)$. -/
theorem symmetric_lovasz_local_lemma_poly_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : p * (d + 1 : ℝ) * ((d + 1 : ℝ) / d) ^ d ≤ 1) :
    (1 - 1 / (d + 1 : ℝ)) ^ J.card ≤ P.real (⋂ i ∈ J, (A i)ᶜ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hmul : (((d : ℝ) + 1) / d) ^ d * ((d : ℝ) / ((d : ℝ) + 1)) ^ d = 1 := by
    rw [← mul_pow, show ((d : ℝ) + 1) / d * ((d : ℝ) / ((d : ℝ) + 1)) = 1 by field_simp, one_pow]
  refine symmetric_lll_const_le hD (by positivity) ((div_lt_one hd1_pos).mpr (by linarith))
    hp hdeg ?_
  rw [show 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) by field_simp; ring,
    ← mul_le_mul_iff_left₀ (show 0 < ((d : ℝ) + 1) * (((d : ℝ) + 1) / d) ^ d by positivity)]
  calc
    p * (((d : ℝ) + 1) * (((d : ℝ) + 1) / d) ^ d) ≤ 1 := by linarith
    _ = (1 / ((d : ℝ) + 1) * ((d : ℝ) + 1)) *
        ((((d : ℝ) + 1) / d) ^ d * ((d : ℝ) / ((d : ℝ) + 1)) ^ d) := by
      rw [one_div_mul_cancel hd1_pos.ne', hmul, mul_one]
    _ = (1 / ((d : ℝ) + 1)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ d *
        (((d : ℝ) + 1) * (((d : ℝ) + 1) / d) ^ d) := by ring

/-- Strict positivity under the Shearer–Spencer polynomial Local Lemma criterion ($d \ge 1$). -/
theorem symmetric_lovasz_local_lemma_poly_pos {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : p * (d + 1 : ℝ) * ((d + 1 : ℝ) / d) ^ d ≤ 1) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) := by
  have hx : 1 / ((d : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.succ_lt_succ (Nat.pos_of_ne_zero (by omega))
  exact (pow_pos (sub_pos.mpr hx) J.card).trans_le
    (symmetric_lovasz_local_lemma_poly_le hD hd hp hdeg hcrit)

/-- **Erdős–Lovász exponential symmetric Local Lemma (lower bound for $d \ge 1$)**: if $d \ge 1$,
every $i \in J$ has $P(A_i) \le p$ and out-degree at most $d$ in $J$, and $e p (d + 1) \le 1$, then
$(1 - 1 / (d + 1))^{|J|} \le P(\bigcap_{i \in J} A_i^c)$. -/
theorem symmetric_lovasz_local_lemma_exp_le_of_one_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : Real.exp 1 * p * (d + 1 : ℝ) ≤ 1) :
    (1 - 1 / (d + 1 : ℝ)) ^ J.card ≤ P.real (⋂ i ∈ J, (A i)ᶜ) := by
  refine symmetric_lovasz_local_lemma_poly_le hD hd hp hdeg ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rcases le_or_gt p 0 with hp0 | hp_pos
  · linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hp0 (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity))
      (show (0 : ℝ) ≤ (((d : ℝ) + 1) / d) ^ d by positivity)]
  · have hpow_le_exp : (((d : ℝ) + 1) / d) ^ d ≤ Real.exp 1 := by
      rw [show ((d : ℝ) + 1) / d = 1 + (d : ℝ)⁻¹ by field_simp]; exact Real.one_add_inv_pow_le_exp
    calc
      p * ((d : ℝ) + 1) * (((d : ℝ) + 1) / d) ^ d ≤ p * ((d : ℝ) + 1) * Real.exp 1 := by gcongr
      _ = Real.exp 1 * p * ((d : ℝ) + 1) := by ring
      _ ≤ 1 := hcrit

/-- **Erdős–Lovász symmetric Local Lemma (unconditional positivity for all $d \in \mathbb{N}$)**:
if every $i \in J$ has $P(A_i) \le p$ and at most $d$ distinct out-neighbors in $J$, and
$e p (d + 1) \le 1$, then $0 < P(\bigcap_{i \in J} A_i^c)$ (including $d = 0$). -/
theorem symmetric_lovasz_local_lemma_exp_pos {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : Real.exp 1 * p * (d + 1 : ℝ) ≤ 1) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hp_le_half : p ≤ 1 / 2 := by
      rcases le_or_gt p 0 with hp0 | hp_pos
      · linarith
      · simp only [Nat.cast_zero, zero_add, mul_one] at hcrit
        linarith [mul_le_mul_of_nonneg_right he hp_pos.le]
    exact (pow_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2) J.card).trans_le
      (symmetric_lll_const_le hD (by norm_num) (by norm_num) hp hdeg (by simpa using hp_le_half))
  · have hx_lt_one : 1 / ((d : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.succ_lt_succ hd
    exact (pow_pos (sub_pos.mpr hx_lt_one) J.card).trans_le
      (symmetric_lovasz_local_lemma_exp_le_of_one_le hD hd hp hdeg hcrit)

/-- **Erdős–Lovász symmetric Local Lemma (sample existence for all $d \in \mathbb{N}$)**:
under $e p (d + 1) \le 1$, there exists $\omega \in \Omega$ avoiding $A_i$ for all $i \in J$. -/
theorem exists_forall_notMem_of_symmetric_lovasz_local_lemma {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : Real.exp 1 * p * (d + 1 : ℝ) ≤ 1) :
    ∃ ω : Ω, ∀ i ∈ J, ω ∉ A i :=
  nonempty_iInter_compl_of_measureReal_pos (symmetric_lovasz_local_lemma_exp_pos hD hp hdeg hcrit)

/-- **Classical $4 p d \le 1$ symmetric Lovász Local Lemma (lower bound)**: if $d \ge 1$, every
$i \in J$ has $P(A_i) \le p$ and out-degree at most $d$ in $J$, and $4 p d \le 1$, then
$(1 - 1 / (2 d))^{|J|} \le P(\bigcap_{i \in J} A_i^c)$. -/
theorem symmetric_lovasz_local_lemma_four_mul_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : 4 * p * (d : ℝ) ≤ 1) :
    (1 - 1 / (2 * (d : ℝ))) ^ J.card ≤ P.real (⋂ i ∈ J, (A i)ᶜ) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hx_le_half : 1 / (2 * (d : ℝ)) ≤ 1 / 2 :=
    (one_div_le_one_div (by linarith) two_pos).mpr (by linarith)
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (d : ℝ))) ^ d := by
    have h := one_add_mul_le_pow (a := -(1 / (2 * (d : ℝ)))) (by linarith) d
    rwa [show (1 : ℝ) + (d : ℝ) * -(1 / (2 * (d : ℝ))) = 1 / 2 by field_simp; ring,
      ← sub_eq_add_neg] at h
  refine symmetric_lll_const_le hD (by positivity) (by linarith) hp hdeg ?_
  calc
    p ≤ 1 / (4 * (d : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ = (1 / (2 * (d : ℝ))) * (1 / 2) := by ring
    _ ≤ (1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) ^ d :=
      mul_le_mul_of_nonneg_left hbern (by positivity)

/-- Strict positivity under the classical $4 p d \le 1$ Local Lemma criterion ($d \ge 1$). -/
theorem symmetric_lovasz_local_lemma_four_mul_pos {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : 4 * p * (d : ℝ) ≤ 1) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hx : 1 / (2 * (d : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact (pow_pos (sub_pos.mpr hx) J.card).trans_le
    (symmetric_lovasz_local_lemma_four_mul_le hD hd hp hdeg hcrit)
end SymmetricLLL
section DependencyDigraphWitnesses

/-- Nontrivial witness on `Fin 3 → Bool` under `bernoulliHomMeasure (Fin 3) (1 / 2)`:
a proper non-complete digraph $D \ne \top$ is an event dependency digraph for a three-event family
whose overlapping cylinder events refute `IsEventDependencyDigraph ⊥`. -/
theorem exists_fin_three_isEventDependencyDigraph_and_not_bot :
    ∃ (D : Digraph (Fin 3)) (A : Fin 3 → Set (Fin 3 → Bool)),
      D ≠ ⊤ ∧
      IsEventDependencyDigraph D A
        (bernoulliHomMeasure (Fin 3) ⟨1 / 2, by norm_num, by norm_num⟩) ∧
      ¬ IsEventDependencyDigraph (⊥ : Digraph (Fin 3)) A
        (bernoulliHomMeasure (Fin 3) ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure (Fin 3 → Bool) := bernoulliHomMeasure (Fin 3) half
  let Ξ : Fin 3 → (Fin 3 → Bool) → Bool := fun v ω ↦ ω v
  let A : Fin 3 → Set (Fin 3 → Bool) :=
    ![{ω | ω 0 = true}, {ω | ω 0 = true}, {ω | ω 2 = true}]
  let S : Fin 3 → Set (Fin 3) := ![{0}, {0}, {2}]
  let D : Digraph (Fin 3) := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)⟩
  refine ⟨D, A, ?_, ?_, ?_⟩
  · intro htop; have hadj : D.Adj 0 2 := by rw [htop]; trivial
    revert hadj; decide
  · refine isEventDependencyDigraph_of_blockSigma (Ξ := Ξ) (fun v ↦ measurable_pi_apply v)
      (by rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _) S
      (fun i ↦ ?_) (fun i j _ hnd ↦ ?_)
    · fin_cases i <;> exact (measurableSet_singleton true).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Ξ) (Set.mem_singleton _))
    · fin_cases i <;> fin_cases j <;> simp_all [S, D]
  · intro hbot
    have hm :=
      (hbot.indepSet_of_not_adj (i := 0) (j := 1) (by decide) (by simp)).measure_inter_eq_mul
    rw [show A 1 = A 0 from rfl, Set.inter_self] at hm
    have hreal : P.real (A 0) = P.real (A 0) * P.real (A 0) := by
      have h1 : P.real (A 0) = (P (A 0)).toReal := rfl
      rw [h1]; nth_rw 1 [hm]; rw [ENNReal.toReal_mul]
    have hval : P.real (A 0) = 1 / 2 := by
      change (bernoulliHomMeasure (Fin 3) half).real {ω | ω 0 = true} = 1 / 2
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
    rw [hval] at hreal; norm_num at hreal
end DependencyDigraphWitnesses
end ProbabilityTheory
namespace Hypergraph
section PropertyB
variable {V : Type*}
/-- A hypergraph $H$ has **Property B** (is 2-colorable) if there exists a 2-coloring
$c : V \to \mathrm{Bool}$ under which every hyperedge $e \in E(H)$ contains both a vertex colored
`true` and a vertex colored `false`. -/
def HasPropertyB (H : Hypergraph V) : Prop :=
  ∃ c : V → Bool, ∀ e ∈ H.edgeSet, (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false)

/-- Definitional unfolding of `Hypergraph.HasPropertyB`. -/
lemma hasPropertyB_def (H : Hypergraph V) :
    H.HasPropertyB =
      ∃ c : V → Bool, ∀ e ∈ H.edgeSet, (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := rfl

/-- Characterization of `Hypergraph.HasPropertyB` by the existence of a proper 2-coloring. -/
@[simp, grind =]
theorem hasPropertyB_iff {H : Hypergraph V} :
    H.HasPropertyB ↔
      ∃ c : V → Bool, ∀ e ∈ H.edgeSet, (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := .rfl

/-- Property B is downward closed with respect to `edgeSet` inclusion. -/
theorem HasPropertyB.anti_edgeSet {H₁ H₂ : Hypergraph V} (h : H₁.edgeSet ⊆ H₂.edgeSet)
    (hB : H₂.HasPropertyB) : H₁.HasPropertyB :=
  let ⟨c, hc⟩ := hB; ⟨c, fun e he ↦ hc e (h he)⟩

/-- The empty hypergraph `⊥` has Property B. -/
theorem hasPropertyB_bot : (⊥ : Hypergraph V).HasPropertyB :=
  ⟨fun _ ↦ false, fun _ he ↦ False.elim he⟩

/-- Any hypergraph containing the empty hyperedge fails Property B. -/
theorem not_hasPropertyB_of_empty_mem {H : Hypergraph V} (h : ∅ ∈ H.edgeSet) :
    ¬ H.HasPropertyB := by rintro ⟨_, hc⟩; rcases (hc ∅ h).1 with ⟨_, hu, _⟩; exact hu

/-- Any hypergraph containing a singleton loop $\{x\}$ fails Property B. -/
theorem not_hasPropertyB_of_singleton_mem {H : Hypergraph V} {x : V} (h : {x} ∈ H.edgeSet) :
    ¬ H.HasPropertyB := by
  rintro ⟨c, hc⟩; rcases hc {x} h with ⟨⟨u, hu, hct⟩, ⟨v, hv, hcf⟩⟩
  rw [Set.mem_singleton_iff.mp hu] at hct; rw [Set.mem_singleton_iff.mp hv] at hcf
  exact Bool.noConfusion (hct.symm.trans hcf)

/-- The edge intersection digraph on `Finset V`, with an arc $(e, f)$ whenever `¬ Disjoint e f`. -/
def finsetInterDigraph (V : Type*) : Digraph (Finset V) where Adj e f := ¬ Disjoint e f

/-- Definitional unfolding of `Hypergraph.finsetInterDigraph`. -/
lemma finsetInterDigraph_def (V : Type*) :
    finsetInterDigraph V = ⟨fun e f ↦ ¬ Disjoint e f⟩ := rfl

/-- Adjacency in `Hypergraph.finsetInterDigraph V` is non-disjointness of finite vertex sets. -/
@[simp, grind =] theorem finsetInterDigraph_adj {e f : Finset V} :
    (finsetInterDigraph V).Adj e f ↔ ¬ Disjoint e f := .rfl

/-- Membership in the restricted out-neighborhood of the edge intersection digraph. -/
theorem mem_outNeighborFinsetIn_finsetInterDigraph {E : Finset (Finset V)}
    {e f : Finset V} :
    f ∈ (finsetInterDigraph V).outNeighborFinsetIn E e ↔
      f ∈ E ∧ f ≠ e ∧ ¬ Disjoint e f := Digraph.mem_outNeighborFinsetIn

private noncomputable abbrev fairColorMeasure (V : Type*) : Measure (V → Bool) :=
  bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩

private lemma fairColorMeasure_real_eval_bool (v : V) (b : Bool) :
    (fairColorMeasure V).real {c : V → Bool | c v = b} = 1 / 2 := by
  cases b
  · rw [fairColorMeasure, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]; norm_num
  · rw [fairColorMeasure, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]

private lemma fairColorMeasure_real_all_eq_bool (e : Finset V) (b : Bool) :
    (fairColorMeasure V).real {c : V → Bool | ∀ u ∈ e, c u = b} = (1 / 2 : ℝ) ^ e.card := by
  have hind : iIndepFun (fun v (c : V → Bool) ↦ c v) (fairColorMeasure V) := by
    rw [fairColorMeasure, bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _
  rw [measureReal_def, show {c : V → Bool | ∀ u ∈ e, c u = b} =
      ⋂ u ∈ e, (fun c : V → Bool ↦ c u) ⁻¹' ({b} : Set Bool) by ext; simp,
    hind.measure_inter_preimage_eq_mul e (fun _ _ ↦ measurableSet_singleton b), ENNReal.toReal_prod]
  simp_rw [← measureReal_def,
    show ∀ u : V, (fun c : V → Bool ↦ c u) ⁻¹' ({b} : Set Bool) = {c | c u = b} from fun _ ↦ rfl,
    fairColorMeasure_real_eval_bool, Finset.prod_const]

private def monoEdgeEvent (e : Finset V) : Set (V → Bool) :=
  {c | ∀ u ∈ e, c u = true} ∪ {c | ∀ u ∈ e, c u = false}

private lemma measurableSet_blockSigma_monoEdgeEvent (e : Finset V) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun v (c : V → Bool) ↦ c v) (e : Set V)]
      (monoEdgeEvent e) := by
  let Z : V → (V → Bool) → Bool := fun v c ↦ c v
  have h1 : ∀ b : Bool,
      MeasurableSet[TauCeti.Probability.blockSigma Z (e : Set V)]
        {c : V → Bool | ∀ u ∈ e, c u = b} := fun b ↦ by
    rw [show {c : V → Bool | ∀ u ∈ e, c u = b} = ⋂ u ∈ e, Z u ⁻¹' ({b} : Set Bool) by ext; simp [Z]]
    exact @MeasurableSet.biInter _ _ (TauCeti.Probability.blockSigma Z (e : Set V)) _ _
      e.countable_toSet fun u hu ↦ (measurableSet_singleton b).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Finset.mem_coe.mpr hu))
  exact @MeasurableSet.union _ (TauCeti.Probability.blockSigma Z (e : Set V)) _ _
    (h1 true) (h1 false)

private lemma measurableSet_monoEdgeEvent (e : Finset V) : MeasurableSet (monoEdgeEvent e) :=
  TauCeti.Probability.blockSigma_le (e : Set V) (fun v _ ↦ measurable_pi_apply v) _
    (measurableSet_blockSigma_monoEdgeEvent e)

private lemma isEventDependencyDigraph_finsetInterDigraph :
    IsEventDependencyDigraph (finsetInterDigraph V) monoEdgeEvent (fairColorMeasure V) :=
  isEventDependencyDigraph_of_blockSigma (Ξ := fun v (c : V → Bool) ↦ c v)
    (fun v ↦ measurable_pi_apply v)
    (by rw [fairColorMeasure, bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _)
    (fun e : Finset V ↦ (e : Set V)) measurableSet_blockSigma_monoEdgeEvent
    (fun _ _ _ hnd ↦ Finset.disjoint_coe.not.mp hnd)

private lemma fairColorMeasure_real_monoEdgeEvent {e : Finset V} (he : e.Nonempty) :
    (fairColorMeasure V).real (monoEdgeEvent e) = (2 : ℝ) ^ (1 - (e.card : ℤ)) := by
  have hdisj : Disjoint {c : V → Bool | ∀ u ∈ e, c u = true}
      {c : V → Bool | ∀ u ∈ e, c u = false} :=
    Set.disjoint_left.mpr fun c hct hcf ↦
      let ⟨u, hu⟩ := he; Bool.noConfusion ((hct u hu).symm.trans (hcf u hu))
  have hm_false : MeasurableSet {c : V → Bool | ∀ u ∈ e, c u = false} := by
    rw [show {c : V → Bool | ∀ u ∈ e, c u = false} =
      ⋂ u ∈ e, (fun c : V → Bool ↦ c u) ⁻¹' ({false} : Set Bool) by ext; simp]
    exact MeasurableSet.biInter e.countable_toSet fun u _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply u)
  rw [monoEdgeEvent, measureReal_union hdisj hm_false,
    fairColorMeasure_real_all_eq_bool, fairColorMeasure_real_all_eq_bool, ← two_mul,
    one_div, inv_pow, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, div_eq_mul_inv]

private lemma notMem_monoEdgeEvent_iff {e : Finset V} {c : V → Bool} :
    c ∉ monoEdgeEvent e ↔ (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := by
  simp only [monoEdgeEvent, Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩ h ↦ ?_⟩
  · push Not at h; rcases h with ⟨⟨v, hv, hcv⟩, ⟨u, hu, hcu⟩⟩
    exact ⟨⟨u, hu, Bool.eq_true_of_not_eq_false hcu⟩, ⟨v, hv, Bool.eq_false_of_not_eq_true hcv⟩⟩
  · exact h.elim (fun ht ↦ Bool.noConfusion ((ht v hv).symm.trans hcv))
      (fun hf ↦ Bool.noConfusion ((hf u hu).symm.trans hcu))

/-- **Erdős's global first-moment Property B bound (finite family)**: if every $e \in E$ has size
$|e| \ge 2$ and $\sum_{e \in E} 2^{1 - |e|} < 1$, then there exists $c : V \to \mathrm{Bool}$
making every $e \in E$ non-monochromatic. -/
theorem exists_coloring_of_sum_two_zpow_lt_one {E : Finset (Finset V)}
    (hcard : ∀ e ∈ E, 2 ≤ e.card)
    (hsum : ∑ e ∈ E, (2 : ℝ) ^ (1 - (e.card : ℤ)) < 1) :
    ∃ c : V → Bool, ∀ e ∈ E, (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := by
  have hprob : (fairColorMeasure V).real (⋃ e ∈ E, monoEdgeEvent e) < 1 := by
    refine (measureReal_biUnion_finset_le E monoEdgeEvent).trans_lt ?_
    rwa [Finset.sum_congr rfl fun e he ↦ fairColorMeasure_real_monoEdgeEvent
      (Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hcard e he)))]
  have hcompl_pos : 0 < (fairColorMeasure V).real (⋂ e ∈ E, (monoEdgeEvent e)ᶜ) := by
    have hmU : MeasurableSet (⋃ e ∈ E, monoEdgeEvent e) :=
      E.measurableSet_biUnion fun e _ ↦ measurableSet_monoEdgeEvent e
    rw [show (⋂ e ∈ E, (monoEdgeEvent e)ᶜ) = (⋃ e ∈ E, monoEdgeEvent e)ᶜ by ext; simp,
      probReal_compl_eq_one_sub hmU]
    linarith
  obtain ⟨c, hc⟩ := ProbabilityTheory.nonempty_iInter_compl_of_measureReal_pos hcompl_pos
  exact ⟨c, fun e he ↦ notMem_monoEdgeEvent_iff.mp (hc e he)⟩

/-- **Erdős's global first-moment Property B bound (`Hypergraph`)**: if `H.edgeSet` is covered by
coercions of a finite family $E$ of edges of size $\ge 2$ with $\sum_{e \in E} 2^{1 - |e|} < 1$,
then `H.HasPropertyB`. -/
theorem hasPropertyB_of_sum_two_zpow_lt_one {H : Hypergraph V} {E : Finset (Finset V)}
    (hE : ∀ s ∈ H.edgeSet, ∃ e ∈ E, (e : Set V) = s) (hcard : ∀ e ∈ E, 2 ≤ e.card)
    (hsum : ∑ e ∈ E, (2 : ℝ) ^ (1 - (e.card : ℤ)) < 1) : H.HasPropertyB := by
  obtain ⟨c, hc⟩ := exists_coloring_of_sum_two_zpow_lt_one hcard hsum
  refine ⟨c, fun s hs ↦ ?_⟩; obtain ⟨e, he, rfl⟩ := hE s hs; simpa using hc e he

private lemma monoEdgeEvent_prob_le_inv_two_pow {e : Finset V} {k : ℕ}
    (hk : 2 ≤ k) (he : k ≤ e.card) :
    (fairColorMeasure V).real (monoEdgeEvent e) ≤ 1 / (2 : ℝ) ^ (k - 1) := by
  rw [fairColorMeasure_real_monoEdgeEvent
    (Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hk.trans he)))]
  have hexp : 1 - (e.card : ℤ) ≤ -((k - 1 : ℕ) : ℤ) := by omega
  exact (zpow_le_zpow_right₀ (by norm_num) hexp).trans_eq (by rw [zpow_neg, zpow_natCast, one_div])

/-- **Erdős–Lovász Local Lemma for Property B (exponential criterion, finite family)**: if
$k \ge 2$, every $e \in E$ has size $|e| \ge k$ and intersects at most $d$ other members of $E$,
and $e (d + 1) \le 2^{k - 1}$, then there exists $c : V \to \mathrm{Bool}$ making every $e \in E$
non-monochromatic. -/
theorem exists_coloring_of_local_intersection_le {E : Finset (Finset V)} {k d : ℕ}
    (hk : 2 ≤ k) (hcard : ∀ e ∈ E, k ≤ e.card)
    (hdeg : ∀ e ∈ E, ((finsetInterDigraph V).outNeighborFinsetIn E e).card ≤ d)
    (hcrit : Real.exp 1 * (d + 1 : ℝ) ≤ (2 : ℝ) ^ (k - 1)) :
    ∃ c : V → Bool, ∀ e ∈ E, (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := by
  have hcrit' : Real.exp 1 * (1 / (2 : ℝ) ^ (k - 1)) * (d + 1 : ℝ) ≤ 1 := by
    rw [show Real.exp 1 * (1 / (2 : ℝ) ^ (k - 1)) * (d + 1 : ℝ) =
      (Real.exp 1 * (d + 1 : ℝ)) / (2 : ℝ) ^ (k - 1) by ring]
    exact (div_le_one (by positivity)).mpr hcrit
  obtain ⟨c, hc⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma
    isEventDependencyDigraph_finsetInterDigraph (J := E) (p := 1 / (2 : ℝ) ^ (k - 1)) (d := d)
    (fun e he ↦ monoEdgeEvent_prob_le_inv_two_pow hk (hcard e he)) hdeg hcrit'
  exact ⟨c, fun e he ↦ notMem_monoEdgeEvent_iff.mp (hc e he)⟩

/-- **Erdős–Lovász Local Lemma for Property B (`Hypergraph`)**: if `H.edgeSet` is covered by a
finite family $E$ of hyperedges of size $\ge k \ge 2$ each intersecting at most $d$ other edges of
$E$, and $e (d + 1) \le 2^{k - 1}$, then `H.HasPropertyB`. -/
theorem hasPropertyB_of_local_intersection_le {H : Hypergraph V} {E : Finset (Finset V)}
    {k d : ℕ} (hE : ∀ s ∈ H.edgeSet, ∃ e ∈ E, (e : Set V) = s)
    (hk : 2 ≤ k) (hcard : ∀ e ∈ E, k ≤ e.card)
    (hdeg : ∀ e ∈ E, ((finsetInterDigraph V).outNeighborFinsetIn E e).card ≤ d)
    (hcrit : Real.exp 1 * (d + 1 : ℝ) ≤ (2 : ℝ) ^ (k - 1)) : H.HasPropertyB := by
  obtain ⟨c, hc⟩ := exists_coloring_of_local_intersection_le hk hcard hdeg hcrit
  refine ⟨c, fun s hs ↦ ?_⟩; obtain ⟨e, he, rfl⟩ := hE s hs; simpa using hc e he

/-- **Erdős–Lovász Local Lemma for Property B ($4 d \le 2^{k - 1}$ criterion, finite family)**:
if $k \ge 2$, $d \ge 1$, every $e \in E$ has size $|e| \ge k$ and intersects at most $d$ other
members of $E$, and $4 d \le 2^{k - 1}$, then there exists $c : V \to \mathrm{Bool}$ making every
$e \in E$ non-monochromatic. -/
theorem exists_coloring_of_four_mul_local_intersection_le {E : Finset (Finset V)} {k d : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hcard : ∀ e ∈ E, k ≤ e.card)
    (hdeg : ∀ e ∈ E, ((finsetInterDigraph V).outNeighborFinsetIn E e).card ≤ d)
    (hcrit : 4 * (d : ℝ) ≤ (2 : ℝ) ^ (k - 1)) :
    ∃ c : V → Bool, ∀ e ∈ E, (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := by
  have hcrit' : 4 * (1 / (2 : ℝ) ^ (k - 1)) * (d : ℝ) ≤ 1 := by
    rw [show 4 * (1 / (2 : ℝ) ^ (k - 1)) * (d : ℝ) = (4 * (d : ℝ)) / (2 : ℝ) ^ (k - 1) by ring]
    exact (div_le_one (by positivity)).mpr hcrit
  have hpos := symmetric_lovasz_local_lemma_four_mul_pos
    isEventDependencyDigraph_finsetInterDigraph hd (J := E) (p := 1 / (2 : ℝ) ^ (k - 1))
    (fun e he ↦ monoEdgeEvent_prob_le_inv_two_pow hk (hcard e he)) hdeg hcrit'
  obtain ⟨c, hc⟩ := ProbabilityTheory.nonempty_iInter_compl_of_measureReal_pos hpos
  exact ⟨c, fun e he ↦ notMem_monoEdgeEvent_iff.mp (hc e he)⟩
end PropertyB
end Hypergraph
namespace TauCeti.UniformHypergraph
section PropertyB
variable {k : ℕ} {V : Type*}
/-- On `H : TauCeti.UniformHypergraph k V`, `H.toHypergraph.HasPropertyB` holds iff there exists
$c : V \to \mathrm{Bool}$ making every $e \in H.\mathrm{edges}$ non-monochromatic. -/
theorem hasPropertyB_toHypergraph_iff (H : UniformHypergraph k V) :
    H.toHypergraph.HasPropertyB ↔
      ∃ c : V → Bool, ∀ e ∈ H.edges, (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := by
  rw [Hypergraph.hasPropertyB_iff, toHypergraph_edgeSet]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun e he ↦ by simpa using hc (e : Set V) ⟨e, he, rfl⟩⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by rintro _ ⟨e, he, rfl⟩; simpa using hc e he⟩⟩

/-- **Erdős's global Property B theorem for $k$-uniform hypergraphs**: if $k \ge 2$ and
$|H.\mathrm{edges}| < 2^{k - 1}$, then `H.toHypergraph.HasPropertyB`. -/
theorem hasPropertyB_of_card_edges_lt (H : UniformHypergraph k V) (hk : 2 ≤ k)
    (hcard : H.edges.card < 2 ^ (k - 1)) : H.toHypergraph.HasPropertyB := by
  rw [hasPropertyB_toHypergraph_iff]
  refine Hypergraph.exists_coloring_of_sum_two_zpow_lt_one (fun e he ↦ H.edge_card e he ▸ hk) ?_
  have hterm : ∀ e ∈ H.edges, (2 : ℝ) ^ (1 - (e.card : ℤ)) = 1 / (2 : ℝ) ^ (k - 1) := fun e he ↦ by
    rw [H.edge_card e he, show (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, one_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    div_lt_one (by positivity)]
  exact_mod_cast hcard

/-- **Erdős–Lovász Local Lemma Property B theorem for $k$-uniform hypergraphs
($e(d + 1) \le 2^{k - 1}$)**: if $k \ge 2$, every $e \in H.\mathrm{edges}$ intersects at most $d$
other edges of $H$, and $e (d + 1) \le 2^{k - 1}$, then `H.toHypergraph.HasPropertyB`. -/
theorem hasPropertyB_of_inter_degree_le (H : UniformHypergraph k V) (hk : 2 ≤ k) {d : ℕ}
    (hdeg : ∀ e ∈ H.edges,
      ((Hypergraph.finsetInterDigraph V).outNeighborFinsetIn H.edges e).card ≤ d)
    (hcrit : Real.exp 1 * (d + 1 : ℝ) ≤ (2 : ℝ) ^ (k - 1)) : H.toHypergraph.HasPropertyB :=
  (hasPropertyB_toHypergraph_iff H).mpr <|
    Hypergraph.exists_coloring_of_local_intersection_le hk
      (fun e he ↦ (H.edge_card e he).ge) hdeg hcrit

/-- **Erdős–Lovász Local Lemma Property B theorem for $k$-uniform hypergraphs
($4 d \le 2^{k - 1}$)**: if $k \ge 2$, $d \ge 1$, every $e \in H.\mathrm{edges}$ intersects at most
$d$ other edges of $H$, and $4 d \le 2^{k - 1}$, then `H.toHypergraph.HasPropertyB`. -/
theorem hasPropertyB_of_four_mul_inter_degree_le (H : UniformHypergraph k V) (hk : 2 ≤ k) {d : ℕ}
    (hd : 1 ≤ d)
    (hdeg : ∀ e ∈ H.edges,
      ((Hypergraph.finsetInterDigraph V).outNeighborFinsetIn H.edges e).card ≤ d)
    (hcrit : 4 * (d : ℝ) ≤ (2 : ℝ) ^ (k - 1)) : H.toHypergraph.HasPropertyB :=
  (hasPropertyB_toHypergraph_iff H).mpr <|
    Hypergraph.exists_coloring_of_four_mul_local_intersection_le hk hd
      (fun e he ↦ (H.edge_card e he).ge) hdeg hcrit
end PropertyB
end TauCeti.UniformHypergraph
namespace Hypergraph
section PropertyBWitnesses

/-- Nontrivial positive witness on `Fin 3`: the 2-edge 2-uniform path hypergraph
$\{\{0, 1\}, \{1, 2\}\}$ has Property B. -/
theorem exists_fin_three_hasPropertyB :
    ∃ H : Hypergraph (Fin 3), H.edgeSet.Nonempty ∧ H.HasPropertyB := by
  refine ⟨⟨Set.univ, {{0, 1}, {1, 2}}, fun _ _ ↦ Set.subset_univ _⟩,
    ⟨{0, 1}, Set.mem_insert _ _⟩, ⟨fun i ↦ i == 1, ?_⟩⟩
  rintro e (rfl | h2)
  · exact ⟨⟨1, by simp, rfl⟩, ⟨0, by simp, rfl⟩⟩
  · rw [Set.mem_singleton_iff.mp h2]; exact ⟨⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩⟩

/-- Nontrivial negative witness on `Fin 3`: the complete 2-uniform hypergraph $K_3$
(`(TauCeti.UniformHypergraph.complete 2 (Fin 3)).toHypergraph`, with $3 > 2^{2 - 1}$ edges) does
not have Property B. -/
theorem not_hasPropertyB_complete_two_fin_three :
    ¬ (TauCeti.UniformHypergraph.complete 2 (Fin 3)).toHypergraph.HasPropertyB := by
  rintro ⟨c, hc⟩
  have hpair : ∀ {a b : Fin 3}, a ≠ b → c a ≠ c b := by
    intro a b hab heq
    have hedge : (({a, b} : Finset (Fin 3)) : Set (Fin 3)) ∈
        (TauCeti.UniformHypergraph.complete 2 (Fin 3)).toHypergraph.edgeSet := by
      rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
        TauCeti.UniformHypergraph.mem_edges_complete]
      exact Finset.card_pair hab
    rcases hc _ hedge with ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩
    have hu' : u = a ∨ u = b := by simpa using hu
    have hv' : v = a ∨ v = b := by simpa using hv
    have hca : c u = c a := by rcases hu' with rfl | rfl <;> [rfl; exact heq.symm]
    have hcb : c v = c a := by rcases hv' with rfl | rfl <;> [rfl; exact heq.symm]
    exact Bool.noConfusion ((hcu.symm.trans hca).trans (hcb.symm.trans hcv))
  have h01 : c 0 ≠ c 1 := hpair (by decide)
  have h12 : c 1 ≠ c 2 := hpair (by decide)
  have h02 : c 0 ≠ c 2 := hpair (by decide)
  revert h01 h12 h02; cases c 0 <;> cases c 1 <;> cases c 2 <;> decide
end PropertyBWitnesses
end Hypergraph
