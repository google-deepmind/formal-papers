module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Fintype.Pi

/-!
# Clustered Factor Graphs and Discounted Belief Propagation

Scoped product configurations, clustered (inflated) bipartite factor graphs, two-stage and lazy
sum-product message passing, discounted belief propagation with exponent $\eta \in \mathbb{R}$,
and variable-cluster beliefs, following F. R. Kschischang, B. J. Frey, and H.-A. Loeliger,
*IEEE Trans. Inf. Theory* 47(2):498–519 (2001), and S. M. Aji and R. J. McEliece,
*IEEE Trans. Inf. Theory* 46(2):325–343 (2000), under standard Lean axioms.

## Main declarations
- `ProbabilityTheory.ScopedCfg`, `ProbabilityTheory.restrictCfg`,
  `ProbabilityTheory.subRestrictCfg`, `ProbabilityTheory.glueCfg`,
  `ProbabilityTheory.scopedCfgSplitEquiv`, `ProbabilityTheory.IsSupportedOn`,
  `ProbabilityTheory.liftSupported`: scoped configurations, restriction/gluing, and scope lifts.
- `ProbabilityTheory.ClusterFactorGraph`, `ProbabilityTheory.ClusterFactorGraph.factorScope`,
  `ProbabilityTheory.ClusterFactorGraph.nodeScope`,
  `ProbabilityTheory.ClusterFactorGraph.toSimpleGraph`,
  `ProbabilityTheory.ClusterFactorGraph.HasRunningIntersection`,
  `ProbabilityTheory.ClusterFactorGraph.HasDisjointFactorNeighbors`: clustered factor graphs.
- `ProbabilityTheory.globalFactorWeight`, `ProbabilityTheory.normalizeTable`,
  `ProbabilityTheory.rawDiscountedBPStep`, `ProbabilityTheory.discountedBPStep`,
  `ProbabilityTheory.rawSumProductFactorStep`, `ProbabilityTheory.sumProductFactorStep`,
  `ProbabilityTheory.rawVarToFactorMsg`, `ProbabilityTheory.varToFactorMsg`,
  `ProbabilityTheory.rawTwoStageFactorStep`, `ProbabilityTheory.twoStageFactorStep`,
  `ProbabilityTheory.rawClusterBelief`, `ProbabilityTheory.clusterBelief`: factor weights,
  discounted and undiscounted message updates, two-stage equivalence, and cluster beliefs.
- `ProbabilityTheory.chainFactorGraph`,
  `ProbabilityTheory.hasDisjointFactorNeighbors_chainFactorGraph`,
  `ProbabilityTheory.discountedBPStep_iterate_two_zero_ne_one_chainFactorGraph`: concrete
  disjoint-neighbor factor chain and discounting-exponent sensitivity witness.

## References

* Nouman Khan, Kangle Mu, Mehrdad Moharrami, Vijay Subramanian, *Backward and Forward Inference
  in Interacting Independent-Cascade Processes: A Scalable and Convergent Message-Passing
  Approach*, arXiv:2310.19138 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Scoped Product Configurations -/

section ScopedConfigurations
variable {I : Type*} {α : I → Type*}

/-- Partial product configuration $\prod_{i \in S} \alpha_i$ supported on $S \subseteq I$. -/
abbrev ScopedCfg (α : I → Type*) (S : Set I) : Type _ := ∀ i : S, α i.val

/-- Restriction of a global configuration $z \in \prod_{i \in I} \alpha_i$ to $S \subseteq I$. -/
def restrictCfg (S : Set I) (z : ∀ i : I, α i) : ScopedCfg α S := fun i ↦ z i.val

lemma restrictCfg_def (S : Set I) (z : ∀ i : I, α i) :
    restrictCfg S z = fun (i : S) ↦ z i.val := by rfl

@[simp, grind =] lemma restrictCfg_apply (S : Set I) (z : ∀ i : I, α i) (i : S) :
    restrictCfg S z i = z i.val := by rfl

/-- Restriction of a scoped configuration from $T \subseteq I$ to a subset $S \subseteq T$. -/
def subRestrictCfg {S T : Set I} (hST : S ⊆ T) (z : ScopedCfg α T) : ScopedCfg α S :=
  fun i ↦ z ⟨i.val, hST i.property⟩

lemma subRestrictCfg_def {S T : Set I} (hST : S ⊆ T) (z : ScopedCfg α T) :
    subRestrictCfg hST z = fun (i : S) ↦ z ⟨i.val, hST i.property⟩ := by rfl

@[simp, grind =] lemma subRestrictCfg_apply {S T : Set I} (hST : S ⊆ T) (z : ScopedCfg α T)
    (i : S) : subRestrictCfg hST z i = z ⟨i.val, hST i.property⟩ := by rfl

@[simp, grind =] lemma subRestrictCfg_restrictCfg {S T : Set I} (hST : S ⊆ T) (z : ∀ i : I, α i) :
    subRestrictCfg hST (restrictCfg T z) = restrictCfg S z := by rfl

@[simp, grind =] lemma subRestrictCfg_refl {S : Set I} (z : ScopedCfg α S) :
    subRestrictCfg (subset_rfl : S ⊆ S) z = z := by rfl

@[simp, grind =] lemma subRestrictCfg_trans {R S T : Set I} (hRS : R ⊆ S) (hST : S ⊆ T)
    (z : ScopedCfg α T) :
    subRestrictCfg hRS (subRestrictCfg hST z) = subRestrictCfg (hRS.trans hST) z := by rfl

/-- Glues a configuration on $S$ with a configuration on $T \setminus S$ to form one on $T$. -/
noncomputable def glueCfg {S T : Set I} (zS : ScopedCfg α S) (zRest : ScopedCfg α (T \ S)) :
    ScopedCfg α T := by
  classical exact fun i ↦ if hi : i.val ∈ S then zS ⟨i.val, hi⟩ else zRest ⟨i.val, i.property, hi⟩

lemma glueCfg_def {S T : Set I} [DecidablePred (· ∈ S)] (zS : ScopedCfg α S)
    (zRest : ScopedCfg α (T \ S)) : glueCfg zS zRest =
      fun (i : T) ↦ if hi : i.val ∈ S then zS ⟨i.val, hi⟩ else zRest ⟨i.val, i.property, hi⟩ := by
  ext i; dsimp only [glueCfg]; split_ifs <;> rfl

@[simp, grind =] lemma glueCfg_mem {S T : Set I} (zS : ScopedCfg α S)
    (zRest : ScopedCfg α (T \ S)) {i : T} (hi : i.val ∈ S) :
    glueCfg zS zRest i = zS ⟨i.val, hi⟩ := by dsimp only [glueCfg]; split_ifs; rfl

@[simp, grind =] lemma glueCfg_notMem {S T : Set I} (zS : ScopedCfg α S)
    (zRest : ScopedCfg α (T \ S)) {i : T} (hi : i.val ∉ S) :
    glueCfg zS zRest i = zRest ⟨i.val, i.property, hi⟩ := by dsimp only [glueCfg]; split_ifs; rfl

@[simp, grind =] lemma subRestrictCfg_glueCfg_left {S T : Set I} (hST : S ⊆ T)
    (zS : ScopedCfg α S) (zRest : ScopedCfg α (T \ S)) :
    subRestrictCfg hST (glueCfg zS zRest) = zS := by ext i; simp [i.property]

@[simp, grind =] lemma subRestrictCfg_glueCfg_diff {S T : Set I} (zS : ScopedCfg α S)
    (zRest : ScopedCfg α (T \ S)) :
    subRestrictCfg Set.sdiff_subset (glueCfg zS zRest) = zRest := by ext i; simp [i.property.2]

@[simp, grind =] lemma glueCfg_subRestrictCfg {S T : Set I} (hST : S ⊆ T) (zT : ScopedCfg α T) :
    glueCfg (subRestrictCfg hST zT) (subRestrictCfg Set.sdiff_subset zT) = zT := by
  ext i; by_cases hi : i.val ∈ S <;> simp [hi]

/-- Canonical splitting equivalence between configurations on $T$ and pairs on
$S \times (T \setminus S)$ when $S \subseteq T$. -/
noncomputable def scopedCfgSplitEquiv {S T : Set I} (hST : S ⊆ T) :
    ScopedCfg α T ≃ ScopedCfg α S × ScopedCfg α (T \ S) where
  toFun zT := (subRestrictCfg hST zT, subRestrictCfg Set.sdiff_subset zT)
  invFun p := glueCfg p.1 p.2
  left_inv := glueCfg_subRestrictCfg hST
  right_inv p := Prod.ext (subRestrictCfg_glueCfg_left hST p.1 p.2)
    (subRestrictCfg_glueCfg_diff p.1 p.2)

lemma scopedCfgSplitEquiv_def {S T : Set I} (hST : S ⊆ T) :
    scopedCfgSplitEquiv (α := α) hST =
      { toFun := fun zT ↦ (subRestrictCfg hST zT, subRestrictCfg Set.sdiff_subset zT)
        invFun := fun p ↦ glueCfg p.1 p.2
        left_inv := glueCfg_subRestrictCfg hST
        right_inv := fun p ↦ Prod.ext (subRestrictCfg_glueCfg_left hST p.1 p.2)
          (subRestrictCfg_glueCfg_diff p.1 p.2) } := by rfl

@[simp, grind =] lemma scopedCfgSplitEquiv_apply {S T : Set I} (hST : S ⊆ T)
    (zT : ScopedCfg α T) :
    scopedCfgSplitEquiv hST zT = (subRestrictCfg hST zT, subRestrictCfg Set.sdiff_subset zT) := by
  rfl

@[simp, grind =] lemma scopedCfgSplitEquiv_symm_apply {S T : Set I} (hST : S ⊆ T)
    (p : ScopedCfg α S × ScopedCfg α (T \ S)) :
    (scopedCfgSplitEquiv hST).symm p = glueCfg p.1 p.2 := by rfl

/-- Summation over `ScopedCfg α T` splits into an iterated sum over `S` and `T \ S` via
`glueCfg`. -/
theorem sum_scopedCfg_eq_sum_glueCfg {S T : Set I} (hST : S ⊆ T) [Fintype (ScopedCfg α T)]
    [Fintype (ScopedCfg α S)] [Fintype (ScopedCfg α (T \ S))] (g : ScopedCfg α T → ℝ) :
    (∑ zT : ScopedCfg α T, g zT) =
      ∑ zS : ScopedCfg α S, ∑ zRest : ScopedCfg α (T \ S), g (glueCfg zS zRest) := by
  rw [← (scopedCfgSplitEquiv hST).symm.sum_comp, Fintype.sum_prod_type]
  simp only [scopedCfgSplitEquiv_symm_apply]

/-- A global function $\psi : (\prod_i \alpha_i) \to \mathbb{R}$ is supported on $S \subseteq I$ if
$\psi(z) = \psi(z')$ whenever $z$ and $z'$ agree on $S$. -/
def IsSupportedOn (S : Set I) (ψ : (∀ i : I, α i) → ℝ) : Prop :=
  ∀ z z' : ∀ i, α i, (∀ i ∈ S, z i = z' i) → ψ z = ψ z'

lemma isSupportedOn_def (S : Set I) (ψ : (∀ i : I, α i) → ℝ) :
    IsSupportedOn S ψ = ∀ z z' : ∀ i, α i, (∀ i ∈ S, z i = z' i) → ψ z = ψ z' := by rfl

@[simp, grind =] lemma isSupportedOn_iff {S : Set I} {ψ : (∀ i : I, α i) → ℝ} :
    IsSupportedOn S ψ ↔ ∀ z z' : ∀ i, α i, (∀ i ∈ S, z i = z' i) → ψ z = ψ z' := by rfl

/-- Descends a global function $\psi$ to `ScopedCfg α S` by arbitrary extension outside $S$. -/
noncomputable def liftSupported [∀ i, Nonempty (α i)] (S : Set I) (ψ : (∀ i : I, α i) → ℝ)
    (zS : ScopedCfg α S) : ℝ := by
  classical exact ψ (fun i ↦ if hi : i ∈ S then zS ⟨i, hi⟩ else Classical.arbitrary (α i))

lemma liftSupported_def [∀ i, Nonempty (α i)] (S : Set I) [DecidablePred (· ∈ S)]
    (ψ : (∀ i : I, α i) → ℝ) (zS : ScopedCfg α S) : liftSupported S ψ zS =
      ψ (fun i ↦ if hi : i ∈ S then zS ⟨i, hi⟩ else Classical.arbitrary (α i)) := by
  dsimp only [liftSupported]; congr 1; ext i; split_ifs <;> rfl

/-- Evaluating `liftSupported S ψ` on `restrictCfg S z` recovers `ψ z` when `IsSupportedOn S ψ`. -/
@[grind =] theorem liftSupported_restrictCfg [∀ i, Nonempty (α i)] {S : Set I}
    {ψ : (∀ i : I, α i) → ℝ} (hψ : IsSupportedOn S ψ) (z : ∀ i : I, α i) :
    liftSupported S ψ (restrictCfg S z) = ψ z := by
  dsimp only [liftSupported]; refine hψ _ z fun i hi ↦ ?_; split_ifs; rfl

end ScopedConfigurations

/-! ### 2. Clustered / Inflated Bipartite Factor Graphs -/

section ClusterFactorGraphs

/-- A clustered (or inflated) bipartite factor graph over underlying variable index type `I`, with
variable-cluster nodes `V`, factor nodes `F`, bipartite adjacency `adj : F → V → Prop`, and cluster
scopes `varScope : V → Set I`. -/
@[ext]
structure ClusterFactorGraph (I V F : Type*) where
  /-- Bipartite incidence set of pairs `(f, v)` of factor nodes and variable clusters. -/
  edges : Set (F × V)
  /-- Subset of underlying variable indices carried by each variable cluster `v : V`. -/
  varScope : V → Set I

namespace ClusterFactorGraph
variable {I V F : Type*}

/-- Bipartite incidence relation between factor nodes `f : F` and variable clusters `v : V`. -/
@[expose] def adj (G : ClusterFactorGraph I V F) (f : F) (v : V) : Prop := (f, v) ∈ G.edges

/-- Factor scope $r(f) = \bigcup_{v : \mathrm{adj}\, f\, v} S_v$ of a factor node $f \in F$. -/
def factorScope (G : ClusterFactorGraph I V F) (f : F) : Set I :=
  ⋃ (v : V) (_ : G.adj f v), G.varScope v

lemma factorScope_def (G : ClusterFactorGraph I V F) (f : F) :
    G.factorScope f = ⋃ (v : V) (_ : G.adj f v), G.varScope v := by rfl

@[simp, grind =] lemma mem_factorScope_iff {G : ClusterFactorGraph I V F} {f : F} {i : I} :
    i ∈ G.factorScope f ↔ ∃ v : V, G.adj f v ∧ i ∈ G.varScope v := by simp [factorScope]

/-- Every variable cluster adjacent to factor `f` has scope contained in `G.factorScope f`. -/
lemma varScope_subset_factorScope {G : ClusterFactorGraph I V F} {f : F} {v : V}
    (h : G.adj f v) : G.varScope v ⊆ G.factorScope f :=
  fun _ hi ↦ mem_factorScope_iff.mpr ⟨v, h, hi⟩

/-- The union of all factor scopes is always contained in the union of all variable scopes. -/
lemma iUnion_factorScope_subset_iUnion_varScope (G : ClusterFactorGraph I V F) :
    (⋃ f : F, G.factorScope f) ⊆ ⋃ v : V, G.varScope v := by
  rintro i ⟨_, ⟨f, rfl⟩, hi⟩; obtain ⟨v, -, hiv⟩ := mem_factorScope_iff.mp hi
  exact Set.mem_iUnion.mpr ⟨v, hiv⟩

/-- Unified scope map on `V ⊕ F`, sending `Sum.inl v` to `varScope v` and `Sum.inr f` to
`factorScope f`. -/
def nodeScope (G : ClusterFactorGraph I V F) : V ⊕ F → Set I
  | Sum.inl v => G.varScope v
  | Sum.inr f => G.factorScope f

lemma nodeScope_def (G : ClusterFactorGraph I V F) (x : V ⊕ F) :
    G.nodeScope x = Sum.elim G.varScope G.factorScope x := by cases x <;> rfl

@[simp, grind =] lemma nodeScope_inl (G : ClusterFactorGraph I V F) (v : V) :
    G.nodeScope (Sum.inl v) = G.varScope v := by rfl

@[simp, grind =] lemma nodeScope_inr (G : ClusterFactorGraph I V F) (f : F) :
    G.nodeScope (Sum.inr f) = G.factorScope f := by rfl

/-- Underlying undirected bipartite `SimpleGraph (V ⊕ F)` of a clustered factor graph. -/
def toSimpleGraph (G : ClusterFactorGraph I V F) : SimpleGraph (V ⊕ F) where
  Adj x y :=
    match x, y with
    | Sum.inl v, Sum.inr f => G.adj f v
    | Sum.inr f, Sum.inl v => G.adj f v
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

@[simp, grind =] lemma toSimpleGraph_adj_inl_inr (G : ClusterFactorGraph I V F) (v : V) (f : F) :
    G.toSimpleGraph.Adj (Sum.inl v) (Sum.inr f) ↔ G.adj f v := by rfl

@[simp, grind =] lemma toSimpleGraph_adj_inr_inl (G : ClusterFactorGraph I V F) (f : F) (v : V) :
    G.toSimpleGraph.Adj (Sum.inr f) (Sum.inl v) ↔ G.adj f v := by rfl

@[simp] lemma not_toSimpleGraph_adj_inl_inl (G : ClusterFactorGraph I V F) (u v : V) :
    ¬ G.toSimpleGraph.Adj (Sum.inl u) (Sum.inl v) := by dsimp only [toSimpleGraph]; exact id

@[simp] lemma not_toSimpleGraph_adj_inr_inr (G : ClusterFactorGraph I V F) (f g : F) :
    ¬ G.toSimpleGraph.Adj (Sum.inr f) (Sum.inr g) := by dsimp only [toSimpleGraph]; exact id

lemma toSimpleGraph_adj_inl_iff {G : ClusterFactorGraph I V F} {v : V} {x : V ⊕ F} :
    G.toSimpleGraph.Adj (Sum.inl v) x ↔ ∃ f : F, x = Sum.inr f ∧ G.adj f v := by
  cases x <;> simp

lemma toSimpleGraph_adj_inr_iff {G : ClusterFactorGraph I V F} {f : F} {x : V ⊕ F} :
    G.toSimpleGraph.Adj (Sum.inr f) x ↔ ∃ v : V, x = Sum.inl v ∧ G.adj f v := by
  cases x <;> simp

/-- On a connected factor graph with nonempty `F`, every variable cluster has an incident factor,
so `(⋃ f, factorScope f) = (⋃ v, varScope v)`. -/
theorem iUnion_factorScope_eq_iUnion_varScope [Nonempty F] {G : ClusterFactorGraph I V F}
    (hConn : G.toSimpleGraph.Connected) :
    (⋃ f : F, G.factorScope f) = ⋃ v : V, G.varScope v := by
  refine Set.Subset.antisymm G.iUnion_factorScope_subset_iUnion_varScope ?_
  rintro i ⟨_, ⟨v, rfl⟩, hiv⟩
  obtain ⟨f₀⟩ := ‹Nonempty F›
  obtain ⟨p⟩ := hConn (Sum.inl v) (Sum.inr f₀)
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (by simp)
  obtain ⟨f, -, hfv⟩ := toSimpleGraph_adj_inl_iff.mp (p.adj_snd hnil)
  exact Set.mem_iUnion.mpr ⟨f, G.varScope_subset_factorScope hfv hiv⟩

/-- Running intersection property: for each coordinate $i \in I$, the nodes whose scope contains
$i$ induce a path-connected subgraph of `G.toSimpleGraph`. -/
def HasRunningIntersection (G : ClusterFactorGraph I V F) : Prop :=
  ∀ i : I, ∀ u w : V ⊕ F, i ∈ G.nodeScope u → i ∈ G.nodeScope w →
    ∃ p : G.toSimpleGraph.Walk u w, ∀ x ∈ p.support, i ∈ G.nodeScope x

lemma hasRunningIntersection_def (G : ClusterFactorGraph I V F) :
    G.HasRunningIntersection = ∀ i : I, ∀ u w : V ⊕ F, i ∈ G.nodeScope u → i ∈ G.nodeScope w →
      ∃ p : G.toSimpleGraph.Walk u w, ∀ x ∈ p.support, i ∈ G.nodeScope x := by rfl

@[simp, grind =] lemma hasRunningIntersection_iff {G : ClusterFactorGraph I V F} :
    G.HasRunningIntersection ↔ ∀ i : I, ∀ u w : V ⊕ F, i ∈ G.nodeScope u → i ∈ G.nodeScope w →
      ∃ p : G.toSimpleGraph.Walk u w, ∀ x ∈ p.support, i ∈ G.nodeScope x := by rfl

/-- Pairwise disjointness of neighbor scopes around each factor node $f \in F$. -/
def HasDisjointFactorNeighbors (G : ClusterFactorGraph I V F) : Prop :=
  ∀ f : F, ∀ u v : V, G.adj f u → G.adj f v → u ≠ v → Disjoint (G.varScope u) (G.varScope v)

lemma hasDisjointFactorNeighbors_def (G : ClusterFactorGraph I V F) :
    G.HasDisjointFactorNeighbors = ∀ f : F, ∀ u v : V,
      G.adj f u → G.adj f v → u ≠ v → Disjoint (G.varScope u) (G.varScope v) := by rfl

@[simp, grind =] lemma hasDisjointFactorNeighbors_iff {G : ClusterFactorGraph I V F} :
    G.HasDisjointFactorNeighbors ↔ ∀ f : F, ∀ u v : V,
      G.adj f u → G.adj f v → u ≠ v → Disjoint (G.varScope u) (G.varScope v) := by rfl

/-- Set of nodes in `V ⊕ F` reachable from `x` in `G.toSimpleGraph` without passing through `y`. -/
def nodeSubtree (G : ClusterFactorGraph I V F) (x y : V ⊕ F) : Set (V ⊕ F) :=
  {u : V ⊕ F | ∃ p : G.toSimpleGraph.Walk x u, y ∉ p.support}

lemma nodeSubtree_def (G : ClusterFactorGraph I V F) (x y : V ⊕ F) :
    G.nodeSubtree x y = {u : V ⊕ F | ∃ p : G.toSimpleGraph.Walk x u, y ∉ p.support} := by rfl

@[simp, grind =] lemma mem_nodeSubtree_iff {G : ClusterFactorGraph I V F} {x y u : V ⊕ F} :
    u ∈ G.nodeSubtree x y ↔ ∃ p : G.toSimpleGraph.Walk x u, y ∉ p.support := by rfl

/-- Combined variable scope of `v` and all nodes in `G.nodeSubtree (Sum.inr f) (Sum.inl v)`. -/
def subtreeScope (G : ClusterFactorGraph I V F) (f : F) (v : V) : Set I :=
  G.varScope v ∪ ⋃ u ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v), G.nodeScope u

lemma subtreeScope_def (G : ClusterFactorGraph I V F) (f : F) (v : V) :
    G.subtreeScope f v =
      G.varScope v ∪ ⋃ u ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v), G.nodeScope u := by rfl

/-- Every factor node in `G.nodeSubtree (Sum.inr f) (Sum.inl v)` has scope contained in
`G.subtreeScope f v`. -/
lemma factorScope_subset_subtreeScope {G : ClusterFactorGraph I V F} {f h : F} {v : V}
    (hh : Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)) :
    G.factorScope h ⊆ G.subtreeScope f v :=
  fun _ hi ↦ Or.inr (Set.mem_biUnion hh hi)

end ClusterFactorGraph
end ClusterFactorGraphs

/-! ### 3. Potentials, Discounted & Undiscounted Sum-Product, and Cluster Beliefs -/

section MessagesAndUpdates
variable {I V F : Type*} {α : I → Type*}

/-- Family of local factor potentials
$\varphi_f : \mathrm{ScopedCfg}\,\alpha\,(r(f)) \to \mathbb{R}$. -/
abbrev FactorPotential (G : ClusterFactorGraph I V F) (α : I → Type*) : Type _ :=
  ∀ f : F, ScopedCfg α (G.factorScope f) → ℝ

/-- Family of factor-to-variable messages
$m_{f \to v} : \mathrm{ScopedCfg}\,\alpha\,(S_v) \to \mathbb{R}$. -/
abbrev FactorMessage (G : ClusterFactorGraph I V F) (α : I → Type*) : Type _ :=
  F → ∀ v : V, ScopedCfg α (G.varScope v) → ℝ

/-- Global unnormalized factor-graph weight $\prod_{f \in F} \varphi_f(z|_{r(f)})$. -/
noncomputable def globalFactorWeight [Fintype F] (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) (z : ∀ i : I, α i) : ℝ :=
  ∏ f : F, φ f (restrictCfg (G.factorScope f) z)

lemma globalFactorWeight_def [Fintype F] (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) :
    globalFactorWeight G φ = fun z ↦ ∏ f : F, φ f (restrictCfg (G.factorScope f) z) := by rfl

@[simp, grind =] lemma globalFactorWeight_apply [Fintype F] (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) (z : ∀ i : I, α i) :
    globalFactorWeight G φ z = ∏ f : F, φ f (restrictCfg (G.factorScope f) z) := by rfl

/-- Nonnegative factor potentials yield a nonnegative global factor weight. -/
lemma globalFactorWeight_nonneg [Fintype F] {G : ClusterFactorGraph I V F}
    {φ : FactorPotential G α} (hφ : ∀ f zf, 0 ≤ φ f zf) (z : ∀ i : I, α i) :
    0 ≤ globalFactorWeight G φ z := by
  rw [globalFactorWeight_apply]; exact Finset.prod_nonneg fun f _ ↦ hφ f _

/-- Normalizes a finite table $w : D \to \mathbb{R}$ by dividing by its total sum $\sum_y w(y)$. -/
noncomputable def normalizeTable {D : Type*} [Fintype D] (w : D → ℝ) (x : D) : ℝ :=
  w x / ∑ y : D, w y

lemma normalizeTable_def {D : Type*} [Fintype D] (w : D → ℝ) :
    normalizeTable w = fun x ↦ w x / ∑ y : D, w y := by rfl

@[simp, grind =] lemma normalizeTable_apply {D : Type*} [Fintype D] (w : D → ℝ) (x : D) :
    normalizeTable w x = w x / ∑ y : D, w y := by rfl

/-- Normalizing a nonnegative table with strictly positive sum yields a probability distribution. -/
theorem isProbDist_normalizeTable {D : Type*} [Fintype D] {w : D → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : 0 < ∑ y : D, w y) : IsProbDist (normalizeTable w) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ by rw [normalizeTable_apply]; exact div_nonneg (hw x) hsum.le, ?_⟩
  simp_rw [normalizeTable_apply, ← Finset.sum_div]; exact div_self hsum.ne'

/-- `normalizeTable` is invariant under nonzero scalar multiplication. -/
@[simp, grind =] theorem normalizeTable_smul_of_ne_zero {D : Type*} [Fintype D] {c : ℝ}
    (hc : c ≠ 0) (w : D → ℝ) : normalizeTable (c • w) = normalizeTable w := by
  ext x; simp only [normalizeTable_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left (w x) (∑ y : D, w y) hc

/-- All-ones initial factor-to-variable message table $m^{(0)}_{f \to v}(z_v) = 1$. -/
def unitFactorMessage {G : ClusterFactorGraph I V F} : FactorMessage G α := fun _ _ _ ↦ 1

lemma unitFactorMessage_def {G : ClusterFactorGraph I V F} :
    (unitFactorMessage : FactorMessage G α) = fun _ _ _ ↦ 1 := by rfl

@[simp, grind =] lemma unitFactorMessage_apply {G : ClusterFactorGraph I V F} (f : F) (v : V)
    (zv : ScopedCfg α (G.varScope v)) :
    (unitFactorMessage : FactorMessage G α) f v zv = 1 := by rfl

section LazyUpdates
variable [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]

/-- Unnormalized discounted lazy factor-to-variable update with exponent $\eta \in \mathbb{R}$. -/
noncomputable def rawDiscountedBPStep (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (η : ℝ) (m : FactorMessage G α) (f : F) (v : V) (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical
  exact ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
    φ f (glueCfg zv zRest) *
      ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
        ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
          (m g v'.val (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
            (glueCfg zv zRest))) ^ η

lemma rawDiscountedBPStep_def (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (η : ℝ)
    (m : FactorMessage G α) (f : F) (v : V)
    [iZ : Fintype (ScopedCfg α (G.factorScope f \ G.varScope v))]
    [iV : Fintype {v' : V // G.adj f v' ∧ v' ≠ v}] [DecidableRel G.adj]
    [DecidablePred (· ≠ f)] (zv : ScopedCfg α (G.varScope v)) :
    rawDiscountedBPStep G φ η m f v zv =
      ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
        φ f (glueCfg zv zRest) *
          ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
            ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
              (m g v'.val (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
                (glueCfg zv zRest))) ^ η := by
  dsimp only [rawDiscountedBPStep]
  refine (congrArg (fun inst ↦ @Finset.sum _ ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iZ)).trans (Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·) ?_)
  refine (congrArg (fun inst ↦ @Finset.prod _ ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iV)).trans (Finset.prod_congr rfl fun _ _ ↦ ?_)
  exact Finset.prod_congr (by ext g; simp) fun _ _ ↦ rfl

/-- Normalized discounted lazy factor-to-variable update $\mathrm{BP}(\eta)$. -/
noncomputable def discountedBPStep (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (η : ℝ) (m : FactorMessage G α) (f : F) (v : V) (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical exact normalizeTable (rawDiscountedBPStep G φ η m f v) zv

lemma discountedBPStep_def (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (η : ℝ)
    (m : FactorMessage G α) (f : F) (v : V) [iS : Fintype (ScopedCfg α (G.varScope v))] :
    discountedBPStep G φ η m f v = normalizeTable (rawDiscountedBPStep G φ η m f v) := by
  ext zv; dsimp only [discountedBPStep]
  exact congrArg (fun inst ↦ @normalizeTable _ inst (rawDiscountedBPStep G φ η m f v) zv)
    (Subsingleton.elim _ iS)

@[simp, grind =] lemma discountedBPStep_apply (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) (η : ℝ) (m : FactorMessage G α) (f : F) (v : V)
    [Fintype (ScopedCfg α (G.varScope v))] (zv : ScopedCfg α (G.varScope v)) :
    discountedBPStep G φ η m f v zv = normalizeTable (rawDiscountedBPStep G φ η m f v) zv :=
  congrFun (discountedBPStep_def G φ η m f v) zv

/-- Positive edgewise rescaling of nonnegative messages leaves `discountedBPStep` invariant. -/
theorem discountedBPStep_smul_of_pos (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (η : ℝ) {m : FactorMessage G α} (hm : ∀ g v' z, 0 ≤ m g v' z) {c : F → V → ℝ}
    (hc : ∀ g v', 0 < c g v') (f : F) (v : V) :
    discountedBPStep G φ η (fun g v' ↦ c g v' • m g v') f v =
      discountedBPStep G φ η m f v := by
  classical
  let C : ℝ := ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
    ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f, (c g v'.val) ^ η
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v' _ ↦
    Finset.prod_ne_zero_iff.mpr fun g _ ↦ (Real.rpow_pos_of_pos (hc g v'.val) η).ne'
  have hraw : rawDiscountedBPStep G φ η (fun g v' ↦ c g v' • m g v') f v =
      C • rawDiscountedBPStep G φ η m f v := by
    ext zv; rw [rawDiscountedBPStep_def, Pi.smul_apply, smul_eq_mul, rawDiscountedBPStep_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun zRest _ ↦ ?_
    simp_rw [Pi.smul_apply, smul_eq_mul]
    have hprod :
        (∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
          ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
            (c g v'.val * m g v'.val (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
              (glueCfg zv zRest))) ^ η) =
        C * ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
          ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
            (m g v'.val (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
              (glueCfg zv zRest))) ^ η := by
      dsimp only [C]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v' _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun g _ ↦ Real.mul_rpow (hc g v'.val).le (hm g v'.val _)
    rw [hprod]; ring
  rw [discountedBPStep_def, discountedBPStep_def, hraw, normalizeTable_smul_of_ne_zero hC]

/-- Unnormalized undiscounted ($\eta = 1$) lazy sum-product factor-to-variable update. -/
noncomputable def rawSumProductFactorStep (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) (m : FactorMessage G α) (f : F) (v : V)
    (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical
  exact ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
    φ f (glueCfg zv zRest) *
      ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
        ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
          m g v'.val (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
              (glueCfg zv zRest))

lemma rawSumProductFactorStep_def (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (m : FactorMessage G α) (f : F) (v : V)
    [iZ : Fintype (ScopedCfg α (G.factorScope f \ G.varScope v))]
    [iV : Fintype {v' : V // G.adj f v' ∧ v' ≠ v}] [DecidableRel G.adj]
    [DecidablePred (· ≠ f)] (zv : ScopedCfg α (G.varScope v)) :
    rawSumProductFactorStep G φ m f v zv =
      ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
        φ f (glueCfg zv zRest) *
          ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
            ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
              m g v'.val (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
                (glueCfg zv zRest)) := by
  dsimp only [rawSumProductFactorStep]
  refine (congrArg (fun inst ↦ @Finset.sum _ ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iZ)).trans (Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·) ?_)
  refine (congrArg (fun inst ↦ @Finset.prod _ ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iV)).trans (Finset.prod_congr rfl fun _ _ ↦ ?_)
  exact Finset.prod_congr (by ext g; simp) fun _ _ ↦ rfl

/-- Normalized undiscounted ($\eta = 1$) lazy sum-product factor-to-variable update. -/
noncomputable def sumProductFactorStep (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (m : FactorMessage G α) (f : F) (v : V) (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical exact normalizeTable (rawSumProductFactorStep G φ m f v) zv

lemma sumProductFactorStep_def (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (m : FactorMessage G α) (f : F) (v : V) [iS : Fintype (ScopedCfg α (G.varScope v))] :
    sumProductFactorStep G φ m f v = normalizeTable (rawSumProductFactorStep G φ m f v) := by
  ext zv; dsimp only [sumProductFactorStep]
  exact congrArg (fun inst ↦ @normalizeTable _ inst (rawSumProductFactorStep G φ m f v) zv)
    (Subsingleton.elim _ iS)

@[simp, grind =] lemma sumProductFactorStep_apply (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) (m : FactorMessage G α) (f : F) (v : V)
    [Fintype (ScopedCfg α (G.varScope v))] (zv : ScopedCfg α (G.varScope v)) :
    sumProductFactorStep G φ m f v zv = normalizeTable (rawSumProductFactorStep G φ m f v) zv :=
  congrFun (sumProductFactorStep_def G φ m f v) zv

/-- At $\eta = 1$, `rawDiscountedBPStep` coincides with `rawSumProductFactorStep`. -/
@[simp, grind =] theorem rawDiscountedBPStep_one (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) (m : FactorMessage G α) :
    rawDiscountedBPStep G φ 1 m = rawSumProductFactorStep G φ m := by
  classical ext f v zv; rw [rawDiscountedBPStep_def, rawSumProductFactorStep_def]
  simp [Real.rpow_one]

/-- At $\eta = 1$, `discountedBPStep` coincides with `sumProductFactorStep`. -/
@[simp, grind =] theorem discountedBPStep_one (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) (m : FactorMessage G α) :
    discountedBPStep G φ 1 m = sumProductFactorStep G φ m := by
  classical ext f v zv; simp [discountedBPStep_apply, sumProductFactorStep_apply]

/-- At $\eta = 0$, `rawDiscountedBPStep` reduces to the local factor marginal over
$r(f) \setminus S_v$. -/
@[simp, grind =] theorem rawDiscountedBPStep_zero (G : ClusterFactorGraph I V F)
    (φ : FactorPotential G α) (m : FactorMessage G α) (f : F) (v : V)
    [iZ : Fintype (ScopedCfg α (G.factorScope f \ G.varScope v))]
    (zv : ScopedCfg α (G.varScope v)) :
    rawDiscountedBPStep G φ 0 m f v zv =
      ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v), φ f (glueCfg zv zRest) := by
  classical rw [rawDiscountedBPStep_def]
  simp only [Real.rpow_zero, Finset.prod_const_one, mul_one]

end LazyUpdates

section TwoStageAndBeliefs

/-- Unnormalized variable-to-factor message
$\prod_{g \in N(v) \setminus \{f\}} m_{g \to v}(z_v)$. -/
noncomputable def rawVarToFactorMsg [Fintype F] (G : ClusterFactorGraph I V F)
    (m : FactorMessage G α) (v : V) (f : F) (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical exact ∏ g ∈ Finset.univ with G.adj g v ∧ g ≠ f, m g v zv

lemma rawVarToFactorMsg_def [Fintype F] (G : ClusterFactorGraph I V F) [DecidableRel G.adj]
    [∀ f : F, DecidablePred (· ≠ f)] (m : FactorMessage G α) :
    rawVarToFactorMsg G m =
      fun v f zv ↦ ∏ g ∈ Finset.univ with G.adj g v ∧ g ≠ f, m g v zv := by
  ext v f zv; dsimp only [rawVarToFactorMsg]; exact Finset.prod_congr (by ext g; simp) fun _ _ ↦ rfl

@[simp, grind =] lemma rawVarToFactorMsg_apply [Fintype F] (G : ClusterFactorGraph I V F)
    [DecidableRel G.adj] (m : FactorMessage G α) (v : V) (f : F) [DecidablePred (· ≠ f)]
    (zv : ScopedCfg α (G.varScope v)) :
    rawVarToFactorMsg G m v f zv = ∏ g ∈ Finset.univ with G.adj g v ∧ g ≠ f, m g v zv := by
  dsimp only [rawVarToFactorMsg]; exact Finset.prod_congr (by ext g; simp) fun _ _ ↦ rfl

/-- Normalized variable-to-factor message table. -/
noncomputable def varToFactorMsg [Fintype I] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (m : FactorMessage G α) (v : V) (f : F)
    (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical exact normalizeTable (rawVarToFactorMsg G m v f) zv

lemma varToFactorMsg_def [Fintype I] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (m : FactorMessage G α) (v : V) (f : F)
    [iS : Fintype (ScopedCfg α (G.varScope v))] :
    varToFactorMsg G m v f = normalizeTable (rawVarToFactorMsg G m v f) := by
  ext zv; dsimp only [varToFactorMsg]
  exact congrArg (fun inst ↦ @normalizeTable _ inst (rawVarToFactorMsg G m v f) zv)
    (Subsingleton.elim _ iS)

@[simp, grind =] lemma varToFactorMsg_apply [Fintype I] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (m : FactorMessage G α) (v : V) (f : F)
    [Fintype (ScopedCfg α (G.varScope v))] (zv : ScopedCfg α (G.varScope v)) :
    varToFactorMsg G m v f zv = normalizeTable (rawVarToFactorMsg G m v f) zv :=
  congrFun (varToFactorMsg_def G m v f) zv

/-- Unnormalized two-stage factor-to-variable update from variable-to-factor messages `n`. -/
noncomputable def rawTwoStageFactorStep [Fintype I] [Fintype V] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (n : ∀ v : V, F → ScopedCfg α (G.varScope v) → ℝ) (f : F) (v : V)
    (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical
  exact ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
    φ f (glueCfg zv zRest) *
      ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
        n v'.val f (subRestrictCfg (G.varScope_subset_factorScope v'.property.1) (glueCfg zv zRest))

lemma rawTwoStageFactorStep_def [Fintype I] [Fintype V] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (n : ∀ v : V, F → ScopedCfg α (G.varScope v) → ℝ) (f : F) (v : V)
    [iZ : Fintype (ScopedCfg α (G.factorScope f \ G.varScope v))]
    [iV : Fintype {v' : V // G.adj f v' ∧ v' ≠ v}] (zv : ScopedCfg α (G.varScope v)) :
    rawTwoStageFactorStep G φ n f v zv =
      ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
        φ f (glueCfg zv zRest) *
          ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
            n v'.val f (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
              (glueCfg zv zRest)) := by
  dsimp only [rawTwoStageFactorStep]
  refine (congrArg (fun inst ↦ @Finset.sum _ ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iZ)).trans (Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·) ?_)
  exact congrArg (fun inst ↦ @Finset.prod _ ℝ _ (@Finset.univ _ inst) _) (Subsingleton.elim _ iV)

/-- Normalized two-stage factor-to-variable update from variable-to-factor messages `n`. -/
noncomputable def twoStageFactorStep [Fintype I] [Fintype V] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (n : ∀ v : V, F → ScopedCfg α (G.varScope v) → ℝ) (f : F) (v : V)
    (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical exact normalizeTable (rawTwoStageFactorStep G φ n f v) zv

lemma twoStageFactorStep_def [Fintype I] [Fintype V] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (n : ∀ v : V, F → ScopedCfg α (G.varScope v) → ℝ) (f : F) (v : V)
    [iS : Fintype (ScopedCfg α (G.varScope v))] :
    twoStageFactorStep G φ n f v = normalizeTable (rawTwoStageFactorStep G φ n f v) := by
  ext zv; dsimp only [twoStageFactorStep]
  exact congrArg (fun inst ↦ @normalizeTable _ inst (rawTwoStageFactorStep G φ n f v) zv)
    (Subsingleton.elim _ iS)

@[simp, grind =] lemma twoStageFactorStep_apply [Fintype I] [Fintype V] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (n : ∀ v : V, F → ScopedCfg α (G.varScope v) → ℝ) (f : F) (v : V)
    [Fintype (ScopedCfg α (G.varScope v))] (zv : ScopedCfg α (G.varScope v)) :
    twoStageFactorStep G φ n f v zv = normalizeTable (rawTwoStageFactorStep G φ n f v) zv :=
  congrFun (twoStageFactorStep_def G φ n f v) zv

/-- Whenever every incoming variable-to-factor normalizing sum is nonzero, the normalized two-stage
update using `varToFactorMsg G m` equals the lazy update `sumProductFactorStep G φ m`. -/
theorem twoStageFactorStep_varToFactorMsg_eq [Fintype I] [Fintype V] [Fintype F]
    [∀ i, Fintype (α i)] (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (m : FactorMessage G α) (f : F) (v : V)
    [∀ v' : V, Fintype (ScopedCfg α (G.varScope v'))]
    (hZ : ∀ v' : V, G.adj f v' → v' ≠ v →
      ∑ z' : ScopedCfg α (G.varScope v'), rawVarToFactorMsg G m v' f z' ≠ 0) :
    twoStageFactorStep G φ (varToFactorMsg G m) f v = sumProductFactorStep G φ m f v := by
  classical
  let c : ℝ := ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
    (∑ z' : ScopedCfg α (G.varScope v'.val), rawVarToFactorMsg G m v'.val f z')⁻¹
  have hc : c ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v' _ ↦ inv_ne_zero (hZ v'.val v'.property.1 v'.property.2)
  have hraw : rawTwoStageFactorStep G φ (varToFactorMsg G m) f v =
      c • rawSumProductFactorStep G φ m f v := by
    ext zv; rw [rawTwoStageFactorStep_def, Pi.smul_apply, smul_eq_mul, rawSumProductFactorStep_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun zRest _ ↦ ?_
    simp_rw [varToFactorMsg_apply, normalizeTable_apply, div_eq_inv_mul, Finset.prod_mul_distrib]
    have hprod :
        (∏ x : {v' : V // G.adj f v' ∧ v' ≠ v},
          rawVarToFactorMsg G m x.val f
            (subRestrictCfg (G.varScope_subset_factorScope x.property.1) (glueCfg zv zRest))) =
        ∏ x : {v' : V // G.adj f v' ∧ v' ≠ v},
          ∏ g ∈ Finset.univ with G.adj g x.val ∧ g ≠ f,
            m g x.val (subRestrictCfg (G.varScope_subset_factorScope x.property.1)
                (glueCfg zv zRest)) :=
      Finset.prod_congr rfl fun x _ ↦ rawVarToFactorMsg_apply G m x.val f _
    have hc_eq :
        (∏ x : {v' : V // G.adj f v' ∧ v' ≠ v},
          (∑ z' : ScopedCfg α (G.varScope x.val), rawVarToFactorMsg G m x.val f z')⁻¹) = c := rfl
    rw [hprod, hc_eq]; ring
  rw [twoStageFactorStep_def, sumProductFactorStep_def, hraw, normalizeTable_smul_of_ne_zero hc]

/-- Unnormalized variable-cluster belief $\prod_{f : \mathrm{adj}\, f\, v} m_{f \to v}(z_v)$. -/
noncomputable def rawClusterBelief [Fintype F] (G : ClusterFactorGraph I V F)
    (m : FactorMessage G α) (v : V) (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical exact ∏ f ∈ Finset.univ with G.adj f v, m f v zv

lemma rawClusterBelief_def [Fintype F] (G : ClusterFactorGraph I V F) [DecidableRel G.adj]
    (m : FactorMessage G α) :
    rawClusterBelief G m = fun v zv ↦ ∏ f ∈ Finset.univ with G.adj f v, m f v zv := by
  ext v zv; dsimp only [rawClusterBelief]; exact Finset.prod_congr (by ext f; simp) fun _ _ ↦ rfl

@[simp, grind =] lemma rawClusterBelief_apply [Fintype F] (G : ClusterFactorGraph I V F)
    [DecidableRel G.adj] (m : FactorMessage G α) (v : V) (zv : ScopedCfg α (G.varScope v)) :
    rawClusterBelief G m v zv = ∏ f ∈ Finset.univ with G.adj f v, m f v zv :=
  congrFun (congrFun (rawClusterBelief_def G m) v) zv

/-- Normalized variable-cluster belief on `ScopedCfg α (G.varScope v)`. -/
noncomputable def clusterBelief [Fintype I] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (m : FactorMessage G α) (v : V)
    (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical exact normalizeTable (rawClusterBelief G m v) zv

lemma clusterBelief_def [Fintype I] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (m : FactorMessage G α) (v : V)
    [iS : Fintype (ScopedCfg α (G.varScope v))] :
    clusterBelief G m v = normalizeTable (rawClusterBelief G m v) := by
  ext zv; dsimp only [clusterBelief]
  exact congrArg (fun inst ↦ @normalizeTable _ inst (rawClusterBelief G m v) zv)
    (Subsingleton.elim _ iS)

@[simp, grind =] lemma clusterBelief_apply [Fintype I] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (m : FactorMessage G α) (v : V)
    [Fintype (ScopedCfg α (G.varScope v))] (zv : ScopedCfg α (G.varScope v)) :
    clusterBelief G m v zv = normalizeTable (rawClusterBelief G m v) zv :=
  congrFun (clusterBelief_def G m v) zv

end TwoStageAndBeliefs
end MessagesAndUpdates

/-! ### 4. Concrete Disjoint-Neighbor and Exponent-Sensitivity Witness -/

section DiscountedWitness

/-- Two-variable, two-factor chain factor graph on `I = Fin 2` with singleton scopes
`varScope v = {v}`, pairwise factor `0` incident to both clusters, and unary factor `1` incident
to cluster `1`. -/
def chainFactorGraph : ClusterFactorGraph (Fin 2) (Fin 2) (Fin 2) where
  edges := {p | p.1 = 0 ∨ (p.1 = 1 ∧ p.2 = 1)}
  varScope v := {v}

@[simp] private lemma chainFactorGraph_adj {f v : Fin 2} :
    chainFactorGraph.adj f v ↔ f = 0 ∨ (f = 1 ∧ v = 1) := Iff.rfl

@[simp] private lemma chainFactorGraph_varScope (v : Fin 2) :
    chainFactorGraph.varScope v = {v} := rfl

/-- `chainFactorGraph` satisfies `HasDisjointFactorNeighbors` since distinct singleton scopes are
disjoint. -/
theorem hasDisjointFactorNeighbors_chainFactorGraph :
    chainFactorGraph.HasDisjointFactorNeighbors := by
  rw [ClusterFactorGraph.hasDisjointFactorNeighbors_iff]
  intro _ _ _ _ _ huv
  exact Set.disjoint_singleton.mpr huv

/-- Concrete strictly positive factor potential on `chainFactorGraph`: symmetric coupling `(2, 1)`
on factor `0` and unary bias `(3, 1)` on factor `1`. -/
noncomputable def chainFactorPotential :
    FactorPotential chainFactorGraph (fun _ : Fin 2 ↦ Bool) :=
  fun f zf ↦
    if hf : f = 0 then
      if zf ⟨0, by simp [hf]⟩ == zf ⟨1, by simp [hf]⟩ then 2 else 1
    else
      if zf ⟨1, by fin_cases f <;> simp⟩ then 3 else 1

/-- Two-step discounted belief propagation on `chainFactorGraph` from `unitFactorMessage` yields
`1 / 2` at `η = 0` versus `7 / 12` at `η = 1`, witnessing genuine exponent dependence. -/
theorem discountedBPStep_iterate_two_zero_ne_one_chainFactorGraph :
    let zvTrue : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 0) := fun _ ↦ true
    ((discountedBPStep chainFactorGraph chainFactorPotential 0)^[2] unitFactorMessage)
        0 0 zvTrue ≠
      ((discountedBPStep chainFactorGraph chainFactorPotential 1)^[2] unitFactorMessage)
        0 0 zvTrue := by
  classical
  intro zvTrue
  have hmem0 : (0 : Fin 2) ∈ chainFactorGraph.varScope 0 := by simp
  have hmem1 : (1 : Fin 2) ∈ chainFactorGraph.varScope 1 := by simp
  have hmem1_diff : (1 : Fin 2) ∈
      chainFactorGraph.factorScope 0 \ chainFactorGraph.varScope 0 := by simp
  let e0 : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 0) ≃ Bool :=
    { toFun := fun z ↦ z ⟨0, hmem0⟩
      invFun := fun b _ ↦ b
      left_inv := fun z ↦ by ext ⟨i, hi⟩; cases Set.mem_singleton_iff.mp hi; rfl
      right_inv := fun _ ↦ rfl }
  let eRest0 : ScopedCfg (fun _ : Fin 2 ↦ Bool)
      (chainFactorGraph.factorScope 0 \ chainFactorGraph.varScope 0) ≃ Bool :=
    { toFun := fun z ↦ z ⟨1, hmem1_diff⟩
      invFun := fun b _ ↦ b
      left_inv := fun z ↦ by
        ext ⟨⟨i, hi2⟩, hi⟩
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact absurd (Set.mem_singleton (0 : Fin 2)) hi.2
        · rfl
      right_inv := fun _ ↦ rfl }
  have hnot0 : (1 : Fin 2) ∉ chainFactorGraph.varScope 0 := by simp
  have hpot0 (zv : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 0)) (b : Bool) :
      chainFactorPotential 0 (glueCfg zv (eRest0.symm b)) =
        if (zv ⟨0, hmem0⟩ == b) = true then 2 else 1 := by
    change (if hf : (0 : Fin 2) = 0 then _ else _) = _
    simp only [↓reduceDIte, glueCfg_mem, glueCfg_notMem, hmem0, hnot0, not_false_eq_true]
    rfl
  have hraw0 (m : FactorMessage chainFactorGraph (fun _ : Fin 2 ↦ Bool))
      (zv : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 0)) :
      rawDiscountedBPStep chainFactorGraph chainFactorPotential 0 m 0 0 zv = 3 := by
    rw [rawDiscountedBPStep_zero, ← eRest0.symm.sum_comp, Fintype.sum_bool,
      hpot0 zv true, hpot0 zv false]
    cases zv ⟨0, hmem0⟩ <;> norm_num
  have hlhs : ((discountedBPStep chainFactorGraph chainFactorPotential 0)^[2] unitFactorMessage)
      0 0 zvTrue = 1 / 2 := by
    rw [Function.iterate_succ_apply', discountedBPStep_apply, normalizeTable_apply,
      ← e0.symm.sum_comp, Fintype.sum_bool, hraw0, hraw0, hraw0]
    norm_num
  let m1 := sumProductFactorStep chainFactorGraph chainFactorPotential unitFactorMessage
  have hdiff1 : chainFactorGraph.factorScope 1 \ chainFactorGraph.varScope 1 = ∅ := by
    ext ⟨i, hi2⟩; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp
    · simp
  have hm1_raw (z1 : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 1)) :
      rawSumProductFactorStep chainFactorGraph chainFactorPotential unitFactorMessage 1 1 z1 =
        if z1 ⟨1, hmem1⟩ = true then 3 else 1 := by
    rw [rawSumProductFactorStep_def]
    let u1 : Unique (ScopedCfg (fun _ : Fin 2 ↦ Bool)
        (chainFactorGraph.factorScope 1 \ chainFactorGraph.varScope 1)) :=
      { default := fun i ↦ False.elim (Set.notMem_empty i.val (hdiff1 ▸ i.property))
        uniq := fun _ ↦ funext fun i ↦ False.elim (Set.notMem_empty i.val (hdiff1 ▸ i.property)) }
    rw [@Fintype.sum_unique _ _ _ _ u1]
    simp only [unitFactorMessage_apply, Finset.prod_const_one, mul_one]
    change (if hf : (1 : Fin 2) = 0 then _ else _) = _
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [h10, ↓reduceDIte, glueCfg_mem, hmem1]
  let e1 : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 1) ≃ Bool :=
    { toFun := fun z ↦ z ⟨1, hmem1⟩
      invFun := fun b _ ↦ b
      left_inv := fun z ↦ by ext ⟨i, hi⟩; cases Set.mem_singleton_iff.mp hi; rfl
      right_inv := fun _ ↦ rfl }
  have hm1_sum : ∑ z1 : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 1),
      rawSumProductFactorStep chainFactorGraph chainFactorPotential unitFactorMessage 1 1 z1 =
        4 := by
    rw [← e1.symm.sum_comp, Fintype.sum_bool, hm1_raw, hm1_raw]
    change (if true = true then (3 : ℝ) else 1) + (if false = true then 3 else 1) = 4
    norm_num
  have hm1 (z1 : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 1)) :
      m1 1 1 z1 = (if z1 ⟨1, hmem1⟩ = true then 3 else 1) / 4 := by
    dsimp only [m1]; rw [sumProductFactorStep_apply, normalizeTable_apply, hm1_sum, hm1_raw]
  have hraw1 (zv : ScopedCfg (fun _ : Fin 2 ↦ Bool) (chainFactorGraph.varScope 0)) :
      rawSumProductFactorStep chainFactorGraph chainFactorPotential m1 0 0 zv =
        if zv ⟨0, hmem0⟩ = true then 7 / 4 else 5 / 4 := by
    rw [rawSumProductFactorStep_def, ← eRest0.symm.sum_comp, Fintype.sum_bool]
    have hprod (b : Bool) :
        (∏ v' : {v' : Fin 2 // chainFactorGraph.adj 0 v' ∧ v' ≠ 0},
          ∏ g ∈ Finset.univ with chainFactorGraph.adj g v'.val ∧ g ≠ 0,
            m1 g v'.val (subRestrictCfg (chainFactorGraph.varScope_subset_factorScope v'.property.1)
              (glueCfg zv (eRest0.symm b)))) = (if b = true then 3 else 1) / 4 := by
      let hv_uniq : Unique {v' : Fin 2 // chainFactorGraph.adj 0 v' ∧ v' ≠ 0} :=
        { default := ⟨1, Or.inl rfl, by decide⟩
          uniq := fun ⟨⟨v', hv2⟩, _, hne⟩ ↦ Subtype.ext <| by
            obtain rfl | rfl : v' = 0 ∨ v' = 1 := by omega
            · exact absurd rfl hne
            · rfl }
      rw [@Fintype.prod_unique _ _ _ _ hv_uniq]
      change (∏ g ∈ Finset.univ with chainFactorGraph.adj g 1 ∧ g ≠ 0,
        m1 g 1 (subRestrictCfg (chainFactorGraph.varScope_subset_factorScope (Or.inl rfl))
          (glueCfg zv (eRest0.symm b)))) = _
      have hfilt : (Finset.univ.filter fun g : Fin 2 ↦ chainFactorGraph.adj g 1 ∧ g ≠ 0) =
          {1} := by
        ext ⟨g, hg2⟩; (obtain rfl | rfl : g = 0 ∨ g = 1 := by omega) <;> simp
      rw [hfilt, Finset.prod_singleton, hm1, subRestrictCfg_apply]
      simp only [glueCfg_notMem, hnot0, not_false_eq_true]
      rfl
    rw [hprod true, hprod false, hpot0 zv true, hpot0 zv false]
    cases zv ⟨0, hmem0⟩ <;> norm_num
  have hstep1 : discountedBPStep chainFactorGraph chainFactorPotential 1 =
      sumProductFactorStep chainFactorGraph chainFactorPotential :=
    funext (discountedBPStep_one _ _)
  have hrhs : ((discountedBPStep chainFactorGraph chainFactorPotential 1)^[2] unitFactorMessage)
      0 0 zvTrue = 7 / 12 := by
    rw [hstep1, Function.iterate_succ_apply', Function.iterate_one,
      sumProductFactorStep_apply, normalizeTable_apply, ← e0.symm.sum_comp, Fintype.sum_bool,
      hraw1, hraw1, hraw1]
    change (if true = true then (7 : ℝ) / 4 else 5 / 4) /
      ((if true = true then 7 / 4 else 5 / 4) + (if false = true then 7 / 4 else 5 / 4)) = 7 / 12
    norm_num
  rw [hlhs, hrhs]; norm_num

end DiscountedWitness

end ProbabilityTheory
