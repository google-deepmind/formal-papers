module

public import PaperLib.Probability.GraphicalModel.DSeparation
public import PaperLib.Probability.GraphicalModel.HammersleyClifford

/-!
# Bayesian Networks, Chain-Rule Factorization, and Lauritzen–Verma–Pearl Equivalence
Discrete Bayesian networks over finite acyclic directed graphs (`Digraph V`), uniting topological
orderings, conditional probability tables, directed Markov properties, ancestral marginalization,
moralization, Lauritzen–Verma–Pearl 4-way equivalence, and Bernstein's XOR collider activation.

## Main declarations
- `Digraph.IsTopologicalOrdering`, `Digraph.IsLoopless.isTopologicalOrdering_iff_adj_imp_lt`,
  `Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering`,
  `Digraph.IsAcyclic.exists_isTopologicalOrdering`,
  `Digraph.IsTopologicalOrdering.isAncestral_prefix`,
  `Digraph.IsTopologicalOrdering.inNeighborSet_subset_prefix`,
  `Digraph.IsTopologicalOrdering.prefix_subset_nonDescendants`
- `ProbabilityTheory.IsCondProbTableFamily`, `ProbabilityTheory.bayesianJointDist`,
  `ProbabilityTheory.HasBayesianFactorization`, `ProbabilityTheory.IsDirectedGlobalMarkov`,
  `ProbabilityTheory.IsDirectedLocalMarkov`, `ProbabilityTheory.IsOrderedMarkov`,
  `ProbabilityTheory.isDirectedGlobalMarkov_blockCondIndep_iff_forall_dSeparated`,
  `ProbabilityTheory.isDirectedGlobalMarkov_configCondIndep_iff_forall_dSeparated`
- `ProbabilityTheory.cylinderMarginal_bayesianJointDist_of_isAncestral`,
  `ProbabilityTheory.isProbDist_bayesianJointDist`,
  `ProbabilityTheory.hasNonnegCliqueFactorization_moralGraph_bayesianJointDist`,
  `ProbabilityTheory.tfae_lauritzen_verma_pearl`,
  `ProbabilityTheory.hasBayesianFactorization_iff_isDirectedGlobalMarkov`,
  `ProbabilityTheory.hasBayesianFactorization_colliderDigraph_bernsteinXor`,
  `ProbabilityTheory.configCondIndep_colliderDigraph_bernsteinXor_empty`,
  `ProbabilityTheory.not_configCondIndep_colliderDigraph_bernsteinXor_singleton`,
  `ProbabilityTheory.exists_nontrivial_bayesianNetwork_witnesses`

## References

* Christo Kurisummoottil Thomas, Walid Saad, *Reliable Beamforming at Terahertz Bands: Are
  Causal Representations the Way Forward?*, arXiv:2303.08017 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section
open Function MeasureTheory Relation
open scoped BigOperators

namespace Digraph
section TopologicalOrdering
variable {V : Type*} [Fintype V]
/-- `σ : Fin (Fintype.card V) ≃ V` is a *topological ordering* of `D` when `i < j` excludes
`D.Adj (σ j) (σ i)`. -/
def IsTopologicalOrdering (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ ⦃i j : Fin (Fintype.card V)⦄, i < j → ¬ D.Adj (σ j) (σ i)

/-- Definitional equality for `Digraph.IsTopologicalOrdering`. -/
lemma isTopologicalOrdering_def (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) :
    D.IsTopologicalOrdering σ =
      ∀ ⦃i j : Fin (Fintype.card V)⦄, i < j → ¬ D.Adj (σ j) (σ i) := rfl

/-- Backward-edge exclusion characterization of `Digraph.IsTopologicalOrdering`. -/
@[simp, grind =] theorem isTopologicalOrdering_iff {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} :
    D.IsTopologicalOrdering σ ↔
      ∀ ⦃i j : Fin (Fintype.card V)⦄, i < j → ¬ D.Adj (σ j) (σ i) := .rfl

/-- Every bijection on `V` is a topological ordering of `⊥`. -/
theorem isTopologicalOrdering_bot (σ : Fin (Fintype.card V) ≃ V) :
    (⊥ : Digraph V).IsTopologicalOrdering σ := fun _ _ _ hadj ↦ hadj

/-- Topological orderings are downward closed under spanning subdigraph inclusion. -/
theorem IsTopologicalOrdering.anti {D₁ D₂ : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    (hle : D₁ ≤ D₂) (hσ : D₂.IsTopologicalOrdering σ) : D₁.IsTopologicalOrdering σ :=
  fun _ _ hij hadj ↦ hσ hij (hle hadj)

/-- `σ` is a topological ordering of `D` iff every arc weakly increases `σ.symm`. -/
theorem isTopologicalOrdering_iff_adj_imp_le {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V} :
    D.IsTopologicalOrdering σ ↔ ∀ ⦃u v : V⦄, D.Adj u v → σ.symm u ≤ σ.symm v :=
  ⟨fun hσ u v huv ↦ by by_contra! hlt; exact hσ hlt (by simpa using huv),
    fun h _ _ hij hadj ↦ not_le_of_gt hij (by simpa using h hadj)⟩

/-- Along a topological ordering `σ`, every arc `(u, v)` satisfies `σ.symm u ≤ σ.symm v`. -/
theorem IsTopologicalOrdering.symm_le_of_adj {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {u v : V} (huv : D.Adj u v) : σ.symm u ≤ σ.symm v :=
  isTopologicalOrdering_iff_adj_imp_le.mp hσ huv

/-- Along a topological ordering `σ`, reachability weakly increases `σ.symm`. -/
theorem IsTopologicalOrdering.symm_le_of_reflTransGen {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) {u v : V}
    (huv : ReflTransGen D.Adj u v) : σ.symm u ≤ σ.symm v := by
  induction huv with
  | refl => exact le_rfl
  | tail _ hxy ih => exact ih.trans (hσ.symm_le_of_adj hxy)

/-- On a loopless finite digraph `D`, `σ` is a topological ordering iff every arc strictly
increases `σ.symm`. -/
theorem IsLoopless.isTopologicalOrdering_iff_adj_imp_lt {D : Digraph V} (hD : D.IsLoopless)
    {σ : Fin (Fintype.card V) ≃ V} :
    D.IsTopologicalOrdering σ ↔ ∀ ⦃u v : V⦄, D.Adj u v → σ.symm u < σ.symm v := by
  rw [isTopologicalOrdering_iff_adj_imp_le]
  exact forall₂_congr fun u v ↦ imp_congr_right fun huv ↦
    ⟨fun hle ↦ lt_of_le_of_ne hle (σ.symm.injective.ne (hD.ne_of_adj huv)), le_of_lt⟩

/-- On an acyclic finite digraph `D`, `σ` is a topological ordering iff every arc strictly
increases `σ.symm`. -/
theorem IsAcyclic.isTopologicalOrdering_iff_adj_imp_lt {D : Digraph V} (hD : D.IsAcyclic)
    {σ : Fin (Fintype.card V) ≃ V} :
    D.IsTopologicalOrdering σ ↔ ∀ ⦃u v : V⦄, D.Adj u v → σ.symm u < σ.symm v :=
  hD.isLoopless.isTopologicalOrdering_iff_adj_imp_lt

/-- A finite digraph `D` is acyclic iff `D` is loopless and admits a topological ordering. -/
theorem isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering {D : Digraph V} :
    D.IsAcyclic ↔
      D.IsLoopless ∧ ∃ σ : Fin (Fintype.card V) ≃ V, D.IsTopologicalOrdering σ := by
  rw [isAcyclic_iff_exists_equiv_fin]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨fun v hv ↦ lt_irrefl _ (hτ hv), τ.symm, ?_⟩,
    fun ⟨hloop, σ, hσ⟩ ↦ ⟨σ.symm, hloop.isTopologicalOrdering_iff_adj_imp_lt.mp hσ⟩⟩
  rw [isTopologicalOrdering_iff_adj_imp_le]; intro _ _ huv; simpa using le_of_lt (hτ huv)

/-- On a loopless finite digraph `D`, `D` is acyclic iff `D` admits a topological ordering. -/
theorem IsLoopless.isAcyclic_iff_exists_isTopologicalOrdering {D : Digraph V} (hD : D.IsLoopless) :
    D.IsAcyclic ↔ ∃ σ : Fin (Fintype.card V) ≃ V, D.IsTopologicalOrdering σ := by
  rw [isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering, and_iff_right hD]

/-- Every finite acyclic digraph admits at least one topological ordering. -/
theorem IsAcyclic.exists_isTopologicalOrdering {D : Digraph V} (hD : D.IsAcyclic) :
    ∃ σ : Fin (Fintype.card V) ≃ V, D.IsTopologicalOrdering σ :=
  (isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering.mp hD).2

/-- Every strict prefix `{σ i | i < k}` of a topological ordering `σ` is ancestral in `D`. -/
theorem IsTopologicalOrdering.isAncestral_prefix {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) (k : Fin (Fintype.card V)) :
    D.IsAncestral {σ i | i < k} := by
  rw [isAncestral_iff]; rintro u _ huv ⟨i, hik, rfl⟩
  exact ⟨σ.symm u, lt_of_le_of_lt (by simpa using hσ.symm_le_of_adj huv) hik,
    σ.apply_symm_apply u⟩

/-- On a loopless digraph `D`, every parent of `σ k` lies in `{σ i | i < k}`. -/
theorem IsTopologicalOrdering.inNeighborSet_subset_prefix {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hD : D.IsLoopless) (hσ : D.IsTopologicalOrdering σ)
    (k : Fin (Fintype.card V)) :
    D.inNeighborSet (σ k) ⊆ {σ i | i < k} := fun u hu ↦
  ⟨σ.symm u, by
    simpa using (hD.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) (mem_inNeighborSet_iff.mp hu),
    σ.apply_symm_apply u⟩

/-- Along any topological ordering `σ` of `D`, `{σ i | i < k} ⊆ D.nonDescendants (σ k)`. -/
theorem IsTopologicalOrdering.prefix_subset_nonDescendants {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ)
    (k : Fin (Fintype.card V)) :
    {σ i | i < k} ⊆ D.nonDescendants (σ k) := by
  rintro _ ⟨i, hik, rfl⟩ hreach
  exact not_lt_of_ge (by simpa using hσ.symm_le_of_reflTransGen hreach) hik
end TopologicalOrdering
/-- Nontrivial positive and negative witnesses for `IsTopologicalOrdering` on `Fin 3`. -/
theorem isTopologicalOrdering_and_not_isTopologicalOrdering_colliderDigraph :
    (∃ σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3, colliderDigraph.IsTopologicalOrdering σ) ∧
      ∃ τ : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
        ¬ colliderDigraph.IsTopologicalOrdering τ := by
  let σ₀ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  refine ⟨⟨σ₀, ?_⟩, ?_⟩
  · rw [isAcyclic_colliderDigraph.isTopologicalOrdering_iff_adj_imp_lt]
    rintro u v ⟨rfl | rfl, rfl⟩ <;> decide
  · let τ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := σ₀.trans (Equiv.swap (0 : Fin 3) 2)
    exact ⟨τ, fun hτ ↦ hτ (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by decide) ⟨.inl rfl, rfl⟩⟩
end Digraph

namespace ProbabilityTheory

section BayesianDefinitions
variable {V : Type*} {α : V → Type*}
/-- A family `K` of *conditional probability tables* on `D` assigns a valid probability
distribution `K v u` on `α v` to every `v : V` and `u : ∀ w : D.inNeighborSet v, α w.1`. -/
def IsCondProbTableFamily [∀ v, Fintype (α v)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ) : Prop :=
  ∀ (v : V) (u : ∀ w : D.inNeighborSet v, α w.val), IsProbDist (K v u)

/-- Definitional equality for `IsCondProbTableFamily`. -/
lemma isCondProbTableFamily_def [∀ v, Fintype (α v)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ) :
    IsCondProbTableFamily D K =
      ∀ (v : V) (u : ∀ w : D.inNeighborSet v, α w.val), IsProbDist (K v u) := rfl

/-- Row-wise probability-distribution characterization of `IsCondProbTableFamily D K`. -/
@[simp, grind =] lemma isCondProbTableFamily_iff [∀ v, Fintype (α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ} :
    IsCondProbTableFamily D K ↔
      ∀ (v : V) (u : ∀ w : D.inNeighborSet v, α w.val), IsProbDist (K v u) := Iff.rfl

/-- Every entry `K v u a` of a conditional probability table family `K` is nonnegative. -/
lemma IsCondProbTableFamily.nonneg [∀ v, Fintype (α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (v : V) (u : ∀ w : D.inNeighborSet v, α w.val) (a : α v) :
    0 ≤ K v u a := (hK v u).nonneg a

/-- Each row `K v u` of a conditional probability table family `K` sums to `1` over `α v`. -/
lemma IsCondProbTableFamily.sum_eq_one [∀ v, Fintype (α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (v : V) (u : ∀ w : D.inNeighborSet v, α w.val) :
    ∑ a : α v, K v u a = 1 := (hK v u).sum_eq_one

/-- The *Bayesian joint distribution* `∏ v : V, K v (fun w ↦ x w.1) (x v)` over `D`. -/
def bayesianJointDist [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ) (x : ∀ v, α v) : ℝ :=
  ∏ v : V, K v (fun w ↦ x w.val) (x v)

/-- Definitional equality for `bayesianJointDist`. -/
lemma bayesianJointDist_def [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ) :
    bayesianJointDist D K = fun x ↦ ∏ v : V, K v (fun w ↦ x w.val) (x v) := rfl

/-- Pointwise evaluation of `bayesianJointDist D K` at a configuration `x`. -/
@[simp, grind =] lemma bayesianJointDist_apply [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ) (x : ∀ v, α v) :
    bayesianJointDist D K x = ∏ v : V, K v (fun w ↦ x w.val) (x v) := rfl

/-- The Bayesian joint distribution of a CPT family `K` is pointwise nonnegative. -/
theorem bayesianJointDist_nonneg [Fintype V] [∀ v, Fintype (α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (x : ∀ v, α v) :
    0 ≤ bayesianJointDist D K x := Finset.prod_nonneg fun v _ ↦ hK.nonneg v _ (x v)

/-- `p : (∀ v, α v) → ℝ` *admits a Bayesian network factorization* over `D` if
`p = bayesianJointDist D K` for some CPT family `K` on `D`. -/
def HasBayesianFactorization [Fintype V] [∀ v, Fintype (α v)] (D : Digraph V)
    (p : (∀ v, α v) → ℝ) : Prop :=
  ∃ K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ,
    IsCondProbTableFamily D K ∧ p = bayesianJointDist D K

/-- Definitional equality for `HasBayesianFactorization`. -/
lemma hasBayesianFactorization_def [Fintype V] [∀ v, Fintype (α v)] (D : Digraph V)
    (p : (∀ v, α v) → ℝ) :
    HasBayesianFactorization D p =
      (∃ K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ,
        IsCondProbTableFamily D K ∧ p = bayesianJointDist D K) := rfl

/-- CPT-family characterization of `HasBayesianFactorization D p`. -/
@[simp, grind =] lemma hasBayesianFactorization_iff [Fintype V] [∀ v, Fintype (α v)]
    {D : Digraph V}
    {p : (∀ v, α v) → ℝ} :
    HasBayesianFactorization D p ↔
      ∃ K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ,
        IsCondProbTableFamily D K ∧ p = bayesianJointDist D K := Iff.rfl

/-- Every function admitting a Bayesian network factorization is pointwise nonnegative. -/
lemma HasBayesianFactorization.nonneg [Fintype V] [∀ v, Fintype (α v)] {D : Digraph V}
    {p : (∀ v, α v) → ℝ} (h : HasBayesianFactorization D p) (x : ∀ v, α v) :
    0 ≤ p x := by rcases h with ⟨K, hK, rfl⟩; exact bayesianJointDist_nonneg hK x
end BayesianDefinitions

section DirectedMarkovDefinitions
variable {V : Type*}
/-- `I` satisfies the *directed global Markov property* over `D` if `I A B C` holds for all
pairwise disjoint `A, B, C ⊆ V` d-separated in `D`. -/
def IsDirectedGlobalMarkov (D : Digraph V) (I : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃A B C : Set V⦄,
    Disjoint A B → Disjoint A C → Disjoint B C → D.DSeparated A B C → I A B C

/-- Definitional equality for `IsDirectedGlobalMarkov`. -/
lemma isDirectedGlobalMarkov_def (D : Digraph V) (I : Set V → Set V → Set V → Prop) :
    IsDirectedGlobalMarkov D I =
      (∀ ⦃A B C : Set V⦄,
        Disjoint A B → Disjoint A C → Disjoint B C → D.DSeparated A B C → I A B C) := rfl

/-- d-separation characterization of `IsDirectedGlobalMarkov D I`. -/
@[simp, grind =] lemma isDirectedGlobalMarkov_iff {D : Digraph V}
    {I : Set V → Set V → Set V → Prop} :
    IsDirectedGlobalMarkov D I ↔
      ∀ ⦃A B C : Set V⦄,
        Disjoint A B → Disjoint A C → Disjoint B C → D.DSeparated A B C → I A B C := Iff.rfl

/-- `D.DSeparated` tautologically satisfies `IsDirectedGlobalMarkov D`. -/
theorem isDirectedGlobalMarkov_dSeparated (D : Digraph V) :
    IsDirectedGlobalMarkov D D.DSeparated := fun _ _ _ _ _ _ h ↦ h

/-- `I` satisfies the *directed local Markov property* over `D` if every `{v}` is conditionally
independent of `D.nonDescendants v \ D.inNeighborSet v` given `D.inNeighborSet v`. -/
def IsDirectedLocalMarkov (D : Digraph V) (I : Set V → Set V → Set V → Prop) : Prop :=
  ∀ v : V, I {v} (D.nonDescendants v \ D.inNeighborSet v) (D.inNeighborSet v)

/-- Definitional equality for `IsDirectedLocalMarkov`. -/
lemma isDirectedLocalMarkov_def (D : Digraph V) (I : Set V → Set V → Set V → Prop) :
    IsDirectedLocalMarkov D I =
      ∀ v : V, I {v} (D.nonDescendants v \ D.inNeighborSet v) (D.inNeighborSet v) := rfl

/-- Non-descendant characterization of `IsDirectedLocalMarkov D I`. -/
@[simp, grind =] lemma isDirectedLocalMarkov_iff {D : Digraph V}
    {I : Set V → Set V → Set V → Prop} :
    IsDirectedLocalMarkov D I ↔
      ∀ v : V, I {v} (D.nonDescendants v \ D.inNeighborSet v) (D.inNeighborSet v) := Iff.rfl

/-- `I` satisfies the *ordered Markov property* along `σ` over `D` if every `{σ k}` is
conditionally independent of `{σ i | i < k} \ D.inNeighborSet (σ k)` given its parents. -/
def IsOrderedMarkov [Fintype V] (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V)
    (I : Set V → Set V → Set V → Prop) : Prop :=
  ∀ k : Fin (Fintype.card V),
    I {σ k} ({σ i | i < k} \ D.inNeighborSet (σ k)) (D.inNeighborSet (σ k))

/-- Definitional equality for `IsOrderedMarkov`. -/
lemma isOrderedMarkov_def [Fintype V] (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V)
    (I : Set V → Set V → Set V → Prop) :
    IsOrderedMarkov D σ I =
      ∀ k : Fin (Fintype.card V),
        I {σ k} ({σ i | i < k} \ D.inNeighborSet (σ k)) (D.inNeighborSet (σ k)) := rfl

/-- Prefix characterization of `IsOrderedMarkov D σ I`. -/
@[simp, grind =] lemma isOrderedMarkov_iff [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {I : Set V → Set V → Set V → Prop} :
    IsOrderedMarkov D σ I ↔
      ∀ k : Fin (Fintype.card V),
        I {σ k} ({σ i | i < k} \ D.inNeighborSet (σ k)) (D.inNeighborSet (σ k)) := Iff.rfl

private lemma disjoint_sdiff_of_dSeparated {D : Digraph V} {A B C : Set V}
    (h : D.DSeparated A B C) : Disjoint (A \ C) (B \ C) := by
  rw [Set.disjoint_left]; rintro x ⟨hxA, hxC⟩ ⟨hxB, -⟩
  exact Digraph.dSeparated_iff.mp h hxA hxB .nil
    ⟨⟨hxC, hxC, fun _ hk ↦ by simp at hk⟩, SimpleGraph.Walk.IsPath.nil⟩

private lemma dSeparated_sdiff_iff (D : Digraph V) (A B C : Set V) :
    D.DSeparated (A \ C) (B \ C) C ↔ D.DSeparated A B C :=
  ⟨fun h _ ha _ hb p hp ↦ h ⟨ha, hp.isActiveWalk.start_notMem⟩
    ⟨hb, hp.isActiveWalk.end_notMem⟩ p hp,
    fun h ↦ (h.mono_left Set.sdiff_subset).mono_right Set.sdiff_subset⟩

/-- Non-disjoint `blockCondIndep` characterization of `IsDirectedGlobalMarkov`. -/
theorem isDirectedGlobalMarkov_blockCondIndep_iff_forall_dSeparated
    {Ω : Type*} [MeasurableSpace Ω] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsFiniteMeasure μ] (hX : ∀ v, Measurable (X v))
    (D : Digraph V) :
    IsDirectedGlobalMarkov D (blockCondIndep X μ) ↔
      ∀ ⦃A B C : Set V⦄, D.DSeparated A B C → blockCondIndep X μ A B C := by
  refine ⟨fun hGM A B C hsep ↦ ?_, fun h _ _ _ _ _ _ hsep ↦ h hsep⟩
  have hdisj := hGM (disjoint_sdiff_of_dSeparated hsep)
    Set.disjoint_sdiff_left Set.disjoint_sdiff_left ((dSeparated_sdiff_iff D A B C).mpr hsep)
  exact (blockCondIndep_sdiff_right_iff hX A B C).mp
    ((blockCondIndep_sdiff_left_iff hX A (B \ C) C).mp hdisj)

/-- Non-disjoint `configCondIndep` characterization of `IsDirectedGlobalMarkov`. -/
theorem isDirectedGlobalMarkov_configCondIndep_iff_forall_dSeparated
    {α : V → Type*} [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (D : Digraph V) :
    IsDirectedGlobalMarkov D (configCondIndep hp) ↔
      ∀ ⦃A B C : Set V⦄, D.DSeparated A B C → configCondIndep hp A B C := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤
  let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
  have _ : IsProbabilityMeasure (configMeasure hp) := by
    rw [configMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure _
  have hcfg :
      configCondIndep hp = blockCondIndep (fun v (x : ∀ w, α w) ↦ x v) (configMeasure hp) :=
    funext fun A ↦ funext fun B ↦ funext fun C ↦ configCondIndep_def hp A B C
  rw [hcfg]
  exact isDirectedGlobalMarkov_blockCondIndep_iff_forall_dSeparated
    (μ := configMeasure hp) (fun _ _ _ ↦ trivial) D

/-- On an acyclic digraph `D`, `IsDirectedGlobalMarkov D I` implies `IsDirectedLocalMarkov D I`. -/
theorem IsDirectedGlobalMarkov.isDirectedLocalMarkov {D : Digraph V}
    {I : Set V → Set V → Set V → Prop} (hD : D.IsAcyclic) (hGM : IsDirectedGlobalMarkov D I) :
    IsDirectedLocalMarkov D I := fun v ↦
  hGM (Set.disjoint_singleton_left.mpr fun hm ↦ D.notMem_nonDescendants_self v hm.1)
    (Set.disjoint_singleton_left.mpr fun hm ↦
      hD.isLoopless.not_adj_self v (Digraph.mem_inNeighborSet_iff.mp hm))
    Set.disjoint_sdiff_left (hD.dSeparated_singleton_nonDescendants v)

/-- For any semi-graphoid `I` and topological ordering `σ` of `D`, `IsDirectedLocalMarkov D I`
implies `IsOrderedMarkov D σ I`. -/
theorem IsDirectedLocalMarkov.isOrderedMarkov [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {I : Set V → Set V → Set V → Prop}
    (hσ : D.IsTopologicalOrdering σ) (hI : IsSemiGraphoid I)
    (hLM : IsDirectedLocalMarkov D I) :
    IsOrderedMarkov D σ I :=
  fun k ↦ hI.mono_right (Set.sdiff_subset_sdiff_left (hσ.prefix_subset_nonDescendants k))
    (hLM (σ k))
end DirectedMarkovDefinitions

section NormalizationAndMoralization
private def restrictCPT {V : Type*} {α : V → Type*} {D : Digraph V} {U : Set V}
    (hU : D.IsAncestral U) (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ) :
    ∀ v : U, (∀ w : (D.induce U).inNeighborSet v, α w.val.val) → α v.val → ℝ :=
  fun v u ↦ K v.val (fun w ↦ u ⟨⟨w.val, hU
      (Digraph.mem_inNeighborSet_iff.mp w.property) v.property⟩,
    Digraph.mem_inNeighborSet_iff.mpr (Digraph.induce_adj.mpr
      (Digraph.mem_inNeighborSet_iff.mp w.property))⟩)

private lemma isCondProbTableFamily_restrictCPT {V : Type*} {α : V → Type*}
    [∀ v, Fintype (α v)] {D : Digraph V} {U : Set V} (hU : D.IsAncestral U)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) :
    IsCondProbTableFamily (α := fun z : U ↦ α z.val) (D.induce U) (restrictCPT hU K) :=
  fun v _ ↦ hK v.val _

private lemma cylinderMarginal_comp_equiv
    {V W : Type*} [Fintype V] [Fintype W] {α : V → Type*} {β : W → Type*}
    [∀ v, Fintype (α v)] [∀ w, Fintype (β w)]
    (ePi : (∀ v, α v) ≃ (∀ w, β w)) {p : (∀ v, α v) → ℝ} {q : (∀ w, β w) → ℝ}
    {S : Set V} {T : Set W} {x : ∀ v, α v} {z : ∀ w, β w}
    (hcond : ∀ y : ∀ w, β w, (∀ v ∈ S, ePi.symm y v = x v) ↔ (∀ w ∈ T, y w = z w))
    (hpq : ∀ y : ∀ w, β w, (∀ w ∈ T, y w = z w) → p (ePi.symm y) = q y) :
    cylinderMarginal p S x = cylinderMarginal q T z := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
  refine ((congrArg (fun i : Fintype (∀ v, α v) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
    (Subsingleton.elim _ Pi.instFintype)).trans ?_).trans
    (congrArg (fun i : Fintype (∀ w, β w) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim Pi.instFintype _))
  rw [← ePi.symm.sum_comp]
  exact Finset.sum_congr rfl fun y _ ↦
    ite_congr (propext (hcond y)) (fun hy ↦ hpq y hy) (fun _ ↦ rfl)

private lemma cylinderMarginal_sink_elim
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K)
    {s : V} (hS' : D.IsAncestral {v : V | v ≠ s}) [Fintype {v : V | v ≠ s}]
    {T : Set V} (hsT : s ∉ T) (x : ∀ v, α v) :
    cylinderMarginal (bayesianJointDist D K) T x =
      cylinderMarginal (α := fun z : {v : V | v ≠ s} ↦ α z.val)
        (bayesianJointDist (α := fun z : {v : V | v ≠ s} ↦ α z.val)
          (D.induce {v : V | v ≠ s}) (restrictCPT hS' K))
        (Subtype.val ⁻¹' T) (fun v ↦ x v.val) := by
  classical
  let S' : Set V := {v : V | v ≠ s}; let K' := restrictCPT hS' K
  let x' : ∀ v : S', α v.val := fun v ↦ x v.val
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
  let ePi : (∀ v : V, α v) ≃ (∀ v : S', α v.val) × α s :=
    { toFun := fun y ↦ (fun v ↦ y v.val, y s)
      invFun := fun q v ↦ if hvs : v = s then hvs ▸ q.2 else q.1 ⟨v, hvs⟩
      left_inv := fun y ↦ funext fun v ↦ by
        by_cases hvs : v = s; exacts [by subst hvs; simp, dite_eq_right hvs]
      right_inv := fun ⟨z, a⟩ ↦ Prod.ext
        (funext fun ⟨v, hvs⟩ ↦ dite_eq_right hvs) (by simp) }
  have hsum_eq : (∑ y : ∀ v, α v,
        if ∀ v ∈ T, y v = x v then bayesianJointDist D K y else 0) =
      ∑ q : (∀ v : S', α v.val) × α s,
        if ∀ v ∈ T, ePi.symm q v = x v then bayesianJointDist D K (ePi.symm q) else 0 :=
    (congrArg (fun i : Fintype (∀ v, α v) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ Pi.instFintype)).trans (ePi.symm.sum_comp _).symm
  have hsum_S' : (∑ y : ∀ v : S', α v.val,
        if ∀ v ∈ Subtype.val ⁻¹' T, y v = x' v then
          bayesianJointDist (α := fun z : S' ↦ α z.val) (D.induce S') K' y else 0) =
      @Finset.sum (∀ v : S', α v.val) ℝ _ (@Finset.univ _ Pi.instFintype) fun y ↦
        if ∀ v ∈ Subtype.val ⁻¹' T, y v = x' v then
          bayesianJointDist (α := fun z : S' ↦ α z.val) (D.induce S') K' y else 0 :=
    congrArg (fun i : Fintype (∀ v : S', α v.val) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ Pi.instFintype)
  rw [hsum_eq, Fintype.sum_prod_type, hsum_S']
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcond_eq : ∀ a : α s, (∀ v ∈ T, ePi.symm (z, a) v = x v) ↔
      (∀ v ∈ Subtype.val ⁻¹' T, z v = x' v) := fun a ↦
    ⟨fun h ⟨v, hvs⟩ hvT ↦ (dite_eq_right hvs).symm.trans (h v hvT), fun h v hvT ↦
      let hvs : v ≠ s := fun heq ↦ hsT (heq ▸ hvT)
      (dite_eq_right hvs).trans (h ⟨v, hvs⟩ hvT)⟩
  by_cases hz : ∀ v ∈ Subtype.val ⁻¹' T, z v = x' v
  · rw [ite_eq_left hz]
    have hs_no_self : ∀ w : D.inNeighborSet s, w.val ≠ s := fun w ↦
      hD.isLoopless.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp w.property)
    have hif_true : ∀ a : α s,
        (if ∀ v ∈ T, ePi.symm (z, a) v = x v then bayesianJointDist D K (ePi.symm (z, a))
          else 0) =
        K s (fun w ↦ z ⟨w.val, hs_no_self w⟩) a *
          bayesianJointDist (α := fun z : S' ↦ α z.val) (D.induce S') K' z := by
      intro a; rw [ite_eq_left ((hcond_eq a).mpr hz)]; dsimp only [bayesianJointDist]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]; congr 1
      · have hsa : ePi.symm (z, a) s = a := by simp [ePi]
        have hpa : (fun w : D.inNeighborSet s ↦ ePi.symm (z, a) w.val) =
            fun w : D.inNeighborSet s ↦ z ⟨w.val, hs_no_self w⟩ :=
          funext fun w ↦ dite_eq_right (hs_no_self w)
        rw [hpa, hsa]
      · let eS' : S' ≃ {v : V // v ∈ (Finset.univ : Finset V).erase s} :=
          ⟨fun v ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ v.val⟩⟩,
            fun v ↦ ⟨v.val, (Finset.mem_erase.mp v.property).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← Finset.prod_coe_sort]
        refine Fintype.prod_equiv eS'.symm _
          (fun v : S' ↦ K' v (fun w ↦ z w.val) (z v)) fun v ↦ ?_
        have hvs : v.val ≠ s := (Finset.mem_erase.mp v.property).1
        have hzv : ePi.symm (z, a) v.val = z ⟨v.val, hvs⟩ := dite_eq_right hvs
        have hzpa : (fun w : D.inNeighborSet v.val ↦ ePi.symm (z, a) w.val) =
            fun w : D.inNeighborSet v.val ↦
              z ⟨w.val, hS' (Digraph.mem_inNeighborSet_iff.mp w.property) hvs⟩ :=
          funext fun w ↦ dite_eq_right (hS' (Digraph.mem_inNeighborSet_iff.mp w.property) hvs)
        dsimp only [eS', Equiv.coe_fn_symm_mk, K', restrictCPT]; rw [hzpa, hzv]
    simp_rw [hif_true, ← Finset.sum_mul, hK.sum_eq_one s _, one_mul]
  · rw [ite_eq_right hz]
    exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right (mt (hcond_eq a).mp hz)

private lemma cylinderMarginal_induce_isAncestral_aux (m : ℕ) :
    ∀ {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
      {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
      {U T : Set V} (hU : D.IsAncestral U) [Fintype U],
      D.IsAcyclic → IsCondProbTableFamily D K → T ⊆ U →
      Fintype.card V - Fintype.card U = m → ∀ x : ∀ v, α v,
      cylinderMarginal (bayesianJointDist D K) T x =
        cylinderMarginal (α := fun z : U ↦ α z.val)
          (bayesianJointDist (α := fun z : U ↦ α z.val) (D.induce U) (restrictCPT hU K))
          (Subtype.val ⁻¹' T) (fun v ↦ x v.val) := by
  induction m with
  | zero =>
    intro V _ α _ D K U T hU _ _ _ _ hcard x; classical
    have hcard_le : Fintype.card U ≤ Fintype.card V := Fintype.card_subtype_le (· ∈ U)
    have hcard_eq : U.toFinset.card = (Finset.univ : Finset V).card := by
      rw [Set.toFinset_card, Finset.card_univ]; omega
    have hU_fin : U.toFinset = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
    have hUu : ∀ v : V, v ∈ U := fun v ↦ Set.mem_toFinset.mp (hU_fin ▸ Finset.mem_univ v)
    let eV : U ≃ V := ⟨Subtype.val, fun v ↦ ⟨v, hUu v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let ePi : (∀ v : V, α v) ≃ (∀ v : U, α v.val) :=
      ⟨fun y v ↦ y v.val, fun y v ↦ y ⟨v, hUu v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine cylinderMarginal_comp_equiv ePi
      (fun _ ↦ ⟨fun h v hvT ↦ h v.val hvT, fun h v hvT ↦ h ⟨v, hUu v⟩ hvT⟩) fun _ _ ↦ ?_
    dsimp only [bayesianJointDist, restrictCPT, ePi, Equiv.coe_fn_symm_mk]
    exact (Fintype.prod_equiv eV _ _ fun _ ↦ rfl).symm
  | succ m ih =>
    intro V _ α _ D K U T hU _ hD hK hTU hcard x; classical
    have hlt_card : U.toFinset.card < (Finset.univ : Finset V).card := by
      rw [Set.toFinset_card, Finset.card_univ]
      have := Fintype.card_subtype_le (· ∈ U); omega
    obtain ⟨s₀, -, hs₀U⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    have _ : Nonempty (Set.univ \ U : Set V) :=
      ⟨⟨s₀, trivial, Set.mem_toFinset.not.mp hs₀U⟩⟩
    obtain ⟨u_sink, hsink_ind⟩ := (hD.induce (Set.univ \ U)).exists_isSink
    let s : V := u_sink.val
    have hsU : s ∉ U := u_sink.property.2
    have hsink : D.IsSink s := by
      rw [Digraph.isSink_iff]; intro w hsw
      by_cases hwU : w ∈ U
      · exact hsU (hU hsw hwU)
      · exact hsink_ind.not_adj ⟨w, trivial, hwU⟩ (Digraph.induce_adj.mpr hsw)
    let S' : Set V := {v : V | v ≠ s}
    have hS'_anc : D.IsAncestral S' := by
      rw [Digraph.isAncestral_iff]; intro _ v huv _; rintro rfl
      exact Digraph.IsSink.not_adj hsink v huv
    rw [cylinderMarginal_sink_elim hD hK hS'_anc (fun hs ↦ hsU (hTU hs)) x]
    let U' : Set S' := Subtype.val ⁻¹' U
    have hU'_anc : (D.induce S').IsAncestral U' :=
      fun _ _ huv hv ↦ hU (Digraph.induce_adj.mp huv) hv
    let eU : U' ≃ U :=
      ⟨fun v ↦ ⟨v.val.val, v.property⟩, fun v ↦ ⟨⟨v.val, fun hvs ↦ hsU
          (hvs ▸ v.property)⟩, v.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard_S' : Fintype.card S' + 1 = Fintype.card V := by
      have heq : S'.toFinset = Finset.univ.erase s := by ext v; simp [S']
      rw [← Set.toFinset_card, heq, Finset.card_erase_add_one (Finset.mem_univ s),
        Finset.card_univ]
    have hcard_U' : Fintype.card U' = Fintype.card U := Fintype.card_congr eU
    rw [ih hU'_anc (hD.induce S') (isCondProbTableFamily_restrictCPT hS'_anc hK)
      (fun _ hv ↦ hTU hv) (by omega) (fun v : S' ↦ x v.val)]
    let ePiU : (∀ v : U', α v.val.val) ≃ (∀ v : U, α v.val) :=
      ⟨fun y v ↦ y (eU.symm v), fun y v ↦ y (eU v), fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact cylinderMarginal_comp_equiv ePiU
      (fun _ ↦ ⟨fun h v hv ↦ h (eU.symm v) hv, fun h v hv ↦ h (eU v) hv⟩)
      fun _ _ ↦ Fintype.prod_equiv eU _ _ fun _ ↦ rfl

private lemma cylinderMarginal_induce_of_isAncestral
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    {U T : Set V} [Fintype U] (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K)
    (hU : D.IsAncestral U) (hTU : T ⊆ U) (x : ∀ v, α v) :
    cylinderMarginal (bayesianJointDist D K) T x =
      cylinderMarginal (α := fun z : U ↦ α z.val)
        (bayesianJointDist (α := fun z : U ↦ α z.val) (D.induce U) (restrictCPT hU K))
        (Subtype.val ⁻¹' T) (fun v ↦ x v.val) :=
  cylinderMarginal_induce_isAncestral_aux (Fintype.card V - Fintype.card U) hU hD hK hTU rfl x

/-- **Ancestral marginalization formula**: for any finite acyclic digraph `D`, CPT family `K` on
`D`, and ancestral subset `U ⊆ V`, the cylinder marginal of `bayesianJointDist D K` on `U` equals
`∏ v : U, K v.1 (fun w ↦ x w.1) (x v.1)`. -/
theorem cylinderMarginal_bayesianJointDist_of_isAncestral
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    {U : Set V} [Fintype U] (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K)
    (hU : D.IsAncestral U) (x : ∀ v, α v) :
    cylinderMarginal (bayesianJointDist D K) U x =
      ∏ v : U, K v.val (fun w ↦ x w.val) (x v.val) := by
  have hpre : (Subtype.val ⁻¹' U : Set U) = Set.univ := by ext v; simp
  rw [cylinderMarginal_induce_of_isAncestral hD hK hU Set.Subset.rfl x, hpre,
    cylinderMarginal_univ]; rfl

/-- `Finset` specialization of `cylinderMarginal_bayesianJointDist_of_isAncestral`. -/
theorem cylinderMarginal_bayesianJointDist_finset_of_isAncestral
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    {U : Finset V} (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K)
    (hU : D.IsAncestral (U : Set V)) (x : ∀ v, α v) :
    cylinderMarginal (bayesianJointDist D K) (U : Set V) x =
      ∏ v ∈ U, K v (fun w ↦ x w.val) (x v) := by
  rw [cylinderMarginal_bayesianJointDist_of_isAncestral hD hK hU x]
  exact Finset.prod_coe_sort U fun v ↦ K v (fun w ↦ x w.val) (x v)

/-- **Chain-rule normalization**: on any finite acyclic digraph `D` over nonempty coordinate spaces
`α v`, `bayesianJointDist D K` is a valid probability distribution on `∀ v, α v`. -/
theorem isProbDist_bayesianJointDist
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    [Fintype (∀ v, α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) :
    IsProbDist (bayesianJointDist D K) :=
  isProbDist_iff.mpr ⟨bayesianJointDist_nonneg hK, by
    have h0 := cylinderMarginal_bayesianJointDist_finset_of_isAncestral (U := ∅) hD hK
      (by simp) (fun v ↦ (inferInstance : Nonempty (α v)).some)
    rwa [Finset.coe_empty, cylinderMarginal_empty, Finset.prod_empty] at h0⟩

/-- Any function admitting a Bayesian network factorization over a finite acyclic digraph `D` on
nonempty coordinate spaces is a valid probability distribution. -/
theorem HasBayesianFactorization.isProbDist
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ}
    (hD : D.IsAcyclic) (hfac : HasBayesianFactorization D p) :
    IsProbDist p := by
  rcases hfac with ⟨K, hK, rfl⟩; exact isProbDist_bayesianJointDist hD hK

/-- **Moralization of Bayesian joint distributions**: for any finite digraph `D` and CPT family
`K` on `D`, `bayesianJointDist D K` admits a nonnegative clique factorization over `D.moralGraph`.
-/
theorem hasNonnegCliqueFactorization_moralGraph_bayesianJointDist
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    (D : Digraph V) {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) :
    HasNonnegCliqueFactorization D.moralGraph (bayesianJointDist D K) := by
  classical
  refine HasNonnegCliqueFactorization.of_prod_cliques (ι := V)
    (fun v ↦ (insert v (D.inNeighborSet v)).toFinset)
    (fun v x ↦ K v (fun w ↦ x w.val) (x v)) (fun v x ↦ hK.nonneg v _ (x v))
    (fun v x y hxy ↦ ?_) (fun v ↦ by simpa using D.isClique_moralGraph_insert_inNeighborSet v)
    (fun _ ↦ rfl)
  dsimp only; have hxv : x v = y v := hxy v (by simp)
  have hpa : (fun w : D.inNeighborSet v ↦ x w.val) = fun w : D.inNeighborSet v ↦ y w.val :=
    funext fun w ↦ hxy w.val (by simp [w.property])
  rw [hpa, hxv]

/-- Every function admitting a Bayesian network factorization over `D` admits a nonnegative clique
factorization over `D.moralGraph`. -/
theorem HasBayesianFactorization.hasNonnegCliqueFactorization_moralGraph
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} {p : (∀ v, α v) → ℝ} (hfac : HasBayesianFactorization D p) :
    HasNonnegCliqueFactorization D.moralGraph p := by
  rcases hfac with ⟨K, hK, rfl⟩
  exact hasNonnegCliqueFactorization_moralGraph_bayesianJointDist D hK

/-- **Moral undirected Markov property**: every discrete probability distribution admitting a
Bayesian network factorization over `D` satisfies `IsGlobalMarkov D.moralGraph`. -/
theorem HasBayesianFactorization.isGlobalMarkov_moralGraph
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
    {D : Digraph V} {p : (∀ v, α v) → ℝ} (hfac : HasBayesianFactorization D p)
    (hp : IsProbDist p) :
    IsGlobalMarkov D.moralGraph (configCondIndep hp) :=
  hfac.hasNonnegCliqueFactorization_moralGraph.isGlobalMarkov hp
end NormalizationAndMoralization

section LauritzenVermaPearl
private noncomputable def extendParentConfig {V : Type*} {α : V → Type*} (x₀ : ∀ v, α v)
    (S : Set V) (u : ∀ w : S, α w.val) (w : V) : α w := by
  classical exact if hw : w ∈ S then u ⟨w, hw⟩ else x₀ w

private lemma extendParentConfig_of_mem {V : Type*} {α : V → Type*} (x₀ : ∀ v, α v)
    {S : Set V} (u : ∀ w : S, α w.val) {w : V} (hw : w ∈ S) :
    extendParentConfig x₀ S u w = u ⟨w, hw⟩ := by
  classical dsimp only [extendParentConfig]; exact dite_eq_left hw

private noncomputable def empiricalCondProbTable {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (D : Digraph V) (v : V) (u : ∀ w : D.inNeighborSet v, α w.val) (a : α v) : ℝ := by
  classical
  let uExt := extendParentConfig hp.nonempty.some (D.inNeighborSet v) u
  exact if cylinderMarginal p (D.inNeighborSet v) uExt = 0 then (1 : ℝ) / Fintype.card (α v)
  else cylinderMarginal p (insert v (D.inNeighborSet v)) (Function.update uExt v a) /
    cylinderMarginal p (D.inNeighborSet v) uExt

private lemma isCondProbTableFamily_empirical {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    {D : Digraph V} (hD : D.IsLoopless) :
    IsCondProbTableFamily D (empiricalCondProbTable hp D) := by
  classical
  intro v u; let uExt := extendParentConfig hp.nonempty.some (D.inNeighborSet v) u
  have _ : Nonempty (α v) := ⟨hp.nonempty.some v⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (α v) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isProbDist_iff]
  by_cases h0 : cylinderMarginal p (D.inNeighborSet v) uExt = 0
  · have hval : ∀ a : α v,
        empiricalCondProbTable hp D v u a = (1 : ℝ) / Fintype.card (α v) :=
      fun _ ↦ ite_eq_left h0
    simp_rw [hval]; refine ⟨fun _ ↦ by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
  · have hval : ∀ a : α v, empiricalCondProbTable hp D v u a =
        cylinderMarginal p (insert v (D.inNeighborSet v)) (Function.update uExt v a) /
          cylinderMarginal p (D.inNeighborSet v) uExt := fun _ ↦ ite_eq_right h0
    simp_rw [hval]
    have hm_pos : 0 < cylinderMarginal p (D.inNeighborSet v) uExt :=
      lt_of_le_of_ne (cylinderMarginal_nonneg hp.nonneg _ _) (Ne.symm h0)
    refine ⟨fun _ ↦ div_nonneg (cylinderMarginal_nonneg hp.nonneg _ _) hm_pos.le, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq h0]
    simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∀ w ∈ D.inNeighborSet v, y w = uExt w
    · rw [ite_eq_left hy, Finset.sum_eq_single (y v)]
      · refine ite_eq_left (fun w hw ↦ ?_)
        rcases Set.mem_insert_iff.mp hw with rfl | hwpa
        · simp
        · rw [Function.update_of_ne (hD.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp hwpa)),
            hy w hwpa]
      · intro a _ hne
        exact ite_eq_right (fun hall ↦ hne (by simpa using (hall v (Set.mem_insert v _)).symm))
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right (fun hall ↦ hy fun w hwpa ↦ ?_)
      have hw := hall w (Set.mem_insert_of_mem v hwpa)
      rwa [Function.update_of_ne (hD.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp hwpa))] at hw

private lemma empiricalCondProbTable_mul_marginal {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    {D : Digraph V} (hD : D.IsLoopless) (v : V) (x : ∀ w, α w)
    (hpos : cylinderMarginal p (D.inNeighborSet v) x ≠ 0) :
    empiricalCondProbTable hp D v (fun w ↦ x w.val) (x v) *
      cylinderMarginal p (D.inNeighborSet v) x =
      cylinderMarginal p (insert v (D.inNeighborSet v)) x := by
  classical
  dsimp only [empiricalCondProbTable]
  set uExt := extendParentConfig hp.nonempty.some (D.inNeighborSet v) (fun w ↦ x w.val)
  have hm_eq : cylinderMarginal p (D.inNeighborSet v) uExt =
      cylinderMarginal p (D.inNeighborSet v) x :=
    dependsOn_cylinderMarginal p (D.inNeighborSet v) fun w hw ↦
      extendParentConfig_of_mem _ _ hw
  have hup_eq : cylinderMarginal p (insert v (D.inNeighborSet v)) (Function.update uExt v (x v)) =
      cylinderMarginal p (insert v (D.inNeighborSet v)) x :=
    dependsOn_cylinderMarginal p (insert v (D.inNeighborSet v)) fun w hw ↦ by
      rcases Set.mem_insert_iff.mp hw with rfl | hwpa
      · simp
      · rw [Function.update_of_ne (hD.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp hwpa))]
        exact extendParentConfig_of_mem _ _ hwpa
  rw [hm_eq, ite_eq_right hpos, hup_eq, div_mul_cancel₀ _ hpos]

variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
/-- **Bayesian factorization implies directed global Markov** without strict positivity. -/
theorem HasBayesianFactorization.isDirectedGlobalMarkov {D : Digraph V} {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hD : D.IsAcyclic) (hfac : HasBayesianFactorization D p) :
    IsDirectedGlobalMarkov D (configCondIndep hp) := by
  classical
  have _ : ∀ v, Nonempty (α v) := fun v ↦ ⟨hp.nonempty.some v⟩
  rcases hfac with ⟨K, hK, rfl⟩; intro A B C hAB _ _ hDSep
  let U : Set V := D.ancestralClosure (A ∪ B ∪ C)
  have hU_anc : D.IsAncestral U := D.isAncestral_ancestralClosure (A ∪ B ∪ C)
  let K_U := restrictCPT hU_anc K; have hK_U := isCondProbTableFamily_restrictCPT hU_anc hK
  have hp_U : IsProbDist (bayesianJointDist (α := fun z : U ↦ α z.val) (D.induce U) K_U) :=
    isProbDist_bayesianJointDist (hD.induce U) hK_U
  have hGM_U := (hasNonnegCliqueFactorization_moralGraph_bayesianJointDist
    (α := fun z : U ↦ α z.val) (D.induce U) hK_U).isGlobalMarkov hp_U
  have hsep_M := (hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure A B C).mp hDSep
  have hCI_U := (isGlobalMarkov_configCondIndep_iff_forall_separates hp_U
    (D.induce U).moralGraph).mp hGM_U hsep_M
  have hmarg_U := (configCondIndep_iff_cylinderMarginal_of_disjoint hp_U
    (hAB.preimage Subtype.val)).mp hCI_U
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint hp hAB]; intro x
  have hABC_U : A ∪ B ∪ C ⊆ U := D.subset_ancestralClosure _
  have hA_U : A ⊆ U := (Set.subset_union_left.trans Set.subset_union_left).trans hABC_U
  have hB_U : B ⊆ U := (Set.subset_union_right.trans Set.subset_union_left).trans hABC_U
  have hC_U : C ⊆ U := Set.subset_union_right.trans hABC_U
  rw [cylinderMarginal_induce_of_isAncestral hD hK hU_anc hABC_U x,
    cylinderMarginal_induce_of_isAncestral hD hK hU_anc hC_U x,
    cylinderMarginal_induce_of_isAncestral hD hK hU_anc (Set.union_subset hA_U hC_U) x,
    cylinderMarginal_induce_of_isAncestral hD hK hU_anc (Set.union_subset hB_U hC_U) x]
  exact hmarg_U (fun v : U ↦ x v.val)

/-- **Ordered Markov implies Bayesian factorization** without strict positivity. -/
theorem IsOrderedMarkov.hasBayesianFactorization {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hD : D.IsAcyclic) (hσ : D.IsTopologicalOrdering σ)
    (hOM : IsOrderedMarkov D σ (configCondIndep hp)) :
    HasBayesianFactorization D p := by
  classical
  let K := empiricalCondProbTable hp D
  refine ⟨K, isCondProbTableFamily_empirical hp hD.isLoopless, ?_⟩; funext x
  let S : ℕ → Set V := fun m ↦
    {w : V | ∃ i : Fin (Fintype.card V), (i : ℕ) < m ∧ σ i = w}
  have hrec : ∀ m ≤ Fintype.card V,
      cylinderMarginal p (S m) x =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) < m),
          K (σ i) (fun w ↦ x w.val) (x (σ i)) := by
    intro m hm; induction m with
    | zero =>
      have hS0 : S 0 = ∅ := by ext w; simp [S]
      have hF0 :
          (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) < 0)) = ∅ := by simp
      rw [hS0, cylinderMarginal_empty, hp.sum_eq_one, hF0, Finset.prod_empty]
    | succ m ih =>
      let k : Fin (Fintype.card V) := ⟨m, hm⟩
      let v : V := σ k; let Q : Set V := D.inNeighborSet v
      have hSm_eq : S m = {σ i | i < k} := by ext w; simp [S, k, Fin.lt_def]
      have hQ_sub : Q ⊆ S m := hSm_eq ▸ hσ.inNeighborSet_subset_prefix hD.isLoopless k
      have hS_succ : S (m + 1) = insert v (S m) := by
        ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, v, k]
        refine ⟨fun ⟨i, hi, hw⟩ ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hlt
          exacts [Or.inl (hw.symm.trans (congrArg σ (Fin.ext heq))), Or.inr ⟨i, hlt, hw⟩]
        · rintro (rfl | ⟨i, hi, rfl⟩)
          exacts [⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩, ⟨i, Nat.lt_succ_of_lt hi, rfl⟩]
      have hF_succ : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) < m + 1) =
          insert k (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k]
        refine ⟨fun hi ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hlt
          exacts [Or.inl (Fin.ext heq), Or.inr hlt]
        · rintro (rfl | hlt); exacts [Nat.lt_succ_self m, Nat.lt_succ_of_lt hlt]
      have hk_not : k ∉ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) < m) := by
        simp [k]
      rw [hF_succ, Finset.prod_insert hk_not, ← ih (Nat.le_of_lt hm)]
      have hv_not_Sm : v ∉ S m := by
        rw [hSm_eq]; rintro ⟨i, hik, heq⟩; exact hik.ne (σ.injective heq)
      have hdisj : Disjoint ({v} : Set V) (S m \ Q) :=
        Set.disjoint_singleton_left.mpr fun hm_sdiff ↦ hv_not_Sm hm_sdiff.1
      have hCI := hOM k; rw [← hSm_eq] at hCI
      have hmarg := (configCondIndep_iff_cylinderMarginal_of_disjoint hp hdisj).mp hCI x
      have hunion_BQ : (S m \ Q) ∪ Q = S m := Set.sdiff_union_of_subset hQ_sub
      have hunion_ABQ : ({v} : Set V) ∪ (S m \ Q) ∪ Q = S (m + 1) := by
        rw [Set.union_assoc, hunion_BQ, Set.singleton_union, hS_succ]
      rw [hunion_ABQ, Set.singleton_union, hunion_BQ] at hmarg
      by_cases hQ0 : cylinderMarginal p Q x = 0
      · have hQ_sub1 : Q ⊆ S (m + 1) := hS_succ ▸ hQ_sub.trans (Set.subset_insert v (S m))
        have hSm1_zero : cylinderMarginal p (S (m + 1)) x = 0 :=
          le_antisymm ((cylinderMarginal_mono_subset hp.nonneg hQ_sub1 x).trans_eq hQ0)
            (cylinderMarginal_nonneg hp.nonneg _ _)
        have hSm_zero : cylinderMarginal p (S m) x = 0 :=
          le_antisymm ((cylinderMarginal_mono_subset hp.nonneg hQ_sub x).trans_eq hQ0)
            (cylinderMarginal_nonneg hp.nonneg _ _)
        rw [hSm1_zero, hSm_zero, mul_zero]
      · have hkv := empiricalCondProbTable_mul_marginal hp hD.isLoopless v x hQ0
        have hmul : (cylinderMarginal p (S (m + 1)) x -
            K v (fun w ↦ x w.val) (x v) * cylinderMarginal p (S m) x) *
            cylinderMarginal p Q x = 0 := by
          calc (cylinderMarginal p (S (m + 1)) x -
                K v (fun w ↦ x w.val) (x v) * cylinderMarginal p (S m) x) *
                cylinderMarginal p Q x
              = cylinderMarginal p (S (m + 1)) x * cylinderMarginal p Q x -
                (K v (fun w ↦ x w.val) (x v) * cylinderMarginal p Q x) *
                  cylinderMarginal p (S m) x := by ring
            _ = 0 := by rw [hmarg, hkv]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hQ0)
  have htop := hrec (Fintype.card V) le_rfl
  have hSn : S (Fintype.card V) = Set.univ := by
    ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨σ.symm w, (σ.symm w).isLt, σ.apply_symm_apply w⟩
  have hFn : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) < Fintype.card V) =
      Finset.univ := by ext i; simp
  rw [hSn, cylinderMarginal_univ, hFn] at htop; rw [htop]
  exact Equiv.prod_comp σ fun w ↦ K w (fun z ↦ x z.val) (x w)

/-- **Unconditional Lauritzen–Verma–Pearl equivalence (`List.TFAE` form)** on any finite acyclic
digraph `D`, topological ordering `σ` of `D`, and probability distribution `p` on `∀ v, α v`. -/
theorem tfae_lauritzen_verma_pearl {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hD : D.IsAcyclic)
    (hσ : D.IsTopologicalOrdering σ) :
    List.TFAE [HasBayesianFactorization D p, IsDirectedGlobalMarkov D (configCondIndep hp),
      IsDirectedLocalMarkov D (configCondIndep hp), IsOrderedMarkov D σ (configCondIndep hp)] := by
  tfae_have 1 → 2 := HasBayesianFactorization.isDirectedGlobalMarkov hp hD
  tfae_have 2 → 3 := IsDirectedGlobalMarkov.isDirectedLocalMarkov hD
  tfae_have 3 → 4 := IsDirectedLocalMarkov.isOrderedMarkov hσ (isSemiGraphoid_configCondIndep hp)
  tfae_have 4 → 1 := IsOrderedMarkov.hasBayesianFactorization hp hD hσ
  tfae_finish

/-- **Lauritzen–Verma–Pearl equivalence (Bayesian factorization and directed global Markov)**.
-/
theorem hasBayesianFactorization_iff_isDirectedGlobalMarkov {D : Digraph V}
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hD : D.IsAcyclic) :
    HasBayesianFactorization D p ↔ IsDirectedGlobalMarkov D (configCondIndep hp) :=
  ⟨HasBayesianFactorization.isDirectedGlobalMarkov hp hD, fun hGM ↦
    let ⟨_, hσ⟩ := hD.exists_isTopologicalOrdering
    ((hGM.isDirectedLocalMarkov hD).isOrderedMarkov hσ
      (isSemiGraphoid_configCondIndep hp)).hasBayesianFactorization hp hD hσ⟩

/-- **Lauritzen–Verma–Pearl equivalence (Bayesian factorization and directed local Markov)**. -/
theorem hasBayesianFactorization_iff_isDirectedLocalMarkov {D : Digraph V}
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hD : D.IsAcyclic) :
    HasBayesianFactorization D p ↔ IsDirectedLocalMarkov D (configCondIndep hp) :=
  ⟨fun hfac ↦ (hfac.isDirectedGlobalMarkov hp hD).isDirectedLocalMarkov hD, fun hLM ↦
    let ⟨_, hσ⟩ := hD.exists_isTopologicalOrdering
    (hLM.isOrderedMarkov hσ (isSemiGraphoid_configCondIndep hp)).hasBayesianFactorization
      hp hD hσ⟩

/-- **Lauritzen–Verma–Pearl equivalence (Bayesian factorization and ordered Markov)**. -/
theorem hasBayesianFactorization_iff_isOrderedMarkov {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hD : D.IsAcyclic) (hσ : D.IsTopologicalOrdering σ) :
    HasBayesianFactorization D p ↔ IsOrderedMarkov D σ (configCondIndep hp) :=
  ⟨fun hfac ↦ ((hfac.isDirectedGlobalMarkov hp hD).isDirectedLocalMarkov hD).isOrderedMarkov hσ
    (isSemiGraphoid_configCondIndep hp), IsOrderedMarkov.hasBayesianFactorization hp hD hσ⟩
end LauritzenVermaPearl

section DirectedMarkovEquivalences
/-- **Lauritzen–Verma–Pearl equivalence (directed global and directed local Markov)**. -/
theorem isDirectedGlobalMarkov_iff_isDirectedLocalMarkov {V : Type*} [Finite V] {α : V → Type*}
    [∀ v, Finite (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hD : D.IsAcyclic) :
    IsDirectedGlobalMarkov D (configCondIndep hp) ↔
      IsDirectedLocalMarkov D (configCondIndep hp) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite (α v)
  refine ⟨IsDirectedGlobalMarkov.isDirectedLocalMarkov hD, fun hLM ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  exact ((hLM.isOrderedMarkov hσ (isSemiGraphoid_configCondIndep hp)).hasBayesianFactorization
    hp hD hσ).isDirectedGlobalMarkov hp hD

/-- **Lauritzen–Verma–Pearl equivalence (directed local and ordered Markov)**. -/
theorem isDirectedLocalMarkov_iff_isOrderedMarkov {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Finite (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hD : D.IsAcyclic)
    (hσ : D.IsTopologicalOrdering σ) :
    IsDirectedLocalMarkov D (configCondIndep hp) ↔
      IsOrderedMarkov D σ (configCondIndep hp) := by
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite (α v)
  refine ⟨IsDirectedLocalMarkov.isOrderedMarkov hσ (isSemiGraphoid_configCondIndep hp),
    fun hOM ↦ ?_⟩
  exact ((hOM.hasBayesianFactorization hp hD hσ).isDirectedGlobalMarkov hp hD).isDirectedLocalMarkov
    hD
end DirectedMarkovEquivalences

section ColliderAndWitnesses
/-- Explicit CPT family on `Digraph.colliderDigraph` (`0 → 2 ← 1`) for Bernstein's XOR law. -/
noncomputable def colliderXorCPT :
    ∀ v : Fin 3, (Digraph.colliderDigraph.inNeighborSet v → Bool) → Bool → ℝ
  | 0, _, _ => 1 / 2
  | 1, _, _ => 1 / 2
  | 2, u, a =>
    if a = xor (u ⟨0, ⟨.inl rfl, rfl⟩⟩) (u ⟨1, ⟨.inr rfl, rfl⟩⟩) then 1 else 0

/-- `colliderXorCPT` is a valid CPT family on `Digraph.colliderDigraph`. -/
theorem isCondProbTableFamily_colliderXorCPT :
    IsCondProbTableFamily (α := fun _ ↦ Bool) Digraph.colliderDigraph colliderXorCPT := by
  intro v u; rw [isProbDist_iff]; fin_cases v
  · simp only [colliderXorCPT, Fintype.sum_bool]; norm_num
  · simp only [colliderXorCPT, Fintype.sum_bool]; norm_num
  · dsimp only [colliderXorCPT]; refine ⟨fun _ ↦ by split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_bool]
    cases u ⟨0, ⟨.inl rfl, rfl⟩⟩ <;> cases u ⟨1, ⟨.inr rfl, rfl⟩⟩ <;> simp

/-- `bayesianJointDist Digraph.colliderDigraph colliderXorCPT` equals `noisyXorTripleDist 1`. -/
theorem bayesianJointDist_colliderXorCPT_eq_noisyXorTripleDist :
    bayesianJointDist (α := fun _ ↦ Bool) Digraph.colliderDigraph colliderXorCPT =
      noisyXorTripleDist 1 := by
  funext x; dsimp only [bayesianJointDist]
  rw [Fin.prod_univ_three, noisyXorTripleDist_apply, boolParitySign_apply]
  have h2 : colliderXorCPT 2 (fun w ↦ x w.val) (x 2) =
      if x 2 = xor (x 0) (x 1) then 1 else 0 := rfl
  rw [h2]; dsimp only [colliderXorCPT]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp <;> norm_num

/-- Bernstein's XOR law `noisyXorTripleDist 1` admits a Bayesian network factorization over
`Digraph.colliderDigraph` (`0 → 2 ← 1`). -/
theorem hasBayesianFactorization_colliderDigraph_bernsteinXor :
    HasBayesianFactorization Digraph.colliderDigraph (noisyXorTripleDist 1) :=
  ⟨colliderXorCPT, isCondProbTableFamily_colliderXorCPT,
    bayesianJointDist_colliderXorCPT_eq_noisyXorTripleDist.symm⟩

/-- Bernstein's XOR law `noisyXorTripleDist 1` satisfies `IsDirectedGlobalMarkov` over
`Digraph.colliderDigraph`. -/
theorem isDirectedGlobalMarkov_colliderDigraph_bernsteinXor :
    IsDirectedGlobalMarkov Digraph.colliderDigraph
      (configCondIndep (isProbDist_noisyXorTripleDist (ε := 1) (by norm_num))) :=
  hasBayesianFactorization_colliderDigraph_bernsteinXor.isDirectedGlobalMarkov
    (isProbDist_noisyXorTripleDist (ε := 1) (by norm_num)) Digraph.isAcyclic_colliderDigraph

/-- Under Bernstein's XOR law on `0 → 2 ← 1`, `{0}` and `{1}` are marginally independent. -/
theorem configCondIndep_colliderDigraph_bernsteinXor_empty :
    configCondIndep (isProbDist_noisyXorTripleDist (ε := 1) (by norm_num))
      ({0} : Set (Fin 3)) {1} ∅ :=
  isDirectedGlobalMarkov_colliderDigraph_bernsteinXor (by simp) (by simp) (by simp)
    Digraph.dSeparated_colliderDigraph_empty

/-- **Collider activation (explaining away)**: conditioning on `{2}` in `0 → 2 ← 1` destroys
independence between `{0}` and `{1}` under Bernstein's XOR law. -/
theorem not_configCondIndep_colliderDigraph_bernsteinXor_singleton :
    ¬ configCondIndep (isProbDist_noisyXorTripleDist (ε := 1) (by norm_num))
      ({0} : Set (Fin 3)) {1} {2} := by
  set hp := isProbDist_noisyXorTripleDist (ε := 1) (by norm_num)
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint hp (by simp)]
  push Not; refine ⟨fun _ ↦ false, ?_⟩; classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union,
    Set.mem_singleton_iff, noisyXorTripleDist_apply, boolParitySign_apply,
    finThreeBoolEquiv_apply]; norm_num

/-- On `Digraph.colliderDigraph`, `diagTripleDist` violates `{0} ⊥ {1} | ∅`. -/
theorem not_configCondIndep_colliderDigraph_diagTripleDist_empty :
    ¬ configCondIndep isProbDist_diagTripleDist ({0} : Set (Fin 3)) {1} ∅ := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint isProbDist_diagTripleDist (by simp)]
  push Not; refine ⟨fun _ ↦ false, ?_⟩; classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, diagTripleDist_apply,
    finThreeBoolEquiv_apply]; norm_num

/-- Comprehensive non-vacuity and separation witnesses on `Fin 3` and `Fin 3 → Bool`. -/
theorem exists_nontrivial_bayesianNetwork_witnesses :
    ∃ (D : Digraph (Fin 3)) (σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3),
      D ≠ ⊥ ∧ D.IsAcyclic ∧ D.IsTopologicalOrdering σ ∧
      (∃ K : ∀ v : Fin 3, (D.inNeighborSet v → Bool) → Bool → ℝ,
        IsCondProbTableFamily (α := fun _ ↦ Bool) D K) ∧
      (∃ K : ∀ v : Fin 3, (D.inNeighborSet v → Bool) → Bool → ℝ,
        ¬ IsCondProbTableFamily (α := fun _ ↦ Bool) D K) ∧
      (∃ (p : (Fin 3 → Bool) → ℝ) (hp : IsProbDist p),
        HasBayesianFactorization D p ∧ IsDirectedGlobalMarkov D (configCondIndep hp) ∧
        IsDirectedLocalMarkov D (configCondIndep hp) ∧
        IsOrderedMarkov D σ (configCondIndep hp)) ∧
      (∃ (p : (Fin 3 → Bool) → ℝ) (hp : IsProbDist p),
        ¬ HasBayesianFactorization D p ∧ ¬ IsDirectedGlobalMarkov D (configCondIndep hp) ∧
        ¬ IsDirectedLocalMarkov D (configCondIndep hp) ∧
        ¬ IsOrderedMarkov D σ (configCondIndep hp)) := by
  let D := Digraph.colliderDigraph
  have hD_bot : D ≠ ⊥ := by
    intro h; have hadj : D.Adj 0 2 := ⟨.inl rfl, rfl⟩; rw [h] at hadj; exact hadj
  have hD_acyc : D.IsAcyclic := Digraph.isAcyclic_colliderDigraph
  obtain ⟨⟨σ, hσ⟩, -⟩ :=
    Digraph.isTopologicalOrdering_and_not_isTopologicalOrdering_colliderDigraph
  let hp_xor := isProbDist_noisyXorTripleDist (ε := 1) (by norm_num)
  have hfac_xor := hasBayesianFactorization_colliderDigraph_bernsteinXor
  have hGM_xor := isDirectedGlobalMarkov_colliderDigraph_bernsteinXor
  have hLM_xor := hGM_xor.isDirectedLocalMarkov hD_acyc
  have hOM_xor := hLM_xor.isOrderedMarkov hσ (isSemiGraphoid_configCondIndep hp_xor)
  have hnGM_diag : ¬ IsDirectedGlobalMarkov D (configCondIndep isProbDist_diagTripleDist) :=
    fun hGM ↦ not_configCondIndep_colliderDigraph_diagTripleDist_empty
      (hGM (by simp) (by simp) (by simp) Digraph.dSeparated_colliderDigraph_empty)
  have hnfac_diag : ¬ HasBayesianFactorization D diagTripleDist :=
    mt (hasBayesianFactorization_iff_isDirectedGlobalMarkov isProbDist_diagTripleDist hD_acyc).mp
      hnGM_diag
  have hnLM_diag : ¬ IsDirectedLocalMarkov D (configCondIndep isProbDist_diagTripleDist) :=
    mt (isDirectedGlobalMarkov_iff_isDirectedLocalMarkov isProbDist_diagTripleDist hD_acyc).mpr
      hnGM_diag
  have hnOM_diag : ¬ IsOrderedMarkov D σ (configCondIndep isProbDist_diagTripleDist) :=
    mt (isDirectedLocalMarkov_iff_isOrderedMarkov isProbDist_diagTripleDist hD_acyc hσ).mpr
      hnLM_diag
  exact ⟨D, σ, hD_bot, hD_acyc, hσ, ⟨colliderXorCPT, isCondProbTableFamily_colliderXorCPT⟩,
    ⟨fun _ _ _ ↦ 0, fun h0 ↦ not_isProbDist_zero (h0 0 fun _ ↦ false)⟩,
    ⟨noisyXorTripleDist 1, hp_xor, hfac_xor, hGM_xor, hLM_xor, hOM_xor⟩,
    ⟨diagTripleDist, isProbDist_diagTripleDist, hnfac_diag, hnGM_diag, hnLM_diag, hnOM_diag⟩⟩
end ColliderAndWitnesses
end ProbabilityTheory
