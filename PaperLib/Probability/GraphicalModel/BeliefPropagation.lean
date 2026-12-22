module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Exact Sum-Product Message Passing on Trees and the Chow–Liu Decomposition

Synchronous sum-product (belief propagation) message passing on finite undirected graphical models
with node and symmetric pairwise potentials: $|V|$-step convergence on finite acyclic graphs, exact
single-node and edge beliefs on finite trees, a loopy three-cycle counterexample, and marginal
consistency and the Kullback–Leibler decomposition of Chow–Liu tree projections.

## Main declarations
- `ProbabilityTheory.IsSymmPairPotential`, `ProbabilityTheory.edgePotential`,
  `ProbabilityTheory.pairwiseWeight`: symmetric pairwise potentials and graphical weights.
- `ProbabilityTheory.sumProductStep`, `ProbabilityTheory.nodeBelief`,
  `ProbabilityTheory.edgeBelief`, `ProbabilityTheory.subtreeSet`,
  `ProbabilityTheory.subtreeMessage`, `ProbabilityTheory.sumProductFixedPoint`: sum-product
  operator, beliefs, walk-avoiding subtrees, exact subtree messages, and $|V|$-step fixed point.
- `ProbabilityTheory.sumProductStep_iterate_card_eq_of_isAcyclic`,
  `ProbabilityTheory.existsUnique_sumProductStep_eq`,
  `ProbabilityTheory.nodeBelief_sumProductFixedPoint_eq_sum`,
  `ProbabilityTheory.edgeBelief_sumProductFixedPoint_eq_sum`: acyclic convergence and exactness.
- `ProbabilityTheory.loopyUnitMsg`, `ProbabilityTheory.sumProductStep_loopyUnitMsg`,
  `ProbabilityTheory.not_exists_mul_edgeBelief_loopyUnitMsg_eq`: loopy three-cycle counterexample.
- `ProbabilityTheory.nodeMarginal`, `ProbabilityTheory.pairMarginal`, `ProbabilityTheory.edgeRatio`,
  `ProbabilityTheory.treeProjection`, `ProbabilityTheory.isProbDist_treeProjection`,
  `ProbabilityTheory.nodeMarginal_treeProjection`, `ProbabilityTheory.pairMarginal_treeProjection`,
  `ProbabilityTheory.discreteMultiInfo`, `ProbabilityTheory.discreteMultiInfo_eq_discreteKLDiv`,
  `ProbabilityTheory.edgeMutualInfo`, `ProbabilityTheory.discreteKLDiv_treeProjection`: Chow–Liu
  tree projection and Kullback–Leibler identity via `InformationTheory.discreteKLDiv`.

## References

* F. Herrera, U. A. Rozikov, M. V. Velasco, *Ising Models with Hidden Markov Structure:
  Applications to Probabilistic Inference in Machine Learning*, arXiv:2504.13927 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
open scoped BigOperators
namespace ProbabilityTheory

section PairwisePotentials
variable {V : Type*} {α : V → Type*}
/-- A pairwise potential $\psi$ is symmetric if $\psi_{u, v}(a, b) = \psi_{v, u}(b, a)$. -/
def IsSymmPairPotential (ψ : ∀ u v, α u → α v → ℝ) : Prop := ∀ u v a b, ψ u v a b = ψ v u b a

/-- Definitional equality for `IsSymmPairPotential`. -/
lemma isSymmPairPotential_def (ψ : ∀ u v, α u → α v → ℝ) :
    IsSymmPairPotential ψ = ∀ u v a b, ψ u v a b = ψ v u b a := rfl

/-- Symmetry characterization of `IsSymmPairPotential ψ`. -/
@[simp, grind =] lemma isSymmPairPotential_iff {ψ : ∀ u v, α u → α v → ℝ} :
    IsSymmPairPotential ψ ↔ ∀ u v a b, ψ u v a b = ψ v u b a := Iff.rfl

/-- Pointwise symmetry $\psi_{u, v}(a, b) = \psi_{v, u}(b, a)$ of a symmetric pairwise potential. -/
lemma IsSymmPairPotential.eq {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ)
    (u v : V) (a : α u) (b : α v) : ψ u v a b = ψ v u b a := hψ u v a b

/-- Pulling back a symmetric pairwise potential along `f : W → V` preserves symmetry. -/
lemma IsSymmPairPotential.comp {W : Type*} {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ)
    (f : W → V) : IsSymmPairPotential (fun u v (a : α (f u)) (b : α (f v)) ↦ ψ (f u) (f v) a b) :=
  fun u v a b ↦ hψ (f u) (f v) a b

/-- Every vertex type and state-space family admits a symmetric potential. -/
theorem exists_isSymmPairPotential :
    ∃ ψ : ∀ u v, α u → α v → ℝ, IsSymmPairPotential ψ := ⟨fun _ _ _ _ ↦ 1, fun _ _ _ _ ↦ rfl⟩

/-- Nontrivial positive witness for `IsSymmPairPotential` on `Fin 3 → Bool`. -/
theorem exists_nontrivial_isSymmPairPotential :
    ∃ (W : Type) (_ : Fintype W) (_ : Nontrivial W) (ψ : W → W → Bool → Bool → ℝ),
      IsSymmPairPotential ψ :=
  ⟨Fin 3, inferInstance, inferInstance, fun _ _ a b ↦ if a = b then 2 else 1,
    fun _ _ _ _ ↦ by simp only [eq_comm]⟩

/-- Every nontrivial vertex type with nonempty state spaces admits a nonsymmetric potential. -/
theorem exists_not_isSymmPairPotential [Nontrivial V] [∀ v, Nonempty (α v)] :
    ∃ ψ : ∀ u v, α u → α v → ℝ, ¬ IsSymmPairPotential ψ := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; refine ⟨fun w _ _ _ ↦ if w = u then 1 else 0, fun h ↦ ?_⟩
  have heq := h u v (Classical.arbitrary (α u)) (Classical.arbitrary (α v)); simp [huv.symm] at heq

/-- Undirected edge factor $\Psi_e(x) = \psi_{u, v}(x_u, x_v)$ lifted to $\mathrm{Sym2}\, V$. -/
def edgePotential (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) (x : ∀ v, α v)
    (e : Sym2 V) : ℝ := Sym2.lift ⟨fun u v ↦ ψ u v (x u) (x v), fun u v ↦ hψ.eq u v (x u) (x v)⟩ e

/-- Definitional equality for `edgePotential`. -/
lemma edgePotential_def (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) (x : ∀ v, α v)
    (e : Sym2 V) : edgePotential ψ hψ x e =
      Sym2.lift ⟨fun u v ↦ ψ u v (x u) (x v), fun u v ↦ hψ.eq u v (x u) (x v)⟩ e := rfl

/-- Evaluation of `edgePotential` on an unordered pair `s(u, v)`. -/
@[simp, grind =] lemma edgePotential_mk {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ)
    (x : ∀ v, α v) (u v : V) : edgePotential ψ hψ x s(u, v) = ψ u v (x u) (x v) := rfl

/-- Unnormalized pairwise graphical weight $(\prod_v \phi_v(x_v)) \prod_{e \in E(G)} \Psi_e(x)$. -/
noncomputable def pairwiseWeight [Fintype V] (G : SimpleGraph V) (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) (x : ∀ v, α v) : ℝ := by
  classical exact (∏ v : V, φ v (x v)) * ∏ e ∈ G.edgeFinset, edgePotential ψ hψ x e

/-- Explicit product formula for `pairwiseWeight G φ ψ hψ x` given `[Fintype G.edgeSet]`. -/
lemma pairwiseWeight_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) (x : ∀ v, α v) : pairwiseWeight G φ ψ
      hψ x = (∏ v : V, φ v (x v)) * ∏ e ∈ G.edgeFinset, edgePotential ψ hψ x e :=
  congrArg (_ * ·) (Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl)

/-- On the edgeless graph `⊥`, `pairwiseWeight` reduces to the product of node potentials. -/
@[simp, grind =] lemma pairwiseWeight_bot [Fintype V] (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) (x : ∀ v, α v) :
    pairwiseWeight (⊥ : SimpleGraph V) φ ψ hψ x = ∏ v : V, φ v (x v) := by
  classical rw [pairwiseWeight_def, SimpleGraph.edgeFinset_bot, Finset.prod_empty, mul_one]

/-- Nonnegative node and pairwise potentials give nonnegative graphical weights. -/
theorem pairwiseWeight_nonneg [Fintype V] (G : SimpleGraph V) {φ : ∀ v, α v → ℝ}
    {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ) (hφ : ∀ v a, 0 ≤ φ v a)
    (hψ₀ : ∀ u v a b, 0 ≤ ψ u v a b) (x : ∀ v, α v) : 0 ≤ pairwiseWeight G φ ψ hψ x := by
  classical
  rw [pairwiseWeight_def]; exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ hφ v (x v))
    (Finset.prod_nonneg fun e _ ↦ by induction e using Sym2.ind with | _ u v => exact hψ₀ _ _ _ _)

/-- Strictly positive node and pairwise potentials give strictly positive graphical weights. -/
theorem pairwiseWeight_pos [Fintype V] (G : SimpleGraph V) {φ : ∀ v, α v → ℝ}
    {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ) (hφ : ∀ v a, 0 < φ v a)
    (hψ₀ : ∀ u v a b, 0 < ψ u v a b) (x : ∀ v, α v) : 0 < pairwiseWeight G φ ψ hψ x := by
  classical
  rw [pairwiseWeight_def]; exact mul_pos (Finset.prod_pos fun v _ ↦ hφ v (x v))
    (Finset.prod_pos fun e _ ↦ by induction e using Sym2.ind with | _ u v => exact hψ₀ _ _ _ _)
end PairwisePotentials
section SubtreeSet
variable {V : Type*}
/-- Set $V_{u \setminus v}$ of vertices reachable from $u$ in $G$ by a walk avoiding $v$. -/
def subtreeSet (G : SimpleGraph V) (u v : V) : Set V := {w : V | ∃ p : G.Walk u w, v ∉ p.support}

/-- Definitional equality for `subtreeSet`. -/
lemma subtreeSet_def (G : SimpleGraph V) (u v : V) :
    subtreeSet G u v = {w : V | ∃ p : G.Walk u w, v ∉ p.support} := rfl

/-- Membership characterization of `subtreeSet G u v` via $v$-avoiding walks from $u$. -/
@[simp, grind =] lemma mem_subtreeSet_iff {G : SimpleGraph V} {u v w : V} :
    w ∈ subtreeSet G u v ↔ ∃ p : G.Walk u w, v ∉ p.support := Iff.rfl

/-- The excluded vertex $v$ never belongs to `subtreeSet G u v`. -/
lemma notMem_subtreeSet_right (G : SimpleGraph V) (u v : V) : v ∉ subtreeSet G u v :=
  fun ⟨p, hp⟩ ↦ hp p.end_mem_support

/-- Removing the starting vertex $u$ yields the empty set `subtreeSet G u u = ∅`. -/
@[simp] lemma subtreeSet_self (G : SimpleGraph V) (u : V) : subtreeSet G u u = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨p, hp⟩ ↦ hp p.start_mem_support

/-- Whenever $u \ne v$, the starting vertex $u$ belongs to `subtreeSet G u v`. -/
lemma mem_subtreeSet_self_of_ne {G : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    u ∈ subtreeSet G u v := ⟨.nil, by simp [huv.symm]⟩

/-- Extending a $v$-avoiding walk along an edge to $z_2 \ne v$ stays in `subtreeSet G u v`. -/
lemma mem_subtreeSet_of_adj {G : SimpleGraph V} {u v z₁ z₂ : V} (hz₁ : z₁ ∈ subtreeSet G u v)
    (hadj : G.Adj z₁ z₂) (hz₂ : z₂ ≠ v) : z₂ ∈ subtreeSet G u v :=
  let ⟨p, hp⟩ := hz₁; ⟨p.concat hadj, by simp [SimpleGraph.Walk.support_concat, hp, hz₂.symm]⟩

private lemma subtreeSet_child_eq_of_mem {G : SimpleGraph V} (hG : G.IsAcyclic) {r w₁ w₂ z : V}
    (hw₁ : G.Adj r w₁) (hw₂ : G.Adj r w₂) (hz₁ : z ∈ subtreeSet G w₁ r)
    (hz₂ : z ∈ subtreeSet G w₂ r) : w₁ = w₂ := by
  obtain ⟨q₁, hq₁, hr₁⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hz₁
  obtain ⟨q₂, hq₂, hr₂⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hz₂
  simpa using congrArg SimpleGraph.Walk.snd (Subtype.ext_iff.mp ((hG.subsingleton_path r z).elim
    ⟨_, (SimpleGraph.Walk.cons_isPath_iff hw₁ q₁).mpr ⟨hq₁, hr₁⟩⟩
    ⟨_, (SimpleGraph.Walk.cons_isPath_iff hw₂ q₂).mpr ⟨hq₂, hr₂⟩⟩))

private lemma eq_of_adj_root_of_mem_subtreeSet {G : SimpleGraph V} (hG : G.IsAcyclic) {r w z : V}
    (hwr : G.Adj r w) (hzr : G.Adj z r) (hz : z ∈ subtreeSet G w r) : z = w := by
  obtain ⟨q, hq, hrq⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hz
  simpa using (congrArg SimpleGraph.Walk.snd (Subtype.ext_iff.mp ((hG.subsingleton_path r z).elim
    ⟨_, (SimpleGraph.Walk.cons_isPath_iff hwr q).mpr ⟨hq, hrq⟩⟩
    ⟨SimpleGraph.Walk.cons hzr.symm .nil, by simp [G.ne_of_adj hzr.symm]⟩))).symm
end SubtreeSet
section Beliefs
variable {V : Type*} [Fintype V] {α : V → Type*}
/-- Single-node belief $b_r(m)(a) = \phi_r(a) \prod_{u \in N_G(r)} m_{u \to r}(a)$. -/
noncomputable def nodeBelief (G : SimpleGraph V) (φ : ∀ v, α v → ℝ) (m : V → ∀ v, α v → ℝ)
    (r : V) (a : α r) : ℝ := by classical exact φ r a * ∏ u ∈ G.neighborFinset r, m u r a

/-- Functional formula for `nodeBelief G φ m` given `[DecidableRel G.Adj]`. -/
lemma nodeBelief_def (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ∀ v, α v → ℝ)
    (m : V → ∀ v, α v → ℝ) :
    nodeBelief G φ m = fun r a ↦ φ r a * ∏ u ∈ G.neighborFinset r, m u r a := by
  ext r a; exact congrArg (_ * ·) (Finset.prod_congr (by ext u; simp) fun _ _ ↦ rfl)

/-- Pointwise evaluation of `nodeBelief G φ m r a` given `[DecidableRel G.Adj]`. -/
@[simp, grind =] lemma nodeBelief_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ∀ v, α v → ℝ) (m : V → ∀ v, α v → ℝ) (r : V) (a : α r) :
    nodeBelief G φ m r a = φ r a * ∏ u ∈ G.neighborFinset r, m u r a :=
  congrFun (congrFun (nodeBelief_def G φ m) r) a

/-- Pairwise edge belief $b_{u, v}(m)(a, c)$. -/
noncomputable def edgeBelief (G : SimpleGraph V) (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ)
    (m : V → ∀ v, α v → ℝ) (u v : V) (a : α u) (c : α v) : ℝ := by
  classical exact φ u a * φ v c * ψ u v a c * (∏ w ∈ (G.neighborFinset u).filter (· ≠ v), m w u a) *
    (∏ z ∈ (G.neighborFinset v).filter (· ≠ u), m z v c)

/-- Functional formula for `edgeBelief G φ ψ m` given decidable adjacency and inequality. -/
lemma edgeBelief_def (G : SimpleGraph V) [DecidableRel G.Adj] [∀ u, DecidablePred (· ≠ (u : V))]
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (m : V → ∀ v, α v → ℝ) : edgeBelief G φ ψ m =
      fun u v a c ↦ φ u a * φ v c * ψ u v a c *
        (∏ w ∈ (G.neighborFinset u).filter (· ≠ v), m w u a) *
        (∏ z ∈ (G.neighborFinset v).filter (· ≠ u), m z v c) := by
  ext u v a c; exact congrArg₂ _ (congrArg (_ * ·) (Finset.prod_congr (by ext w; simp)
    fun _ _ ↦ rfl)) (Finset.prod_congr (by ext z; simp) fun _ _ ↦ rfl)

/-- Pointwise evaluation of `edgeBelief G φ ψ m u v a c` given decidable adjacency and
inequality. -/
@[simp, grind =] lemma edgeBelief_apply (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) (m : V → ∀ v, α v → ℝ) (u v : V) [DecidablePred (· ≠ v)]
    [DecidablePred (· ≠ u)] (a : α u) (c : α v) : edgeBelief G φ ψ m u v a c =
      φ u a * φ v c * ψ u v a c * (∏ w ∈ (G.neighborFinset u).filter (· ≠ v), m w u a) *
        (∏ z ∈ (G.neighborFinset v).filter (· ≠ u), m z v c) :=
  congrArg₂ _ (congrArg (_ * ·) (Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl))
    (Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl)

/-- Symmetry of `edgeBelief` under swapping endpoints when `ψ` is symmetric. -/
lemma edgeBelief_comm (G : SimpleGraph V) (φ : ∀ v, α v → ℝ) {ψ : ∀ u v, α u → α v → ℝ}
    (hψ : IsSymmPairPotential ψ) (m : V → ∀ v, α v → ℝ) (u v : V) (a : α u) (c : α v) :
    edgeBelief G φ ψ m u v a c = edgeBelief G φ ψ m v u c a := by
  classical simp only [edgeBelief_apply, hψ u v a c]; ring
end Beliefs
section SumProductDefs
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
/-- Synchronous sum-product (belief propagation) update operator $\mathcal{B}_{G, \phi, \psi}$. -/
noncomputable def sumProductStep (G : SimpleGraph V) (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) (m : V → ∀ v, α v → ℝ) (u v : V) (b : α v) : ℝ := by
  classical exact ∑ a : α u, ψ u v a b * φ u a * ∏ w ∈ (G.neighborFinset u).filter (· ≠ v), m w u a

/-- Functional formula for `sumProductStep G φ ψ m` given decidable adjacency and inequality. -/
lemma sumProductStep_def (G : SimpleGraph V) [DecidableRel G.Adj] [∀ v, DecidablePred (· ≠ (v : V))]
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (m : V → ∀ v, α v → ℝ) : sumProductStep G φ ψ m =
      fun u v b ↦ ∑ a, ψ u v a b * φ u a * ∏ w ∈ (G.neighborFinset u).filter (· ≠ v), m w u a := by
  ext u v b; exact Finset.sum_congr rfl fun _ _ ↦
    congrArg (_ * ·) (Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl)

/-- Pointwise evaluation of `sumProductStep G φ ψ m u v b` given decidable adjacency and
inequality. -/
@[simp, grind =] lemma sumProductStep_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (m : V → ∀ v, α v → ℝ) (u v : V)
    [DecidablePred (· ≠ v)] (b : α v) : sumProductStep G φ ψ m u v b =
      ∑ a : α u, ψ u v a b * φ u a * ∏ w ∈ (G.neighborFinset u).filter (· ≠ v), m w u a :=
  Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·) (Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl)

/-- Exact subtree message $m^*_{u \to v}(b)$ summing restricted weight over `subtreeSet G u v`. -/
noncomputable def subtreeMessage (G : SimpleGraph V) (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) (u v : V) (b : α v) : ℝ := by
  classical
  exact if huv : u = v then 0 else
    ∑ y : ∀ w : subtreeSet G u v, α w.val, ψ u v (y ⟨u, mem_subtreeSet_self_of_ne huv⟩) b *
      pairwiseWeight (G.induce (subtreeSet G u v)) (fun w ↦ φ w.val)
        (fun w₁ w₂ ↦ ψ w₁.val w₂.val) (hψ.comp Subtype.val) y

/-- Explicit formula for `subtreeMessage G φ ψ hψ u v b` with explicit decidability and
finiteness instances. -/
lemma subtreeMessage_def (G : SimpleGraph V) (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ)
    (hψ : IsSymmPairPotential ψ) (u v : V) [Decidable (u = v)] [Fintype (subtreeSet G u v)]
    [iF : Fintype (∀ w : subtreeSet G u v, α w.val)] (b : α v) : subtreeMessage G φ ψ hψ u v b =
      if huv : u = v then 0 else ∑ y : ∀ w : subtreeSet G u v, α w.val,
        ψ u v (y ⟨u, mem_subtreeSet_self_of_ne huv⟩) b *
          pairwiseWeight (G.induce (subtreeSet G u v)) (fun w ↦ φ w.val)
            (fun w₁ w₂ ↦ ψ w₁.val w₂.val) (hψ.comp Subtype.val) y := by
  dsimp only [subtreeMessage]; split_ifs with huv
  · rfl
  · refine (congrArg (fun inst ↦ @Finset.sum _ ℝ _ (@Finset.univ _ inst) _)
      (Subsingleton.elim _ iF)).trans (Finset.sum_congr rfl fun y _ ↦ congrArg (_ * ·) ?_)
    exact congrArg (fun inst : Fintype (subtreeSet G u v) ↦
      @pairwiseWeight _ _ inst _ _ _ _ y) (Subsingleton.elim _ _)

/-- Canonical $|V|$-step iterate `(sumProductStep G φ ψ)^[Fintype.card V] 0`. -/
noncomputable def sumProductFixedPoint (G : SimpleGraph V) (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) : V → ∀ v, α v → ℝ := (sumProductStep G φ ψ)^[Fintype.card V] 0

/-- Definitional equality for `sumProductFixedPoint`. -/
lemma sumProductFixedPoint_def (G : SimpleGraph V) (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) :
    sumProductFixedPoint G φ ψ = (sumProductStep G φ ψ)^[Fintype.card V] 0 := rfl

private lemma sumProductStep_congr_on {G : SimpleGraph V} {φ : ∀ v, α v → ℝ}
    {ψ : ∀ u v, α u → α v → ℝ} {m₀ m₁ : V → ∀ v, α v → ℝ} {u v : V}
    (h : ∀ w, G.Adj u w → w ≠ v → m₀ w u = m₁ w u) :
    sumProductStep G φ ψ m₀ u v = sumProductStep G φ ψ m₁ u v := by
  classical
  ext b; simp only [sumProductStep_apply]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (ψ u v a b * φ u a * ·) (Finset.prod_congr rfl ?_)
  intro w hw; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
  exact congrFun (h w hw.1 hw.2) a

private lemma exists_nonbacktracking_walk_of_iterate_ne {G : SimpleGraph V} {φ : ∀ v, α v → ℝ}
    {ψ : ∀ u v, α u → α v → ℝ} {m₀ m₁ : V → ∀ v, α v → ℝ} :
    ∀ (k : ℕ) {u v : V}, (sumProductStep G φ ψ)^[k] m₀ u v ≠ (sumProductStep G φ ψ)^[k] m₁ u v →
      ∃ (x : V) (p : G.Walk u x), p.length = k ∧ List.IsChain (· ≠ ·) (s(v, u) :: p.edges)
  | 0, u, _, _ => ⟨u, .nil, rfl, by simp⟩
  | k + 1, u, v, hne => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hne
    obtain ⟨w, hwu, hwv, hne'⟩ : ∃ w, G.Adj u w ∧ w ≠ v ∧
        (sumProductStep G φ ψ)^[k] m₀ w u ≠ (sumProductStep G φ ψ)^[k] m₁ w u := by
      by_contra! h; exact hne (sumProductStep_congr_on h)
    obtain ⟨x, q, hlen, hchain⟩ := exists_nonbacktracking_walk_of_iterate_ne k hne'
    refine ⟨x, .cons hwu q, by simp [hlen], ?_⟩
    rw [SimpleGraph.Walk.edges_cons, List.isChain_cons_cons]; refine ⟨fun heq ↦ ?_, hchain⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, huw⟩ | ⟨hvw, _⟩; exacts [G.ne_of_adj hwu huw, hwv hvw.symm]

/-- $|V|$ iterations of `sumProductStep` on a finite acyclic graph ignore initial messages. -/
theorem sumProductStep_iterate_card_eq_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (m₀ m₁ : V → ∀ v, α v → ℝ) :
    (sumProductStep G φ ψ)^[Fintype.card V] m₀ = (sumProductStep G φ ψ)^[Fintype.card V] m₁ := by
  ext u v b; by_contra hne; obtain ⟨x, p, hlen, hchain⟩ :=
    exists_nonbacktracking_walk_of_iterate_ne (Fintype.card V) fun h ↦ hne (congrFun h b)
  have hle := ((hG.isPath_iff_isChain p).mpr hchain.tail).support_nodup.length_le_card
  rw [p.length_support, hlen] at hle; omega

/-- $|V|$ iterations of `sumProductStep` on a finite acyclic graph reach `sumProductFixedPoint`. -/
theorem sumProductStep_iterate_card_eq {G : SimpleGraph V} (hG : G.IsAcyclic) (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) (m₀ : V → ∀ v, α v → ℝ) :
    (sumProductStep G φ ψ)^[Fintype.card V] m₀ = sumProductFixedPoint G φ ψ :=
  sumProductStep_iterate_card_eq_of_isAcyclic hG φ ψ m₀ 0

/-- On any finite acyclic graph, `sumProductFixedPoint` is a fixed point of `sumProductStep`. -/
@[simp] theorem sumProductStep_sumProductFixedPoint {G : SimpleGraph V} (hG : G.IsAcyclic)
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) :
    sumProductStep G φ ψ (sumProductFixedPoint G φ ψ) = sumProductFixedPoint G φ ψ := by
  rw [sumProductFixedPoint_def, ← Function.iterate_succ_apply' (sumProductStep G φ ψ),
    Function.iterate_succ_apply, sumProductStep_iterate_card_eq hG, sumProductFixedPoint_def]

/-- On any finite acyclic graph, `sumProductStep` possesses a unique fixed point. -/
theorem existsUnique_sumProductStep_eq {G : SimpleGraph V} (hG : G.IsAcyclic) (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) : ∃! mStar : V → ∀ v, α v → ℝ, sumProductStep G φ ψ mStar = mStar :=
  ⟨sumProductFixedPoint G φ ψ, sumProductStep_sumProductFixedPoint hG φ ψ, fun m hm ↦ by
    rw [← Function.iterate_fixed hm (Fintype.card V), sumProductStep_iterate_card_eq hG]⟩
end SumProductDefs
section SubsetWeightHelpers
variable {V : Type*}
private noncomputable def subtreeFinset [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V := by
  classical exact (subtreeSet G u v).toFinset

private lemma mem_subtreeFinset_iff [Fintype V] {G : SimpleGraph V} {u v z : V} :
    z ∈ subtreeFinset G u v ↔ z ∈ subtreeSet G u v := by dsimp only [subtreeFinset]; simp

private noncomputable def subEdges [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    Finset (Sym2 V) := by classical exact G.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ U

private lemma mem_subEdges_iff [Fintype V] {G : SimpleGraph V} {U : Finset V} {e : Sym2 V} :
    e ∈ subEdges G U ↔ e ∈ G.edgeSet ∧ ∀ z ∈ e, z ∈ U := by dsimp only [subEdges]; simp

private noncomputable def subEdgeVal {α : V → Type*} (ψ : ∀ u v, α u → α v → ℝ)
    (hψ : IsSymmPairPotential ψ) (U : Finset V) (y : ∀ z : ↥U, α z.val) (e : Sym2 V) : ℝ := by
  classical
  exact Sym2.lift ⟨fun z₁ z₂ ↦
      if h : z₁ ∈ U ∧ z₂ ∈ U then ψ z₁ z₂ (y ⟨z₁, h.1⟩) (y ⟨z₂, h.2⟩) else 1, fun z₁ z₂ ↦ by
      dsimp only; by_cases h₁ : z₁ ∈ U <;> by_cases h₂ : z₂ ∈ U <;> simp [h₁, h₂, hψ.eq]⟩ e

private lemma subEdgeVal_mk {α : V → Type*} (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ)
    {U : Finset V} (y : ∀ z : ↥U, α z.val) {z₁ z₂ : V} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    subEdgeVal ψ hψ U y s(z₁, z₂) = ψ z₁ z₂ (y ⟨z₁, hz₁⟩) (y ⟨z₂, hz₂⟩) := by
  dsimp only [subEdgeVal]; simp [hz₁, hz₂]

private noncomputable def subsetWeight [Fintype V] {α : V → Type*} (G : SimpleGraph V)
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) (U : Finset V)
    (y : ∀ z : ↥U, α z.val) : ℝ :=
  (∏ z ∈ U.attach, φ z.val (y z)) * ∏ e ∈ subEdges G U, subEdgeVal ψ hψ U y e

private lemma subsetWeight_singleton [Fintype V] {α : V → Type*} (G : SimpleGraph V)
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) (r : V)
    (y : ∀ z : ↥({r} : Finset V), α z.val) :
    subsetWeight G φ ψ hψ {r} y = φ r (y ⟨r, Finset.mem_singleton_self r⟩) := by
  have hsub : subEdges G {r} = ∅ := by ext e; induction e using Sym2.ind with | _ z₁ z₂ =>
      simp only [mem_subEdges_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_singleton,
        SimpleGraph.mem_edgeSet, Finset.notMem_empty, iff_false, not_and]
      rintro hadj rfl rfl; exact G.loopless.irrefl _ hadj
  rw [subsetWeight, hsub, Finset.prod_empty, mul_one]
  exact Finset.prod_eq_single (⟨r, Finset.mem_singleton_self r⟩ : ↥({r} : Finset V))
    (fun z _ hz ↦ False.elim (hz (Subtype.ext (Finset.mem_singleton.mp z.property))))
    (fun h ↦ False.elim (h (Finset.mem_attach _ _)))

private def piFinsetUnionEquiv [DecidableEq V] {α : V → Type*} {A B : Finset V}
    (hAB : Disjoint A B) : ((∀ z : ↥A, α z.val) × (∀ z : ↥B, α z.val)) ≃
        (∀ z : ↥(A ∪ B), α z.val) where
  toFun p z := if hz : z.val ∈ A then p.1 ⟨z.val, hz⟩
    else p.2 ⟨z.val, (Finset.mem_union.mp z.property).resolve_left hz⟩
  invFun y := (fun z ↦ y ⟨z.val, Finset.mem_union_left B z.property⟩,
    fun z ↦ y ⟨z.val, Finset.mem_union_right A z.property⟩)
  left_inv p := Prod.ext (funext fun z ↦ by simp [z.property])
    (funext fun z ↦ by simp [Finset.disjoint_right.mp hAB z.property])
  right_inv y := funext fun z ↦ by by_cases hz : z.val ∈ A <;> simp [hz]

private lemma subsetWeight_union_bridge [Fintype V] [DecidableEq V] {α : V → Type*}
    (G : SimpleGraph V) (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ)
    {A B : Finset V} (hAB : Disjoint A B) {w r : V} (hw : w ∈ A) (hr : r ∈ B) (hadj : G.Adj w r)
    (hedges : ∀ ⦃z₁ z₂ : V⦄, G.Adj z₁ z₂ → z₁ ∈ A → z₂ ∈ B → z₁ = w ∧ z₂ = r)
    (yA : ∀ z : ↥A, α z.val) (yB : ∀ z : ↥B, α z.val) :
    subsetWeight G φ ψ hψ (A ∪ B) (piFinsetUnionEquiv hAB (yA, yB)) = ψ w r (yA ⟨w, hw⟩)
      (yB ⟨r, hr⟩) * subsetWeight G φ ψ hψ A yA * subsetWeight G φ ψ hψ B yB := by
  set y := piFinsetUnionEquiv hAB (yA, yB)
  have hyA (z : V) (hz : z ∈ A) : y ⟨z, Finset.mem_union_left B hz⟩ = yA ⟨z, hz⟩ := by
    simp [y, piFinsetUnionEquiv, hz]
  have hyB (z : V) (hz : z ∈ B) : y ⟨z, Finset.mem_union_right A hz⟩ = yB ⟨z, hz⟩ := by
    simp [y, piFinsetUnionEquiv, Finset.disjoint_right.mp hAB hz]
  have h1 (U : Finset V) (f : ∀ z : ↥U, α z.val) : (∏ z ∈ U.attach, φ z.val (f z)) =
      ∏ x ∈ U, if hx : x ∈ U then φ x (f ⟨x, hx⟩) else 1 := by
    rw [← Finset.prod_attach U]; exact Finset.prod_congr rfl fun z _ ↦ by simp [z.property]
  have hnode : (∏ z ∈ (A ∪ B).attach, φ z.val (y z)) =
      (∏ z ∈ A.attach, φ z.val (yA z)) * (∏ z ∈ B.attach, φ z.val (yB z)) := by
    rw [h1, h1, h1, Finset.prod_union hAB]; exact congrArg₂ _
      (Finset.prod_congr rfl fun x hx ↦ by simp [Finset.mem_union_left B hx, hx, hyA x hx])
      (Finset.prod_congr rfl fun x hx ↦ by simp [Finset.mem_union_right A hx, hx, hyB x hx])
  have hE_eq : subEdges G (A ∪ B) = insert s(w, r) (subEdges G A ∪ subEdges G B) := by
    ext e; induction e using Sym2.ind with | _ z₁ z₂ =>
      simp only [mem_subEdges_iff, Finset.mem_insert, Finset.mem_union, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, SimpleGraph.mem_edgeSet]
      refine ⟨fun ⟨hzadj, h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases h₁ with h₁A | h₁B <;> rcases h₂ with h₂A | h₂B
        · exact Or.inr (Or.inl ⟨hzadj, h₁A, h₂A⟩)
        · obtain ⟨rfl, rfl⟩ := hedges hzadj h₁A h₂B; exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := hedges hzadj.symm h₂A h₁B; exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr ⟨hzadj, h₁B, h₂B⟩)
      · rcases h with heq | ⟨hzadj, h₁, h₂⟩ | ⟨hzadj, h₁, h₂⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨hadj, Or.inl hw, Or.inr hr⟩, ⟨hadj.symm, Or.inr hr, Or.inl hw⟩]
        · exact ⟨hzadj, Or.inl h₁, Or.inl h₂⟩
        · exact ⟨hzadj, Or.inr h₁, Or.inr h₂⟩
  have hnot_mem : s(w, r) ∉ subEdges G A ∪ subEdges G B := fun hmem ↦ by
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · exact Finset.disjoint_left.mp hAB ((mem_subEdges_iff.mp hmem).2 r (Sym2.mem_mk_right w r)) hr
    · exact Finset.disjoint_left.mp hAB hw ((mem_subEdges_iff.mp hmem).2 w (Sym2.mem_mk_left w r))
  have hdisj_E : Disjoint (subEdges G A) (subEdges G B) := Finset.disjoint_left.mpr
    fun e heA heB ↦ by induction e using Sym2.ind with | _ z₁ z₂ =>
      exact Finset.disjoint_left.mp hAB ((mem_subEdges_iff.mp heA).2 z₁ (Sym2.mem_mk_left z₁ z₂))
        ((mem_subEdges_iff.mp heB).2 z₁ (Sym2.mem_mk_left z₁ z₂))
  have hcongr_E (U : Finset V) (hsub : U ⊆ A ∪ B) (f : ∀ z : ↥U, α z.val)
      (hf : ∀ z (hz : z ∈ U), y ⟨z, hsub hz⟩ = f ⟨z, hz⟩) :
      (∏ e ∈ subEdges G U, subEdgeVal ψ hψ (A ∪ B) y e) =
        ∏ e ∈ subEdges G U, subEdgeVal ψ hψ U f e := Finset.prod_congr rfl fun e he ↦ by
    induction e using Sym2.ind with | _ z₁ z₂ =>
      have hz := (mem_subEdges_iff.mp he).2
      have hz₁ := hz z₁ (Sym2.mem_mk_left z₁ z₂); have hz₂ := hz z₂ (Sym2.mem_mk_right z₁ z₂)
      rw [subEdgeVal_mk ψ hψ y (hsub hz₁) (hsub hz₂), subEdgeVal_mk ψ hψ f hz₁ hz₂,
        hf z₁ hz₁, hf z₂ hz₂]
  rw [subsetWeight, subsetWeight, subsetWeight, hnode, hE_eq, Finset.prod_insert hnot_mem,
    Finset.prod_union hdisj_E, subEdgeVal_mk ψ hψ y (Finset.mem_union_left B hw)
      (Finset.mem_union_right A hr), hyA w hw, hyB r hr,
    hcongr_E A Finset.subset_union_left yA hyA, hcongr_E B Finset.subset_union_right yB hyB]; ring

private lemma pairwiseWeight_eq_subsetWeight_of_univ [Fintype V] {α : V → Type*} (G : SimpleGraph V)
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) {U : Finset V}
    (hU : ∀ v, v ∈ U) (x : ∀ v, α v) :
    pairwiseWeight G φ ψ hψ x = subsetWeight G φ ψ hψ U (fun z ↦ x z.val) := by
  classical
  rw [pairwiseWeight_def, subsetWeight]
  let eV : V ≃ ↥U := ⟨fun v ↦ ⟨v, hU v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine congrArg₂ _ (Finset.prod_equiv eV (by simp) fun _ _ ↦ rfl) ?_
  rw [show subEdges G U = G.edgeFinset by ext e; simp [mem_subEdges_iff, hU]]
  exact Finset.prod_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ z₁ z₂ =>
    rw [edgePotential_mk, subEdgeVal_mk ψ hψ _ (hU z₁) (hU z₂)]
end SubsetWeightHelpers
section SumProductExactness
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
private lemma subtreeMessage_eq_sum_subsetWeight [DecidableEq V] (G : SimpleGraph V)
    (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) {u v : V}
    (huv : u ≠ v) (hu : u ∈ subtreeFinset G u v) (b : α v) :
    subtreeMessage G φ ψ hψ u v b = ∑ y : ∀ z : ↥(subtreeFinset G u v), α z.val,
      ψ u v (y ⟨u, hu⟩) b * subsetWeight G φ ψ hψ (subtreeFinset G u v) y := by
  classical
  rw [subtreeMessage_def, dite_eq_right_of_eq_false (eq_false huv)]
  let eY : (∀ w : subtreeSet G u v, α w.val) ≃ (∀ z : ↥(subtreeFinset G u v), α z.val) :=
    ⟨fun y z ↦ y ⟨z.val, mem_subtreeFinset_iff.mp z.property⟩,
      fun y z ↦ y ⟨z.val, mem_subtreeFinset_iff.mpr z.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eW : subtreeSet G u v ≃ ↥(subtreeFinset G u v) :=
    ⟨fun w ↦ ⟨w.val, mem_subtreeFinset_iff.mpr w.property⟩,
      fun z ↦ ⟨z.val, mem_subtreeFinset_iff.mp z.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv eY _ _ fun y ↦ congrArg (_ * ·) ?_; rw [pairwiseWeight_def, subsetWeight]
  refine congrArg₂ _ (Finset.prod_equiv eW (by simp) fun _ _ ↦ rfl)
    (Finset.prod_bij (fun e' _ ↦ Sym2.map Subtype.val e') ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_ ?_)
  · intro e' he'; induction e' using Sym2.ind with | _ w₁ w₂ =>
      exact mem_subEdges_iff.mpr ⟨(G.induce _).mem_edgeFinset.mp he',
        by simp [mem_subtreeFinset_iff.mpr w₁.property, mem_subtreeFinset_iff.mpr w₂.property]⟩
  · intro e he; induction e using Sym2.ind with | _ z₁ z₂ =>
      obtain ⟨hadj, hz⟩ := mem_subEdges_iff.mp he
      exact ⟨s(⟨z₁, mem_subtreeFinset_iff.mp (hz z₁ (Sym2.mem_mk_left z₁ z₂))⟩,
        ⟨z₂, mem_subtreeFinset_iff.mp (hz z₂ (Sym2.mem_mk_right z₁ z₂))⟩),
        (G.induce _).mem_edgeFinset.mpr hadj, by simp⟩
  · intro e' _; induction e' using Sym2.ind with | _ w₁ w₂ => simp [eY,
      subEdgeVal_mk ψ hψ _ (mem_subtreeFinset_iff.mpr w₁.property)
          (mem_subtreeFinset_iff.mpr w₂.property)]

private lemma sum_subsetWeight_congr [DecidableEq V] (G : SimpleGraph V) (φ : ∀ v, α v → ℝ)
    (ψ : ∀ u v, α u → α v → ℝ) (hψ : IsSymmPairPotential ψ) {U₁ U₂ : Finset V} (hU : U₁ = U₂)
    {r : V} (hr₁ : r ∈ U₁) [DecidableEq (α r)] (a : α r) :
    (∑ y : ∀ z : ↥U₁, α z.val, if y ⟨r, hr₁⟩ = a then subsetWeight G φ ψ hψ U₁ y else 0) =
    (∑ y : ∀ z : ↥U₂, α z.val, if y ⟨r, hU ▸ hr₁⟩ = a then subsetWeight G φ ψ hψ U₂ y else 0) := by
  subst hU; rfl

private lemma sum_subsetWeight_insert_biUnion [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ)
    (hψ : IsSymmPairPotential ψ) (r : V) [DecidableEq (α r)] {I : Finset V}
    (hI : I ⊆ G.neighborFinset r) (a : α r) :
    (∑ y : ∀ z : ↥(insert r (I.biUnion fun w ↦ subtreeFinset G w r)), α z.val,
      if y ⟨r, Finset.mem_insert_self r _⟩ = a then
        subsetWeight G φ ψ hψ (insert r (I.biUnion fun w ↦ subtreeFinset G w r)) y else 0) =
      φ r a * ∏ w ∈ I, subtreeMessage G φ ψ hψ w r a := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one, sum_subsetWeight_congr G φ ψ hψ
      (by simp : insert r ((∅ : Finset V).biUnion fun w ↦ subtreeFinset G w r) = {r})
      (Finset.mem_insert_self r _) a]
    let hequiv : α r ≃ (∀ z : ↥({r} : Finset V), α z.val) :=
      ⟨fun b z ↦ (Finset.mem_singleton.mp z.property).symm ▸ b,
        fun y ↦ y ⟨r, Finset.mem_singleton_self r⟩, fun _ ↦ rfl,
        fun y ↦ by funext ⟨z, hz⟩; obtain rfl := Finset.mem_singleton.mp hz; rfl⟩
    rw [← hequiv.sum_comp]; simp_rw [show ∀ b : α r, hequiv b ⟨r, Finset.mem_singleton_self r⟩ = b
      from fun _ ↦ rfl, show ∀ b : α r, subsetWeight G φ ψ hψ {r} (hequiv b) = φ r b from
        fun b ↦ subsetWeight_singleton G φ ψ hψ r (hequiv b)]; simp
  | @insert w I hw_not_mem ih =>
    have hwr := (SimpleGraph.mem_neighborFinset G r w).mp (hI (Finset.mem_insert_self w I))
    have hI' : I ⊆ G.neighborFinset r := fun z hz ↦ hI (Finset.mem_insert_of_mem hz)
    let A := subtreeFinset G w r; let B := insert r (I.biUnion fun x ↦ subtreeFinset G x r)
    have hU_eq : insert r ((insert w I).biUnion fun x ↦ subtreeFinset G x r) = A ∪ B := by
      ext z; simp only [A, B, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union]
      exact ⟨by rintro (rfl | ⟨x, rfl | hxI, hzx⟩)
        <;> [exact Or.inr (Or.inl rfl); exact Or.inl hzx; exact Or.inr (Or.inr ⟨x, hxI, hzx⟩)],
        by rintro (hzw | rfl | ⟨x, hxI, hzx⟩)
        <;> [exact Or.inr ⟨w, Or.inl rfl, hzw⟩; exact Or.inl rfl;
          exact Or.inr ⟨x, Or.inr hxI, hzx⟩]⟩
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
      rw [mem_subtreeFinset_iff] at hzA; rcases Finset.mem_insert.mp hzB with rfl | hzI
      · exact notMem_subtreeSet_right G w z hzA
      · obtain ⟨w', hw'I, hzw'⟩ := Finset.mem_biUnion.mp hzI
        exact hw_not_mem (subtreeSet_child_eq_of_mem hG hwr
          ((SimpleGraph.mem_neighborFinset G r w').mp (hI' hw'I)) hzA
          (mem_subtreeFinset_iff.mp hzw') ▸ hw'I)
    have hwA : w ∈ A := mem_subtreeFinset_iff.mpr (mem_subtreeSet_self_of_ne (G.ne_of_adj hwr).symm)
    have hrB : r ∈ B := Finset.mem_insert_self r _
    have hedges : ∀ ⦃z₁ z₂ : V⦄, G.Adj z₁ z₂ → z₁ ∈ A → z₂ ∈ B → z₁ = w ∧ z₂ = r := by
      intro z₁ z₂ hzad hz₁A hz₂B; rw [mem_subtreeFinset_iff] at hz₁A
      rcases Finset.mem_insert.mp hz₂B with rfl | hz₂I
      · exact ⟨eq_of_adj_root_of_mem_subtreeSet hG hwr hzad hz₁A, rfl⟩
      · obtain ⟨w', hw'I, hzw'⟩ := Finset.mem_biUnion.mp hz₂I; rw [mem_subtreeFinset_iff] at hzw'
        exact False.elim (hw_not_mem (subtreeSet_child_eq_of_mem hG hwr
          ((SimpleGraph.mem_neighborFinset G r w').mp (hI' hw'I))
          (mem_subtreeSet_of_adj hz₁A hzad (fun h ↦ notMem_subtreeSet_right G w' r (h ▸ hzw')))
          hzw' ▸ hw'I))
    rw [sum_subsetWeight_congr G φ ψ hψ hU_eq (Finset.mem_insert_self r _) a,
      ← (piFinsetUnionEquiv hAB).sum_comp, Fintype.sum_prod_type]
    simp_rw [show ∀ (yA : ∀ z : ↥A, α z.val) (yB : ∀ z : ↥B, α z.val) (hrU : r ∈ A ∪ B),
        piFinsetUnionEquiv hAB (yA, yB) ⟨r, hrU⟩ = yB ⟨r, hrB⟩ from
        fun _ _ _ ↦ by simp [piFinsetUnionEquiv, Finset.disjoint_right.mp hAB hrB],
      subsetWeight_union_bridge G φ ψ hψ hAB hwA hrB hwr.symm hedges]; rw [Finset.sum_comm]
    have hinner (yB : ∀ z : ↥B, α z.val) : (∑ yA : ∀ z : ↥A, α z.val, if yB ⟨r, hrB⟩ = a then
        ψ w r (yA ⟨w, hwA⟩) (yB ⟨r, hrB⟩) * subsetWeight G φ ψ hψ A yA * subsetWeight G φ ψ hψ B yB
        else 0) = subtreeMessage G φ ψ hψ w r a *
          if yB ⟨r, hrB⟩ = a then subsetWeight G φ ψ hψ B yB else 0 := by
      by_cases hyB : yB ⟨r, hrB⟩ = a
      · simp_rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hyB)]; subst hyB
        rw [subtreeMessage_eq_sum_subsetWeight G φ ψ hψ (G.ne_of_adj hwr).symm hwA, Finset.sum_mul]
      · simp_rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hyB h), mul_zero, Finset.sum_const_zero]
    simp_rw [hinner]; rw [← Finset.mul_sum, ih hI', Finset.prod_insert hw_not_mem]; ring

private lemma sum_subsetWeight_subtreeFinset_eq [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (φ : ∀ v, α v → ℝ) (ψ : ∀ u v, α u → α v → ℝ)
    (hψ : IsSymmPairPotential ψ) {u v : V} (hadj : G.Adj u v) [DecidableEq (α u)]
    (hu : u ∈ subtreeFinset G u v) (a : α u) : (∑ y : ∀ z : ↥(subtreeFinset G u v), α z.val,
      if y ⟨u, hu⟩ = a then subsetWeight G φ ψ hψ (subtreeFinset G u v) y else 0) =
      φ u a * ∏ w ∈ (G.neighborFinset u).filter (· ≠ v), subtreeMessage G φ ψ hψ w u a := by
  have hS : subtreeFinset G u v =
      insert u (((G.neighborFinset u).filter (· ≠ v)).biUnion fun w ↦ subtreeFinset G w u) := by
    ext z; simp only [mem_subtreeFinset_iff, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
    · by_cases hzu : z = u; · exact Or.inl hzu
      obtain ⟨p, hp, hvp⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hz
      have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hzu)
      exact Or.inr ⟨p.snd, ⟨p.adj_snd hnil, fun hwv ↦ hvp
        (hwv ▸ List.mem_of_mem_tail (p.snd_mem_tail_support hnil))⟩,
        p.tail, (p.support_tail_of_not_nil hnil) ▸ hp.start_notMem_tail_support⟩
    · rcases h with rfl | ⟨w, ⟨hwu, hwv⟩, hzw⟩
      · exact mem_subtreeSet_self_of_ne (G.ne_of_adj hadj)
      · obtain ⟨q, hq, huq⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hzw
        have hp := (SimpleGraph.Walk.cons_isPath_iff hwu q).mpr ⟨hq, huq⟩
        exact ⟨SimpleGraph.Walk.cons hwu q, fun hv ↦ hwv (by simpa using
          (hG.eq_snd_of_adj_start hp hadj hv).symm)⟩
  rw [sum_subsetWeight_congr G φ ψ hψ hS hu a]
  exact sum_subsetWeight_insert_biUnion hG φ ψ hψ u (Finset.filter_subset _ _) a

/-- On any finite acyclic graph, `subtreeMessage` satisfies `sumProductStep` on adjacent pairs. -/
theorem sumProductStep_subtreeMessage_of_adj {G : SimpleGraph V} (hG : G.IsAcyclic)
    (φ : ∀ v, α v → ℝ) {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ) {u v : V}
    (hadj : G.Adj u v) (b : α v) :
    sumProductStep G φ ψ (subtreeMessage G φ ψ hψ) u v b = subtreeMessage G φ ψ hψ u v b := by
  classical
  have huv := G.ne_of_adj hadj
  have hu : u ∈ subtreeFinset G u v := mem_subtreeFinset_iff.mpr (mem_subtreeSet_self_of_ne huv)
  rw [sumProductStep_apply, subtreeMessage_eq_sum_subsetWeight G φ ψ hψ huv hu b]
  simp_rw [mul_assoc (ψ u v _ b), ← sum_subsetWeight_subtreeFinset_eq hG φ ψ hψ hadj hu,
    Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ by simp

/-- On any finite acyclic graph, `sumProductFixedPoint` equals `subtreeMessage` along edges. -/
theorem sumProductFixedPoint_eq_subtreeMessage {G : SimpleGraph V} (hG : G.IsAcyclic)
    (φ : ∀ v, α v → ℝ) {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ) {u v : V}
    (hadj : G.Adj u v) : sumProductFixedPoint G φ ψ u v = subtreeMessage G φ ψ hψ u v := by
  have hiter (k : ℕ) : ∀ {w z : V}, G.Adj w z →
      (sumProductStep G φ ψ)^[k] (subtreeMessage G φ ψ hψ) w z = subtreeMessage G φ ψ hψ w z := by
    induction k with | zero => intro _ _ _; rfl | succ k ih =>
      intro w z hwz; rw [Function.iterate_succ_apply', sumProductStep_congr_on fun t hwt _ ↦ ih
        hwt.symm]; ext b; exact sumProductStep_subtreeMessage_of_adj hG φ hψ hwz b
  rw [← sumProductStep_iterate_card_eq hG φ ψ (subtreeMessage G φ ψ hψ)]
  exact hiter (Fintype.card V) hadj
end SumProductExactness
section TreeBeliefExactness
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
/-- Exact single-node marginal on finite trees via `nodeBelief` at `sumProductFixedPoint`. -/
theorem nodeBelief_sumProductFixedPoint_eq_sum {T : SimpleGraph V} (hT : T.IsTree)
    (φ : ∀ v, α v → ℝ) {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ) (r : V)
    [DecidableEq (α r)] (a : α r) : nodeBelief T φ (sumProductFixedPoint T φ ψ) r a =
      ∑ x : ∀ v, α v, if x r = a then pairwiseWeight T φ ψ hψ x else 0 := by
  classical
  let U := insert r ((T.neighborFinset r).biUnion fun w ↦ subtreeFinset T w r)
  have hU (z : V) : z ∈ U := by
    simp only [U, Finset.mem_insert, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset,
      mem_subtreeFinset_iff]; by_cases hzr : z = r; · exact Or.inl hzr
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath r z
    have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hzr)
    exact Or.inr ⟨p.snd, p.adj_snd hnil, p.tail,
      (p.support_tail_of_not_nil hnil) ▸ hp.start_notMem_tail_support⟩
  rw [nodeBelief_apply, show (∏ u ∈ T.neighborFinset r, sumProductFixedPoint T φ ψ u r a) =
      ∏ u ∈ T.neighborFinset r, subtreeMessage T φ ψ hψ u r a from
    Finset.prod_congr rfl fun u hu ↦ congrFun (sumProductFixedPoint_eq_subtreeMessage hT.isAcyclic
      φ hψ ((SimpleGraph.mem_neighborFinset T r u).mp hu).symm) a,
    ← sum_subsetWeight_insert_biUnion hT.isAcyclic φ ψ hψ r Finset.Subset.rfl a]
  let eU : (∀ v, α v) ≃ (∀ z : ↥U, α z.val) :=
    ⟨fun x z ↦ x z.val, fun y v ↦ y ⟨v, hU v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  symm; refine Fintype.sum_equiv eU _ _ fun x ↦ by
    by_cases hxr : x r = a <;> simp [U, eU, hxr, pairwiseWeight_eq_subsetWeight_of_univ T φ ψ hψ hU]

/-- Summing `nodeBelief` at `sumProductFixedPoint` on a finite tree recovers the partition sum. -/
theorem sum_nodeBelief_sumProductFixedPoint {T : SimpleGraph V} (hT : T.IsTree) (φ : ∀ v, α v → ℝ)
    {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ) (r : V) :
    ∑ a : α r, nodeBelief T φ (sumProductFixedPoint T φ ψ) r a =
      ∑ x : ∀ v, α v, pairwiseWeight T φ ψ hψ x := by
  classical simp_rw [nodeBelief_sumProductFixedPoint_eq_sum hT φ hψ r]; rw [Finset.sum_comm]; simp

/-- Exact pairwise edge marginal on finite trees via `edgeBelief` at `sumProductFixedPoint`. -/
theorem edgeBelief_sumProductFixedPoint_eq_sum {T : SimpleGraph V} (hT : T.IsTree)
    (φ : ∀ v, α v → ℝ) {ψ : ∀ u v, α u → α v → ℝ} (hψ : IsSymmPairPotential ψ) {u v : V}
    (hadj : T.Adj u v) [DecidableEq (α u)] [DecidableEq (α v)] (a : α u) (c : α v) :
    edgeBelief T φ ψ (sumProductFixedPoint T φ ψ) u v a c =
      ∑ x : ∀ w, α w, if x u = a ∧ x v = c then pairwiseWeight T φ ψ hψ x else 0 := by
  classical
  let A := subtreeFinset T u v; let B := subtreeFinset T v u
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
    obtain ⟨p₁, hp₁, hv₁⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr
      (mem_subtreeFinset_iff.mp hzA)
    obtain ⟨p₂, hp₂, hu₂⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr
      (mem_subtreeFinset_iff.mp hzB)
    have heq : p₁ = SimpleGraph.Walk.cons hadj p₂ := Subtype.ext_iff.mp
      ((hT.isAcyclic.subsingleton_path u z).elim ⟨_, hp₁⟩
        ⟨_, (SimpleGraph.Walk.cons_isPath_iff hadj p₂).mpr ⟨hp₂, hu₂⟩⟩)
    exact hv₁ (heq ▸ (SimpleGraph.Walk.support_cons hadj p₂).symm ▸
      List.mem_cons_of_mem u p₂.start_mem_support)
  have hU (z : V) : z ∈ A ∪ B := by
    simp only [Finset.mem_union, A, B, mem_subtreeFinset_iff]
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath u z; by_cases hv : v ∈ p.support
    · obtain ⟨p₀, p₁, _, _, happ⟩ := hp.mem_support_iff_exists_append.mp hv
      refine Or.inr ⟨p₁, fun hu₁ ↦ ?_⟩; have hnd := (happ ▸ hp).support_nodup
      rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnd
      rcases List.mem_cons.mp (SimpleGraph.Walk.cons_tail_support p₁ ▸ hu₁) with huv | htail
      exacts [T.ne_of_adj hadj huv, hnd.2.2 u p₀.start_mem_support u htail rfl]
    · exact Or.inl ⟨p, hv⟩
  have huA : u ∈ A := mem_subtreeFinset_iff.mpr (mem_subtreeSet_self_of_ne (T.ne_of_adj hadj))
  have hvB : v ∈ B := mem_subtreeFinset_iff.mpr (mem_subtreeSet_self_of_ne (T.ne_of_adj hadj).symm)
  have hedges : ∀ ⦃z₁ z₂ : V⦄, T.Adj z₁ z₂ → z₁ ∈ A → z₂ ∈ B → z₁ = u ∧ z₂ = v := by
    intro z₁ z₂ hzad hz₁A hz₂B; rw [mem_subtreeFinset_iff] at hz₁A hz₂B; by_cases hz₂v : z₂ = v
    · subst hz₂v; exact ⟨eq_of_adj_root_of_mem_subtreeSet hT.isAcyclic hadj.symm hzad hz₁A, rfl⟩
    · exact False.elim (Finset.disjoint_left.mp hAB
        (mem_subtreeFinset_iff.mpr (mem_subtreeSet_of_adj hz₁A hzad hz₂v))
        (mem_subtreeFinset_iff.mpr hz₂B))
  let eAB : (∀ w, α w) ≃ (∀ z : ↥(A ∪ B), α z.val) :=
    ⟨fun x z ↦ x z.val, fun y w ↦ y ⟨w, hU w⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_eq : (∑ x : ∀ w, α w, if x u = a ∧ x v = c then pairwiseWeight T φ ψ hψ x else 0) =
      ∑ y : ∀ z : ↥(A ∪ B), α z.val, if y ⟨u, Finset.mem_union_left B huA⟩ = a ∧
        y ⟨v, Finset.mem_union_right A hvB⟩ = c then subsetWeight T φ ψ hψ (A ∪ B) y else 0 :=
    Fintype.sum_equiv eAB _ _ fun x ↦ by by_cases hx : x u = a ∧ x v = c <;>
      simp [eAB, hx, pairwiseWeight_eq_subsetWeight_of_univ T φ ψ hψ hU x]
  rw [hsum_eq, ← (piFinsetUnionEquiv hAB).sum_comp, Fintype.sum_prod_type]
  simp_rw [show ∀ (yA : ∀ z : ↥A, α z.val) (yB : ∀ z : ↥B, α z.val),
      piFinsetUnionEquiv hAB (yA, yB) ⟨u, Finset.mem_union_left B huA⟩ = yA ⟨u, huA⟩ from
        fun _ _ ↦ by simp [piFinsetUnionEquiv, huA],
    show ∀ (yA : ∀ z : ↥A, α z.val) (yB : ∀ z : ↥B, α z.val),
      piFinsetUnionEquiv hAB (yA, yB) ⟨v, Finset.mem_union_right A hvB⟩ = yB ⟨v, hvB⟩ from
        fun _ _ ↦ by simp [piFinsetUnionEquiv, Finset.disjoint_right.mp hAB hvB],
    subsetWeight_union_bridge T φ ψ hψ hAB huA hvB hadj hedges]
  have hfactor (yA : ∀ z : ↥A, α z.val) (yB : ∀ z : ↥B, α z.val) :
      (if yA ⟨u, huA⟩ = a ∧ yB ⟨v, hvB⟩ = c then
        ψ u v (yA ⟨u, huA⟩) (yB ⟨v, hvB⟩) * subsetWeight T φ ψ hψ A yA * subsetWeight T φ ψ hψ B yB
      else 0) = (ψ u v a c * if yA ⟨u, huA⟩ = a then subsetWeight T φ ψ hψ A yA else 0) *
        (if yB ⟨v, hvB⟩ = c then subsetWeight T φ ψ hψ B yB else 0) := by
    by_cases ha : yA ⟨u, huA⟩ = a <;> by_cases hc : yB ⟨v, hvB⟩ = c <;> simp [ha, hc]
  simp_rw [hfactor, ← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum,
    sum_subsetWeight_subtreeFinset_eq hT.isAcyclic φ ψ hψ hadj huA a,
    sum_subsetWeight_subtreeFinset_eq hT.isAcyclic φ ψ hψ hadj.symm hvB c, edgeBelief_apply,
    show (∏ w ∈ (T.neighborFinset u).filter (· ≠ v), sumProductFixedPoint T φ ψ w u a) =
        ∏ w ∈ (T.neighborFinset u).filter (· ≠ v), subtreeMessage T φ ψ hψ w u a from
      Finset.prod_congr rfl fun w hw ↦ congrFun (sumProductFixedPoint_eq_subtreeMessage hT.isAcyclic
        φ hψ ((SimpleGraph.mem_neighborFinset T u w).mp (Finset.mem_filter.mp hw).1).symm) a,
    show (∏ z ∈ (T.neighborFinset v).filter (· ≠ u), sumProductFixedPoint T φ ψ z v c) =
        ∏ z ∈ (T.neighborFinset v).filter (· ≠ u), subtreeMessage T φ ψ hψ z v c from
      Finset.prod_congr rfl fun z hz ↦ congrFun (sumProductFixedPoint_eq_subtreeMessage hT.isAcyclic
        φ hψ ((SimpleGraph.mem_neighborFinset T v z).mp (Finset.mem_filter.mp hz).1).symm) c]; ring
end TreeBeliefExactness
section LoopyCounterexample
/-- Constant single-node potential $\phi_v(a) = 1 / 3$ on the binary three-cycle `cycleGraph 3`. -/
noncomputable def loopyNodePotential : Fin 3 → Bool → ℝ := fun _ _ ↦ 1 / 3

/-- Ferromagnetic pairwise potential $\psi_{u, v}(a, b) = 2$ if $a = b$ and $1$ otherwise. -/
def loopyPairPotential : Fin 3 → Fin 3 → Bool → Bool → ℝ := fun _ _ a b ↦ if a = b then 2 else 1

/-- The ferromagnetic potential `loopyPairPotential` is symmetric. -/
lemma isSymmPairPotential_loopyPairPotential : IsSymmPairPotential loopyPairPotential :=
  fun _ _ _ _ ↦ by simp only [loopyPairPotential, eq_comm]

/-- Strictly positive constant unit message table $m_{u \to v}(b) = 1$ on `cycleGraph 3`. -/
def loopyUnitMsg : Fin 3 → Fin 3 → Bool → ℝ := fun _ _ _ ↦ 1

/-- Every entry of `loopyUnitMsg` is strictly positive. -/
lemma loopyUnitMsg_pos (u v : Fin 3) (b : Bool) : 0 < loopyUnitMsg u v b := zero_lt_one

/-- On `SimpleGraph.cycleGraph 3`, `loopyUnitMsg` is a fixed point of `sumProductStep`. -/
theorem sumProductStep_loopyUnitMsg : sumProductStep (SimpleGraph.cycleGraph 3) loopyNodePotential
    loopyPairPotential loopyUnitMsg = loopyUnitMsg := by
  ext u v b; rw [sumProductStep_apply]; simp only [loopyUnitMsg, Finset.prod_const_one, mul_one,
    Fintype.sum_bool, loopyPairPotential, loopyNodePotential]; cases b <;> norm_num

/-- On edge $\{0, 1\}$ of `cycleGraph 3`, `edgeBelief` at `(true, true)` equals $2 / 9$. -/
theorem edgeBelief_loopyUnitMsg_true_true : edgeBelief (SimpleGraph.cycleGraph 3)
    loopyNodePotential loopyPairPotential loopyUnitMsg 0 1 true true = 2 / 9 := by
  rw [edgeBelief_apply]; simp [loopyUnitMsg, loopyNodePotential, loopyPairPotential]; norm_num

/-- On edge $\{0, 1\}$ of `cycleGraph 3`, `edgeBelief` at `(true, false)` equals $1 / 9$. -/
theorem edgeBelief_loopyUnitMsg_true_false : edgeBelief (SimpleGraph.cycleGraph 3)
    loopyNodePotential loopyPairPotential loopyUnitMsg 0 1 true false = 1 / 9 := by
  rw [edgeBelief_apply]; simp [loopyUnitMsg, loopyNodePotential, loopyPairPotential]; norm_num

private lemma loopyExactEdgeMarginal_eq (a b : Bool) :
    (∑ x : Fin 3 → Bool, if x 0 = a ∧ x 1 = b then pairwiseWeight (SimpleGraph.cycleGraph 3)
      loopyNodePotential loopyPairPotential isSymmPairPotential_loopyPairPotential x else 0) =
      (1 / 27 : ℝ) * ((if a = b then 2 else 1) * ((if b = true then 2 else 1) *
        (if true = a then 2 else 1) + (if b = false then 2 else 1) *
        (if false = a then 2 else 1))) := by
  have hE : (SimpleGraph.cycleGraph 3).edgeFinset = {s(0, 1), s(1, 2), s(2, 0)} := by
    ext e; revert e; decide
  have hw (x : Fin 3 → Bool) : pairwiseWeight (SimpleGraph.cycleGraph 3) loopyNodePotential
      loopyPairPotential isSymmPairPotential_loopyPairPotential x = (1 / 27 : ℝ) *
        ((if x 0 = x 1 then 2 else 1) * (if x 1 = x 2 then 2 else 1) *
          (if x 2 = x 0 then 2 else 1)) := by
    rw [pairwiseWeight_def, hE,
      Finset.prod_insert (by decide : (s(0, 1) : Sym2 (Fin 3)) ∉ ({s(1, 2), s(2, 0)} : Finset _)),
      Finset.prod_insert (by decide : (s(1, 2) : Sym2 (Fin 3)) ∉ ({s(2, 0)} : Finset _)),
      Finset.prod_singleton, Fin.prod_univ_three]
    simp only [loopyNodePotential, edgePotential_mk, loopyPairPotential]; ring
  let heq : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    ⟨fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2, fun x ↦ (x 0, x 1, x 2),
      fun _ ↦ rfl, fun x ↦ by funext ⟨i, hi⟩; interval_cases i <;> rfl⟩
  simp_rw [hw, ← heq.sum_comp]; simp only [heq, Equiv.coe_fn_mk, Fintype.sum_prod_type,
    Fintype.sum_bool]; cases a <;> cases b <;> norm_num

/-- On `cycleGraph 3`, the exact edge marginal on $\{0, 1\}$ at `(true, true)` equals $10 / 27$. -/
theorem loopyExactEdgeMarginal_true_true : (∑ x : Fin 3 → Bool, if x 0 = true ∧ x 1 = true then
    pairwiseWeight (SimpleGraph.cycleGraph 3) loopyNodePotential loopyPairPotential
      isSymmPairPotential_loopyPairPotential x else 0) = 10 / 27 := by
  rw [loopyExactEdgeMarginal_eq]; norm_num

/-- On `cycleGraph 3`, the exact edge marginal on $\{0, 1\}$ at `(true, false)` equals $4 / 27$. -/
theorem loopyExactEdgeMarginal_true_false : (∑ x : Fin 3 → Bool, if x 0 = true ∧ x 1 = false then
    pairwiseWeight (SimpleGraph.cycleGraph 3) loopyNodePotential loopyPairPotential
      isSymmPairPotential_loopyPairPotential x else 0) = 4 / 27 := by
  rw [loopyExactEdgeMarginal_eq]; norm_num

/-- No scalar $c \in \mathbb{R}$ makes loopy `edgeBelief` proportional to the exact marginal. -/
theorem not_exists_mul_edgeBelief_loopyUnitMsg_eq : ¬ ∃ c : ℝ, ∀ a b : Bool,
    c * edgeBelief (SimpleGraph.cycleGraph 3) loopyNodePotential loopyPairPotential
      loopyUnitMsg 0 1 a b = ∑ x : Fin 3 → Bool, if x 0 = a ∧ x 1 = b then pairwiseWeight
        (SimpleGraph.cycleGraph 3) loopyNodePotential loopyPairPotential
        isSymmPairPotential_loopyPairPotential x else 0 := by
  rintro ⟨c, hc⟩; have h1 := hc true true; have h2 := hc true false
  rw [edgeBelief_loopyUnitMsg_true_true, loopyExactEdgeMarginal_true_true] at h1
  rw [edgeBelief_loopyUnitMsg_true_false, loopyExactEdgeMarginal_true_false] at h2; linarith

/-- On `cycleGraph 3`, the loopy fixed-point `edgeBelief` does not equal the exact marginal. -/
theorem edgeBelief_loopyUnitMsg_ne_exact : edgeBelief (SimpleGraph.cycleGraph 3)
    loopyNodePotential loopyPairPotential loopyUnitMsg 0 1 ≠ fun a b ↦ ∑ x : Fin 3 → Bool,
      if x 0 = a ∧ x 1 = b then pairwiseWeight (SimpleGraph.cycleGraph 3) loopyNodePotential
        loopyPairPotential isSymmPairPotential_loopyPairPotential x else 0 :=
  fun heq ↦ not_exists_mul_edgeBelief_loopyUnitMsg_eq
    ⟨1, fun a b ↦ by rw [one_mul, congrFun (congrFun heq a) b]⟩
end LoopyCounterexample
section ChowLiuDefs
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
/-- Single-node marginal $q_{\{v\}}(a) = \sum_{x : x_v = a} q(x)$. -/
noncomputable def nodeMarginal (q : (∀ v, α v) → ℝ) (v : V) (a : α v) : ℝ := by
  classical exact ∑ x : ∀ w, α w, if x v = a then q x else 0

/-- Explicit finite-sum evaluation of `nodeMarginal q v a`. -/
@[simp, grind =] lemma nodeMarginal_apply [iF : Fintype (∀ w, α w)] (q : (∀ v, α v) → ℝ) (v : V)
    [DecidableEq (α v)] (a : α v) :
    nodeMarginal q v a = ∑ x, if x v = a then q x else 0 :=
  (congrArg (fun inst : Fintype (∀ w, α w) ↦ @Finset.sum (∀ w, α w) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iF)).trans (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl)

/-- Nonnegativity of `nodeMarginal q v a` for nonnegative $q$. -/
lemma nodeMarginal_nonneg {q : (∀ v, α v) → ℝ} (hq : ∀ x, 0 ≤ q x) (v : V) (a : α v) :
    0 ≤ nodeMarginal q v a := by
  classical exact Finset.sum_nonneg fun x _ ↦ by split_ifs; exacts [hq x, le_rfl]

/-- Strict positivity of `nodeMarginal q v a` when $q > 0$ on nonempty coordinate spaces. -/
lemma nodeMarginal_pos [∀ v, Nonempty (α v)] {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x)
    (v : V) (a : α v) : 0 < nodeMarginal q v a := by
  classical
  let x₀ : ∀ w, α w := Function.update (fun w ↦ Classical.arbitrary (α w)) v a
  have hle := Finset.single_le_sum (f := fun x : ∀ w, α w ↦ if x v = a then q x else 0)
    (fun x _ ↦ by split_ifs; exacts [le_of_lt (hpos x), le_rfl]) (Finset.mem_univ x₀)
  simp only [x₀, Function.update_self, ↓reduceIte] at hle; exact lt_of_lt_of_le (hpos x₀) hle

/-- Pairwise marginal $q_{\{u, v\}}(a, b) = \sum_{x : x_u = a,\, x_v = b} q(x)$. -/
noncomputable def pairMarginal (q : (∀ v, α v) → ℝ) (u v : V) (a : α u) (b : α v) : ℝ := by
  classical exact ∑ x : ∀ w, α w, if x u = a ∧ x v = b then q x else 0

/-- Explicit finite-sum evaluation of `pairMarginal q u v a b`. -/
@[simp, grind =] lemma pairMarginal_apply [iF : Fintype (∀ w, α w)] (q : (∀ v, α v) → ℝ) (u v : V)
    [DecidableEq (α u)] [DecidableEq (α v)] (a : α u) (b : α v) :
    pairMarginal q u v a b = ∑ x, if x u = a ∧ x v = b then q x else 0 :=
  (congrArg (fun inst : Fintype (∀ w, α w) ↦ @Finset.sum (∀ w, α w) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iF)).trans (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl)

/-- Symmetry of `pairMarginal` under swapping coordinates and states. -/
lemma pairMarginal_comm (q : (∀ v, α v) → ℝ) (u v : V) (a : α u) (b : α v) :
    pairMarginal q u v a b = pairMarginal q v u b a := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have heq : (x u = a ∧ x v = b) ↔ (x v = b ∧ x u = a) := and_comm; simp only [heq]

/-- Every `pairMarginal q` forms a symmetric pairwise potential. -/
lemma isSymmPairPotential_pairMarginal (q : (∀ v, α v) → ℝ) :
    IsSymmPairPotential (pairMarginal q) := pairMarginal_comm q

/-- Summing `pairMarginal q u v a b` over $b$ recovers `nodeMarginal q u a`. -/
lemma sum_pairMarginal_right (q : (∀ v, α v) → ℝ) (u v : V) (a : α u) :
    ∑ b : α v, pairMarginal q u v a b = nodeMarginal q u a := by
  classical
  rw [nodeMarginal_apply]; simp_rw [pairMarginal_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hxu : x u = a <;> simp [hxu]

/-- Summing `pairMarginal q u v a b` over $a$ recovers `nodeMarginal q v b`. -/
lemma sum_pairMarginal_left (q : (∀ v, α v) → ℝ) (u v : V) (b : α v) :
    ∑ a : α u, pairMarginal q u v a b = nodeMarginal q v b := by
  simp_rw [pairMarginal_comm q u v, sum_pairMarginal_right]

/-- Nonnegativity of `pairMarginal q u v a b` for nonnegative $q$. -/
lemma pairMarginal_nonneg {q : (∀ v, α v) → ℝ} (hq : ∀ x, 0 ≤ q x) (u v : V) (a : α u)
    (b : α v) : 0 ≤ pairMarginal q u v a b := by
  classical exact Finset.sum_nonneg fun x _ ↦ by split_ifs; exacts [hq x, le_rfl]

/-- Strict positivity of `pairMarginal q u v (x₀ u) (x₀ v)` along any configuration $x_0$. -/
lemma pairMarginal_pos_self {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x) (x₀ : ∀ w, α w)
    (u v : V) : 0 < pairMarginal q u v (x₀ u) (x₀ v) := by
  classical
  have hle := Finset.single_le_sum (f := fun x ↦ if x u = x₀ u ∧ x v = x₀ v then q x else 0)
    (fun x _ ↦ by split_ifs; exacts [le_of_lt (hpos x), le_rfl]) (Finset.mem_univ x₀)
  simp only [and_self, ↓reduceIte] at hle; exact lt_of_lt_of_le (hpos x₀) hle

/-- Strict positivity of `pairMarginal q u v a b` at distinct vertices when $q > 0$. -/
lemma pairMarginal_pos_of_ne [∀ v, Nonempty (α v)] {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x)
    {u v : V} (huv : u ≠ v) (a : α u) (b : α v) : 0 < pairMarginal q u v a b := by
  classical
  let x₀ := Function.update (Function.update (fun w ↦ Classical.arbitrary (α w)) u a) v b
  simpa [x₀, huv] using pairMarginal_pos_self hpos x₀ u v

/-- The marginal-ratio pairwise potential $q_{\{u, v\}} / (q_{\{u\}} q_{\{v\}})$ is symmetric. -/
lemma isSymmPairPotential_ratioPotential (q : (∀ v, α v) → ℝ) : IsSymmPairPotential
    (fun u v a b ↦ pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b)) :=
  fun u v a b ↦ by dsimp only; rw [pairMarginal_comm q u v a b, mul_comm (nodeMarginal q u a)]

/-- Symmetric marginal-ratio edge factor lifted to $\mathrm{Sym2}\, V$. -/
noncomputable def edgeRatio (q : (∀ v, α v) → ℝ) (x : ∀ v, α v) (e : Sym2 V) : ℝ :=
  edgePotential (fun u v a b ↦ pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b))
    (isSymmPairPotential_ratioPotential q) x e

/-- Definitional equality for `edgeRatio`. -/
lemma edgeRatio_def (q : (∀ v, α v) → ℝ) (x : ∀ v, α v) (e : Sym2 V) : edgeRatio q x e =
    edgePotential (fun u v a b ↦ pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b))
      (isSymmPairPotential_ratioPotential q) x e := rfl

/-- Evaluation of `edgeRatio` on an unordered pair `s(u, v)`. -/
@[simp, grind =] lemma edgeRatio_mk (q : (∀ v, α v) → ℝ) (x : ∀ v, α v) (u v : V) :
    edgeRatio q x s(u, v) =
      pairMarginal q u v (x u) (x v) / (nodeMarginal q u (x u) * nodeMarginal q v (x v)) := rfl

/-- Strict positivity of `edgeRatio q x e` when $q > 0$ on nonempty coordinate spaces. -/
lemma edgeRatio_pos [∀ v, Nonempty (α v)] {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x)
    (x : ∀ v, α v) (e : Sym2 V) : 0 < edgeRatio q x e := by
  induction e using Sym2.ind with | _ u v =>
    rw [edgeRatio_mk]; exact div_pos (pairMarginal_pos_self hpos x u v)
      (mul_pos (nodeMarginal_pos hpos u (x u)) (nodeMarginal_pos hpos v (x v)))

/-- Tree-projected distribution $(\prod_v q_{\{v\}}(x_v)) \prod_{e \in E(T)} r_e(x)$. -/
noncomputable def treeProjection (T : SimpleGraph V) (q : (∀ v, α v) → ℝ) (x : ∀ v, α v) : ℝ := by
  classical exact (∏ v : V, nodeMarginal q v (x v)) * ∏ e ∈ T.edgeFinset, edgeRatio q x e

/-- Explicit product formula for `treeProjection T q x` given `[Fintype T.edgeSet]`. -/
lemma treeProjection_def (T : SimpleGraph V) [Fintype T.edgeSet] (q : (∀ v, α v) → ℝ)
    (x : ∀ v, α v) : treeProjection T q x =
      (∏ v : V, nodeMarginal q v (x v)) * ∏ e ∈ T.edgeFinset, edgeRatio q x e :=
  congrArg (_ * ·) (Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl)

private lemma treeProjection_eq_pairwiseWeight (T : SimpleGraph V) (q : (∀ v, α v) → ℝ)
    (x : ∀ v, α v) : treeProjection T q x = pairwiseWeight T (nodeMarginal q)
      (fun u v a b ↦ pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b))
      (isSymmPairPotential_ratioPotential q) x := by
  classical rw [treeProjection_def, pairwiseWeight_def]; rfl

private lemma sumProductFixedPoint_ratioPotential_eq_one [∀ v, Nonempty (α v)] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x) : sumProductFixedPoint T
      (nodeMarginal q) (fun u v a b ↦
        pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b)) = fun _ _ _ ↦ 1 := by
  classical
  symm; refine (existsUnique_sumProductStep_eq hT (nodeMarginal q) _).unique ?_
    (sumProductStep_sumProductFixedPoint hT _ _)
  ext u v b; rw [sumProductStep_apply]; simp only [Finset.prod_const_one, mul_one]
  simp_rw [show ∀ a : α u,
      pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b) * nodeMarginal q u a =
        pairMarginal q u v a b / nodeMarginal q v b from fun a ↦ by
      have hnu := ne_of_gt (nodeMarginal_pos hpos u a); field_simp [hnu],
    ← Finset.sum_div, sum_pairMarginal_left]; exact div_self (ne_of_gt (nodeMarginal_pos hpos v b))

/-- If $q > 0$ on nonempty coordinate spaces, then `treeProjection T q` is positive everywhere. -/
theorem treeProjection_pos [∀ v, Nonempty (α v)] (T : SimpleGraph V) {q : (∀ v, α v) → ℝ}
    (hpos : ∀ x, 0 < q x) (x : ∀ v, α v) : 0 < treeProjection T q x := by
  classical
  rw [treeProjection_def]; exact mul_pos (Finset.prod_pos fun v _ ↦ nodeMarginal_pos hpos v (x v))
    (Finset.prod_pos fun e _ ↦ edgeRatio_pos hpos x e)

/-- Discrete multi-information $\sum_x q(x) \log(q(x) / \prod_v q_{\{v\}}(x_v))$. -/
noncomputable def discreteMultiInfo (q : (∀ v, α v) → ℝ) : ℝ := by
  classical exact ∑ x : ∀ v, α v, q x * Real.log (q x / ∏ v : V, nodeMarginal q v (x v))

/-- Explicit finite-sum formula for `discreteMultiInfo q` given `[Fintype (∀ v, α v)]`. -/
lemma discreteMultiInfo_def [iF : Fintype (∀ v, α v)] (q : (∀ v, α v) → ℝ) : discreteMultiInfo q =
    ∑ x : ∀ v, α v, q x * Real.log (q x / ∏ v : V, nodeMarginal q v (x v)) :=
  congrArg (fun inst : Fintype (∀ v, α v) ↦ @Finset.sum (∀ v, α v) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iF)

/-- `discreteMultiInfo q` equals `InformationTheory.discreteKLDiv` from `q` to the product of its
single-node marginals. -/
theorem discreteMultiInfo_eq_discreteKLDiv [Fintype (∀ v, α v)] (q : (∀ v, α v) → ℝ) :
    discreteMultiInfo q =
      InformationTheory.discreteKLDiv q (fun x ↦ ∏ v : V, nodeMarginal q v (x v)) := by
  rw [discreteMultiInfo_def, InformationTheory.discreteKLDiv_eq_sum]

/-- Undirected pairwise mutual information $I_q(u; v)$ lifted to $\mathrm{Sym2}\, V$. -/
noncomputable def edgeMutualInfo (q : (∀ v, α v) → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ ∑ a : α u, ∑ b : α v, pairMarginal q u v a b *
    Real.log (pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b)), fun u v ↦ by
      dsimp only; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
        fun a _ ↦ by rw [pairMarginal_comm q u v a b, mul_comm (nodeMarginal q u a)]⟩ e

/-- Definitional equality for `edgeMutualInfo`. -/
lemma edgeMutualInfo_def (q : (∀ v, α v) → ℝ) (e : Sym2 V) : edgeMutualInfo q e =
    Sym2.lift ⟨fun u v ↦ ∑ a : α u, ∑ b : α v, pairMarginal q u v a b *
      Real.log (pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b)), fun u v ↦ by
        dsimp only; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
          fun a _ ↦ by rw [pairMarginal_comm q u v a b, mul_comm (nodeMarginal q u a)]⟩ e := rfl

/-- Evaluation of `edgeMutualInfo` on an unordered pair `s(u, v)`. -/
@[simp, grind =] lemma edgeMutualInfo_mk (q : (∀ v, α v) → ℝ) (u v : V) :
    edgeMutualInfo q s(u, v) = ∑ a : α u, ∑ b : α v, pairMarginal q u v a b *
      Real.log (pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b)) := rfl

/-- On any finite tree $T$, `treeProjection T q` matches every single-node marginal of $q$. -/
theorem nodeMarginal_treeProjection [∀ v, Nonempty (α v)] {T : SimpleGraph V} (hT : T.IsTree)
    {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x) (v : V) (a : α v) :
    nodeMarginal (treeProjection T q) v a = nodeMarginal q v a := by
  classical
  rw [nodeMarginal_apply]; simp_rw [treeProjection_eq_pairwiseWeight]
  rw [← nodeBelief_sumProductFixedPoint_eq_sum hT (nodeMarginal q)
    (isSymmPairPotential_ratioPotential q) v a,
    sumProductFixedPoint_ratioPotential_eq_one hT.isAcyclic hpos, nodeBelief_apply]; simp

/-- On any finite tree $T$, `treeProjection T q` matches every tree-edge marginal of $q$. -/
theorem pairMarginal_treeProjection [∀ v, Nonempty (α v)] {T : SimpleGraph V} (hT : T.IsTree)
    {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x) {u v : V} (hadj : T.Adj u v) (a : α u) (b : α v) :
    pairMarginal (treeProjection T q) u v a b = pairMarginal q u v a b := by
  classical
  rw [pairMarginal_apply]; simp_rw [treeProjection_eq_pairwiseWeight]
  rw [← edgeBelief_sumProductFixedPoint_eq_sum hT (nodeMarginal q)
    (isSymmPairPotential_ratioPotential q) hadj a b,
    sumProductFixedPoint_ratioPotential_eq_one hT.isAcyclic hpos, edgeBelief_apply]
  simp only [Finset.prod_const_one, mul_one]
  have hu := ne_of_gt (nodeMarginal_pos hpos u a); have hv := ne_of_gt (nodeMarginal_pos hpos v b)
  field_simp [hu, hv]
end ChowLiuDefs
section ChowLiuKL
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
/-- Summing `nodeMarginal q v a` over $a : \alpha_v$ recovers $\sum_x q(x)$. -/
lemma sum_nodeMarginal (q : (∀ v, α v) → ℝ) (v : V) :
    ∑ a : α v, nodeMarginal q v a = ∑ x : ∀ w, α w, q x := by
  classical simp_rw [nodeMarginal_apply]; rw [Finset.sum_comm]; simp

/-- Every single-node marginal of a probability distribution `IsProbDist q` is `IsProbDist`. -/
lemma isProbDist_nodeMarginal {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (v : V) :
    IsProbDist (nodeMarginal q v) :=
  isProbDist_iff.mpr ⟨nodeMarginal_nonneg hq.nonneg v, (sum_nodeMarginal q v).trans hq.sum_eq_one⟩

/-- On any finite tree $T$, `treeProjection T q` of a positive `IsProbDist` is `IsProbDist`. -/
theorem isProbDist_treeProjection [∀ v, Nonempty (α v)] {T : SimpleGraph V} (hT : T.IsTree)
    {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (hpos : ∀ x, 0 < q x) :
    IsProbDist (treeProjection T q) := by
  obtain ⟨r⟩ := hT.connected.nonempty; refine isProbDist_iff.mpr
    ⟨fun x ↦ le_of_lt (treeProjection_pos T hpos x), by
      rw [← sum_nodeMarginal _ r]; simp_rw [nodeMarginal_treeProjection hT hpos r]
      rw [sum_nodeMarginal, hq.sum_eq_one]⟩

/-- Nonnegativity of pairwise edge mutual information $0 \le I_q(e)$ for strictly positive $q$. -/
theorem edgeMutualInfo_nonneg [∀ v, Nonempty (α v)] {q : (∀ v, α v) → ℝ} (hq : IsProbDist q)
    (hpos : ∀ x, 0 < q x) (e : Sym2 V) : 0 ≤ edgeMutualInfo q e := by
  induction e using Sym2.ind with | _ u v =>
    rw [edgeMutualInfo_mk, ← Fintype.sum_prod_type', ← InformationTheory.discreteKLDiv_eq_sum
      (fun p : α u × α v ↦ pairMarginal q u v p.1 p.2)
      (fun p : α u × α v ↦ nodeMarginal q u p.1 * nodeMarginal q v p.2)]
    exact InformationTheory.discreteKLDiv_nonneg
      (fun p ↦ pairMarginal_nonneg hq.nonneg u v p.1 p.2)
      (fun p ↦ mul_nonneg (nodeMarginal_nonneg hq.nonneg u p.1)
        (nodeMarginal_nonneg hq.nonneg v p.2))
      (by rw [Fintype.sum_prod_type]; simp_rw [sum_pairMarginal_right, sum_nodeMarginal,
          hq.sum_eq_one])
      (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
          sum_nodeMarginal, hq.sum_eq_one, mul_one])
      fun p h0 ↦ absurd h0 (mul_pos (nodeMarginal_pos hpos u p.1) (nodeMarginal_pos hpos v p.2)).ne'

private lemma sum_mul_log_edgeRatio_eq_edgeMutualInfo (q : (∀ v, α v) → ℝ) (e : Sym2 V) :
    (∑ x : ∀ v, α v, q x * Real.log (edgeRatio q x e)) = edgeMutualInfo q e := by
  classical
  induction e using Sym2.ind with | _ u v =>
    rw [edgeMutualInfo_mk]; have hinner (a : α u) (b : α v) : pairMarginal q u v a b *
        Real.log (pairMarginal q u v a b / (nodeMarginal q u a * nodeMarginal q v b)) =
        ∑ x, if x u = a ∧ x v = b then q x * Real.log (edgeRatio q x s(u, v)) else 0 := by
      rw [pairMarginal_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : x u = a ∧ x v = b; · rcases h with ⟨rfl, rfl⟩; simp [edgeRatio_mk]
      simp [h]
    simp_rw [hinner, show ∀ a : α u, (∑ b : α v, ∑ x : ∀ w, α w,
          if x u = a ∧ x v = b then q x * Real.log (edgeRatio q x s(u, v)) else 0) =
        ∑ x : ∀ w, α w, ∑ b : α v,
          if x u = a ∧ x v = b then q x * Real.log (edgeRatio q x s(u, v)) else 0 from
      fun _ ↦ Finset.sum_comm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [show ∀ a : α u,
        (∑ b : α v, if x u = a ∧ x v = b then q x * Real.log (edgeRatio q x s(u, v)) else 0) =
        if x u = a then q x * Real.log (edgeRatio q x s(u, v)) else 0 from
      fun a ↦ by by_cases ha : x u = a <;> simp [ha]]; simp

/-- Chow–Liu identity: $D(q \Vert q^{(T)}) = I_{\mathrm{multi}}(q) - \sum_e I_q(e)$. -/
theorem discreteKLDiv_treeProjection [∀ v, Nonempty (α v)] (T : SimpleGraph V) [Fintype T.edgeSet]
    {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x) :
    InformationTheory.discreteKLDiv q (treeProjection T q) =
      discreteMultiInfo q - ∑ e ∈ T.edgeFinset, edgeMutualInfo q e := by
  rw [InformationTheory.discreteKLDiv_eq_sum, discreteMultiInfo_def]
  have hpt (x : ∀ v, α v) : q x * Real.log (q x / treeProjection T q x) =
      q x * Real.log (q x / ∏ v : V, nodeMarginal q v (x v)) -
        ∑ e ∈ T.edgeFinset, q x * Real.log (edgeRatio q x e) := by
    have hprod_pos := Finset.prod_pos fun v (_ : v ∈ Finset.univ) ↦ nodeMarginal_pos hpos v (x v)
    have hedge_pos := Finset.prod_pos fun e (_ : e ∈ T.edgeFinset) ↦ edgeRatio_pos hpos x e
    rw [treeProjection_def, ← div_div,
      Real.log_div (ne_of_gt (div_pos (hpos x) hprod_pos)) (ne_of_gt hedge_pos),
      Real.log_prod fun e _ ↦ ne_of_gt (edgeRatio_pos hpos x e), mul_sub, Finset.mul_sum]
  simp_rw [hpt, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  simp_rw [sum_mul_log_edgeRatio_eq_edgeMutualInfo]

/-- Nonnegativity of $D(q \Vert q^{(T)})$ for any finite tree $T$ and positive $q$. -/
theorem discreteKLDiv_treeProjection_nonneg [∀ v, Nonempty (α v)] {T : SimpleGraph V}
    (hT : T.IsTree) {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (hpos : ∀ x, 0 < q x) :
    0 ≤ InformationTheory.discreteKLDiv q (treeProjection T q) :=
  have htp := isProbDist_treeProjection hT hq hpos
  InformationTheory.discreteKLDiv_nonneg hq.nonneg htp.nonneg hq.sum_eq_one htp.sum_eq_one
    fun x h0 ↦ absurd h0 (treeProjection_pos T hpos x).ne'

/-- On any finite tree $T$ and $q > 0$, $\sum_{e \in E(T)} I_q(e) \le I_{\mathrm{multi}}(q)$. -/
theorem sum_edgeMutualInfo_le_discreteMultiInfo [∀ v, Nonempty (α v)] {T : SimpleGraph V}
    (hT : T.IsTree) [Fintype T.edgeSet] {q : (∀ v, α v) → ℝ} (hq : IsProbDist q)
    (hpos : ∀ x, 0 < q x) : ∑ e ∈ T.edgeFinset, edgeMutualInfo q e ≤ discreteMultiInfo q := by
  linarith [discreteKLDiv_treeProjection_nonneg hT hq hpos, discreteKLDiv_treeProjection T hpos]

/-- Two-tree KL comparison equivalence via total edge mutual information. -/
theorem discreteKLDiv_treeProjection_le_iff [∀ v, Nonempty (α v)] (T₁ T₂ : SimpleGraph V)
    [Fintype T₁.edgeSet] [Fintype T₂.edgeSet] {q : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < q x) :
    InformationTheory.discreteKLDiv q (treeProjection T₁ q) ≤
      InformationTheory.discreteKLDiv q (treeProjection T₂ q) ↔
      ∑ e ∈ T₂.edgeFinset, edgeMutualInfo q e ≤ ∑ e ∈ T₁.edgeFinset, edgeMutualInfo q e := by
  rw [discreteKLDiv_treeProjection T₁ hpos, discreteKLDiv_treeProjection T₂ hpos]
  constructor <;> intro h <;> linarith
end ChowLiuKL
end ProbabilityTheory
