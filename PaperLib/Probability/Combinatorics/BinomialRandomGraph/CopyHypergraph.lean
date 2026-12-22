module

public import PaperLib.Combinatorics.Hypergraph.Container
public import PaperLib.Combinatorics.SimpleGraph.TwoDensity
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import TauCeti.Combinatorics.SimpleGraph.Counting

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeIndependence
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Copy Multi-Hypergraphs, Co-Degree Bounds, and Disjoint-Event Tails in $G(n, p)$

This module bridges the uniform multi-hypergraph container theorem
(`PaperLib.Hypergraph.exists_containerMap_of_codegree_bound`) to binomial random graphs $G(V, p)$:

1. **Non-diagonal edge finsets and copy multi-hypergraphs**: for a finite pattern graph `L` on `W`
   and finite host vertex type `V`, `PaperLib.SimpleGraph.copyHypergraph L` is the
   `L.edgeSet.ncard`-uniform multi-hypergraph on `{e : Sym2 V // ¬ e.IsDiag}` whose edges are the
   images of `L.edgeFinset` under all embeddings `f : W ↪ V`. Its induced edge count on
   `PaperLib.SimpleGraph.edgeFinsetNonDiag G` equals `G.labelledCopyCount L`.
2. **Co-degree bound via `2`-density**: every nonempty `ℓ`-subset `s` of non-diagonal pairs
   (`1 ≤ ℓ ≤ L.edgeSet.ncard`) satisfies
   `coDegree (copyHypergraph L) s ≤ K_L * (|V| ^ (-1 / L.twoDensity)) ^ (ℓ - 1) * |H| / N`
   where `N = |V|.choose 2` and `K_L = 2 ^ |E(L)| * 2 ^ |W| * |W|!`.
3. **Disjoint-support probability factorization and Bernstein upper tail**: for disjoint sets
   `T, B` of non-diagonal pairs in `V`, the joint event `{T ⊆ E(G) ∧ thresh ≤ |E(G) ∩ B|}` under
   `G(V, p)` factors as `p ^ |T|` times the Bernstein upper tail on `B`.
4. **Fingerprint binomial-entropy sum bound**: elementary algebraic bound on
   `∑_{|T| ≤ M} p ^ |T|` for `M ≤ α * p * N`, avoiding analytic Stirling asymptotics.
5. **Deterministic-to-random supersaturation transference**: combining the container theorem,
   co-degree bound, disjoint-support Bernstein tail, and fingerprint sum yields
   `PaperLib.SimpleGraph.tendsto_supersaturated_random_of_deterministic`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Non-diagonal edge bridge & copy hypergraph**: `PaperLib.SimpleGraph.edgeFinsetNonDiag`,
  `PaperLib.SimpleGraph.edgeFinsetNonDiag_def`, `PaperLib.SimpleGraph.mem_edgeFinsetNonDiag_iff`,
  `PaperLib.SimpleGraph.card_edgeFinsetNonDiag`, `PaperLib.SimpleGraph.edgeFinsetNonDiag_mono`,
  `PaperLib.SimpleGraph.graphOfNonDiag`, `PaperLib.SimpleGraph.graphOfNonDiag_def`,
  `PaperLib.SimpleGraph.edgeFinsetNonDiag_graphOfNonDiag`,
  `PaperLib.SimpleGraph.ncard_edgeSet_graphOfNonDiag`,
  `PaperLib.SimpleGraph.copyEdgeFinset`, `PaperLib.SimpleGraph.copyEdgeFinset_def`,
  `PaperLib.SimpleGraph.card_copyEdgeFinset`, `PaperLib.SimpleGraph.copyHypergraph`,
  `PaperLib.SimpleGraph.copyHypergraph_def`, `PaperLib.SimpleGraph.card_copyHypergraph`,
  `PaperLib.SimpleGraph.card_eq_of_mem_copyHypergraph`,
  `PaperLib.SimpleGraph.card_inducedSubhypergraph_copyHypergraph`.
- **Co-degree bound**: `PaperLib.SimpleGraph.copyHypergraphCodegreeConst`,
  `PaperLib.SimpleGraph.one_le_copyHypergraphCodegreeConst`,
  `PaperLib.SimpleGraph.coDegree_copyHypergraph_le`.
- **Disjoint-event tail and fingerprint sum**:
  `PaperLib.SimpleGraph.binomialRandom_real_subset_and_inter_ge_eq`,
  `PaperLib.SimpleGraph.binomialRandom_real_subset_and_inter_ge_le_exp_bernstein`,
  `PaperLib.SimpleGraph.sum_pow_card_le_exp_of_card_le`,
  `PaperLib.SimpleGraph.mul_log_exp_div_le_three_mul_sqrt`.
- **Container transference**:
  `PaperLib.SimpleGraph.tendsto_supersaturated_random_of_deterministic`.

## References

- J. Balogh, R. Morris, and W. Samotij, *Independent sets in hypergraphs*, J. Amer. Math. Soc.
  **28** (2015), no. 3, 669–709.
- D. Saxton and A. Thomason, *Hypergraph containers*, Invent. Math. **201** (2015), no. 3,
  925–992.
- D. Conlon and W. T. Gowers, *Combinatorial theorems in sparse random sets*, Ann. of Math. (2)
  **184** (2016), no. 2, 367–454.
- M. Schacht, *Extremal results for random discrete structures*, Ann. of Math. (2) **184** (2016),
  no. 2, 333–365.
* Noga Alon, Michael Krivelevich, Wojciech Samotij, *Largest subgraph from a hereditary property
  in a random graph*, arXiv:2210.12754 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open MeasureTheory ProbabilityTheory unitInterval PaperLib.Hypergraph
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory Topology

/-! ### 1. Non-Diagonal Edge Finsets and Copy Multi-Hypergraphs -/

section CopyHypergraph

/-- The finset of edges of `G : _root_.SimpleGraph V`, viewed inside the subtype
`{e : Sym2 V // ¬ e.IsDiag}` of non-diagonal unordered pairs. -/
noncomputable def edgeFinsetNonDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) : Finset {e : Sym2 V // ¬ e.IsDiag} := by
  classical
  exact G.edgeFinset.attach.image fun e ↦
    ⟨e.val, G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp e.property)⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.edgeFinsetNonDiag`. -/
theorem edgeFinsetNonDiag_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) :
    edgeFinsetNonDiag G = by
      classical
      exact G.edgeFinset.attach.image fun e ↦
        ⟨e.val, G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp e.property)⟩ := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.edgeFinsetNonDiag`. -/
@[simp]
theorem mem_edgeFinsetNonDiag_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (e : {e : Sym2 V // ¬ e.IsDiag}) :
    e ∈ edgeFinsetNonDiag G ↔ e.val ∈ G.edgeSet := by
  classical
  rw [edgeFinsetNonDiag_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨e', he'⟩, -, heq⟩
    have hval : e' = e.val := congrArg Subtype.val heq
    rw [← hval]
    exact G.mem_edgeFinset.mp he'
  · intro he
    exact ⟨⟨e.val, G.mem_edgeFinset.mpr he⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

/-- The cardinality of `edgeFinsetNonDiag G` equals `G.edgeSet.ncard`. -/
theorem card_edgeFinsetNonDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) :
    (edgeFinsetNonDiag G).card = G.edgeSet.ncard := by
  classical
  rw [edgeFinsetNonDiag_def, Finset.card_image_of_injective]
  · rw [Finset.card_attach, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  · intro a b hab
    have hval : a.val = b.val := congrArg (fun x : {e : Sym2 V // ¬ e.IsDiag} ↦ x.val) hab
    exact Subtype.ext hval

/-- `edgeFinsetNonDiag` is monotone with respect to subgraph inclusion. -/
theorem edgeFinsetNonDiag_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : _root_.SimpleGraph V} (h : G₁ ≤ G₂) :
    edgeFinsetNonDiag G₁ ⊆ edgeFinsetNonDiag G₂ := by
  intro e he
  rw [mem_edgeFinsetNonDiag_iff] at he ⊢
  exact _root_.SimpleGraph.edgeSet_mono h he

/-- The simple graph on `V` whose edge set is the image of a finset `S` of non-diagonal pairs. -/
def graphOfNonDiag {V : Type*} (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    _root_.SimpleGraph V :=
  _root_.SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // ¬ e.IsDiag}))

/-- Definitional unfolding of `PaperLib.SimpleGraph.graphOfNonDiag`. -/
theorem graphOfNonDiag_def {V : Type*} (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    graphOfNonDiag S =
      _root_.SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // ¬ e.IsDiag})) := by
  rfl

/-- Applying `edgeFinsetNonDiag` to `graphOfNonDiag S` recovers `S`. -/
@[simp]
theorem edgeFinsetNonDiag_graphOfNonDiag {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    edgeFinsetNonDiag (graphOfNonDiag S) = S := by
  ext e
  rw [mem_edgeFinsetNonDiag_iff, graphOfNonDiag_def, _root_.SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨⟨e', he'S, hval⟩, -⟩
    have : e' = e := Subtype.ext hval
    rwa [← this]
  · intro heS
    exact ⟨⟨e, heS, rfl⟩, e.property⟩

/-- The edge count `(graphOfNonDiag S).edgeSet.ncard` equals `S.card`. -/
@[simp]
theorem ncard_edgeSet_graphOfNonDiag {V : Type*} (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    (graphOfNonDiag S).edgeSet.ncard = S.card := by
  have heq : (graphOfNonDiag S).edgeSet = Subtype.val '' (S : Set {e : Sym2 V // ¬ e.IsDiag}) := by
    rw [graphOfNonDiag_def, _root_.SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Set.mem_image, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun ⟨e', he', hval⟩ ↦ ⟨⟨e', he', hval⟩, hval ▸ e'.property⟩⟩
  rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- The finset of non-diagonal pairs in `V` obtained by mapping the edges of `L` along an
injective vertex map `f : W ↪ V`. -/
noncomputable def copyEdgeFinset {W V : Type*} [Fintype W] [DecidableEq V]
    (L : _root_.SimpleGraph W) (f : W ↪ V) : Finset {e : Sym2 V // ¬ e.IsDiag} := by
  classical
  exact L.edgeFinset.attach.image fun e ↦
    ⟨Sym2.map f e.val, by
      have hnd : ¬ e.val.IsDiag := L.not_isDiag_of_mem_edgeSet (L.mem_edgeFinset.mp e.property)
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with | _ u v =>
      simpa [f.injective.eq_iff] using hnd⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.copyEdgeFinset`. -/
theorem copyEdgeFinset_def {W V : Type*} [Fintype W] [DecidableEq V]
    (L : _root_.SimpleGraph W) (f : W ↪ V) :
    copyEdgeFinset L f = by
      classical
      exact L.edgeFinset.attach.image fun e ↦
        ⟨Sym2.map f e.val, by
          have hnd : ¬ e.val.IsDiag := L.not_isDiag_of_mem_edgeSet (L.mem_edgeFinset.mp e.property)
          rcases e with ⟨e', he'⟩
          induction e' using Sym2.ind with | _ u v =>
          simpa [f.injective.eq_iff] using hnd⟩ := by
  rfl

/-- Every copy edge-set `copyEdgeFinset L f` has cardinality `L.edgeSet.ncard`. -/
theorem card_copyEdgeFinset {W V : Type*} [Fintype W] [DecidableEq V]
    (L : _root_.SimpleGraph W) (f : W ↪ V) :
    (copyEdgeFinset L f).card = L.edgeSet.ncard := by
  classical
  rw [copyEdgeFinset_def, Finset.card_image_of_injective]
  · rw [Finset.card_attach, ← L.coe_edgeFinset, Set.ncard_coe_finset]
  · intro a b hab
    have hval : Sym2.map f a.val = Sym2.map f b.val := congrArg Subtype.val hab
    exact Subtype.ext (Sym2.map.injective f.injective hval)

/-- The `L.edgeSet.ncard`-uniform multi-hypergraph of all labelled potential copies of `L` in the
complete graph on `V`, with vertex set `{e : Sym2 V // ¬ e.IsDiag}` and one hyperedge
`copyEdgeFinset L f` per embedding `f : W ↪ V`. -/
noncomputable def copyHypergraph {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (L : _root_.SimpleGraph W) : Multiset (Finset {e : Sym2 V // ¬ e.IsDiag}) := by
  classical
  exact (Finset.univ : Finset (W ↪ V)).val.map (copyEdgeFinset L)

/-- Definitional unfolding of `PaperLib.SimpleGraph.copyHypergraph`. -/
theorem copyHypergraph_def {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (L : _root_.SimpleGraph W) :
    copyHypergraph (V := V) L = by
      classical
      exact (Finset.univ : Finset (W ↪ V)).val.map (copyEdgeFinset L) := by
  rfl

/-- The number of hyperedges in `copyHypergraph L` is
`(Fintype.card V).descFactorial (Fintype.card W)`. -/
theorem card_copyHypergraph {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (L : _root_.SimpleGraph W) :
    (copyHypergraph (V := V) L).card = (Fintype.card V).descFactorial (Fintype.card W) := by
  classical
  rw [copyHypergraph_def, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_embedding_eq]

/-- `copyHypergraph L` is `L.edgeSet.ncard`-uniform. -/
theorem card_eq_of_mem_copyHypergraph {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (L : _root_.SimpleGraph W) {e : Finset {e : Sym2 V // ¬ e.IsDiag}}
    (he : e ∈ copyHypergraph (V := V) L) :
    e.card = L.edgeSet.ncard := by
  classical
  rw [copyHypergraph_def, Multiset.mem_map] at he
  obtain ⟨f, -, rfl⟩ := he
  exact card_copyEdgeFinset L f

private lemma copyEdgeFinset_subset_edgeFinsetNonDiag_iff {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] (L : _root_.SimpleGraph W) (G : _root_.SimpleGraph V) (f : W ↪ V) :
    copyEdgeFinset L f ⊆ edgeFinsetNonDiag G ↔ ∀ u v : W, L.Adj u v → G.Adj (f u) (f v) := by
  classical
  constructor
  · intro hsub u v huv
    have hnd : ¬ (Sym2.map f s(u, v)).IsDiag := by
      simpa [f.injective.eq_iff] using L.ne_of_adj huv
    have hmem : (⟨Sym2.map f s(u, v), hnd⟩ : {e : Sym2 V // ¬ e.IsDiag}) ∈
        copyEdgeFinset L f := by
      rw [copyEdgeFinset_def, Finset.mem_image]
      exact ⟨⟨s(u, v), L.mem_edgeFinset.mpr (L.mem_edgeSet.mpr huv)⟩, Finset.mem_attach _ _, rfl⟩
    have hG := (mem_edgeFinsetNonDiag_iff G _).mp (hsub hmem)
    simpa using hG
  · intro hadj e he
    rw [copyEdgeFinset_def, Finset.mem_image] at he
    obtain ⟨⟨e', he'⟩, -, rfl⟩ := he
    rw [mem_edgeFinsetNonDiag_iff]
    induction e' using Sym2.ind with | _ u v =>
    have huv : L.Adj u v := L.mem_edgeSet.mp (L.mem_edgeFinset.mp he')
    simpa using hadj u v huv

/-- The induced sub-hypergraph of `copyHypergraph L` on `edgeFinsetNonDiag G` has cardinality
equal to `G.labelledCopyCount L`. -/
theorem card_inducedSubhypergraph_copyHypergraph {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] (L : _root_.SimpleGraph W) (G : _root_.SimpleGraph V) :
    (inducedSubhypergraph (copyHypergraph (V := V) L) (edgeFinsetNonDiag G)).card =
      G.labelledCopyCount L := by
  classical
  rw [inducedSubhypergraph_def, copyHypergraph_def, Multiset.filter_map, Multiset.card_map]
  change ((Finset.univ : Finset (W ↪ V)).filter
    (fun f ↦ copyEdgeFinset L f ⊆ edgeFinsetNonDiag G)).card = G.labelledCopyCount L
  rw [← Fintype.card_coe, _root_.SimpleGraph.labelledCopyCount]
  let e : {f : W ↪ V // f ∈ (Finset.univ : Finset (W ↪ V)).filter
      (fun f ↦ copyEdgeFinset L f ⊆ edgeFinsetNonDiag G)} ≃ _root_.SimpleGraph.Copy L G :=
    { toFun := fun f ↦
        ⟨⟨f.val, fun {u v} huv ↦
            (copyEdgeFinset_subset_edgeFinsetNonDiag_iff L G f.val).mp
              (Finset.mem_filter.mp f.property).2 u v huv⟩,
          f.val.injective⟩
      invFun := fun c ↦
        ⟨⟨c.toHom, c.injective⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (copyEdgeFinset_subset_edgeFinsetNonDiag_iff L G ⟨c.toHom, c.injective⟩).mpr
            fun _ _ huv ↦ c.toHom.map_rel huv⟩⟩
      left_inv := fun f ↦ Subtype.ext (Function.Embedding.ext fun _ ↦ rfl)
      right_inv := fun c ↦ _root_.SimpleGraph.Copy.ext fun _ ↦ rfl }
  convert Fintype.card_congr e

end CopyHypergraph

/-! ### 2. Co-Degree Bound for `copyHypergraph L` via `L.twoDensity` -/

section CoDegreeBound

/-- Explicit co-degree constant `2 ^ |E(L)| * 2 ^ |W| * |W|!` for `copyHypergraph L`. -/
noncomputable def copyHypergraphCodegreeConst {W : Type*} [Fintype W]
    (L : _root_.SimpleGraph W) : ℝ :=
  (2 : ℝ) ^ L.edgeSet.ncard * (2 : ℝ) ^ Fintype.card W * ((Fintype.card W).factorial : ℝ)

/-- `copyHypergraphCodegreeConst L` is always at least `1`. -/
theorem one_le_copyHypergraphCodegreeConst {W : Type*} [Fintype W]
    (L : _root_.SimpleGraph W) :
    1 ≤ copyHypergraphCodegreeConst L := by
  unfold copyHypergraphCodegreeConst
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ L.edgeSet.ncard := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Fintype.card W := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ ((Fintype.card W).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card W)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

private lemma pow_le_two_pow_mul_descFactorial {n k : ℕ} (hn : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn' : 2 * k ≤ n := by lia
    have hstep : n ≤ 2 * (n - k) := by lia
    calc
      n ^ (k + 1) = n ^ k * n := pow_succ n k
      _ ≤ (2 ^ k * n.descFactorial k) * (2 * (n - k)) := Nat.mul_le_mul (ih hn') hstep
      _ = 2 ^ (k + 1) * ((n - k) * n.descFactorial k) := by ring
      _ = 2 ^ (k + 1) * n.descFactorial (k + 1) := by rw [Nat.descFactorial_succ]

private lemma choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n ^ 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  rw [← sq] at hmul
  lia

private noncomputable def incidentVerts {W : Type*} [Fintype W]
    (E : Finset (Sym2 W)) : Finset W := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ e ∈ E, u ∈ e

private noncomputable def incidentVertsNonDiag {V : Type*} [Fintype V]
    (s : Finset {e : Sym2 V // ¬ e.IsDiag}) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦ ∃ e ∈ s, x ∈ e.val

private noncomputable def subgraphOfEdgeSubset {W : Type*} [Fintype W]
    (L : _root_.SimpleGraph W) {E : Finset (Sym2 W)} (hE : (E : Set (Sym2 W)) ⊆ L.edgeSet) :
    L.Subgraph where
  verts := (incidentVerts E : Set W)
  Adj u v := s(u, v) ∈ E
  adj_sub huv := L.mem_edgeSet.mp (hE huv)
  edge_vert {u v} huv := by
    classical
    simp only [incidentVerts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ huv ↦ by rwa [Sym2.eq_swap]⟩

private lemma edgeSet_subgraphOfEdgeSubset {W : Type*} [Fintype W]
    (L : _root_.SimpleGraph W) {E : Finset (Sym2 W)} (hE : (E : Set (Sym2 W)) ⊆ L.edgeSet) :
    (subgraphOfEdgeSubset L hE).edgeSet = (E : Set (Sym2 W)) := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp [subgraphOfEdgeSubset]

private lemma ncard_edgeSet_subgraphOfEdgeSubset {W : Type*} [Fintype W]
    (L : _root_.SimpleGraph W) {E : Finset (Sym2 W)} (hE : (E : Set (Sym2 W)) ⊆ L.edgeSet) :
    (subgraphOfEdgeSubset L hE).edgeSet.ncard = E.card := by
  rw [edgeSet_subgraphOfEdgeSubset, Set.ncard_coe_finset]

private lemma ncard_verts_subgraphOfEdgeSubset {W : Type*} [Fintype W]
    (L : _root_.SimpleGraph W) {E : Finset (Sym2 W)} (hE : (E : Set (Sym2 W)) ⊆ L.edgeSet) :
    (subgraphOfEdgeSubset L hE).verts.ncard = (incidentVerts E).card := by
  simp [subgraphOfEdgeSubset]

private lemma card_incidentVerts_eq_two_of_card_eq_one {W : Type*} [Fintype W]
    (L : _root_.SimpleGraph W) {E : Finset (Sym2 W)} (hE : (E : Set (Sym2 W)) ⊆ L.edgeSet)
    (h1 : E.card = 1) :
    (incidentVerts E).card = 2 := by
  classical
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := L.ne_of_adj (L.mem_edgeSet.mp (hE (Finset.mem_singleton_self _)))
  have hset : incidentVerts ({s(u, v)} : Finset (Sym2 W)) = {u, v} := by
    ext x
    simp [incidentVerts, Sym2.mem_iff]
  rw [hset, Finset.card_pair huv]

private lemma fiber_card_le_factorial_mul_pow {W V : Type*} [Fintype W] [Fintype V]
    (s : Finset {e : Sym2 V // ¬ e.IsDiag}) (E : Finset (Sym2 W))
    (F : Finset (W ↪ V))
    (hF : ∀ f ∈ F,
      (∀ e' ∈ E, ∃ e ∈ s, Sym2.map f e' = e.val) ∧
      (∀ e ∈ s, ∃ e' ∈ E, Sym2.map f e' = e.val)) :
    F.card ≤
      (Fintype.card W).factorial *
        (Fintype.card V) ^ (Fintype.card W - (incidentVerts E).card) := by
  classical
  set A := incidentVerts E
  set B := incidentVertsNonDiag s
  by_cases hne : F.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    have hf₀_prop := hF f₀ hf₀
    have hmap_into : ∀ f ∈ F, ∀ u ∈ A, f u ∈ B := by
      intro f hf u hu
      have hf_prop := hF f hf
      simp only [A, incidentVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨e', he'E, hu_mem⟩ := hu
      obtain ⟨e, hes, heq⟩ := hf_prop.1 e' he'E
      simp only [B, incidentVertsNonDiag, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨e, hes, by rw [← heq]; exact Sym2.mem_map.mpr ⟨u, hu_mem, rfl⟩⟩
    have hcard_le : B.card ≤ A.card := by
      have hsurj : ∀ x ∈ B, ∃ u ∈ A, f₀ u = x := by
        intro x hx
        simp only [B, incidentVertsNonDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨e, hes, hx_mem⟩ := hx
        obtain ⟨e', he'E, heq⟩ := hf₀_prop.2 e hes
        rw [← heq, Sym2.mem_map] at hx_mem
        obtain ⟨u, hu_mem, hfu⟩ := hx_mem
        refine ⟨u, ?_, hfu⟩
        simp only [A, incidentVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e', he'E, hu_mem⟩
      have hsub : B ⊆ A.image f₀ := fun x hx ↦ by
        obtain ⟨u, huA, rfl⟩ := hsurj x hx
        exact Finset.mem_image_of_mem f₀ huA
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    let Φ : F → (A ↪ B) × ((Finset.univ \ A : Finset W) → V) := fun f ↦
      (⟨fun u ↦ ⟨f.val u.val, hmap_into f.val f.property u.val u.property⟩,
        fun u₁ u₂ h ↦ Subtype.ext (f.val.injective (congrArg Subtype.val h))⟩,
       fun u ↦ f.val u.val)
    have hΦ_inj : Function.Injective Φ := by
      intro f₁ f₂ hΦ
      refine Subtype.ext (Function.Embedding.ext fun u ↦ ?_)
      by_cases hu : u ∈ A
      · exact congrArg (fun p ↦ (p.1 ⟨u, hu⟩).val) hΦ
      · exact congrArg (fun p ↦ p.2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩) hΦ
    have hF_le := Fintype.card_le_of_injective Φ hΦ_inj
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fun, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ] at hF_le
    have hdesc_le : B.card.descFactorial A.card ≤ (Fintype.card W).factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have hch_le : B.card.choose A.card ≤ 1 := by
        by_cases hlt : B.card < A.card
        · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le 1
        · have heq : B.card = A.card := by lia
          rw [heq, Nat.choose_self]
      calc
        A.card.factorial * B.card.choose A.card
          ≤ A.card.factorial * 1 := Nat.mul_le_mul_left _ hch_le
        _ = A.card.factorial := Nat.mul_one _
        _ ≤ (Fintype.card W).factorial := Nat.factorial_le (Finset.card_le_univ A)
    exact hF_le.trans (Nat.mul_le_mul_right _ hdesc_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Co-degree bound for `copyHypergraph L`**: for any nonempty finite graph `L` on `W` and any
finite host vertex type `V` with `2 * |W| ≤ |V|` and `2 ≤ |V|`, every nonempty `ℓ`-subset `s` of
non-diagonal pairs (`1 ≤ ℓ`) has co-degree in `copyHypergraph L` bounded by
`copyHypergraphCodegreeConst L * (|V| ^ (-1 / L.twoDensity)) ^ (ℓ - 1) * |H| / |V|.choose 2`. -/
theorem coDegree_copyHypergraph_le {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {L : _root_.SimpleGraph W} (hL : L.edgeSet.Nonempty)
    (hnw : 2 * Fintype.card W ≤ Fintype.card V) (hn2 : 2 ≤ Fintype.card V)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (s : Finset {e : Sym2 V // ¬ e.IsDiag}) (hs : s.card = ℓ) :
    (coDegree (copyHypergraph (V := V) L) s : ℝ) ≤
      copyHypergraphCodegreeConst L *
        ((Fintype.card V : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
        ((copyHypergraph (V := V) L).card : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by
  classical
  set n := Fintype.card V
  set w := Fintype.card W
  set r := L.edgeSet.ncard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 0 < n)
  have hm2_pos : 0 < L.twoDensity := _root_.SimpleGraph.twoDensity_pos_of_edgeSet_nonempty hL
  have hw2 : 2 ≤ w := by
    obtain ⟨e, he⟩ := hL
    induction e using Sym2.ind with | _ u v =>
    exact Fintype.one_lt_card_iff.mpr ⟨u, v, L.ne_of_adj (L.mem_edgeSet.mp he)⟩
  have hcodeg_eq : coDegree (copyHypergraph (V := V) L) s =
      ((Finset.univ : Finset (W ↪ V)).filter fun f ↦ s ⊆ copyEdgeFinset L f).card := by
    rw [coDegree_def, copyHypergraph_def, Multiset.filter_map, Multiset.card_map]
    rfl
  let S_of : (W ↪ V) → Finset (Sym2 W) := fun f ↦
    L.edgeFinset.filter fun e' ↦ ∃ e ∈ s, Sym2.map f e' = e.val
  have hS_maps : ∀ f ∈ (Finset.univ : Finset (W ↪ V)).filter (fun f ↦ s ⊆ copyEdgeFinset L f),
      S_of f ∈ L.edgeFinset.powersetCard ℓ := by
    intro f hf
    have hsub := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have himg : (S_of f).image (Sym2.map f) = s.image Subtype.val := by
      ext x
      simp only [Finset.mem_image, S_of, Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨-, ⟨e, hes, heq⟩⟩, rfl⟩
        exact ⟨e, hes, heq.symm⟩
      · rintro ⟨e, hes, rfl⟩
        have he_copy := hsub hes
        rw [copyEdgeFinset_def, Finset.mem_image] at he_copy
        obtain ⟨⟨e', he'⟩, -, heq⟩ := he_copy
        have hval : Sym2.map f e' = e.val := congrArg Subtype.val heq
        exact ⟨e', ⟨he', ⟨e, hes, hval⟩⟩, hval⟩
    have hcard_eq : (S_of f).card = s.card := by
      rw [← Finset.card_image_of_injective (S_of f) (Sym2.map.injective f.injective), himg,
        Finset.card_image_of_injective s Subtype.val_injective]
    exact hcard_eq.trans hs
  have hpart :
      ((Finset.univ : Finset (W ↪ V)).filter fun f ↦ s ⊆ copyEdgeFinset L f).card =
        ∑ E ∈ L.edgeFinset.powersetCard ℓ,
          (((Finset.univ : Finset (W ↪ V)).filter fun f ↦ s ⊆ copyEdgeFinset L f).filter
            fun f ↦ S_of f = E).card :=
    Finset.card_eq_sum_card_fiberwise hS_maps
  have hterm_le : ∀ E ∈ L.edgeFinset.powersetCard ℓ,
      ((((Finset.univ : Finset (W ↪ V)).filter fun f ↦ s ⊆ copyEdgeFinset L f).filter
          fun f ↦ S_of f = E).card : ℝ) ≤
        (w.factorial : ℝ) * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
          ((n : ℝ) ^ (w - 2)) := by
    intro E hE
    rw [Finset.mem_powersetCard] at hE
    have hE_set : (E : Set (Sym2 W)) ⊆ L.edgeSet := fun e he ↦ L.mem_edgeFinset.mp (hE.1 he)
    have hcard_nat := fiber_card_le_factorial_mul_pow s E
      (((Finset.univ : Finset (W ↪ V)).filter fun f ↦ s ⊆ copyEdgeFinset L f).filter
        fun f ↦ S_of f = E)
      (fun f hf ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨fun e' he' ↦ ?_, fun e hes ↦ ?_⟩
        · rw [← hf.2] at he'
          exact (Finset.mem_filter.mp he').2
        · have he_copy := hf.1 hes
          rw [copyEdgeFinset_def, Finset.mem_image] at he_copy
          obtain ⟨⟨e', he'⟩, -, heq⟩ := he_copy
          have hval : Sym2.map f e' = e.val := congrArg Subtype.val heq
          refine ⟨e', ?_, hval⟩
          rw [← hf.2]
          exact Finset.mem_filter.mpr ⟨he', ⟨e, hes, hval⟩⟩)
    set v₀ := (incidentVerts E).card
    have hv₀_le_w : v₀ ≤ w := Finset.card_le_univ _
    have hpow_le : ((n : ℝ) ^ (w - v₀)) ≤
        ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) * (n : ℝ) ^ (w - 2) := by
      by_cases hℓ_eq : ℓ = 1
      · have hv₀_eq : v₀ = 2 := card_incidentVerts_eq_two_of_card_eq_one L hE_set (hE.2.trans hℓ_eq)
        rw [hv₀_eq, hℓ_eq, Nat.sub_self, pow_zero, one_mul]
      · have hℓ2 : 2 ≤ ℓ := by lia
        let K := subgraphOfEdgeSubset L hE_set
        have hK_edge : K.edgeSet.ncard = ℓ :=
          (ncard_edgeSet_subgraphOfEdgeSubset L hE_set).trans hE.2
        have hK_verts : K.verts.ncard = v₀ := ncard_verts_subgraphOfEdgeSubset L hE_set
        have hK2 : 2 ≤ K.edgeSet.ncard := by rw [hK_edge]; exact hℓ2
        have hv₀_ge3 : 3 ≤ v₀ := by
          rw [← hK_verts]
          exact _root_.SimpleGraph.Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet K hK2
        have hm2_ge := _root_.SimpleGraph.le_twoDensity_of_subgraph K hK2
        rw [hK_edge, hK_verts] at hm2_ge
        have hv₀_sub_pos : (0 : ℝ) < (v₀ : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (v₀ : ℝ) := by exact_mod_cast hv₀_ge3
          linarith
        have hexp_le : ((ℓ - 1 : ℕ) : ℝ) / L.twoDensity ≤ (v₀ : ℝ) - 2 := by
          rw [Nat.cast_sub hℓ1, Nat.cast_one]
          rw [div_le_iff₀ hm2_pos]
          have := (div_le_iff₀ hv₀_sub_pos).mp hm2_ge
          linarith
        have hreal_exp : ((w - v₀ : ℕ) : ℝ) ≤
            ((w - 2 : ℕ) : ℝ) + ((ℓ - 1 : ℕ) : ℝ) * (-(1 / L.twoDensity)) := by
          rw [Nat.cast_sub hv₀_le_w, Nat.cast_sub hw2, Nat.cast_ofNat]
          have : ((ℓ - 1 : ℕ) : ℝ) * (-(1 / L.twoDensity)) =
              -(((ℓ - 1 : ℕ) : ℝ) / L.twoDensity) := by ring
          linarith
        calc
          (n : ℝ) ^ (w - v₀)
            = (n : ℝ) ^ ((w - v₀ : ℕ) : ℝ) := (Real.rpow_natCast (n : ℝ) (w - v₀)).symm
          _ ≤ (n : ℝ) ^ (((w - 2 : ℕ) : ℝ) + ((ℓ - 1 : ℕ) : ℝ) * (-(1 / L.twoDensity))) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by lia : 1 ≤ n)) hreal_exp
          _ = (n : ℝ) ^ ((w - 2 : ℕ) : ℝ) *
                (n : ℝ) ^ (((ℓ - 1 : ℕ) : ℝ) * (-(1 / L.twoDensity))) :=
              Real.rpow_add hn_pos _ _
          _ = ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) * (n : ℝ) ^ (w - 2) := by
              rw [Real.rpow_natCast, mul_comm (((ℓ - 1 : ℕ) : ℝ)), Real.rpow_mul hn_pos.le,
                Real.rpow_natCast, mul_comm]
    have hcard_real :
        ((((Finset.univ : Finset (W ↪ V)).filter fun f ↦ s ⊆ copyEdgeFinset L f).filter
            fun f ↦ S_of f = E).card : ℝ) ≤
          (w.factorial : ℝ) * (n : ℝ) ^ (w - v₀) := by
      exact_mod_cast hcard_nat
    exact hcard_real.trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by ring))
  have hsum_le :
      (coDegree (copyHypergraph (V := V) L) s : ℝ) ≤
        ((L.edgeFinset.powersetCard ℓ).card : ℝ) *
          ((w.factorial : ℝ) * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
            (n : ℝ) ^ (w - 2)) := by
    rw [hcodeg_eq, hpart, Nat.cast_sum]
    calc
      ∑ E ∈ L.edgeFinset.powersetCard ℓ,
          ((((Finset.univ : Finset (W ↪ V)).filter fun f ↦ s ⊆ copyEdgeFinset L f).filter
              fun f ↦ S_of f = E).card : ℝ)
        ≤ ∑ _ ∈ L.edgeFinset.powersetCard ℓ,
            ((w.factorial : ℝ) * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
              (n : ℝ) ^ (w - 2)) := Finset.sum_le_sum hterm_le
      _ = ((L.edgeFinset.powersetCard ℓ).card : ℝ) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hpowcard_le : ((L.edgeFinset.powersetCard ℓ).card : ℝ) ≤ (2 : ℝ) ^ r := by
    have hnat : (L.edgeFinset.powersetCard ℓ).card ≤ 2 ^ r := by
      rw [Finset.card_powersetCard, show L.edgeFinset.card = r by
        dsimp [r]; rw [← L.coe_edgeFinset, Set.ncard_coe_finset]]
      exact Nat.choose_le_two_pow r ℓ
    exact_mod_cast hnat
  have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn2
  have hpow_div :
      (n : ℝ) ^ (w - 2) ≤
        (2 : ℝ) ^ w * ((copyHypergraph (V := V) L).card : ℝ) / (n.choose 2 : ℝ) := by
    rw [le_div_iff₀ hc2_pos, card_copyHypergraph]
    have hnat1 : n ^ w ≤ 2 ^ w * n.descFactorial w := pow_le_two_pow_mul_descFactorial hnw
    have hnat2 : n.choose 2 ≤ n ^ 2 := choose_two_le_sq n
    have hnat3 : n ^ (w - 2) * n.choose 2 ≤ 2 ^ w * n.descFactorial w := by
      calc
        n ^ (w - 2) * n.choose 2 ≤ n ^ (w - 2) * n ^ 2 := Nat.mul_le_mul_left _ hnat2
        _ = n ^ w := by rw [← pow_add, Nat.sub_add_cancel hw2]
        _ ≤ 2 ^ w * n.descFactorial w := hnat1
    exact_mod_cast hnat3
  have hbase_nn : 0 ≤ (w.factorial : ℝ) * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
      (n : ℝ) ^ (w - 2) := by positivity
  calc
    (coDegree (copyHypergraph (V := V) L) s : ℝ)
      ≤ ((L.edgeFinset.powersetCard ℓ).card : ℝ) *
          ((w.factorial : ℝ) * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
            (n : ℝ) ^ (w - 2)) := hsum_le
    _ ≤ (2 : ℝ) ^ r *
          ((w.factorial : ℝ) * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
            (n : ℝ) ^ (w - 2)) := mul_le_mul_of_nonneg_right hpowcard_le hbase_nn
    _ ≤ (2 : ℝ) ^ r *
          ((w.factorial : ℝ) * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
            ((2 : ℝ) ^ w * ((copyHypergraph (V := V) L).card : ℝ) / (n.choose 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_div (by positivity)) (by positivity)
    _ = copyHypergraphCodegreeConst L *
          ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) *
          ((copyHypergraph (V := V) L).card : ℝ) / (n.choose 2 : ℝ) := by
        unfold copyHypergraphCodegreeConst; ring

end CoDegreeBound

/-! ### 3. Disjoint-Support Factorization and Bernstein Tail under $G(V, p)$ -/

section DisjointTail

/-- **Disjoint-support probability factorization under `G(V, p)`**: for disjoint finsets `T, B` of
non-diagonal pairs, the probability that every pair in `T` is an edge of `G` and at least `thresh`
pairs in `B` are edges of `G` equals `(p : ℝ) ^ T.card` times the marginal probability of the
second event. -/
theorem binomialRandom_real_subset_and_inter_ge_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (T B : Finset {e : Sym2 V // ¬ e.IsDiag}) (hdisj : Disjoint T B)
    (thresh : ℝ) :
    (_root_.SimpleGraph.binomialRandom V p).real {G : _root_.SimpleGraph V |
        T ⊆ edgeFinsetNonDiag G ∧ thresh ≤ ((edgeFinsetNonDiag G ∩ B).card : ℝ)} =
      (p : ℝ) ^ T.card *
        (_root_.SimpleGraph.binomialRandom V p).real
          {G : _root_.SimpleGraph V | thresh ≤ ((edgeFinsetNonDiag G ∩ B).card : ℝ)} := by
  classical
  rw [← _root_.SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom V p]
  set μ := _root_.SimpleGraph.inhomogeneousRandomMeasure V (fun _ ↦ p)
  set E₁ : Set (_root_.SimpleGraph V) := {G | T ⊆ edgeFinsetNonDiag G}
  set E₂ : Set (_root_.SimpleGraph V) := {G | thresh ≤ ((edgeFinsetNonDiag G ∩ B).card : ℝ)}
  have hE12 : {G : _root_.SimpleGraph V |
      T ⊆ edgeFinsetNonDiag G ∧ thresh ≤ ((edgeFinsetNonDiag G ∩ B).card : ℝ)} = E₁ ∩ E₂ := rfl
  rw [hE12]
  have hreal_int : ∀ E : Set (_root_.SimpleGraph V),
      μ.real E = ∫ G, E.indicator (1 : _root_.SimpleGraph V → ℝ) G ∂μ := fun E ↦ by
    rw [MeasureTheory.integral_indicator_one (Set.toFinite E).measurableSet]
  rw [hreal_int (E₁ ∩ E₂), hreal_int E₂]
  have hind_mul : (E₁ ∩ E₂).indicator (1 : _root_.SimpleGraph V → ℝ) =
      fun G ↦ E₁.indicator (1 : _root_.SimpleGraph V → ℝ) G *
        E₂.indicator (1 : _root_.SimpleGraph V → ℝ) G := by
    ext G
    by_cases h1 : G ∈ E₁ <;> by_cases h2 : G ∈ E₂ <;> simp [h1, h2]
  rw [hind_mul]
  set A_sym : Finset (Sym2 V) := T.image Subtype.val
  set B_sym : Finset (Sym2 V) := B.image Subtype.val
  have hA_nd : ∀ e ∈ A_sym, ¬ e.IsDiag := by
    intro e he
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp he
    exact e'.property
  have hB_nd : ∀ e ∈ B_sym, ¬ e.IsDiag := by
    intro e he
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp he
    exact e'.property
  have hdisj_sym : Disjoint A_sym B_sym := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp heA
    obtain ⟨e₂, he₂, hval⟩ := Finset.mem_image.mp heB
    have heq : e₂ = e₁ := Subtype.ext hval
    exact Finset.disjoint_left.mp hdisj he₁ (heq ▸ he₂)
  have hf : ∀ G₁ G₂ : _root_.SimpleGraph V,
      (∀ e ∈ A_sym, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
      E₁.indicator (1 : _root_.SimpleGraph V → ℝ) G₁ =
        E₁.indicator (1 : _root_.SimpleGraph V → ℝ) G₂ := by
    intro G₁ G₂ hagree
    have hiff : G₁ ∈ E₁ ↔ G₂ ∈ E₁ := by
      simp only [E₁, Set.mem_ofPred_eq, Finset.subset_iff, mem_edgeFinsetNonDiag_iff]
      exact ⟨fun h e heT ↦ (hagree e.val (Finset.mem_image_of_mem _ heT)).mp (h heT),
             fun h e heT ↦ (hagree e.val (Finset.mem_image_of_mem _ heT)).mpr (h heT)⟩
    by_cases h1 : G₁ ∈ E₁
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  have hg : ∀ G₁ G₂ : _root_.SimpleGraph V,
      (∀ e ∈ B_sym, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
      E₂.indicator (1 : _root_.SimpleGraph V → ℝ) G₁ =
        E₂.indicator (1 : _root_.SimpleGraph V → ℝ) G₂ := by
    intro G₁ G₂ hagree
    have hinter_eq : edgeFinsetNonDiag G₁ ∩ B = edgeFinsetNonDiag G₂ ∩ B := by
      ext e
      simp only [Finset.mem_inter, mem_edgeFinsetNonDiag_iff]
      exact ⟨fun ⟨h1, hB⟩ ↦ ⟨(hagree e.val (Finset.mem_image_of_mem _ hB)).mp h1, hB⟩,
             fun ⟨h2, hB⟩ ↦ ⟨(hagree e.val (Finset.mem_image_of_mem _ hB)).mpr h2, hB⟩⟩
    have hiff : G₁ ∈ E₂ ↔ G₂ ∈ E₂ := by simp only [E₂, Set.mem_ofPred_eq, hinter_eq]
    by_cases h1 : G₁ ∈ E₂
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  rw [_root_.SimpleGraph.integral_mul_of_disjoint_edgeSupport
    (fun _ ↦ p) hA_nd hB_nd hdisj_sym hf hg, ← hreal_int E₁]
  congr 1
  have hE1_cyl : E₁ = {G : _root_.SimpleGraph V |
      (∀ e ∈ A_sym, e ∈ G.edgeSet) ∧ (∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet)} := by
    ext G
    simp only [E₁, Set.mem_ofPred_eq, Finset.subset_iff, mem_edgeFinsetNonDiag_iff,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, A_sym, Finset.mem_image]
    exact ⟨fun h _ ⟨e', he'T, hval⟩ ↦ hval ▸ h he'T, fun h e heT ↦ h e.val ⟨e, heT, rfl⟩⟩
  rw [hE1_cyl, measureReal_def, _root_.SimpleGraph.inhomogeneousRandomMeasure_cylinder (fun _ ↦ p)
    hA_nd (by simp) (Finset.disjoint_empty_right _), Finset.prod_empty, mul_one,
    Finset.prod_const, Finset.card_image_of_injective _ Subtype.val_injective,
    ENNReal.toReal_ofReal (pow_nonneg p.property.1 _)]

/-- **Joint subset-inclusion and Bernstein upper-tail bound under `G(V, p)`**: for disjoint finsets
`T, B` of non-diagonal pairs, if `(p : ℝ) * B.card + t ≤ thresh`, `0 ≤ t`, and
`(p : ℝ) * B.card ≤ V_bound`, then the joint probability that `T ⊆ E(G)` and `|E(G) ∩ B| ≥ thresh`
is at most `(p : ℝ) ^ T.card * Real.exp (-t ^ 2 / (2 * V_bound + 2 / 3 * t))`. -/
theorem binomialRandom_real_subset_and_inter_ge_le_exp_bernstein {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) (T B : Finset {e : Sym2 V // ¬ e.IsDiag})
    (hdisj : Disjoint T B) {thresh V_bound t : ℝ} (ht : 0 ≤ t)
    (hthresh : (p : ℝ) * (B.card : ℝ) + t ≤ thresh)
    (hV : (p : ℝ) * (B.card : ℝ) ≤ V_bound) :
    (_root_.SimpleGraph.binomialRandom V p).real {G : _root_.SimpleGraph V |
        T ⊆ edgeFinsetNonDiag G ∧ thresh ≤ ((edgeFinsetNonDiag G ∩ B).card : ℝ)} ≤
      (p : ℝ) ^ T.card * Real.exp (-t ^ 2 / (2 * V_bound + 2 / 3 * t)) := by
  classical
  rw [binomialRandom_real_subset_and_inter_ge_eq p T B hdisj thresh]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg p.property.1 _)
  have hsum_eq : ∀ G : _root_.SimpleGraph V,
      ((edgeFinsetNonDiag G ∩ B).card : ℝ) =
        ∑ e ∈ B, (1 : ℝ) * _root_.SimpleGraph.graphEdgeIndicator e.val G := fun G ↦ by
    have hfilt : edgeFinsetNonDiag G ∩ B = B.filter (fun e ↦ e.val ∈ G.edgeSet) := by
      ext e; simp [and_comm]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [one_mul, _root_.SimpleGraph.graphEdgeIndicator_apply]
    split_ifs <;> simp
  have hsub : {G : _root_.SimpleGraph V | thresh ≤ ((edgeFinsetNonDiag G ∩ B).card : ℝ)} ⊆
      {G : _root_.SimpleGraph V |
        (p : ℝ) * (∑ _ ∈ B, (1 : ℝ)) + t ≤
          ∑ e ∈ B, (1 : ℝ) * _root_.SimpleGraph.graphEdgeIndicator e.val G} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Finset.sum_const, nsmul_eq_mul, mul_one] at hG ⊢
    rw [← hsum_eq G]
    exact hthresh.trans hG
  have hbern := _root_.SimpleGraph.binomialRandom_real_sum_weight_ge_le_exp_bernstein p B
    (fun _ ↦ 1) (b := 1) (V_bound := V_bound) (t := t)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) zero_lt_one
    (by simpa using hV) ht
  have hbern' :
      (_root_.SimpleGraph.binomialRandom V p).real {G : _root_.SimpleGraph V |
          (p : ℝ) * (∑ _ ∈ B, (1 : ℝ)) + t ≤
            ∑ e ∈ B, (1 : ℝ) * _root_.SimpleGraph.graphEdgeIndicator e.val G} ≤
        Real.exp (-t ^ 2 / (2 * V_bound + 2 / 3 * t)) := by
    simpa [mul_one] using hbern
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hbern'

end DisjointTail

/-! ### 4. Elementary Fingerprint Binomial-Entropy Sum Bound -/

section FingerprintSum

/-- Elementary algebraic bound `α * log (e / α) ≤ 3 * √α` for `0 < α ≤ 1`. -/
theorem mul_log_exp_div_le_three_mul_sqrt {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    α * Real.log (Real.exp 1 / α) ≤ 3 * Real.sqrt α := by
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hinv_pos : 0 < 1 / Real.sqrt α := one_div_pos.mpr hsq_pos
  have hlog_sq : Real.log (1 / Real.sqrt α) ≤ 1 / Real.sqrt α - 1 :=
    Real.log_le_sub_one_of_pos hinv_pos
  have hinv_eq : 1 / α = (1 / Real.sqrt α) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hα0.le]
  have hlog_inv : Real.log (1 / α) ≤ 2 / Real.sqrt α := by
    rw [hinv_eq, Real.log_pow, Nat.cast_ofNat]
    have h2 : 2 * (1 / Real.sqrt α) = 2 / Real.sqrt α := by ring
    linarith
  have hlog_split : Real.log (Real.exp 1 / α) = 1 + Real.log (1 / α) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hα0.ne', Real.log_exp,
      Real.log_div one_ne_zero hα0.ne', Real.log_one]
    ring
  have hα_le_sq : α ≤ Real.sqrt α := by
    have hsq1 : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1
    have hmul_sq : Real.sqrt α * Real.sqrt α ≤ Real.sqrt α * 1 :=
      mul_le_mul_of_nonneg_left hsq1 hsq_pos.le
    simpa [Real.mul_self_sqrt hα0.le] using hmul_sq
  have hmul : α * (2 / Real.sqrt α) = 2 * Real.sqrt α := by
    calc
      α * (2 / Real.sqrt α)
        = (Real.sqrt α * Real.sqrt α) * (2 / Real.sqrt α) := by rw [Real.mul_self_sqrt hα0.le]
      _ = 2 * Real.sqrt α := by field_simp [hsq_pos.ne']
  have hmul_le : α * Real.log (1 / α) ≤ α * (2 / Real.sqrt α) :=
    mul_le_mul_of_nonneg_left hlog_inv hα0.le
  rw [hlog_split]
  linarith

private lemma mul_log_exp_div_mono {u α : ℝ} (hu0 : 0 < u) (huα : u ≤ α) (hα1 : α ≤ 1) :
    u * Real.log (Real.exp 1 / u) ≤ α * Real.log (Real.exp 1 / α) := by
  have hα0 : 0 < α := lt_of_lt_of_le hu0 huα
  have hlog_ratio : Real.log (α / u) ≤ α / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hα0 hu0)
  have hmul_ratio : u * Real.log (α / u) ≤ α - u := by
    have := mul_le_mul_of_nonneg_left hlog_ratio hu0.le
    have heq : u * (α / u - 1) = α - u := by field_simp [hu0.ne']
    linarith
  have hlog_div : Real.log (α / u) = Real.log α - Real.log u := Real.log_div hα0.ne' hu0.ne'
  have hlog_α_le : Real.log α ≤ 0 := Real.log_nonpos hα0.le hα1
  have hαu_log : α * Real.log α ≤ u * Real.log α := by nlinarith
  have h1 : u * Real.log (Real.exp 1 / u) = u - u * Real.log u := by
    rw [Real.log_div (Real.exp_pos 1).ne' hu0.ne', Real.log_exp]; ring
  have h2 : α * Real.log (Real.exp 1 / α) = α - α * Real.log α := by
    rw [Real.log_div (Real.exp_pos 1).ne' hα0.ne', Real.log_exp]; ring
  rw [h1, h2]
  rw [hlog_div] at hmul_ratio
  linarith

private lemma choose_mul_pow_le_exp {N t : ℕ} {p α : ℝ}
    (hp0 : 0 ≤ p) (hX : 0 < p * (N : ℝ)) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : (t : ℝ) ≤ α * (p * (N : ℝ))) :
    (N.choose t : ℝ) * p ^ t ≤
      Real.exp (p * (N : ℝ) * (α * Real.log (Real.exp 1 / α))) := by
  set X := p * (N : ℝ)
  have hlog_pos : 0 ≤ α * Real.log (Real.exp 1 / α) := by
    have h1 : 1 ≤ Real.exp 1 / α := by
      rw [one_le_div hα0]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact mul_nonneg hα0.le (Real.log_nonneg h1)
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    exact Real.one_le_exp (mul_nonneg hX.le hlog_pos)
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
    have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have hchoose_le : (N.choose t : ℝ) * p ^ t ≤ X ^ t / (t.factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos]
      have hnat : t.factorial * N.choose t ≤ N ^ t := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow N t
      have hreal : (N.choose t : ℝ) * (t.factorial : ℝ) ≤ (N : ℝ) ^ t := by
        have : (t.factorial : ℝ) * (N.choose t : ℝ) ≤ (N : ℝ) ^ t := by exact_mod_cast hnat
        linarith
      calc
        (N.choose t : ℝ) * p ^ t * (t.factorial : ℝ)
          = (N.choose t : ℝ) * (t.factorial : ℝ) * p ^ t := by ring
        _ ≤ (N : ℝ) ^ t * p ^ t := mul_le_mul_of_nonneg_right hreal (pow_nonneg hp0 t)
        _ = X ^ t := by dsimp [X]; rw [mul_pow, mul_comm]
    have hstirling : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp (t : ℝ) := by
      have hterm : (t : ℝ) ^ t / (t.factorial : ℝ) ≤
          ∑ k ∈ Finset.range (t + 1), (t : ℝ) ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (f := fun k ↦ (t : ℝ) ^ k / (k.factorial : ℝ))
          (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self t))
      exact hterm.trans (Real.sum_le_exp_of_nonneg ht_pos.le (t + 1))
    have hpow_exp : X ^ t / (t.factorial : ℝ) ≤ (Real.exp 1 * X / (t : ℝ)) ^ t := by
      have heq1 : X ^ t / (t.factorial : ℝ) =
          (X / (t : ℝ)) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) := by
        rw [div_pow]
        field_simp [ht_pos.ne', hfac_pos.ne']
      have heq2 : (X / (t : ℝ)) ^ t * Real.exp (t : ℝ) = (Real.exp 1 * X / (t : ℝ)) ^ t := by
        rw [show Real.exp (t : ℝ) = (Real.exp 1) ^ t by
          rw [← Real.exp_natCast_mul, mul_one], ← mul_pow]
        congr 1
        ring
      rw [heq1, ← heq2]
      exact mul_le_mul_of_nonneg_left hstirling (by positivity)
    set u := (t : ℝ) / X
    have hu0 : 0 < u := div_pos ht_pos hX
    have huα : u ≤ α := (div_le_iff₀ hX).mpr (by linarith)
    have hexp_eq : (Real.exp 1 * X / (t : ℝ)) ^ t =
        Real.exp (X * (u * Real.log (Real.exp 1 / u))) := by
      have harg : Real.exp 1 * X / (t : ℝ) = Real.exp 1 / u := by
        dsimp [u]; field_simp [ht_pos.ne', hX.ne']
      rw [harg]
      conv_lhs => rw [← Real.exp_log (div_pos (Real.exp_pos 1) hu0)]
      rw [← Real.exp_natCast_mul]
      congr 1
      dsimp [u]
      field_simp [hX.ne']
    have hmono := mul_log_exp_div_mono hu0 huα hα1
    calc
      (N.choose t : ℝ) * p ^ t ≤ X ^ t / (t.factorial : ℝ) := hchoose_le
      _ ≤ (Real.exp 1 * X / (t : ℝ)) ^ t := hpow_exp
      _ = Real.exp (X * (u * Real.log (Real.exp 1 / u))) := hexp_eq
      _ ≤ Real.exp (X * (α * Real.log (Real.exp 1 / α))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmono hX.le)

/-- **Fingerprint sum bound**: for any finite type `ι` of size `N = Fintype.card ι`, edge
probability `0 ≤ p` with `0 < p * N`, and `0 < α ≤ 1`, if `(M : ℝ) ≤ α * (p * N)` then
`∑_{|T| ≤ M} p ^ |T| ≤ (M + 1) * exp (p * N * (α * log (e / α)))`. -/
theorem sum_pow_card_le_exp_of_card_le {ι : Type*} [Fintype ι]
    {p α : ℝ} {M : ℕ} (hp0 : 0 ≤ p) (hX : 0 < p * (Fintype.card ι : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : (M : ℝ) ≤ α * (p * (Fintype.card ι : ℝ))) :
    ∑ T ∈ (Finset.univ : Finset (Finset ι)).filter (fun T ↦ T.card ≤ M), p ^ T.card ≤
      ((M : ℝ) + 1) * Real.exp (p * (Fintype.card ι : ℝ) * (α * Real.log (Real.exp 1 / α))) := by
  classical
  have hfib :
      ∑ T ∈ (Finset.univ : Finset (Finset ι)).filter (fun T ↦ T.card ≤ M), p ^ T.card =
        ∑ t ∈ Finset.range (M + 1),
          ∑ T ∈ ((Finset.univ : Finset (Finset ι)).filter (fun T ↦ T.card ≤ M)).filter
              (fun T ↦ T.card = t), p ^ T.card := by
    refine (Finset.sum_fiberwise_of_maps_to (g := Finset.card) (fun T hT ↦ ?_) _).symm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2)
  rw [hfib]
  have hinner : ∀ t ∈ Finset.range (M + 1),
      ∑ T ∈ ((Finset.univ : Finset (Finset ι)).filter (fun T ↦ T.card ≤ M)).filter
          (fun T ↦ T.card = t), p ^ T.card =
        ((Fintype.card ι).choose t : ℝ) * p ^ t := by
    intro t ht
    have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hset : ((Finset.univ : Finset (Finset ι)).filter (fun T ↦ T.card ≤ M)).filter
          (fun T ↦ T.card = t) = (Finset.univ : Finset ι).powersetCard t := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ htM, h⟩⟩
    rw [hset]
    calc
      ∑ T ∈ (Finset.univ : Finset ι).powersetCard t, p ^ T.card
        = ∑ _ ∈ (Finset.univ : Finset ι).powersetCard t, p ^ t :=
          Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
      _ = (((Finset.univ : Finset ι).powersetCard t).card : ℝ) * p ^ t := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card ι).choose t : ℝ) * p ^ t := by
          rw [Finset.card_powersetCard, Finset.card_univ]
  rw [Finset.sum_congr rfl hinner]
  calc
    ∑ t ∈ Finset.range (M + 1), ((Fintype.card ι).choose t : ℝ) * p ^ t
      ≤ ∑ _ ∈ Finset.range (M + 1),
          Real.exp (p * (Fintype.card ι : ℝ) * (α * Real.log (Real.exp 1 / α))) :=
        Finset.sum_le_sum fun t ht ↦
          choose_mul_pow_le_exp hp0 hX hα0 hα1
            ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).trans hM)
    _ = ((M : ℝ) + 1) * Real.exp (p * (Fintype.card ι : ℝ) * (α * Real.log (Real.exp 1 / α))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end FingerprintSum

/-! ### 5. Deterministic-to-Random Supersaturation Transference in $G(n, p)$ -/

section Transference

private lemma sq_le_four_mul_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hnat : n ^ 2 ≤ 4 * n.choose 2 := by
    have hle : n ≤ 2 * (n - 1) := by lia
    calc
      n ^ 2 = n * n := sq n
      _ ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n hle
      _ = 2 * (n * (n - 1)) := by ring
      _ = 2 * (2 * n.choose 2) := by rw [h2]
      _ = 4 * n.choose 2 := by ring
  exact_mod_cast hnat

private lemma labelledCopyCount_le_factorial_mul_copyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : _root_.SimpleGraph V) (L : _root_.SimpleGraph W) :
    G.labelledCopyCount L ≤ (Fintype.card W).factorial * G.copyCount L := by
  classical
  rw [_root_.SimpleGraph.labelledCopyCount, ← Finset.card_univ,
    _root_.SimpleGraph.copyCount_eq_card_image_copyToSubgraph]
  let U : Finset (_root_.SimpleGraph.Copy L G) := Finset.univ
  have hfib_le : ∀ H ∈ U.image _root_.SimpleGraph.Copy.toSubgraph,
      #(U.filter fun c : _root_.SimpleGraph.Copy L G ↦ c.toSubgraph = H) ≤
        (Fintype.card W).factorial := by
    intro H hH
    obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp hH
    let F : Finset (_root_.SimpleGraph.Copy L G) :=
      U.filter fun c : _root_.SimpleGraph.Copy L G ↦ c.toSubgraph = c₀.toSubgraph
    rw [← Fintype.card_coe F, ← Fintype.card_perm]
    let e₀ : W ≃ Set.range c₀ := Equiv.ofInjective c₀ c₀.injective
    have hrange : ∀ c : F, Set.range c.val = Set.range c₀ := by
      intro c
      have heq : c.val.toSubgraph = c₀.toSubgraph := (Finset.mem_filter.mp c.property).2
      have hv := congrArg _root_.SimpleGraph.Subgraph.verts heq
      simpa [_root_.SimpleGraph.Copy.toSubgraph] using hv
    let Φ : F → Equiv.Perm W := fun c ↦
      ((Equiv.ofInjective c.val c.val.injective).trans
        (Equiv.subtypeEquivRight fun y ↦ by rw [hrange c])).trans e₀.symm
    refine Fintype.card_le_of_injective Φ fun c₁ c₂ hΦ ↦
      Subtype.ext <| _root_.SimpleGraph.Copy.ext fun x ↦ ?_
    have hx := congrArg (fun (π : Equiv.Perm W) ↦ (e₀ (π x)).val) hΦ
    simpa [Φ, e₀] using hx
  calc
    #U = ∑ H ∈ U.image _root_.SimpleGraph.Copy.toSubgraph,
          #(U.filter fun c ↦ c.toSubgraph = H) :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    _ ≤ ∑ _ ∈ U.image _root_.SimpleGraph.Copy.toSubgraph, (Fintype.card W).factorial :=
      Finset.sum_le_sum hfib_le
    _ = (Fintype.card W).factorial * #(U.image _root_.SimpleGraph.Copy.toSubgraph) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma copyCount_le_labelledCopyCount_poly {V W : Type*} [Fintype V] [Fintype W]
    (G : _root_.SimpleGraph V) (L : _root_.SimpleGraph W) :
    G.copyCount L ≤ G.labelledCopyCount L := by
  classical
  rw [_root_.SimpleGraph.copyCount_eq_card_image_copyToSubgraph,
    _root_.SimpleGraph.labelledCopyCount]
  let U : Finset (_root_.SimpleGraph.Copy L G) := Finset.univ
  exact (Finset.card_image_le (s := U) (f := _root_.SimpleGraph.Copy.toSubgraph)).trans_eq
    (Finset.card_univ)

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ S, f i) ≤ ∑ i ∈ S, μ.real (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    linarith [measureReal_union_le (μ := μ) (f a) (⋃ i ∈ s, f i)]

private lemma mul_exp_neg_le_div {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) :
    (x + 1) * Real.exp (-(c * x)) ≤ (4 / c ^ 2) * x⁻¹ := by
  have hx_pos : 0 < x := by linarith
  have hcx_nn : 0 ≤ c * x := by positivity
  have hquad : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by
    have hterm : (c * x) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
        ∑ k ∈ Finset.range 3, (c * x) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k ↦ (c * x) ^ k / (k.factorial : ℝ))
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
    have hsum := hterm.trans (Real.sum_le_exp_of_nonneg hcx_nn 3)
    simpa [Nat.factorial] using hsum
  have hquad_pos : 0 < (c * x) ^ 2 / 2 := by positivity
  have hexp_inv : Real.exp (-(c * x)) ≤ 1 / ((c * x) ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hquad_pos hquad
  calc
    (x + 1) * Real.exp (-(c * x))
      ≤ (2 * x) * (1 / ((c * x) ^ 2 / 2)) :=
        mul_le_mul (by linarith) hexp_inv (Real.exp_pos _).le (by positivity)
    _ = (4 / c ^ 2) * x⁻¹ := by field_simp [hc.ne', hx_pos.ne']; ring

private lemma bad_event_prob_le_at_n {W : Type*} [Fintype W]
    {L : _root_.SimpleGraph W} (hL : L.edgeSet.Nonempty)
    {π ε ε' c₀ η C_T C_loss B_cont c_ch α γ δ_cont δ : ℝ}
    (hε'_pos : 0 < ε') (hε'_le_ε : ε' ≤ ε) (hε'_le_q : ε' ≤ 1 / 4)
    (hη0 : 0 < η) (hη_lt_c₀ : η < c₀)
    (hc_ch_eq : c_ch = ε' ^ 2 / 192) (hc_ch_pos : 0 < c_ch)
    (hα_pos : 0 < α) (hα_le_eps : α ≤ ε' / 8) (hα_le_one : α ≤ 1)
    (hα_ent : α * Real.log (Real.exp 1 / α) ≤ c_ch / 2)
    (hγ_pos : 0 < γ) (hγ_le_one : γ ≤ 1) (hCTγ_le : C_T * γ ≤ α)
    (hδ_cont_pos : 0 < δ_cont) (hCloss_δγ : C_loss * δ_cont * γ = ε' / 4)
    (hδ_eq : δ = δ_cont * γ ^ L.edgeSet.ncard /
      ((2 : ℝ) ^ Fintype.card W * ((Fintype.card W).factorial : ℝ)))
    (hcont_all :
      ∀ {V : Type} [Fintype V] [LinearOrder V] (H : Multiset (Finset V)) (p : ℝ),
        0 < p → p ≤ 1 → B_cont ≤ p * (Fintype.card V : ℝ) →
        H ≠ 0 → (∀ e ∈ H, e.card = L.edgeSet.ncard) →
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L.edgeSet.ncard → ∀ s : Finset V, s.card = ℓ →
          (coDegree H s : ℝ) ≤
            copyHypergraphCodegreeConst L * p ^ (ℓ - 1) * (H.card : ℝ) / (Fintype.card V : ℝ)) →
        ∃ C : Finset V → Finset V,
          (∀ T : Finset V, ((inducedSubhypergraph H (C T)).card : ℝ) ≤ η * (H.card : ℝ)) ∧
          (∀ (J : Finset V) (d : ℝ), 0 ≤ d →
            ((inducedSubhypergraph H J).card : ℝ) ≤ d * p ^ L.edgeSet.ncard * (H.card : ℝ) →
            ∃ T ⊆ J,
              (T.card : ℝ) ≤ C_T * p * (Fintype.card V : ℝ) ∧
              ((J \ C T).card : ℝ) ≤ C_loss * d * p * (Fintype.card V : ℝ)))
    {n : ℕ} {pn : unitInterval}
    (hES_n : ∀ G' : _root_.SimpleGraph (Fin n),
      (π + ε' / 2) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
      c₀ * (n : ℝ) ^ Fintype.card W ≤ (G'.copyCount L : ℝ))
    (hnw : 2 * Fintype.card W ≤ n) (hn2 : 2 ≤ n)
    (hp_ge : 1 / γ ≤ (pn : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
    (hX_ge_B : B_cont / γ ≤ (pn : ℝ) * (n.choose 2 : ℝ))
    (hX_ge_1 : 1 ≤ (pn : ℝ) * (n.choose 2 : ℝ)) :
    (_root_.SimpleGraph.binomialRandom (Fin n) pn).real
      ({G : _root_.SimpleGraph (Fin n) |
        ∀ G' : _root_.SimpleGraph (Fin n), G' ≤ G →
          (π + ε) * (pn : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
          δ * (n : ℝ) ^ Fintype.card W * (pn : ℝ) ^ L.edgeSet.ncard ≤
            (G'.copyCount L : ℝ)})ᶜ ≤
      (4 / (c_ch / 2) ^ 2) * ((pn : ℝ) * (n.choose 2 : ℝ))⁻¹ := by
  set w := Fintype.card W
  set r := L.edgeSet.ncard
  have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 0 < n)
  set X := (pn : ℝ) * (n.choose 2 : ℝ)
  have hX_pos : 0 < X := by linarith
  have hpn_pos : 0 < (pn : ℝ) := by
    by_contra hle
    have hp0 : (pn : ℝ) = 0 := le_antisymm (not_lt.mp hle) pn.property.1
    have hX0 : X = 0 := by dsimp [X]; rw [hp0, zero_mul]
    linarith
  set τ := γ * (pn : ℝ)
  have hτ_pos : 0 < τ := mul_pos hγ_pos hpn_pos
  have hτ_le_one : τ ≤ 1 := by
    calc
      τ = γ * (pn : ℝ) := rfl
      _ ≤ 1 * 1 := mul_le_mul hγ_le_one pn.property.2 pn.property.1 zero_le_one
      _ = 1 := one_mul 1
  have hrpow_le_τ : (n : ℝ) ^ (-(1 / L.twoDensity)) ≤ τ := by
    have hrp_pos : 0 < (n : ℝ) ^ (1 / L.twoDensity) := Real.rpow_pos_of_pos hn_pos _
    rw [Real.rpow_neg hn_pos.le, inv_le_comm₀ hrp_pos hτ_pos]
    have hmul := mul_le_mul_of_nonneg_left hp_ge hγ_pos.le
    have h1 : γ * (1 / γ) = 1 := by field_simp [hγ_pos.ne']
    have h2 : γ * ((pn : ℝ) * (n : ℝ) ^ (1 / L.twoDensity)) =
        τ * (n : ℝ) ^ (1 / L.twoDensity) := by dsimp [τ]; ring
    rw [inv_eq_one_div, div_le_iff₀ hτ_pos]
    linarith
  let V₀ := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  have hV₀_card : Fintype.card V₀ = n.choose 2 := by
    dsimp [V₀]; rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  have hB_le : B_cont ≤ τ * (Fintype.card V₀ : ℝ) := by
    rw [hV₀_card]
    have hmul := mul_le_mul_of_nonneg_left hX_ge_B hγ_pos.le
    have h1 : γ * (B_cont / γ) = B_cont := mul_div_cancel₀ B_cont hγ_pos.ne'
    have h2 : γ * X = τ * (n.choose 2 : ℝ) := by dsimp [τ, X]; ring
    linarith
  set H := copyHypergraph (V := Fin n) L
  have hH_card : H.card = n.descFactorial w := by
    dsimp [H]; rw [card_copyHypergraph, Fintype.card_fin]
  have hH_ne : H ≠ 0 := by
    intro h0
    have hc0 : H.card = 0 := by rw [h0]; rfl
    rw [hH_card] at hc0
    have hpos : 0 < n.descFactorial w := Nat.descFactorial_pos.mpr (by lia)
    lia
  have hH_unif : ∀ e ∈ H, e.card = r := fun e he ↦ card_eq_of_mem_copyHypergraph L he
  have hK_nn : 0 ≤ copyHypergraphCodegreeConst L := by
    linarith [one_le_copyHypergraphCodegreeConst L]
  have hcodeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ s : Finset V₀, s.card = ℓ →
      (coDegree H s : ℝ) ≤
        copyHypergraphCodegreeConst L * τ ^ (ℓ - 1) * (H.card : ℝ) / (Fintype.card V₀ : ℝ) := by
    intro ℓ hℓ1 _ s hs
    rw [hV₀_card]
    have hcd := coDegree_copyHypergraph_le (V := Fin n) hL
      (by rw [Fintype.card_fin]; exact hnw) (by rw [Fintype.card_fin]; exact hn2) hℓ1 s hs
    rw [Fintype.card_fin] at hcd
    have hpow_mono : ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) ≤ τ ^ (ℓ - 1) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hrpow_le_τ (ℓ - 1)
    have hc2_nn : 0 ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
    have hnum : copyHypergraphCodegreeConst L *
        ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) * (H.card : ℝ) ≤
        copyHypergraphCodegreeConst L * τ ^ (ℓ - 1) * (H.card : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_mono hK_nn) (Nat.cast_nonneg _)
    exact hcd.trans (div_le_div_of_nonneg_right hnum hc2_nn)
  let linV₀ : LinearOrder V₀ :=
    LinearOrder.lift' (Fintype.equivFin V₀) (Fintype.equivFin V₀).injective
  have hcodeg_lin : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ s : Finset V₀, s.card = ℓ →
      (@coDegree V₀ linV₀.toDecidableEq H s : ℝ) ≤
        copyHypergraphCodegreeConst L * τ ^ (ℓ - 1) * (H.card : ℝ) / (Fintype.card V₀ : ℝ) := by
    intro ℓ hℓ1 hℓr s hs
    convert hcodeg ℓ hℓ1 hℓr s hs
  obtain ⟨C, hC_edges, hC_cover⟩ :=
    @hcont_all V₀ inferInstance linV₀ H τ hτ_pos hτ_le_one hB_le hH_ne hH_unif hcodeg_lin
  have hC_card_lt : ∀ T : Finset V₀, ((C T).card : ℝ) < (π + ε' / 2) * (n.choose 2 : ℝ) := by
    intro T
    by_contra hge
    push Not at hge
    set G_C := graphOfNonDiag (C T)
    have hedge_GC : (π + ε' / 2) * (n.choose 2 : ℝ) ≤ (G_C.edgeSet.ncard : ℝ) := by
      simpa [G_C] using hge
    have hcopy_lb := hES_n G_C hedge_GC
    have hcopy_ub : (G_C.copyCount L : ℝ) ≤ η * (n : ℝ) ^ w := by
      have h1 : (G_C.copyCount L : ℝ) ≤ (G_C.labelledCopyCount L : ℝ) := by
        exact_mod_cast copyCount_le_labelledCopyCount_poly G_C L
      have h2 : (G_C.labelledCopyCount L : ℝ) = ((inducedSubhypergraph H (C T)).card : ℝ) := by
        have := card_inducedSubhypergraph_copyHypergraph L G_C
        rw [edgeFinsetNonDiag_graphOfNonDiag] at this
        exact_mod_cast this.symm
      have h3 : (H.card : ℝ) ≤ (n : ℝ) ^ w := by
        rw [hH_card]; exact_mod_cast Nat.descFactorial_le_pow n w
      have hC_T : ((inducedSubhypergraph H (C T)).card : ℝ) ≤ η * (H.card : ℝ) := by
        convert hC_edges T
      calc
        (G_C.copyCount L : ℝ) ≤ (G_C.labelledCopyCount L : ℝ) := h1
        _ = ((inducedSubhypergraph H (C T)).card : ℝ) := h2
        _ ≤ η * (H.card : ℝ) := hC_T
        _ ≤ η * (n : ℝ) ^ w := mul_le_mul_of_nonneg_left h3 hη0.le
    have hnw_pos : (0 : ℝ) < (n : ℝ) ^ w := pow_pos hn_pos w
    have hstrict : η * (n : ℝ) ^ w < c₀ * (n : ℝ) ^ w :=
      mul_lt_mul_of_pos_right hη_lt_c₀ hnw_pos
    linarith
  set M := ⌊α * X⌋₊
  set F_T : Finset (Finset V₀) := (Finset.univ : Finset (Finset V₀)).filter fun T ↦ T.card ≤ M
  let Ev : Finset V₀ → Set (_root_.SimpleGraph (Fin n)) := fun T ↦
    {G : _root_.SimpleGraph (Fin n) |
      T ⊆ edgeFinsetNonDiag G ∧
      (π + 5 / 8 * ε') * X ≤ ((edgeFinsetNonDiag G ∩ (C T \ T)).card : ℝ)}
  have hbad_sub :
      ({G : _root_.SimpleGraph (Fin n) |
        ∀ G' : _root_.SimpleGraph (Fin n), G' ≤ G →
          (π + ε) * (pn : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
          δ * (n : ℝ) ^ w * (pn : ℝ) ^ r ≤ (G'.copyCount L : ℝ)})ᶜ ⊆
        ⋃ T ∈ F_T, Ev T := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hG
    obtain ⟨G', hG'G, hedge_G', hcopy_lt⟩ := hG
    set J := edgeFinsetNonDiag G'
    have hJ_card : (π + ε') * X ≤ (J.card : ℝ) := by
      rw [card_edgeFinsetNonDiag]
      have h1 : (π + ε') * X ≤ (π + ε) * X :=
        mul_le_mul_of_nonneg_right (by linarith) hX_pos.le
      have h2 : (π + ε) * X = (π + ε) * (pn : ℝ) * (n.choose 2 : ℝ) := by dsimp [X]; ring
      linarith
    have hJ_edges : ((inducedSubhypergraph H J).card : ℝ) ≤ δ_cont * τ ^ r * (H.card : ℝ) := by
      have hlab_eq : ((inducedSubhypergraph H J).card : ℝ) = (G'.labelledCopyCount L : ℝ) := by
        exact_mod_cast card_inducedSubhypergraph_copyHypergraph L G'
      have hlab_le : (G'.labelledCopyCount L : ℝ) ≤ (w.factorial : ℝ) * (G'.copyCount L : ℝ) := by
        exact_mod_cast labelledCopyCount_le_factorial_mul_copyCount G' L
      have hnw_le_H : (n : ℝ) ^ w ≤ (2 : ℝ) ^ w * (H.card : ℝ) := by
        rw [hH_card]; exact_mod_cast pow_le_two_pow_mul_descFactorial hnw
      calc
        ((inducedSubhypergraph H J).card : ℝ) = (G'.labelledCopyCount L : ℝ) := hlab_eq
        _ ≤ (w.factorial : ℝ) * (G'.copyCount L : ℝ) := hlab_le
        _ ≤ (w.factorial : ℝ) * (δ * (n : ℝ) ^ w * (pn : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hcopy_lt.le hfac_pos.le
        _ ≤ (w.factorial : ℝ) * (δ * ((2 : ℝ) ^ w * (H.card : ℝ)) * (pn : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnw_le_H hδ_pos.le) (pow_nonneg pn.property.1 r))
              hfac_pos.le
        _ = δ_cont * τ ^ r * (H.card : ℝ) := by
            rw [hδ_eq]
            dsimp [τ, w, r]
            rw [mul_pow]
            field_simp [hfac_pos.ne']
    obtain ⟨T, hTJ, hT_card, hloss⟩ := hC_cover J δ_cont hδ_cont_pos.le (by convert hJ_edges)
    rw [hV₀_card] at hT_card hloss
    have hT_αX : (T.card : ℝ) ≤ α * X := by
      have h1 : C_T * τ * (n.choose 2 : ℝ) = (C_T * γ) * X := by dsimp [τ, X]; ring
      exact hT_card.trans (h1 ▸ mul_le_mul_of_nonneg_right hCTγ_le hX_pos.le)
    have hT_mem : T ∈ F_T := by
      simp only [F_T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.le_floor hT_αX
    have hloss_eps : ((J \ C T).card : ℝ) ≤ (ε' / 4) * X := by
      have h1 : C_loss * δ_cont * τ * (n.choose 2 : ℝ) = (C_loss * δ_cont * γ) * X := by
        dsimp [τ, X]; ring
      rw [h1, hCloss_δγ] at hloss
      convert hloss
    have hT_eps : (T.card : ℝ) ≤ (ε' / 8) * X :=
      hT_αX.trans (mul_le_mul_of_nonneg_right hα_le_eps hX_pos.le)
    have hJ_split : J ⊆ (J ∩ (C T \ T)) ∪ (J \ C T) ∪ T := by
      intro e heJ
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases heT : e ∈ T
      · exact Or.inr heT
      · by_cases heC : e ∈ C T
        · exact Or.inl (Or.inl ⟨heJ, heC, heT⟩)
        · exact Or.inl (Or.inr ⟨heJ, heC⟩)
    have hJ_sum : (J.card : ℝ) ≤
        ((J ∩ (C T \ T)).card : ℝ) + ((J \ C T).card : ℝ) + (T.card : ℝ) := by
      have hnat : J.card ≤ (J ∩ (C T \ T)).card + (J \ C T).card + T.card :=
        (Finset.card_le_card hJ_split).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast hnat
    have hinter_le : ((J ∩ (C T \ T)).card : ℝ) ≤
        ((edgeFinsetNonDiag G ∩ (C T \ T)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Finset.inter_subset_inter_right (edgeFinsetNonDiag_mono hG'G))
    refine Set.mem_iUnion₂.mpr ⟨T, hT_mem, ?_, ?_⟩
    · exact hTJ.trans (edgeFinsetNonDiag_mono hG'G)
    · linarith
  have hterm_bern : ∀ T ∈ F_T,
      (_root_.SimpleGraph.binomialRandom (Fin n) pn).real (Ev T) ≤
        (pn : ℝ) ^ T.card * Real.exp (-(c_ch * X)) := by
    intro T _
    set B_set := C T \ T
    have hB_card_le : (B_set.card : ℝ) ≤ (π + ε' / 2) * (n.choose 2 : ℝ) := by
      have h1 : (B_set.card : ℝ) ≤ ((C T).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      exact h1.trans (hC_card_lt T).le
    have hB_le_N : (pn : ℝ) * (B_set.card : ℝ) ≤ X := by
      have h1 : (B_set.card : ℝ) ≤ (n.choose 2 : ℝ) := by
        rw [← hV₀_card]; exact_mod_cast Finset.card_le_univ B_set
      exact mul_le_mul_of_nonneg_left h1 pn.property.1
    set t := (ε' / 8) * X
    have ht_nn : 0 ≤ t := by positivity
    have hthresh : (pn : ℝ) * (B_set.card : ℝ) + t ≤ (π + 5 / 8 * ε') * X := by
      have h1 : (pn : ℝ) * (B_set.card : ℝ) ≤ (π + ε' / 2) * X := by
        have := mul_le_mul_of_nonneg_left hB_card_le pn.property.1
        have heq : (pn : ℝ) * ((π + ε' / 2) * (n.choose 2 : ℝ)) = (π + ε' / 2) * X := by
          dsimp [X]; ring
        linarith
      dsimp [t]; linarith
    have hbern := binomialRandom_real_subset_and_inter_ge_le_exp_bernstein pn T B_set
      Finset.disjoint_sdiff ht_nn hthresh hB_le_N
    refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (pow_nonneg pn.property.1 _))
    have hden_pos : 0 < 2 * X + 2 / 3 * t := by positivity
    have hden_le : 2 * X + 2 / 3 * t ≤ 3 * X := by dsimp [t]; nlinarith
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
    calc
      c_ch * X * (2 * X + 2 / 3 * t) ≤ c_ch * X * (3 * X) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = t ^ 2 := by rw [hc_ch_eq]; dsimp [t]; ring
  have hM_le : (M : ℝ) ≤ α * X := Nat.floor_le (by positivity)
  have hsum_F : ∑ T ∈ F_T, (pn : ℝ) ^ T.card ≤
      ((M : ℝ) + 1) * Real.exp (X * (α * Real.log (Real.exp 1 / α))) := by
    have hsf := sum_pow_card_le_exp_of_card_le (ι := V₀) (p := (pn : ℝ)) (α := α) (M := M)
      pn.property.1 (by rwa [hV₀_card]) hα_pos hα_le_one (by rwa [hV₀_card])
    rw [hV₀_card] at hsf
    exact hsf
  have hM1_le : (M : ℝ) + 1 ≤ X + 1 := by
    have : α * X ≤ X := mul_le_of_le_one_left hX_pos.le hα_le_one
    linarith
  calc
    (_root_.SimpleGraph.binomialRandom (Fin n) pn).real
        ({G : _root_.SimpleGraph (Fin n) |
          ∀ G' : _root_.SimpleGraph (Fin n), G' ≤ G →
            (π + ε) * (pn : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
            δ * (n : ℝ) ^ w * (pn : ℝ) ^ r ≤ (G'.copyCount L : ℝ)})ᶜ
      ≤ (_root_.SimpleGraph.binomialRandom (Fin n) pn).real (⋃ T ∈ F_T, Ev T) :=
        measureReal_mono hbad_sub (measure_ne_top _ _)
    _ ≤ ∑ T ∈ F_T, (_root_.SimpleGraph.binomialRandom (Fin n) pn).real (Ev T) :=
        measureReal_biUnion_finset_le _ F_T Ev
    _ ≤ ∑ T ∈ F_T, (pn : ℝ) ^ T.card * Real.exp (-(c_ch * X)) := Finset.sum_le_sum hterm_bern
    _ = (∑ T ∈ F_T, (pn : ℝ) ^ T.card) * Real.exp (-(c_ch * X)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (((M : ℝ) + 1) * Real.exp (X * (α * Real.log (Real.exp 1 / α)))) *
          Real.exp (-(c_ch * X)) :=
        mul_le_mul_of_nonneg_right hsum_F (Real.exp_pos _).le
    _ = ((M : ℝ) + 1) * Real.exp (X * (α * Real.log (Real.exp 1 / α)) + -(c_ch * X)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ (X + 1) * Real.exp (-((c_ch / 2) * X)) := by
        refine mul_le_mul hM1_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have := mul_le_mul_of_nonneg_left hα_ent hX_pos.le
        linarith
    _ ≤ (4 / (c_ch / 2) ^ 2) * X⁻¹ := mul_exp_neg_le_div hX_ge_1 (by positivity)

/-- **Deterministic-to-random supersaturation transference in `G(n, p)`** (Balogh–Morris–Samotij
2015; Saxton–Thomason 2015): for any finite pattern graph `L` with `L.edgeSet.Nonempty`, density
threshold `π`, surplus `0 < ε`, and deterministic supersaturation constant `0 < c₀` at surplus
`min ε (1 / 4) / 2`, there exists `0 < δ` such that for every sequence `p : ℕ → unitInterval`
above the `2`-density threshold `(p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity) → +∞`, with probability
tending to `1` in `G(Fin n, p n)`, every subgraph `G' ≤ G` with at least
`(π + ε) * (p n : ℝ) * (n.choose 2 : ℝ)` edges contains at least
`δ * (n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard` unlabelled copies of `L`. -/
theorem tendsto_supersaturated_random_of_deterministic {W : Type*} [Fintype W]
    {L : _root_.SimpleGraph W} (hL : L.edgeSet.Nonempty)
    {π ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hES : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G' : _root_.SimpleGraph (Fin n),
        (π + min ε (1 / 4) / 2) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
        c₀ * (n : ℝ) ^ Fintype.card W ≤ (G'.copyCount L : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → unitInterval,
        Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
          Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦ (_root_.SimpleGraph.binomialRandom (Fin n) (p n)).real
            {G : _root_.SimpleGraph (Fin n) |
              ∀ G' : _root_.SimpleGraph (Fin n), G' ≤ G →
                (π + ε) * (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
                δ * (n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
                  (G'.copyCount L : ℝ)})
          Filter.atTop (nhds 1) := by
  set w := Fintype.card W
  set r := L.edgeSet.ncard
  have hr1 : 1 ≤ r := (Set.ncard_pos (s := L.edgeSet)).mpr hL
  set ε' := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left ε (1 / 4)
  have hε'_le_q : ε' ≤ 1 / 4 := min_le_right ε (1 / 4)
  set η := min (c₀ / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_lt_c₀ : η < c₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hK1 : 1 ≤ copyHypergraphCodegreeConst L := one_le_copyHypergraphCodegreeConst L
  obtain ⟨C_T, C_loss, B_cont, hCT_pos, hCloss_pos, _, hcont_all⟩ :=
    exists_containerMap_of_codegree_bound hr1 hK1 hη0 hη1
  set c_ch := ε' ^ 2 / 192
  have hc_ch_pos : 0 < c_ch := by positivity
  set α := min (min (ε' / 8) (1 / 2)) ((c_ch / 6) ^ 2)
  have hα_pos : 0 < α := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hα_le_eps : α ≤ ε' / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hα_le_one : α ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
  have hα_ent : α * Real.log (Real.exp 1 / α) ≤ c_ch / 2 := by
    have hsq : Real.sqrt α ≤ c_ch / 6 := by
      have hle : α ≤ (c_ch / 6) ^ 2 := min_le_right _ _
      calc
        Real.sqrt α ≤ Real.sqrt ((c_ch / 6) ^ 2) := Real.sqrt_le_sqrt hle
        _ = c_ch / 6 := Real.sqrt_sq (by positivity)
    exact (mul_log_exp_div_le_three_mul_sqrt hα_pos hα_le_one).trans (by linarith)
  set γ := min 1 (α / C_T)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (div_pos hα_pos hCT_pos)
  have hγ_le_one : γ ≤ 1 := min_le_left _ _
  have hCTγ_le : C_T * γ ≤ α := by
    have h1 : γ ≤ α / C_T := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left h1 hCT_pos.le).trans_eq (mul_div_cancel₀ α hCT_pos.ne')
  set δ_cont := (ε' / 4) / (C_loss * γ)
  have hδ_cont_pos : 0 < δ_cont := by positivity
  have hCloss_δγ : C_loss * δ_cont * γ = ε' / 4 := by
    dsimp [δ_cont]
    field_simp [hCloss_pos.ne', hγ_pos.ne']
  have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
  set δ := δ_cont * γ ^ r / ((2 : ℝ) ^ w * (w.factorial : ℝ))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  let Good : ∀ n : ℕ, Set (_root_.SimpleGraph (Fin n)) := fun n ↦
    {G : _root_.SimpleGraph (Fin n) |
      ∀ G' : _root_.SimpleGraph (Fin n), G' ≤ G →
        (π + ε) * (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
        δ * (n : ℝ) ^ w * (p n : ℝ) ^ r ≤ (G'.copyCount L : ℝ)}
  have hX_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n.choose 2 : ℝ)) Filter.atTop Filter.atTop := by
    have hscale :
        Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity)))
          Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hp
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscale
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by lia : 1 ≤ n)
    have hm2_ge : (1 / 2 : ℝ) ≤ L.twoDensity :=
      _root_.SimpleGraph.one_half_le_twoDensity_of_edgeSet_nonempty hL
    have hm2_pos : 0 < L.twoDensity := by linarith
    have hexp_le : 1 / L.twoDensity ≤ 2 := by
      rw [div_le_iff₀ hm2_pos]; linarith
    have hrpow_le : (n : ℝ) ^ (1 / L.twoDensity) ≤ (n : ℝ) ^ 2 := by
      calc
        (n : ℝ) ^ (1 / L.twoDensity) ≤ (n : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
        _ = (n : ℝ) ^ 2 := Real.rpow_two (n : ℝ)
    have hsq4 : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := sq_le_four_mul_choose_two hn2
    have hpn_nn : 0 ≤ (p n : ℝ) := (p n).property.1
    nlinarith [mul_le_mul_of_nonneg_left (hrpow_le.trans hsq4) hpn_nn]
  have hcompl_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (_root_.SimpleGraph.binomialRandom (Fin n) (p n)).real
        (Good n)ᶜ) Filter.atTop (nhds 0) := by
    have hupper :
        Filter.Tendsto (fun n : ℕ ↦
            (4 / (c_ch / 2) ^ 2) * ((p n : ℝ) * (n.choose 2 : ℝ))⁻¹)
          Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hX_tendsto).const_mul (4 / (c_ch / 2) ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hES, Filter.eventually_ge_atTop (max (2 * w) 2),
      hp.eventually (Filter.eventually_ge_atTop (1 / γ)),
      hX_tendsto.eventually (Filter.eventually_ge_atTop (max (B_cont / γ) 1))]
      with n hES_n hn_ge hp_ge hX_ge
    exact bad_event_prob_le_at_n hL hε'_pos hε'_le_ε hε'_le_q hη0 hη_lt_c₀
      rfl hc_ch_pos hα_pos hα_le_eps hα_le_one hα_ent hγ_pos hγ_le_one hCTγ_le
      hδ_cont_pos hCloss_δγ rfl hcont_all hES_n
      ((le_max_left _ _).trans hn_ge) ((le_max_right _ _).trans hn_ge)
      hp_ge ((le_max_left _ _).trans hX_ge) ((le_max_right _ _).trans hX_ge)
  have heq : (fun n : ℕ ↦ (_root_.SimpleGraph.binomialRandom (Fin n) (p n)).real (Good n)) =
      fun n : ℕ ↦ 1 - (_root_.SimpleGraph.binomialRandom (Fin n) (p n)).real (Good n)ᶜ := by
    ext n
    rw [probReal_compl_eq_one_sub (Set.toFinite (Good n)).measurableSet]
    ring
  rw [heq]
  simpa using tendsto_const_nhds.sub hcompl_tendsto

end Transference

end PaperLib.SimpleGraph
