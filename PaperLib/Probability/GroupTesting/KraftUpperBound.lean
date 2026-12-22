module

public import PaperLib.Probability.GroupTesting.Hypergraph
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Kraft-Based Adaptive Group Testing Upper Bounds

This module develops monadic composition on adaptive decision trees (`QueryComplexity.DTree`),
a prefix-free binary-splitting group testing tree (`ProbabilityTheory.kraftGroupTestTree`), and
general adaptive zero-error group testing upper bounds for arbitrary hyperedge priors and
independent Bernoulli priors:

1. Monadic decision-tree composition and output mapping: `QueryComplexity.DTree.bind`,
   `QueryComplexity.DTree.mapOutput`, and their evaluation and query-cost laws.
2. Prefix-free binary-splitting pool testing: given any prefix-free binary code `c : V → List Bool`
   on a pool `A : Finset V`, `ProbabilityTheory.kraftGroupTestTree A c` exactly recovers `e ∩ A`
   in at most $1 + 2 \sum_{v \in e \cap A} |c(v)|$ group tests.
3. General adaptive zero-error upper bounds: partitioning vertices by marginal infection
   probabilities, greedily packing low-probability vertices into weight-bounded pools, and
   applying Kraft's inequality yields a deterministic zero-error adaptive tree of expected cost at
   most
   $$2 \sum_{v \in V} \frac{-p_v \ln p_v}{\ln 2} + 4 \mu + 1,$$
   and hence at most $2 H_2(\mathcal{D}) + 4 \mu + 1$ for independent Bernoulli priors.

All proofs use only standard Lean axioms.

## Main declarations

- `QueryComplexity.DTree.bind`, `QueryComplexity.DTree.eval_bind`,
  `QueryComplexity.DTree.cost_bind`
- `QueryComplexity.DTree.mapOutput`, `QueryComplexity.DTree.eval_mapOutput`,
  `QueryComplexity.DTree.cost_mapOutput`
- `ProbabilityTheory.kraftGroupTestTree`, `ProbabilityTheory.hypergraphEval_kraftGroupTestTree`,
  `ProbabilityTheory.hypergraphCost_kraftGroupTestTree_le`
- `ProbabilityTheory.exists_adaptive_zero_error_tree_marginal_bound`
- `ProbabilityTheory.exists_adaptive_zero_error_tree_indep_bound`
- `ProbabilityTheory.exists_fin_three_kraftGroupTestTree_witness`
- `ProbabilityTheory.exists_fin_three_quarter_indep_adaptive_tree`

## References

* Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group Testing with General Correlation
  Using Hypergraphs*, arXiv:2412.17751 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### Monadic composition and output mapping on decision trees -/

namespace QueryComplexity.DTree

section Composition

variable {I A O₁ O₂ : Type*}

/-- Sequential (monadic) composition of adaptive decision trees: run `T`, then continue with
`f o` at each leaf outputting `o`. -/
def bind : DTree I A O₁ → (O₁ → DTree I A O₂) → DTree I A O₂
  | .leaf o, f => f o
  | .node q k, f => .node q fun a ↦ (k a).bind f

/-- Definitional unfolding of `DTree.bind`. -/
lemma bind_def (T : DTree I A O₁) (f : O₁ → DTree I A O₂) :
    T.bind f = match T with
      | .leaf o => f o
      | .node q k => .node q fun a ↦ (k a).bind f := by
  cases T <;> rfl

/-- Evaluating `DTree.bind` on a leaf immediately invokes the continuation. -/
@[simp, grind =] lemma bind_leaf (o : O₁) (f : O₁ → DTree I A O₂) :
    (DTree.leaf o : DTree I A O₁).bind f = f o := by rfl

/-- Evaluating `DTree.bind` on an internal node pushes the continuation into every child. -/
@[simp, grind =] lemma bind_node (q : I) (k : A → DTree I A O₁) (f : O₁ → DTree I A O₂) :
    (DTree.node q k).bind f = .node q fun a ↦ (k a).bind f := by rfl

/-- Evaluation law for `DTree.bind`. -/
@[simp] lemma eval_bind (T : DTree I A O₁) (f : O₁ → DTree I A O₂) (y : I → A) :
    (T.bind f).eval y = (f (T.eval y)).eval y := by
  induction T with
  | leaf o => simp
  | node q k ih => simp [ih]

/-- Query-cost additivity law for `DTree.bind`. -/
@[simp] lemma cost_bind (T : DTree I A O₁) (f : O₁ → DTree I A O₂) (y : I → A) :
    (T.bind f).cost y = T.cost y + (f (T.eval y)).cost y := by
  induction T with
  | leaf o => simp
  | node q k ih => simp [ih, Nat.add_assoc]

/-- Post-composition of every leaf output of a decision tree by a function `g : O₁ → O₂`. -/
def mapOutput (g : O₁ → O₂) : DTree I A O₁ → DTree I A O₂
  | .leaf o => .leaf (g o)
  | .node q k => .node q fun a ↦ (k a).mapOutput g

/-- Definitional unfolding of `DTree.mapOutput`. -/
lemma mapOutput_def (g : O₁ → O₂) (T : DTree I A O₁) :
    T.mapOutput g = match T with
      | .leaf o => .leaf (g o)
      | .node q k => .node q fun a ↦ (k a).mapOutput g := by
  cases T <;> rfl

/-- Mapping leaf outputs over a leaf applies `g` directly. -/
@[simp, grind =] lemma mapOutput_leaf (g : O₁ → O₂) (o : O₁) :
    (DTree.leaf o : DTree I A O₁).mapOutput g = .leaf (g o) := by rfl

/-- Mapping leaf outputs over an internal node pushes `g` into every child. -/
@[simp, grind =] lemma mapOutput_node (g : O₁ → O₂) (q : I) (k : A → DTree I A O₁) :
    (DTree.node q k).mapOutput g = .node q fun a ↦ (k a).mapOutput g := by rfl

/-- Evaluation law for `DTree.mapOutput`. -/
@[simp] lemma eval_mapOutput (g : O₁ → O₂) (T : DTree I A O₁) (y : I → A) :
    (T.mapOutput g).eval y = g (T.eval y) := by
  induction T with
  | leaf o => simp
  | node q k ih => simp [ih]

/-- Query-cost invariance law for `DTree.mapOutput`. -/
@[simp] lemma cost_mapOutput (g : O₁ → O₂) (T : DTree I A O₁) (y : I → A) :
    (T.mapOutput g).cost y = T.cost y := by
  induction T with
  | leaf o => simp
  | node q k ih => simp [ih]

end Composition

end QueryComplexity.DTree

/-! ### Prefix-free binary-splitting pool tree and adaptive upper bounds -/

namespace ProbabilityTheory

section KraftPool

variable {V : Type*} [DecidableEq V]

/-- Recursive binary-splitting pool tree using fuel `fuel` to recurse along the bits of a
prefix-free code `c` on a pool `S` already known to contain at least one infected vertex. -/
@[expose] def kraftPoolTree :
    ℕ → Finset V → (V → List Bool) → QueryComplexity.DTree (Finset V) Bool (Finset V)
  | 0, S, _ => .leaf S
  | fuel + 1, S, c =>
      if S.card ≤ 1 then
        .leaf S
      else
        let S₀ := S.filter (fun v ↦ (c v).head? = some false)
        let S₁ := S.filter (fun v ↦ (c v).head? = some true)
        let tailCode := fun v ↦ (c v).tail
        .node S₀ fun b₀ ↦
          if b₀ then
            .node S₁ fun b₁ ↦
              if b₁ then
                (kraftPoolTree fuel S₀ tailCode).bind fun r₀ ↦
                  (kraftPoolTree fuel S₁ tailCode).mapOutput fun r₁ ↦ r₀ ∪ r₁
              else
                kraftPoolTree fuel S₀ tailCode
          else
            kraftPoolTree fuel S₁ tailCode

/-- Base unfolding of `kraftPoolTree` at fuel `0`. -/
@[simp] lemma kraftPoolTree_zero (S : Finset V) (c : V → List Bool) :
    kraftPoolTree 0 S c = .leaf S := by rfl

/-- Recursive unfolding of `kraftPoolTree` at fuel `fuel + 1`. -/
lemma kraftPoolTree_succ (fuel : ℕ) (S : Finset V) (c : V → List Bool) :
    kraftPoolTree (fuel + 1) S c =
      if S.card ≤ 1 then .leaf S
      else
        let S₀ := S.filter (fun v ↦ (c v).head? = some false)
        let S₁ := S.filter (fun v ↦ (c v).head? = some true)
        let tailCode := fun v ↦ (c v).tail
        .node S₀ fun b₀ ↦
          if b₀ then
            .node S₁ fun b₁ ↦
              if b₁ then
                (kraftPoolTree fuel S₀ tailCode).bind fun r₀ ↦
                  (kraftPoolTree fuel S₁ tailCode).mapOutput fun r₁ ↦ r₀ ∪ r₁
              else kraftPoolTree fuel S₀ tailCode
          else kraftPoolTree fuel S₁ tailCode := by rfl

/-- Adaptive group testing tree for pool `A` guided by a prefix-free binary code
`c : V → List Bool`. It first tests `A` as a whole; if positive, it recursively splits the pool
according to the leading bits of `c`. -/
@[expose] def kraftGroupTestTree (A : Finset V) (c : V → List Bool) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) :=
  .node A fun b ↦
    if b then kraftPoolTree (A.sup fun v ↦ (c v).length) A c else .leaf ∅

/-- Definitional unfolding of `kraftGroupTestTree`. -/
lemma kraftGroupTestTree_def (A : Finset V) (c : V → List Bool) :
    kraftGroupTestTree A c =
      .node A fun b ↦
        if b then kraftPoolTree (A.sup fun v ↦ (c v).length) A c else .leaf ∅ := by rfl

private lemma hypergraphEval_bind {O : Type*}
    (T : QueryComplexity.DTree (Finset V) Bool O)
    (f : O → QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    hypergraphEval (T.bind f) e =
      hypergraphEval (f (T.eval (groupOracle (edgeIndicator e)))) e := by
  simp only [hypergraphEval_def, QueryComplexity.DTree.eval_bind]

private lemma hypergraphCost_bind {O : Type*}
    (T : QueryComplexity.DTree (Finset V) Bool O)
    (f : O → QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    hypergraphCost (T.bind f) e =
      T.cost (groupOracle (edgeIndicator e)) +
        hypergraphCost (f (T.eval (groupOracle (edgeIndicator e)))) e := by
  simp only [hypergraphCost_def, QueryComplexity.DTree.cost_bind]

private lemma hypergraphEval_mapOutput (g : Finset V → Finset V)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    hypergraphEval (T.mapOutput g) e = g (hypergraphEval T e) := by
  simp only [hypergraphEval_def, QueryComplexity.DTree.eval_mapOutput]

private lemma hypergraphCost_mapOutput (g : Finset V → Finset V)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    hypergraphCost (T.mapOutput g) e = hypergraphCost T e := by
  simp only [hypergraphCost_def, QueryComplexity.DTree.cost_mapOutput]

private lemma inter_eq_self_of_card_le_one {S e : Finset V}
    (hcard : S.card ≤ 1) (hne : (e ∩ S).Nonempty) : e ∩ S = S := by
  obtain ⟨x, hx⟩ := hne
  have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
  have hxe : x ∈ e := (Finset.mem_inter.mp hx).1
  refine Finset.Subset.antisymm Finset.inter_subset_right fun y hy ↦ ?_
  have hyx : y = x := Finset.card_le_one.mp hcard y hy x hxS
  exact Finset.mem_inter.mpr ⟨hyx ▸ hxe, hy⟩

private lemma kraftPoolTree_eval_and_cost :
    ∀ (fuel : ℕ) (S : Finset V) (c : V → List Bool) (e : Finset V),
      (∀ u ∈ S, ∀ v ∈ S, c u <+: c v → u = v) →
      (∀ v ∈ S, (c v).length ≤ fuel) →
      (e ∩ S).Nonempty →
      hypergraphEval (kraftPoolTree fuel S c) e = e ∩ S ∧
        hypergraphCost (kraftPoolTree fuel S c) e ≤ 2 * ∑ v ∈ e ∩ S, (c v).length
  | 0, S, c, e, hc, hlen, hne => by
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
        have hu0 : c u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen u hu))
        have hv0 : c v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen v hv))
        exact hc u hu v hv (by simp [hu0, hv0])
      refine ⟨?_, ?_⟩
      · simp only [kraftPoolTree, hypergraphEval_leaf]
        exact (inter_eq_self_of_card_le_one hcard hne).symm
      · simp only [kraftPoolTree, hypergraphCost_leaf, Nat.zero_le]
  | fuel + 1, S, c, e, hc, hlen, hne => by
      dsimp only [kraftPoolTree]
      by_cases hcard : S.card ≤ 1
      · simp only [hcard, ↓reduceIte, hypergraphEval_leaf, hypergraphCost_leaf, Nat.zero_le,
          and_true]
        exact (inter_eq_self_of_card_le_one hcard hne).symm
      · simp only [hcard, ↓reduceIte]
        have hS2 : 1 < S.card := by omega
        have hne_nil : ∀ v ∈ S, c v ≠ [] := by
          intro v hv hnil
          obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne hS2 v
          exact huv (hc v hv u hu (by simp [hnil])).symm
        set S₀ : Finset V := S.filter (fun v ↦ (c v).head? = some false)
        set S₁ : Finset V := S.filter (fun v ↦ (c v).head? = some true)
        set tailCode : V → List Bool := fun v ↦ (c v).tail
        have hS₀_sub : S₀ ⊆ S := Finset.filter_subset _ S
        have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ S
        have hdisj : Disjoint S₀ S₁ := by
          rw [Finset.disjoint_left]
          intro v hv0 hv1
          have h0 : (c v).head? = some false := (Finset.mem_filter.mp hv0).2
          have h1 : (c v).head? = some true := (Finset.mem_filter.mp hv1).2
          rw [h0] at h1
          exact Bool.noConfusion (Option.some.inj h1)
        have hunion : S₀ ∪ S₁ = S := by
          ext v
          simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]
          constructor
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          · intro hv
            obtain ⟨b, t, hcv⟩ := List.exists_cons_of_ne_nil (hne_nil v hv)
            cases b
            · exact Or.inl ⟨hv, by simp [hcv]⟩
            · exact Or.inr ⟨hv, by simp [hcv]⟩
        have hlen_succ : ∀ v ∈ S, (c v).length = (tailCode v).length + 1 := by
          intro v hv
          obtain ⟨b, t, hcv⟩ := List.exists_cons_of_ne_nil (hne_nil v hv)
          simp [tailCode, hcv]
        have htail_len : ∀ v ∈ S, (tailCode v).length ≤ fuel := by
          intro v hv
          have h1 := hlen v hv
          have h2 := hlen_succ v hv
          omega
        have hc_tail : ∀ (b : Bool) (T : Finset V), T ⊆ S →
            (∀ v ∈ T, (c v).head? = some b) →
            ∀ u ∈ T, ∀ v ∈ T, tailCode u <+: tailCode v → u = v := by
          intro b T hTS hhead u hu v hv hpref
          obtain ⟨bu, tu, hcu⟩ := List.exists_cons_of_ne_nil (hne_nil u (hTS hu))
          obtain ⟨bv, tv, hcv⟩ := List.exists_cons_of_ne_nil (hne_nil v (hTS hv))
          have hbu : bu = b := Option.some.inj (by simpa [hcu] using hhead u hu)
          have hbv : bv = b := Option.some.inj (by simpa [hcv] using hhead v hv)
          subst hbu hbv
          have hpref' : tu <+: tv := by simpa [tailCode, hcu, hcv] using hpref
          refine hc u (hTS hu) v (hTS hv) ?_
          rw [hcu, hcv]
          exact List.cons_prefix_cons.mpr ⟨rfl, hpref'⟩
        have hc₀ : ∀ u ∈ S₀, ∀ v ∈ S₀, tailCode u <+: tailCode v → u = v :=
          hc_tail false S₀ hS₀_sub fun v hv ↦ (Finset.mem_filter.mp hv).2
        have hc₁ : ∀ u ∈ S₁, ∀ v ∈ S₁, tailCode u <+: tailCode v → u = v :=
          hc_tail true S₁ hS₁_sub fun v hv ↦ (Finset.mem_filter.mp hv).2
        have hinter_union : e ∩ S = (e ∩ S₀) ∪ (e ∩ S₁) := by
          rw [← Finset.inter_union_distrib_left, hunion]
        have hinter_disj : Disjoint (e ∩ S₀) (e ∩ S₁) :=
          hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hsum_succ : ∀ A : Finset V, A ⊆ S →
            ∑ v ∈ A, (c v).length = (∑ v ∈ A, (tailCode v).length) + A.card := by
          intro A hAS
          calc
            ∑ v ∈ A, (c v).length = ∑ v ∈ A, ((tailCode v).length + 1) :=
              Finset.sum_congr rfl fun v hv ↦ hlen_succ v (hAS hv)
            _ = (∑ v ∈ A, (tailCode v).length) + A.card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        simp only [hypergraphEval_node, hypergraphCost_node]
        cases hb₀ : groupOracle (edgeIndicator e) S₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdisj0 : Disjoint e S₀ := (groupOracle_edgeIndicator_eq_false_iff e S₀).mp hb₀
          have he0 : e ∩ S₀ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj0
          have he_eq : e ∩ S = e ∩ S₁ := by rw [hinter_union, he0, Finset.empty_union]
          have hne₁ : (e ∩ S₁).Nonempty := he_eq ▸ hne
          obtain ⟨heval₁, hcost₁⟩ := kraftPoolTree_eval_and_cost fuel S₁ tailCode e hc₁
            (fun v hv ↦ htail_len v (hS₁_sub hv)) hne₁
          refine ⟨heval₁.trans he_eq.symm, ?_⟩
          have hsum := hsum_succ (e ∩ S₁) (Finset.inter_subset_right.trans hS₁_sub)
          have hpos : 1 ≤ (e ∩ S₁).card := Finset.card_pos.mpr hne₁
          rw [he_eq]
          omega
        · simp only [↓reduceIte, hypergraphEval_node, hypergraphCost_node]
          have hne₀ : (e ∩ S₀).Nonempty := (groupOracle_edgeIndicator_eq_true_iff e S₀).mp hb₀
          obtain ⟨heval₀, hcost₀⟩ := kraftPoolTree_eval_and_cost fuel S₀ tailCode e hc₀
            (fun v hv ↦ htail_len v (hS₀_sub hv)) hne₀
          cases hb₁ : groupOracle (edgeIndicator e) S₁
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hdisj1 : Disjoint e S₁ := (groupOracle_edgeIndicator_eq_false_iff e S₁).mp hb₁
            have he1 : e ∩ S₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj1
            have he_eq : e ∩ S = e ∩ S₀ := by rw [hinter_union, he1, Finset.union_empty]
            refine ⟨heval₀.trans he_eq.symm, ?_⟩
            have hsum := hsum_succ (e ∩ S₀) (Finset.inter_subset_right.trans hS₀_sub)
            have hpos : 1 ≤ (e ∩ S₀).card := Finset.card_pos.mpr hne₀
            rw [he_eq]
            omega
          · simp only [↓reduceIte]
            have hne₁ : (e ∩ S₁).Nonempty := (groupOracle_edgeIndicator_eq_true_iff e S₁).mp hb₁
            obtain ⟨heval₁, hcost₁⟩ := kraftPoolTree_eval_and_cost fuel S₁ tailCode e hc₁
              (fun v hv ↦ htail_len v (hS₁_sub hv)) hne₁
            refine ⟨?_, ?_⟩
            · rw [hypergraphEval_bind, hypergraphEval_mapOutput, ← hypergraphEval_def,
                heval₀, heval₁, ← hinter_union]
            · rw [hypergraphCost_bind, hypergraphCost_mapOutput, ← hypergraphCost_def]
              have hsum_split : ∑ v ∈ e ∩ S, (tailCode v).length =
                  (∑ v ∈ e ∩ S₀, (tailCode v).length) + ∑ v ∈ e ∩ S₁, (tailCode v).length := by
                rw [hinter_union, Finset.sum_union hinter_disj]
              have hsum := hsum_succ (e ∩ S) Finset.inter_subset_right
              have hpos : 1 ≤ (e ∩ S).card := Finset.card_pos.mpr hne
              omega

/-- Exact recovery theorem for `kraftGroupTestTree`: when `c` is prefix-free on `A`,
`kraftGroupTestTree A c` recovers `e ∩ A` for every hyperedge `e`. -/
theorem hypergraphEval_kraftGroupTestTree (A : Finset V) (c : V → List Bool)
    (hc : ∀ u ∈ A, ∀ v ∈ A, c u <+: c v → u = v) (e : Finset V) :
    hypergraphEval (kraftGroupTestTree A c) e = e ∩ A := by
  rw [kraftGroupTestTree_def, hypergraphEval_node]
  cases hb : groupOracle (edgeIndicator e) A
  · simp only [Bool.false_eq_true, ↓reduceIte, hypergraphEval_leaf]
    exact (Finset.disjoint_iff_inter_eq_empty.mp
      ((groupOracle_edgeIndicator_eq_false_iff e A).mp hb)).symm
  · simp only [↓reduceIte]
    have hne : (e ∩ A).Nonempty := (groupOracle_edgeIndicator_eq_true_iff e A).mp hb
    have hlen : ∀ v ∈ A, (c v).length ≤ A.sup fun v ↦ (c v).length :=
      fun v hv ↦ Finset.le_sup (f := fun v ↦ (c v).length) hv
    exact (kraftPoolTree_eval_and_cost _ A c e hc hlen hne).1

/-- Query-cost upper bound for `kraftGroupTestTree`: when `c` is prefix-free on `A`,
`kraftGroupTestTree A c` performs at most $1 + 2 \sum_{v \in e \cap A} |c(v)|$ group tests
on hyperedge `e`. -/
theorem hypergraphCost_kraftGroupTestTree_le (A : Finset V) (c : V → List Bool)
    (hc : ∀ u ∈ A, ∀ v ∈ A, c u <+: c v → u = v) (e : Finset V) :
    hypergraphCost (kraftGroupTestTree A c) e ≤ 1 + 2 * ∑ v ∈ e ∩ A, (c v).length := by
  rw [kraftGroupTestTree_def, hypergraphCost_node]
  cases hb : groupOracle (edgeIndicator e) A
  · simp only [Bool.false_eq_true, ↓reduceIte, hypergraphCost_leaf]
    omega
  · simp only [↓reduceIte]
    have hne : (e ∩ A).Nonempty := (groupOracle_edgeIndicator_eq_true_iff e A).mp hb
    have hlen : ∀ v ∈ A, (c v).length ≤ A.sup fun v ↦ (c v).length :=
      fun v hv ↦ Finset.le_sup (f := fun v ↦ (c v).length) hv
    have hcost := (kraftPoolTree_eval_and_cost _ A c e hc hlen hne).2
    omega

end KraftPool

/-! ### General adaptive upper bounds via greedy pool packing and Kraft coding -/

section AdaptiveUpperBounds

variable {V : Type*} [DecidableEq V]

private lemma mem_foldr_union_iff (Gs : List (Finset V)) (v : V) :
    v ∈ Gs.foldr (· ∪ ·) ∅ ↔ ∃ G ∈ Gs, v ∈ G := by
  induction Gs with
  | nil => simp
  | cons G rest ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hv | ⟨G', hG', hv⟩)
        · exact ⟨G, Or.inl rfl, hv⟩
        · exact ⟨G', Or.inr hG', hv⟩
      · rintro ⟨G', rfl | hG', hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨G', hG', hv⟩

private lemma disjoint_foldr_union {G : Finset V} {Gs : List (Finset V)}
    (h : ∀ G' ∈ Gs, Disjoint G G') : Disjoint G (Gs.foldr (· ∪ ·) ∅) := by
  rw [Finset.disjoint_left]
  intro v hvG hvU
  obtain ⟨G', hG', hvG'⟩ := (mem_foldr_union_iff Gs v).mp hvU
  exact Finset.disjoint_left.mp (h G' hG') hvG hvG'

private lemma sum_foldr_union (f : V → ℝ) :
    ∀ (Gs : List (Finset V)), Gs.Pairwise Disjoint →
      ∑ v ∈ Gs.foldr (· ∪ ·) ∅, f v = (Gs.map fun G ↦ ∑ v ∈ G, f v).sum
  | [], _ => by simp
  | G :: rest, hdisj => by
      rw [List.pairwise_cons] at hdisj
      rw [List.foldr_cons, List.map_cons, List.sum_cons,
        Finset.sum_union (disjoint_foldr_union hdisj.1), sum_foldr_union f rest hdisj.2]

/-- Greedy bin-packing partition of a finite set `S` of vertices with weights in `(0, 1/2)`
into pairwise disjoint nonempty pools of total weight at most `1`, with every pool except
possibly the first having weight strictly greater than `1/2`. -/
private lemma exists_greedy_pool_partition (w : V → ℝ) (S : Finset V)
    (hw : ∀ v ∈ S, 0 < w v ∧ w v < 1 / 2) :
    ∃ Gs : List (Finset V),
      Gs.foldr (· ∪ ·) ∅ = S ∧
      Gs.Pairwise Disjoint ∧
      (∀ G ∈ Gs, G.Nonempty ∧ ∑ v ∈ G, w v ≤ 1) ∧
      (∀ G ∈ Gs.tail, 1 / 2 < ∑ v ∈ G, w v) := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp⟩
  | @insert a s ha ih =>
      have hwa : 0 < w a ∧ w a < 1 / 2 := hw a (Finset.mem_insert_self a s)
      have hws : ∀ v ∈ s, 0 < w v ∧ w v < 1 / 2 :=
        fun v hv ↦ hw v (Finset.mem_insert_of_mem hv)
      obtain ⟨Gs, hcover, hdisj, hpools, htail⟩ := ih hws
      cases Gs with
      | nil =>
          have hs_empty : s = ∅ := by simpa using hcover.symm
          refine ⟨[{a}], ?_, ?_, ?_, ?_⟩
          · simp [hs_empty]
          · simp
          · intro G hG
            simp only [List.mem_singleton] at hG
            subst hG
            exact ⟨Finset.singleton_nonempty a, by simp; linarith⟩
          · simp
      | cons cur rest =>
          rw [List.pairwise_cons] at hdisj
          have ha_not_mem : ∀ G ∈ cur :: rest, a ∉ G := by
            intro G hG haG
            have : a ∈ (cur :: rest).foldr (· ∪ ·) ∅ :=
              (mem_foldr_union_iff (cur :: rest) a).mpr ⟨G, hG, haG⟩
            rw [hcover] at this
            exact ha this
          have ha_not_cur : a ∉ cur := ha_not_mem cur (List.mem_cons_self ..)
          by_cases hcur : ∑ v ∈ cur, w v ≤ 1 / 2
          · refine ⟨insert a cur :: rest, ?_, ?_, ?_, ?_⟩
            · rw [List.foldr_cons, Finset.insert_union]
              rw [← hcover, List.foldr_cons]
            · rw [List.pairwise_cons]
              refine ⟨fun G hG ↦ ?_, hdisj.2⟩
              rw [Finset.disjoint_insert_left]
              exact ⟨ha_not_mem G (List.mem_cons_of_mem _ hG), hdisj.1 G hG⟩
            · intro G hG
              simp only [List.mem_cons] at hG
              rcases hG with rfl | hG
              · refine ⟨Finset.insert_nonempty a cur, ?_⟩
                rw [Finset.sum_insert ha_not_cur]
                linarith
              · exact hpools G (List.mem_cons_of_mem _ hG)
            · simpa using htail
          · refine ⟨{a} :: cur :: rest, ?_, ?_, ?_, ?_⟩
            · rw [List.foldr_cons, hcover, Finset.singleton_union]
            · rw [List.pairwise_cons]
              refine ⟨fun G hG ↦ ?_, List.pairwise_cons.mpr hdisj⟩
              rw [Finset.disjoint_singleton_left]
              exact ha_not_mem G hG
            · intro G hG
              simp only [List.mem_cons] at hG
              rcases hG with rfl | hG
              · exact ⟨Finset.singleton_nonempty a, by simp; linarith⟩
              · exact hpools G (List.mem_cons.mpr hG)
            · intro G hG
              simp only [List.tail_cons, List.mem_cons] at hG
              rcases hG with rfl | hG
              · linarith
              · exact htail G hG

/-- Pool-count bound for a greedy partition: `(Gs.length : ℝ) ≤ 2 * ∑ v ∈ S, w v + 1`. -/
private lemma greedy_partition_length_le (w : V → ℝ) (S : Finset V) (Gs : List (Finset V))
    (hw_nn : ∀ v ∈ S, 0 ≤ w v)
    (hcover : Gs.foldr (· ∪ ·) ∅ = S)
    (hdisj : Gs.Pairwise Disjoint)
    (htail : ∀ G ∈ Gs.tail, 1 / 2 < ∑ v ∈ G, w v) :
    (Gs.length : ℝ) ≤ 2 * (∑ v ∈ S, w v) + 1 := by
  have hsum_nn : 0 ≤ ∑ v ∈ S, w v := Finset.sum_nonneg hw_nn
  cases Gs with
  | nil => simp; linarith
  | cons cur rest =>
      have hsum_eq : ∑ v ∈ S, w v =
          (∑ v ∈ cur, w v) + (rest.map fun G ↦ ∑ v ∈ G, w v).sum := by
        rw [← hcover, sum_foldr_union w (cur :: rest) hdisj, List.map_cons, List.sum_cons]
      have hcur_nn : 0 ≤ ∑ v ∈ cur, w v := by
        refine Finset.sum_nonneg fun v hv ↦ hw_nn v ?_
        rw [← hcover]
        exact (mem_foldr_union_iff (cur :: rest) v).mpr ⟨cur, List.mem_cons_self .., hv⟩
      have hrest_ge : (rest.length : ℝ) * (1 / 2) ≤ (rest.map fun G ↦ ∑ v ∈ G, w v).sum := by
        have haux : ∀ (l : List (Finset V)), (∀ G ∈ l, 1 / 2 ≤ ∑ v ∈ G, w v) →
            (l.length : ℝ) * (1 / 2) ≤ (l.map fun G ↦ ∑ v ∈ G, w v).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons g gs ih =>
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
              have hg := hl g (List.mem_cons_self ..)
              have hgs := ih fun G hG ↦ hl G (List.mem_cons_of_mem _ hG)
              linarith
        exact haux rest fun G hG ↦ (htail G hG).le
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- On a single nonempty pool `G` with positive weights summing to at most `1`, Kraft coding
provides an adaptive tree recovering `e ∩ G` at cost at most
$1 + 2 \sum_{v \in e \cap G} (-\ln(p_v)/\ln 2 + 1)$. -/
private lemma exists_pool_kraft_tree (p : V → ℝ) (G : Finset V)
    (hG_ne : G.Nonempty) (hG_pos : ∀ v ∈ G, 0 < p v) (hG_sum : ∑ v ∈ G, p v ≤ 1) :
    ∃ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      (∀ e : Finset V, hypergraphEval T e = e ∩ G) ∧
      (∀ e : Finset V, (hypergraphCost T e : ℝ) ≤
        1 + 2 * ∑ v ∈ e ∩ G, (-Real.log (p v) / Real.log 2 + 1)) := by
  let W : ℝ := ∑ v ∈ G, p v
  have hW_pos : 0 < W := Finset.sum_pos hG_pos hG_ne
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let ℓ : G → ℕ := fun v ↦ ⌈-Real.log (p v.val / W) / Real.log 2⌉₊
  have hKraft : ∑ v : G, (1 / (Fintype.card Bool : ℝ)) ^ ℓ v ≤ 1 := by
    have hsum_ratio : ∑ v : G, p v.val / W = 1 := by
      rw [← Finset.sum_div, Finset.sum_coe_sort G p]
      exact div_self hW_pos.ne'
    refine (Finset.sum_le_sum fun v _ ↦ ?_).trans_eq hsum_ratio
    have hratio_pos : 0 < p v.val / W := div_pos (hG_pos v.val v.property) hW_pos
    have hmul : -Real.log (p v.val / W) ≤ (ℓ v : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
    have hexp := Real.exp_le_exp.mpr
      (show -(ℓ v : ℝ) * Real.log 2 ≤ Real.log (p v.val / W) by linarith)
    rw [Real.exp_log hratio_pos] at hexp
    have hexp_lhs : Real.exp (-(ℓ v : ℝ) * Real.log 2) =
        (1 / (Fintype.card Bool : ℝ)) ^ ℓ v := by
      have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
      rw [hcard, ← Real.exp_log (pow_pos (one_div_pos.mpr (by norm_num : (0 : ℝ) < 2)) (ℓ v)),
        Real.log_pow, one_div, Real.log_inv]
      congr 1; ring
    rwa [hexp_lhs] at hexp
  obtain ⟨c₀, hc₀, hlen₀⟩ := InformationTheory.exists_isPrefixFreeCode_of_sum_le_one ℓ hKraft
  let c : V → List Bool := fun v ↦ if hv : v ∈ G then c₀ ⟨v, hv⟩ else []
  have hc : ∀ u ∈ G, ∀ v ∈ G, c u <+: c v → u = v := by
    intro u hu v hv hpref
    have hpref₀ : c₀ ⟨u, hu⟩ <+: c₀ ⟨v, hv⟩ := by simpa [c, hu, hv] using hpref
    have heq := (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc₀)
      ⟨u, hu⟩ ⟨v, hv⟩ hpref₀
    exact congrArg Subtype.val heq
  refine ⟨kraftGroupTestTree G c, fun e ↦ hypergraphEval_kraftGroupTestTree G c hc e, fun e ↦ ?_⟩
  have hcost_nat := hypergraphCost_kraftGroupTestTree_le G c hc e
  have hcost_real : (hypergraphCost (kraftGroupTestTree G c) e : ℝ) ≤
      1 + 2 * ∑ v ∈ e ∩ G, ((c v).length : ℝ) := by
    exact_mod_cast hcost_nat
  refine hcost_real.trans ?_
  have hterm : ∀ v ∈ e ∩ G, ((c v).length : ℝ) ≤ -Real.log (p v) / Real.log 2 + 1 := by
    intro v hv
    have hvG : v ∈ G := (Finset.mem_inter.mp hv).2
    have hlen_eq : (c v).length = ℓ ⟨v, hvG⟩ := by
      simp only [c, hvG, ↓reduceDIte]
      exact hlen₀ ⟨v, hvG⟩
    rw [hlen_eq]
    have hpv_pos : 0 < p v := hG_pos v hvG
    have hpv_le_W : p v ≤ W := Finset.single_le_sum (fun x hx ↦ (hG_pos x hx).le) hvG
    have hratio_pos : 0 < p v / W := div_pos hpv_pos hW_pos
    have hratio_le : p v / W ≤ 1 := (div_le_one hW_pos).mpr hpv_le_W
    have harg_nn : 0 ≤ -Real.log (p v / W) / Real.log 2 :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hratio_pos.le hratio_le)) hlog2_pos.le
    have hceil : (ℓ ⟨v, hvG⟩ : ℝ) ≤ -Real.log (p v / W) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one harg_nn).le
    have hlogW_le : Real.log W ≤ 0 := Real.log_nonpos hW_pos.le hG_sum
    have hdiv_le : Real.log W / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlogW_le hlog2_pos.le
    have hlog_split : -Real.log (p v / W) / Real.log 2 =
        -Real.log (p v) / Real.log 2 + Real.log W / Real.log 2 := by
      rw [Real.log_div hpv_pos.ne' hW_pos.ne']
      ring
    linarith
  have hsum_le : ∑ v ∈ e ∩ G, ((c v).length : ℝ) ≤
      ∑ v ∈ e ∩ G, (-Real.log (p v) / Real.log 2 + 1) :=
    Finset.sum_le_sum hterm
  linarith

/-- Sequential composition of Kraft pool trees across a list of pairwise disjoint pools `Gs`. -/
private lemma exists_list_pools_tree (p : V → ℝ) :
    ∀ (Gs : List (Finset V)),
      Gs.Pairwise Disjoint →
      (∀ G ∈ Gs, G.Nonempty ∧ (∀ v ∈ G, 0 < p v) ∧ ∑ v ∈ G, p v ≤ 1) →
      ∃ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
        (∀ e : Finset V, hypergraphEval T e = e ∩ Gs.foldr (· ∪ ·) ∅) ∧
        (∀ e : Finset V, (hypergraphCost T e : ℝ) ≤
          (Gs.length : ℝ) +
            2 * ∑ v ∈ e ∩ Gs.foldr (· ∪ ·) ∅, (-Real.log (p v) / Real.log 2 + 1))
  | [], _, _ => by
      refine ⟨.leaf ∅, fun e ↦ by simp, fun e ↦ by simp⟩
  | G :: rest, hdisj, hGs => by
      rw [List.pairwise_cons] at hdisj
      have hG := hGs G (List.mem_cons_self ..)
      obtain ⟨T₁, heval₁, hcost₁⟩ := exists_pool_kraft_tree p G hG.1 hG.2.1 hG.2.2
      obtain ⟨T₂, heval₂, hcost₂⟩ :=
        exists_list_pools_tree p rest hdisj.2 fun G' hG' ↦ hGs G' (List.mem_cons_of_mem _ hG')
      let T : QueryComplexity.DTree (Finset V) Bool (Finset V) :=
        T₁.bind fun r₁ ↦ T₂.mapOutput fun r₂ ↦ r₁ ∪ r₂
      refine ⟨T, fun e ↦ ?_, fun e ↦ ?_⟩
      · simp only [T, hypergraphEval_bind, hypergraphEval_mapOutput, ← hypergraphEval_def,
          heval₁ e, heval₂ e, List.foldr_cons, Finset.inter_union_distrib_left]
      · simp only [T, hypergraphCost_bind, hypergraphCost_mapOutput, ← hypergraphCost_def,
          Nat.cast_add, List.length_cons, Nat.cast_one]
        have hdisj_inter : Disjoint (e ∩ G) (e ∩ rest.foldr (· ∪ ·) ∅) :=
          (disjoint_foldr_union hdisj.1).mono Finset.inter_subset_right Finset.inter_subset_right
        have hsum_union :
            ∑ v ∈ e ∩ (G ∪ rest.foldr (· ∪ ·) ∅), (-Real.log (p v) / Real.log 2 + 1) =
              (∑ v ∈ e ∩ G, (-Real.log (p v) / Real.log 2 + 1)) +
              ∑ v ∈ e ∩ rest.foldr (· ∪ ·) ∅, (-Real.log (p v) / Real.log 2 + 1) := by
          rw [Finset.inter_union_distrib_left, Finset.sum_union hdisj_inter]
        rw [List.foldr_cons, hsum_union]
        linarith [hcost₁ e, hcost₂ e]

/-- Individual vertex testing tree for a subset `H : Finset V`, recovering `e ∩ H` in exactly
`H.card` queries. -/
private lemma exists_individual_test_tree (H : Finset V) :
    ∃ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      (∀ e : Finset V, hypergraphEval T e = e ∩ H) ∧
      (∀ e : Finset V, hypergraphCost T e = H.card) := by
  induction H using Finset.induction_on with
  | empty =>
      exact ⟨.leaf ∅, fun e ↦ by simp, fun e ↦ by simp⟩
  | @insert a s ha ih =>
      obtain ⟨T_s, heval_s, hcost_s⟩ := ih
      let T_a : QueryComplexity.DTree (Finset V) Bool (Finset V) :=
        .node {a} fun b ↦ if b then .leaf {a} else .leaf ∅
      let T : QueryComplexity.DTree (Finset V) Bool (Finset V) :=
        T_a.bind fun r₁ ↦ T_s.mapOutput fun r₂ ↦ r₁ ∪ r₂
      refine ⟨T, fun e ↦ ?_, fun e ↦ ?_⟩
      · simp only [T, hypergraphEval_bind, hypergraphEval_mapOutput, ← hypergraphEval_def]
        have heval_a : hypergraphEval T_a e = e ∩ {a} := by
          simp only [T_a, hypergraphEval_node]
          cases hb : groupOracle (edgeIndicator e) {a}
          · simp only [Bool.false_eq_true, ↓reduceIte, hypergraphEval_leaf]
            exact (Finset.disjoint_iff_inter_eq_empty.mp
              ((groupOracle_edgeIndicator_eq_false_iff e {a}).mp hb)).symm
          · simp only [↓reduceIte, hypergraphEval_leaf]
            have hae : a ∈ e := by
              obtain ⟨x, hx⟩ := (groupOracle_edgeIndicator_eq_true_iff e {a}).mp hb
              have hxa : x = a := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2
              exact hxa ▸ (Finset.mem_inter.mp hx).1
            ext x
            simp [Finset.mem_singleton, hae]
        rw [heval_a, heval_s e, ← Finset.inter_union_distrib_left, Finset.singleton_union]
      · simp only [T, hypergraphCost_bind, hypergraphCost_mapOutput, ← hypergraphCost_def]
        have hcost_a : hypergraphCost T_a e = 1 := by
          simp only [T_a, hypergraphCost_node]
          cases groupOracle (edgeIndicator e) {a} <;> simp
        rw [hcost_a, hcost_s e, Finset.card_insert_of_notMem ha, Nat.add_comm]

/-- General adaptive zero-error upper bound for an arbitrary hyperedge prior `𝒟 : PMF (Finset V)`:
there exists a deterministic adaptive decision tree with zero error probability and expected cost
at most $2 \sum_{v \in V} (-p_v \ln p_v / \ln 2) + 4 \mu + 1$, where
$p_v = \mathrm{nodeInfectionProb}(\mathcal{D}, v)$ and
$\mu = \mathrm{expectedInfections}(\mathcal{D})$. -/
theorem exists_adaptive_zero_error_tree_marginal_bound [Fintype V] (𝒟 : PMF (Finset V)) :
    ∃ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      hypergraphErrorProb 𝒟 T = 0 ∧
      hypergraphExpectedCost 𝒟 T ≤
        2 * (∑ v : V, Real.negMulLog (nodeInfectionProb 𝒟 v) / Real.log 2) +
          4 * expectedInfections 𝒟 + 1 := by
  let p : V → ℝ := nodeInfectionProb 𝒟
  have hp0 : ∀ v : V, 0 ≤ p v := nodeInfectionProb_nonneg 𝒟
  have hp1 : ∀ v : V, p v ≤ 1 := nodeInfectionProb_le_one 𝒟
  let O : Finset V := Finset.univ.filter fun v ↦ p v = 1
  let H : Finset V := Finset.univ.filter fun v ↦ 1 / 2 ≤ p v ∧ p v < 1
  let L : Finset V := Finset.univ.filter fun v ↦ 0 < p v ∧ p v < 1 / 2
  obtain ⟨Gs, hcover, hdisj, hpools, htail⟩ :=
    exists_greedy_pool_partition p L fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hGs_ok : ∀ G ∈ Gs, G.Nonempty ∧ (∀ v ∈ G, 0 < p v) ∧ ∑ v ∈ G, p v ≤ 1 := by
    intro G hG
    have hpool := hpools G hG
    refine ⟨hpool.1, fun v hv ↦ ?_, hpool.2⟩
    have hvL : v ∈ L := by
      rw [← hcover]
      exact (mem_foldr_union_iff Gs v).mpr ⟨G, hG, hv⟩
    exact (Finset.mem_filter.mp hvL).2.1
  obtain ⟨T_L, heval_L, hcost_L⟩ := exists_list_pools_tree p Gs hdisj hGs_ok
  obtain ⟨T_H, heval_H, hcost_H⟩ := exists_individual_test_tree H
  let T : QueryComplexity.DTree (Finset V) Bool (Finset V) :=
    (T_H.bind fun r_H ↦ T_L.mapOutput fun r_L ↦ r_H ∪ r_L).mapOutput (O ∪ ·)
  refine ⟨T, ?_, ?_⟩
  · rw [hypergraphErrorProb_eq_zero_iff]
    intro e he
    simp only [T, hypergraphEval_mapOutput, hypergraphEval_bind, ← hypergraphEval_def,
      heval_H e, heval_L e, hcover]
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, O, H, L, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (hv1 | ⟨hve, _⟩ | ⟨hve, _⟩)
      · exact (nodeInfectionProb_eq_one_iff 𝒟 v).mp hv1 e he
      · exact hve
      · exact hve
    · intro hve
      have hpv_ne0 : p v ≠ 0 := fun h0 ↦ (nodeInfectionProb_eq_zero_iff 𝒟 v).mp h0 e he hve
      have hpv_pos : 0 < p v := lt_of_le_of_ne (hp0 v) (Ne.symm hpv_ne0)
      by_cases hpv1 : p v = 1
      · exact Or.inl hpv1
      · have hpv_lt1 : p v < 1 := lt_of_le_of_ne (hp1 v) hpv1
        by_cases hhalf : 1 / 2 ≤ p v
        · exact Or.inr (Or.inl ⟨hve, hhalf, hpv_lt1⟩)
        · exact Or.inr (Or.inr ⟨hve, hpv_pos, lt_of_not_ge hhalf⟩)
  · let B : V → ℝ := fun v ↦ -Real.log (p v) / Real.log 2 + 1
    have hcost_pt : ∀ e : Finset V, (hypergraphCost T e : ℝ) ≤
        (H.card : ℝ) + (Gs.length : ℝ) + 2 * ∑ v ∈ L, if v ∈ e then B v else 0 := by
      intro e
      simp only [T, hypergraphCost_mapOutput, hypergraphCost_bind, ← hypergraphCost_def,
        Nat.cast_add]
      have hH_eq : (hypergraphCost T_H e : ℝ) = (H.card : ℝ) := by exact_mod_cast hcost_H e
      have hL_le := hcost_L e
      rw [hcover] at hL_le
      have hsum_eq : ∑ v ∈ e ∩ L, B v = ∑ v ∈ L, if v ∈ e then B v else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
      linarith
    have hexp_le : hypergraphExpectedCost 𝒟 T ≤
        (H.card : ℝ) + (Gs.length : ℝ) + 2 * ∑ v ∈ L, p v * B v := by
      rw [hypergraphExpectedCost_def]
      calc
        ∑ e : Finset V, (𝒟 e).toReal * (hypergraphCost T e : ℝ)
            ≤ ∑ e : Finset V, (𝒟 e).toReal *
                ((H.card : ℝ) + (Gs.length : ℝ) + 2 * ∑ v ∈ L, if v ∈ e then B v else 0) :=
          Finset.sum_le_sum fun e _ ↦
            mul_le_mul_of_nonneg_left (hcost_pt e) ENNReal.toReal_nonneg
        _ = (∑ e : Finset V, (𝒟 e).toReal * ((H.card : ℝ) + (Gs.length : ℝ))) +
              ∑ e : Finset V, 2 * ∑ v ∈ L, (𝒟 e).toReal * (if v ∈ e then B v else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [mul_add, ← mul_assoc, mul_comm (𝒟 e).toReal 2, mul_assoc, Finset.mul_sum]
        _ = (H.card : ℝ) + (Gs.length : ℝ) + 2 * ∑ v ∈ L, p v * B v := by
          rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul, ← Finset.mul_sum, Finset.sum_comm]
          congr 2
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hinner : ∑ e : Finset V, (𝒟 e).toReal * (if v ∈ e then B v else 0) =
              (∑ e : Finset V, if v ∈ e then (𝒟 e).toReal else 0) * B v := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ ↦ by by_cases hv : v ∈ e <;> simp [hv]
          rw [hinner, ← nodeInfectionProb_def]
    have hL_entropy : ∑ v ∈ L, p v * B v =
        (∑ v ∈ L, Real.negMulLog (p v) / Real.log 2) + ∑ v ∈ L, p v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [B]
      rw [Real.negMulLog_def]
      ring
    have hH_card : (H.card : ℝ) ≤ 2 * ∑ v ∈ H, p v := by
      calc
        (H.card : ℝ) = ∑ _v ∈ H, (1 : ℝ) := by simp
        _ ≤ ∑ v ∈ H, 2 * p v := Finset.sum_le_sum fun v hv ↦ by
          have := (Finset.mem_filter.mp hv).2.1
          linarith
        _ = 2 * ∑ v ∈ H, p v := by rw [← Finset.mul_sum]
    have hGs_len : (Gs.length : ℝ) ≤ 2 * (∑ v ∈ L, p v) + 1 :=
      greedy_partition_length_le p L Gs (fun v _ ↦ hp0 v) hcover hdisj htail
    have hdisj_HL : Disjoint H L := by
      rw [Finset.disjoint_left]
      intro v hvH hvL
      have h1 := (Finset.mem_filter.mp hvH).2.1
      have h2 := (Finset.mem_filter.mp hvL).2.2
      linarith
    have hsum_HL : (∑ v ∈ H, p v) + (∑ v ∈ L, p v) ≤ expectedInfections 𝒟 := by
      rw [← Finset.sum_union hdisj_HL, expectedInfections_def]
      exact Finset.sum_le_univ_sum_of_nonneg hp0
    have hsum_H_nn : 0 ≤ ∑ v ∈ H, p v := Finset.sum_nonneg fun v _ ↦ hp0 v
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hnegMulLog_nn : ∀ v : V, 0 ≤ Real.negMulLog (p v) / Real.log 2 := fun v ↦
      div_nonneg (Real.negMulLog_nonneg (hp0 v) (hp1 v)) hlog2_pos.le
    have hsum_ent_le : ∑ v ∈ L, Real.negMulLog (p v) / Real.log 2 ≤
        ∑ v : V, Real.negMulLog (p v) / Real.log 2 :=
      Finset.sum_le_univ_sum_of_nonneg hnegMulLog_nn
    linarith

/-- Adaptive zero-error upper bound for an independent Bernoulli infection prior:
there exists a deterministic adaptive tree with zero error probability whose expected cost is
bounded simultaneously in terms of the marginal term $\sum_v (-p_v \ln p_v / \ln 2)$ and the
exact base-2 Shannon entropy $H_2(\mathcal{D})$. -/
theorem exists_adaptive_zero_error_tree_indep_bound [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    ∃ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      hypergraphErrorProb (indepInfectionPMF p hp) T = 0 ∧
      hypergraphExpectedCost (indepInfectionPMF p hp) T ≤
        2 * (∑ v : V, Real.negMulLog (p v) / Real.log 2) +
          4 * expectedInfections (indepInfectionPMF p hp) + 1 ∧
      hypergraphExpectedCost (indepInfectionPMF p hp) T ≤
        2 * InformationTheory.pmfEntropyBase 2 (indepInfectionPMF p hp) +
          4 * expectedInfections (indepInfectionPMF p hp) + 1 := by
  obtain ⟨T, herr, hcost⟩ := exists_adaptive_zero_error_tree_marginal_bound (indepInfectionPMF p hp)
  simp_rw [nodeInfectionProb_indepInfectionPMF] at hcost
  refine ⟨T, herr, hcost, ?_⟩
  rw [pmfEntropyBase_indepInfectionPMF]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hsum_le : ∑ v : V, Real.negMulLog (p v) / Real.log 2 ≤
      ∑ v : V, Real.binEntropy (p v) / Real.log 2 := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hnn : 0 ≤ Real.negMulLog (1 - p v) :=
      Real.negMulLog_nonneg (by linarith [(hp v).2]) (by linarith [(hp v).1])
    linarith
  linarith

end AdaptiveUpperBounds

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete instantiation of `kraftGroupTestTree` on `Fin 3` using the prefix-free code
`([false], [true, false], [true, true])`: it recovers every subset `e : Finset (Fin 3)` and
incurs at most `7` queries on `{0, 2}`. -/
theorem exists_fin_three_kraftGroupTestTree_witness :
    ∃ c : Fin 3 → List Bool,
      (∀ u ∈ (Finset.univ : Finset (Fin 3)), ∀ v ∈ (Finset.univ : Finset (Fin 3)),
        c u <+: c v → u = v) ∧
      (∀ e : Finset (Fin 3),
        hypergraphEval (kraftGroupTestTree Finset.univ c) e = e) ∧
      hypergraphCost (kraftGroupTestTree Finset.univ c) ({0, 2} : Finset (Fin 3)) ≤ 7 := by
  let c : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
  have hc : ∀ u ∈ (Finset.univ : Finset (Fin 3)), ∀ v ∈ (Finset.univ : Finset (Fin 3)),
      c u <+: c v → u = v := fun u _ v _ ⟨t, ht⟩ ↦ by
    fin_cases u <;> fin_cases v <;> simp [c] at ht ⊢
  refine ⟨c, hc, fun e ↦ ?_, ?_⟩
  · simpa using hypergraphEval_kraftGroupTestTree Finset.univ c hc e
  · have hle := hypergraphCost_kraftGroupTestTree_le Finset.univ c hc ({0, 2} : Finset (Fin 3))
    have hsum : ∑ v ∈ ({0, 2} : Finset (Fin 3)) ∩ Finset.univ, (c v).length = 3 := by
      decide
    omega

/-- Concrete non-degenerate instantiation of `exists_adaptive_zero_error_tree_indep_bound` on
`Fin 3` with i.i.d. infection probability `1/4`: the prior has positive base-2 Shannon entropy
and admits a zero-error deterministic adaptive tree of expected cost at most `7`. -/
theorem exists_fin_three_quarter_indep_adaptive_tree
    (hp : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1) :
    ∃ T : QueryComplexity.DTree (Finset (Fin 3)) Bool (Finset (Fin 3)),
      0 < InformationTheory.pmfEntropyBase 2 (indepInfectionPMF (fun _ ↦ 1 / 4) hp) ∧
      hypergraphErrorProb (indepInfectionPMF (fun _ ↦ 1 / 4) hp) T = 0 ∧
      hypergraphExpectedCost (indepInfectionPMF (fun _ ↦ 1 / 4) hp) T ≤ 7 := by
  let p : Fin 3 → ℝ := fun _ ↦ 1 / 4
  obtain ⟨T, herr, hmarg, _⟩ := exists_adaptive_zero_error_tree_indep_bound p hp
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hterm : Real.negMulLog (1 / 4 : ℝ) / Real.log 2 = 1 / 2 := by
    simp only [Real.negMulLog_def, hlog4]
    have h2ne : Real.log (2 : ℝ) ≠ 0 := hlog2_pos.ne'
    field_simp [h2ne]
    ring
  have hmarg_sum : ∑ v : Fin 3, Real.negMulLog (p v) / Real.log 2 = 3 / 2 := by
    rw [Fin.sum_univ_three]
    dsimp only [p]
    rw [hterm]
    norm_num
  have hmean : expectedInfections (indepInfectionPMF p hp) = 3 / 4 := by
    rw [expectedInfections_indepInfectionPMF, Fin.sum_univ_three]
    dsimp only [p]
    norm_num
  have hent_pos : 0 < InformationTheory.pmfEntropyBase 2 (indepInfectionPMF p hp) := by
    rw [pmfEntropyBase_indepInfectionPMF]
    have hle : ∑ v : Fin 3, Real.negMulLog (p v) / Real.log 2 ≤
        ∑ v : Fin 3, Real.binEntropy (p v) / Real.log 2 := by
      refine Finset.sum_le_sum fun v _ ↦ div_le_div_of_nonneg_right ?_ hlog2_pos.le
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      have hnn : 0 ≤ Real.negMulLog (1 - p v) :=
        Real.negMulLog_nonneg (by dsimp only [p]; norm_num) (by dsimp only [p]; norm_num)
      linarith
    linarith
  refine ⟨T, hent_pos, herr, ?_⟩
  rw [hmarg_sum, hmean] at hmarg
  linarith

end Witnesses

end ProbabilityTheory

end
