module

public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley

/-!
# Zhao's Bipartite Swap Involution and the Bipartite Double Cover Inequality

This module develops Yufei Zhao's size-preserving bijection $\mathcal{I}(G)^2 \simeq
\mathcal{J}(G)$ and establishes the bipartite double-cover inequality
$P(\lambda, G)^2 \le P(\lambda, G \times K_2)$ with its bipartiteness equality criterion.

## Main declarations

* `PaperLib.SimpleGraph.IsIndepBetween`, `PaperLib.SimpleGraph.IsBipartiteUnionPair`,
  `PaperLib.SimpleGraph.IsBipartiteIndepPair`: cross-independent vertex-set pairs and
  $\mathcal{J}(G)$.
* `PaperLib.SimpleGraph.bipartitePairSwap`,
  `PaperLib.SimpleGraph.indepProdEquivBipartiteIndepPairs`,
  `PaperLib.SimpleGraph.card_indepProdEquivBipartiteIndepPairs`: Zhao's size-preserving bijection
  between $\mathcal{I}(G) \times \mathcal{I}(G)$ and $\mathcal{J}(G)$.
* `PaperLib.SimpleGraph.sq_aeval_independencePolynomial_le_bipartiteDoubleCover`,
  `PaperLib.SimpleGraph.sq_merrifieldSimmonsIndex_le_bipartiteDoubleCover`:
  $P(\lambda, G)^2 \le P(\lambda, G \times K_2)$ for $\lambda \ge 0$ and
  $i(G)^2 \le i(G \times K_2)$.
* `PaperLib.SimpleGraph.nonempty_bipartiteDoubleCover_iso_sum`,
  `PaperLib.SimpleGraph.sq_aeval_independencePolynomial_eq_bipartiteDoubleCover_iff`,
  `PaperLib.SimpleGraph.sq_merrifieldSimmonsIndex_eq_bipartiteDoubleCover_iff`: isomorphism
  $G \times K_2 \simeq_g G \oplus_g G$ for bipartite $G$ and bipartiteness equality criteria.

## References

* J. Kahn, *An Entropy Approach to the Hard-Core Model on Bipartite Graphs*, Combinatorics,
  Probability and Computing (2001), `doi:10.1017/s0963548301004631`.
* D. Galvin and P. Tetali, *On weighted graph homomorphisms*, DIMACS Series in Discrete
  Mathematics and Theoretical Computer Science (2004), `doi:10.1090/dimacs/063/07`.
* Y. Zhao, *The Bipartite Swapping Trick on Graph Homomorphisms*, SIAM Journal on Discrete
  Mathematics (2011), `doi:10.1137/100800415`.
* Y. Zhao, *Extremal Regular Graphs: Independent Sets and Graph Homomorphisms*, American
  Mathematical Monthly (2017), `doi:10.4169/amer.math.monthly.124.9.827`.
* N. Alon, *Independent sets in regular graphs and sum-free subsets of finite groups*, Israel
  Journal of Mathematics (1991), `doi:10.1007/bf02772952`.
* L. Lovász, *Large Networks and Graph Limits*, American Mathematical Society (2012),
  `doi:10.1090/coll/060`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CrossIndependence

variable {V : Type*}

/-- Subset `A` is *independent from* subset `B` in `G` if `G` has no edge `ab` with `a ∈ A` and
`b ∈ B`. -/
@[expose] def IsIndepBetween (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ¬ G.Adj a b

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsIndepBetween`. -/
theorem isIndepBetween_def (G : SimpleGraph V) (A B : Set V) :
    IsIndepBetween G A B = ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ¬ G.Adj a b :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsIndepBetween`. -/
@[grind =]
theorem isIndepBetween_iff {G : SimpleGraph V} {A B : Set V} :
    IsIndepBetween G A B ↔ ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ¬ G.Adj a b :=
  Iff.rfl

/-- Symmetry of `PaperLib.SimpleGraph.IsIndepBetween`. -/
theorem IsIndepBetween.symm {G : SimpleGraph V} {A B : Set V} (h : IsIndepBetween G A B) :
    IsIndepBetween G B A :=
  fun _ _ hb ha hadj ↦ h ha hb hadj.symm

/-- Commutativity equivalence for `PaperLib.SimpleGraph.IsIndepBetween`. -/
theorem isIndepBetween_comm {G : SimpleGraph V} {A B : Set V} :
    IsIndepBetween G A B ↔ IsIndepBetween G B A :=
  ⟨IsIndepBetween.symm, IsIndepBetween.symm⟩

/-- The empty set is vacuously independent from any right set. -/
@[simp]
theorem isIndepBetween_empty_left (G : SimpleGraph V) (B : Set V) :
    IsIndepBetween G ∅ B :=
  fun _ _ ha ↦ False.elim ha

/-- Any left set is vacuously independent from the empty set. -/
@[simp]
theorem isIndepBetween_empty_right (G : SimpleGraph V) (A : Set V) :
    IsIndepBetween G A ∅ :=
  fun _ _ _ hb ↦ False.elim hb

/-- Because `G` is loopless, a single set `A` is independent in `G` if and only if `A` is
independent from itself. -/
theorem isIndepSet_iff_isIndepBetween_self {G : SimpleGraph V} {A : Set V} :
    G.IsIndepSet A ↔ IsIndepBetween G A A := by
  refine ⟨fun h a b ha hb hadj ↦ ?_, fun h a ha b hb _ hadj ↦ h ha hb hadj⟩
  by_cases hab : a = b
  · subst hab
    exact G.loopless.irrefl a hadj
  · exact h ha hb hab hadj

/-- Antitonicity of `PaperLib.SimpleGraph.IsIndepBetween` in both set arguments. -/
theorem IsIndepBetween.mono {G : SimpleGraph V} {A A' B B' : Set V}
    (h : IsIndepBetween G A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsIndepBetween G A' B' :=
  fun _ _ ha hb ↦ h (hA ha) (hB hb)

/-- The union `A ∪ B` of any two independent sets in `G` induces a bipartite subgraph, witnessed by
the partition `A` and `B \ A`. -/
theorem IsIndepSet.isBipartite_induce_union {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    (G.induce (A ∪ B)).IsBipartite := by
  refine (IsBipartiteWith.isBipartite (s := {x : ↥(A ∪ B) | x.val ∈ A})
    (t := {x : ↥(A ∪ B) | x.val ∉ A}) ⟨?_, ?_⟩)
  · exact Set.disjoint_left.mpr fun x hx hnx ↦ hnx hx
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
    change G.Adj x y at hadj
    by_cases hxA : x ∈ A
    · refine Or.inl ⟨hxA, fun hyA ↦ ?_⟩
      exact isIndepSet_iff_isIndepBetween_self.mp hA hxA hyA hadj
    · have hxB : x ∈ B := hx.resolve_left hxA
      refine Or.inr ⟨hxA, by_contra fun hyA ↦ ?_⟩
      have hyB : y ∈ B := hy.resolve_left hyA
      exact isIndepSet_iff_isIndepBetween_self.mp hB hxB hyB hadj

/-- Pair predicate $\mathcal{K}(G)$: subsets `(A, B)` whose union induces a bipartite subgraph
`G[A ∪ B]`. -/
@[expose] def IsBipartiteUnionPair (G : SimpleGraph V) (A B : Set V) : Prop :=
  (G.induce (A ∪ B)).IsBipartite

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsBipartiteUnionPair`. -/
theorem isBipartiteUnionPair_def (G : SimpleGraph V) (A B : Set V) :
    IsBipartiteUnionPair G A B = (G.induce (A ∪ B)).IsBipartite :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsBipartiteUnionPair`. -/
@[grind =]
theorem isBipartiteUnionPair_iff {G : SimpleGraph V} {A B : Set V} :
    IsBipartiteUnionPair G A B ↔ (G.induce (A ∪ B)).IsBipartite :=
  Iff.rfl

/-- Pair predicate $\mathcal{J}(G)$: subsets `(A, B)` such that `A` is independent from `B` and
`G[A ∪ B]` is bipartite. -/
@[expose] def IsBipartiteIndepPair (G : SimpleGraph V) (A B : Set V) : Prop :=
  IsIndepBetween G A B ∧ (G.induce (A ∪ B)).IsBipartite

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsBipartiteIndepPair`. -/
theorem isBipartiteIndepPair_def (G : SimpleGraph V) (A B : Set V) :
    IsBipartiteIndepPair G A B = (IsIndepBetween G A B ∧ (G.induce (A ∪ B)).IsBipartite) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsBipartiteIndepPair`. -/
@[grind =]
theorem isBipartiteIndepPair_iff {G : SimpleGraph V} {A B : Set V} :
    IsBipartiteIndepPair G A B ↔ IsIndepBetween G A B ∧ (G.induce (A ∪ B)).IsBipartite :=
  Iff.rfl

/-- Inclusion $\mathcal{J}(G) \subseteq \mathcal{K}(G)$. -/
theorem IsBipartiteIndepPair.isBipartiteUnionPair {G : SimpleGraph V} {A B : Set V}
    (h : IsBipartiteIndepPair G A B) :
    IsBipartiteUnionPair G A B :=
  h.2

/-- Inclusion $\mathcal{I}(G) \times \mathcal{I}(G) \subseteq \mathcal{K}(G)$. -/
theorem IsIndepSet.isBipartiteUnionPair {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    IsBipartiteUnionPair G A B :=
  IsIndepSet.isBipartite_induce_union hA hB

/-- Domain-authentic `[Nontrivial]` positive and negative witnesses on `⊤ : SimpleGraph (Fin 3)`
($K_3$) separating `PaperLib.SimpleGraph.IsIndepBetween`,
`PaperLib.SimpleGraph.IsBipartiteUnionPair`, and `PaperLib.SimpleGraph.IsBipartiteIndepPair`. -/
private theorem exists_nontrivial_bipartitePair_witnesses :
    Nontrivial (Fin 3) ∧
      IsBipartiteIndepPair (⊤ : SimpleGraph (Fin 3)) {0} ∅ ∧
      IsBipartiteUnionPair (⊤ : SimpleGraph (Fin 3)) {0} {1} ∧
      ¬ IsIndepBetween (⊤ : SimpleGraph (Fin 3)) {0} {1} ∧
      IsIndepBetween (⊤ : SimpleGraph (Fin 3)) Set.univ ∅ ∧
      ¬ IsBipartiteUnionPair (⊤ : SimpleGraph (Fin 3)) Set.univ ∅ ∧
      ¬ IsBipartiteIndepPair (⊤ : SimpleGraph (Fin 3)) Set.univ ∅ := by
  have h0_ind : (⊤ : SimpleGraph (Fin 3)).IsIndepSet ({0} : Set (Fin 3)) := by simp [IsIndepSet]
  have h1_ind : (⊤ : SimpleGraph (Fin 3)).IsIndepSet ({1} : Set (Fin 3)) := by simp [IsIndepSet]
  have hemp_ind : (⊤ : SimpleGraph (Fin 3)).IsIndepSet (∅ : Set (Fin 3)) := by simp [IsIndepSet]
  have hnot_univ : ¬ IsBipartiteUnionPair (⊤ : SimpleGraph (Fin 3)) Set.univ ∅ := by
    rintro ⟨c⟩
    have h01 : c ⟨0, Or.inl trivial⟩ ≠ c ⟨1, Or.inl trivial⟩ := c.valid (by decide)
    have h12 : c ⟨1, Or.inl trivial⟩ ≠ c ⟨2, Or.inl trivial⟩ := c.valid (by decide)
    have h02 : c ⟨0, Or.inl trivial⟩ ≠ c ⟨2, Or.inl trivial⟩ := c.valid (by decide)
    revert h01 h12 h02
    rcases c ⟨0, Or.inl trivial⟩ with ⟨_ | _, _⟩ <;>
      rcases c ⟨1, Or.inl trivial⟩ with ⟨_ | _, _⟩ <;>
      rcases c ⟨2, Or.inl trivial⟩ with ⟨_ | _, _⟩ <;> omega
  exact ⟨inferInstance,
    ⟨isIndepBetween_empty_right _ _, IsIndepSet.isBipartite_induce_union h0_ind hemp_ind⟩,
    IsIndepSet.isBipartiteUnionPair h0_ind h1_ind,
    fun h ↦ h (Set.mem_singleton 0) (Set.mem_singleton 1) (by decide),
    isIndepBetween_empty_right _ _,
    hnot_univ,
    fun h ↦ hnot_univ h.2⟩

end CrossIndependence

section ZhaoInvolution

variable {V : Type*}

/-- Chosen left bipartition class of `G[W]` (and `∅` when `G[W]` is not bipartite). -/
noncomputable def chosenBipartitionLeft (G : SimpleGraph V) (W : Set V) : Set V := by
  classical
  exact if h : (G.induce W).IsBipartite then Subtype.val '' h.exists_isBipartiteWith.choose else ∅

/-- Definitional unfolding of `PaperLib.SimpleGraph.chosenBipartitionLeft`. -/
theorem chosenBipartitionLeft_def (G : SimpleGraph V) (W : Set V) :
    chosenBipartitionLeft G W =
      by
        classical
        exact if h : (G.induce W).IsBipartite then
          Subtype.val '' h.exists_isBipartiteWith.choose
        else ∅ := by
  rfl

/-- `PaperLib.SimpleGraph.chosenBipartitionLeft G W` is always a subset of `W`. -/
theorem chosenBipartitionLeft_subset (G : SimpleGraph V) (W : Set V) :
    chosenBipartitionLeft G W ⊆ W := by
  classical
  rw [chosenBipartitionLeft_def]
  split_ifs with h
  · rintro x ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  · exact Set.empty_subset _

private lemma isIndepSet_chosenBipartition {G : SimpleGraph V} {W : Set V}
    (hW : (G.induce W).IsBipartite) :
    G.IsIndepSet (chosenBipartitionLeft G W) ∧
      G.IsIndepSet (W \ chosenBipartitionLeft G W) := by
  classical
  have hleft_eq : chosenBipartitionLeft G W = Subtype.val '' hW.exists_isBipartiteWith.choose := by
    simp [chosenBipartitionLeft_def, hW]
  set S := hW.exists_isBipartiteWith.choose
  obtain ⟨T, hST⟩ := hW.exists_isBipartiteWith.choose_spec
  rw [hleft_eq]
  constructor
  · rw [isIndepSet_iff_isIndepBetween_self]
    rintro x y ⟨⟨x', hxW⟩, hxS, rfl⟩ ⟨⟨y', hyW⟩, hyS, rfl⟩ hadj
    have hadjW : (G.induce W).Adj ⟨x', hxW⟩ ⟨y', hyW⟩ := hadj
    rcases hST.mem_of_adj hadjW with ⟨_, hyT⟩ | ⟨hxT, _⟩
    · exact Set.disjoint_left.mp hST.disjoint hyS hyT
    · exact Set.disjoint_left.mp hST.disjoint hxS hxT
  · rw [isIndepSet_iff_isIndepBetween_self]
    rintro x y ⟨hxW, hxnot⟩ ⟨hyW, hynot⟩ hadj
    have hadjW : (G.induce W).Adj ⟨x, hxW⟩ ⟨y, hyW⟩ := hadj
    rcases hST.mem_of_adj hadjW with ⟨hxS, _⟩ | ⟨_, hyS⟩
    · exact hxnot ⟨⟨x, hxW⟩, hxS, rfl⟩
    · exact hynot ⟨⟨y, hyW⟩, hyS, rfl⟩

private lemma swap_union_eq {A B W₁ : Set V} (hW₁ : W₁ ⊆ A ∪ B) :
    let W₂ := (A ∪ B) \ W₁
    ((A ∩ W₁) ∪ (B ∩ W₂)) ∪ ((A ∩ W₂) ∪ (B ∩ W₁)) = A ∪ B := by
  intro W₂
  have hpart : W₁ ∪ W₂ = A ∪ B := Set.union_sdiff_cancel hW₁
  ext x
  have hxp := Set.ext_iff.mp hpart x
  simp only [Set.mem_union, Set.mem_inter_iff] at hxp ⊢
  tauto

private lemma swap_inter_eq (A B W₁ : Set V) :
    let W₂ := (A ∪ B) \ W₁
    ((A ∩ W₁) ∪ (B ∩ W₂)) ∩ ((A ∩ W₂) ∪ (B ∩ W₁)) = A ∩ B := by
  intro W₂
  ext x
  have hxW₂ : x ∈ W₂ ↔ (x ∈ A ∨ x ∈ B) ∧ x ∉ W₁ := Iff.rfl
  simp only [Set.mem_inter_iff, Set.mem_union, hxW₂]
  tauto

private lemma swap_invol_fst {A B W₁ : Set V} (hW₁ : W₁ ⊆ A ∪ B) :
    let W₂ := (A ∪ B) \ W₁
    let A' := (A ∩ W₁) ∪ (B ∩ W₂)
    let B' := (A ∩ W₂) ∪ (B ∩ W₁)
    (A' ∩ W₁) ∪ (B' ∩ W₂) = A := by
  intro W₂ A' B'
  ext x
  have hxW₁ : x ∈ W₁ → x ∈ A ∨ x ∈ B := fun h ↦ hW₁ h
  have hxW₂ : x ∈ W₂ ↔ (x ∈ A ∨ x ∈ B) ∧ x ∉ W₁ := Iff.rfl
  simp only [A', B', Set.mem_union, Set.mem_inter_iff, hxW₂]
  tauto

private lemma swap_invol_snd {A B W₁ : Set V} (hW₁ : W₁ ⊆ A ∪ B) :
    let W₂ := (A ∪ B) \ W₁
    let A' := (A ∩ W₁) ∪ (B ∩ W₂)
    let B' := (A ∩ W₂) ∪ (B ∩ W₁)
    (A' ∩ W₂) ∪ (B' ∩ W₁) = B := by
  intro W₂ A' B'
  ext x
  have hxW₁ : x ∈ W₁ → x ∈ A ∨ x ∈ B := fun h ↦ hW₁ h
  have hxW₂ : x ∈ W₂ ↔ (x ∈ A ∨ x ∈ B) ∧ x ∉ W₁ := Iff.rfl
  simp only [A', B', Set.mem_union, Set.mem_inter_iff, hxW₂]
  tauto

/-- Zhao's bipartition-swap map on finite subset pairs `(A, B)`: letting `W₁ ⊔ W₂` be a chosen
bipartition of `W = A ∪ B` (when `G[W]` is bipartite), sends `(A, B)` to
`((A ∩ W₁) ∪ (B ∩ W₂), (A ∩ W₂) ∪ (B ∩ W₁))`. -/
noncomputable def bipartitePairSwap [DecidableEq V] (G : SimpleGraph V)
    (p : Finset V × Finset V) : Finset V × Finset V := by
  classical
  let W : Set V := (p.1 : Set V) ∪ (p.2 : Set V)
  let W₁ : Set V := chosenBipartitionLeft G W
  let W₂ : Set V := W \ W₁
  exact ((p.1.filter (· ∈ W₁)) ∪ (p.2.filter (· ∈ W₂)),
    (p.1.filter (· ∈ W₂)) ∪ (p.2.filter (· ∈ W₁)))

/-- Definitional unfolding of `PaperLib.SimpleGraph.bipartitePairSwap`. -/
theorem bipartitePairSwap_def [DecidableEq V] (G : SimpleGraph V) (p : Finset V × Finset V) :
    bipartitePairSwap G p =
      by
        classical
        let W : Set V := (p.1 : Set V) ∪ (p.2 : Set V)
        let W₁ : Set V := chosenBipartitionLeft G W
        let W₂ : Set V := W \ W₁
        exact ((p.1.filter (· ∈ W₁)) ∪ (p.2.filter (· ∈ W₂)),
          (p.1.filter (· ∈ W₂)) ∪ (p.2.filter (· ∈ W₁))) := by
  rfl

private lemma coe_fst_bipartitePairSwap [DecidableEq V] (G : SimpleGraph V)
    (p : Finset V × Finset V) :
    ((bipartitePairSwap G p).1 : Set V) =
      ((p.1 : Set V) ∩ chosenBipartitionLeft G ((p.1 : Set V) ∪ (p.2 : Set V))) ∪
        ((p.2 : Set V) ∩ (((p.1 : Set V) ∪ (p.2 : Set V)) \
          chosenBipartitionLeft G ((p.1 : Set V) ∪ (p.2 : Set V)))) := by
  ext x
  simp [bipartitePairSwap_def, Set.mem_union]

private lemma coe_snd_bipartitePairSwap [DecidableEq V] (G : SimpleGraph V)
    (p : Finset V × Finset V) :
    ((bipartitePairSwap G p).2 : Set V) =
      ((p.1 : Set V) ∩ (((p.1 : Set V) ∪ (p.2 : Set V)) \
        chosenBipartitionLeft G ((p.1 : Set V) ∪ (p.2 : Set V)))) ∪
        ((p.2 : Set V) ∩ chosenBipartitionLeft G ((p.1 : Set V) ∪ (p.2 : Set V))) := by
  ext x
  simp [bipartitePairSwap_def, Set.mem_union]

/-- `PaperLib.SimpleGraph.bipartitePairSwap` preserves the union `A ∪ B` of any finset pair
`(A, B)`. -/
@[simp]
theorem union_bipartitePairSwap [DecidableEq V] (G : SimpleGraph V) (p : Finset V × Finset V) :
    (bipartitePairSwap G p).1 ∪ (bipartitePairSwap G p).2 = p.1 ∪ p.2 := by
  apply Finset.coe_injective
  rw [Finset.coe_union, Finset.coe_union, coe_fst_bipartitePairSwap, coe_snd_bipartitePairSwap]
  exact swap_union_eq (chosenBipartitionLeft_subset G _)

/-- `PaperLib.SimpleGraph.bipartitePairSwap` preserves the intersection `A ∩ B` of any finset pair
`(A, B)`. -/
@[simp]
theorem inter_bipartitePairSwap [DecidableEq V] (G : SimpleGraph V) (p : Finset V × Finset V) :
    (bipartitePairSwap G p).1 ∩ (bipartitePairSwap G p).2 = p.1 ∩ p.2 := by
  apply Finset.coe_injective
  rw [Finset.coe_inter, Finset.coe_inter, coe_fst_bipartitePairSwap, coe_snd_bipartitePairSwap]
  exact swap_inter_eq _ _ _

/-- `PaperLib.SimpleGraph.bipartitePairSwap` preserves the pair size `|A| + |B|`. -/
@[simp]
theorem card_bipartitePairSwap [DecidableEq V] (G : SimpleGraph V) (p : Finset V × Finset V) :
    (bipartitePairSwap G p).1.card + (bipartitePairSwap G p).2.card =
      p.1.card + p.2.card := by
  rw [← Finset.card_union_add_card_inter, union_bipartitePairSwap, inter_bipartitePairSwap,
    Finset.card_union_add_card_inter]

/-- `PaperLib.SimpleGraph.bipartitePairSwap` is an involution on all finset pairs `(A, B)`. -/
@[simp]
theorem bipartitePairSwap_bipartitePairSwap [DecidableEq V] (G : SimpleGraph V)
    (p : Finset V × Finset V) :
    bipartitePairSwap G (bipartitePairSwap G p) = p := by
  have hunion : (((bipartitePairSwap G p).1 : Set V) ∪ ((bipartitePairSwap G p).2 : Set V)) =
      ((p.1 : Set V) ∪ (p.2 : Set V)) := by
    rw [← Finset.coe_union, union_bipartitePairSwap, Finset.coe_union]
  apply Prod.ext
  · apply Finset.coe_injective
    rw [coe_fst_bipartitePairSwap, hunion, coe_fst_bipartitePairSwap, coe_snd_bipartitePairSwap]
    exact swap_invol_fst (chosenBipartitionLeft_subset G _)
  · apply Finset.coe_injective
    rw [coe_snd_bipartitePairSwap, hunion, coe_fst_bipartitePairSwap, coe_snd_bipartitePairSwap]
    exact swap_invol_snd (chosenBipartitionLeft_subset G _)

/-- `PaperLib.SimpleGraph.bipartitePairSwap` maps every pair of independent sets
`(A, B) ∈ I(G) × I(G)` into $\mathcal{J}(G)$ (`IsBipartiteIndepPair`). -/
theorem isBipartiteIndepPair_bipartitePairSwap [DecidableEq V] {G : SimpleGraph V}
    {p : Finset V × Finset V} (hA : G.IsIndepSet (p.1 : Set V))
    (hB : G.IsIndepSet (p.2 : Set V)) :
    IsBipartiteIndepPair G ((bipartitePairSwap G p).1 : Set V)
      ((bipartitePairSwap G p).2 : Set V) := by
  have hbip : (G.induce ((p.1 : Set V) ∪ (p.2 : Set V))).IsBipartite :=
    IsIndepSet.isBipartite_induce_union hA hB
  obtain ⟨hW₁, hW₂⟩ := isIndepSet_chosenBipartition hbip
  refine ⟨?_, ?_⟩
  · rw [coe_fst_bipartitePairSwap, coe_snd_bipartitePairSwap]
    intro x y hx hy hadj
    rw [isIndepSet_iff_isIndepBetween_self] at hA hB hW₁ hW₂
    rcases hx with ⟨hxA, hxW₁⟩ | ⟨hxB, hxW₂⟩ <;> rcases hy with ⟨hyA, hyW₂⟩ | ⟨hyB, hyW₁⟩
    · exact hA hxA hyA hadj
    · exact hW₁ hxW₁ hyW₁ hadj
    · exact hW₂ hxW₂ hyW₂ hadj
    · exact hB hxB hyB hadj
  · have hu : (((bipartitePairSwap G p).1 : Set V) ∪ ((bipartitePairSwap G p).2 : Set V)) =
        ((p.1 : Set V) ∪ (p.2 : Set V)) := by
      rw [← Finset.coe_union, union_bipartitePairSwap, Finset.coe_union]
    rwa [hu]

/-- `PaperLib.SimpleGraph.bipartitePairSwap` maps every pair `(A, B) ∈ J(G)`
(`IsBipartiteIndepPair`) back into $\mathcal{I}(G) \times \mathcal{I}(G)$. -/
theorem isIndepSet_bipartitePairSwap_of_isBipartiteIndepPair [DecidableEq V] {G : SimpleGraph V}
    {p : Finset V × Finset V} (hp : IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)) :
    G.IsIndepSet ((bipartitePairSwap G p).1 : Set V) ∧
      G.IsIndepSet ((bipartitePairSwap G p).2 : Set V) := by
  obtain ⟨hAB, hbip⟩ := hp
  obtain ⟨hW₁, hW₂⟩ := isIndepSet_chosenBipartition hbip
  rw [isIndepSet_iff_isIndepBetween_self, isIndepSet_iff_isIndepBetween_self,
    coe_fst_bipartitePairSwap, coe_snd_bipartitePairSwap]
  rw [isIndepSet_iff_isIndepBetween_self] at hW₁ hW₂
  refine ⟨fun x y hx hy hadj ↦ ?_, fun x y hx hy hadj ↦ ?_⟩
  · rcases hx with ⟨hxA, hxW₁⟩ | ⟨hxB, hxW₂⟩ <;> rcases hy with ⟨hyA, hyW₁⟩ | ⟨hyB, hyW₂⟩
    · exact hW₁ hxW₁ hyW₁ hadj
    · exact hAB hxA hyB hadj
    · exact hAB hyA hxB hadj.symm
    · exact hW₂ hxW₂ hyW₂ hadj
  · rcases hx with ⟨hxA, hxW₂⟩ | ⟨hxB, hxW₁⟩ <;> rcases hy with ⟨hyA, hyW₂⟩ | ⟨hyB, hyW₁⟩
    · exact hW₂ hxW₂ hyW₂ hadj
    · exact hAB hxA hyB hadj
    · exact hAB hyA hxB hadj.symm
    · exact hW₁ hxW₁ hyW₁ hadj

/-- Zhao's size-preserving bijection between $\mathcal{I}(G) \times \mathcal{I}(G)$ and
$\mathcal{J}(G)$ for any graph `G` (not necessarily regular). -/
noncomputable def indepProdEquivBipartiteIndepPairs [DecidableEq V] (G : SimpleGraph V) :
    {p : Finset V × Finset V // G.IsIndepSet (p.1 : Set V) ∧ G.IsIndepSet (p.2 : Set V)} ≃
      {p : Finset V × Finset V // IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)} where
  toFun p := ⟨bipartitePairSwap G p.val, isBipartiteIndepPair_bipartitePairSwap p.property.1
      p.property.2⟩
  invFun q := ⟨bipartitePairSwap G q.val, isIndepSet_bipartitePairSwap_of_isBipartiteIndepPair
      q.property⟩
  left_inv p := Subtype.ext (bipartitePairSwap_bipartitePairSwap G p.val)
  right_inv q := Subtype.ext (bipartitePairSwap_bipartitePairSwap G q.val)

/-- Definitional unfolding of `PaperLib.SimpleGraph.indepProdEquivBipartiteIndepPairs`. -/
theorem indepProdEquivBipartiteIndepPairs_def [DecidableEq V] (G : SimpleGraph V) :
    indepProdEquivBipartiteIndepPairs G =
      { toFun := fun p ↦ ⟨bipartitePairSwap G p.val,
          isBipartiteIndepPair_bipartitePairSwap p.property.1 p.property.2⟩
        invFun := fun q ↦ ⟨bipartitePairSwap G q.val,
          isIndepSet_bipartitePairSwap_of_isBipartiteIndepPair q.property⟩
        left_inv := fun p ↦ Subtype.ext (bipartitePairSwap_bipartitePairSwap G p.val)
        right_inv := fun q ↦ Subtype.ext (bipartitePairSwap_bipartitePairSwap G q.val) } := by
  rfl

/-- Underlying pair of `PaperLib.SimpleGraph.indepProdEquivBipartiteIndepPairs`. -/
@[simp, grind =]
theorem coe_indepProdEquivBipartiteIndepPairs_apply [DecidableEq V] (G : SimpleGraph V)
    (p : {p : Finset V × Finset V // G.IsIndepSet (p.1 : Set V) ∧ G.IsIndepSet (p.2 : Set V)}) :
    (indepProdEquivBipartiteIndepPairs G p).val = bipartitePairSwap G p.val := by
  rfl

/-- Underlying pair of `PaperLib.SimpleGraph.indepProdEquivBipartiteIndepPairs.symm`. -/
@[simp, grind =]
theorem coe_indepProdEquivBipartiteIndepPairs_symm_apply [DecidableEq V] (G : SimpleGraph V)
    (q : {p : Finset V × Finset V // IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)}) :
    ((indepProdEquivBipartiteIndepPairs G).symm q).val = bipartitePairSwap G q.val := by
  rfl

/-- `PaperLib.SimpleGraph.indepProdEquivBipartiteIndepPairs` preserves total pair cardinality
`|A| + |B|`. -/
theorem card_indepProdEquivBipartiteIndepPairs [DecidableEq V] (G : SimpleGraph V)
    (p : {p : Finset V × Finset V // G.IsIndepSet (p.1 : Set V) ∧ G.IsIndepSet (p.2 : Set V)}) :
    (indepProdEquivBipartiteIndepPairs G p).val.1.card +
      (indepProdEquivBipartiteIndepPairs G p).val.2.card =
        p.val.1.card + p.val.2.card := by
  rw [coe_indepProdEquivBipartiteIndepPairs_apply]
  exact card_bipartitePairSwap G p.val

end ZhaoInvolution

section BipartiteDoubleCover

variable {V : Type*}

/-- Canonical graph isomorphism between Mathlib's `G.bipartiteDoubleCover` on `V ⊕ V` and the
tensor product $G \times K_2$ (`G.tensorProd (⊤ : SimpleGraph (Fin 2))`) on `V × Fin 2`. -/
@[expose] def bipartiteDoubleCoverIsoTensorProd (G : SimpleGraph V) :
    G.bipartiteDoubleCover ≃g G.tensorProd (⊤ : SimpleGraph (Fin 2)) where
  toEquiv :=
    { toFun := fun x ↦ match x with | .inl v => (v, 0) | .inr v => (v, 1)
      invFun := fun ⟨v, i⟩ ↦ if i = 0 then .inl v else .inr v
      left_inv := fun x ↦ by rcases x with v | v <;> rfl
      right_inv := fun ⟨v, i⟩ ↦ by fin_cases i <;> rfl }
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp

/-- Definitional unfolding of `PaperLib.SimpleGraph.bipartiteDoubleCoverIsoTensorProd`. -/
theorem bipartiteDoubleCoverIsoTensorProd_def (G : SimpleGraph V) :
    bipartiteDoubleCoverIsoTensorProd G =
      { toEquiv :=
          { toFun := fun x ↦ match x with | .inl v => (v, 0) | .inr v => (v, 1)
            invFun := fun ⟨v, i⟩ ↦ if i = 0 then .inl v else .inr v
            left_inv := fun x ↦ by rcases x with v | v <;> rfl
            right_inv := fun ⟨v, i⟩ ↦ by fin_cases i <;> rfl }
        map_rel_iff' := (bipartiteDoubleCoverIsoTensorProd G).map_rel_iff' } :=
  rfl

/-- Left-copy evaluation of `PaperLib.SimpleGraph.bipartiteDoubleCoverIsoTensorProd`. -/
@[simp, grind =]
theorem bipartiteDoubleCoverIsoTensorProd_inl (G : SimpleGraph V) (v : V) :
    bipartiteDoubleCoverIsoTensorProd G (.inl v) = (v, 0) :=
  rfl

/-- Right-copy evaluation of `PaperLib.SimpleGraph.bipartiteDoubleCoverIsoTensorProd`. -/
@[simp, grind =]
theorem bipartiteDoubleCoverIsoTensorProd_inr (G : SimpleGraph V) (v : V) :
    bipartiteDoubleCoverIsoTensorProd G (.inr v) = (v, 1) :=
  rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.bipartiteDoubleCoverIsoTensorProd`. -/
@[simp, grind =]
theorem bipartiteDoubleCoverIsoTensorProd_symm_apply (G : SimpleGraph V) (p : V × Fin 2) :
    (bipartiteDoubleCoverIsoTensorProd G).symm p = if p.2 = 0 then .inl p.1 else .inr p.1 :=
  rfl

/-- Every vertex `.inl v` or `.inr v` in `G.bipartiteDoubleCover` has degree equal to
`G.degree v`. -/
theorem degree_bipartiteDoubleCover {G : SimpleGraph V} [G.LocallyFinite]
    [G.bipartiteDoubleCover.LocallyFinite] (x : V ⊕ V) :
    G.bipartiteDoubleCover.degree x = G.degree (Sum.elim id id x) := by
  rcases x with v | v
  · rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ ↦
          match y, hy with
          | .inr w, hy => ⟨w, hy⟩
          | .inl _, hy => False.elim (by simp at hy)
        invFun := fun ⟨w, hw⟩ ↦ ⟨.inr w, hw⟩
        left_inv := fun ⟨y, hy⟩ ↦ by rcases y with w | w <;> [exact False.elim (by simp at hy); rfl]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  · rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ ↦
          match y, hy with
          | .inl w, hy => ⟨w, hy⟩
          | .inr _, hy => False.elim (by simp at hy)
        invFun := fun ⟨w, hw⟩ ↦ ⟨.inl w, hw⟩
        left_inv := fun ⟨y, hy⟩ ↦ by rcases y with w | w <;> [rfl; exact False.elim (by simp at hy)]
        right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- If `G` is `d`-regular, then `G.bipartiteDoubleCover` is `d`-regular. -/
theorem IsRegularOfDegree.onBipartiteDoubleCover {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hG : G.IsRegularOfDegree d) [G.bipartiteDoubleCover.LocallyFinite] :
    G.bipartiteDoubleCover.IsRegularOfDegree d := fun x ↦ by
  rw [degree_bipartiteDoubleCover, hG]

private lemma indepDoubleCover_bijection [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial =
      by
        classical
        exact ∑ p ∈ ((Finset.univ : Finset V).powerset ×ˢ
          (Finset.univ : Finset V).powerset).filter
          (fun p : Finset V × Finset V ↦ IsIndepBetween G (p.1 : Set V) (p.2 : Set V)),
          lam ^ (p.1.card + p.2.card) := by
  classical
  rw [aeval_independencePolynomial_eq_sum_filter]
  refine (Finset.sum_bij (fun (p : Finset V × Finset V) _ ↦ p.1.disjSum p.2)
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨A, B⟩ hp
    have hAB := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro x hx y hy _ hadj
    rcases x with u | u <;> rcases y with v | v
    · simp at hadj
    · have hu : u ∈ (A : Set V) := by simpa [Finset.mem_disjSum] using hx
      have hv : v ∈ (B : Set V) := by simpa [Finset.mem_disjSum] using hy
      exact hAB hu hv hadj
    · have hu : u ∈ (B : Set V) := by simpa [Finset.mem_disjSum] using hx
      have hv : v ∈ (A : Set V) := by simpa [Finset.mem_disjSum] using hy
      exact hAB hv hu hadj.symm
    · simp at hadj
  · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ heq
    ext v
    · simpa using Finset.ext_iff.mp heq (.inl v)
    · simpa using Finset.ext_iff.mp heq (.inr v)
  · intro I hI
    have hInd := (Finset.mem_filter.mp hI).2
    let A : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ I
    let B : Finset V := Finset.univ.filter fun v ↦ Sum.inr v ∈ I
    refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
       Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩, ?_⟩
    · intro a b ha hb hadj
      simp only [A, B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hInd ha hb (by simp) hadj
    · ext x
      rcases x with v | v <;> simp [A, B]
  · rintro ⟨A, B⟩ _
    rw [Finset.card_disjSum]

private lemma sq_aeval_independencePolynomial_eq_sum_bipartiteIndepPair [Fintype V]
    (G : SimpleGraph V) (lam : ℝ) :
    (Polynomial.aeval lam G.independencePolynomial) ^ 2 =
      by
        classical
        exact ∑ p ∈ ((Finset.univ : Finset V).powerset ×ˢ
          (Finset.univ : Finset V).powerset).filter
          (fun p : Finset V × Finset V ↦ IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)),
          lam ^ (p.1.card + p.2.card) := by
  classical
  rw [sq, aeval_independencePolynomial_eq_sum_filter, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ bipartitePairSwap G p) ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
    have hA_ind := (Finset.mem_filter.mp hA).2
    have hB_ind := (Finset.mem_filter.mp hB).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
      (Finset.subset_univ _), Finset.mem_powerset.mpr (Finset.subset_univ _)⟩,
      isBipartiteIndepPair_bipartitePairSwap hA_ind hB_ind⟩
  · intro p₁ _ p₂ _ heq
    simpa using congrArg (bipartitePairSwap G) heq
  · intro q hq
    have hqJ := (Finset.mem_filter.mp hq).2
    obtain ⟨h1, h2⟩ := isIndepSet_bipartitePairSwap_of_isBipartiteIndepPair hqJ
    exact ⟨bipartitePairSwap G q, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h2⟩⟩,
      bipartitePairSwap_bipartitePairSwap G q⟩
  · rintro ⟨A, B⟩ _
    rw [← pow_add, card_bipartitePairSwap G (A, B)]

/-- **Zhao's Bipartite Double Cover Inequality**: for any finite graph `G` and any fugacity
`0 ≤ lam`,
`(Polynomial.aeval lam G.independencePolynomial) ^ 2 ≤`
`Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial`. -/
theorem sq_aeval_independencePolynomial_le_bipartiteDoubleCover [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Polynomial.aeval lam G.independencePolynomial) ^ 2 ≤
      Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial := by
  classical
  rw [sq_aeval_independencePolynomial_eq_sum_bipartiteIndepPair G lam,
    indepDoubleCover_bijection G lam]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ pow_nonneg hlam _)
  rcases Finset.mem_filter.mp hp with ⟨hmem, hJ⟩
  exact Finset.mem_filter.mpr ⟨hmem, hJ.1⟩

/-- Unweighted specialization ($\lambda = 1$): for every finite graph `G`,
`G.merrifieldSimmonsIndex ^ 2 ≤ G.bipartiteDoubleCover.merrifieldSimmonsIndex`. -/
theorem sq_merrifieldSimmonsIndex_le_bipartiteDoubleCover [Fintype V] (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex ^ 2 ≤ G.bipartiteDoubleCover.merrifieldSimmonsIndex := by
  have h := sq_aeval_independencePolynomial_le_bipartiteDoubleCover G zero_le_one
  rw [aeval_one_independencePolynomial, aeval_one_independencePolynomial] at h
  exact_mod_cast h

private lemma isBipartite_induce_univ_iff {G : SimpleGraph V} :
    (G.induce Set.univ).IsBipartite ↔ G.IsBipartite := by
  refine ⟨fun ⟨c⟩ ↦ ⟨Coloring.mk (fun v ↦ c ⟨v, trivial⟩) fun hadj ↦ c.valid hadj⟩,
    fun ⟨c⟩ ↦ ⟨c.comp (Embedding.induce Set.univ).toHom⟩⟩

private noncomputable def bipartiteDoubleCoverIsoSumAux {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.bipartiteDoubleCover ≃g G ⊕g G := by
  classical
  have hbip_univ : (G.induce Set.univ).IsBipartite := isBipartite_induce_univ_iff.mpr hG
  let P₁ : Set V := chosenBipartitionLeft G Set.univ
  obtain ⟨hP₁, hP₂⟩ := isIndepSet_chosenBipartition hbip_univ
  rw [isIndepSet_iff_isIndepBetween_self] at hP₁ hP₂
  exact
    { toEquiv :=
        { toFun := fun x ↦
            match x with
            | .inl v => if v ∈ P₁ then .inl v else .inr v
            | .inr v => if v ∈ P₁ then .inr v else .inl v
          invFun := fun x ↦
            match x with
            | .inl v => if v ∈ P₁ then .inl v else .inr v
            | .inr v => if v ∈ P₁ then .inr v else .inl v
          left_inv := fun x ↦ by rcases x with v | v <;> by_cases hv : v ∈ P₁ <;> simp [hv]
          right_inv := fun x ↦ by rcases x with v | v <;> by_cases hv : v ∈ P₁ <;> simp [hv] }
      map_rel_iff' := by
        rintro (u | u) (v | v) <;> dsimp only [Equiv.coe_fn_mk] <;>
          by_cases hu : u ∈ P₁ <;> by_cases hv : v ∈ P₁ <;>
          simp only [hu, hv, ↓reduceIte, sum_adj, bipartiteDoubleCover] <;>
          first
          | exact iff_of_false (hP₁ hu hv) id
          | exact iff_of_false (hP₂ ⟨trivial, hu⟩ ⟨trivial, hv⟩) id
          | exact iff_of_false id (hP₁ hu hv)
          | exact iff_of_false id (hP₂ ⟨trivial, hu⟩ ⟨trivial, hv⟩) }

/-- When `G` is bipartite, `G.bipartiteDoubleCover` is isomorphic as a graph to `G ⊕g G`. -/
theorem nonempty_bipartiteDoubleCover_iso_sum {G : SimpleGraph V} (hG : G.IsBipartite) :
    Nonempty (G.bipartiteDoubleCover ≃g G ⊕g G) :=
  ⟨bipartiteDoubleCoverIsoSumAux hG⟩

/-- Exact equality characterization: for any finite graph `G` and any strictly positive fugacity
`0 < lam`,
`(Polynomial.aeval lam G.independencePolynomial) ^ 2 =`
`Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial` holds iff `G` is bipartite. -/
theorem sq_aeval_independencePolynomial_eq_bipartiteDoubleCover_iff [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) :
    (Polynomial.aeval lam G.independencePolynomial) ^ 2 =
      Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial ↔ G.IsBipartite := by
  classical
  constructor
  · intro heq
    by_contra hnotbip
    rw [sq_aeval_independencePolynomial_eq_sum_bipartiteIndepPair G lam,
      indepDoubleCover_bijection G lam] at heq
    set S_J := ((Finset.univ : Finset V).powerset ×ˢ (Finset.univ : Finset V).powerset).filter
      fun p : Finset V × Finset V ↦ IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)
    set S_all := ((Finset.univ : Finset V).powerset ×ˢ (Finset.univ : Finset V).powerset).filter
      fun p : Finset V × Finset V ↦ IsIndepBetween G (p.1 : Set V) (p.2 : Set V)
    have hsub : S_J ⊆ S_all := fun p hp ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have hp₀_all : (Finset.univ, (∅ : Finset V)) ∈ S_all := by
      simp [S_all]
    have hp₀_notJ : (Finset.univ, (∅ : Finset V)) ∉ S_J := by
      simp only [S_J, Finset.mem_filter, not_and]
      rintro _ ⟨_, hbip_univ⟩
      apply hnotbip
      have huniv : ((Finset.univ : Finset V) : Set V) ∪ ((∅ : Finset V) : Set V) = Set.univ := by
        simp
      rw [huniv] at hbip_univ
      exact isBipartite_induce_univ_iff.mp hbip_univ
    have hlt : ∑ p ∈ S_J, lam ^ (p.1.card + p.2.card) <
        ∑ p ∈ S_all, lam ^ (p.1.card + p.2.card) :=
      Finset.sum_lt_sum_of_subset hsub hp₀_all hp₀_notJ (pow_pos hlam _)
        (fun _ _ _ ↦ pow_nonneg hlam.le _)
    exact hlt.ne heq
  · intro hG
    rw [(bipartiteDoubleCoverIsoSumAux hG).independencePolynomial_eq, independencePolynomial_sum,
      map_mul, sq]

/-- Unweighted equality characterization:
`G.merrifieldSimmonsIndex ^ 2 = G.bipartiteDoubleCover.merrifieldSimmonsIndex` iff `G` is
bipartite. -/
theorem sq_merrifieldSimmonsIndex_eq_bipartiteDoubleCover_iff [Fintype V] (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex ^ 2 =
      G.bipartiteDoubleCover.merrifieldSimmonsIndex ↔ G.IsBipartite := by
  rw [← sq_aeval_independencePolynomial_eq_bipartiteDoubleCover_iff G zero_lt_one,
    aeval_one_independencePolynomial, aeval_one_independencePolynomial]
  norm_cast

/-- Nontrivial strictness witness on $K_3$ (`⊤ : SimpleGraph (Fin 3)`): $K_3$ is non-bipartite and
satisfies $i(K_3)^2 = 16 < i(K_3 \times K_2)$. -/
private theorem strict_sq_merrifieldSimmonsIndex_lt_bipartiteDoubleCover_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex ^ 2 = 16 ∧
      16 < (⊤ : SimpleGraph (Fin 3)).bipartiteDoubleCover.merrifieldSimmonsIndex := by
  have h16 : (⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex ^ 2 = 16 := by simp
  refine ⟨h16, ?_⟩
  have hle := sq_merrifieldSimmonsIndex_le_bipartiteDoubleCover (⊤ : SimpleGraph (Fin 3))
  rw [h16] at hle
  have hne : 16 ≠ (⊤ : SimpleGraph (Fin 3)).bipartiteDoubleCover.merrifieldSimmonsIndex := by
    rw [← h16, ne_eq, sq_merrifieldSimmonsIndex_eq_bipartiteDoubleCover_iff]
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by decide)
    have h12 : c 1 ≠ c 2 := c.valid (by decide)
    have h02 : c 0 ≠ c 2 := c.valid (by decide)
    revert h01 h12 h02
    rcases c 0 with _ | ⟨_ | _⟩ <;> rcases c 1 with _ | ⟨_ | _⟩ <;>
      rcases c 2 with _ | ⟨_ | _⟩ <;> omega
  exact lt_of_le_of_ne hle hne

end BipartiteDoubleCover

end PaperLib.SimpleGraph
