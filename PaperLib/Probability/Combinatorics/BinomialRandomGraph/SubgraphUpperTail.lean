module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphVariance

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Higher Central Moments and Polynomial Upper Tails for Subgraph Copy Counts in `G(V, p)`

This module complements `PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphVariance`
by establishing the Janson–Łuczak–Ruciński $2q$-th central moment bound and the resulting
polynomial upper-tail concentration inequality for unlabeled subgraph copy counts `G.copyCount F`
under Mathlib's binomial random graph measure `G(V, p)` (`SimpleGraph.binomialRandom V p`) in the
super-threshold regime `1 ≤ subgraphPhi F (Fintype.card V) (p : ℝ)`:

1. **Structural subgraph-tuple moment constants**:
   the edge-coupled partition constant `SimpleGraph.subgraphMomentConst F q` and its expected-count
   variant `SimpleGraph.subgraphMomentIntegralConst F q`, depending solely on `F` and `q` (with
   `1 ≤ subgraphMomentConst F q` and positivity when `F.edgeSet.Nonempty`).
2. **Higher central moment bounds**:
   expansion of `(G.copyCount F - 𝔼[copyCount F]) ^ (2 * q)` over `copySubgraphs V F` via the
   `setBer(Sym2.diagSetᶜ, p)` pushforward bridge, zero-expectation decoupling of edge-isolated
   tuples via `ProbabilityTheory.indepFun_inter_setBernoulli`, grouping edge-coupled tuples by
   vertex-coincidence quotient `Setoid (Fin (2 * q) × W)`, and component-by-component subgraph
   intersection induction proving
   $\mathbb{E}[(X_F - \mathbb{E}[X_F])^{2 q}] \le C_{F, q}\,\Psi_F(|V|, p)^{2 q} / \Phi_F(|V|, p)^q$
   (`SimpleGraph.centralMoment_copyCount_binomialRandom_le`) and its $\mathbb{E}[X_F]^{2 q}$ form
   (`SimpleGraph.centralMoment_copyCount_binomialRandom_le_integral_pow`).
3. **Polynomial upper-tail inequality and witness**:
   Markov's inequality applied to the $2q$-th central moment yielding
   $\mathbb{G}(V, p)(|X_F - \mathbb{E}[X_F]| \ge \eta\,\mathbb{E}[X_F]) \le
   C'_{F, q} / (\eta^{2 q}\,\Phi_F(|V|, p)^q)$
   (`SimpleGraph.binomialRandom_real_abs_copyCount_sub_integral_ge_le` and existential form
   `SimpleGraph.exists_binomialRandom_real_abs_copyCount_sub_integral_ge_le`), together with a
   concrete `[Nontrivial]` witness on `completeGraph (Fin 3)` and `Fin 6` at `p = 1 / 2`, `q = 1`.

## Main declarations

- `SimpleGraph.subgraphMomentConst`, `SimpleGraph.subgraphMomentConst_def`,
  `SimpleGraph.subgraphMomentConst_nonneg`, `SimpleGraph.subgraphMomentConst_pos`,
  `SimpleGraph.one_le_subgraphMomentConst`.
- `SimpleGraph.subgraphMomentIntegralConst`, `SimpleGraph.subgraphMomentIntegralConst_def`,
  `SimpleGraph.subgraphMomentIntegralConst_nonneg`, `SimpleGraph.subgraphMomentIntegralConst_pos`.
- `SimpleGraph.centralMoment_copyCount_binomialRandom_le`,
  `SimpleGraph.centralMoment_copyCount_binomialRandom_le_integral_pow`,
  `SimpleGraph.binomialRandom_real_abs_copyCount_sub_integral_ge_le`,
  `SimpleGraph.exists_binomialRandom_real_abs_copyCount_sub_integral_ge_le`,
  `SimpleGraph.exists_nontrivial_subgraphUpperTail_fin_three_witness`.

## References

* Mindaugas Bloznelis, Joona Karjalainen, Lasse Leskelä, *Normal and stable approximation to
  subgraph counts in superpositions of Bernoulli random graphs*, arXiv:2107.02683 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Moment Constants `subgraphMomentConst` and `subgraphMomentIntegralConst` -/

section MomentConstants

private lemma finite_setoid_of_finite (α : Type*) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun S : Setoid α ↦ S.r) fun _ _ h ↦
    Setoid.ext fun x y ↦ iff_of_eq (congrFun (congrFun h x) y)

private lemma two_le_natCard_of_edgeSet_nonempty {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) : 2 ≤ Nat.card W := by
  obtain ⟨e, he⟩ := hF
  induction e using Sym2.ind with | _ u v =>
  have hadj : F.Adj u v := (mem_edgeSet _).mp he
  have hsub : ({u, v} : Set W) ⊆ Set.univ := Set.subset_univ _
  simpa [Set.ncard_univ] using (Set.ncard_pair hadj.ne).symm.trans_le
    (Set.ncard_le_ncard hsub (Set.toFinite _))

private lemma nonempty_validMomentSetoid {W : Type*} {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (q : ℕ) :
    Nonempty {S : Setoid (Fin (2 * q) × W) //
      (∀ i u v, S.r (i, u) (i, v) → u = v) ∧
      (∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
        ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
          S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))} := by
  let S₀ : Setoid (Fin (2 * q) × W) := Setoid.ker Prod.snd
  refine ⟨S₀, fun i u v h ↦ h, fun i ↦ ?_⟩
  obtain ⟨e, he⟩ := hF
  induction e using Sym2.ind with | _ u v =>
  have hadj : F.Adj u v := (mem_edgeSet _).mp he
  have hi := i.isLt
  have h2q : 2 ≤ 2 * q := by omega
  let j : Fin (2 * q) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : j ≠ i := by
    intro hji
    have hv := congrArg Fin.val hji
    dsimp only [j] at hv
    split_ifs at hv <;> simp at hv <;> omega
  exact ⟨j, hne, u, v, u, v, hadj, hadj, rfl, rfl⟩

/-- Combinatorial constant $C_{F, q} = 2^{2 q} |\mathcal{S}_{F, q}|$ in the $2q$-th central moment
bound for `G.copyCount F`, counting edge-coupled vertex-coincidence partitions of `Fin (2 * q) × W`.
-/
noncomputable def subgraphMomentConst {W : Type*} (F : SimpleGraph W) (q : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * q) *
    (Nat.card {S : Setoid (Fin (2 * q) × W) //
      (∀ i u v, S.r (i, u) (i, v) → u = v) ∧
      (∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
        ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
          S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))} : ℝ)

/-- Definitional unfolding of `SimpleGraph.subgraphMomentConst`. -/
theorem subgraphMomentConst_def {W : Type*} (F : SimpleGraph W) (q : ℕ) :
    subgraphMomentConst F q = (2 : ℝ) ^ (2 * q) *
      (Nat.card {S : Setoid (Fin (2 * q) × W) //
        (∀ i u v, S.r (i, u) (i, v) → u = v) ∧
        (∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
          ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
            S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))} : ℝ) := rfl

/-- Nonnegativity of `SimpleGraph.subgraphMomentConst`. -/
theorem subgraphMomentConst_nonneg {W : Type*} (F : SimpleGraph W) (q : ℕ) :
    0 ≤ subgraphMomentConst F q := by
  rw [subgraphMomentConst_def]; positivity

/-- Whenever `F.edgeSet.Nonempty`, `1 ≤ SimpleGraph.subgraphMomentConst F q`. -/
theorem one_le_subgraphMomentConst {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (q : ℕ) : 1 ≤ subgraphMomentConst F q := by
  have hfinS : Finite (Setoid (Fin (2 * q) × W)) := finite_setoid_of_finite _
  have hne := nonempty_validMomentSetoid hF q
  have h1 : 1 ≤ Nat.card {S : Setoid (Fin (2 * q) × W) //
      (∀ i u v, S.r (i, u) (i, v) → u = v) ∧
      (∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
        ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
          S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))} :=
    Nat.card_pos_iff.mpr ⟨hne, Subtype.finite⟩
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q) := by exact_mod_cast Nat.one_le_pow (2 * q) 2 (by decide)
  rw [subgraphMomentConst_def]
  exact one_le_mul_of_one_le_of_one_le h2 (by exact_mod_cast h1)

/-- Strict positivity of `SimpleGraph.subgraphMomentConst` whenever `F.edgeSet.Nonempty`. -/
theorem subgraphMomentConst_pos {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (q : ℕ) : 0 < subgraphMomentConst F q :=
  lt_of_lt_of_le zero_lt_one (one_le_subgraphMomentConst hF q)

/-- Constant $C'_{F, q}$ for the $\mathbb{E}[X_F]^{2 q} / \Phi_F^q$ form of the $2q$-th central
moment and polynomial upper-tail bounds. -/
noncomputable def subgraphMomentIntegralConst {W : Type*}
    (F : SimpleGraph W) (q : ℕ) : ℝ :=
  subgraphMomentConst F q *
    ((Nat.card W : ℝ) ^ Nat.card W * (Nat.card (F ≃g F) : ℝ)) ^ (2 * q)

/-- Definitional unfolding of `SimpleGraph.subgraphMomentIntegralConst`. -/
theorem subgraphMomentIntegralConst_def {W : Type*} (F : SimpleGraph W) (q : ℕ) :
    subgraphMomentIntegralConst F q = subgraphMomentConst F q *
      ((Nat.card W : ℝ) ^ Nat.card W * (Nat.card (F ≃g F) : ℝ)) ^ (2 * q) := rfl

/-- Nonnegativity of `SimpleGraph.subgraphMomentIntegralConst`. -/
theorem subgraphMomentIntegralConst_nonneg {W : Type*} (F : SimpleGraph W) (q : ℕ) :
    0 ≤ subgraphMomentIntegralConst F q := by
  rw [subgraphMomentIntegralConst_def]
  exact mul_nonneg (subgraphMomentConst_nonneg F q) (by positivity)

/-- Whenever `F.edgeSet.Nonempty`, `1 ≤ SimpleGraph.subgraphMomentIntegralConst F q`. -/
theorem one_le_subgraphMomentIntegralConst {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (q : ℕ) : 1 ≤ subgraphMomentIntegralConst F q := by
  have hW : 2 ≤ Nat.card W := two_le_natCard_of_edgeSet_nonempty hF
  have haut : 1 ≤ Nat.card (F ≃g F) := card_aut_pos F
  have h1 : (1 : ℝ) ≤ (Nat.card W : ℝ) ^ Nat.card W * (Nat.card (F ≃g F) : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Nat.card W)))
      (by exact_mod_cast haut)
  rw [subgraphMomentIntegralConst_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_subgraphMomentConst hF q) (one_le_pow₀ h1)

/-- Strict positivity of `SimpleGraph.subgraphMomentIntegralConst` when `F.edgeSet.Nonempty`. -/
theorem subgraphMomentIntegralConst_pos {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (q : ℕ) : 0 < subgraphMomentIntegralConst F q :=
  lt_of_lt_of_le zero_lt_one (one_le_subgraphMomentIntegralConst hF q)

end MomentConstants

/-! ### 2. Set-Bernoulli Expansion, Decoupling, and Pointwise Tuple Bound -/

section SetBernoulliExpansion

private lemma iso_ncard_edgeSet_eq {W₁ W₂ : Type*}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) :
    F₁.edgeSet.ncard = F₂.edgeSet.ncard := by
  rw [← (by
    ext s; induction s using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, mem_edgeSet]
    refine ⟨fun ⟨t, ht, hmap⟩ ↦ ?_, fun h ↦ ⟨s(e.symm a, e.symm b),
      e.symm.map_rel_iff.mpr h, by simp⟩⟩
    induction t using Sym2.ind with | _ u v =>
    rcases (by simpa using hmap : (e u = a ∧ e v = b) ∨ (e u = b ∧ e v = a)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact e.map_rel_iff.mpr ht; exact (e.map_rel_iff.mpr ht).symm] :
    Sym2.map e '' F₁.edgeSet = F₂.edgeSet),
    Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma ncard_edgeSet_subgraph_coe {W : Type*} {F : SimpleGraph W} (H : F.Subgraph) :
    H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Subgraph.image_coe_edgeSet_coe H,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private lemma subgraphEdgeFinset_subset_compl_diagSet {V : Type*} [Finite V]
    (F' : (⊤ : SimpleGraph V).Subgraph) :
    (subgraphEdgeFinset F' : Set (Sym2 V)) ⊆ (Sym2.diagSetᶜ : Set (Sym2 V)) := by
  rw [coe_subgraphEdgeFinset, ← edgeSet_top]; exact Subgraph.edgeSet_subset F'

private lemma card_subgraphEdgeFinset_of_mem {V W : Type*} [Fintype V]
    {F : SimpleGraph W} {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) :
    #(subgraphEdgeFinset F') = F.edgeSet.ncard := by
  obtain ⟨e⟩ := mem_copySubgraphs.mp hF'
  rw [← Set.ncard_coe_finset, coe_subgraphEdgeFinset, ← ncard_edgeSet_subgraph_coe F',
    iso_ncard_edgeSet_eq e]

private lemma fromEdgeSet_copyCount_eq_jansonCount {V W : Type*} [Fintype V] (F : SimpleGraph W)
    (S : Set (Sym2 V)) :
    ((fromEdgeSet S).copyCount F : ℝ) = jansonCount (copySubgraphs V F) subgraphEdgeFinset S := by
  rw [copyCount_eq_jansonCount, jansonCount_def, jansonCount_def]
  refine Finset.sum_congr rfl fun F' _ ↦ ?_
  have hiff : (subgraphEdgeFinset F' : Set (Sym2 V)) ⊆ (fromEdgeSet S).edgeSet ↔
      (subgraphEdgeFinset F' : Set (Sym2 V)) ⊆ S := by
    rw [edgeSet_fromEdgeSet]; exact ⟨fun h ↦ h.trans Set.sdiff_subset,
      fun h e he ↦ ⟨h he, subgraphEdgeFinset_subset_compl_diagSet F' he⟩⟩
  rw [subsetIndicator_def, subsetIndicator_def]; split_ifs with h1 h2 <;> simp_all

private noncomputable def copyIsoOfMem {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) : F ≃g F'.coe :=
  Classical.choice (mem_copySubgraphs.mp hF')

private noncomputable def copyEmbeddingOfMem {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) : W ↪ V :=
  ⟨fun w ↦ (copyIsoOfMem hF' w).val, fun _ _ h ↦ (copyIsoOfMem hF').injective (Subtype.ext h)⟩

private lemma copyEmbeddingOfMem_apply {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) (w : W) :
    copyEmbeddingOfMem hF' w = (copyIsoOfMem hF' w).val := rfl

private lemma range_copyEmbeddingOfMem {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) :
    Set.range (copyEmbeddingOfMem hF') = F'.verts := by
  ext v; refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ (copyIsoOfMem hF' w).property,
    fun hv ↦ ⟨(copyIsoOfMem hF').symm ⟨v, hv⟩, by rw [copyEmbeddingOfMem_apply]; simp⟩⟩

private lemma copyEmbeddingOfMem_adj_iff {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) (u v : W) :
    F.Adj u v ↔ F'.Adj (copyEmbeddingOfMem hF' u) (copyEmbeddingOfMem hF' v) :=
  (copyIsoOfMem hF').map_rel_iff.symm

private lemma copyEmbeddingOfMem_adj_imp {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F'₁ F'₂ : (⊤ : SimpleGraph V).Subgraph} (h₁ : F'₁ ∈ copySubgraphs V F)
    (h₂ : F'₂ ∈ copySubgraphs V F) (heq : copyEmbeddingOfMem h₁ = copyEmbeddingOfMem h₂)
    {a b : V} (hab : F'₁.Adj a b) : F'₂.Adj a b := by
  let u := (copyIsoOfMem h₁).symm ⟨a, F'₁.edge_vert hab⟩
  let v := (copyIsoOfMem h₁).symm ⟨b, F'₁.edge_vert (F'₁.adj_symm hab)⟩
  have hu : copyEmbeddingOfMem h₁ u = a := by rw [copyEmbeddingOfMem_apply]; simp [u]
  have hv : copyEmbeddingOfMem h₁ v = b := by rw [copyEmbeddingOfMem_apply]; simp [v]
  simpa [← heq, hu, hv] using (copyEmbeddingOfMem_adj_iff h₂ u v).mp
    ((copyEmbeddingOfMem_adj_iff h₁ u v).mpr (by rwa [hu, hv]))

private lemma copyEmbeddingOfMem_injective {V W : Type*} [Fintype V] {F : SimpleGraph W} :
    ∀ {F'₁ F'₂ : (⊤ : SimpleGraph V).Subgraph} (h₁ : F'₁ ∈ copySubgraphs V F)
      (h₂ : F'₂ ∈ copySubgraphs V F),
      copyEmbeddingOfMem h₁ = copyEmbeddingOfMem h₂ → F'₁ = F'₂ := fun h₁ h₂ heq ↦
  Subgraph.ext (by rw [← range_copyEmbeddingOfMem h₁, ← range_copyEmbeddingOfMem h₂, heq])
    (funext fun _ ↦ funext fun _ ↦ propext ⟨copyEmbeddingOfMem_adj_imp h₁ h₂ heq,
      copyEmbeddingOfMem_adj_imp h₂ h₁ heq.symm⟩)

private lemma prod_subsetIndicator_eq {ι α : Type*} [DecidableEq ι] (T : Finset α)
    (B : α → Finset ι) (S : Set ι) :
    ∏ i ∈ T, subsetIndicator (B i) S = subsetIndicator (T.biUnion B) S := by
  by_cases hsub : ((T.biUnion B : Finset ι) : Set ι) ⊆ S
  · rw [subsetIndicator_of_subset hsub]
    refine Finset.prod_eq_one fun i hi ↦ subsetIndicator_of_subset ?_
    exact (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem B hi)).trans hsub
  · rw [subsetIndicator_of_not_subset hsub]
    obtain ⟨e, he, heS⟩ := Set.not_subset.mp hsub
    obtain ⟨i, hiT, hei⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
    refine Finset.prod_eq_zero hiT (subsetIndicator_of_not_subset fun hBi ↦ heS (hBi hei))

private lemma integral_centered_prod_eq_zero_of_disjoint {V W : Type*} [Fintype V]
    (p : unitInterval) {F : SimpleGraph W} {q : ℕ}
    (g : Fin (2 * q) → copySubgraphs V F) {i : Fin (2 * q)}
    (hdisj : ∀ j : Fin (2 * q), j ≠ i →
      Disjoint (subgraphEdgeFinset (g i).val) (subgraphEdgeFinset (g j).val)) :
    ∫ S, (∏ k : Fin (2 * q),
      (subsetIndicator (subgraphEdgeFinset (g k).val) S - (p : ℝ) ^ F.edgeSet.ncard))
      ∂setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p) = 0 := by
  classical
  let μ := setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p)
  let B := subgraphEdgeFinset (V := V)
  let Y : (⊤ : SimpleGraph V).Subgraph → Set (Sym2 V) → ℝ :=
    fun F' S ↦ subsetIndicator (B F') S - (p : ℝ) ^ F.edgeSet.ncard
  let v₁ : Set (Sym2 V) := (B (g i).val : Set (Sym2 V))
  let v₂ : Set (Sym2 V) := ⋃ j ∈ Finset.univ.erase i, (B (g j).val : Set (Sym2 V))
  have hv : Disjoint v₁ v₂ := by
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    exact Finset.disjoint_coe.mpr (hdisj j (Finset.mem_erase.mp hj).1)
  have hind := indepFun_inter_setBernoulli (Sym2.diagSetᶜ : Set (Sym2 V)) p hv
  let φ₁ : Set (Sym2 V) → ℝ := fun T ↦ Y (g i).val T
  let φ₂ : Set (Sym2 V) → ℝ := fun T ↦ ∏ j ∈ Finset.univ.erase i, Y (g j).val T
  have hm₁ : Measurable φ₁ := (measurable_subsetIndicator _).sub measurable_const
  have hm₂ : Measurable φ₂ :=
    Finset.measurable_prod _ fun j _ ↦ (measurable_subsetIndicator _).sub measurable_const
  have hcomp₁ : (fun S ↦ Y (g i).val S) = φ₁ ∘ fun S ↦ S ∩ v₁ := by
    ext S; dsimp only [Function.comp_apply, φ₁, Y]
    by_cases hsub : (B (g i).val : Set (Sym2 V)) ⊆ S
    · have hsub' : (B (g i).val : Set (Sym2 V)) ⊆ S ∩ v₁ :=
        Set.subset_inter hsub Set.Subset.rfl
      rw [subsetIndicator_of_subset hsub, subsetIndicator_of_subset hsub']
    · have hsub' : ¬ (B (g i).val : Set (Sym2 V)) ⊆ S ∩ v₁ :=
        fun h ↦ hsub (h.trans Set.inter_subset_left)
      rw [subsetIndicator_of_not_subset hsub, subsetIndicator_of_not_subset hsub']
  have hcomp₂ : (fun S ↦ ∏ j ∈ Finset.univ.erase i, Y (g j).val S) = φ₂ ∘ fun S ↦ S ∩ v₂ := by
    ext S; dsimp only [Function.comp_apply, φ₂]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjv₂ : (B (g j).val : Set (Sym2 V)) ⊆ v₂ := fun e he ↦ Set.mem_biUnion hj he
    dsimp only [Y]
    by_cases hsub : (B (g j).val : Set (Sym2 V)) ⊆ S
    · have hsub' : (B (g j).val : Set (Sym2 V)) ⊆ S ∩ v₂ := Set.subset_inter hsub hjv₂
      rw [subsetIndicator_of_subset hsub, subsetIndicator_of_subset hsub']
    · have hsub' : ¬ (B (g j).val : Set (Sym2 V)) ⊆ S ∩ v₂ :=
        fun h ↦ hsub (h.trans Set.inter_subset_left)
      rw [subsetIndicator_of_not_subset hsub, subsetIndicator_of_not_subset hsub']
  have hindY : IndepFun (fun S ↦ Y (g i).val S)
      (fun S ↦ ∏ j ∈ Finset.univ.erase i, Y (g j).val S) μ := by
    rw [hcomp₁, hcomp₂]; exact hind.comp hm₁ hm₂
  have hmY₁ : Measurable (fun S ↦ Y (g i).val S) := hm₁
  have hmY₂ : Measurable (fun S ↦ ∏ j ∈ Finset.univ.erase i, Y (g j).val S) := hm₂
  have hsplit : (fun S ↦ ∏ k : Fin (2 * q), Y (g k).val S) =
      fun S ↦ Y (g i).val S * ∏ j ∈ Finset.univ.erase i, Y (g j).val S := by
    ext S; exact (Finset.mul_prod_erase Finset.univ (fun k ↦ Y (g k).val S)
        (Finset.mem_univ i)).symm
  change ∫ S, (∏ k : Fin (2 * q), Y (g k).val S) ∂μ = 0
  rw [hsplit, hindY.integral_fun_mul_eq_mul_integral
    hmY₁.aestronglyMeasurable hmY₂.aestronglyMeasurable]
  have hzero : ∫ S, Y (g i).val S ∂μ = 0 := by
    have hint1 : Integrable (subsetIndicator (B (g i).val)) μ := by
      rw [subsetIndicator_eq_indicator,
        integrable_indicator_iff (measurableSet_subset_finset (B (g i).val))]
      exact integrableOn_const (hs := measure_ne_top _ _)
    dsimp only [Y]
    rw [integral_sub hint1 (integrable_const _),
      integral_subsetIndicator_setBernoulli p (subgraphEdgeFinset_subset_compl_diagSet (g i).val),
      integral_const, probReal_univ, one_smul, card_subgraphEdgeFinset_of_mem
          (g i).property, sub_self]
  rw [hzero, zero_mul]

private lemma abs_integral_centered_prod_le {V W : Type*} [Fintype V]
    [DecidableEq (Sym2 V)] (p : unitInterval) {F : SimpleGraph W} {q : ℕ}
    (g : Fin (2 * q) → copySubgraphs V F) :
    |∫ S, (∏ k : Fin (2 * q),
        (subsetIndicator (subgraphEdgeFinset (g k).val) S - (p : ℝ) ^ F.edgeSet.ncard))
        ∂setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p)| ≤
      (2 : ℝ) ^ (2 * q) * (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ subgraphEdgeFinset
          (g i).val) := by
  classical
  let μ := setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p)
  let B := subgraphEdgeFinset (V := V)
  let c : ℝ := (p : ℝ) ^ F.edgeSet.ncard
  have hexpand : ∀ S : Set (Sym2 V),
      (∏ k : Fin (2 * q), (subsetIndicator (B (g k).val) S - c)) =
      ∑ T : Finset (Fin (2 * q)),
        subsetIndicator (T.biUnion fun i ↦ B (g i).val) S * (-c) ^ #(Tᶜ) := fun S ↦ by
    simp_rw [sub_eq_add_neg, Fintype.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [prod_subsetIndicator_eq, Finset.prod_const]
  have hint : ∀ T : Finset (Fin (2 * q)),
      Integrable (fun S ↦ subsetIndicator (T.biUnion fun i ↦ B (g i).val) S * (-c) ^ #(Tᶜ)) μ :=
    fun T ↦ by
      have h1 : Integrable (subsetIndicator (T.biUnion fun i ↦ B (g i).val)) μ := by
        rw [subsetIndicator_eq_indicator,
          integrable_indicator_iff (measurableSet_subset_finset _)]
        exact integrableOn_const (hs := measure_ne_top _ _)
      exact h1.mul_const _
  change |∫ S, (∏ k : Fin (2 * q), (subsetIndicator (B (g k).val) S - c)) ∂μ| ≤ _
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun T _ ↦ hint T)]
  have hterm : ∀ T : Finset (Fin (2 * q)),
      |∫ S, subsetIndicator (T.biUnion fun i ↦ B (g i).val) S * (-c) ^ #(Tᶜ) ∂μ| ≤
        (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ B (g i).val) := fun T ↦ by
    have hsub_u : ((T.biUnion fun i ↦ B (g i).val : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
        Sym2.diagSetᶜ := by
      rw [Finset.coe_biUnion]
      exact Set.iUnion₂_subset fun i _ ↦ subgraphEdgeFinset_subset_compl_diagSet (g i).val
    rw [integral_mul_const, integral_subsetIndicator_setBernoulli p hsub_u, abs_mul, abs_pow,
      abs_pow, abs_neg, abs_of_nonneg p.property.1, abs_of_nonneg (pow_nonneg p.property.1 _),
      ← pow_mul, ← pow_add]
    refine pow_le_pow_of_le_one p.property.1 p.property.2 ?_
    have hsub_bi : Finset.univ.biUnion (fun i ↦ B (g i).val) ⊆
        (T.biUnion fun i ↦ B (g i).val) ∪ (Tᶜ.biUnion fun i ↦ B (g i).val) := by
      intro e he
      obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
      by_cases hiT : i ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiT, hei⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_compl.mpr hiT, hei⟩)
    have hcard_c : #(Tᶜ.biUnion fun i ↦ B (g i).val) ≤ F.edgeSet.ncard * #Tᶜ := by
      refine Finset.card_biUnion_le.trans ?_
      rw [Finset.sum_congr rfl fun i _ ↦ card_subgraphEdgeFinset_of_mem (g i).property,
        Finset.sum_const, smul_eq_mul, mul_comm]
    exact ((Finset.card_le_card hsub_bi).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left hcard_c _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun T _ ↦ hterm T).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

end SetBernoulliExpansion

/-! ### 3. Vertex-Coincidence Partitions and Structural $\Phi_F^{-q}$ Bound -/

section StructuralBound

private noncomputable def tupleSetoid {V W : Type*} [Fintype V] {F : SimpleGraph W} {q : ℕ}
    (g : Fin (2 * q) → copySubgraphs V F) : Setoid (Fin (2 * q) × W) :=
  Setoid.ker fun x ↦ copyEmbeddingOfMem (g x.1).property x.2

private noncomputable def quotientCopyVerts {W : Type*} [Fintype W] {q : ℕ}
    (S : Setoid (Fin (2 * q) × W)) (i : Fin (2 * q)) : Finset (Quotient S) :=
  by classical exact Finset.univ.image fun w : W ↦ Quotient.mk S (i, w)

private noncomputable def quotientCopyEdges {W : Type*} [Finite W] (F : SimpleGraph W) {q : ℕ}
    (S : Setoid (Fin (2 * q) × W)) (i : Fin (2 * q)) : Finset (Sym2 (Quotient S)) := by
  classical
  exact (Set.toFinite F.edgeSet).toFinset.image (Sym2.map fun w : W ↦ Quotient.mk S (i, w))

private noncomputable def quotientVertFinset {W : Type*} [Fintype W] {q : ℕ}
    (S : Setoid (Fin (2 * q) × W)) (T : Finset (Fin (2 * q))) : Finset (Quotient S) := by
  classical exact T.biUnion (quotientCopyVerts S)

private noncomputable def quotientEdgeFinset {W : Type*} [Finite W] (F : SimpleGraph W) {q : ℕ}
    (S : Setoid (Fin (2 * q) × W)) (T : Finset (Fin (2 * q))) : Finset (Sym2 (Quotient S)) := by
  classical exact T.biUnion (quotientCopyEdges F S)

private lemma quotientVertFinset_univ {W : Type*} [Fintype W] {q : ℕ}
    (S : Setoid (Fin (2 * q) × W)) :
    #(quotientVertFinset S Finset.univ) = Nat.card (Quotient S) := by
  classical
  let _ : Fintype (Quotient S) := Fintype.ofFinite (Quotient S)
  have huniv : quotientVertFinset S Finset.univ = Finset.univ := by
    ext x; simp only [quotientVertFinset, quotientCopyVerts, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and, iff_true]
    obtain ⟨⟨i, w⟩, rfl⟩ := Quotient.exists_rep x
    exact ⟨i, w, rfl⟩
  rw [huniv, Finset.card_univ, Nat.card_eq_fintype_card]

private lemma tupleSetoid_valid {V W : Type*} [Fintype V] {F : SimpleGraph W} {q : ℕ}
    (g : Fin (2 * q) → copySubgraphs V F)
    (hg : ∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
      ¬ Disjoint (subgraphEdgeFinset (g i).val) (subgraphEdgeFinset (g j).val)) :
    (∀ i u v, (tupleSetoid g).r (i, u) (i, v) → u = v) ∧
    (∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
      ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
        (tupleSetoid g).r (i, u₁) (j, u₂) ∧ (tupleSetoid g).r (i, v₁) (j, v₂)) := by
  refine ⟨fun i u v h ↦ (copyEmbeddingOfMem (g i).property).injective h, fun i ↦ ?_⟩
  obtain ⟨j, hji, hnd⟩ := hg i
  obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hnd
  induction e using Sym2.ind with | _ a b =>
  rw [mem_subgraphEdgeFinset, Subgraph.mem_edgeSet] at he1 he2
  let u₁ := (copyIsoOfMem (g i).property).symm ⟨a, (g i).val.edge_vert he1⟩
  let v₁ := (copyIsoOfMem (g i).property).symm ⟨b, (g i).val.edge_vert ((g i).val.adj_symm he1)⟩
  let u₂ := (copyIsoOfMem (g j).property).symm ⟨a, (g j).val.edge_vert he2⟩
  let v₂ := (copyIsoOfMem (g j).property).symm ⟨b, (g j).val.edge_vert ((g j).val.adj_symm he2)⟩
  have hu1 : copyEmbeddingOfMem (g i).property u₁ = a := by rw [copyEmbeddingOfMem_apply]; simp [u₁]
  have hv1 : copyEmbeddingOfMem (g i).property v₁ = b := by rw [copyEmbeddingOfMem_apply]; simp [v₁]
  have hu2 : copyEmbeddingOfMem (g j).property u₂ = a := by rw [copyEmbeddingOfMem_apply]; simp [u₂]
  have hv2 : copyEmbeddingOfMem (g j).property v₂ = b := by rw [copyEmbeddingOfMem_apply]; simp [v₂]
  refine ⟨j, hji, u₁, v₁, u₂, v₂, ?_, ?_, hu1.trans hu2.symm, hv1.trans hv2.symm⟩
  · exact (copyEmbeddingOfMem_adj_iff (g i).property u₁ v₁).mpr (by rwa [hu1, hv1])
  · exact (copyEmbeddingOfMem_adj_iff (g j).property u₂ v₂).mpr (by rwa [hu2, hv2])

private lemma card_tupleSetoid_fiber_le {V W : Type*} [Fintype V] [Finite W] {F : SimpleGraph W}
    {q : ℕ} (s : Finset (Fin (2 * q) → copySubgraphs V F))
    (S : Setoid (Fin (2 * q) × W)) [DecidableEq (Setoid (Fin (2 * q) × W))] :
    #(s.filter fun g ↦ tupleSetoid g = S) ≤ (Fintype.card V) ^ Nat.card (Quotient S) := by
  classical
  let _ : Fintype (Quotient S) := Fintype.ofFinite (Quotient S)
  let fiber := s.filter fun g ↦ tupleSetoid g = S
  let Φ : {g // g ∈ fiber} → (Quotient S → V) := fun g ↦
    Quotient.lift (fun x : Fin (2 * q) × W ↦ copyEmbeddingOfMem (g.val x.1).property x.2)
      (fun x y hxy ↦ by
        have hker : (tupleSetoid g.val).r x y := (Finset.mem_filter.mp g.property).2 ▸ hxy
        exact hker)
  have hΦ_inj : Function.Injective Φ := fun g₁ g₂ hΦ ↦ by
    apply Subtype.ext; funext i; apply Subtype.ext
    apply copyEmbeddingOfMem_injective (g₁.val i).property (g₂.val i).property
    ext w
    exact congrFun hΦ (Quotient.mk S (i, w))
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_coe, Fintype.card_fun] at hcard
  rw [Nat.card_eq_fintype_card]
  exact hcard

private lemma card_biUnion_subgraphEdgeFinset_eq {V W : Type*} [Fintype V] [Finite W]
    [DecidableEq (Sym2 V)] {F : SimpleGraph W} {q : ℕ}
    {g : Fin (2 * q) → copySubgraphs V F} {S : Setoid (Fin (2 * q) × W)}
    (hS : tupleSetoid g = S) :
    #(Finset.univ.biUnion fun i ↦ subgraphEdgeFinset (g i).val) =
      #(quotientEdgeFinset F S Finset.univ) := by
  classical
  let ψ : Quotient S → V := Quotient.lift (fun x ↦ copyEmbeddingOfMem (g x.1).property x.2)
    (fun x y hxy ↦ by rw [← hS] at hxy; exact hxy)
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    rw [Quotient.eq]
    have hker : (tupleSetoid g).r a b := hxy
    rwa [hS] at hker
  have himg_i : ∀ i : Fin (2 * q),
      (quotientCopyEdges F S i).image (Sym2.map ψ) = subgraphEdgeFinset (g i).val := fun i ↦ by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [quotientCopyEdges, Finset.mem_image, Set.Finite.mem_toFinset,
      mem_subgraphEdgeFinset, Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨e', ⟨e₀, he₀, rfl⟩, he'_eq⟩
      induction e₀ using Sym2.ind with | _ u v =>
      have huv := (copyEmbeddingOfMem_adj_iff (g i).property u v).mp he₀
      have he_eq : s(ψ (Quotient.mk S (i, u)), ψ (Quotient.mk S (i, v))) = s(a, b) := by
        simpa [Sym2.map_mk] using he'_eq
      have hu' : ψ (Quotient.mk S (i, u)) = copyEmbeddingOfMem (g i).property u := rfl
      have hv' : ψ (Quotient.mk S (i, v)) = copyEmbeddingOfMem (g i).property v := rfl
      rw [hu', hv', Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact (g i).val.adj_symm huv
    · intro hab
      let u := (copyIsoOfMem (g i).property).symm ⟨a, (g i).val.edge_vert hab⟩
      let v := (copyIsoOfMem (g i).property).symm ⟨b, (g i).val.edge_vert ((g i).val.adj_symm hab)⟩
      have hu : copyEmbeddingOfMem (g i).property u = a := by
          rw [copyEmbeddingOfMem_apply]; simp [u]
      have hv : copyEmbeddingOfMem (g i).property v = b := by
          rw [copyEmbeddingOfMem_apply]; simp [v]
      refine ⟨Sym2.map (fun w ↦ Quotient.mk S (i, w)) s(u, v),
        ⟨s(u, v), (copyEmbeddingOfMem_adj_iff (g i).property u v).mpr (by rwa [hu, hv]), rfl⟩, ?_⟩
      change s(copyEmbeddingOfMem (g i).property u, copyEmbeddingOfMem (g i).property v) = s(a, b)
      rw [hu, hv]
  have himg_all : (quotientEdgeFinset F S Finset.univ).image (Sym2.map ψ) =
      Finset.univ.biUnion fun i ↦ subgraphEdgeFinset (g i).val := by
    rw [quotientEdgeFinset, Finset.biUnion_image]
    exact Finset.biUnion_congr rfl fun i _ ↦ himg_i i
  rw [← himg_all, Finset.card_image_of_injective _ (Sym2.map.injective hψ_inj)]

private lemma quotientCopyVerts_card {W : Type*} [Fintype W] {q : ℕ}
    {S : Setoid (Fin (2 * q) × W)}
    (hS1 : ∀ i u v, S.r (i, u) (i, v) → u = v) (i : Fin (2 * q)) :
    #(quotientCopyVerts S i) = Fintype.card W := by
  classical
  have hinj : Function.Injective (fun w : W ↦ Quotient.mk S (i, w)) := fun u v h ↦
    hS1 i u v (Quotient.eq.mp h)
  rw [quotientCopyVerts, Finset.card_image_of_injective _ hinj, Finset.card_univ]

private lemma quotientCopyEdges_card {W : Type*} [Finite W] (F : SimpleGraph W) {q : ℕ}
    {S : Setoid (Fin (2 * q) × W)} (hS1 : ∀ i u v, S.r (i, u) (i, v) → u = v) (i : Fin (2 * q)) :
    #(quotientCopyEdges F S i) = F.edgeSet.ncard := by
  classical
  have hinj : Function.Injective (fun w : W ↦ Quotient.mk S (i, w)) := fun u v h ↦
    hS1 i u v (Quotient.eq.mp h)
  rw [quotientCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective hinj),
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma quotientCopyEdges_not_disjoint_of_coupled {W : Type*} [Finite W]
    {F : SimpleGraph W} {q : ℕ} {S : Setoid (Fin (2 * q) × W)} {i j : Fin (2 * q)}
    (hcoupl : ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
      S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂)) :
    ¬ Disjoint (quotientCopyEdges F S i) (quotientCopyEdges F S j) := by
  classical
  obtain ⟨u₁, v₁, u₂, v₂, h1, h2, hru, hrv⟩ := hcoupl
  refine Finset.not_disjoint_iff.mpr ⟨s(Quotient.mk S (i, u₁), Quotient.mk S (i, v₁)), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨s(u₁, v₁), (Set.Finite.mem_toFinset _).mpr h1, rfl⟩
  · refine Finset.mem_image.mpr ⟨s(u₂, v₂), (Set.Finite.mem_toFinset _).mpr h2, ?_⟩
    rw [Sym2.map_mk, Quotient.sound hru, Quotient.sound hrv]

private def IsEdgeClosed {W : Type*} [Finite W] (F : SimpleGraph W) {q : ℕ}
    (S : Setoid (Fin (2 * q) × W)) (T : Finset (Fin (2 * q))) : Prop :=
  ∀ x ∈ T, ∀ y : Fin (2 * q), y ∉ T → Disjoint (quotientCopyEdges F S x) (quotientCopyEdges F S y)

private lemma step_disjoint {W : Type*} [Fintype W] {F : SimpleGraph W} {q : ℕ}
    {S : Setoid (Fin (2 * q) × W)} (hS1 : ∀ i u v, S.r (i, u) (i, v) → u = v)
    {T : Finset (Fin (2 * q))} (hT : IsEdgeClosed F S T) {i : Fin (2 * q)} (hi : i ∉ T)
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) :
    (n : ℝ) ^ #(quotientVertFinset S (insert i T)) * p ^ #(quotientEdgeFinset F S (insert i T)) ≤
      subgraphPsi F n p *
        ((n : ℝ) ^ #(quotientVertFinset S T) * p ^ #(quotientEdgeFinset F S T)) := by
  classical
  have hv_le : #(quotientVertFinset S (insert i T)) ≤
      Fintype.card W + #(quotientVertFinset S T) := by
    rw [quotientVertFinset, Finset.biUnion_insert]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (quotientCopyVerts_card hS1 i).le _)
  have he_disj : Disjoint (quotientCopyEdges F S i) (quotientEdgeFinset F S T) := by
    rw [quotientEdgeFinset, Finset.disjoint_biUnion_right]
    intro x hx
    exact (hT x hx i hi).symm
  have he_eq : #(quotientEdgeFinset F S (insert i T)) =
      F.edgeSet.ncard + #(quotientEdgeFinset F S T) := by
    change #(Finset.biUnion (insert i T) (quotientCopyEdges F S)) =
      F.edgeSet.ncard + #(T.biUnion (quotientCopyEdges F S))
    have he_disj' : Disjoint (quotientCopyEdges F S i) (T.biUnion (quotientCopyEdges F S)) :=
      he_disj
    rw [Finset.biUnion_insert, Finset.card_union_of_disjoint he_disj',
      quotientCopyEdges_card F hS1 i]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_v : (n : ℝ) ^ #(quotientVertFinset S (insert i T)) ≤
      (n : ℝ) ^ (Fintype.card W + #(quotientVertFinset S T)) := pow_le_pow_right₀ hn1 hv_le
  rw [he_eq, pow_add p]
  refine (mul_le_mul_of_nonneg_right hpow_v (by positivity)).trans_eq ?_
  rw [pow_add (n : ℝ), subgraphPsi_def, Nat.card_eq_fintype_card]; ring

private lemma step_coupled {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) {q : ℕ} {S : Setoid (Fin (2 * q) × W)}
    (hS1 : ∀ i u v, S.r (i, u) (i, v) → u = v)
    {U : Finset (Fin (2 * q))} {j : Fin (2 * q)}
    (hnd : ¬ Disjoint (quotientCopyEdges F S j) (quotientEdgeFinset F S U))
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) :
    (n : ℝ) ^ #(quotientVertFinset S (insert j U)) * p ^ #(quotientEdgeFinset F S (insert j U)) ≤
      (subgraphPsi F n p / subgraphPhi F n p) *
        ((n : ℝ) ^ #(quotientVertFinset S U) * p ^ #(quotientEdgeFinset F S U)) := by
  classical
  let V_U := quotientVertFinset S U
  let E_U := quotientEdgeFinset F S U
  let H : F.Subgraph :=
    { verts := {w : W | Quotient.mk S (j, w) ∈ V_U}
      Adj := fun u v ↦ F.Adj u v ∧ s(Quotient.mk S (j, u), Quotient.mk S (j, v)) ∈ E_U
      adj_sub := fun h ↦ h.1
      edge_vert := fun {u v} h ↦ by
        obtain ⟨k, hkU, hk⟩ := Finset.mem_biUnion.mp h.2
        obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp hk
        induction e₀ using Sym2.ind with | _ u₀ v₀ =>
        rw [Sym2.map_mk, Sym2.eq_iff] at he₀
        refine Finset.mem_biUnion.mpr ⟨k, hkU, Finset.mem_image.mpr ?_⟩
        rcases he₀ with ⟨hu, _⟩ | ⟨_, hu⟩
        · exact ⟨u₀, Finset.mem_univ _, hu⟩
        · exact ⟨v₀, Finset.mem_univ _, hu⟩
      symm := ⟨fun {u v} h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩ }
  have hinj_j : Function.Injective (fun w : W ↦ Quotient.mk S (j, w)) := fun u v h ↦
    hS1 j u v (Quotient.eq.mp h)
  have hinter_v : #(quotientCopyVerts S j ∩ V_U) = H.verts.ncard := by
    let H_V := H.verts.toFinite.toFinset
    have himg : H_V.image (fun w : W ↦ Quotient.mk S (j, w)) = quotientCopyVerts S j ∩ V_U := by
      ext x
      simp only [H_V, Finset.mem_image, Set.Finite.mem_toFinset, Finset.mem_inter,
        quotientCopyVerts, Finset.mem_univ, true_and, Set.mem_ofPred_eq, H]
      exact ⟨fun ⟨w, hwU, hwx⟩ ↦ ⟨⟨w, hwx⟩, hwx ▸ hwU⟩, fun ⟨⟨w, hwx⟩, hxU⟩ ↦ ⟨w, hwx ▸ hxU, hwx⟩⟩
    rw [← himg, Finset.card_image_of_injective _ hinj_j, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset]
  have hinter_e : #(quotientCopyEdges F S j ∩ E_U) = H.edgeSet.ncard := by
    let H_E := H.edgeSet.toFinite.toFinset
    have himg : H_E.image (Sym2.map fun w : W ↦ Quotient.mk S (j, w)) =
        quotientCopyEdges F S j ∩ E_U := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [H_E, quotientCopyEdges, Finset.mem_image, Set.Finite.mem_toFinset,
        Finset.mem_inter]
      constructor
      · rintro ⟨e₀, he₀, he₀_eq⟩
        induction e₀ using Sym2.ind with | _ u v =>
        have hadj : H.Adj u v := he₀
        refine ⟨⟨s(u, v), hadj.1, he₀_eq⟩, ?_⟩
        change Sym2.map (fun w ↦ Quotient.mk S (j, w)) s(u, v) = s(a, b) at he₀_eq
        rw [← he₀_eq, Sym2.map_mk]
        exact hadj.2
      · rintro ⟨⟨e₀, he₀, he₀_eq⟩, heU⟩
        induction e₀ using Sym2.ind with | _ u v =>
        change Sym2.map (fun w ↦ Quotient.mk S (j, w)) s(u, v) = s(a, b) at he₀_eq
        rw [Sym2.map_mk] at he₀_eq
        refine ⟨s(u, v), ⟨he₀, ?_⟩, ?_⟩
        · change s(Quotient.mk S (j, u), Quotient.mk S (j, v)) ∈ E_U
          rw [he₀_eq]; exact heU
        · rw [Sym2.map_mk, he₀_eq]
    rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective hinj_j),
      ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hH_ne : H.edgeSet.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), ← hinter_e, Finset.card_pos]
    exact Finset.not_disjoint_iff.mp hnd |> fun ⟨e, h1, h2⟩ ↦ ⟨e, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
  have hv_sum : #(quotientVertFinset S (insert j U)) + H.verts.ncard =
      Fintype.card W + #(quotientVertFinset S U) := by
    have hs := Finset.card_union_add_card_inter (quotientCopyVerts S j) V_U
    rw [quotientCopyVerts_card hS1 j, hinter_v] at hs
    simpa [quotientVertFinset, Finset.biUnion_insert, V_U] using hs
  have he_sum : #(quotientEdgeFinset F S (insert j U)) + H.edgeSet.ncard =
      F.edgeSet.ncard + #(quotientEdgeFinset F S U) := by
    have hs := Finset.card_union_add_card_inter (quotientCopyEdges F S j) E_U
    rw [quotientCopyEdges_card F hS1 j, hinter_e] at hs
    simpa [quotientEdgeFinset, Finset.biUnion_insert, E_U] using hs
  have hPhi_pos : 0 < subgraphPhi F n p := subgraphPhi_pos hF hn hp0
  have hden_le := subgraphPhi_le_subgraph hH_ne n p
  rw [← mul_div_right_comm, le_div_iff₀ hPhi_pos]
  calc ((n : ℝ) ^ #(quotientVertFinset S (insert j U)) *
          p ^ #(quotientEdgeFinset F S (insert j U))) * subgraphPhi F n p
      ≤ ((n : ℝ) ^ #(quotientVertFinset S (insert j U)) *
          p ^ #(quotientEdgeFinset F S (insert j U))) *
          ((n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
    _ = (n : ℝ) ^ (#(quotientVertFinset S (insert j U)) + H.verts.ncard) *
          p ^ (#(quotientEdgeFinset F S (insert j U)) + H.edgeSet.ncard) := by
        rw [pow_add, pow_add]; ring
    _ = (n : ℝ) ^ (Fintype.card W + #(quotientVertFinset S U)) *
          p ^ (F.edgeSet.ncard + #(quotientEdgeFinset F S U)) := by rw [hv_sum, he_sum]
    _ = subgraphPsi F n p * ((n : ℝ) ^ #(quotientVertFinset S U) *
          p ^ #(quotientEdgeFinset F S U)) := by
        rw [pow_add, pow_add, subgraphPsi_def, Nat.card_eq_fintype_card]; ring

private lemma close_component {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) {q : ℕ} {S : Setoid (Fin (2 * q) × W)}
    (hS1 : ∀ i u v, S.r (i, u) (i, v) → u = v)
    (hS2 : ∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
      ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
        S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))
    {T : Finset (Fin (2 * q))} (hT : IsEdgeClosed F S T) {i₀ : Fin (2 * q)} (hi₀ : i₀ ∉ T)
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) {B : ℝ}
    (hTB : (n : ℝ) ^ #(quotientVertFinset S T) * p ^ #(quotientEdgeFinset F S T) ≤ B) :
    ∃ T' : Finset (Fin (2 * q)), T ⊆ T' ∧ IsEdgeClosed F S T' ∧ 2 ≤ #(T' \ T) ∧
      (n : ℝ) ^ #(quotientVertFinset S T') * p ^ #(quotientEdgeFinset F S T') ≤
        (subgraphPsi F n p) ^ #(T' \ T) / (subgraphPhi F n p) ^ (#(T' \ T) - 1) * B := by
  classical
  let Ψ := subgraphPsi F n p
  let Φ := subgraphPhi F n p
  have hPhi_pos : 0 < Φ := subgraphPhi_pos hF hn hp0
  have hPsi_nonneg : 0 ≤ Ψ := subgraphPsi_nonneg F n hp0.le
  have hmain : ∀ k : ℕ, ∀ U : Finset (Fin (2 * q)), 2 * q - #U = k →
      insert i₀ T ⊆ U →
      (n : ℝ) ^ #(quotientVertFinset S U) * p ^ #(quotientEdgeFinset F S U) ≤
        Ψ ^ #(U \ T) / Φ ^ (#(U \ T) - 1) * B →
      ∃ T' : Finset (Fin (2 * q)), T ⊆ T' ∧ IsEdgeClosed F S T' ∧ 2 ≤ #(T' \ T) ∧
        (n : ℝ) ^ #(quotientVertFinset S T') * p ^ #(quotientEdgeFinset F S T') ≤
          Ψ ^ #(T' \ T) / Φ ^ (#(T' \ T) - 1) * B := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro U hk hsubU hUB
      by_cases hUcl : IsEdgeClosed F S U
      · obtain ⟨j₀, hj₀ne, hcoupl⟩ := hS2 i₀
        have hnd : ¬ Disjoint (quotientCopyEdges F S i₀) (quotientCopyEdges F S j₀) :=
          quotientCopyEdges_not_disjoint_of_coupled hcoupl
        have hj₀nT : j₀ ∉ T := fun hj₀T ↦ hnd (hT j₀ hj₀T i₀ hi₀).symm
        have hj₀U : j₀ ∈ U := by
          by_contra hj₀nU
          exact hnd (hUcl i₀ (hsubU (Finset.mem_insert_self i₀ T)) j₀ hj₀nU)
        have hi₀d : i₀ ∈ U \ T := Finset.mem_sdiff.mpr ⟨hsubU (Finset.mem_insert_self i₀ T), hi₀⟩
        have hj₀d : j₀ ∈ U \ T := Finset.mem_sdiff.mpr ⟨hj₀U, hj₀nT⟩
        have h2 : 2 ≤ #(U \ T) := Finset.one_lt_card.mpr ⟨i₀, hi₀d, j₀, hj₀d, hj₀ne.symm⟩
        exact ⟨U, (Finset.subset_insert i₀ T).trans hsubU, hUcl, h2, hUB⟩
      · dsimp only [IsEdgeClosed] at hUcl
        push Not at hUcl
        obtain ⟨x, hxU, j, hjU, hndxj⟩ := hUcl
        have hnd : ¬ Disjoint (quotientCopyEdges F S j) (quotientEdgeFinset F S U) := by
          intro hdj
          rw [quotientEdgeFinset, Finset.disjoint_biUnion_right] at hdj
          exact hndxj (hdj x hxU).symm
        have hj_lt : #U < 2 * q := by
          have : U ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hUeq ↦
            hjU (hUeq ▸ Finset.mem_univ j)
          simpa using Finset.card_lt_card this
        have hcard_ins : #(insert j U) = #U + 1 := Finset.card_insert_of_notMem hjU
        have hk' : 2 * q - #(insert j U) < k := by omega
        have hT_sub_U : T ⊆ U := (Finset.subset_insert i₀ T).trans hsubU
        have hjT : j ∉ T := fun h ↦ hjU (hT_sub_U h)
        have hsdiff_eq : insert j U \ T = insert j (U \ T) := Finset.insert_sdiff_of_notMem U hjT
        have hcard_sdiff : #(insert j U \ T) = #(U \ T) + 1 := by
          rw [hsdiff_eq, Finset.card_insert_of_notMem fun h ↦ hjU (Finset.mem_sdiff.mp h).1]
        have hsdiff_pos : 1 ≤ #(U \ T) :=
          Finset.card_pos.mpr ⟨i₀, Finset.mem_sdiff.mpr ⟨hsubU (Finset.mem_insert_self i₀ T), hi₀⟩⟩
        have hstep := (step_coupled hF hS1 hnd hn hp0).trans
          (mul_le_mul_of_nonneg_left hUB (div_nonneg hPsi_nonneg hPhi_pos.le))
        have hpow_eq : (Ψ / Φ) * (Ψ ^ #(U \ T) / Φ ^ (#(U \ T) - 1) * B) =
            Ψ ^ #(insert j U \ T) / Φ ^ (#(insert j U \ T) - 1) * B := by
          rw [hcard_sdiff, show #(U \ T) + 1 - 1 = #(U \ T) - 1 + 1 by omega, pow_succ',
            pow_succ']
          field_simp [hPhi_pos.ne']
        exact ih (2 * q - #(insert j U)) hk' (insert j U) rfl
          (hsubU.trans (Finset.subset_insert j U)) (hstep.trans_eq hpow_eq)
  let U₀ := insert i₀ T
  have hU₀ : (n : ℝ) ^ #(quotientVertFinset S U₀) * p ^ #(quotientEdgeFinset F S U₀) ≤
      Ψ ^ #(U₀ \ T) / Φ ^ (#(U₀ \ T) - 1) * B := by
    have hcard : #(U₀ \ T) = 1 := by
      dsimp only [U₀]; rw [Finset.insert_sdiff_of_notMem T hi₀, Finset.sdiff_self,
        Finset.insert_empty, Finset.card_singleton]
    rw [hcard, Nat.sub_self, pow_zero, pow_one, div_one]
    exact (step_disjoint hS1 hT hi₀ hn hp0.le).trans (mul_le_mul_of_nonneg_left hTB hPsi_nonneg)
  exact hmain (2 * q - #U₀) U₀ rfl le_rfl hU₀

private lemma setoid_structural_bound {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (q : ℕ) {S : Setoid (Fin (2 * q) × W)}
    (hS1 : ∀ i u v, S.r (i, u) (i, v) → u = v)
    (hS2 : ∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
      ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
        S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hPhi : 1 ≤ subgraphPhi F n p) :
    (n : ℝ) ^ Nat.card (Quotient S) * p ^ #(quotientEdgeFinset F S Finset.univ) ≤
      (subgraphPsi F n p) ^ (2 * q) / (subgraphPhi F n p) ^ q := by
  classical
  cases nonempty_fintype W
  let Ψ := subgraphPsi F n p
  let Φ := subgraphPhi F n p
  have hPhi_pos : 0 < Φ := subgraphPhi_pos hF hn hp0
  have hPsi_nonneg : 0 ≤ Ψ := subgraphPsi_nonneg F n hp0.le
  have hreach : ∀ k : ℕ, ∀ T : Finset (Fin (2 * q)), ∀ c : ℕ, 2 * q - #T = k →
      IsEdgeClosed F S T → 2 * c ≤ #T →
      (n : ℝ) ^ #(quotientVertFinset S T) * p ^ #(quotientEdgeFinset F S T) ≤
        Ψ ^ #T / Φ ^ (#T - c) →
      (n : ℝ) ^ #(quotientVertFinset S Finset.univ) *
        p ^ #(quotientEdgeFinset F S Finset.univ) ≤ Ψ ^ (2 * q) / Φ ^ q := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T c hk hT hc hTB
      by_cases hTu : T = Finset.univ
      · subst hTu
        have hcard : #(Finset.univ : Finset (Fin (2 * q))) = 2 * q := by simp
        rw [hcard] at hc hTB
        have hcq : q ≤ 2 * q - c := by omega
        exact hTB.trans (div_le_div_of_nonneg_left (pow_nonneg hPsi_nonneg _)
          (pow_pos hPhi_pos q) (pow_le_pow_right₀ hPhi hcq))
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 * q), i₀ ∉ T := by
          by_contra hall
          push Not at hall
          exact hTu (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨T', hTT', hT'cl, h2, hT'B⟩ :=
          close_component hF hS1 hS2 hT hi₀ hn hp0 hTB
        have hcard_T' : #T + #(T' \ T) = #T' := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hTT'
        have hT'_le : #T' ≤ 2 * q := by simpa using Finset.card_le_univ T'
        have hk' : 2 * q - #T' < k := by omega
        have hc' : 2 * (c + 1) ≤ #T' := by omega
        have hexp_sub : (#T - c) + (#(T' \ T) - 1) = #T' - (c + 1) := by omega
        have hbound' : (n : ℝ) ^ #(quotientVertFinset S T') *
            p ^ #(quotientEdgeFinset F S T') ≤ Ψ ^ #T' / Φ ^ (#T' - (c + 1)) := by
          refine hT'B.trans_eq ?_
          rw [show (Ψ ^ #(T' \ T) / Φ ^ (#(T' \ T) - 1)) * (Ψ ^ #T / Φ ^ (#T - c)) =
              (Ψ ^ #T * Ψ ^ #(T' \ T)) / (Φ ^ (#T - c) * Φ ^ (#(T' \ T) - 1)) by ring,
            ← pow_add, ← pow_add, hcard_T', hexp_sub]
        exact ih (2 * q - #T') hk' T' (c + 1) rfl hT'cl hc' hbound'
  have h0_cl : IsEdgeClosed F S (∅ : Finset (Fin (2 * q))) := fun _ hx ↦ by simp at hx
  have h0_bound : (n : ℝ) ^ #(quotientVertFinset S (∅ : Finset (Fin (2 * q)))) *
      p ^ #(quotientEdgeFinset F S (∅ : Finset (Fin (2 * q)))) ≤ Ψ ^ 0 / Φ ^ (0 - 0) := by
    simp [quotientVertFinset, quotientEdgeFinset]
  rw [← quotientVertFinset_univ S]
  exact hreach (2 * q) ∅ 0 (by simp) h0_cl (by omega) h0_bound

end StructuralBound

/-! ### 4. Main Moment and Polynomial Upper-Tail Inequalities -/

section MainTheorems

/-- **Higher central moment bound for subgraph copy counts in `G(V, p)`**: whenever `F` has at
least one edge and `1 ≤ subgraphPhi F (Fintype.card V) (p : ℝ)`, for every `q : ℕ`,
$\mathbb{E}_{V, p}[(X_F - \mathbb{E}[X_F])^{2 q}] \le
C_{F, q}\,\Psi_F(|V|, p)^{2 q} / \Phi_F(|V|, p)^q$. -/
theorem centralMoment_copyCount_binomialRandom_le {V W : Type*} [Fintype V] [Finite W]
    {F : SimpleGraph W} (hF : F.edgeSet.Nonempty) (q : ℕ) (p : unitInterval)
    (hPhi : 1 ≤ subgraphPhi F (Fintype.card V) (p : ℝ)) :
    ∫ G, ((G.copyCount F : ℝ) - ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)) ^ (2 * q) ∂G(V, p) ≤
      subgraphMomentConst F q * (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ (2 * q) /
        (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q := by
  classical
  cases nonempty_fintype W
  have hp_pos : 0 < (p : ℝ) := by
    rcases eq_or_lt_of_le p.property.1 with hp0 | hp_pos
    · exfalso; rw [← hp0, subgraphPhi_zero_right] at hPhi; linarith
    · exact hp_pos
  have hV_pos : 0 < Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hV_pos
    · exfalso
      rw [hV0] at hPhi
      have hle := hPhi.trans (subgraphPhi_le_psi hF 0 (p : ℝ))
      have hW2 := two_le_natCard_of_edgeSet_nonempty hF
      rw [subgraphPsi_def, Nat.cast_zero, zero_pow (by omega), zero_mul] at hle
      linarith
    · exact hV_pos
  let μ := setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p)
  let s := copySubgraphs V F
  let B := subgraphEdgeFinset (V := V)
  let Y : (⊤ : SimpleGraph V).Subgraph → Set (Sym2 V) → ℝ :=
    fun F' S ↦ subsetIndicator (B F') S - (p : ℝ) ^ F.edgeSet.ncard
  let E : ℝ := ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)
  have hE_eq : E = ∑ F' ∈ s, (p : ℝ) ^ F.edgeSet.ncard := by
    dsimp only [E]
    rw [integral_copyCount_eq_jansonMean,
      jansonMean_eq_sum_pow p (fun F' _ ↦ subgraphEdgeFinset_subset_compl_diagSet F')]
    exact Finset.sum_congr rfl fun F' hF' ↦ by rw [card_subgraphEdgeFinset_of_mem hF']
  have hpush : ∫ G, ((G.copyCount F : ℝ) - E) ^ (2 * q) ∂G(V, p) =
      ∫ S, (∑ F' ∈ s, Y F' S) ^ (2 * q) ∂μ := by
    rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_def,
      integral_map measurable_fromEdgeSet.aemeasurable Integrable.of_finite.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
    dsimp only
    rw [fromEdgeSet_copyCount_eq_jansonCount, jansonCount_def, hE_eq, ← Finset.sum_sub_distrib]
  have hexpand_sum : ∀ S : Set (Sym2 V),
      (∑ F' ∈ s, Y F' S) ^ (2 * q) = ∑ g : Fin (2 * q) → s, ∏ k : Fin (2 * q), Y (g k).val S :=
    fun S ↦ by rw [← Finset.sum_coe_sort s, Fintype.sum_pow]
  have hint_prod : ∀ g : Fin (2 * q) → s,
      Integrable (fun S ↦ ∏ k : Fin (2 * q), Y (g k).val S) μ := fun g ↦ by
    have hmeas : Measurable (fun S ↦ ∏ k : Fin (2 * q), Y (g k).val S) :=
      Finset.measurable_prod _ fun k _ ↦ (measurable_subsetIndicator _).sub measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun S ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
    have hsub0 := subsetIndicator_nonneg (B (g k).val) S
    have hsub1 := subsetIndicator_le_one (B (g k).val) S
    have hp0 : 0 ≤ (p : ℝ) ^ F.edgeSet.ncard := pow_nonneg p.property.1 _
    have hp1 : (p : ℝ) ^ F.edgeSet.ncard ≤ 1 := pow_le_one₀ p.property.1 p.property.2
    rw [abs_le]; constructor <;> linarith
  let coupledTuples : Finset (Fin (2 * q) → s) := Finset.univ.filter fun g ↦
    ∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧ ¬ Disjoint (B (g i).val) (B (g j).val)
  have hsum_coupled : ∫ S, (∑ F' ∈ s, Y F' S) ^ (2 * q) ∂μ =
      ∑ g ∈ coupledTuples, ∫ S, (∏ k : Fin (2 * q), Y (g k).val S) ∂μ := by
    simp_rw [hexpand_sum]
    rw [integral_finsetSum _ fun g _ ↦ hint_prod g]
    refine (Finset.sum_subset (Finset.subset_univ coupledTuples) fun g _ hg ↦ ?_).symm
    simp only [coupledTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    push Not at hg
    obtain ⟨i, hi⟩ := hg
    exact integral_centered_prod_eq_zero_of_disjoint p g hi
  let imageSetoids := coupledTuples.image tupleSetoid
  have h_le_fibers : ∑ g ∈ coupledTuples, ∫ S, (∏ k : Fin (2 * q), Y (g k).val S) ∂μ ≤
      ∑ S ∈ imageSetoids,
        #(coupledTuples.filter fun g ↦ tupleSetoid g = S) *
          ((2 : ℝ) ^ (2 * q) * (p : ℝ) ^ #(quotientEdgeFinset F S Finset.univ)) := by
    have hstep1 : ∑ g ∈ coupledTuples, ∫ S, (∏ k : Fin (2 * q), Y (g k).val S) ∂μ ≤
        ∑ g ∈ coupledTuples,
          (2 : ℝ) ^ (2 * q) * (p : ℝ) ^ #(quotientEdgeFinset F (tupleSetoid g) Finset.univ) := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [← card_biUnion_subgraphEdgeFinset_eq rfl]
      exact (le_abs_self _).trans (abs_integral_centered_prod_le p g)
    refine hstep1.trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := coupledTuples) (t := imageSetoids)
      (g := tupleSetoid) (fun g hg ↦ Finset.mem_image_of_mem _ hg)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2], Finset.sum_const,
      nsmul_eq_mul]
  have hterm_setoid : ∀ S ∈ imageSetoids,
      (#(coupledTuples.filter fun g ↦ tupleSetoid g = S) : ℝ) *
          ((2 : ℝ) ^ (2 * q) * (p : ℝ) ^ #(quotientEdgeFinset F S Finset.univ)) ≤
        (2 : ℝ) ^ (2 * q) *
          ((subgraphPsi F (Fintype.card V) (p : ℝ)) ^ (2 * q) /
            (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q) := fun S hS ↦ by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hS
    have hvalid := tupleSetoid_valid g (Finset.mem_filter.mp hg).2
    have hfib : (#(coupledTuples.filter fun g' ↦ tupleSetoid g' = tupleSetoid g) : ℝ) ≤
        (Fintype.card V : ℝ) ^ Nat.card (Quotient (tupleSetoid g)) := by
      exact_mod_cast card_tupleSetoid_fiber_le coupledTuples (tupleSetoid g)
    have hstruct := setoid_structural_bound hF q hvalid.1 hvalid.2 hV_pos hp_pos hPhi
    refine (mul_le_mul_of_nonneg_right hfib (by positivity)).trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hstruct (by positivity))
  have hcard_image : (#imageSetoids : ℝ) ≤
      (Nat.card {S : Setoid (Fin (2 * q) × W) //
        (∀ i u v, S.r (i, u) (i, v) → u = v) ∧
        (∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
          ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
            S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))} : ℝ) := by
    have hfinS : Finite (Setoid (Fin (2 * q) × W)) := finite_setoid_of_finite _
    let ι : {S // S ∈ imageSetoids} →
        {S : Setoid (Fin (2 * q) × W) //
          (∀ i u v, S.r (i, u) (i, v) → u = v) ∧
          (∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
            ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
              S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))} := fun S ↦
      ⟨S.val, by
        obtain ⟨g, hg, hEq⟩ := Finset.mem_image.mp S.property
        rw [← hEq]
        exact tupleSetoid_valid g (Finset.mem_filter.mp hg).2⟩
    have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext
      (congrArg (fun x : {S : Setoid (Fin (2 * q) × W) //
        (∀ i u v, S.r (i, u) (i, v) → u = v) ∧
        (∀ i : Fin (2 * q), ∃ j : Fin (2 * q), j ≠ i ∧
          ∃ u₁ v₁ u₂ v₂ : W, F.Adj u₁ v₁ ∧ F.Adj u₂ v₂ ∧
            S.r (i, u₁) (j, u₂) ∧ S.r (i, v₁) (j, v₂))} ↦ x.val) h)
    have hc := Nat.card_le_card_of_injective ι hι_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    exact_mod_cast hc
  rw [hpush, hsum_coupled]
  refine (h_le_fibers.trans (Finset.sum_le_sum hterm_setoid)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, subgraphMomentConst_def, mul_div_assoc]
  have hrhs_nn : 0 ≤ (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ (2 * q) /
      (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q :=
    div_nonneg (pow_nonneg (subgraphPsi_nonneg _ _ p.property.1) _)
      (pow_nonneg (subgraphPhi_nonneg _ _ p.property.1) _)
  refine (mul_le_mul_of_nonneg_right hcard_image (mul_nonneg (by positivity) hrhs_nn)).trans_eq ?_
  ring

/-- **Higher central moment bound in $\mathbb{E}[X_F]^{2 q}$ form**: under `1 ≤ Φ_F(|V|, p)` and
`Nat.card W ≤ Fintype.card V`,
$\mathbb{E}_{V, p}[(X_F - \mathbb{E}[X_F])^{2 q}] \le
C'_{F, q}\,\mathbb{E}_{V, p}[X_F]^{2 q} / \Phi_F(|V|, p)^q$. -/
theorem centralMoment_copyCount_binomialRandom_le_integral_pow {V W : Type*}
    [Fintype V] [Finite W] {F : SimpleGraph W} (hF : F.edgeSet.Nonempty)
    (hWV : Nat.card W ≤ Fintype.card V) (q : ℕ) (p : unitInterval)
    (hPhi : 1 ≤ subgraphPhi F (Fintype.card V) (p : ℝ)) :
    ∫ G, ((G.copyCount F : ℝ) - ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)) ^ (2 * q) ∂G(V, p) ≤
      subgraphMomentIntegralConst F q * (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) ^ (2 * q) /
        (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q := by
  have hpsi_pow : (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ (2 * q) ≤
      ((Nat.card W : ℝ) ^ Nat.card W * (Nat.card (F ≃g F) : ℝ)) ^ (2 * q) *
        (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) ^ (2 * q) :=
    (pow_le_pow_left₀ (subgraphPsi_nonneg F _ p.property.1)
      (subgraphPsi_le_mul_integral_copyCount p F hWV) (2 * q)).trans_eq (mul_pow _ _ _)
  refine (centralMoment_copyCount_binomialRandom_le (V := V) hF q p hPhi).trans ?_
  rw [subgraphMomentIntegralConst_def]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hpsi_pow
    (subgraphMomentConst_nonneg F q)).trans_eq (by ring)) (pow_nonneg (by linarith) q)

/-- **Polynomial Markov upper-tail inequality for subgraph copy counts in `G(V, p)`**:
whenever `F.edgeSet.Nonempty`, `Nat.card W ≤ Fintype.card V`, `1 ≤ Φ_F(|V|, p)`, and `0 < η`,
$\mathbb{G}(V, p)(|X_F - \mathbb{E}[X_F]| \ge \eta\,\mathbb{E}[X_F]) \le
C'_{F, q} / (\eta^{2 q}\,\Phi_F(|V|, p)^q)$. -/
theorem binomialRandom_real_abs_copyCount_sub_integral_ge_le {V W : Type*}
    [Fintype V] [Finite W] {F : SimpleGraph W} (hF : F.edgeSet.Nonempty)
    (hWV : Nat.card W ≤ Fintype.card V) (q : ℕ) (p : unitInterval)
    (hPhi : 1 ≤ subgraphPhi F (Fintype.card V) (p : ℝ)) {η : ℝ} (hη : 0 < η) :
    (G(V, p)).real {G : SimpleGraph V |
        η * ∫ G', (G'.copyCount F : ℝ) ∂G(V, p) ≤
          |(G.copyCount F : ℝ) - ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)|} ≤
      subgraphMomentIntegralConst F q /
        (η ^ (2 * q) * (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [mul_zero, pow_zero, one_mul, div_one]
    exact measureReal_le_one.trans (one_le_subgraphMomentIntegralConst hF 0)
  · have hp_pos : 0 < (p : ℝ) := by
      rcases eq_or_lt_of_le p.property.1 with hp0 | hp_pos
      · exfalso; rw [← hp0, subgraphPhi_zero_right] at hPhi; linarith
      · exact hp_pos
    let E : ℝ := ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)
    have hE_pos : 0 < E := integral_copyCount_binomialRandom_pos (V := V) hp_pos F hWV
    have hPhi_pos : 0 < subgraphPhi F (Fintype.card V) (p : ℝ) := lt_of_lt_of_le zero_lt_one hPhi
    let f : SimpleGraph V → ℝ := fun G ↦ ((G.copyCount F : ℝ) - E) ^ (2 * q)
    have hf_nn_pt : ∀ G : SimpleGraph V, 0 ≤ f G := fun G ↦ by
      dsimp only [f]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
    have hf_nn : 0 ≤ᵐ[G(V, p)] f := Filter.Eventually.of_forall hf_nn_pt
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn Integrable.of_finite
      ((η * E) ^ (2 * q))
    have hsub : {G : SimpleGraph V | η * E ≤ |(G.copyCount F : ℝ) - E|} ⊆
        {G : SimpleGraph V | (η * E) ^ (2 * q) ≤ f G} := fun G hG ↦ by
      dsimp only [Set.mem_ofPred_eq, f] at hG ⊢
      have hpow : (η * E) ^ (2 * q) ≤ |(G.copyCount F : ℝ) - E| ^ (2 * q) :=
        pow_le_pow_left₀ (mul_pos hη hE_pos).le hG (2 * q)
      conv_rhs at hpow => rw [pow_mul, sq_abs, ← pow_mul]
      exact hpow
    have hle_int : (η * E) ^ (2 * q) * (G(V, p)).real {G | η * E ≤ |(G.copyCount F : ℝ) - E|} ≤
        subgraphMomentIntegralConst F q * E ^ (2 * q) /
          (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q :=
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
        (by positivity)).trans hmarkov).trans
        (centralMoment_copyCount_binomialRandom_le_integral_pow hF hWV q p hPhi)
    rw [le_div_iff₀ (by positivity)]
    have hPhi_pow_ne : (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q ≠ 0 :=
      (pow_pos hPhi_pos q).ne'
    have hstep := mul_le_mul_of_nonneg_right hle_int (pow_nonneg hPhi_pos.le q)
    rw [div_mul_cancel₀ _ hPhi_pow_ne] at hstep
    have hle_prod : (G(V, p)).real {G | η * E ≤ |(G.copyCount F : ℝ) - E|} *
          (η ^ (2 * q) * (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q) * E ^ (2 * q) ≤
        subgraphMomentIntegralConst F q * E ^ (2 * q) := by
      refine le_trans (le_of_eq ?_) hstep
      rw [mul_pow]; ring
    exact le_of_mul_le_mul_right hle_prod (pow_pos hE_pos (2 * q))

/-- Existential form of the polynomial Markov upper-tail inequality for subgraph copy counts in
`G(V, p)`. -/
theorem exists_binomialRandom_real_abs_copyCount_sub_integral_ge_le {W : Type*} [Finite W]
    {F : SimpleGraph W} (hF : F.edgeSet.Nonempty) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type*) [Fintype V] (p : unitInterval),
      Nat.card W ≤ Fintype.card V → 1 ≤ subgraphPhi F (Fintype.card V) (p : ℝ) →
      ∀ {η : ℝ}, 0 < η →
        (G(V, p)).real {G : SimpleGraph V |
            η * ∫ G', (G'.copyCount F : ℝ) ∂G(V, p) ≤
              |(G.copyCount F : ℝ) - ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)|} ≤
          C / (η ^ (2 * q) * (subgraphPhi F (Fintype.card V) (p : ℝ)) ^ q) :=
  ⟨subgraphMomentIntegralConst F q, subgraphMomentIntegralConst_pos hF q,
    fun _ _ p hWV hPhi _ hη ↦ binomialRandom_real_abs_copyCount_sub_integral_ge_le hF hWV q p
      hPhi hη⟩

end MainTheorems

/-! ### 5. Concrete `[Nontrivial]` Witness on `Fin 3` and `Fin 6` -/

section Witnesses

private lemma edgeSet_ncard_completeGraph_fin_three :
    (completeGraph (Fin 3)).edgeSet.ncard = 3 := by
  change (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3
  rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
  decide

private lemma card_aut_completeGraph_fin_three :
    Nat.card (completeGraph (Fin 3) ≃g completeGraph (Fin 3)) = 6 := by
  have heq : (completeGraph (Fin 3) ≃g completeGraph (Fin 3)) ≃ Equiv.Perm (Fin 3) :=
    { toFun := fun e ↦ e.toEquiv
      invFun := fun e ↦ ⟨e, fun {a b} ↦ by simp [e.injective.ne_iff]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Concrete `[Nontrivial]` witness on `completeGraph (Fin 3)` and `Fin 6` at `p = 1 / 2` and
`q = 1`: verifies positivity and `1 ≤ subgraphMomentConst`, exact threshold parameters
`Φ_{K_3}(6, 1/2) = 18` and `Ψ_{K_3}(6, 1/2) = 27`, exact expected triangle count `5 / 2`, the
second central moment bound, and a strictly nontrivial (`< 1`) Markov upper-tail bound. -/
theorem exists_nontrivial_subgraphUpperTail_fin_three_witness :
    Nontrivial (SimpleGraph (Fin 6)) ∧
      0 < subgraphMomentConst (completeGraph (Fin 3)) 1 ∧
      1 ≤ subgraphMomentConst (completeGraph (Fin 3)) 1 ∧
      0 < subgraphMomentIntegralConst (completeGraph (Fin 3)) 1 ∧
      ∃ p : unitInterval, (p : ℝ) = 1 / 2 ∧
        1 ≤ subgraphPhi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (p : ℝ) ∧
        subgraphPhi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (p : ℝ) = 18 ∧
        subgraphPsi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (p : ℝ) = 27 ∧
        ∫ G, (G.copyCount (completeGraph (Fin 3)) : ℝ) ∂G(Fin 6, p) = 5 / 2 ∧
        (∫ G, ((G.copyCount (completeGraph (Fin 3)) : ℝ) -
            ∫ G', (G'.copyCount (completeGraph (Fin 3)) : ℝ) ∂G(Fin 6, p)) ^ (2 * 1)
            ∂G(Fin 6, p) ≤
          subgraphMomentConst (completeGraph (Fin 3)) 1 *
            (subgraphPsi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (p : ℝ)) ^ (2 * 1) /
            (subgraphPhi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (p : ℝ)) ^ 1) ∧
        (∃ η : ℝ, 0 < η ∧
          (G(Fin 6, p)).real {G : SimpleGraph (Fin 6) |
              η * ∫ G', (G'.copyCount (completeGraph (Fin 3)) : ℝ) ∂G(Fin 6, p) ≤
                |(G.copyCount (completeGraph (Fin 3)) : ℝ) -
                  ∫ G', (G'.copyCount (completeGraph (Fin 3)) : ℝ) ∂G(Fin 6, p)|} ≤
            subgraphMomentIntegralConst (completeGraph (Fin 3)) 1 /
              (η ^ (2 * 1) *
                (subgraphPhi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (p : ℝ)) ^ 1) ∧
          subgraphMomentIntegralConst (completeGraph (Fin 3)) 1 /
              (η ^ (2 * 1) *
                (subgraphPhi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (p : ℝ)) ^ 1) < 1) := by
  have hK3 : (completeGraph (Fin 3)).edgeSet.Nonempty :=
    ⟨s(0, 1), (mem_edgeSet _).mpr (by decide)⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hPhi : subgraphPhi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (half : ℝ) = 18 := by
    rw [Fintype.card_fin, subgraphPhi_completeGraph_fin_three 6 (by norm_num) (by norm_num)]
    norm_num
  have hPhi1 : 1 ≤ subgraphPhi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (half : ℝ) := by
    rw [hPhi]; norm_num
  have hPsi : subgraphPsi (completeGraph (Fin 3)) (Fintype.card (Fin 6)) (half : ℝ) = 27 := by
    rw [subgraphPsi_def, edgeSet_ncard_completeGraph_fin_three, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin]
    norm_num [half]
  have hE : ∫ G, (G.copyCount (completeGraph (Fin 3)) : ℝ) ∂G(Fin 6, half) = 5 / 2 := by
    rw [integral_copyCount_binomialRandom, Fintype.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_fin, card_aut_completeGraph_fin_three, edgeSet_ncard_completeGraph_fin_three]
    norm_num [half, Nat.descFactorial]
  have hWV : Nat.card (Fin 3) ≤ Fintype.card (Fin 6) := by simp
  let C : ℝ := subgraphMomentIntegralConst (completeGraph (Fin 3)) 1
  have hC_pos : 0 < C := subgraphMomentIntegralConst_pos hK3 1
  let η : ℝ := C + 1
  have hη_pos : 0 < η := by positivity
  refine ⟨⟨⟨⊥, ⊤, fun h ↦ ((show (⊥ : SimpleGraph (Fin 6)).Adj 0 1 ↔
      (⊤ : SimpleGraph (Fin 6)).Adj 0 1 by rw [h]).mpr (by decide)).elim⟩⟩,
    subgraphMomentConst_pos hK3 1, one_le_subgraphMomentConst hK3 1, hC_pos,
    half, rfl, hPhi1, hPhi, hPsi, hE, centralMoment_copyCount_binomialRandom_le hK3 1 half hPhi1,
    η, hη_pos, binomialRandom_real_abs_copyCount_sub_integral_ge_le hK3 hWV 1 half hPhi1 hη_pos,
    ?_⟩
  rw [hPhi, pow_one, mul_one, div_lt_one (by positivity)]
  dsimp only [C, η] at hC_pos ⊢
  nlinarith

end Witnesses

end SimpleGraph
