module

public import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval

import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.RemovalProof

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity

/-!
# Hypergraph Removal Consequences, Szemerédi's Theorem, and Induced Removal
This module develops the principal combinatorial consequences of the `r`-uniform hypergraph
removal lemma (`TauCeti.UniformHypergraph.hypergraph_removal`) and registers the canonical
Alon–Fischer–Krivelevich–Szegedy (2000) / Rödl–Schacht (2009) / Austin–Tao (2010) induced
`r`-uniform hypergraph removal lemma as a `PaperLib` megatheorem pillar together with
constant-query one-sided hereditary property testing, graph specializations, base cases in Lean with
standard axioms, and hypothesis-sharpness counterexamples:
1. **Finite-family hypergraph removal (under standard Lean axioms)**:
   `TauCeti.UniformHypergraph.hypergraph_removal_family`, extending `hypergraph_removal` to any
   finite indexed family of nonempty `r`-uniform patterns `F i` (`1 ≤ r`).
2. **Szemerédi's `k`-term arithmetic progression theorem (under standard Lean axioms)**:
   `Nat.szemeredi_arithProg` and `Nat.szemeredi_arithProg_range`, derived in full from
   `TauCeti.UniformHypergraph.simplex_removal` via the Furstenberg–Katznelson–Solymosi
   `(k - 1)`-uniform simplex encoding.
3. **Hereditary hypergraph classes and property-testing calculus (under standard Lean axioms)**:
   `TauCeti.UniformHypergraph.induceSubtype`, `InClass`, `IsHereditaryClass`,
   `nonMemberSubsets`, `hereditaryTestAcceptProb`, and `hereditaryTestRejectProb`, together with
   membership, cardinality, independence-factorization, and one-sided completeness identities.
4. **Canonical induced hypergraph removal (`megatheorem`) and property testing
   (`@[megatheorem_corollary]`)**: `TauCeti.UniformHypergraph.induced_hypergraph_removal`,
   `TauCeti.UniformHypergraph.exists_hereditaryTester`, and the `r = 2` Alon–Shapira simple-graph
   specializations `SimpleGraph.induced_graph_removal` and `SimpleGraph.exists_hereditaryTester`.
5. **Base cases and sharpness (under standard Lean axioms) obstructions (unmarked)**:
   exact `M = r, δ = ε` proofs for the edgeless and complete hereditary classes
   (`induced_hypergraph_removal_edgeless`, `induced_hypergraph_removal_complete`), non-vacuity and
   non-tautology witnesses (`exists_nontrivial_isHereditaryClass_and_not`), and sharpness
   refutations when hereditariness or `0 < ε` is dropped
   (`not_induced_hypergraph_removal_without_hereditary`,
   `not_induced_hypergraph_removal_zero_eps`).

## Main declarations
* `TauCeti.UniformHypergraph.hypergraph_removal_family`: finite-family `r`-uniform hypergraph
  removal lemma (under standard Lean axioms).
* `Nat.szemeredi_arithProg`, `Nat.szemeredi_arithProg_range`: Szemerédi's `k`-term arithmetic
  progression theorem on `Icc 1 M` and `range M` (under standard Lean axioms).
* `TauCeti.UniformHypergraph.induceSubtype`, `TauCeti.UniformHypergraph.InClass`,
  `TauCeti.UniformHypergraph.IsHereditaryClass`, `TauCeti.UniformHypergraph.nonMemberSubsets`,
  `TauCeti.UniformHypergraph.hereditaryTestAcceptProb`,
  `TauCeti.UniformHypergraph.hereditaryTestRejectProb`: canonical induced subhypergraphs on vertex
  subtypes, hereditary isomorphism-invariant classes, and one-sided tester probabilities.
* `TauCeti.UniformHypergraph.induced_hypergraph_removal`: induced `r`-uniform hypergraph removal
  lemma for hereditary classes (`megatheorem`).
* `TauCeti.UniformHypergraph.exists_hereditaryTester`: constant-query one-sided property
  testability of hereditary `r`-uniform hypergraph classes (`@[megatheorem_corollary]`).
* `SimpleGraph.induced_graph_removal`, `SimpleGraph.exists_hereditaryTester`: Alon–Shapira
  `r = 2` simple-graph specializations (`@[megatheorem_corollary]`).
* `TauCeti.UniformHypergraph.induced_hypergraph_removal_edgeless`,
  `TauCeti.UniformHypergraph.induced_hypergraph_removal_complete`: base cases in Lean with standard
  axioms with exact parameters `M = r` and `δ = ε`.
* `TauCeti.UniformHypergraph.exists_nontrivial_isHereditaryClass_and_not`,
  `TauCeti.UniformHypergraph.not_induced_hypergraph_removal_without_hereditary`,
  `TauCeti.UniformHypergraph.not_induced_hypergraph_removal_zero_eps`: proved in Lean with standard
  axioms, non-vacuity and hypothesis-sharpness witnesses.
-/

public section

open Finset
open scoped symmDiff

/-! ### Finite-family `r`-uniform hypergraph removal lemma -/

namespace TauCeti.UniformHypergraph

/-- **Finite-Family `r`-Uniform Hypergraph Removal Lemma**: for every `1 ≤ r`, every finite
indexed family `F : ∀ i : ι, UniformHypergraph r (U i)` of `r`-uniform patterns each having at
least one edge, and every `ε > 0`, there exists `δ > 0` such that any finite `r`-uniform host
hypergraph `H` on `V` with at most `δ * |V| ^ |U i|` injective homomorphisms from each `F i`
admits a subhypergraph `H'` obtained by deleting at most `ε * |V| ^ r` edges that contains no
embedding of any `F i`. -/
theorem hypergraph_removal_family.{u, v, w} {r : ℕ} (hr : 1 ≤ r)
    {ι : Type v} [Finite ι] {U : ι → Type w} [∀ i, Fintype (U i)]
    (F : ∀ i, UniformHypergraph r (U i)) (hF : ∀ i, (F i).edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        (∀ i, ((F i).injHomCount H : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ Fintype.card (U i)) →
        ∃ H' : UniformHypergraph r V,
          H'.edges ⊆ H.edges ∧
          (#(H.edges \ H'.edges) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ r ∧
          ∀ i, ¬ (F i).Embeds H' := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hεm : 0 < ε / (Fintype.card ι : ℝ) := div_pos hε hm_pos
    choose δi hδi hremi using fun i ↦ hypergraph_removal.{u, w} hr (F i) (hF i) hεm
    let δ : ℝ := (univ : Finset ι).inf' univ_nonempty δi
    refine ⟨δ, (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hδi i, fun {V} _ _ H hH ↦ ?_⟩
    choose H'i _ hdeli hfreei using fun i ↦
      hremi i H <| (hH i).trans <|
        mul_le_mul_of_nonneg_right (inf'_le δi (mem_univ i)) (by positivity)
    let H' : UniformHypergraph r V :=
      { edges := H.edges.filter fun e ↦ ∀ i, e ∈ (H'i i).edges
        edge_card := fun e he ↦ H.edge_card e (mem_filter.mp he).1 }
    refine ⟨H', filter_subset _ _, ?_, ?_⟩
    · have hsdiff_sub : H.edges \ H'.edges ⊆ univ.biUnion fun i ↦ H.edges \ (H'i i).edges := by
        intro e he
        rcases mem_sdiff.mp he with ⟨heH, heNot⟩
        have hnotall : ¬ ∀ i, e ∈ (H'i i).edges := fun h ↦ heNot (mem_filter.mpr ⟨heH, h⟩)
        push Not at hnotall
        rcases hnotall with ⟨i, hi⟩
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_sdiff.mpr ⟨heH, hi⟩⟩
      have hcard_le : #(H.edges \ H'.edges) ≤ ∑ i : ι, #(H.edges \ (H'i i).edges) :=
        (card_le_card hsdiff_sub).trans card_biUnion_le
      calc (#(H.edges \ H'.edges) : ℝ)
          ≤ ((∑ i : ι, #(H.edges \ (H'i i).edges) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
        _ = ∑ i : ι, (#(H.edges \ (H'i i).edges) : ℝ) := Nat.cast_sum _ _
        _ ≤ ∑ _i : ι, (ε / (Fintype.card ι : ℝ)) * (Fintype.card V : ℝ) ^ r :=
            sum_le_sum fun i _ ↦ hdeli i
        _ = (Fintype.card ι : ℝ) * ((ε / (Fintype.card ι : ℝ)) * (Fintype.card V : ℝ) ^ r) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ = ε * (Fintype.card V : ℝ) ^ r := by field_simp
    · intro i hEmb
      rcases embeds_iff.mp hEmb with ⟨f, hf⟩
      rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
      exact hfreei i (embeds_iff.mpr ⟨f, isEmbed_iff.mpr
        ⟨hinj, hhom.mono_right fun e he ↦ (mem_filter.mp he).2 i⟩⟩)
  · rw [not_nonempty_iff] at hne
    refine ⟨1, zero_lt_one, fun {V} _ _ H _ ↦ ⟨H, Subset.rfl, ?_, fun i ↦ isEmptyElim i⟩⟩
    simp only [sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]; positivity

end TauCeti.UniformHypergraph

/-! ### Furstenberg–Katznelson–Solymosi simplex encoding and Szemerédi's theorem -/

section SzemerediTheorem

private def kapWeightSum (d : ℕ) : ℕ := ∑ i : Fin d, (i.val + 1)

private def kapTuples (d M : ℕ) (B : Finset ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Icc 1 ((kapWeightSum d + 1) * M)).filter fun y ↦
    ∃ b ∈ B, ∑ i : Fin d, (i.val + 1) * y i = b + kapWeightSum d * M

private lemma mem_kapTuples {d M : ℕ} {B : Finset ℕ} {y : Fin d → ℕ} :
    y ∈ kapTuples d M B ↔
      (∀ i, 1 ≤ y i ∧ y i ≤ (kapWeightSum d + 1) * M) ∧
        ∃ b ∈ B, ∑ i : Fin d, (i.val + 1) * y i = b + kapWeightSum d * M := by
  simp [kapTuples, Fintype.mem_piFinset]

private def kapSimplex (d : ℕ) (y : Fin d → ℕ) : Finset (ℕ × ℕ) :=
  insert (∑ i : Fin d, y i, d) (univ.image fun i : Fin d ↦ (y i, i.val))

private lemma mem_kapSimplex {d : ℕ} {y : Fin d → ℕ} {v : ℕ × ℕ} :
    v ∈ kapSimplex d y ↔ v = (∑ i : Fin d, y i, d) ∨ ∃ i : Fin d, (y i, i.val) = v := by
  simp [kapSimplex]

private lemma card_kapSimplex (d : ℕ) (y : Fin d → ℕ) : #(kapSimplex d y) = d + 1 := by
  rw [kapSimplex, card_insert_of_notMem, card_image_of_injective, card_fin]
  · intro i j hij; exact Fin.ext (Prod.mk.inj hij).2
  · simp only [mem_image, mem_univ, true_and, Prod.mk.injEq, not_exists]
    intro i ⟨_, hi⟩; exact i.isLt.ne hi

private def kapVertexSet (d M : ℕ) : Finset (ℕ × ℕ) :=
  let R := (kapWeightSum d + 1) * M
  ((range d).biUnion fun i ↦ Icc 1 R ×ˢ {i}) ∪ Icc d (d * R) ×ˢ {d}

private lemma mem_kapVertexSet {d M : ℕ} {v : ℕ × ℕ} :
    v ∈ kapVertexSet d M ↔
      (v.2 < d ∧ 1 ≤ v.1 ∧ v.1 ≤ (kapWeightSum d + 1) * M) ∨
        (v.2 = d ∧ d ≤ v.1 ∧ v.1 ≤ d * ((kapWeightSum d + 1) * M)) := by
  rcases v with ⟨a, b⟩; simp [kapVertexSet]; omega

private def kapEdges (d M : ℕ) (B : Finset ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (kapTuples d M B).biUnion fun y ↦ (kapSimplex d y).powersetCard d

private lemma mem_kapEdges {d M : ℕ} {B : Finset ℕ} {e : Finset (ℕ × ℕ)} :
    e ∈ kapEdges d M B ↔ ∃ y ∈ kapTuples d M B, e ⊆ kapSimplex d y ∧ #e = d := by
  simp [kapEdges, mem_powersetCard]

private lemma kapSimplex_subset_kapVertexSet {d M : ℕ} {B : Finset ℕ} {y : Fin d → ℕ}
    (hy : y ∈ kapTuples d M B) : kapSimplex d y ⊆ kapVertexSet d M := by
  have hyIcc := (mem_kapTuples.mp hy).1
  intro v hv; rw [mem_kapVertexSet]
  rcases mem_kapSimplex.mp hv with rfl | ⟨i, rfl⟩
  · exact Or.inr ⟨rfl, by simpa using sum_le_sum fun i (_ : i ∈ univ) ↦ (hyIcc i).1,
      by simpa using sum_le_sum fun i (_ : i ∈ univ) ↦ (hyIcc i).2⟩
  · exact Or.inl ⟨i.isLt, hyIcc i⟩

private lemma kapEdges_subset_kapVertexSet {d M : ℕ} {B : Finset ℕ} {e : Finset (ℕ × ℕ)}
    (he : e ∈ kapEdges d M B) : e ⊆ kapVertexSet d M := by
  rcases mem_kapEdges.mp he with ⟨_, hy, heSub, _⟩
  exact heSub.trans (kapSimplex_subset_kapVertexSet hy)

private def kapHypergraph (d M : ℕ) (B : Finset ℕ) :
    TauCeti.UniformHypergraph d (kapVertexSet d M) where
  edges := (kapEdges d M B).image fun e ↦ e.subtype (· ∈ kapVertexSet d M)
  edge_card e' he' := by
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rcases mem_kapEdges.mp he with ⟨_, hy, heSub, heCard⟩
    rw [card_subtype, filter_true_of_mem fun v hv ↦ kapSimplex_subset_kapVertexSet hy (heSub hv),
      heCard]

private lemma card_kapTuples_ge (m M : ℕ) {B : Finset ℕ} (hB : B ⊆ Icc 1 M) :
    #B * M ^ m ≤ #(kapTuples (m + 1) M B) := by
  let tailSum (z : Fin m → ℕ) : ℕ := ∑ i : Fin m, (i.val + 2) * z i
  let embed : ℕ × (Fin m → ℕ) → (Fin (m + 1) → ℕ) := fun p ↦
    Fin.cons (p.1 + kapWeightSum (m + 1) * M - tailSum p.2) p.2
  let dom := B ×ˢ Fintype.piFinset (fun _ : Fin m ↦ Icc 1 M)
  have hQ : kapWeightSum (m + 1) = 1 + ∑ i : Fin m, (i.val + 2) := by
    rw [kapWeightSum, Fin.sum_univ_succ]; simp [add_assoc]
  have htail_le : ∀ z ∈ Fintype.piFinset (fun _ : Fin m ↦ Icc 1 M),
      tailSum z ≤ (∑ i : Fin m, (i.val + 2)) * M := fun z hz ↦ by
    rw [Finset.sum_mul]
    exact sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (mem_Icc.mp (Fintype.mem_piFinset.mp hz i)).2
  have hQM : kapWeightSum (m + 1) * M = M + (∑ i : Fin m, (i.val + 2)) * M := by
    rw [hQ, add_mul, one_mul]
  have hsub : dom.image embed ⊆ kapTuples (m + 1) M B := by
    intro y hy
    rcases mem_image.mp hy with ⟨⟨b, z⟩, hbz, rfl⟩
    rcases mem_product.mp hbz with ⟨hbB, hz⟩
    rcases mem_Icc.mp (hB hbB) with ⟨hb1, hbM⟩
    have htle := htail_le z hz
    have hRM : (kapWeightSum (m + 1) + 1) * M = kapWeightSum (m + 1) * M + M := by
      rw [add_mul, one_mul]
    rw [mem_kapTuples]
    refine ⟨fun i ↦ ?_, b, hbB, ?_⟩
    · refine Fin.cases (by simpa only [embed, Fin.cons_zero] using ⟨by omega, by omega⟩)
        (fun j ↦ ?_) i
      rcases mem_Icc.mp (Fintype.mem_piFinset.mp hz j) with ⟨hj1, hjM⟩
      exact ⟨hj1, hjM.trans (Nat.le_mul_of_pos_left M (Nat.succ_pos _))⟩
    · simp only [embed, Fin.sum_univ_succ, Fin.val_zero, zero_add, one_mul, Fin.val_succ,
        Fin.cons_zero, Fin.cons_succ, add_assoc]
      have hts : (∑ x : Fin m, (x.val + (1 + 1)) * z x) = tailSum z := rfl
      omega
  have hinj : Set.InjOn embed (dom : Set _) := by
    rintro ⟨b₁, z₁⟩ h₁ ⟨b₂, z₂⟩ _ heq
    obtain rfl : z₁ = z₂ := funext fun j ↦ by simpa [embed] using congrFun heq j.succ
    rcases mem_product.mp (mem_coe.mp h₁) with ⟨hb₁, hz₁⟩
    have hb₁1 := (mem_Icc.mp (hB hb₁)).1
    have htle := htail_le z₁ hz₁
    have h0 : b₁ + kapWeightSum (m + 1) * M - tailSum z₁ =
        b₂ + kapWeightSum (m + 1) * M - tailSum z₁ := by simpa [embed] using congrFun heq 0
    exact Prod.ext (by omega) rfl
  calc #B * M ^ m = #dom := by simp [dom, card_product]
    _ = #(dom.image embed) := (card_image_of_injOn hinj).symm
    _ ≤ #(kapTuples (m + 1) M B) := card_le_card hsub

private lemma snd_inj_on_kapSimplex {d : ℕ} {y : Fin d → ℕ} {u v : ℕ × ℕ}
    (hu : u ∈ kapSimplex d y) (hv : v ∈ kapSimplex d y) (h : u.2 = v.2) : u = v := by
  rcases mem_kapSimplex.mp hu with rfl | ⟨i, rfl⟩ <;>
    rcases mem_kapSimplex.mp hv with rfl | ⟨j, rfl⟩
  · rfl
  · exact absurd h.symm j.isLt.ne
  · exact absurd h i.isLt.ne
  · exact congrArg (fun k : Fin d ↦ (y k, k.val)) (Fin.ext h)

private lemma disjoint_powersetCard_kapSimplex {d : ℕ} {y y' : Fin d → ℕ} (hne : y ≠ y') :
    Disjoint ((kapSimplex d y).powersetCard d) ((kapSimplex d y').powersetCard d) := by
  rw [disjoint_left]
  intro e hey hey'
  rcases mem_powersetCard.mp hey with ⟨hsub, hcard⟩
  rcases mem_powersetCard.mp hey' with ⟨hsub', _⟩
  have hdiff : #(kapSimplex d y \ e) = 1 := by
    rw [card_sdiff_of_subset hsub, card_kapSimplex, hcard, add_tsub_cancel_left]
  rcases card_eq_one.mp hdiff with ⟨w, hw⟩
  have hwT : w ∈ kapSimplex d y := (sdiff_subset (t := e)) (hw ▸ mem_singleton_self w)
  have hmem_other : ∀ v ∈ kapSimplex d y, v ≠ w → v ∈ e := fun v hv hvw ↦ by
    by_contra hve
    have hvs : v ∈ kapSimplex d y \ e := mem_sdiff.mpr ⟨hv, hve⟩
    rw [hw, mem_singleton] at hvs; exact hvw hvs
  have coord_eq : ∀ i : Fin d, (y i, i.val) ≠ w → y i = y' i := fun i hiw ↦
    (Prod.mk.inj (snd_inj_on_kapSimplex
      (hsub' (hmem_other _ (mem_kapSimplex.mpr (Or.inr ⟨i, rfl⟩)) hiw))
      (mem_kapSimplex.mpr (Or.inr ⟨i, rfl⟩)) rfl)).1
  rcases mem_kapSimplex.mp hwT with rfl | ⟨j, rfl⟩
  · exact hne (funext fun i ↦ coord_eq i fun h ↦ i.isLt.ne (Prod.mk.inj h).2)
  · have hsum_eq : ∑ i : Fin d, y i = ∑ i : Fin d, y' i :=
      (Prod.mk.inj (snd_inj_on_kapSimplex
        (hsub' (hmem_other _ (mem_kapSimplex.mpr (Or.inl rfl))
          fun h ↦ j.isLt.ne (Prod.mk.inj h).2.symm))
        (mem_kapSimplex.mpr (Or.inl rfl)) rfl)).1
    have herase : ∑ i ∈ univ.erase j, y i = ∑ i ∈ univ.erase j, y' i :=
      sum_congr rfl fun i hi ↦ coord_eq i fun h ↦ (mem_erase.mp hi).1 (Fin.ext (Prod.mk.inj h).2)
    have hyj : y j = y' j := by
      have h1 := add_sum_erase univ y (mem_univ j)
      have h2 := add_sum_erase univ y' (mem_univ j)
      omega
    exact hne (funext fun i ↦ if hij : i = j then hij ▸ hyj else
      coord_eq i fun h ↦ hij (Fin.ext (Prod.mk.inj h).2))

private lemma exists_part_vertex_of_clique {d M : ℕ} {B : Finset ℕ} (hd : 2 ≤ d)
    {T : Finset (ℕ × ℕ)} (hTV : T ⊆ kapVertexSet d M) (hTcard : #T = d + 1)
    (hTedges : T.powersetCard d ⊆ kapEdges d M B) :
    ∀ k < d + 1, ∃ v ∈ T, v.2 = k := by
  have hinj : Set.InjOn Prod.snd (T : Set (ℕ × ℕ)) := by
    intro u hu v hv huv; by_contra hne
    have hpair_sub : ({u, v} : Finset (ℕ × ℕ)) ⊆ T :=
      insert_subset_iff.mpr ⟨mem_coe.mp hu, singleton_subset_iff.mpr (mem_coe.mp hv)⟩
    have hpair_card : #({u, v} : Finset (ℕ × ℕ)) ≤ d := by rw [card_pair hne]; exact hd
    rcases exists_subsuperset_card_eq hpair_sub hpair_card (by omega) with ⟨e, huv_e, heT, hec⟩
    rcases mem_kapEdges.mp (hTedges (mem_powersetCard.mpr ⟨heT, hec⟩)) with ⟨_, _, heS, _⟩
    exact hne (snd_inj_on_kapSimplex (heS (huv_e (mem_insert_self u {v})))
      (heS (huv_e (mem_insert_of_mem (mem_singleton_self v)))) huv)
  intro k hk
  have himg_sub : T.image Prod.snd ⊆ range (d + 1) := by
    intro x hx; rcases mem_image.mp hx with ⟨v, hv, rfl⟩
    rcases mem_kapVertexSet.mp (hTV hv) with ⟨h, _⟩ | ⟨h, _⟩ <;> exact mem_range.mpr (by omega)
  have himg_eq : T.image Prod.snd = range (d + 1) :=
    eq_of_subset_of_card_le himg_sub (by rw [card_range, card_image_of_injOn hinj, hTcard])
  exact mem_image.mp (himg_eq ▸ mem_range.mpr hk)

private lemma arithProg_of_int_offset {k b₀ : ℕ} {B : Finset ℕ} {h : ℤ} (hne : h ≠ 0)
    (hap : ∀ t < k, ∃ bt ∈ B, (bt : ℤ) = (b₀ : ℤ) + (t : ℤ) * h) :
    ∃ b Δ : ℕ, 1 ≤ Δ ∧ ∀ t < k, b + t * Δ ∈ B := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rcases eq_zero_or_pos k with rfl | hkpos
    · exact ⟨0, 1, le_rfl, fun _ ht ↦ by omega⟩
    · rcases hap (k - 1) (by omega) with ⟨bk, hbkB, hbk⟩
      refine ⟨bk, (-h).toNat, by omega, fun t ht ↦ ?_⟩
      rcases hap (k - 1 - t) (by omega) with ⟨bt, hbtB, hbt⟩
      have heq : bk + t * (-h).toNat = bt := by
        have h1 : ((-h).toNat : ℤ) = -h := Int.toNat_of_nonneg (by omega)
        have h2 : ((k - 1 - t : ℕ) : ℤ) = (k - 1 : ℕ) - (t : ℤ) := by omega
        zify; nlinarith
      exact heq ▸ hbtB
  · refine ⟨b₀, h.toNat, by omega, fun t ht ↦ ?_⟩
    rcases hap t ht with ⟨bt, hbtB, hbt⟩
    have heq : b₀ + t * h.toNat = bt := by
      have h1 : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (by omega)
      zify; nlinarith
    exact heq ▸ hbtB

private lemma sum_sub_eq_of_eq_on_erase {d : ℕ} (f g : Fin d → ℤ) (j : Fin d)
    (heq : ∀ i : Fin d, i ≠ j → f i = g i) :
    (∑ i : Fin d, f i) - (∑ i : Fin d, g i) = f j - g j := by
  rw [← add_sum_erase univ f (mem_univ j), ← add_sum_erase univ g (mem_univ j),
    sum_congr rfl fun i hi ↦ heq i (mem_erase.mp hi).1]; ring

private lemma clique_eq_kapSimplex_of_no_arithProg {d M : ℕ} {B : Finset ℕ} (hd : 2 ≤ d)
    (hnoAP : ¬ ∃ b Δ : ℕ, 1 ≤ Δ ∧ ∀ t < d + 1, b + t * Δ ∈ B)
    {T : Finset (ℕ × ℕ)} (hTV : T ⊆ kapVertexSet d M) (hTcard : #T = d + 1)
    (hTedges : T.powersetCard d ⊆ kapEdges d M B) :
    ∃ y ∈ kapTuples d M B, T = kapSimplex d y := by
  choose v hvT hvsnd using exists_part_vertex_of_clique hd hTV hTcard hTedges
  let y : Fin d → ℕ := fun i ↦ (v i.val (Nat.lt_succ_of_lt i.isLt)).1
  let s : ℕ := (v d (Nat.lt_succ_self d)).1
  have hyT : ∀ i : Fin d, (y i, i.val) ∈ T := fun i ↦
    Prod.ext (x := v i.val _) (y :=
        (y i, i.val)) rfl (hvsnd i.val _) ▸ hvT i.val (Nat.lt_succ_of_lt i.isLt)
  have hsT : (s, d) ∈ T := hvsnd d _ ▸ Prod.mk.eta (p := v d _) ▸ hvT d d.lt_succ_self
  rcases mem_kapEdges.mp (hTedges (mem_powersetCard.mpr ⟨image_subset_iff.mpr fun i _ ↦ hyT i,
    by rw [card_image_of_injective _ fun i j h ↦ Fin.ext (Prod.mk.inj h).2, card_fin]⟩)) with
    ⟨z₀, hz₀A, hz₀_sub, _⟩
  obtain rfl : y = z₀ := funext fun i ↦ (Prod.mk.inj (snd_inj_on_kapSimplex
    (hz₀_sub (mem_image_of_mem _ (mem_univ i))) (mem_kapSimplex.mpr (Or.inr ⟨i, rfl⟩)) rfl)).1
  rcases (mem_kapTuples.mp hz₀A).2 with ⟨b₀, hb₀B, hb₀_sum⟩
  let h : ℤ := (s : ℤ) - ∑ i : Fin d, (y i : ℤ)
  have hap : ∀ t < d + 1, ∃ bt ∈ B, (bt : ℤ) = (b₀ : ℤ) + (t : ℤ) * h := fun t ht ↦ by
    rcases eq_zero_or_pos t with rfl | htpos
    · exact ⟨b₀, hb₀B, by simp⟩
    let j : Fin d := ⟨t - 1, by omega⟩
    have hj_val : ((j.val : ℤ) + 1) = (t : ℤ) := by exact_mod_cast Nat.sub_add_cancel htpos
    rcases mem_kapEdges.mp (hTedges (mem_powersetCard.mpr ⟨erase_subset (y j, j.val) T,
      by simp [card_erase_of_mem (hyT j), hTcard]⟩)) with ⟨zj, hzjA, hzj_sub', _⟩
    have hsum_zj : ∑ i : Fin d, zj i = s := (Prod.mk.inj (snd_inj_on_kapSimplex
      (hzj_sub' (mem_erase.mpr ⟨fun hc ↦ j.isLt.ne (Prod.mk.inj hc).2.symm, hsT⟩))
      (mem_kapSimplex.mpr (Or.inl rfl)) rfl)).1.symm
    have hcoord : ∀ i : Fin d, i ≠ j → zj i = y i := fun i hij ↦ (Prod.mk.inj (snd_inj_on_kapSimplex
      (hzj_sub' (mem_erase.mpr ⟨fun hc ↦ hij (Fin.ext (Prod.mk.inj hc).2), hyT i⟩))
      (mem_kapSimplex.mpr (Or.inr ⟨i, rfl⟩)) rfl)).1.symm
    have hdiff1 := sum_sub_eq_of_eq_on_erase (fun i ↦ (zj i : ℤ)) (fun i ↦ (y i : ℤ)) j
      fun i hi ↦ by exact_mod_cast hcoord i hi
    have hdiff2 := sum_sub_eq_of_eq_on_erase (fun i : Fin d ↦ ((i.val : ℤ) + 1) * (zj i : ℤ))
      (fun i : Fin d ↦ ((i.val : ℤ) + 1) * (y i : ℤ)) j fun i hi ↦ by rw [hcoord i hi]
    rcases (mem_kapTuples.mp hzjA).2 with ⟨bt, hbtB, hbt_sum⟩
    exact ⟨bt, hbtB, by nlinarith [hdiff1, hdiff2, hj_val, (by exact_mod_cast hb₀_sum :
      (∑ i : Fin d, ((i.val : ℤ) + 1) * (y i : ℤ)) = (b₀ : ℤ) + (kapWeightSum d : ℤ) * (M : ℤ)),
      (by exact_mod_cast hbt_sum : (∑ i : Fin d, ((i.val : ℤ) + 1) * (zj i : ℤ)) =
        (bt : ℤ) + (kapWeightSum d : ℤ) * (M : ℤ)),
      (by exact_mod_cast hsum_zj : (∑ i : Fin d, (zj i : ℤ)) = (s : ℤ))]⟩
  have hs_eq : s = ∑ i : Fin d, y i := by
    exact_mod_cast (sub_eq_zero.mp
      (by_contradiction fun hhne ↦ hnoAP (arithProg_of_int_offset hhne hap)) : (s : ℤ) = _)
  refine ⟨y, hz₀A, (eq_of_subset_of_card_le ?_ (by rw [hTcard, card_kapSimplex])).symm⟩
  simpa [kapSimplex, ← hs_eq] using insert_subset_iff.mpr ⟨hsT, image_subset_iff.mpr fun i _ ↦
    hyT i⟩

private lemma mul_le_card_kapVertexSet {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (kapWeightSum d + 1) * M ≤ #(kapVertexSet d M) := by
  let R := (kapWeightSum d + 1) * M
  have hsub : Icc 1 R ×ˢ ({0} : Finset ℕ) ⊆ kapVertexSet d M := fun v hv ↦ by
    rcases mem_product.mp hv with ⟨hv1, hv2⟩
    exact mem_kapVertexSet.mpr (Or.inl ⟨(mem_singleton.mp hv2).symm ▸ hd, mem_Icc.mp hv1⟩)
  calc (kapWeightSum d + 1) * M = #(Icc 1 R ×ˢ ({0} : Finset ℕ)) := by simp [R]
    _ ≤ #(kapVertexSet d M) := card_le_card hsub

private lemma card_kapVertexSet_le {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    #(kapVertexSet d M) ≤ 2 * d * (kapWeightSum d + 1) * M := by
  let R := (kapWeightSum d + 1) * M
  have h1 : #((range d).biUnion fun i ↦ Icc 1 R ×ˢ {i}) ≤ d * R :=
    card_biUnion_le.trans (by simp)
  have h2 : #(Icc d (d * R) ×ˢ ({d} : Finset ℕ)) ≤ d * R := by
    simp only [card_product, card_singleton, mul_one, Nat.card_Icc]; omega
  calc #(kapVertexSet d M)
      ≤ #((range d).biUnion fun i ↦ Icc 1 R ×ˢ {i}) +
          #(Icc d (d * R) ×ˢ ({d} : Finset ℕ)) := card_union_le _ _
    _ ≤ d * R + d * R := add_le_add h1 h2
    _ = 2 * d * (kapWeightSum d + 1) * M := by ring

private lemma injHomCount_kapHypergraph_le {d M : ℕ} {B : Finset ℕ} (hd : 2 ≤ d)
    (hnoAP : ¬ ∃ b Δ : ℕ, 1 ≤ Δ ∧ ∀ t < d + 1, b + t * Δ ∈ B) :
    (TauCeti.UniformHypergraph.complete d (Fin (d + 1))).injHomCount (kapHypergraph d M B) ≤
      (d + 1) ^ (d + 1) * (kapWeightSum d + 1) ^ d * M ^ d := by
  classical
  rw [TauCeti.UniformHypergraph.injHomCount_def]
  let Φ : (Fin (d + 1) ↪ kapVertexSet d M) → (Fin (d + 1) → ℕ × ℕ) := fun f x ↦ (f x).val
  have hΦ_inj' : Function.Injective Φ := fun f g h ↦
    DFunLike.ext f g fun x ↦ Subtype.ext (congrFun h x)
  have hΦ_maps : ∀ f ∈ ({f : Fin (d + 1) ↪ kapVertexSet d M |
      (TauCeti.UniformHypergraph.complete d (Fin (d + 1))).IsHom (kapHypergraph d M B) f} :
      Finset _), Φ f ∈ (kapTuples d M B).biUnion fun y ↦
        Fintype.piFinset fun _ : Fin (d + 1) ↦ kapSimplex d y := by
    intro f hf
    have hhom := (mem_filter.mp hf).2
    let T : Finset (ℕ × ℕ) := univ.image (Φ f)
    have hTV : T ⊆ kapVertexSet d M := image_subset_iff.mpr fun x _ ↦ (f x).property
    have hfinj : Function.Injective (Φ f) := Subtype.val_injective.comp f.injective
    have hTcard : #T = d + 1 := by
      rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
    have hTedges : T.powersetCard d ⊆ kapEdges d M B := by
      intro e he
      rcases mem_powersetCard.mp he with ⟨heT, hecard⟩
      let s : Finset (Fin (d + 1)) := univ.filter fun x ↦ Φ f x ∈ e
      have hs_img : s.image (Φ f) = e := by
        ext v; simp only [s, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦
          let ⟨x, _, hxv⟩ := mem_image.mp (heT hv); ⟨x, hxv.symm ▸ hv, hxv⟩⟩
      have hs_mem : s.image f ∈ (kapHypergraph d M B).edges :=
        hhom.image_mem (TauCeti.UniformHypergraph.mem_edges_complete.mpr
          (by rw [← card_image_of_injective s hfinj, hs_img, hecard]))
      rcases mem_image.mp hs_mem with ⟨e₀, he₀, he₀_eq⟩
      have he_eq : e₀ = e := by
        ext v; constructor
        · intro hv
          rcases mem_image.mp (he₀_eq ▸ mem_subtype.mpr hv :
            ⟨v, kapEdges_subset_kapVertexSet he₀ hv⟩ ∈ s.image f) with ⟨x, hxs, hxv⟩
          exact hs_img ▸ mem_image.mpr ⟨x, hxs, congrArg Subtype.val hxv⟩
        · intro hv
          rcases mem_image.mp (hs_img.symm ▸ hv) with ⟨x, hxs, hxv⟩
          exact hxv ▸ mem_subtype.mp (he₀_eq.symm ▸ mem_image_of_mem f hxs)
      exact he_eq ▸ he₀
    rcases clique_eq_kapSimplex_of_no_arithProg hd hnoAP hTV hTcard hTedges with ⟨y, hyA, hTy⟩
    exact mem_biUnion.mpr ⟨y, hyA, Fintype.mem_piFinset.mpr fun x ↦
      hTy ▸ mem_image_of_mem (Φ f) (mem_univ x)⟩
  have htupl : #(kapTuples d M B) ≤ (kapWeightSum d + 1) ^ d * M ^ d :=
    (card_filter_le _ _).trans (by simp [mul_pow])
  calc #{f : Fin (d + 1) ↪ kapVertexSet d M |
          (TauCeti.UniformHypergraph.complete d (Fin (d + 1))).IsHom (kapHypergraph d M B) f}
      ≤ #((kapTuples d M B).biUnion fun y ↦
          Fintype.piFinset fun _ : Fin (d + 1) ↦ kapSimplex d y) :=
        card_le_card_of_injOn Φ (fun f hf ↦ hΦ_maps f hf) (fun _ _ _ _ h ↦ hΦ_inj' h)
    _ ≤ ∑ y ∈ kapTuples d M B, #(Fintype.piFinset fun _ : Fin (d + 1) ↦ kapSimplex d y) :=
        card_biUnion_le
    _ = ∑ _y ∈ kapTuples d M B, (d + 1) ^ (d + 1) :=
        sum_congr rfl fun y _ ↦ by simp [card_kapSimplex]
    _ = (d + 1) ^ (d + 1) * #(kapTuples d M B) := by simp [mul_comm]
    _ ≤ (d + 1) ^ (d + 1) * ((kapWeightSum d + 1) ^ d * M ^ d) := Nat.mul_le_mul_left _ htupl
    _ = (d + 1) ^ (d + 1) * (kapWeightSum d + 1) ^ d * M ^ d := (mul_assoc _ _ _).symm

private lemma card_kapTuples_le_sdiff_of_not_embeds {d M : ℕ} {B : Finset ℕ}
    {H' : TauCeti.UniformHypergraph d (kapVertexSet d M)}
    (hfree : ¬ (TauCeti.UniformHypergraph.complete d (Fin (d + 1))).Embeds H') :
    #(kapTuples d M B) ≤ #((kapHypergraph d M B).edges \ H'.edges) := by
  let E' : Finset (Finset (ℕ × ℕ)) :=
    H'.edges.image fun e' ↦ e'.map (Function.Embedding.subtype _)
  have hmem_E' : ∀ {e : Finset (ℕ × ℕ)}, e ⊆ kapVertexSet d M →
      (e ∈ E' ↔ e.subtype (· ∈ kapVertexSet d M) ∈ H'.edges) := fun {e} heV ↦ by
    constructor
    · intro he; rcases mem_image.mp he with ⟨e', he', rfl⟩
      have hsub_eq : (e'.map (Function.Embedding.subtype _)).subtype (· ∈ kapVertexSet d M) = e' :=
        by ext x; simp
      rwa [hsub_eq]
    · intro he'
      refine mem_image.mpr ⟨e.subtype (· ∈ kapVertexSet d M), he', ?_⟩
      ext v; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hw, hEq⟩ ↦ hEq ▸ hw, fun hv ↦ ⟨v, heV hv, hv, rfl⟩⟩
  have hnot_sub : ∀ y ∈ kapTuples d M B, ¬ (kapSimplex d y).powersetCard d ⊆ E' := by
    intro y hy hsub
    have hVsub := kapSimplex_subset_kapVertexSet hy
    let g : Fin (d + 1) → ℕ × ℕ := fun x ↦
      if hx : x.val < d then (y ⟨x.val, hx⟩, x.val) else (∑ i : Fin d, y i, d)
    have hg_snd : ∀ x : Fin (d + 1), (g x).2 = x.val := fun x ↦ by
      dsimp only [g]; split_ifs with hx <;> [rfl; omega]
    have hg_mem : ∀ x : Fin (d + 1), g x ∈ kapSimplex d y := fun x ↦ by
      dsimp only [g]; split_ifs with hx
      · exact mem_kapSimplex.mpr (Or.inr ⟨⟨x.val, hx⟩, rfl⟩)
      · exact mem_kapSimplex.mpr (Or.inl rfl)
    let f : Fin (d + 1) → kapVertexSet d M := fun x ↦ ⟨g x, hVsub (hg_mem x)⟩
    have hginj : Function.Injective g := fun x₁ x₂ h ↦ Fin.ext (by rw [← hg_snd x₁, ← hg_snd x₂, h])
    refine hfree (TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨fun _ _ h ↦ hginj (congrArg Subtype.val h),
         TauCeti.UniformHypergraph.isHom_iff.mpr fun s hs ↦ ?_⟩⟩)
    have he_mem : s.image g ∈ (kapSimplex d y).powersetCard d :=
      mem_powersetCard.mpr ⟨image_subset_iff.mpr fun x _ ↦ hg_mem x,
        by rw [card_image_of_injective s hginj, TauCeti.UniformHypergraph.mem_edges_complete.mp hs]⟩
    have hsub_in : (s.image g).subtype (· ∈ kapVertexSet d M) ∈ H'.edges :=
      (hmem_E' ((image_subset_iff.mpr fun x _ ↦ hg_mem x).trans hVsub)).mp (hsub he_mem)
    have himg_eq : s.image f = (s.image g).subtype (· ∈ kapVertexSet d M) := by
      ext ⟨v, hv⟩; simp only [f, mem_image, mem_subtype, Subtype.mk.injEq]
    rwa [himg_eq]
  have hbi_sub : ((kapTuples d M B).biUnion fun y ↦ (kapSimplex d y).powersetCard d \ E') ⊆
      kapEdges d M B \ E' := biUnion_subset.mpr fun y hy ↦
    sdiff_subset_sdiff (subset_biUnion_of_mem (fun z ↦ (kapSimplex d z).powersetCard d) hy)
      Subset.rfl
  have hdisj : (kapTuples d M B : Set (Fin d → ℕ)).PairwiseDisjoint
      (fun y ↦ (kapSimplex d y).powersetCard d \ E') :=
    fun _ _ _ _ hne ↦ Disjoint.mono sdiff_subset sdiff_subset (disjoint_powersetCard_kapSimplex hne)
  have hsdiff_eq : #(kapEdges d M B \ E') ≤ #((kapHypergraph d M B).edges \ H'.edges) := by
    refine card_le_card_of_injOn (fun e ↦ e.subtype (· ∈ kapVertexSet d M)) (fun e he ↦ ?_)
      (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
    · rcases mem_sdiff.mp (mem_coe.mp he) with ⟨heK, heNotE'⟩
      exact mem_coe.mpr (mem_sdiff.mpr ⟨mem_image_of_mem _ heK, fun hmem ↦
        heNotE' ((hmem_E' (kapEdges_subset_kapVertexSet heK)).mpr hmem)⟩)
    · dsimp only at hEq
      have h1 := kapEdges_subset_kapVertexSet (mem_sdiff.mp (mem_coe.mp he₁)).1
      have h2 := kapEdges_subset_kapVertexSet (mem_sdiff.mp (mem_coe.mp he₂)).1
      ext v
      have hiff : ∀ {e : Finset (ℕ × ℕ)}, e ⊆ kapVertexSet d M →
          (v ∈ e ↔ ∃ hv : v ∈ kapVertexSet d M, ⟨v, hv⟩ ∈ e.subtype (· ∈ kapVertexSet d M)) :=
        fun heV ↦ ⟨fun hv ↦ ⟨heV hv, mem_subtype.mpr hv⟩, fun ⟨_, hv⟩ ↦ mem_subtype.mp hv⟩
      rw [hiff h1, hiff h2, hEq]
  calc #(kapTuples d M B)
      = ∑ _y ∈ kapTuples d M B, 1 := by simp
    _ ≤ ∑ y ∈ kapTuples d M B, #((kapSimplex d y).powersetCard d \ E') :=
        sum_le_sum fun y hy ↦ card_pos.mpr (sdiff_nonempty.mpr (hnot_sub y hy))
    _ = #((kapTuples d M B).biUnion fun y ↦ (kapSimplex d y).powersetCard d \ E') :=
        (card_biUnion hdisj).symm
    _ ≤ #(kapEdges d M B \ E') := card_le_card hbi_sub
    _ ≤ #((kapHypergraph d M B).edges \ H'.edges) := hsdiff_eq

/-- **Szemerédi's `k`-Term Arithmetic Progression Theorem**: for every `k ≥ 3` and every density
`η > 0`, there exists `M₀ ≥ 1` such that every subset `B ⊆ Finset.Icc 1 M` (`M ≥ M₀`) of size
`#B ≥ η * M` contains a nontrivial `k`-term arithmetic progression `b, b + Δ, ..., b + (k - 1) * Δ`
with `1 ≤ Δ`. Derived from `TauCeti.UniformHypergraph.simplex_removal`. -/
theorem Nat.szemeredi_arithProg {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ (M : ℕ), M₀ ≤ M → ∀ (B : Finset ℕ), B ⊆ Icc 1 M → η * (M : ℝ) ≤ (#B : ℝ) →
        ∃ b Δ : ℕ, 1 ≤ Δ ∧ ∀ t < k, b + t * Δ ∈ B := by
  let d : ℕ := k - 1
  have hd : 2 ≤ d := by omega
  let Ck : ℕ := 2 * d * (kapWeightSum d + 1)
  have hCk_pos : (0 : ℝ) < (Ck : ℝ) ^ d := by
    have : 0 < Ck := by positivity
    positivity
  have hε : 0 < η / (2 * (Ck : ℝ) ^ d) := _root_.div_pos hη (mul_pos zero_lt_two hCk_pos)
  obtain ⟨δ, hδ, hrem⟩ := TauCeti.UniformHypergraph.simplex_removal.{0} (r := d) (by omega) hε
  let Kcop : ℕ := (d + 1) ^ (d + 1) * (kapWeightSum d + 1) ^ d
  refine ⟨max 1 ⌈(Kcop : ℝ) / δ⌉₊, le_max_left _ _, fun M hM B hB hdens ↦ ?_⟩
  by_contra hnoAP
  have hV_low := mul_le_card_kapVertexSet (d := d) (by omega) M
  have hM_le_V : (M : ℝ) ≤ (Fintype.card (kapVertexSet d M) : ℝ) := by
    rw [Fintype.card_coe]; exact_mod_cast (Nat.le_mul_of_pos_left M (Nat.succ_pos _)).trans hV_low
  have hKδ : (Kcop : ℝ) ≤ δ * (M : ℝ) := mul_comm (M : ℝ) δ ▸ (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM))
  have hcop_le : ((TauCeti.UniformHypergraph.complete d (Fin (d + 1))).injHomCount
      (kapHypergraph d M B) : ℝ) ≤ δ * (Fintype.card (kapVertexSet d M) : ℝ) ^ (d + 1) := by
    have hreal : ((TauCeti.UniformHypergraph.complete d (Fin (d + 1))).injHomCount
        (kapHypergraph d M B) : ℝ) ≤ (Kcop : ℝ) * (M : ℝ) ^ d := by
      exact_mod_cast injHomCount_kapHypergraph_le (M := M) (B := B) hd
        (by rwa [show d + 1 = k by omega])
    calc ((TauCeti.UniformHypergraph.complete d (Fin (d + 1))).injHomCount
            (kapHypergraph d M B) : ℝ)
        ≤ (Kcop : ℝ) * (M : ℝ) ^ d := hreal
      _ ≤ (δ * (M : ℝ)) * (M : ℝ) ^ d := mul_le_mul_of_nonneg_right hKδ (by positivity)
      _ = δ * (M : ℝ) ^ (d + 1) := by ring
      _ ≤ δ * (Fintype.card (kapVertexSet d M) : ℝ) ^ (d + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM_le_V _) hδ.le
  obtain ⟨H', _, hsdiff_le, hfree⟩ := hrem (kapHypergraph d M B) hcop_le
  have hd_succ : k - 2 + 1 = d := by omega
  have hA_low : η * (M : ℝ) ^ d ≤ (#((kapHypergraph d M B).edges \ H'.edges) : ℝ) := by
    have hreal : (#B : ℝ) * (M : ℝ) ^ (k - 2) ≤
        (#((kapHypergraph d M B).edges \ H'.edges) : ℝ) := by
      exact_mod_cast (hd_succ ▸ card_kapTuples_ge (k - 2) M hB).trans
        (card_kapTuples_le_sdiff_of_not_embeds hfree)
    calc η * (M : ℝ) ^ d
        = (η * (M : ℝ)) * (M : ℝ) ^ (k - 2) := by rw [← hd_succ, _root_.pow_succ', mul_assoc]
      _ ≤ (#B : ℝ) * (M : ℝ) ^ (k - 2) := mul_le_mul_of_nonneg_right hdens (by positivity)
      _ ≤ (#((kapHypergraph d M B).edges \ H'.edges) : ℝ) := hreal
  have hV_up : (Fintype.card (kapVertexSet d M) : ℝ) ≤ (Ck : ℝ) * (M : ℝ) := by
    rw [Fintype.card_coe]; exact_mod_cast card_kapVertexSet_le (d := d) (by omega) M
  have hsdiff_up : (#((kapHypergraph d M B).edges \ H'.edges) : ℝ) ≤ (η / 2) * (M : ℝ) ^ d := by
    calc (#((kapHypergraph d M B).edges \ H'.edges) : ℝ)
        ≤ (η / (2 * (Ck : ℝ) ^ d)) * (Fintype.card (kapVertexSet d M) : ℝ) ^ d := hsdiff_le
      _ ≤ (η / (2 * (Ck : ℝ) ^ d)) * ((Ck : ℝ) * (M : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV_up _) hε.le
      _ = (η / 2) * (M : ℝ) ^ d := by rw [mul_pow]; field_simp
  have hMd_pos : (0 : ℝ) < (M : ℝ) ^ d :=
    pow_pos (by exact_mod_cast (le_max_left 1 _).trans hM) d
  nlinarith

/-- **Szemerédi's `k`-Term Arithmetic Progression Theorem (`Finset.range` form)**: for every
`k ≥ 3` and every `η > 0`, there exists `M₀ ≥ 1` such that every subset `B ⊆ Finset.range M`
(`M ≥ M₀`) of size `#B ≥ η * M` contains a nontrivial `k`-term arithmetic progression. -/
theorem Nat.szemeredi_arithProg_range {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ (M : ℕ), M₀ ≤ M → ∀ (B : Finset ℕ), B ⊆ range M → η * (M : ℝ) ≤ (#B : ℝ) →
        ∃ b Δ : ℕ, 1 ≤ Δ ∧ ∀ t < k, b + t * Δ ∈ B := by
  obtain ⟨M₀, hM₀, hspec⟩ := Nat.szemeredi_arithProg hk hη
  refine ⟨M₀, hM₀, fun M hM B hB hdens ↦ ?_⟩
  let B' : Finset ℕ := B.image (· + 1)
  have hB'sub : B' ⊆ Icc 1 M := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxM : x < M := mem_range.mp (hB hx)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hB'card : #B' = #B := Finset.card_image_of_injective B Nat.succ_injective
  obtain ⟨b', Δ, hΔ, hap⟩ := hspec M hM B' hB'sub (by rwa [hB'card])
  rcases mem_image.mp (by simpa using hap 0 (by omega) : b' ∈ B') with ⟨b, _, rfl⟩
  refine ⟨b, Δ, hΔ, fun t ht ↦ ?_⟩
  have hmem : (b + t * Δ) + 1 ∈ B' := (show (b + t * Δ) + 1 = (b + 1) + t * Δ by omega) ▸ hap t ht
  rcases mem_image.mp hmem with ⟨x, hxB, hxEq⟩
  exact (Nat.succ_injective hxEq) ▸ hxB

end SzemerediTheorem

/-! ### Induced subhypergraphs on subtypes, hereditary classes, and tester probabilities -/

namespace TauCeti.UniformHypergraph

section HereditaryClasses

variable {r : ℕ}

/-- The induced `r`-uniform subhypergraph `H[U]` carried on the vertex subtype `U`: an `r`-element
finset `e : Finset U` is a hyperedge iff `e.map (Function.Embedding.subtype _) ∈ H.edges`. -/
def induceSubtype {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) (U : Finset V) :
    UniformHypergraph r U where
  edges := ((univ : Finset U).powersetCard r).filter fun e ↦
    e.map (Function.Embedding.subtype _) ∈ H.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `TauCeti.UniformHypergraph.induceSubtype`. -/
lemma induceSubtype_def {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) (U : Finset V) :
    H.induceSubtype U =
      ⟨((univ : Finset U).powersetCard r).filter fun e ↦
          e.map (Function.Embedding.subtype _) ∈ H.edges,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `H.induceSubtype U`. -/
@[simp, grind =] lemma mem_edges_induceSubtype_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {U : Finset V} {e : Finset U} :
    e ∈ (H.induceSubtype U).edges ↔ e.map (Function.Embedding.subtype _) ∈ H.edges := by
  rw [induceSubtype_def, mem_filter, mem_powersetCard]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨subset_univ e, ?_⟩, h⟩⟩
  have hc := H.edge_card _ h; rwa [card_map] at hc

/-- Every subtype-induced subhypergraph has at most as many edges as the ambient hypergraph. -/
lemma card_edges_induceSubtype_le {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (U : Finset V) : #(H.induceSubtype U).edges ≤ #H.edges :=
  card_le_card_of_injOn (fun e ↦ e.map (Function.Embedding.subtype _))
    (fun _ he ↦ mem_edges_induceSubtype_iff.mp he)
    (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Function.Embedding.subtype _)).injective h)

/-- Any subtype-induced subhypergraph of the empty `r`-uniform hypergraph is empty. -/
@[simp] lemma induceSubtype_empty {V : Type*} [DecidableEq V] (U : Finset V) :
    (empty r V).induceSubtype U = empty r U := by ext e; simp

/-- Any subtype-induced subhypergraph of the complete `r`-uniform hypergraph is complete. -/
@[simp] lemma induceSubtype_complete {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    (complete r V).induceSubtype U = complete r U := by ext e; simp

/-- Pushing `H` along a bijection `φ : V ≃ W` induces an isomorphism between `H.induceSubtype U`
and `(H.mapEquiv φ).induceSubtype (U.map φ.toEmbedding)`. -/
lemma induceSubtype_mapEquiv_isIso {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : UniformHypergraph r V) (U : Finset V) (φ : V ≃ W) :
    (H.induceSubtype U).IsIso ((H.mapEquiv φ).induceSubtype (U.map φ.toEmbedding)) := by
  let ψ : U ≃ U.map φ.toEmbedding :=
    { toFun := fun x ↦ ⟨φ x.val, mem_map_of_mem φ.toEmbedding x.property⟩
      invFun := fun y ↦ ⟨φ.symm y.val, by
        rcases mem_map.mp y.property with ⟨v, hv, hvy⟩
        have : φ.symm y.val = v := by rw [← hvy, Equiv.coe_toEmbedding, φ.symm_apply_apply]
        exact this ▸ hv⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val) }
  refine isIso_iff.mpr ⟨⟨ψ, fun e _ ↦ ?_⟩⟩
  rw [mem_edges_induceSubtype_iff, mem_edges_induceSubtype_iff, mem_mapEquiv_edges_iff]
  have hmap :
      ((e.map ψ.toEmbedding).map (Function.Embedding.subtype _)).map φ.symm.toEmbedding =
        e.map (Function.Embedding.subtype _) := by
    ext v; simp only [mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, ψ]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, (φ.symm_apply_apply x.val).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨φ x.val, ⟨⟨φ x.val, mem_map_of_mem φ.toEmbedding x.property⟩, ⟨x, hx, rfl⟩, rfl⟩,
        φ.symm_apply_apply x.val⟩
  rw [hmap]

/-- Membership of an `r`-uniform hypergraph `H` on a finite vertex type `V` in a class
`P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop`: `H` relabels into `P (Fintype.card V)` along
some bijection `e : V ≃ Fin (Fintype.card V)`. -/
def InClass (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop)
    {V : Type*} [Fintype V] (H : UniformHypergraph r V) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V), P (Fintype.card V) (H.mapEquiv e)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.InClass`. -/
lemma inClass_def (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop)
    {V : Type*} [Fintype V] (H : UniformHypergraph r V) :
    InClass P H = ∃ e : V ≃ Fin (Fintype.card V), P (Fintype.card V) (H.mapEquiv e) := by rfl

/-- Characterization of `TauCeti.UniformHypergraph.InClass`. -/
@[simp, grind =] lemma inClass_iff {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    {V : Type*} [Fintype V] {H : UniformHypergraph r V} :
    InClass P H ↔ ∃ e : V ≃ Fin (Fintype.card V), P (Fintype.card V) (H.mapEquiv e) := Iff.rfl

/-- A class `P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop` of finite `r`-uniform hypergraphs
is **hereditary** if it is isomorphism-invariant and closed under induced subhypergraphs. -/
def IsHereditaryClass (r : ℕ) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) : Prop :=
  (∀ ⦃n : ℕ⦄ ⦃H₁ H₂ : UniformHypergraph r (Fin n)⦄, H₁.IsIso H₂ → P n H₁ → P n H₂) ∧
  (∀ ⦃n : ℕ⦄ ⦃H : UniformHypergraph r (Fin n)⦄ (U : Finset (Fin n)),
    P n H → InClass P (H.induceSubtype U))

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsHereditaryClass`. -/
lemma isHereditaryClass_def (r : ℕ) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) :
    IsHereditaryClass r P =
      ((∀ ⦃n : ℕ⦄ ⦃H₁ H₂ : UniformHypergraph r (Fin n)⦄, H₁.IsIso H₂ → P n H₁ → P n H₂) ∧
       (∀ ⦃n : ℕ⦄ ⦃H : UniformHypergraph r (Fin n)⦄ (U : Finset (Fin n)),
         P n H → InClass P (H.induceSubtype U))) := by rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsHereditaryClass`. -/
@[simp, grind =] lemma isHereditaryClass_iff
    {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop} :
    IsHereditaryClass r P ↔
      (∀ ⦃n : ℕ⦄ ⦃H₁ H₂ : UniformHypergraph r (Fin n)⦄, H₁.IsIso H₂ → P n H₁ → P n H₂) ∧
      (∀ ⦃n : ℕ⦄ ⦃H : UniformHypergraph r (Fin n)⦄ (U : Finset (Fin n)),
        P n H → InClass P (H.induceSubtype U)) := Iff.rfl

/-- For a hereditary class `P`, `InClass P H` holds iff every relabelling sends `H` into `P`. -/
theorem IsHereditaryClass.inClass_iff_forall {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    (hP : IsHereditaryClass r P) {V : Type*} [Fintype V] {H : UniformHypergraph r V} :
    InClass P H ↔ ∀ e : V ≃ Fin (Fintype.card V), P (Fintype.card V) (H.mapEquiv e) := by
  refine ⟨fun ⟨e₀, he₀⟩ e ↦ hP.1 (isIso_iff.mpr ⟨(H.isoMapEquiv e₀).symm.trans
    (H.isoMapEquiv e)⟩) he₀, fun hall ↦ ⟨Fintype.equivFin V, hall (Fintype.equivFin V)⟩⟩

/-- Membership in any class `P` via `InClass` is preserved under hypergraph isomorphism across
arbitrary finite vertex types. -/
theorem InClass.of_isIso {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    {V W : Type*} [Fintype V] [Fintype W]
    {H₁ : UniformHypergraph r V} {H₂ : UniformHypergraph r W}
    (hiso : H₁.IsIso H₂) (h₁ : InClass P H₁) : InClass P H₂ := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rcases h₁ with ⟨e₁, he₁⟩
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  let e₂ : W ≃ Fin (Fintype.card W) := (φ.toEquiv.symm.trans e₁).trans (finCongr hcard)
  refine ⟨e₂, ?_⟩
  have hmap : H₂.mapEquiv e₂ = (H₁.mapEquiv e₁).mapEquiv (finCongr hcard) := by
    rw [← φ.mapEquiv_eq, mapEquiv_trans, mapEquiv_trans]
    congr 1; ext v
    change (e₁ (φ.toEquiv.symm (φ.toEquiv v))).val = (e₁ v).val
    rw [Equiv.symm_apply_apply]
  rw [hmap]
  have htr : ∀ (m : ℕ) (hm : Fintype.card V = m),
      P m ((H₁.mapEquiv e₁).mapEquiv (finCongr hm)) := by rintro _ rfl; simpa using he₁
  exact htr (Fintype.card W) hcard

/-- Membership in a hereditary class `P` passes to every subtype-induced subhypergraph. -/
theorem IsHereditaryClass.inClass_induceSubtype {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    (hP : IsHereditaryClass r P) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hH : InClass P H) (U : Finset V) :
    InClass P (H.induceSubtype U) := by
  rcases hH with ⟨e, he⟩
  exact InClass.of_isIso (induceSubtype_mapEquiv_isIso H U e).symm (hP.2 _ he)

/-- The class of edgeless `r`-uniform hypergraphs is hereditary. -/
theorem isHereditaryClass_edgeless (r : ℕ) :
    IsHereditaryClass r (fun _ H ↦ H.edges = ∅) := by
  refine isHereditaryClass_iff.mpr ⟨fun _ _ _ hiso h₁ ↦ ?_, fun _ H U hH ↦ ?_⟩
  · rcases isIso_iff.mp hiso with ⟨φ⟩
    rw [← card_eq_zero, ← φ.card_edges_eq, h₁, card_empty]
  · refine ⟨Fintype.equivFin U, ?_⟩
    dsimp only
    have hsub : #(H.induceSubtype U).edges = 0 :=
      Nat.le_zero.mp ((card_edges_induceSubtype_le H U).trans (by rw [hH, card_empty]))
    rw [← card_eq_zero, card_edges_mapEquiv, hsub]

/-- The class of complete `r`-uniform hypergraphs is hereditary. -/
theorem isHereditaryClass_complete (r : ℕ) :
    IsHereditaryClass r (fun n H ↦ H = complete r (Fin n)) := by
  refine isHereditaryClass_iff.mpr ⟨fun _ _ _ hiso h₁ ↦ ?_, fun _ H U hH ↦ ?_⟩
  · subst h₁; rcases isIso_iff.mp hiso with ⟨φ⟩
    ext e
    rw [← φ.mapEquiv_eq, mem_mapEquiv_edges_iff, mem_edges_complete, mem_edges_complete, card_map]
  · subst hH; refine ⟨Fintype.equivFin U, ?_⟩
    rw [induceSubtype_complete]; ext e
    rw [mem_mapEquiv_edges_iff, mem_edges_complete, mem_edges_complete, card_map]

/-- Number of `M`-element vertex subsets `U ⊆ V` whose induced subhypergraph `H.induceSubtype U`
does not belong to `InClass P`. -/
noncomputable def nonMemberSubsets {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) (M : ℕ) : ℕ :=
  by classical
  exact #(((univ : Finset V).powersetCard M).filter fun U ↦ ¬ InClass P (H.induceSubtype U))

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nonMemberSubsets`. -/
lemma nonMemberSubsets_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) (M : ℕ)
    [DecidablePred fun U : Finset V ↦ ¬ InClass P (H.induceSubtype U)] :
    H.nonMemberSubsets P M =
      #(((univ : Finset V).powersetCard M).filter fun U ↦ ¬ InClass P (H.induceSubtype U)) := by
  dsimp only [nonMemberSubsets]; congr 1; ext U; simp

/-- `H.nonMemberSubsets P M = 0` iff every `M`-element vertex subset induces a member of
`InClass P`. -/
@[simp] lemma nonMemberSubsets_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop} {M : ℕ} :
    H.nonMemberSubsets P M = 0 ↔
      ∀ U : Finset V, #U = M → InClass P (H.induceSubtype U) := by
  classical
  rw [nonMemberSubsets_def, card_eq_zero, filter_eq_empty_iff]
  simp [mem_powersetCard]

/-- The count `H.nonMemberSubsets P M` is at most `(Fintype.card V).choose M`. -/
lemma nonMemberSubsets_le_choose {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) (M : ℕ) :
    H.nonMemberSubsets P M ≤ (Fintype.card V).choose M := by
  classical
  rw [nonMemberSubsets_def]
  simpa only [card_powersetCard, card_univ] using
    card_filter_le ((univ : Finset V).powersetCard M) (fun U ↦ ¬ InClass P (H.induceSubtype U))

/-- Acceptance probability of the canonical one-sided tester drawing `q` independent uniform
`M`-subsets `U_1, ..., U_q ⊆ V` and accepting iff every `H.induceSubtype (U t)` lies in
`InClass P`. -/
noncomputable def hereditaryTestAcceptProb {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop)
    (M q : ℕ) : ℝ := by
  classical
  let Ω := Fintype.piFinset fun _ : Fin q ↦ (univ : Finset V).powersetCard M
  exact (#(Ω.filter fun U ↦ ∀ t, InClass P (H.induceSubtype (U t))) : ℝ) / (#Ω : ℝ)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.hereditaryTestAcceptProb`. -/
lemma hereditaryTestAcceptProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) (M q : ℕ)
    [DecidablePred fun U : Fin q → Finset V ↦ ∀ t, InClass P (H.induceSubtype (U t))] :
    H.hereditaryTestAcceptProb P M q =
      (#((Fintype.piFinset fun _ : Fin q ↦ (univ : Finset V).powersetCard M).filter
        fun U ↦ ∀ t, InClass P (H.induceSubtype (U t))) : ℝ) /
      (#(Fintype.piFinset fun _ : Fin q ↦ (univ : Finset V).powersetCard M) : ℝ) := by
  dsimp only [hereditaryTestAcceptProb]; congr 3; ext U; simp

/-- Rejection probability of the canonical one-sided tester drawing `q` independent uniform
`M`-subsets `U_1, ..., U_q ⊆ V` and rejecting iff at least one `H.induceSubtype (U t)` fails
`InClass P`. -/
noncomputable def hereditaryTestRejectProb {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop)
    (M q : ℕ) : ℝ := by
  classical
  let Ω := Fintype.piFinset fun _ : Fin q ↦ (univ : Finset V).powersetCard M
  exact (#(Ω.filter fun U ↦ ¬ ∀ t, InClass P (H.induceSubtype (U t))) : ℝ) / (#Ω : ℝ)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.hereditaryTestRejectProb`. -/
lemma hereditaryTestRejectProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) (M q : ℕ)
    [DecidablePred fun U : Fin q → Finset V ↦ ¬ ∀ t, InClass P (H.induceSubtype (U t))] :
    H.hereditaryTestRejectProb P M q =
      (#((Fintype.piFinset fun _ : Fin q ↦ (univ : Finset V).powersetCard M).filter
        fun U ↦ ¬ ∀ t, InClass P (H.induceSubtype (U t))) : ℝ) /
      (#(Fintype.piFinset fun _ : Fin q ↦ (univ : Finset V).powersetCard M) : ℝ) := by
  dsimp only [hereditaryTestRejectProb]; congr 3; ext U; simp

private lemma card_filter_add_not {γ : Type*} (s : Finset γ) (p : γ → Prop)
    [DecidablePred p] : #(s.filter p) + #(s.filter fun x ↦ ¬ p x) = #s := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter_filter_not s s p), filter_union_filter_not_eq]

/-- Whenever `M ≤ Fintype.card V`, acceptance and rejection probabilities sum to `1`. -/
theorem hereditaryTestAcceptProb_add_rejectProb {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop)
    {M : ℕ} (hMV : M ≤ Fintype.card V) (q : ℕ) :
    H.hereditaryTestAcceptProb P M q + H.hereditaryTestRejectProb P M q = 1 := by
  classical
  let Ω := Fintype.piFinset fun _ : Fin q ↦ (univ : Finset V).powersetCard M
  have hpos : (0 : ℝ) < (#Ω : ℝ) := by
    have hc : 0 < (Fintype.card V).choose M := Nat.choose_pos hMV
    have hcard : #Ω = ((Fintype.card V).choose M) ^ q := by simp [Ω]
    rw [hcard]; positivity
  have hsum : #(Ω.filter fun U ↦ ∀ t, InClass P (H.induceSubtype (U t))) +
      #(Ω.filter fun U ↦ ¬ ∀ t, InClass P (H.induceSubtype (U t))) = #Ω :=
    card_filter_add_not Ω _
  rw [hereditaryTestAcceptProb_def, hereditaryTestRejectProb_def, ← add_div, ← Nat.cast_add, hsum,
    div_self hpos.ne']

/-- Independence factorization: `H.hereditaryTestAcceptProb P M q` equals the `q`-th power of the
single-sample acceptance probability. -/
theorem hereditaryTestAcceptProb_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) (M q : ℕ) :
    H.hereditaryTestAcceptProb P M q =
      ((((Fintype.card V).choose M - H.nonMemberSubsets P M : ℕ) : ℝ) /
        ((Fintype.card V).choose M : ℝ)) ^ q := by
  classical
  let good := ((univ : Finset V).powersetCard M).filter fun U ↦ InClass P (H.induceSubtype U)
  have hpi : ((Fintype.piFinset fun _ : Fin q ↦ (univ : Finset V).powersetCard M).filter
      fun U ↦ ∀ t, InClass P (H.induceSubtype (U t))) = Fintype.piFinset fun _ : Fin q ↦ good := by
    ext U; simp [good, Fintype.mem_piFinset, forall_and]
  have hgood_card : #good = (Fintype.card V).choose M - H.nonMemberSubsets P M := by
    have htot : #good + H.nonMemberSubsets P M = (Fintype.card V).choose M := by
      rw [nonMemberSubsets_def]
      simpa only [good, card_powersetCard, card_univ] using
        card_filter_add_not ((univ : Finset V).powersetCard M)
          (fun U ↦ InClass P (H.induceSubtype U))
    omega
  rw [hereditaryTestAcceptProb_def, hpi]
  simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_powersetCard,
    hgood_card, Nat.cast_pow, div_pow]

/-- With `q = 0` samples, the canonical hereditary tester accepts with probability `1`. -/
@[simp] lemma hereditaryTestAcceptProb_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) (M : ℕ) :
    H.hereditaryTestAcceptProb P M 0 = 1 := by
  rw [hereditaryTestAcceptProb_eq_pow, pow_zero]

/-- With `q = 0` samples, the canonical hereditary tester rejects with probability `0`. -/
@[simp] lemma hereditaryTestRejectProb_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop) (M : ℕ) :
    H.hereditaryTestRejectProb P M 0 = 0 := by
  classical
  rw [hereditaryTestRejectProb_def]
  have hfilt : ((Fintype.piFinset fun _ : Fin 0 ↦ (univ : Finset V).powersetCard M).filter
      fun U ↦ ¬ ∀ t, InClass P (H.induceSubtype (U t))) = ∅ :=
    filter_eq_empty_iff.mpr fun _ _ h ↦ h fun t ↦ Fin.elim0 t
  rw [hfilt, card_empty, Nat.cast_zero, zero_div]

/-- **One-sided completeness**: if `P` is hereditary and `H` satisfies `InClass P H`, then the
canonical tester accepts `H` with probability `1` for every `M ≤ Fintype.card V` and `q : ℕ`. -/
theorem hereditaryTestAcceptProb_eq_one_of_inClass {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    (hP : IsHereditaryClass r P) (hH : InClass P H)
    {M : ℕ} (hMV : M ≤ Fintype.card V) (q : ℕ) :
    H.hereditaryTestAcceptProb P M q = 1 := by
  have hbad : H.nonMemberSubsets P M = 0 :=
    nonMemberSubsets_eq_zero.mpr fun U _ ↦ hP.inClass_induceSubtype hH U
  have hpos : (0 : ℝ) < ((Fintype.card V).choose M : ℝ) := by exact_mod_cast Nat.choose_pos hMV
  rw [hereditaryTestAcceptProb_eq_pow, hbad, Nat.sub_zero, div_self hpos.ne', one_pow]

end HereditaryClasses

/-! ### Canonical induced `r`-uniform hypergraph removal megatheorem and property testing -/

private lemma induceSubtype_isIso_induceEmb {r a b : ℕ}
    (G : UniformHypergraph r (Fin b)) (f : Fin a ↪ Fin b) :
    (G.induceSubtype (univ.map f)).IsIso (InducedRemoval.induceEmb G f) := by
  classical
  let ψ : Fin a ≃ (univ.map f : Finset (Fin b)) :=
    { toFun := fun i ↦ ⟨f i, mem_map_of_mem f (mem_univ i)⟩
      invFun := fun y ↦ (mem_map.mp y.property).choose
      left_inv := fun i ↦ f.injective (mem_map.mp (mem_map_of_mem f (mem_univ i))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (mem_map.mp y.property).choose_spec.2 }
  refine (isIso_iff.mpr ⟨⟨ψ, fun e _ ↦ ?_⟩⟩).symm
  rw [InducedRemoval.mem_induceEmb_edges, mem_edges_induceSubtype_iff]
  have hmap : (e.map ψ.toEmbedding).map (Function.Embedding.subtype _) = e.map f := by
    ext v
    simp only [mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, ψ]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨f i, mem_map_of_mem f (mem_univ i)⟩, ⟨i, hi, rfl⟩, rfl⟩
  rw [hmap]

/-- **Alon–Fischer–Krivelevich–Szegedy / Rödl–Schacht / Austin–Tao Induced `r`-Uniform
Hypergraph Removal Lemma**: for every `2 ≤ r`, every hereditary isomorphism-invariant class `P` of
finite `r`-uniform hypergraphs, and every `ε > 0`, there exist `δ > 0` and `M ≥ r` such that any
`r`-uniform hypergraph `H` on `|V| ≥ M` vertices with at most `δ * (|V|.choose M)` `M`-element
subsets inducing a subhypergraph outside `P` is within edit distance `ε * (|V|.choose r)` of some
member `H'` of `InClass P`. -/
theorem induced_hypergraph_removal.{u} {r : ℕ} (hr : 2 ≤ r)
    {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop} (hP : IsHereditaryClass r P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, r ≤ M ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        M ≤ Fintype.card V →
        (H.nonMemberSubsets P M : ℝ) ≤ δ * ((Fintype.card V).choose M : ℝ) →
        ∃ H' : UniformHypergraph r V,
          InClass P H' ∧ (H.editDist H' : ℝ) ≤ ε * ((Fintype.card V).choose r : ℝ) := by
  classical
  have hInClass_fin : ∀ {m : ℕ} (G : UniformHypergraph r (Fin m)), InClass P G ↔ P m G := by
    intro m G
    refine ⟨fun ⟨e, he⟩ ↦ ?_, fun hG ↦ ⟨finCongr (Fintype.card_fin m).symm, ?_⟩⟩
    · have htr : ∀ (k : ℕ) (hk : k = m) (H₀ : UniformHypergraph r (Fin k)),
          H₀.IsIso G → P k H₀ → P m G := by rintro _ rfl _ hiso h; exact hP.1 hiso h
      exact htr _ (Fintype.card_fin m) _ (isIso_iff.mpr ⟨G.isoMapEquiv e⟩).symm he
    · have htr : ∀ (k : ℕ) (hk : m = k), P k (G.mapEquiv (finCongr hk)) := by
        rintro _ rfl; simpa using hG
      exact htr _ (Fintype.card_fin m).symm
  have hP_hered : ∀ ⦃a b : ℕ⦄ (f : Fin a ↪ Fin b) (G : UniformHypergraph r (Fin b)),
      P b G → P a (InducedRemoval.induceEmb G f) := fun a b f G hG ↦
    (hInClass_fin _).mp
      (InClass.of_isIso (induceSubtype_isIso_induceEmb G f) (hP.2 (univ.map f) hG))
  obtain ⟨δ, hδ, M, hrM, hrem⟩ := InducedRemoval.induced_hypergraph_removal_fin hr hP_hered hε
  refine ⟨δ, hδ, M, hrM, fun {V} _ _ H hMV hbad ↦ ?_⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H_fin : UniformHypergraph r (Fin (Fintype.card V)) := H.mapEquiv φ
  have hiso_ord : ∀ (W : Finset (Fin (Fintype.card V))) (hW : #W = M),
      (H.induceSubtype (W.map φ.symm.toEmbedding)).IsIso
        (InducedRemoval.induceEmb H_fin (W.orderEmbOfFin hW).toEmbedding) := by
    intro W hW
    have hmapW : (W.map φ.symm.toEmbedding).map φ.toEmbedding = W := by ext v; simp
    have hWmap : (univ : Finset (Fin M)).map (W.orderEmbOfFin hW).toEmbedding = W := by
      ext v; rw [mem_map]
      refine ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ W.orderEmbOfFin_mem hW i, fun hv ↦ ?_⟩
      rcases (range_orderEmbOfFin W hW ▸ hv : v ∈ Set.range (W.orderEmbOfFin hW)) with ⟨i, rfl⟩
      exact ⟨i, mem_univ i, rfl⟩
    have h1 : (H.induceSubtype (W.map φ.symm.toEmbedding)).IsIso (H_fin.induceSubtype W) := by
      have h0 := induceSubtype_mapEquiv_isIso H (W.map φ.symm.toEmbedding) φ
      rwa [hmapW] at h0
    have h2 := induceSubtype_isIso_induceEmb H_fin (W.orderEmbOfFin hW).toEmbedding
    rw [hWmap] at h2
    exact h1.trans h2
  have hcnt : InducedRemoval.nonMemberSubsetsFin H_fin P M = H.nonMemberSubsets P M := by
    rw [InducedRemoval.nonMemberSubsetsFin_def, nonMemberSubsets_def]
    refine card_bij (fun W _ ↦ W.map φ.symm.toEmbedding) ?_ ?_ ?_
    · intro W hW
      rcases mem_filter.mp hW with ⟨_, hWc, hnot⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, hWc]⟩, ?_⟩
      exact fun hIn ↦ hnot ((hInClass_fin _).mp (InClass.of_isIso (hiso_ord W hWc) hIn))
    · intro W₁ _ W₂ _ hEq
      exact (mapEmbedding φ.symm.toEmbedding).injective hEq
    · intro U hU
      rcases mem_filter.mp hU with ⟨hUp, hnot⟩
      have hUc : #(U.map φ.toEmbedding) = M := by
        rw [card_map]; exact (mem_powersetCard.mp hUp).2
      have hback : (U.map φ.toEmbedding).map φ.symm.toEmbedding = U := by ext v; simp
      refine ⟨U.map φ.toEmbedding, mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, hUc⟩, hUc, fun hPM ↦ hnot ?_⟩, hback⟩
      have hIn := InClass.of_isIso (hiso_ord (U.map φ.toEmbedding) hUc).symm
        ((hInClass_fin _).mpr hPM)
      rwa [hback] at hIn
  obtain ⟨H'_fin, hH'_P, hedit⟩ := hrem (Fintype.card V) H_fin hMV (hcnt.symm ▸ hbad)
  let H' : UniformHypergraph r V := H'_fin.mapEquiv φ.symm
  have hH'_map : H'.mapEquiv φ = H'_fin := by
    dsimp only [H']; rw [mapEquiv_trans, Equiv.symm_trans_self, mapEquiv_id]
  refine ⟨H', ⟨φ, hH'_map.symm ▸ hH'_P⟩, ?_⟩
  rwa [← editDist_mapEquiv φ H H', hH'_map]

private lemma one_sub_pow_le_inv_three {δ : ℝ} {q : ℕ} (hδ1 : δ ≤ 1)
    (hq : 2 ≤ (q : ℝ) * δ) : (1 - δ) ^ q ≤ 1 / 3 := by
  have hδ0 : 0 ≤ δ := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hbern : (3 : ℝ) ≤ (1 + δ) ^ q := by
    linarith [one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) q]
  have hprod : ((1 + δ) * (1 - δ)) ^ q ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have hmul : 3 * (1 - δ) ^ q ≤ 1 := by
    calc 3 * (1 - δ) ^ q
        ≤ (1 + δ) ^ q * (1 - δ) ^ q :=
          mul_le_mul_of_nonneg_right hbern (pow_nonneg (by linarith) q)
      _ = ((1 + δ) * (1 - δ)) ^ q := (mul_pow _ _ _).symm
      _ ≤ 1 := hprod
  linarith

/-- **Constant-Query One-Sided Property Testability of Hereditary `r`-Uniform Hypergraph Classes**:
for every `2 ≤ r`, every hereditary class `P`, and every `ε > 0`, there exist `M ≥ r` and `q ≥ 1`
such that the canonical `q`-sample `M`-subset tester accepts every member of `InClass P` on
`|V| ≥ M` vertices with probability `1`, and rejects every `r`-uniform hypergraph on `|V| ≥ M`
vertices that is strictly `ε`-far from `InClass P` with probability at least `2 / 3`. -/
theorem exists_hereditaryTester.{u} {r : ℕ} (hr : 2 ≤ r)
    {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop} (hP : IsHereditaryClass r P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M q : ℕ, r ≤ M ∧ 1 ≤ q ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        M ≤ Fintype.card V → InClass P H → H.hereditaryTestAcceptProb P M q = 1) ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        M ≤ Fintype.card V →
        (∀ H' : UniformHypergraph r V, InClass P H' →
          ε * ((Fintype.card V).choose r : ℝ) < (H.editDist H' : ℝ)) →
        (2 : ℝ) / 3 ≤ H.hereditaryTestRejectProb P M q) := by
  obtain ⟨δ, hδ, M, hrM, hrem⟩ := induced_hypergraph_removal.{u} hr hP hε
  let q : ℕ := ⌈2 / δ⌉₊
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos zero_lt_two hδ)).ne'
  refine ⟨M, q, hrM, hq1,
    fun H hMV hH ↦ hereditaryTestAcceptProb_eq_one_of_inClass hP hH hMV q,
    fun {V} _ _ H hMV hfar ↦ ?_⟩
  have hbad_gt : δ * ((Fintype.card V).choose M : ℝ) < (H.nonMemberSubsets P M : ℝ) := by
    by_contra hle
    obtain ⟨H', hH'P, hedit⟩ := hrem H hMV (not_lt.mp hle)
    exact (hfar H' hH'P).not_ge hedit
  let N := (Fintype.card V).choose M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.choose_pos hMV
  have hbad_le_N : H.nonMemberSubsets P M ≤ N := H.nonMemberSubsets_le_choose P M
  have hδ1 : δ ≤ 1 := by
    have : (H.nonMemberSubsets P M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbad_le_N
    exact le_of_mul_le_mul_right (by linarith : δ * (N : ℝ) ≤ 1 * (N : ℝ)) hNpos
  have hratio_le : (((N - H.nonMemberSubsets P M : ℕ) : ℝ) / (N : ℝ)) ≤ 1 - δ := by
    rw [Nat.cast_sub hbad_le_N, div_le_iff₀ hNpos]; linarith
  have hacc_le : H.hereditaryTestAcceptProb P M q ≤ 1 / 3 := by
    rw [hereditaryTestAcceptProb_eq_pow]
    exact (pow_le_pow_left₀ (by positivity) hratio_le q).trans
      (one_sub_pow_le_inv_three hδ1 ((div_le_iff₀ hδ).mp (Nat.le_ceil (2 / δ))))
  have hsum := H.hereditaryTestAcceptProb_add_rejectProb P hMV q
  linarith

end TauCeti.UniformHypergraph

/-! ### Alon–Shapira `r = 2` simple-graph specializations -/

section SimpleGraphSpecializations

private def simpleGraphOfUniform {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) : SimpleGraph V where
  Adj u v := {u, v} ∈ H.edges
  symm := ⟨fun _ _ h ↦ by rwa [pair_comm]⟩
  loopless := ⟨fun u h ↦ by have hc := H.edge_card {u, u} h; simp at hc⟩

private lemma toUniformHypergraph_simpleGraphOfUniform {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) [DecidableRel (simpleGraphOfUniform H).Adj] :
    (simpleGraphOfUniform H).toUniformHypergraph = H := by
  ext e; constructor
  · intro he
    obtain ⟨u, v, _, rfl⟩ :=
      card_eq_two.mp ((simpleGraphOfUniform H).toUniformHypergraph.edge_card e he)
    exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he
  · intro he
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (H.edge_card e he)
    exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr he

private lemma card_sdiff_edgeFinset_eq_toUniform {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    #(G.edgeFinset \ G'.edgeFinset) =
      #(G.toUniformHypergraph.edges \ G'.toUniformHypergraph.edges) := by
  refine card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he; rcases mem_sdiff.mp he with ⟨heG, heG'⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [Sym2.toFinset_mk_eq]
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG heG'
      exact mem_sdiff.mpr ⟨SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr heG,
        fun h ↦ heG' (SimpleGraph.insert_mem_toUniformHypergraph_edges.mp h)⟩
  · intro e₁ he₁ e₂ _ hEq
    have h₁ : ¬ e₁.IsDiag :=
      G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (mem_sdiff.mp he₁).1)
    induction e₁ using Sym2.inductionOn with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.inductionOn with
      | _ u₂ v₂ =>
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq; rw [Sym2.mk_isDiag_iff] at h₁
        have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by
          simpa using (hEq ▸ mem_insert_self u₁ {v₁} : u₁ ∈ ({u₂, v₂} : Finset V))
        have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
          simpa using (hEq ▸ mem_insert_of_mem (mem_singleton_self v₁) : v₁ ∈ ({u₂, v₂} : Finset V))
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact (h₁ rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (h₁ rfl).elim
  · intro s hs; rcases mem_sdiff.mp hs with ⟨hsG, hsG'⟩
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (G.toUniformHypergraph.edge_card s hsG)
    refine ⟨s(u, v), mem_sdiff.mpr ⟨?_, ?_⟩, Sym2.toFinset_mk_eq⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hsG
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact fun h ↦ hsG' (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr h)

private lemma card_symmDiff_edgeFinset_eq_editDist {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    #(G.edgeFinset ∆ G'.edgeFinset) = G.toUniformHypergraph.editDist G'.toUniformHypergraph := by
  rw [TauCeti.UniformHypergraph.editDist_def, Finset.symmDiff_def, Finset.symmDiff_def,
    card_union_of_disjoint disjoint_sdiff_sdiff, card_union_of_disjoint disjoint_sdiff_sdiff,
    card_sdiff_edgeFinset_eq_toUniform, card_sdiff_edgeFinset_eq_toUniform]

namespace SimpleGraph

/-- **Alon–Shapira Induced Graph Removal Lemma**: specialization of
`TauCeti.UniformHypergraph.induced_hypergraph_removal` to `r = 2` simple graphs. -/
theorem induced_graph_removal.{u}
    {P : ∀ n : ℕ, TauCeti.UniformHypergraph 2 (Fin n) → Prop}
    (hP : TauCeti.UniformHypergraph.IsHereditaryClass 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, 2 ≤ M ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        M ≤ Fintype.card V →
        (G.toUniformHypergraph.nonMemberSubsets P M : ℝ) ≤
          δ * ((Fintype.card V).choose M : ℝ) →
        ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
          TauCeti.UniformHypergraph.InClass P G'.toUniformHypergraph ∧
          (#(G.edgeFinset ∆ G'.edgeFinset) : ℝ) ≤ ε * ((Fintype.card V).choose 2 : ℝ) := by
  classical
  obtain ⟨δ, hδ, M, h2M, hrem⟩ :=
    TauCeti.UniformHypergraph.induced_hypergraph_removal.{u} (r := 2) le_rfl hP hε
  refine ⟨δ, hδ, M, h2M, fun {V} _ _ G _ hMV hbad ↦ ?_⟩
  obtain ⟨H', hH'P, hedit⟩ := hrem G.toUniformHypergraph hMV hbad
  let G' : SimpleGraph V := simpleGraphOfUniform H'
  have htoU : G'.toUniformHypergraph = H' := toUniformHypergraph_simpleGraphOfUniform H'
  refine ⟨G', inferInstance, htoU.symm ▸ hH'P, ?_⟩
  rwa [card_symmDiff_edgeFinset_eq_editDist, htoU]

/-- **Alon–Shapira Hereditary Graph Property Testability**: specialization of
`TauCeti.UniformHypergraph.exists_hereditaryTester` to `r = 2` simple graphs. -/
theorem exists_hereditaryTester.{u}
    {P : ∀ n : ℕ, TauCeti.UniformHypergraph 2 (Fin n) → Prop}
    (hP : TauCeti.UniformHypergraph.IsHereditaryClass 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M q : ℕ, 2 ≤ M ∧ 1 ≤ q ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        M ≤ Fintype.card V →
        TauCeti.UniformHypergraph.InClass P G.toUniformHypergraph →
        G.toUniformHypergraph.hereditaryTestAcceptProb P M q = 1) ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        M ≤ Fintype.card V →
        (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
          TauCeti.UniformHypergraph.InClass P G'.toUniformHypergraph →
          ε * ((Fintype.card V).choose 2 : ℝ) < (#(G.edgeFinset ∆ G'.edgeFinset) : ℝ)) →
        (2 : ℝ) / 3 ≤ G.toUniformHypergraph.hereditaryTestRejectProb P M q) := by
  classical
  obtain ⟨M, q, h2M, hq1, hcomp, hsound⟩ :=
    TauCeti.UniformHypergraph.exists_hereditaryTester.{u} (r := 2) le_rfl hP hε
  refine ⟨M, q, h2M, hq1, fun {V} _ _ G _ hMV hG ↦ hcomp G.toUniformHypergraph hMV hG,
    fun {V} _ _ G _ hMV hfar ↦ hsound G.toUniformHypergraph hMV fun H' hH'P ↦ ?_⟩
  let G' : SimpleGraph V := simpleGraphOfUniform H'
  have htoU : G'.toUniformHypergraph = H' := toUniformHypergraph_simpleGraphOfUniform H'
  have hdist := hfar G' (htoU.symm ▸ hH'P)
  rwa [card_symmDiff_edgeFinset_eq_editDist, htoU] at hdist

end SimpleGraph

end SimpleGraphSpecializations

/-! ### Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

namespace TauCeti.UniformHypergraph

/-- **Base Case (under standard Lean axioms) (Edgeless Class)**: induced `r`-uniform hypergraph
removal holds
unconditionally for the edgeless hereditary class with exact parameters `M = r` and `δ = ε`. -/
theorem induced_hypergraph_removal_edgeless.{u} {r : ℕ} {ε : ℝ}
    {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hbad : (H.nonMemberSubsets (fun _ K ↦ K.edges = ∅) r : ℝ) ≤
      ε * ((Fintype.card V).choose r : ℝ)) :
    ∃ H' : UniformHypergraph r V,
      InClass (fun _ K ↦ K.edges = ∅) H' ∧
      (H.editDist H' : ℝ) ≤ ε * ((Fintype.card V).choose r : ℝ) := by
  classical
  refine ⟨empty r V, ⟨Fintype.equivFin V, by
    dsimp only; rw [← card_eq_zero, card_edges_mapEquiv, edges_empty, card_empty]⟩, ?_⟩
  have hsub : H.edges ⊆ ((univ : Finset V).powersetCard r).filter
      fun U ↦ ¬ InClass (fun _ K ↦ K.edges = ∅) (H.induceSubtype U) := by
    intro e he
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, H.edge_card e he⟩, ?_⟩
    rintro ⟨eqv, hEq⟩
    have huniv : (univ : Finset e) ∈ (H.induceSubtype e).edges := by
      rw [mem_edges_induceSubtype_iff]
      have hmap : (univ : Finset e).map (Function.Embedding.subtype _) = e := by ext v; simp
      rwa [hmap]
    have hcard : #(H.induceSubtype e).edges = 0 := by
      rw [← card_edges_mapEquiv eqv, hEq, card_empty]
    exact absurd (card_pos.mpr ⟨univ, huniv⟩) (by omega)
  have hle : #H.edges ≤ H.nonMemberSubsets (fun _ K ↦ K.edges = ∅) r := by
    rw [nonMemberSubsets_def]; exact card_le_card hsub
  have hedit : H.editDist (empty r V) = #H.edges := by
    rw [editDist_def, edges_empty, ← bot_eq_empty, symmDiff_bot]
  rw [hedit]; exact (Nat.cast_le.mpr hle).trans hbad

/-- **Base Case (under standard Lean axioms) (Complete Class)**: induced `r`-uniform hypergraph
removal holds
unconditionally for the complete hereditary class with exact parameters `M = r` and `δ = ε`. -/
theorem induced_hypergraph_removal_complete.{u} {r : ℕ} {ε : ℝ}
    {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hbad : (H.nonMemberSubsets (fun n K ↦ K = complete r (Fin n)) r : ℝ) ≤
      ε * ((Fintype.card V).choose r : ℝ)) :
    ∃ H' : UniformHypergraph r V,
      InClass (fun n K ↦ K = complete r (Fin n)) H' ∧
      (H.editDist H' : ℝ) ≤ ε * ((Fintype.card V).choose r : ℝ) := by
  classical
  refine ⟨complete r V, ⟨Fintype.equivFin V, by
    ext e; rw [mem_mapEquiv_edges_iff, mem_edges_complete, mem_edges_complete, card_map]⟩, ?_⟩
  have hsub : (complete r V).edges \ H.edges ⊆ ((univ : Finset V).powersetCard r).filter
      fun U ↦ ¬ InClass (fun n K ↦ K = complete r (Fin n)) (H.induceSubtype U) := by
    intro e he; rcases mem_sdiff.mp he with ⟨heC, heNot⟩
    have hecard : #e = r := mem_edges_complete.mp heC
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, hecard⟩, ?_⟩
    rintro ⟨eqv, hEq⟩
    have huniv_in : (univ : Finset e).map eqv.toEmbedding ∈ ((H.induceSubtype e).mapEquiv eqv).edges
        := by rw [hEq, mem_edges_complete, card_map, card_univ, Fintype.card_coe, hecard]
    have huniv : (univ : Finset e) ∈ (H.induceSubtype e).edges :=
      map_mem_mapEquiv_edges_iff.mp huniv_in
    rw [mem_edges_induceSubtype_iff] at huniv
    have hmap : (univ : Finset e).map (Function.Embedding.subtype _) = e := by ext v; simp
    exact heNot (hmap ▸ huniv)
  have hle : #((complete r V).edges \ H.edges) ≤
      H.nonMemberSubsets (fun n K ↦ K = complete r (Fin n)) r := by
    rw [nonMemberSubsets_def]; exact card_le_card hsub
  have hedit : H.editDist (complete r V) = #((complete r V).edges \ H.edges) := by
    rw [editDist_def, Finset.symmDiff_def,
      sdiff_eq_empty_iff_subset.mpr fun e he ↦ mem_edges_complete.mpr (H.edge_card e he),
      empty_union]
  rw [hedit]; exact (Nat.cast_le.mpr hle).trans hbad

/-- **standard Lean axioms Non-Vacuity and Non-Tautology Witness**: for every `r : ℕ`, there
exist a
hereditary class `P₁` inhabited on the nontrivial carrier `Fin 2` and a class `P₂` that fails to be
hereditary. -/
theorem exists_nontrivial_isHereditaryClass_and_not (r : ℕ) :
    ∃ (P₁ P₂ : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop),
      IsHereditaryClass r P₁ ∧ (∃ H : UniformHypergraph r (Fin 2), P₁ 2 H) ∧
      ¬ IsHereditaryClass r P₂ := by
  refine ⟨fun _ H ↦ H.edges = ∅, fun n _ ↦ n = 2, isHereditaryClass_edgeless r,
    ⟨empty r (Fin 2), edges_empty⟩, fun hP₂ ↦ ?_⟩
  rcases hP₂.2 (H := empty r (Fin 2)) ∅ rfl with ⟨_, hEq⟩; simp at hEq

/-- **Sharpness (under standard Lean axioms) of Hereditariness**: dropping `IsHereditaryClass r P`
falsifies induced
hypergraph removal even for an isomorphism-invariant class `P` that is nonempty at every vertex
count. For every `r : ℕ` and `ε < 1`, there exists an isomorphism-invariant class `P` such that
for every `δ > 0` and `M ≥ r`, there is a hypergraph `H` on `Fin (M + 1)` with zero non-member
`M`-subsets yet edit distance strictly greater than `ε * ((M + 1).choose r)` from every member of
`InClass P`. -/
theorem not_induced_hypergraph_removal_without_hereditary (r : ℕ) {ε : ℝ} (hε1 : ε < 1) :
    ∃ P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop,
      (∀ ⦃n : ℕ⦄ ⦃H₁ H₂ : UniformHypergraph r (Fin n)⦄, H₁.IsIso H₂ → P n H₁ → P n H₂) ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ {M : ℕ}, r ≤ M →
        ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)),
          M ≤ n ∧
          (H.nonMemberSubsets P M : ℝ) ≤ δ * (n.choose M : ℝ) ∧
          ∀ H' : UniformHypergraph r (Fin n), InClass P H' →
            ε * (n.choose r : ℝ) < (H.editDist H' : ℝ) := by
  let P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop :=
    fun n H ↦ (Even n ∧ H.edges = ∅) ∨ (Odd n ∧ H = complete r (Fin n))
  refine ⟨P, fun _ _ _ hiso h₁ ↦ ?_, fun {δ} hδ {M} hrM ↦ ?_⟩
  · rcases h₁ with ⟨hev, hemp⟩ | ⟨hodd, hcomp⟩
    · exact Or.inl ⟨hev, (isHereditaryClass_edgeless r).1 hiso hemp⟩
    · exact Or.inr ⟨hodd, (isHereditaryClass_complete r).1 hiso hcomp⟩
  · have hchoose_pos : (0 : ℝ) < ((M + 1).choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ M + 1)
    rcases Nat.even_or_odd M with hMeven | hModd
    · refine ⟨M + 1, empty r (Fin (M + 1)), Nat.le_succ M, ?_, ?_⟩
      · have hzero : (empty r (Fin (M + 1))).nonMemberSubsets P M = 0 := by
          rw [nonMemberSubsets_eq_zero]; intro U hU
          refine ⟨Fintype.equivFin U, Or.inl ⟨by rwa [Fintype.card_coe, hU], ?_⟩⟩
          rw [induceSubtype_empty, ← card_eq_zero, card_edges_mapEquiv, edges_empty, card_empty]
        rw [hzero, Nat.cast_zero]; positivity
      · intro H' ⟨e, hH'⟩
        have hcomp_map : H'.mapEquiv e = complete r (Fin (Fintype.card (Fin (M + 1)))) := by
          rcases hH' with ⟨hev, _⟩ | ⟨_, hc⟩
          · rw [Fintype.card_fin] at hev
            exact (Nat.not_even_iff_odd.mpr hMeven.add_one hev).elim
          · exact hc
        have hcardH' : #H'.edges = (M + 1).choose r := by
          rw [← card_edges_mapEquiv e, hcomp_map, card_edges_complete, Fintype.card_fin,
            Fintype.card_fin]
        have hedit : (empty r (Fin (M + 1))).editDist H' = (M + 1).choose r := by
          rw [editDist_def, edges_empty, ← bot_eq_empty, bot_symmDiff, hcardH']
        rw [hedit]; nlinarith
    · refine ⟨M + 1, complete r (Fin (M + 1)), Nat.le_succ M, ?_, ?_⟩
      · have hzero : (complete r (Fin (M + 1))).nonMemberSubsets P M = 0 := by
          rw [nonMemberSubsets_eq_zero]; intro U hU
          refine ⟨Fintype.equivFin U, Or.inr ⟨by rwa [Fintype.card_coe, hU], ?_⟩⟩
          rw [induceSubtype_complete]; ext e
          rw [mem_mapEquiv_edges_iff, mem_edges_complete, mem_edges_complete, card_map]
        rw [hzero, Nat.cast_zero]; positivity
      · intro H' ⟨e, hH'⟩
        have hemp_map : (H'.mapEquiv e).edges = ∅ := by
          rcases hH' with ⟨_, hemp⟩ | ⟨hodd, _⟩
          · exact hemp
          · rw [Fintype.card_fin] at hodd
            exact (Nat.not_odd_iff_even.mpr (hModd.add_odd odd_one) hodd).elim
        have hH'empty : H'.edges = ∅ := by
          rw [← card_eq_zero, ← card_edges_mapEquiv e, hemp_map, card_empty]
        have hedit : (complete r (Fin (M + 1))).editDist H' = (M + 1).choose r := by
          rw [editDist_def, hH'empty, ← bot_eq_empty, symmDiff_bot, card_edges_complete,
            Fintype.card_fin]
        rw [hedit]; nlinarith

/-- **Sharpness (under standard Lean axioms) of `0 < ε`**: zero-edit-distance induced removal fails
for every `1 ≤ r`,
`δ > 0`, and `M ≥ r` on the edgeless hereditary class. A single-edge hypergraph on sufficiently
many vertices has at most `δ * (n.choose M)` non-member `M`-subsets yet is at edit distance `1 > 0`
from every edgeless hypergraph. -/
theorem not_induced_hypergraph_removal_zero_eps {r : ℕ} (hr : 1 ≤ r)
    {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hrM : r ≤ M) :
    ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      M ≤ n ∧
      (H.nonMemberSubsets (fun _ K ↦ K.edges = ∅) M : ℝ) ≤ δ * (n.choose M : ℝ) ∧
      ∀ H' : UniformHypergraph r (Fin n), InClass (fun _ K ↦ K.edges = ∅) H' →
        (0 : ℝ) * (n.choose r : ℝ) < (H.editDist H' : ℝ) := by
  classical
  let n : ℕ := max M (⌈(M : ℝ) / δ⌉₊ + 1)
  have hMn : M ≤ n := le_max_left _ _
  have hrn : r ≤ n := hrM.trans hMn
  have hM1 : 1 ≤ M := hr.trans hrM
  let e₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.val < r
  have he₀_card : #e₀ = r := by
    have hbij : #e₀ = #(range r) :=
      card_bij (fun i _ ↦ i.val) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦
          ⟨⟨k, (mem_range.mp hk).trans_le hrn⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩
    rw [hbij, card_range]
  let H : UniformHypergraph r (Fin n) :=
    { edges := {e₀}
      edge_card := fun e he ↦ (mem_singleton.mp he) ▸ he₀_card }
  refine ⟨n, H, hMn, ?_, ?_⟩
  · let v₀ : Fin n := ⟨0, by omega⟩
    have hv₀ : v₀ ∈ e₀ := mem_filter.mpr ⟨mem_univ _, show (0 : ℕ) < r by omega⟩
    have hbad_sub : ((univ : Finset (Fin n)).powersetCard M).filter
        (fun U ↦ ¬ InClass (fun _ K ↦ K.edges = ∅) (H.induceSubtype U)) ⊆
        ((univ : Finset (Fin n)).powersetCard M).filter (v₀ ∈ ·) := by
      intro U hU; rcases mem_filter.mp hU with ⟨hUM, hnot⟩
      refine mem_filter.mpr ⟨hUM, ?_⟩
      by_contra hv₀U
      refine hnot ⟨Fintype.equivFin U, ?_⟩
      dsimp only
      rw [← card_eq_zero, card_edges_mapEquiv, card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_edges_induceSubtype_iff] at he
      rcases mem_map.mp ((mem_singleton.mp he) ▸ hv₀ :
        v₀ ∈ e.map (Function.Embedding.subtype _)) with ⟨⟨w, hw⟩, _, hEqv⟩
      exact hv₀U (hEqv ▸ hw)
    have hcontain : #(((univ : Finset (Fin n)).powersetCard M).filter (v₀ ∈ ·)) =
        (n - 1).choose (M - 1) := by
      have hbij : #(((univ : Finset (Fin n)).powersetCard M).filter (v₀ ∈ ·)) =
          #((univ.erase v₀).powersetCard (M - 1)) := by
        refine card_bij (fun U _ ↦ U.erase v₀) (fun U hU ↦ ?_)
          (fun U₁ hU₁ U₂ hU₂ hEq ↦ by
            rw [← insert_erase (mem_filter.mp hU₁).2, ← insert_erase (mem_filter.mp hU₂).2, hEq])
          (fun W hW ↦ ?_)
        · rcases mem_filter.mp hU with ⟨hUM, hvU⟩
          exact mem_powersetCard.mpr ⟨erase_subset_erase v₀ (subset_univ U),
            by rw [card_erase_of_mem hvU, (mem_powersetCard.mp hUM).2]⟩
        · rcases mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
          have hv₀W : v₀ ∉ W := fun h ↦ (mem_erase.mp (hWsub h)).1 rfl
          refine ⟨insert v₀ W, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
            mem_insert_self v₀ W⟩, erase_insert hv₀W⟩
          rw [card_insert_of_notMem hv₀W, hWcard, Nat.sub_add_cancel hM1]
      rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
    have hle_choose : H.nonMemberSubsets (fun _ K ↦ K.edges = ∅) M ≤ (n - 1).choose (M - 1) := by
      rw [nonMemberSubsets_def]; exact (card_le_card hbad_sub).trans_eq hcontain
    have habsorb : n * (n - 1).choose (M - 1) = M * n.choose M := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (M - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hM1' : M - 1 + 1 = M := by omega
      rw [hn1, hM1'] at h; linarith
    have hM_le_δn : (M : ℝ) ≤ δ * (n : ℝ) := by
      have h1 : (M : ℝ) / δ ≤ (⌈(M : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(M : ℝ) / δ⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right M _)
      exact (div_le_iff₀ hδ).mp (h1.trans h2) |> fun h ↦ by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hreal_abs : (n : ℝ) * ((n - 1).choose (M - 1) : ℝ) = (M : ℝ) * (n.choose M : ℝ) := by
      exact_mod_cast habsorb
    have hbound : ((n - 1).choose (M - 1) : ℝ) ≤ δ * (n.choose M : ℝ) := by
      have hch_nonneg : (0 : ℝ) ≤ (n.choose M : ℝ) := Nat.cast_nonneg _
      exact le_of_mul_le_mul_left (by rw [hreal_abs]; nlinarith) hn_pos
    exact (Nat.cast_le.mpr hle_choose).trans hbound
  · intro H' ⟨e, hH'⟩
    have hH'empty : H'.edges = ∅ := by
      rw [← card_eq_zero, ← card_edges_mapEquiv e, hH', card_empty]
    have hedit : H.editDist H' = 1 := by
      rw [editDist_def, hH'empty, ← bot_eq_empty, symmDiff_bot]; simp [H]
    rw [hedit]; norm_num

end TauCeti.UniformHypergraph
