/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.Combinatorics.MatchingEnumeration.Basic

/-!
# Matching Simplicial Complexes of Simple Graphs

This module develops the matching simplicial complex `SimpleGraph.matchingComplex` and the
ambient matching precomplex `SimpleGraph.matchingPrecomplex` of an arbitrary simple graph `G`
under standard Lean axioms, establishing their line-graph independence characterization, flag
structure, isomorphism functoriality, face-poset equivalence, finite vertex-cardinality bounds,
and exact face-vector, matching-polynomial, complete-graph, and Euler–Poincaré identities.

## Main definitions

* `SimpleGraph.matchingComplex`: the matching simplicial complex `G.lineGraphᶜ.cliqueComplex` on
  `G.edgeSet`.
* `SimpleGraph.matchingPrecomplex`: the ambient matching precomplex of nonempty finite matching
  sets on `Sym2 V`.
* `SimpleGraph.matchingComplexFaceOrderIso`: canonical order isomorphism between the face posets
  of `G.matchingComplex` and `G.matchingPrecomplex`.
* `SimpleGraph.Iso.matchingComplexEquiv`: simplicial equivalence of matching complexes induced by
  a graph isomorphism `G ≃g H`.
* `SimpleGraph.Aut.toMatchingComplexAut`: canonical group homomorphism from `G.Aut` to simplicial
  automorphisms of `G.matchingComplex`.

## Main results

* `SimpleGraph.compl_lineGraph_adj_iff`, `SimpleGraph.mem_matchingComplex_iff`,
  `SimpleGraph.mem_matchingComplex_iff_isMatchingSet`,
  `SimpleGraph.mem_matchingComplex_iff_pairwiseDisjoint`,
  `SimpleGraph.mem_matchingComplex_iff_disjoint_toFinset`,
  `SimpleGraph.oneSkeleton_matchingComplex`, `SimpleGraph.isFlag_matchingComplex`,
  `SimpleGraph.isFlag_matchingPrecomplex`: complement line-graph independence and flagness.
* `SimpleGraph.map_val_matchingComplex`, `SimpleGraph.two_mul_card_le_of_mem_matchingComplex`,
  `SimpleGraph.card_le_div_two_of_mem_matchingComplex`: ambient pushforward and finite
  vertex-cardinality bounds.
* `SimpleGraph.faceCount_matchingComplex`, `SimpleGraph.augFaceCount_matchingComplex`,
  `SimpleGraph.fPolynomial_matchingComplex`, `SimpleGraph.eulerChar_matchingComplex`,
  `SimpleGraph.reducedEulerChar_matchingComplex_eq_neg_eval_matchingGeneratingPolynomial`,
  `SimpleGraph.bettiNumber_matchingComplex_eq_zero_of_bound`,
  `SimpleGraph.eulerChar_matchingComplex_eq_sum_bettiNumber`: face-vector, matching generating
  polynomial, Betti-number vanishing, and Euler–Poincaré identities.
* `SimpleGraph.edgeMatchingCount_top`, `SimpleGraph.faceCount_matchingComplex_top`: exact
  double-factorial matching and face counts for complete graphs `K_n`.
* `SimpleGraph.matchingComplex_eq_bot_of_card_le_three`,
  `SimpleGraph.matchingComplex_top_fin_three`, `SimpleGraph.matchingComplex_top_fin_four_ne_bot`,
  `SimpleGraph.eulerChar_matchingComplex_top_fin_three`,
  `SimpleGraph.eulerChar_matchingComplex_top_fin_four`: concrete separation examples for `K_3`
  and `K_4`.

## References

* Serge Bouc, *Homologie de certains ensembles de 2-sous-groupes des groupes symétriques*,
  Journal of Algebra 150 (1992), 158–186, `doi:10.1016/s0021-8693(05)80054-7`.
* Anders Björner, László Lovász, Siniša T. Vrećica, and Rade T. Živaljević, *Chessboard
  Complexes and Matching Complexes*, Journal of the London Mathematical Society 49 (1994), 25–39,
  `doi:10.1112/jlms/49.1.25`.
* Jakob Jonsson, *Simplicial Complexes of Graphs*, Lecture Notes in Mathematics, vol. 1928,
  Springer-Verlag, Berlin, 2007, `doi:10.1007/978-3-540-75859-4`.
* Dmitry N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in
  Mathematics, vol. 21, Springer-Verlag, Berlin, 2007, `doi:10.1007/978-3-540-71962-5`.
* Anupam Mondal, Sajal Mukherjee, Kuldeep Saha, *Corrigendum to "Topology of matching complexes
  of complete graphs via discrete Morse theory'' [arXiv:2305.02973, Discrete Math. Theor.
  Comput. Sci. 26:3#13 (2024)]*, arXiv:2505.01477 (2025) (source licensed under CC BY 4.0).

## Tags

matching complex, simplicial complex, line graph, flag complex, matching polynomial,
Euler characteristic
-/

public section

open scoped Finset Nat

namespace SimpleGraph

/-! ### 1. Matching Simplicial Complexes and Ambient Matching Precomplexes -/

section MatchingComplexDefs

variable {V : Type*}

private lemma disjoint_sym2_set_iff_toFinset [DecidableEq V] {e₁ e₂ : Sym2 V} :
    Disjoint (e₁ : Set V) (e₂ : Set V) ↔ Disjoint e₁.toFinset e₂.toFinset := by
  rw [Set.disjoint_left, Finset.disjoint_left]; simp [Sym2.mem_toFinset]

/-- Two edges in `G.edgeSet` are adjacent in `G.lineGraphᶜ` iff they are distinct and disjoint. -/
theorem compl_lineGraph_adj_iff {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.lineGraphᶜ.Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ Disjoint (e₁.val : Set V) (e₂.val : Set V) := by
  rw [compl_adj, lineGraph_adj_iff_exists]
  refine and_congr_right fun hne ↦ ?_
  rw [not_and, Set.disjoint_left]
  exact ⟨fun h _ hv₁ hv₂ ↦ h hne ⟨_, hv₁, hv₂⟩, fun h _ ⟨_, hv₁, hv₂⟩ ↦ h hv₁ hv₂⟩

/-- Over `[DecidableEq V]`, adjacency in `G.lineGraphᶜ` is endpoint-finset disjointness. -/
theorem compl_lineGraph_adj_iff_disjoint_toFinset [DecidableEq V] {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} :
    G.lineGraphᶜ.Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ Disjoint e₁.val.toFinset e₂.val.toFinset := by
  rw [compl_lineGraph_adj_iff, disjoint_sym2_set_iff_toFinset]

/-- The **matching simplicial complex** `G.matchingComplex` on `G.edgeSet`, defined as the Whitney
clique complex of `G.lineGraphᶜ`. -/
def matchingComplex (G : SimpleGraph V) : AbstractSimplicialComplex G.edgeSet :=
  G.lineGraphᶜ.cliqueComplex

/-- Definitional equation for `SimpleGraph.matchingComplex`. -/
theorem matchingComplex_def (G : SimpleGraph V) :
    G.matchingComplex = G.lineGraphᶜ.cliqueComplex := by rfl

/-- `G.matchingComplex` equals the Whitney clique complex of `G.lineGraphᶜ`. -/
theorem matchingComplex_eq_cliqueComplex_compl_lineGraph (G : SimpleGraph V) :
    G.matchingComplex = G.lineGraphᶜ.cliqueComplex := by rfl

/-- The `1`-skeleton of `G.matchingComplex` is `G.lineGraphᶜ`. -/
@[simp]
theorem oneSkeleton_matchingComplex (G : SimpleGraph V) :
    G.matchingComplex.oneSkeleton = G.lineGraphᶜ := by
  rw [matchingComplex_def, oneSkeleton_cliqueComplex]

/-- Explicit Finset pairwise-disjoint characterization of faces of `G.matchingComplex`. -/
theorem mem_matchingComplex_iff_pairwiseDisjoint {G : SimpleGraph V} {σ : Finset G.edgeSet} :
    σ ∈ G.matchingComplex ↔
      σ.Nonempty ∧
        ∀ ⦃e₁⦄, e₁ ∈ σ → ∀ ⦃e₂⦄, e₂ ∈ σ → e₁ ≠ e₂ →
          Disjoint (e₁.val : Set V) (e₂.val : Set V) := by
  rw [matchingComplex_def, mem_cliqueComplex_iff, isClique_iff]
  exact and_congr_right fun _ ↦ ⟨fun h e₁ h₁ e₂ h₂ hne ↦ (compl_lineGraph_adj_iff.mp
    (h h₁ h₂ hne)).2, fun h e₁ h₁ e₂ h₂ hne ↦ compl_lineGraph_adj_iff.mpr ⟨hne, h h₁ h₂ hne⟩⟩

/-- Membership characterization for `G.matchingComplex` via `Set.Pairwise` disjointness. -/
@[simp, grind =]
theorem mem_matchingComplex_iff {G : SimpleGraph V} {σ : Finset G.edgeSet} :
    σ ∈ G.matchingComplex ↔
      σ.Nonempty ∧
        (Subtype.val '' (σ : Set G.edgeSet)).Pairwise fun e₁ e₂ ↦
          Disjoint (e₁ : Set V) (e₂ : Set V) := by
  rw [mem_matchingComplex_iff_pairwiseDisjoint]
  refine and_congr_right fun _ ↦ ⟨?_, fun h e₁ h₁ e₂ h₂ hne ↦
    h ⟨e₁, h₁, rfl⟩ ⟨e₂, h₂, rfl⟩ (Subtype.val_injective.ne hne)⟩
  rintro h _ ⟨e₁, h₁, rfl⟩ _ ⟨e₂, h₂, rfl⟩ hne
  exact h h₁ h₂ (fun heq ↦ hne (congrArg Subtype.val heq))

/-- Characterization of faces of `G.matchingComplex` via `SimpleGraph.IsMatchingSet`. -/
theorem mem_matchingComplex_iff_isMatchingSet {G : SimpleGraph V} {σ : Finset G.edgeSet} :
    σ ∈ G.matchingComplex ↔
      σ.Nonempty ∧ G.IsMatchingSet (Subtype.val '' (σ : Set G.edgeSet)) := by
  rw [mem_matchingComplex_iff, isMatchingSet_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hp ↦ ⟨by rintro _ ⟨e, _, rfl⟩; exact e.property, hp⟩, And.right⟩

/-- Over `[DecidableEq V]`, `σ ∈ G.matchingComplex` iff distinct edges have disjoint `toFinset`. -/
theorem mem_matchingComplex_iff_disjoint_toFinset [DecidableEq V] {G : SimpleGraph V}
    {σ : Finset G.edgeSet} :
    σ ∈ G.matchingComplex ↔
      σ.Nonempty ∧
        ∀ ⦃e₁⦄, e₁ ∈ σ → ∀ ⦃e₂⦄, e₂ ∈ σ → e₁ ≠ e₂ → Disjoint e₁.val.toFinset e₂.val.toFinset := by
  simp_rw [mem_matchingComplex_iff_pairwiseDisjoint, disjoint_sym2_set_iff_toFinset]

/-- Every single edge of `G` forms a `0`-simplex of `G.matchingComplex`. -/
theorem singleton_mem_matchingComplex (G : SimpleGraph V) (e : G.edgeSet) :
    ({e} : Finset G.edgeSet) ∈ G.matchingComplex :=
  G.matchingComplex.singleton_mem e

/-- The **ambient matching precomplex** `G.matchingPrecomplex` on `Sym2 V`. -/
def matchingPrecomplex (G : SimpleGraph V) : PreAbstractSimplicialComplex (Sym2 V) where
  faces := {M : Finset (Sym2 V) | M.Nonempty ∧ G.IsMatchingSet (M : Set (Sym2 V))}
  isRelLowerSet_faces := fun {_} ⟨hMne, hM⟩ ↦
    ⟨hMne, fun _ hNM hNne ↦ ⟨hNne, hM.mono (Finset.coe_subset.mpr hNM)⟩⟩

/-- Definitional equation for `SimpleGraph.matchingPrecomplex`. -/
theorem matchingPrecomplex_def (G : SimpleGraph V) :
    G.matchingPrecomplex =
      { faces := {M : Finset (Sym2 V) | M.Nonempty ∧ G.IsMatchingSet (M : Set (Sym2 V))}
        isRelLowerSet_faces := fun {_} ⟨hMne, hM⟩ ↦
          ⟨hMne, fun _ hNM hNne ↦ ⟨hNne, hM.mono (Finset.coe_subset.mpr hNM)⟩⟩ } := by rfl

/-- Membership characterization for `G.matchingPrecomplex`. -/
@[simp, grind =]
theorem mem_matchingPrecomplex_iff {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    M ∈ G.matchingPrecomplex ↔ M.Nonempty ∧ G.IsMatchingSet (M : Set (Sym2 V)) := by rfl

/-- Monotonicity of `matchingPrecomplex` with respect to subgraph inclusion. -/
theorem matchingPrecomplex_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.matchingPrecomplex ≤ H.matchingPrecomplex :=
  fun _ ⟨hne, hM⟩ ↦ ⟨hne, hM.of_le hGH⟩

/-- The ambient matching precomplex of `⊥` is `⊥`. -/
@[simp]
theorem matchingPrecomplex_bot : (⊥ : SimpleGraph V).matchingPrecomplex = ⊥ := by
  refine SetLike.ext fun M ↦ ?_
  rw [mem_matchingPrecomplex_iff, isMatchingSet_iff, edgeSet_bot, Set.subset_empty_iff,
    Finset.coe_eq_empty]
  exact ⟨fun ⟨hne, hM, _⟩ ↦ Finset.not_nonempty_empty (hM ▸ hne), False.elim⟩

/-- Pushing `σ : Finset G.edgeSet` along `Subtype.val` lands in `G.matchingPrecomplex` iff
`σ ∈ G.matchingComplex`. -/
theorem map_subtype_mem_matchingPrecomplex_iff {G : SimpleGraph V} {σ : Finset G.edgeSet} :
    σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.matchingPrecomplex ↔
      σ ∈ G.matchingComplex := by
  rw [mem_matchingPrecomplex_iff, mem_matchingComplex_iff_isMatchingSet, Finset.map_nonempty,
    Finset.coe_map]
  rfl

private def liftMatchingFinset {G : SimpleGraph V} (M : Finset (Sym2 V))
    (hsub : (M : Set (Sym2 V)) ⊆ G.edgeSet) : Finset G.edgeSet :=
  M.attach.map
    { toFun := fun x ↦ ⟨x.val, hsub x.property⟩
      inj' := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl }

private lemma map_val_liftMatchingFinset {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hsub : (M : Set (Sym2 V)) ⊆ G.edgeSet) :
    (liftMatchingFinset M hsub).map ⟨Subtype.val, Subtype.val_injective⟩ = M := by
  ext e
  simp only [liftMatchingFinset, Finset.mem_map, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨by rintro ⟨_, ⟨a₁, rfl⟩, rfl⟩; exact a₁.property,
    fun he ↦ ⟨⟨e, hsub he⟩, ⟨⟨e, he⟩, rfl⟩, rfl⟩⟩

private lemma liftMatchingFinset_map_val {G : SimpleGraph V} (σ : Finset G.edgeSet)
    (hsub : ((σ.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      G.edgeSet) :
    liftMatchingFinset (σ.map ⟨Subtype.val, Subtype.val_injective⟩) hsub = σ :=
  Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ (map_val_liftMatchingFinset hsub)

/-- Over `[DecidableEq V]`, mapping `G.matchingComplex` along `Subtype.val` yields
`G.matchingPrecomplex`. -/
theorem map_val_matchingComplex [DecidableEq V] (G : SimpleGraph V) :
    G.matchingComplex.toPreAbstractSimplicialComplex.map Subtype.val = G.matchingPrecomplex := by
  have himg (τ : Finset G.edgeSet) :
      τ.image Subtype.val = τ.map ⟨Subtype.val, Subtype.val_injective⟩ := by ext; simp
  refine SetLike.ext fun M ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨?_, fun hM ↦ ?_⟩
  · rintro ⟨σ, hσ, rfl⟩; rwa [himg, map_subtype_mem_matchingPrecomplex_iff]
  · have hsub := (mem_matchingPrecomplex_iff.mp hM).2.1
    refine ⟨liftMatchingFinset M hsub, ?_, by rw [himg, map_val_liftMatchingFinset]⟩
    rwa [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      ← map_subtype_mem_matchingPrecomplex_iff, map_val_liftMatchingFinset]

/-- Canonical order isomorphism between the face posets of `G.matchingComplex` and
`G.matchingPrecomplex`. -/
def matchingComplexFaceOrderIso (G : SimpleGraph V) :
    TauCeti.SetLike.Face G.matchingComplex ≃o TauCeti.SetLike.Face G.matchingPrecomplex where
  toFun σ := ⟨σ.val.map ⟨Subtype.val, Subtype.val_injective⟩,
    map_subtype_mem_matchingPrecomplex_iff.mpr σ.property⟩
  invFun M := ⟨liftMatchingFinset M.val (mem_matchingPrecomplex_iff.mp M.property).2.1, by
    rw [← map_subtype_mem_matchingPrecomplex_iff, map_val_liftMatchingFinset]; exact M.property⟩
  left_inv σ := Subtype.ext (liftMatchingFinset_map_val σ.val
    (mem_matchingPrecomplex_iff.mp (map_subtype_mem_matchingPrecomplex_iff.mpr σ.property)).2.1)
  right_inv M := Subtype.ext
    (map_val_liftMatchingFinset (mem_matchingPrecomplex_iff.mp M.property).2.1)
  map_rel_iff' {σ τ} := Finset.map_subset_map

/-- Underlying finset of `matchingComplexFaceOrderIso G σ`. -/
@[simp, grind =]
theorem coe_matchingComplexFaceOrderIso_apply (G : SimpleGraph V)
    (σ : TauCeti.SetLike.Face G.matchingComplex) :
    (G.matchingComplexFaceOrderIso σ : Finset (Sym2 V)) =
      σ.val.map ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

/-- Pushing `(matchingComplexFaceOrderIso G).symm M` along `Subtype.val` recovers `M`. -/
@[simp]
theorem map_coe_matchingComplexFaceOrderIso_symm_apply (G : SimpleGraph V)
    (M : TauCeti.SetLike.Face G.matchingPrecomplex) :
    ((G.matchingComplexFaceOrderIso.symm M : Finset G.edgeSet).map
      ⟨Subtype.val, Subtype.val_injective⟩) = M.val :=
  map_val_liftMatchingFinset (mem_matchingPrecomplex_iff.mp M.property).2.1

end MatchingComplexDefs

/-! ### 2. Flag Structure, Functoriality, and Vertex-Cardinality Bounds -/

section StructuralAndFunctoriality

variable {V W U : Type*}

/-- Every matching simplicial complex `G.matchingComplex` is a flag complex. -/
theorem isFlag_matchingComplex (G : SimpleGraph V) : G.matchingComplex.IsFlag := by
  rw [matchingComplex_def]; exact G.lineGraphᶜ.isFlag_cliqueComplex

/-- The flag closure of `G.matchingComplex` equals `G.matchingComplex`. -/
@[simp]
theorem flagClosure_matchingComplex (G : SimpleGraph V) :
    G.matchingComplex.flagClosure = G.matchingComplex :=
  AbstractSimplicialComplex.flagClosure_eq_self_iff.mpr G.isFlag_matchingComplex

/-- Every ambient matching precomplex `G.matchingPrecomplex` is a flag precomplex. -/
theorem isFlag_matchingPrecomplex (G : SimpleGraph V) : G.matchingPrecomplex.IsFlag := by
  classical
  rw [PreAbstractSimplicialComplex.isFlag_iff]
  intro M hMne hle2
  rw [mem_matchingPrecomplex_iff, isMatchingSet_iff]
  refine ⟨hMne, fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
  · exact (mem_matchingPrecomplex_iff.mp (hle2 (Finset.singleton_nonempty e)
      (Finset.singleton_subset_iff.mpr he) (by simp))).2.1 (Finset.mem_singleton_self e)
  · exact (mem_matchingPrecomplex_iff.mp (hle2 (Finset.insert_nonempty e₁ {e₂})
      (Finset.insert_subset_iff.mpr ⟨h₁, Finset.singleton_subset_iff.mpr h₂⟩)
      (by rw [Finset.card_pair hne]))).2.2 (Finset.mem_insert_self e₁ {e₂})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)) hne

/-- A graph isomorphism `e : G ≃g H` induces a simplicial equivalence between matching complexes. -/
def Iso.matchingComplexEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      G.matchingComplex.toPreAbstractSimplicialComplex
      H.matchingComplex.toPreAbstractSimplicialComplex where
  toEquiv := e.lineGraph.toEquiv
  map_mem_iff' σ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      matchingComplex_def, matchingComplex_def]
    have hEq : e.lineGraph.toEquiv.toEmbedding =
        e.lineGraph.compl.toCliqueComplexEquiv.toEquiv.toEmbedding :=
      Function.Embedding.ext fun x ↦ (Iso.compl_apply e.lineGraph x).symm
    rw [hEq]
    exact e.lineGraph.compl.toCliqueComplexEquiv.map_mem_iff σ

/-- Underlying vertex equivalence of `Iso.matchingComplexEquiv`. -/
theorem Iso.matchingComplexEquiv_def {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e.matchingComplexEquiv.toEquiv = e.lineGraph.toEquiv := by rfl

/-- Action of `Iso.matchingComplexEquiv` on an edge `x : G.edgeSet`. -/
@[simp, grind =]
theorem Iso.matchingComplexEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : G.edgeSet) : (e.matchingComplexEquiv x : Sym2 W) = Sym2.map e x.val := by rfl

/-- `Iso.matchingComplexEquiv` preserves `Iso.refl`. -/
@[simp]
theorem Iso.matchingComplexEquiv_refl (G : SimpleGraph V) :
    (Iso.refl : G ≃g G).matchingComplexEquiv =
      PreAbstractSimplicialComplex.SimplicialEquiv.refl
        G.matchingComplex.toPreAbstractSimplicialComplex := by
  refine PreAbstractSimplicialComplex.SimplicialEquiv.ext (Equiv.ext fun _ ↦ Subtype.ext ?_); simp

/-- `Iso.matchingComplexEquiv` commutes with `.symm`. -/
@[simp]
theorem Iso.matchingComplexEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e.symm.matchingComplexEquiv = e.matchingComplexEquiv.symm := by
  refine PreAbstractSimplicialComplex.SimplicialEquiv.ext (Equiv.ext fun y ↦ Subtype.ext ?_)
  have hval : Sym2.map e ((e.matchingComplexEquiv.symm y : G.edgeSet) : Sym2 V) = y.val :=
    congrArg Subtype.val (e.matchingComplexEquiv.apply_symm_apply y)
  calc Sym2.map e.symm y.val
      = Sym2.map e.symm (Sym2.map e ((e.matchingComplexEquiv.symm y : G.edgeSet) : Sym2 V)) := by
          rw [hval]
    _ = ((e.matchingComplexEquiv.symm y : G.edgeSet) : Sym2 V) := by
          simp [Sym2.map_map, e.symm_apply_apply]

/-- `Iso.matchingComplexEquiv` commutes with `Iso.comp`. -/
@[simp]
theorem Iso.matchingComplexEquiv_comp {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (e₂ : H ≃g K) (e₁ : G ≃g H) :
    (e₂.comp e₁).matchingComplexEquiv =
      e₁.matchingComplexEquiv.trans e₂.matchingComplexEquiv := by
  refine PreAbstractSimplicialComplex.SimplicialEquiv.ext (Equiv.ext fun _ ↦ Subtype.ext ?_)
  simp [PreAbstractSimplicialComplex.SimplicialEquiv.trans_apply, Sym2.map_map]

/-- Canonical group homomorphism from `G.Aut` to simplicial automorphisms of `G.matchingComplex`. -/
def Aut.toMatchingComplexAut (G : SimpleGraph V) :
    G.Aut →* PreAbstractSimplicialComplex.SimplicialAut
      G.matchingComplex.toPreAbstractSimplicialComplex where
  toFun e := e.matchingComplexEquiv
  map_one' := Iso.matchingComplexEquiv_refl G
  map_mul' f g := Iso.matchingComplexEquiv_comp f g

/-- Definitional unfolding of `Aut.toMatchingComplexAut`. -/
theorem Aut.toMatchingComplexAut_def (G : SimpleGraph V) (e : G.Aut) :
    Aut.toMatchingComplexAut G e = e.matchingComplexEquiv := by rfl

/-- Action of `Aut.toMatchingComplexAut` on an edge `x : G.edgeSet`. -/
@[simp, grind =]
theorem Aut.toMatchingComplexAut_apply (G : SimpleGraph V) (e : G.Aut) (x : G.edgeSet) :
    (Aut.toMatchingComplexAut G e x : Sym2 V) = Sym2.map e x.val := by rfl

/-- Every face `M` of `G.matchingPrecomplex` on a finite vertex set satisfies
`2 * M.card ≤ Fintype.card V`. -/
theorem two_mul_card_le_of_mem_matchingPrecomplex [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : M ∈ G.matchingPrecomplex) :
    2 * M.card ≤ Fintype.card V := by
  classical
  exact (isEdgeMatching_iff_isKMatching.mp ⟨(mem_matchingPrecomplex_iff.mp hM).2, rfl⟩).card_le

/-- Every face `M` of `G.matchingPrecomplex` satisfies `M.card ≤ Fintype.card V / 2`. -/
theorem card_le_div_two_of_mem_matchingPrecomplex [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : M ∈ G.matchingPrecomplex) :
    M.card ≤ Fintype.card V / 2 := by
  have := two_mul_card_le_of_mem_matchingPrecomplex hM; omega

/-- Every face `σ` of `G.matchingComplex` on a finite vertex set satisfies
`2 * σ.card ≤ Fintype.card V`. -/
theorem two_mul_card_le_of_mem_matchingComplex [Fintype V] {G : SimpleGraph V}
    {σ : Finset G.edgeSet} (hσ : σ ∈ G.matchingComplex) :
    2 * σ.card ≤ Fintype.card V := by
  simpa using two_mul_card_le_of_mem_matchingPrecomplex
    (map_subtype_mem_matchingPrecomplex_iff.mpr hσ)

/-- Every face `σ` of `G.matchingComplex` on a finite vertex set satisfies
`σ.card ≤ Fintype.card V / 2`. -/
theorem card_le_div_two_of_mem_matchingComplex [Fintype V] {G : SimpleGraph V}
    {σ : Finset G.edgeSet} (hσ : σ ∈ G.matchingComplex) :
    σ.card ≤ Fintype.card V / 2 := by
  have := two_mul_card_le_of_mem_matchingComplex hσ; omega

/-- On `[Finite V]`, `G.matchingComplex` has finitely many faces. -/
theorem finite_faces_matchingComplex [Finite V] (G : SimpleGraph V) :
    G.matchingComplex.faces.Finite := Set.toFinite _

/-- On `[Finite V]`, `G.matchingPrecomplex` has finitely many faces. -/
theorem finite_faces_matchingPrecomplex [Finite V] (G : SimpleGraph V) :
    G.matchingPrecomplex.faces.Finite := Set.toFinite _

/-- Simplicial Betti numbers of `G.matchingComplex` vanish for `n ≥ Fintype.card V / 2`. -/
theorem bettiNumber_matchingComplex_eq_zero_of_bound [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] (𝔽 : Type*) [DivisionRing 𝔽] {n : ℕ}
    (hn : Fintype.card V / 2 ≤ n) :
    G.matchingComplex.bettiNumber 𝔽 n = 0 :=
  AbstractSimplicialComplex.bettiNumber_eq_zero_of_bound 𝔽
    (fun _ hσ ↦ card_le_div_two_of_mem_matchingComplex hσ) hn

/-- Euler–Poincaré Betti-number alternating sum for `G.matchingComplex`. -/
theorem eulerChar_matchingComplex_eq_sum_bettiNumber [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] (𝔽 : Type*) [DivisionRing 𝔽] :
    G.matchingComplex.eulerChar =
      ∑ n ∈ Finset.range (Fintype.card V / 2),
        (-1 : ℤ) ^ n * (G.matchingComplex.bettiNumber 𝔽 n : ℤ) :=
  G.matchingComplex.eulerChar_eq_sum_bettiNumber 𝔽
    (fun _ hσ ↦ card_le_div_two_of_mem_matchingComplex hσ)

end StructuralAndFunctoriality

/-! ### 3. Face Vectors, Matching Polynomials, Complete Graphs, and Euler Characteristic -/

section FaceVectorAndEnumeration

variable {V : Type*}

/-- `f_k(G.matchingPrecomplex)` equals `G.edgeMatchingCount (k + 1)`. -/
@[simp]
theorem faceCount_matchingPrecomplex [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.matchingPrecomplex.faceCount k = G.edgeMatchingCount (k + 1) := by
  classical
  rw [PreAbstractSimplicialComplex.faceCount_def, edgeMatchingCount_eq_card_edgeMatchings]
  have hfin : {M : Finset (Sym2 V) | M ∈ G.matchingPrecomplex ∧ M.card = k + 1}.Finite :=
    Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  congr 1; ext M
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred, mem_matchingPrecomplex_iff,
    mem_edgeMatchings_iff, isEdgeMatching_iff_isMatchingSet]
  exact ⟨fun ⟨⟨_, hM⟩, hc⟩ ↦ ⟨hM, hc⟩,
    fun ⟨hM, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hM⟩, hc⟩⟩

/-- `f_k(G.matchingComplex)` equals `G.edgeMatchingCount (k + 1)`. -/
@[simp]
theorem faceCount_matchingComplex [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.matchingComplex.faceCount k = G.edgeMatchingCount (k + 1) := by
  classical
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
    edgeMatchingCount_eq_card_edgeMatchings]
  have hfin : {σ : Finset G.edgeSet |
      σ ∈ G.matchingComplex.toPreAbstractSimplicialComplex ∧ σ.card = k + 1}.Finite :=
    Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_bij (fun σ _ ↦ σ.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun M hM ↦ ?_)
  · obtain ⟨hmem, hcard⟩ := hfin.mem_toFinset.mp hσ
    rw [mem_edgeMatchings_iff, isEdgeMatching_iff_isMatchingSet, Finset.card_map]
    exact ⟨(mem_matchingPrecomplex_iff.mp (map_subtype_mem_matchingPrecomplex_iff.mpr hmem)).2,
      hcard⟩
  · obtain ⟨hMset, hcard⟩ := (isEdgeMatching_iff_isMatchingSet G (k + 1) M).mp
      (mem_edgeMatchings_iff.mp hM)
    refine ⟨liftMatchingFinset M hMset.1, hfin.mem_toFinset.mpr ⟨?_, ?_⟩,
      map_val_liftMatchingFinset hMset.1⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        ← map_subtype_mem_matchingPrecomplex_iff, map_val_liftMatchingFinset]
      exact ⟨Finset.card_pos.mp (by omega), hMset⟩
    · have hc := congrArg Finset.card (map_val_liftMatchingFinset hMset.1)
      rw [Finset.card_map] at hc; exact hc.trans hcard

/-- Face counts of `G.matchingComplex` vanish in dimensions `k ≥ Fintype.card V / 2`. -/
theorem faceCount_matchingComplex_eq_zero_of_bound [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V / 2 ≤ k) : G.matchingComplex.faceCount k = 0 :=
  G.matchingComplex.faceCount_eq_zero_of_bound
    (fun _ hσ ↦ card_le_div_two_of_mem_matchingComplex hσ) hk

/-- The `0`-face count of `G.matchingComplex` equals `#G.edgeFinset`. -/
theorem faceCount_zero_matchingComplex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.matchingComplex.faceCount 0 = #G.edgeFinset := by
  rw [faceCount_matchingComplex, edgeMatchingCount_one]

/-- Exact `1`-face identity for `G.matchingComplex`. -/
theorem faceCount_one_matchingComplex_add_sum_choose_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.matchingComplex.faceCount 1 + ∑ v : V, (G.degree v).choose 2 = (#G.edgeFinset).choose 2 := by
  rw [faceCount_matchingComplex, edgeMatchingCount_two]

/-- Augmented face counts of `G.matchingComplex` agree with `G.edgeMatchingCount`. -/
@[simp]
theorem augFaceCount_matchingComplex [Fintype V] (G : SimpleGraph V) (i : ℕ) :
    G.matchingComplex.toPreAbstractSimplicialComplex.augFaceCount i = G.edgeMatchingCount i := by
  cases i with
  | zero => simp [PreAbstractSimplicialComplex.augFaceCount_zero]
  | succ k =>
      rw [PreAbstractSimplicialComplex.augFaceCount_succ,
        AbstractSimplicialComplex.toPreAbstractSimplicialComplex_faceCount,
        faceCount_matchingComplex]

/-- For `d ≥ Fintype.card V / 2`, the `f`-polynomial of `G.matchingComplex` equals
`G.matchingGeneratingPolynomial`. -/
theorem fPolynomial_matchingComplex [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hd : Fintype.card V / 2 ≤ d) :
    G.matchingComplex.toPreAbstractSimplicialComplex.fPolynomial d =
      G.matchingGeneratingPolynomial := by
  classical
  have hpre : G.matchingComplex.toPreAbstractSimplicialComplex.fPolynomial d =
      G.matchingPrecomplex.fPolynomial d := by
    rw [PreAbstractSimplicialComplex.fPolynomial_def, PreAbstractSimplicialComplex.fPolynomial_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases i <;> simp [PreAbstractSimplicialComplex.augFaceCount_zero,
      PreAbstractSimplicialComplex.augFaceCount_succ]
  rw [hpre, matchingGeneratingPolynomial_def]
  refine G.matchingPrecomplex.fPolynomial_eq_sum_augFaces (A := G.matchingFinsets)
    (fun M ↦ ?_) (fun _ hM ↦ (card_le_div_two_of_mem_matchingPrecomplex hM).trans hd)
  rw [mem_matchingFinsets, mem_matchingPrecomplex_iff]
  by_cases hMe : M = ∅ <;> simp [hMe, ← Finset.ne_empty_iff_nonempty]

/-- Euler characteristic of `G.matchingComplex` in terms of `G.edgeMatchingCount`. -/
theorem eulerChar_matchingComplex [Fintype V] (G : SimpleGraph V) :
    G.matchingComplex.eulerChar =
      ∑ k ∈ Finset.range (Fintype.card V / 2),
        (-1 : ℤ) ^ k * (G.edgeMatchingCount (k + 1) : ℤ) := by
  rw [G.matchingComplex.eulerChar_eq_sum_faceCount G.finite_faces_matchingComplex
    (fun _ hσ ↦ card_le_div_two_of_mem_matchingComplex hσ)]
  simp only [faceCount_matchingComplex]

/-- Evaluating `G.matchingGeneratingPolynomial` at `-1` yields
`-G.matchingComplex.reducedEulerChar`. -/
theorem reducedEulerChar_matchingComplex_eq_neg_eval_matchingGeneratingPolynomial [Fintype V]
    (G : SimpleGraph V) :
    G.matchingComplex.reducedEulerChar = -G.matchingGeneratingPolynomial.eval (-1) := by
  rw [AbstractSimplicialComplex.reducedEulerChar_eq_sub_one, eulerChar_matchingComplex,
    ← fPolynomial_matchingComplex G le_rfl, PreAbstractSimplicialComplex.fPolynomial_def,
    Finset.sum_range_succ', Polynomial.eval_add, Polynomial.eval_finsetSum]
  simp only [augFaceCount_matchingComplex, edgeMatchingCount_zero, Nat.cast_one, Polynomial.C_1,
    pow_zero, mul_one, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hsum : ∑ k ∈ Finset.range (Fintype.card V / 2),
        (G.edgeMatchingCount (k + 1) : ℤ) * (-1 : ℤ) ^ (k + 1) =
      -(∑ k ∈ Finset.range (Fintype.card V / 2),
        (-1 : ℤ) ^ k * (G.edgeMatchingCount (k + 1) : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
  rw [hsum]; ring

private lemma isEdgeMatching_top_map_sym2Map_iff {U W : Type*} (f : U ↪ W) {ℓ : ℕ}
    {M : Finset (Sym2 U)} :
    (⊤ : SimpleGraph W).IsEdgeMatching ℓ (M.map f.sym2Map) ↔
      (⊤ : SimpleGraph U).IsEdgeMatching ℓ M := by
  rw [isEdgeMatching_iff_isMatchingSet, isEdgeMatching_iff_isMatchingSet, isMatchingSet_iff,
    isMatchingSet_iff, Finset.card_map, Finset.coe_map]
  refine and_congr_left' (and_congr ⟨fun h e he ↦ ?_, ?_⟩ ⟨fun hp e₁ h₁ e₂ h₂ hne ↦ ?_, ?_⟩)
  · have hm := h (Set.mem_image_of_mem f.sym2Map he)
    induction e with | mk a b =>
      simpa [Function.Embedding.sym2Map_apply, f.injective.eq_iff] using hm
  · rintro h _ ⟨e, he, rfl⟩
    induction e with | mk a b =>
    simpa [Function.Embedding.sym2Map_apply, f.injective.eq_iff] using h he
  · have hd := hp (Set.mem_image_of_mem f.sym2Map h₁) (Set.mem_image_of_mem f.sym2Map h₂)
      (f.sym2Map.injective.ne hne)
    exact Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ Set.disjoint_left.mp hd
      (Sym2.mem_map.mpr ⟨u, hu₁, rfl⟩) (Sym2.mem_map.mpr ⟨u, hu₂, rfl⟩)
  · rintro hp _ ⟨e₁, h₁, rfl⟩ _ ⟨e₂, h₂, rfl⟩ hne
    have hd := hp h₁ h₂ (fun h ↦ hne (congrArg f.sym2Map h))
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp hw₁
    obtain ⟨u₂, hu₂, heq⟩ := Sym2.mem_map.mp hw₂
    exact Set.disjoint_left.mp hd hu₁ (f.injective heq ▸ hu₂)

private lemma card_filter_edgeMatchings_top_range {U W : Type*} [Fintype U]
    [Fintype W] [DecidableEq W] (f : U ↪ W) (ℓ : ℕ)
    {p : Finset (Sym2 W) → Prop} [DecidablePred p]
    (hp : ∀ M, p M ↔ ∀ e ∈ M, ∀ v ∈ e, v ∈ Set.range f) :
    #(((⊤ : SimpleGraph W).edgeMatchings ℓ).filter p) =
      (⊤ : SimpleGraph U).edgeMatchingCount ℓ := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings]
  refine (Finset.card_bij (fun (M : Finset (Sym2 U)) _ ↦ M.map f.sym2Map) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective f.sym2Map h) ?_).symm
  · intro M hM
    refine Finset.mem_filter.mpr ⟨mem_edgeMatchings_iff.mpr
      ((isEdgeMatching_top_map_sym2Map_iff f).mpr (mem_edgeMatchings_iff.mp hM)),
      (hp _).mpr fun _ he' _ hw ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he'
    obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hw; exact ⟨u, rfl⟩
  · intro M hM
    obtain ⟨hMS, hpM⟩ := Finset.mem_filter.mp hM
    have hlift : ∀ e ∈ M, ∃ e₀ : Sym2 U, f.sym2Map e₀ = e := fun e he ↦ by
      induction e with | mk a b =>
      obtain ⟨a₀, ha₀⟩ := (hp M).mp hpM s(a, b) he a (Sym2.mem_mk_left a b)
      obtain ⟨b₀, hb₀⟩ := (hp M).mp hpM s(a, b) he b (Sym2.mem_mk_right a b)
      exact ⟨s(a₀, b₀), by simp [Function.Embedding.sym2Map_apply, ha₀, hb₀]⟩
    choose g hg using hlift
    let M₀ : Finset (Sym2 U) := M.attach.image fun x ↦ g x.val x.property
    have hmap : M₀.map f.sym2Map = M := by
      ext e
      simp only [M₀, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨by rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; exact (hg e' he').symm ▸ he',
        fun he ↦ ⟨g e he, ⟨e, he, rfl⟩, hg e he⟩⟩
    exact ⟨M₀, mem_edgeMatchings_iff.mpr ((isEdgeMatching_top_map_sym2Map_iff f).mp
      (hmap.symm ▸ mem_edgeMatchings_iff.mp hMS)), hmap⟩

private lemma card_filter_edgeMatchings_top_mem_pair (m k : ℕ) (i : Fin (m + 1)) :
    #(((⊤ : SimpleGraph (Fin (m + 2))).edgeMatchings (k + 1)).filter
        fun M ↦ s(i.castSucc, Fin.last (m + 1)) ∈ M) =
      (⊤ : SimpleGraph (Fin m)).edgeMatchingCount k := by
  let lastV : Fin (m + 2) := Fin.last (m + 1)
  let emb : Fin m ↪ Fin (m + 2) := i.succAboveEmb.trans Fin.castSuccEmb
  have hrange_iff (v : Fin (m + 2)) :
      v ∈ Set.range emb ↔ v ≠ i.castSucc ∧ v ≠ lastV :=
    ⟨by rintro ⟨x, rfl⟩; exact ⟨fun h ↦ Fin.succAbove_ne i x
          (Fin.castSucc_injective (m + 1) h), Fin.castSucc_ne_last _⟩,
     fun ⟨hvi, hvl⟩ ↦ by
       obtain ⟨v₁, rfl⟩ := Fin.eq_castSucc_of_ne_last hvl
       obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hvi (congrArg Fin.castSucc h))
       exact ⟨x, rfl⟩⟩
  rw [← card_filter_edgeMatchings_top_range emb k
    (p := fun N ↦ ∀ e ∈ N, ∀ v ∈ e, v ≠ i.castSucc ∧ v ≠ lastV)
    (fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun v _ ↦ (hrange_iff v).symm)]
  refine Finset.card_bij (fun M _ ↦ M.erase s(i.castSucc, lastV)) ?_
    (fun _ h₁ _ h₂ h ↦ by
      rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, h]) ?_
  · intro M hM
    obtain ⟨hMS, heM⟩ := Finset.mem_filter.mp hM
    obtain ⟨hMset, hcM⟩ := (isEdgeMatching_iff_isMatchingSet _ _ _).mp
      (mem_edgeMatchings_iff.mp hMS)
    refine Finset.mem_filter.mpr ⟨mem_edgeMatchings_iff.mpr
      ((isEdgeMatching_iff_isMatchingSet _ _ _).mpr
        ⟨hMset.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)),
          by rw [Finset.card_erase_of_mem heM, hcM]; omega⟩), fun e he v hv ↦ ?_⟩
    obtain ⟨hne_e, heM'⟩ := Finset.mem_erase.mp he
    have hd := Set.disjoint_left.mp (hMset.2 heM' heM hne_e) hv
    exact ⟨fun hvi ↦ hd (hvi ▸ Sym2.mem_mk_left _ _),
      fun hvl ↦ hd (hvl ▸ Sym2.mem_mk_right _ _)⟩
  · intro N hN
    obtain ⟨hNS, hNrange⟩ := Finset.mem_filter.mp hN
    obtain ⟨hNset, hcN⟩ := (isEdgeMatching_iff_isMatchingSet _ _ _).mp
      (mem_edgeMatchings_iff.mp hNS)
    have hnotMem : s(i.castSucc, lastV) ∉ N := fun hm ↦
      (hNrange _ hm lastV (Sym2.mem_mk_right _ _)).2 rfl
    have hdisj (e : Sym2 (Fin (m + 2))) (he : e ∈ (N : Set _)) :
        Disjoint (s(i.castSucc, lastV) : Set (Fin (m + 2))) (e : Set (Fin (m + 2))) :=
      Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        obtain ⟨hvi, hvl⟩ := hNrange e he v hv₂
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> contradiction
    refine ⟨insert s(i.castSucc, lastV) N, Finset.mem_filter.mpr
      ⟨mem_edgeMatchings_iff.mpr ((isEdgeMatching_iff_isMatchingSet _ _ _).mpr
        ⟨(isMatchingSet_iff _ _).mpr ?_,
          by rw [Finset.card_insert_of_notMem hnotMem, hcN]⟩),
        Finset.mem_insert_self _ _⟩, Finset.erase_insert hnotMem⟩
    rw [Finset.coe_insert, Set.insert_subset_iff, Set.pairwise_insert]
    exact ⟨⟨by simp [lastV], hNset.1⟩, hNset.2,
      fun e he _ ↦ ⟨hdisj e he, (hdisj e he).symm⟩⟩

private lemma card_filter_edgeMatchings_top_covered_last (m k : ℕ) :
    #({M ∈ (⊤ : SimpleGraph (Fin (m + 2))).edgeMatchings (k + 1) |
        ¬ ∀ e ∈ M, Fin.last (m + 1) ∉ e}) =
      ∑ i : Fin (m + 1),
        #(((⊤ : SimpleGraph (Fin (m + 2))).edgeMatchings (k + 1)).filter
          fun M ↦ s(i.castSucc, Fin.last (m + 1)) ∈ M) := by
  let lastV : Fin (m + 2) := Fin.last (m + 1)
  rw [← Finset.card_biUnion]
  · congr 1; ext M
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      not_forall, Classical.not_not]
    refine ⟨fun ⟨hMS, e, he, hl⟩ ↦ ?_, fun ⟨i, hMS, hiM⟩ ↦
      ⟨hMS, s(i.castSucc, lastV), hiM, Sym2.mem_mk_right _ _⟩⟩
    have hsM := ((isEdgeMatching_iff_isMatchingSet _ _ _).mp
      (mem_edgeMatchings_iff.mp hMS)).1.1
    induction e with | mk a b =>
    have hab : a ≠ b := by simpa using hsM he
    rcases Sym2.mem_iff.mp hl with rfl | rfl
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hab.symm
      exact ⟨i, hMS, by simpa [Sym2.eq_swap] using he⟩
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hab; exact ⟨i, hMS, he⟩
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun M hMi hMj ↦ ?_
    obtain ⟨hMS, hiM⟩ := Finset.mem_filter.mp hMi
    have hpM := ((isEdgeMatching_iff_isMatchingSet _ _ _).mp
      (mem_edgeMatchings_iff.mp hMS)).1.2
    have hne_e : (s(i.castSucc, lastV) : Sym2 (Fin (m + 2))) ≠ s(j.castSucc, lastV) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hij (Fin.castSucc_injective (m + 1) h1)
      · exact Fin.castSucc_ne_last i h1
    exact Set.disjoint_left.mp (hpM hiM (Finset.mem_filter.mp hMj).2 hne_e)
      (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)

private lemma edgeMatchingCount_top_fin_succ_succ (n k : ℕ) :
    (⊤ : SimpleGraph (Fin (n + 1))).edgeMatchingCount (k + 1) =
      (⊤ : SimpleGraph (Fin n)).edgeMatchingCount (k + 1) +
        n * (⊤ : SimpleGraph (Fin (n - 1))).edgeMatchingCount k := by
  cases n with
  | zero =>
      rw [Nat.zero_mul, add_zero, edgeMatchingCount_eq_zero_of_gt _ (by simp; omega),
        edgeMatchingCount_eq_zero_of_gt _ (by simp)]
  | succ m =>
      let lastV : Fin (m + 2) := Fin.last (m + 1)
      let S := (⊤ : SimpleGraph (Fin (m + 2))).edgeMatchings (k + 1)
      -- Step 1: Partition `(k + 1)`-matchings by whether `lastV` is uncovered or covered.
      rw [edgeMatchingCount_eq_card_edgeMatchings,
        ← Finset.card_filter_add_card_filter_not (s := S) (fun M ↦ ∀ e ∈ M, lastV ∉ e)]
      congr 1
      -- Step 2: Matchings avoiding `lastV` correspond to `(k + 1)`-matchings of `K_{m+1}`.
      · exact card_filter_edgeMatchings_top_range Fin.castSuccEmb (k + 1) fun _ ↦
          forall₂_congr fun e _ ↦
            ⟨fun hne v hv ↦ Fin.eq_castSucc_of_ne_last
              (fun h ↦ by dsimp [lastV] at hne; exact hne (h ▸ hv)),
             fun hr hl ↦ by obtain ⟨u, hu⟩ := hr lastV hl; exact Fin.castSucc_ne_last u hu⟩
      -- Step 3: Matchings covering `lastV` split into `m + 1` fibers of size `m_k(K_m)`.
      · rw [card_filter_edgeMatchings_top_covered_last m k,
          Finset.sum_congr rfl fun i _ ↦ card_filter_edgeMatchings_top_mem_pair m k i,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma choose_mul_doubleFactorial_rec (n k : ℕ) :
    n.choose (2 * (k + 1)) * (2 * k + 1)‼ + n * ((n - 1).choose (2 * k) * (2 * k - 1)‼) =
      (n + 1).choose (2 * (k + 1)) * (2 * k + 1)‼ := by
  cases n with
  | zero =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (k + 1)),
        Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * (k + 1))]; simp
  | succ m =>
      simp only [Nat.add_sub_cancel]
      have hmul : (m + 1) * m.choose (2 * k) = (2 * k + 1) * (m + 1).choose (2 * k + 1) := by
        have := Nat.add_one_mul_choose_eq m (2 * k); linarith
      have hdf : (2 * k + 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
        cases k with
        | zero => simp
        | succ r =>
            rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega,
              show 2 * (r + 1) - 1 = 2 * r + 1 by omega, Nat.doubleFactorial_add_two]
      have hterm : (m + 1) * (m.choose (2 * k) * (2 * k - 1)‼) =
          (m + 1).choose (2 * k + 1) * (2 * k + 1)‼ := by
        rw [← mul_assoc, hmul, mul_right_comm, ← hdf, mul_comm]
      have hpascal : (m + 1).choose (2 * (k + 1)) + (m + 1).choose (2 * k + 1) =
          (m + 2).choose (2 * (k + 1)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, add_comm,
          ← Nat.choose_succ_succ (m + 1) (2 * k + 1)]
      rw [hterm, ← add_mul, hpascal]

private lemma edgeMatchingCount_top_fin :
    ∀ n ℓ : ℕ, (⊤ : SimpleGraph (Fin n)).edgeMatchingCount ℓ = n.choose (2 * ℓ) * (2 * ℓ - 1)‼
  | _, 0 => by simp
  | 0, k + 1 => by
      rw [edgeMatchingCount_eq_zero_of_gt _ (by simp),
        Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (k + 1)), zero_mul]
  | n + 1, k + 1 => by
      rw [edgeMatchingCount_top_fin_succ_succ, edgeMatchingCount_top_fin n (k + 1),
        edgeMatchingCount_top_fin (n - 1) k, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        choose_mul_doubleFactorial_rec]

/-- Closed-form count of `ℓ`-edge matchings in the complete graph `⊤` on a finite vertex type `V`:
`m_ℓ(K_n) = n.choose (2 * ℓ) * (2 * ℓ - 1)‼`. -/
theorem edgeMatchingCount_top [Fintype V] (ℓ : ℕ) :
    (⊤ : SimpleGraph V).edgeMatchingCount ℓ =
      (Fintype.card V).choose (2 * ℓ) * (2 * ℓ - 1)‼ := by
  rw [(Iso.completeGraph (Fintype.equivFin V)).edgeMatchingCount_eq, edgeMatchingCount_top_fin]

/-- Closed-form `k`-face count for `(⊤ : SimpleGraph V).matchingComplex`. -/
theorem faceCount_matchingComplex_top [Fintype V] (k : ℕ) :
    (⊤ : SimpleGraph V).matchingComplex.faceCount k =
      (Fintype.card V).choose (2 * (k + 1)) * (2 * k + 1)‼ := by
  rw [faceCount_matchingComplex, edgeMatchingCount_top, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- The `0`-face count of `(⊤ : SimpleGraph V).matchingComplex` is `(Fintype.card V).choose 2`. -/
theorem faceCount_zero_matchingComplex_top [Fintype V] :
    (⊤ : SimpleGraph V).matchingComplex.faceCount 0 = (Fintype.card V).choose 2 := by
  rw [faceCount_matchingComplex_top]; simp

/-- The `1`-face count of `(⊤ : SimpleGraph V).matchingComplex` is
`3 * (Fintype.card V).choose 4`. -/
theorem faceCount_one_matchingComplex_top [Fintype V] :
    (⊤ : SimpleGraph V).matchingComplex.faceCount 1 = 3 * (Fintype.card V).choose 4 := by
  rw [faceCount_matchingComplex_top, show (2 * 1 + 1)‼ = 3 by decide, mul_comm]

end FaceVectorAndEnumeration

/-! ### 4. Concrete Separation Witnesses (`K_3` vs `K_4`) -/

section Witnesses

/-- On any finite graph with at most `3` vertices, `G.matchingComplex = ⊥`. -/
theorem matchingComplex_eq_bot_of_card_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 3) : G.matchingComplex = ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [TauCeti.AbstractSimplicialComplex.mem_bot]
  refine ⟨fun hσ ↦ ?_, fun ⟨e, he⟩ ↦ he ▸ G.singleton_mem_matchingComplex e⟩
  have hpos : 0 < σ.card := Finset.card_pos.mpr (mem_matchingComplex_iff.mp hσ).1
  have hbound : 2 * σ.card ≤ 3 := (two_mul_card_le_of_mem_matchingComplex hσ).trans hV
  exact Finset.card_eq_one.mp (by omega)

/-- On `K_3 = (⊤ : SimpleGraph (Fin 3))`, the matching complex is the discrete complex `⊥`. -/
@[simp]
theorem matchingComplex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).matchingComplex = ⊥ :=
  matchingComplex_eq_bot_of_card_le_three _ (by simp)

/-- `K_3` has `3` vertices (`0`-simplices) in its matching complex. -/
theorem faceCount_zero_matchingComplex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).matchingComplex.faceCount 0 = 3 := by
  rw [faceCount_zero_matchingComplex_top]; decide

/-- `K_3` has `0` `1`-simplices in its matching complex. -/
theorem faceCount_one_matchingComplex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).matchingComplex.faceCount 1 = 0 := by
  rw [faceCount_one_matchingComplex_top]; decide

/-- The matching complex of `K_3` has Euler characteristic `3`. -/
theorem eulerChar_matchingComplex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).matchingComplex.eulerChar = 3 := by
  rw [eulerChar_matchingComplex, show Fintype.card (Fin 3) / 2 = 1 by decide,
    Finset.sum_range_one, pow_zero, one_mul, ← faceCount_matchingComplex,
    faceCount_zero_matchingComplex_top_fin_three]
  rfl

/-- `K_4` has `6` vertices (`0`-simplices) in its matching complex. -/
theorem faceCount_zero_matchingComplex_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).matchingComplex.faceCount 0 = 6 := by
  rw [faceCount_zero_matchingComplex_top]; decide

/-- `K_4` has `3` `1`-simplices in its matching complex (opposite-edge pairs). -/
theorem faceCount_one_matchingComplex_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).matchingComplex.faceCount 1 = 3 := by
  rw [faceCount_one_matchingComplex_top]; decide

/-- `K_4` has `0` `2`-simplices in its matching complex. -/
theorem faceCount_two_matchingComplex_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).matchingComplex.faceCount 2 = 0 :=
  faceCount_matchingComplex_eq_zero_of_bound _ (by decide)

/-- The matching complex of `K_4` has Euler characteristic `6 - 3 = 3`. -/
theorem eulerChar_matchingComplex_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).matchingComplex.eulerChar = 3 := by
  rw [eulerChar_matchingComplex, show Fintype.card (Fin 4) / 2 = 2 by decide,
    Finset.sum_range_succ, Finset.sum_range_one, ← faceCount_matchingComplex,
    ← faceCount_matchingComplex, faceCount_zero_matchingComplex_top_fin_four,
    faceCount_one_matchingComplex_top_fin_four]
  norm_num

/-- Unlike `K_3`, the matching complex of `K_4` is not discrete (`≠ ⊥`). -/
theorem matchingComplex_top_fin_four_ne_bot :
    (⊤ : SimpleGraph (Fin 4)).matchingComplex ≠ ⊥ := by
  intro h
  let e₁ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
  let e₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(2, 3), by decide⟩
  have hmem : ({e₁, e₂} : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet) ∈
      (⊤ : SimpleGraph (Fin 4)).matchingComplex := by
    rw [mem_matchingComplex_iff_disjoint_toFinset]
    refine ⟨Finset.insert_nonempty e₁ {e₂}, fun a ha b hb hne ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact False.elim (hne rfl)
    · rw [Finset.mem_singleton.mp hb]; decide
    · rw [Finset.mem_singleton.mp ha]; decide
    · exact False.elim (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))
  rw [h, TauCeti.AbstractSimplicialComplex.mem_bot] at hmem
  obtain ⟨_, he⟩ := hmem
  have hcard := congrArg Finset.card he
  rw [Finset.card_pair (by decide : e₁ ≠ e₂), Finset.card_singleton] at hcard; omega

end Witnesses

end SimpleGraph
