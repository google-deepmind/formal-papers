module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Edge Ideals, Vertex Cover Ideals, Independence and Clique Complexes, and Flag Duality

This module develops the combinatorial and commutative-algebraic Stanley–Reisner theory of simple
graphs `G : SimpleGraph V` over arbitrary vertex types `V` and commutative semirings or rings `R`,
without finiteness or decidability assumptions on `V`:

1. **Independence lower sets, independence complexes, minimal non-faces, and flagness**:
   `SimpleGraph.indepLowerSet` and `SimpleGraph.indepComplex`, their lattice laws, minimal finite
   non-faces (`G.indepLowerSet.IsMinimalNonFace τ ↔ ∃ u v, G.Adj u v ∧ τ = {u, v}`), and the theorem
   that every independence complex is a flag simplicial complex (`SimpleGraph.isFlag_indepComplex`).
2. **Clique lower sets, clique complexes, 1-skeleta, and Fröberg's flag equivalence**:
   `SimpleGraph.cliqueLowerSet`, `SimpleGraph.cliqueComplex`, complement duality with independence
   complexes, the 1-skeleton functor `AbstractSimplicialComplex.oneSkeleton`, and Fröberg's
   combinatorial characterization `K.IsFlag ↔ K.oneSkeleton.cliqueComplex = K`, bundled as the order
   isomorphism `SimpleGraph.cliqueComplexOrderIso : SimpleGraph V ≃o {K // K.IsFlag}`.
3. **Edge ideals, Stanley–Reisner identification, radicality, and edge rings**:
   `SimpleGraph.edgeIdeal`, the identity `G.edgeIdeal R = G.indepComplex.stanleyReisnerIdeal R`,
   the monomial support criterion `SimpleGraph.mem_edgeIdeal_iff`, radicality over reduced rings,
   faithfulness `G.edgeIdeal R ≤ H.edgeIdeal R ↔ G ≤ H`, complement Stanley–Reisner duality
   `G.cliqueComplex.stanleyReisnerIdeal R = Gᶜ.edgeIdeal R`, `SimpleGraph.EdgeRing`, and the
   canonical `R`-algebra isomorphism `SimpleGraph.edgeRingAlgEquivStanleyReisnerRing`.
4. **Vertex covers, cover ideals, and edge–cover Alexander duality**:
   Alexander duality between `G.indepLowerSet` and `G.IsVertexCover`, minimal vertex covers
   `SimpleGraph.IsMinimalVertexCover`, the vertex-cover ideal `SimpleGraph.coverIdeal`, its finite
   vertex-cover span characterization, and the edge–cover Alexander duality decompositions of
   `G.coverIdeal R` and `G.edgeIdeal R` into intersections of coordinate prime ideals.
5. **Domain-authentic witnesses on `Fin 3`**:
   explicit evaluations of `edgeIdeal` and `coverIdeal` on `⊤` ($K_3$) and `⊥` over `Fin 3`,
   together with nontriviality and non-tautology witnesses.

## Main declarations

- `SimpleGraph.indepLowerSet`, `SimpleGraph.indepComplex`, `SimpleGraph.faceIdeal_indepComplex`,
  `SimpleGraph.isMinimalNonFace_indepLowerSet_iff`, `SimpleGraph.isMinimalNonFace_indepComplex_iff`,
  `SimpleGraph.isFlag_indepComplex`: independence lower set, independence simplicial complex,
  minimal non-faces as edges, and flagness.
- `SimpleGraph.cliqueLowerSet`, `SimpleGraph.cliqueComplex`,
  `SimpleGraph.cliqueLowerSet_eq_indepLowerSet_compl`,
  `SimpleGraph.cliqueComplex_eq_indepComplex_compl`, `SimpleGraph.isFlag_cliqueComplex`,
  `AbstractSimplicialComplex.oneSkeleton`, `SimpleGraph.oneSkeleton_cliqueComplex`,
  `AbstractSimplicialComplex.le_cliqueComplex_oneSkeleton`,
  `AbstractSimplicialComplex.isFlag_iff_cliqueComplex_oneSkeleton_eq_self`,
  `SimpleGraph.cliqueComplexOrderIso`: clique lower set, clique complex, 1-skeleton, and Fröberg's
  order isomorphism between simple graphs and flag abstract simplicial complexes.
- `SimpleGraph.edgeIdeal`, `SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet`,
  `SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepComplex`, `SimpleGraph.mem_edgeIdeal_iff`,
  `SimpleGraph.isRadical_edgeIdeal`, `SimpleGraph.edgeIdeal_le_edgeIdeal_iff`,
  `SimpleGraph.edgeIdeal_inj`, `SimpleGraph.stanleyReisnerIdeal_cliqueComplex`,
  `SimpleGraph.EdgeRing`, `SimpleGraph.edgeRingAlgEquivStanleyReisnerRing`: edge ideal,
  Stanley–Reisner identification, support criterion, radicality, faithfulness, and edge ring.
- `SimpleGraph.mem_alexanderDual_indepLowerSet_iff`, `SimpleGraph.IsMinimalVertexCover`,
  `SimpleGraph.coverIdeal`, `SimpleGraph.mem_coverIdeal_iff`,
  `SimpleGraph.coverIdeal_eq_span_isVertexCover`, `SimpleGraph.coverIdeal_eq_iInf_span_pair_X`,
  `SimpleGraph.edgeIdeal_eq_iInf_span_X_isVertexCover`: vertex covers, cover ideal, and edge–cover
  Alexander duality.
- `SimpleGraph.edgeIdeal_top_fin_three`, `SimpleGraph.coverIdeal_top_fin_three`,
  `SimpleGraph.exists_edgeIdeal_ne_bot_fin_three`, `SimpleGraph.exists_edgeIdeal_eq_bot_fin_three`:
  explicit `Fin 3` witnesses.
-/

public section

namespace SimpleGraph

section IndepComplex
variable {V : Type*}
/-- The lower set `{S : Set V | G.IsIndepSet S}` of independent vertex subsets of `G`. -/
def indepLowerSet (G : SimpleGraph V) : LowerSet (Set V) :=
  ⟨{S : Set V | G.IsIndepSet S}, fun _ _ hTS hS ↦ hS.mono hTS⟩

/-- Definitional formula for `SimpleGraph.indepLowerSet`. -/
lemma indepLowerSet_def (G : SimpleGraph V) :
    G.indepLowerSet = ⟨{S : Set V | G.IsIndepSet S}, fun _ _ hTS hS ↦ hS.mono hTS⟩ := (rfl)

/-- Underlying carrier set of `G.indepLowerSet`. -/
@[simp] lemma coe_indepLowerSet (G : SimpleGraph V) :
    (G.indepLowerSet : Set (Set V)) = {S : Set V | G.IsIndepSet S} := (rfl)

/-- A subset `S` belongs to `G.indepLowerSet` iff `S` is an independent set of `G`. -/
@[simp, grind =] lemma mem_indepLowerSet_iff {G : SimpleGraph V} {S : Set V} :
    S ∈ G.indepLowerSet ↔ G.IsIndepSet S := Iff.rfl

/-- The empty set `∅` belongs to `G.indepLowerSet`. -/
lemma empty_mem_indepLowerSet (G : SimpleGraph V) :
    (∅ : Set V) ∈ G.indepLowerSet := Set.pairwise_empty _

/-- Every singleton `{v}` belongs to `G.indepLowerSet`. -/
lemma singleton_mem_indepLowerSet (G : SimpleGraph V) (v : V) :
    ({v} : Set V) ∈ G.indepLowerSet := by simp

/-- For every simple graph `G`, `G.indepLowerSet` is nonempty (`≠ ⊥`). -/
theorem indepLowerSet_ne_bot (G : SimpleGraph V) : G.indepLowerSet ≠ ⊥ :=
  LowerSet.empty_mem_iff_ne_bot.mp G.empty_mem_indepLowerSet

/-- The independence lower set of the empty graph `⊥` is `⊤`. -/
@[simp, grind =] theorem indepLowerSet_bot : (⊥ : SimpleGraph V).indepLowerSet = ⊤ :=
  SetLike.ext fun _ ↦ by simp [Set.Pairwise]

/-- `SimpleGraph.indepLowerSet` reverses graph inclusion. -/
theorem indepLowerSet_anti : Antitone (indepLowerSet (V := V)) :=
  fun _ _ hGH _ hS _ hu _ hv hne hadj ↦ hS hu hv hne (hGH hadj)

/-- The independence lower set of `G ⊔ H` is `G.indepLowerSet ⊓ H.indepLowerSet`. -/
@[simp, grind =] theorem indepLowerSet_sup (G H : SimpleGraph V) :
    (G ⊔ H).indepLowerSet = G.indepLowerSet ⊓ H.indepLowerSet := by
  refine SetLike.ext fun S ↦ ?_
  rw [LowerSet.mem_inf_iff, mem_indepLowerSet_iff, mem_indepLowerSet_iff, mem_indepLowerSet_iff,
    isIndepSet_iff, isIndepSet_iff, isIndepSet_iff]
  refine ⟨fun h ↦ ⟨fun u hu v hv hne hadj ↦ h hu hv hne (Or.inl hadj),
      fun u hu v hv hne hadj ↦ h hu hv hne (Or.inr hadj)⟩,
    fun ⟨hG, hH⟩ u hu v hv hne hadj ↦ hadj.elim (hG hu hv hne) (hH hu hv hne)⟩

/-- Inclusion of independence lower sets reverses graph inclusion. -/
@[simp, grind =] theorem indepLowerSet_le_indepLowerSet_iff {G H : SimpleGraph V} :
    G.indepLowerSet ≤ H.indepLowerSet ↔ H ≤ G := by
  refine ⟨fun h u v hadj ↦ ?_, fun h ↦ indepLowerSet_anti h⟩
  by_contra hnot
  have hmemG : ({u, v} : Set V) ∈ G.indepLowerSet := by
    rw [mem_indepLowerSet_iff, ← isClique_compl, isClique_pair]
    exact fun hne ↦ ⟨hne, hnot⟩
  exact (h hmemG) (by simp) (by simp) hadj.ne hadj

/-- `SimpleGraph.indepLowerSet` is injective. -/
@[simp, grind =] theorem indepLowerSet_inj {G H : SimpleGraph V} :
    G.indepLowerSet = H.indepLowerSet ↔ G = H :=
  ⟨fun h ↦ le_antisymm (indepLowerSet_le_indepLowerSet_iff.mp h.ge)
      (indepLowerSet_le_indepLowerSet_iff.mp h.le), fun h ↦ h ▸ rfl⟩

/-- The independence abstract simplicial complex of `G`, whose faces are the nonempty finite
independent sets of `G`. -/
def indepComplex (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ G.IsIndepSet (σ : Set V)}
  isRelLowerSet_faces := fun {_} ⟨hσ, hind⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hind.mono (Finset.coe_subset.mpr hτσ)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

/-- Definitional formula for `SimpleGraph.indepComplex`. -/
lemma indepComplex_def (G : SimpleGraph V) :
    G.indepComplex =
      { faces := {σ : Finset V | σ.Nonempty ∧ G.IsIndepSet (σ : Set V)}
        isRelLowerSet_faces := fun {_} ⟨hσ, hind⟩ ↦
          ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hind.mono (Finset.coe_subset.mpr hτσ)⟩⟩
        singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by simp⟩ } := (rfl)

/-- A finite set `σ` is a face of `G.indepComplex` iff `σ` is nonempty and independent in `G`. -/
@[simp, grind =] lemma mem_indepComplex_iff {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ G.indepComplex ↔ σ.Nonempty ∧ G.IsIndepSet (σ : Set V) := Iff.rfl

/-- The face ideal of `G.indepComplex` is `G.indepLowerSet`. -/
@[simp, grind =] theorem faceIdeal_indepComplex (G : SimpleGraph V) :
    G.indepComplex.faceIdeal = G.indepLowerSet := by
  refine SetLike.ext fun S ↦ ?_
  rw [AbstractSimplicialComplex.mem_faceIdeal_iff, mem_indepLowerSet_iff]
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h σ hσ hsub ↦ mem_indepComplex_iff.mpr ⟨hσ, h.mono hsub⟩⟩
  classical
  have hmem := mem_indepComplex_iff.mp <| h (Finset.insert_nonempty u {v}) (by
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact Set.insert_subset_iff.mpr ⟨hu, Set.singleton_subset_iff.mpr hv⟩)
  exact hmem.2 (by simp) (by simp) hne

/-- The independence complex of the empty graph `⊥` is `⊤`. -/
@[simp, grind =] theorem indepComplex_bot : (⊥ : SimpleGraph V).indepComplex = ⊤ :=
  SetLike.ext fun _ ↦ by simp [TauCeti.AbstractSimplicialComplex.mem_top_iff, Set.Pairwise]

/-- The independence complex of the complete graph `⊤` is `⊥`. -/
@[simp, grind =] theorem indepComplex_top : (⊤ : SimpleGraph V).indepComplex = ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_indepComplex_iff, TauCeti.AbstractSimplicialComplex.mem_bot, ← isClique_compl, compl_top,
    isClique_bot_iff]
  refine ⟨fun ⟨⟨v, hv⟩, hsub⟩ ↦ ⟨v, Finset.ext fun w ↦
    ⟨fun hw ↦ Finset.mem_singleton.mpr (hsub hw hv),
      fun hw ↦ Finset.mem_singleton.mp hw ▸ hv⟩⟩, ?_⟩
  rintro ⟨v, rfl⟩
  exact ⟨Finset.singleton_nonempty v, by simp⟩

/-- `SimpleGraph.indepComplex` reverses graph inclusion. -/
theorem indepComplex_anti : Antitone (indepComplex (V := V)) :=
  fun _ _ hGH _ ⟨hσ, hind⟩ ↦ ⟨hσ, fun _ hu _ hv hne hadj ↦ hind hu hv hne (hGH hadj)⟩

/-- Inclusion of independence complexes reverses graph inclusion. -/
@[simp, grind =] theorem indepComplex_le_indepComplex_iff {G H : SimpleGraph V} :
    G.indepComplex ≤ H.indepComplex ↔ H ≤ G := by
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_le_iff,
    ← PreAbstractSimplicialComplex.faceIdeal_le_faceIdeal_iff,
    ← AbstractSimplicialComplex.faceIdeal_def, ← AbstractSimplicialComplex.faceIdeal_def,
    faceIdeal_indepComplex, faceIdeal_indepComplex, indepLowerSet_le_indepLowerSet_iff]

/-- `SimpleGraph.indepComplex` is injective. -/
@[simp, grind =] theorem indepComplex_inj {G H : SimpleGraph V} :
    G.indepComplex = H.indepComplex ↔ G = H :=
  ⟨fun h ↦ le_antisymm (indepComplex_le_indepComplex_iff.mp h.ge)
      (indepComplex_le_indepComplex_iff.mp h.le), fun h ↦ h ▸ rfl⟩

/-- The independence complex of `G ⊔ H` is `G.indepComplex ⊓ H.indepComplex`. -/
@[simp, grind =] theorem indepComplex_sup (G H : SimpleGraph V) :
    (G ⊔ H).indepComplex = G.indepComplex ⊓ H.indepComplex :=
  SetLike.ext fun σ ↦ by
    have hinf : σ ∈ G.indepComplex ⊓ H.indepComplex ↔
        σ ∈ G.indepComplex ∧ σ ∈ H.indepComplex := Iff.rfl
    rw [hinf, mem_indepComplex_iff, mem_indepComplex_iff, mem_indepComplex_iff,
      ← mem_indepLowerSet_iff, ← mem_indepLowerSet_iff, ← mem_indepLowerSet_iff,
      indepLowerSet_sup, LowerSet.mem_inf_iff]
    tauto

/-- Minimal finite non-faces of `G.indepLowerSet` are precisely the edges `{u, v}` of `G`. -/
theorem isMinimalNonFace_indepLowerSet_iff [DecidableEq V] {G : SimpleGraph V} {τ : Finset V} :
    G.indepLowerSet.IsMinimalNonFace τ ↔ ∃ u v, G.Adj u v ∧ τ = {u, v} := by
  rw [← faceIdeal_indepComplex, ← AbstractSimplicialComplex.isMinimalNonFace_def,
    AbstractSimplicialComplex.isMinimalNonFace_iff]
  refine ⟨fun ⟨hτne, hnot, hmin⟩ ↦ ?_, ?_⟩
  · have hnot_ind : ¬ G.IsIndepSet (τ : Set V) := fun hind ↦
      hnot (mem_indepComplex_iff.mpr ⟨hτne, hind⟩)
    rw [isIndepSet_iff, Set.Pairwise] at hnot_ind
    push Not at hnot_ind
    obtain ⟨u, hu, v, hv, hne, hadj⟩ := hnot_ind
    refine ⟨u, v, hadj, ?_⟩
    have hsub : ({u, v} : Finset V) ⊆ τ :=
      Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
    by_contra hne_set
    have hssub : ({u, v} : Finset V) ⊂ τ := lt_of_le_of_ne hsub (Ne.symm hne_set)
    have hmem := hmin (Finset.insert_nonempty u {v}) hssub
    exact (mem_indepComplex_iff.mp hmem).2 (by simp) (by simp) hne hadj
  · rintro ⟨u, v, hadj, rfl⟩
    refine ⟨Finset.insert_nonempty u {v}, fun hmem ↦ ?_, fun T hTne hTsub ↦ ?_⟩
    · exact (mem_indepComplex_iff.mp hmem).2 (by simp) (by simp) hadj.ne hadj
    · have hlt : T.card < ({u, v} : Finset V).card := Finset.card_lt_card hTsub
      rw [Finset.card_pair hadj.ne] at hlt
      have hpos : 0 < T.card := Finset.card_pos.mpr hTne
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
      exact G.indepComplex.singleton_mem w

/-- Minimal finite non-faces of `G.indepComplex` are precisely the edges `{u, v}` of `G`. -/
theorem isMinimalNonFace_indepComplex_iff [DecidableEq V] {G : SimpleGraph V} {τ : Finset V} :
    G.indepComplex.IsMinimalNonFace τ ↔ ∃ u v, G.Adj u v ∧ τ = {u, v} := by
  rw [AbstractSimplicialComplex.isMinimalNonFace_def, faceIdeal_indepComplex,
    isMinimalNonFace_indepLowerSet_iff]

/-- For every simple graph `G`, the independence complex `G.indepComplex` is a flag complex. -/
theorem isFlag_indepComplex (G : SimpleGraph V) : G.indepComplex.IsFlag := by
  classical
  rw [AbstractSimplicialComplex.isFlag_iff_card_eq_two_of_isMinimalNonFace]
  intro τ hτ
  obtain ⟨u, v, hadj, rfl⟩ := isMinimalNonFace_indepComplex_iff.mp hτ
  exact Finset.card_pair hadj.ne

end IndepComplex

end SimpleGraph

namespace AbstractSimplicialComplex

section OneSkeleton
variable {V : Type*}
/-- The 1-skeleton of `K ⊓ L` is `K.oneSkeleton ⊓ L.oneSkeleton`. -/
@[simp, grind =] theorem oneSkeleton_inf (K L : AbstractSimplicialComplex V) :
    (K ⊓ L).oneSkeleton = K.oneSkeleton ⊓ L.oneSkeleton := by
  ext u v
  classical
  simp only [oneSkeleton_adj, SimpleGraph.inf_adj, ← mem_toPreAbstractSimplicialComplex,
    show (K ⊓ L).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex ⊓ L.toPreAbstractSimplicialComplex from rfl,
    PreAbstractSimplicialComplex.mem_inf]
  tauto

end OneSkeleton

end AbstractSimplicialComplex

namespace SimpleGraph

section CliqueComplexAndFroberg
variable {V : Type*}
/-- The lower set `{S : Set V | G.IsClique S}` of cliques of `G`. -/
def cliqueLowerSet (G : SimpleGraph V) : LowerSet (Set V) :=
  ⟨{S : Set V | G.IsClique S}, fun _ _ hTS hS ↦ hS.subset hTS⟩

/-- Definitional formula for `SimpleGraph.cliqueLowerSet`. -/
lemma cliqueLowerSet_def (G : SimpleGraph V) :
    G.cliqueLowerSet = ⟨{S : Set V | G.IsClique S}, fun _ _ hTS hS ↦ hS.subset hTS⟩ := (rfl)

/-- Underlying carrier set of `G.cliqueLowerSet`. -/
@[simp] lemma coe_cliqueLowerSet (G : SimpleGraph V) :
    (G.cliqueLowerSet : Set (Set V)) = {S : Set V | G.IsClique S} := (rfl)

/-- A subset `S` belongs to `G.cliqueLowerSet` iff `S` is a clique of `G`. -/
@[simp, grind =] lemma mem_cliqueLowerSet_iff {G : SimpleGraph V} {S : Set V} :
    S ∈ G.cliqueLowerSet ↔ G.IsClique S := Iff.rfl

/-- The clique lower set of `G` is the independence lower set of `Gᶜ`. -/
theorem cliqueLowerSet_eq_indepLowerSet_compl (G : SimpleGraph V) :
    G.cliqueLowerSet = Gᶜ.indepLowerSet := SetLike.ext fun _ ↦ by simp

/-- The independence lower set of `G` is the clique lower set of `Gᶜ`. -/
theorem indepLowerSet_eq_cliqueLowerSet_compl (G : SimpleGraph V) :
    G.indepLowerSet = Gᶜ.cliqueLowerSet := SetLike.ext fun _ ↦ by simp

/-- The clique lower set of the complete graph `⊤` is `⊤`. -/
@[simp, grind =] theorem cliqueLowerSet_top : (⊤ : SimpleGraph V).cliqueLowerSet = ⊤ := by
  rw [cliqueLowerSet_eq_indepLowerSet_compl, compl_top, indepLowerSet_bot]

/-- `SimpleGraph.cliqueLowerSet` is monotone with respect to graph inclusion. -/
theorem cliqueLowerSet_mono : Monotone (cliqueLowerSet (V := V)) :=
  fun _ _ hGH _ hS ↦ hS.mono hGH

/-- The clique lower set of `G ⊓ H` is `G.cliqueLowerSet ⊓ H.cliqueLowerSet`. -/
@[simp, grind =] theorem cliqueLowerSet_inf (G H : SimpleGraph V) :
    (G ⊓ H).cliqueLowerSet = G.cliqueLowerSet ⊓ H.cliqueLowerSet := by
  rw [cliqueLowerSet_eq_indepLowerSet_compl, compl_inf, indepLowerSet_sup,
    ← cliqueLowerSet_eq_indepLowerSet_compl, ← cliqueLowerSet_eq_indepLowerSet_compl]

/-- Inclusion of clique lower sets characterizes graph inclusion. -/
@[simp, grind =] theorem cliqueLowerSet_le_cliqueLowerSet_iff {G H : SimpleGraph V} :
    G.cliqueLowerSet ≤ H.cliqueLowerSet ↔ G ≤ H := by
  rw [cliqueLowerSet_eq_indepLowerSet_compl, cliqueLowerSet_eq_indepLowerSet_compl,
    indepLowerSet_le_indepLowerSet_iff, compl_le_compl_iff_le]

/-- `SimpleGraph.cliqueLowerSet` is injective. -/
@[simp, grind =] theorem cliqueLowerSet_inj {G H : SimpleGraph V} :
    G.cliqueLowerSet = H.cliqueLowerSet ↔ G = H :=
  ⟨fun h ↦ le_antisymm (cliqueLowerSet_le_cliqueLowerSet_iff.mp h.le)
      (cliqueLowerSet_le_cliqueLowerSet_iff.mp h.ge), fun h ↦ h ▸ rfl⟩

/-- The clique complex of `G` equals the independence complex of `Gᶜ`. -/
theorem cliqueComplex_eq_indepComplex_compl (G : SimpleGraph V) :
    G.cliqueComplex = Gᶜ.indepComplex := SetLike.ext fun _ ↦ by simp

/-- The independence complex of `G` equals the clique complex of `Gᶜ`. -/
theorem indepComplex_eq_cliqueComplex_compl (G : SimpleGraph V) :
    G.indepComplex = Gᶜ.cliqueComplex := SetLike.ext fun _ ↦ by simp

/-- The face ideal of `G.cliqueComplex` is `G.cliqueLowerSet`. -/
@[simp, grind =] theorem faceIdeal_cliqueComplex (G : SimpleGraph V) :
    G.cliqueComplex.faceIdeal = G.cliqueLowerSet := by
  rw [cliqueComplex_eq_indepComplex_compl, faceIdeal_indepComplex,
    cliqueLowerSet_eq_indepLowerSet_compl]

/-- Inclusion of clique complexes characterizes graph inclusion. -/
@[simp, grind =] theorem cliqueComplex_le_cliqueComplex_iff {G H : SimpleGraph V} :
    G.cliqueComplex ≤ H.cliqueComplex ↔ G ≤ H := by
  rw [cliqueComplex_eq_indepComplex_compl, cliqueComplex_eq_indepComplex_compl,
    indepComplex_le_indepComplex_iff, compl_le_compl_iff_le]

/-- `SimpleGraph.cliqueComplex` is injective. -/
@[simp, grind =] theorem cliqueComplex_inj {G H : SimpleGraph V} :
    G.cliqueComplex = H.cliqueComplex ↔ G = H :=
  ⟨fun h ↦ le_antisymm (cliqueComplex_le_cliqueComplex_iff.mp h.le)
      (cliqueComplex_le_cliqueComplex_iff.mp h.ge), fun h ↦ h ▸ rfl⟩

/-- Minimal finite non-faces of `G.cliqueLowerSet` are precisely the non-adjacent distinct pairs
`{u, v}` of `G`. -/
theorem isMinimalNonFace_cliqueLowerSet_iff [DecidableEq V] {G : SimpleGraph V} {τ : Finset V} :
    G.cliqueLowerSet.IsMinimalNonFace τ ↔ ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ τ = {u, v} := by
  simp only [cliqueLowerSet_eq_indepLowerSet_compl, isMinimalNonFace_indepLowerSet_iff, compl_adj,
    and_assoc]

/-- Minimal finite non-faces of `G.cliqueComplex` are precisely the non-adjacent distinct pairs
`{u, v}` of `G`. -/
theorem isMinimalNonFace_cliqueComplex_iff [DecidableEq V] {G : SimpleGraph V} {τ : Finset V} :
    G.cliqueComplex.IsMinimalNonFace τ ↔ ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ τ = {u, v} := by
  rw [AbstractSimplicialComplex.isMinimalNonFace_def, faceIdeal_cliqueComplex,
    isMinimalNonFace_cliqueLowerSet_iff]

/-- The 1-skeleton of `G.indepComplex` is the complement graph `Gᶜ`. -/
@[simp, grind =] theorem oneSkeleton_indepComplex (G : SimpleGraph V) :
    G.indepComplex.oneSkeleton = Gᶜ := by
  rw [indepComplex_eq_cliqueComplex_compl, oneSkeleton_cliqueComplex]

end CliqueComplexAndFroberg

end SimpleGraph

namespace AbstractSimplicialComplex

section FrobergCharacterization
variable {V : Type*}
/-- Every abstract simplicial complex `K` is contained in the clique complex of its 1-skeleton. -/
theorem le_cliqueComplex_oneSkeleton (K : AbstractSimplicialComplex V) :
    K ≤ K.oneSkeleton.cliqueComplex := by
  classical
  intro σ hσ
  refine SimpleGraph.mem_cliqueComplex_iff.mpr ⟨(K.isRelLowerSet_faces hσ).1, ?_⟩
  intro u hu v hv hne
  rw [oneSkeleton_adj]
  exact ⟨hne, (K.isRelLowerSet_faces hσ).2
    (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
    (Finset.insert_nonempty u {v})⟩

/-- **Fröberg's combinatorial characterization of flag complexes**: an abstract simplicial complex
`K` is flag if and only if it equals the clique complex of its 1-skeleton. -/
theorem isFlag_iff_cliqueComplex_oneSkeleton_eq_self {K : AbstractSimplicialComplex V} :
    K.IsFlag ↔ K.oneSkeleton.cliqueComplex = K := by
  classical
  refine ⟨fun hflag ↦ le_antisymm ?_ K.le_cliqueComplex_oneSkeleton,
    fun heq ↦ heq ▸ K.oneSkeleton.isFlag_cliqueComplex⟩
  intro σ hσ
  obtain ⟨hσne, hcl⟩ := SimpleGraph.mem_cliqueComplex_iff.mp hσ
  refine isFlag_iff.mp hflag hσne fun τ hτσ hτcard ↦ ?_
  obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp hτcard
  exact (oneSkeleton_adj.mp (hcl (hτσ (by simp)) (hτσ (by simp)) hne)).2

/-- An abstract simplicial complex `K` is flag iff `K = G.cliqueComplex` for some graph `G`. -/
theorem isFlag_iff_exists_cliqueComplex {K : AbstractSimplicialComplex V} :
    K.IsFlag ↔ ∃ G : SimpleGraph V, G.cliqueComplex = K :=
  ⟨fun h ↦ ⟨K.oneSkeleton, isFlag_iff_cliqueComplex_oneSkeleton_eq_self.mp h⟩,
    fun ⟨G, hG⟩ ↦ hG ▸ G.isFlag_cliqueComplex⟩

end FrobergCharacterization

end AbstractSimplicialComplex

namespace SimpleGraph

section CliqueComplexOrderIso
variable {V : Type*}
/-- The order isomorphism between simple graphs on `V` and flag abstract simplicial complexes
on `V`, sending `G` to `⟨G.cliqueComplex, G.isFlag_cliqueComplex⟩` and `K` to `K.1.oneSkeleton`. -/
def cliqueComplexOrderIso :
    SimpleGraph V ≃o {K : AbstractSimplicialComplex V // K.IsFlag} where
  toFun G := ⟨G.cliqueComplex, G.isFlag_cliqueComplex⟩
  invFun K := K.val.oneSkeleton
  left_inv := oneSkeleton_cliqueComplex
  right_inv K := Subtype.ext
    (AbstractSimplicialComplex.isFlag_iff_cliqueComplex_oneSkeleton_eq_self.mp K.property)
  map_rel_iff' := cliqueComplex_le_cliqueComplex_iff

/-- Definitional formula for `SimpleGraph.cliqueComplexOrderIso`. -/
lemma cliqueComplexOrderIso_def :
    (cliqueComplexOrderIso (V := V)) =
      { toFun := fun G ↦ ⟨G.cliqueComplex, G.isFlag_cliqueComplex⟩
        invFun := fun K ↦ K.val.oneSkeleton
        left_inv := oneSkeleton_cliqueComplex
        right_inv := fun K ↦ Subtype.ext
          (AbstractSimplicialComplex.isFlag_iff_cliqueComplex_oneSkeleton_eq_self.mp K.property)
        map_rel_iff' := cliqueComplex_le_cliqueComplex_iff } := (rfl)

/-- Underlying complex of `SimpleGraph.cliqueComplexOrderIso G` is `G.cliqueComplex`. -/
@[simp, grind =] lemma coe_cliqueComplexOrderIso_apply (G : SimpleGraph V) :
    (cliqueComplexOrderIso G : AbstractSimplicialComplex V) = G.cliqueComplex := (rfl)

/-- Inverse evaluation of `SimpleGraph.cliqueComplexOrderIso` returns the 1-skeleton. -/
@[simp, grind =] lemma cliqueComplexOrderIso_symm_apply
    (K : {K : AbstractSimplicialComplex V // K.IsFlag}) :
    cliqueComplexOrderIso.symm K = K.val.oneSkeleton := (rfl)

end CliqueComplexOrderIso

section EdgeIdealAndRing
variable {V : Type*}
/-- The edge ideal of a simple graph `G : SimpleGraph V` over a commutative semiring `R`,
spanned by the quadratic monomials `X u * X v` for adjacent vertices `u` and `v`. -/
noncomputable def edgeIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    Ideal (MvPolynomial V R) :=
  Ideal.span {p : MvPolynomial V R | ∃ u v : V, G.Adj u v ∧ p = MvPolynomial.X u * MvPolynomial.X v}

/-- Definitional formula for `SimpleGraph.edgeIdeal`. -/
lemma edgeIdeal_def (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.edgeIdeal R =
      Ideal.span {p : MvPolynomial V R |
        ∃ u v : V, G.Adj u v ∧ p = MvPolynomial.X u * MvPolynomial.X v} := (rfl)

/-- If `G.Adj u v`, then `X u * X v` belongs to `G.edgeIdeal R`. -/
theorem mul_X_mem_edgeIdeal_of_adj (R : Type*) [CommSemiring R] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    MvPolynomial.X u * MvPolynomial.X v ∈ G.edgeIdeal R :=
  Ideal.subset_span ⟨u, v, hadj, rfl⟩

/-- The edge ideal of the empty graph `⊥` is `⊥`. -/
@[simp, grind =] theorem edgeIdeal_bot (R : Type*) [CommSemiring R] :
    (⊥ : SimpleGraph V).edgeIdeal R = ⊥ := by
  rw [edgeIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨u, v, hadj, rfl⟩
  exact ((bot_adj u v).mp hadj).elim

/-- `SimpleGraph.edgeIdeal R` is monotone with respect to graph inclusion. -/
theorem edgeIdeal_mono (R : Type*) [CommSemiring R] :
    Monotone (edgeIdeal R : SimpleGraph V → Ideal (MvPolynomial V R)) :=
  fun _ _ hGH ↦ Ideal.span_mono fun _ ⟨u, v, hadj, hp⟩ ↦ ⟨u, v, hGH hadj, hp⟩

/-- The edge ideal of `G ⊔ H` is `G.edgeIdeal R ⊔ H.edgeIdeal R`. -/
@[simp, grind =] theorem edgeIdeal_sup (R : Type*) [CommSemiring R] (G H : SimpleGraph V) :
    (G ⊔ H).edgeIdeal R = G.edgeIdeal R ⊔ H.edgeIdeal R := by
  have hset :
      {p : MvPolynomial V R |
        ∃ u v : V, (G ⊔ H).Adj u v ∧ p = MvPolynomial.X u * MvPolynomial.X v} =
      {p : MvPolynomial V R |
        ∃ u v : V, G.Adj u v ∧ p = MvPolynomial.X u * MvPolynomial.X v} ∪
      {p : MvPolynomial V R |
        ∃ u v : V, H.Adj u v ∧ p = MvPolynomial.X u * MvPolynomial.X v} := by
    ext p
    simp only [Set.mem_ofPred, Set.mem_union, sup_adj]
    exact ⟨fun ⟨u, v, hadj, hp⟩ ↦ hadj.imp (fun h ↦ ⟨u, v, h, hp⟩) (fun h ↦ ⟨u, v, h, hp⟩),
      fun h ↦ h.elim (fun ⟨u, v, hG, hp⟩ ↦ ⟨u, v, Or.inl hG, hp⟩)
        (fun ⟨u, v, hH, hp⟩ ↦ ⟨u, v, Or.inr hH, hp⟩)⟩
  rw [edgeIdeal_def, edgeIdeal_def, edgeIdeal_def, hset, Ideal.span_union]

/-- **Stanley–Reisner identification of the edge ideal**: `G.edgeIdeal R` coincides with the
Stanley–Reisner ideal of `G.indepLowerSet`. -/
theorem edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) :
    G.edgeIdeal R = MvPolynomial.stanleyReisnerIdeal R G.indepLowerSet := by
  classical
  rw [edgeIdeal_def, MvPolynomial.stanleyReisnerIdeal_eq_span_isMinimalNonFace]
  congr 1
  ext p
  simp only [Set.mem_ofPred, Set.mem_image, isMinimalNonFace_indepLowerSet_iff]
  refine ⟨fun ⟨u, v, hadj, hp⟩ ↦ ⟨{u, v}, ⟨u, v, hadj, rfl⟩, ?_⟩, ?_⟩
  · rw [hp, MvPolynomial.squarefreeMonomial_def, Finset.prod_pair hadj.ne]
  · rintro ⟨_, ⟨u, v, hadj, rfl⟩, rfl⟩
    exact ⟨u, v, hadj, by rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair hadj.ne]⟩

/-- **Stanley–Reisner identification of the edge ideal**: `G.edgeIdeal R` coincides with the
Stanley–Reisner ideal of the independence complex `G.indepComplex`. -/
theorem edgeIdeal_eq_stanleyReisnerIdeal_indepComplex (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) :
    G.edgeIdeal R = G.indepComplex.stanleyReisnerIdeal R := by
  rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def, faceIdeal_indepComplex,
    edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]

/-- Monomial support criterion for the edge ideal: `f ∈ G.edgeIdeal R` iff for every exponent
`m ∈ f.support`, `(m.support : Set V)` is not an independent set of `G`. -/
@[grind =] theorem mem_edgeIdeal_iff {R : Type*} [CommSemiring R] {G : SimpleGraph V}
    {f : MvPolynomial V R} :
    f ∈ G.edgeIdeal R ↔ ∀ m ∈ f.support, ¬ G.IsIndepSet (m.support : Set V) := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet, MvPolynomial.mem_stanleyReisnerIdeal_iff]
  rfl

/-- Over `[Nontrivial R]`, `squarefreeMonomial R S ∈ G.edgeIdeal R ↔ ¬ G.IsIndepSet (S : Set V)`. -/
@[simp, grind =] theorem squarefreeMonomial_mem_edgeIdeal_iff (R : Type*) [CommSemiring R]
    [Nontrivial R] {G : SimpleGraph V} {S : Finset V} :
    MvPolynomial.squarefreeMonomial R S ∈ G.edgeIdeal R ↔ ¬ G.IsIndepSet (S : Set V) := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet,
    MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, mem_indepLowerSet_iff]

/-- Over `[Nontrivial R]`, `X u * X v ∈ G.edgeIdeal R ↔ G.Adj u v`. -/
@[simp, grind =] theorem mul_X_mem_edgeIdeal_iff (R : Type*) [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {u v : V} :
    MvPolynomial.X u * MvPolynomial.X v ∈ G.edgeIdeal R ↔ G.Adj u v := by
  refine ⟨fun hmem ↦ ?_, mul_X_mem_edgeIdeal_of_adj R⟩
  classical
  by_cases hne : u = v
  · subst hne
    have hsq : (MvPolynomial.X u * MvPolynomial.X u : MvPolynomial V R) =
        MvPolynomial.monomial (Finsupp.single u 2) (1 : R) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    have hsupp : (Finsupp.single u 2).support = {u} := Finsupp.support_single u (by decide)
    have h_in_supp : Finsupp.single u 2 ∈
        (MvPolynomial.X u * MvPolynomial.X u : MvPolynomial V R).support := by
      rw [hsq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      exact one_ne_zero
    have hm := (mem_edgeIdeal_iff.mp hmem) (Finsupp.single u 2) h_in_supp
    rw [hsupp, Finset.coe_singleton, ← mem_indepLowerSet_iff] at hm
    exact (hm (G.singleton_mem_indepLowerSet u)).elim
  · have hprod : MvPolynomial.X u * MvPolynomial.X v =
        MvPolynomial.squarefreeMonomial R ({u, v} : Finset V) := by
      rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair hne]
    rw [hprod, squarefreeMonomial_mem_edgeIdeal_iff, Finset.coe_pair, ← isClique_compl,
      isClique_pair, compl_adj] at hmem
    push Not at hmem
    exact hmem.2 hne

/-- Over `[CommSemiring R] [Nontrivial R]`, `G.edgeIdeal R ≤ H.edgeIdeal R ↔ G ≤ H`. -/
@[simp, grind =] theorem edgeIdeal_le_edgeIdeal_iff (R : Type*) [CommSemiring R] [Nontrivial R]
    {G H : SimpleGraph V} :
    G.edgeIdeal R ≤ H.edgeIdeal R ↔ G ≤ H := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepComplex, edgeIdeal_eq_stanleyReisnerIdeal_indepComplex,
    AbstractSimplicialComplex.stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff,
    indepComplex_le_indepComplex_iff]

/-- Over `[CommSemiring R] [Nontrivial R]`, `edgeIdeal R` is injective on simple graphs. -/
@[simp, grind =] theorem edgeIdeal_inj (R : Type*) [CommSemiring R] [Nontrivial R]
    {G H : SimpleGraph V} :
    G.edgeIdeal R = H.edgeIdeal R ↔ G = H :=
  ⟨fun h ↦ le_antisymm ((edgeIdeal_le_edgeIdeal_iff R).mp h.le)
      ((edgeIdeal_le_edgeIdeal_iff R).mp h.ge), fun h ↦ h ▸ rfl⟩

/-- Over `[CommSemiring R] [Nontrivial R]`, `G.edgeIdeal R = ⊥ ↔ G = ⊥`. -/
@[simp, grind =] theorem edgeIdeal_eq_bot_iff (R : Type*) [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} :
    G.edgeIdeal R = ⊥ ↔ G = ⊥ := by
  rw [← edgeIdeal_bot R, edgeIdeal_inj R]

/-- Over `[CommSemiring R] [Nontrivial R]`, `G.edgeIdeal R ≠ ⊤` for every simple graph `G`. -/
theorem edgeIdeal_ne_top (R : Type*) [CommSemiring R] [Nontrivial R] (G : SimpleGraph V) :
    G.edgeIdeal R ≠ ⊤ := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet, ne_eq,
    MvPolynomial.stanleyReisnerIdeal_eq_top_iff]
  exact G.indepLowerSet_ne_bot

/-- The Stanley–Reisner ideal of the clique complex `G.cliqueComplex` is the edge ideal of `Gᶜ`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_cliqueComplex (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) :
    G.cliqueComplex.stanleyReisnerIdeal R = Gᶜ.edgeIdeal R := by
  rw [cliqueComplex_eq_indepComplex_compl, edgeIdeal_eq_stanleyReisnerIdeal_indepComplex]

/-- The Stanley–Reisner ideal of `G.cliqueLowerSet` is the edge ideal of `Gᶜ`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_cliqueLowerSet (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) :
    MvPolynomial.stanleyReisnerIdeal R G.cliqueLowerSet = Gᶜ.edgeIdeal R := by
  rw [cliqueLowerSet_eq_indepLowerSet_compl, edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]

/-- Over any reduced commutative ring `R`, the edge ideal `G.edgeIdeal R` is a radical ideal. -/
theorem isRadical_edgeIdeal (R : Type*) [CommRing R] [IsReduced R] (G : SimpleGraph V) :
    (G.edgeIdeal R).IsRadical := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  exact MvPolynomial.stanleyReisnerIdeal_isRadical R G.indepLowerSet

/-- Over any reduced commutative ring `R`, `(G.edgeIdeal R).radical = G.edgeIdeal R`. -/
@[simp] theorem radical_edgeIdeal (R : Type*) [CommRing R] [IsReduced R] (G : SimpleGraph V) :
    (G.edgeIdeal R).radical = G.edgeIdeal R :=
  (G.isRadical_edgeIdeal R).radical

/-- The edge ring `R[V] ⧸ G.edgeIdeal R` of a simple graph `G : SimpleGraph V` over `R`. -/
abbrev EdgeRing (R : Type*) [CommRing R] (G : SimpleGraph V) :=
  MvPolynomial V R ⧸ G.edgeIdeal R

/-- Canonical quotient `R`-algebra map `MvPolynomial V R →ₐ[R] G.EdgeRing R`. -/
noncomputable def edgeRingMk (R : Type*) [CommRing R] (G : SimpleGraph V) :
    MvPolynomial V R →ₐ[R] G.EdgeRing R :=
  Ideal.Quotient.mkₐ R (G.edgeIdeal R)

/-- Definitional formula for `SimpleGraph.edgeRingMk`. -/
lemma edgeRingMk_def (R : Type*) [CommRing R] (G : SimpleGraph V) :
    G.edgeRingMk R = Ideal.Quotient.mkₐ R (G.edgeIdeal R) := (rfl)

/-- The `v`-th vertex coordinate residue class in `G.EdgeRing R`. -/
noncomputable def edgeRingVar (R : Type*) [CommRing R] (G : SimpleGraph V) (v : V) :
    G.EdgeRing R :=
  G.edgeRingMk R (MvPolynomial.X v)

/-- Definitional formula for `SimpleGraph.edgeRingVar`. -/
lemma edgeRingVar_def (R : Type*) [CommRing R] (G : SimpleGraph V) (v : V) :
    G.edgeRingVar R v = G.edgeRingMk R (MvPolynomial.X v) := (rfl)

/-- Evaluating `G.edgeRingMk R` on the variable `X v` yields `G.edgeRingVar R v`. -/
@[simp, grind =] lemma edgeRingMk_X (R : Type*) [CommRing R] (G : SimpleGraph V) (v : V) :
    G.edgeRingMk R (MvPolynomial.X v) = G.edgeRingVar R v := (rfl)

/-- Over `[IsReduced R]`, `G.EdgeRing R` is a reduced ring. -/
instance instIsReducedEdgeRing (R : Type*) [CommRing R] [IsReduced R] (G : SimpleGraph V) :
    IsReduced (G.EdgeRing R) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (G.isRadical_edgeIdeal R)

/-- Over `[Nontrivial R]`, `G.EdgeRing R` is nontrivial. -/
instance instNontrivialEdgeRing (R : Type*) [CommRing R] [Nontrivial R] (G : SimpleGraph V) :
    Nontrivial (G.EdgeRing R) :=
  Ideal.Quotient.nontrivial_iff.mpr (G.edgeIdeal_ne_top R)

/-- Canonical `R`-algebra isomorphism between the edge ring `G.EdgeRing R` and the Stanley–Reisner
face ring `G.indepComplex.StanleyReisnerRing R`. -/
noncomputable def edgeRingAlgEquivStanleyReisnerRing (R : Type*) [CommRing R]
    (G : SimpleGraph V) :
    G.EdgeRing R ≃ₐ[R] G.indepComplex.StanleyReisnerRing R :=
  Ideal.quotientEquivAlgOfEq R
    ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepComplex R).trans
      (G.indepComplex.stanleyReisnerIdeal_def R))

/-- Definitional formula for `SimpleGraph.edgeRingAlgEquivStanleyReisnerRing`. -/
lemma edgeRingAlgEquivStanleyReisnerRing_def (R : Type*) [CommRing R] (G : SimpleGraph V) :
    G.edgeRingAlgEquivStanleyReisnerRing R =
      Ideal.quotientEquivAlgOfEq R
        ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepComplex R).trans
          (G.indepComplex.stanleyReisnerIdeal_def R)) := (rfl)

/-- Action of `edgeRingAlgEquivStanleyReisnerRing` on quotient classes `G.edgeRingMk R f`. -/
@[simp, grind =] lemma edgeRingAlgEquivStanleyReisnerRing_mk (R : Type*) [CommRing R]
    (G : SimpleGraph V) (f : MvPolynomial V R) :
    G.edgeRingAlgEquivStanleyReisnerRing R (G.edgeRingMk R f) =
      MvPolynomial.stanleyReisnerMk R G.indepComplex.faceIdeal f := by
  rw [edgeRingAlgEquivStanleyReisnerRing_def, edgeRingMk_def, MvPolynomial.stanleyReisnerMk_def,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk]

/-- Action of `edgeRingAlgEquivStanleyReisnerRing` on vertex variables `G.edgeRingVar R v`. -/
@[simp, grind =] lemma edgeRingAlgEquivStanleyReisnerRing_var (R : Type*) [CommRing R]
    (G : SimpleGraph V) (v : V) :
    G.edgeRingAlgEquivStanleyReisnerRing R (G.edgeRingVar R v) =
      MvPolynomial.stanleyReisnerVar R G.indepComplex.faceIdeal v := by
  rw [← edgeRingMk_X, ← MvPolynomial.stanleyReisnerMk_X, edgeRingAlgEquivStanleyReisnerRing_mk]

/-- Inverse action of `edgeRingAlgEquivStanleyReisnerRing` on `stanleyReisnerMk` classes. -/
@[simp, grind =] lemma edgeRingAlgEquivStanleyReisnerRing_symm_mk (R : Type*) [CommRing R]
    (G : SimpleGraph V) (f : MvPolynomial V R) :
    (G.edgeRingAlgEquivStanleyReisnerRing R).symm
      (MvPolynomial.stanleyReisnerMk R G.indepComplex.faceIdeal f) =
      G.edgeRingMk R f := by
  rw [edgeRingAlgEquivStanleyReisnerRing_def, Ideal.quotientEquivAlgOfEq_symm, edgeRingMk_def,
    MvPolynomial.stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.quotientEquivAlgOfEq_mk]

/-- Inverse action of `edgeRingAlgEquivStanleyReisnerRing` on `stanleyReisnerVar` generators. -/
@[simp, grind =] lemma edgeRingAlgEquivStanleyReisnerRing_symm_var (R : Type*) [CommRing R]
    (G : SimpleGraph V) (v : V) :
    (G.edgeRingAlgEquivStanleyReisnerRing R).symm
      (MvPolynomial.stanleyReisnerVar R G.indepComplex.faceIdeal v) =
      G.edgeRingVar R v := by
  rw [← edgeRingMk_X, ← MvPolynomial.stanleyReisnerMk_X,
    edgeRingAlgEquivStanleyReisnerRing_symm_mk]

end EdgeIdealAndRing

section VertexCoverAndAlexanderDuality
variable {V : Type*}
/-- A vertex subset `C` is a vertex cover of `G` iff its complement `Cᶜ` is an independent set
of `G`. -/
theorem isVertexCover_iff_isIndepSet_compl {G : SimpleGraph V} {C : Set V} :
    G.IsVertexCover C ↔ G.IsIndepSet Cᶜ :=
  isIndepSet_compl_iff_isVertexCover.symm

/-- Combinatorial Alexander duality between `G.indepLowerSet` and vertex covers of `G`: a subset
`C : Set V` belongs to `G.indepLowerSet.alexanderDual` if and only if `C` is not a vertex cover
of `G`. -/
@[grind =] theorem mem_alexanderDual_indepLowerSet_iff {G : SimpleGraph V} {C : Set V} :
    C ∈ G.indepLowerSet.alexanderDual ↔ ¬ G.IsVertexCover C := by
  rw [LowerSet.mem_alexanderDual_iff, mem_indepLowerSet_iff, isIndepSet_compl_iff_isVertexCover]

/-- A subset `C : Set V` is absent from `G.indepLowerSet.alexanderDual` if and only if `C` is a
vertex cover of `G`. -/
@[grind =] theorem notMem_alexanderDual_indepLowerSet_iff {G : SimpleGraph V} {C : Set V} :
    C ∉ G.indepLowerSet.alexanderDual ↔ G.IsVertexCover C := by
  rw [mem_alexanderDual_indepLowerSet_iff, not_not]

/-- A vertex subset `C : Set V` is a minimal vertex cover of `G` if `G.IsVertexCover C` and no
proper subset of `C` is a vertex cover of `G`. -/
def IsMinimalVertexCover (G : SimpleGraph V) (C : Set V) : Prop := Minimal G.IsVertexCover C

/-- Definitional expansion of `SimpleGraph.IsMinimalVertexCover`. -/
lemma isMinimalVertexCover_def (G : SimpleGraph V) (C : Set V) :
    G.IsMinimalVertexCover C = Minimal G.IsVertexCover C := (rfl)

/-- `G.IsMinimalVertexCover C` holds iff `G.IsVertexCover C` and every vertex cover `D ⊆ C`
satisfies `C ⊆ D`. -/
@[simp, grind =] lemma isMinimalVertexCover_iff {G : SimpleGraph V} {C : Set V} :
    G.IsMinimalVertexCover C ↔
      G.IsVertexCover C ∧ ∀ ⦃D : Set V⦄, G.IsVertexCover D → D ⊆ C → C ⊆ D := Iff.rfl

/-- Every minimal vertex cover of `G` is a vertex cover of `G`. -/
theorem IsMinimalVertexCover.isVertexCover {G : SimpleGraph V} {C : Set V}
    (hC : G.IsMinimalVertexCover C) : G.IsVertexCover C := hC.1

/-- A finite subset `C : Finset V` is a minimal finite non-face of `G.indepLowerSet.alexanderDual`
iff `(C : Set V)` is a minimal vertex cover of `G`. -/
theorem isMinimalNonFace_alexanderDual_indepLowerSet_iff {G : SimpleGraph V} {C : Finset V} :
    G.indepLowerSet.alexanderDual.IsMinimalNonFace C ↔ G.IsMinimalVertexCover (C : Set V) := by
  rw [LowerSet.isMinimalNonFace_iff, notMem_alexanderDual_indepLowerSet_iff,
    isMinimalVertexCover_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin D hD hDC ↦ ?_, fun hmin T hTC ↦ ?_⟩
  · classical
    have hDfin : D.Finite := C.finite_toSet.subset hDC
    by_contra hnot
    have hssub : hDfin.toFinset ⊂ C := by
      rw [← Finset.coe_ssubset, Set.Finite.coe_toFinset]
      exact ssubset_of_subset_not_subset hDC hnot
    have hmem := hmin hssub
    rw [Set.Finite.coe_toFinset, mem_alexanderDual_indepLowerSet_iff] at hmem
    exact hmem hD
  · rw [mem_alexanderDual_indepLowerSet_iff]
    intro hT
    exact hTC.not_subset (Finset.coe_subset.mp (hmin hT (Finset.coe_subset.mpr hTC.subset)))

/-- The vertex-cover ideal of a simple graph `G : SimpleGraph V` over `R`, defined as the
Stanley–Reisner ideal of the Alexander dual `G.indepLowerSet.alexanderDual`. -/
noncomputable def coverIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    Ideal (MvPolynomial V R) :=
  MvPolynomial.stanleyReisnerIdeal R G.indepLowerSet.alexanderDual

/-- Definitional formula for `SimpleGraph.coverIdeal`. -/
lemma coverIdeal_def (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.coverIdeal R = MvPolynomial.stanleyReisnerIdeal R G.indepLowerSet.alexanderDual := (rfl)

/-- The vertex-cover ideal `G.coverIdeal R` is spanned by the squarefree monomials of finite
vertex covers of `G`. -/
theorem coverIdeal_eq_span_isVertexCover (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.coverIdeal R =
      Ideal.span ((MvPolynomial.squarefreeMonomial R) ''
        {C : Finset V | G.IsVertexCover (C : Set V)}) := by
  rw [coverIdeal_def, MvPolynomial.stanleyReisnerIdeal_def]
  congr 2; ext C; exact notMem_alexanderDual_indepLowerSet_iff

/-- The vertex-cover ideal `G.coverIdeal R` is spanned by the squarefree monomials of finite
minimal vertex covers of `G`. -/
theorem coverIdeal_eq_span_isMinimalVertexCover (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.coverIdeal R =
      Ideal.span ((MvPolynomial.squarefreeMonomial R) ''
        {C : Finset V | G.IsMinimalVertexCover (C : Set V)}) := by
  rw [coverIdeal_def, MvPolynomial.stanleyReisnerIdeal_eq_span_isMinimalNonFace]
  congr 2; ext C; exact isMinimalNonFace_alexanderDual_indepLowerSet_iff

/-- Monomial support criterion for the vertex-cover ideal: `f ∈ G.coverIdeal R` iff for every
exponent `m ∈ f.support`, `(m.support : Set V)` is a vertex cover of `G`. -/
@[grind =] theorem mem_coverIdeal_iff {R : Type*} [CommSemiring R] {G : SimpleGraph V}
    {f : MvPolynomial V R} :
    f ∈ G.coverIdeal R ↔ ∀ m ∈ f.support, G.IsVertexCover (m.support : Set V) := by
  rw [coverIdeal_def, MvPolynomial.mem_stanleyReisnerIdeal_iff]
  exact forall₂_congr fun _ _ ↦ notMem_alexanderDual_indepLowerSet_iff

/-- Over `[Nontrivial R]`, `squarefreeMonomial R C ∈ G.coverIdeal R` iff `G.IsVertexCover ↑C`. -/
@[simp, grind =] theorem squarefreeMonomial_mem_coverIdeal_iff (R : Type*) [CommSemiring R]
    [Nontrivial R] {G : SimpleGraph V} {C : Finset V} :
    MvPolynomial.squarefreeMonomial R C ∈ G.coverIdeal R ↔ G.IsVertexCover (C : Set V) := by
  rw [coverIdeal_def, MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff,
    notMem_alexanderDual_indepLowerSet_iff]

/-- The vertex-cover ideal of the empty graph `⊥` is `⊤` (since `∅` is a vertex cover of `⊥`). -/
@[simp, grind =] theorem coverIdeal_bot (R : Type*) [CommSemiring R] :
    (⊥ : SimpleGraph V).coverIdeal R = ⊤ := by
  rw [coverIdeal_def, indepLowerSet_bot, LowerSet.alexanderDual_top,
    MvPolynomial.stanleyReisnerIdeal_bot]

/-- `SimpleGraph.coverIdeal R` reverses graph inclusion (`G ≤ H → H.coverIdeal R ≤ G.coverIdeal R`).
-/
theorem coverIdeal_anti (R : Type*) [CommSemiring R] :
    Antitone (coverIdeal R : SimpleGraph V → Ideal (MvPolynomial V R)) :=
  fun _ _ hGH ↦ MvPolynomial.stanleyReisnerIdeal_anti R
    (LowerSet.alexanderDual_antitone (indepLowerSet_anti hGH))

/-- The vertex-cover ideal of `G ⊔ H` is `G.coverIdeal R ⊓ H.coverIdeal R`. -/
@[simp, grind =] theorem coverIdeal_sup (R : Type*) [CommSemiring R] (G H : SimpleGraph V) :
    (G ⊔ H).coverIdeal R = G.coverIdeal R ⊓ H.coverIdeal R := by
  rw [coverIdeal_def, indepLowerSet_sup, LowerSet.alexanderDual_inf,
    MvPolynomial.stanleyReisnerIdeal_sup, ← coverIdeal_def, ← coverIdeal_def]

/-- Over any reduced commutative ring `R`, `G.coverIdeal R` is a radical ideal. -/
theorem isRadical_coverIdeal (R : Type*) [CommRing R] [IsReduced R] (G : SimpleGraph V) :
    (G.coverIdeal R).IsRadical := by
  rw [coverIdeal_def]
  exact MvPolynomial.stanleyReisnerIdeal_isRadical R G.indepLowerSet.alexanderDual

/-- **Edge–Cover Alexander Duality (Cover Ideal Primary Decomposition)**: the vertex-cover ideal
`G.coverIdeal R` equals the intersection over all edges `G.Adj u v` of the two-variable coordinate
ideals `Ideal.span {X u, X v}`. -/
theorem coverIdeal_eq_iInf_span_pair_X (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.coverIdeal R =
      ⨅ (u : V) (v : V) (_ : G.Adj u v),
        Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V R)) := by
  ext f
  have hpair : ∀ u v : V,
      ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V R)) =
        MvPolynomial.X '' ({u, v} : Set V) := fun u v ↦ by rw [Set.image_pair]
  simp only [mem_coverIdeal_iff, Ideal.mem_iInf, hpair, MvPolynomial.mem_ideal_span_X_image,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    ← Finsupp.mem_support_iff, ← Finset.mem_coe, IsVertexCover]
  exact ⟨fun hf u v hadj m hm ↦ hf m hm hadj, fun hf m hm u v hadj ↦ hf u v hadj m hm⟩

/-- **Edge–Cover Alexander Duality (Edge Ideal Primary Decomposition)**: the edge ideal
`G.edgeIdeal R` equals the intersection over all vertex covers `C` of `G` of the variable ideals
`Ideal.span (X '' C)`. -/
theorem edgeIdeal_eq_iInf_span_X_isVertexCover (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.edgeIdeal R =
      ⨅ (C : Set V) (_ : G.IsVertexCover C),
        Ideal.span (MvPolynomial.X '' C : Set (MvPolynomial V R)) := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet,
    MvPolynomial.stanleyReisnerIdeal_eq_iInf_span_X_compl]
  refine le_antisymm (le_iInf₂ fun C hC ↦ ?_) (le_iInf₂ fun S hS ↦ ?_)
  · have hSc : Cᶜ ∈ G.indepLowerSet :=
      mem_indepLowerSet_iff.mpr (isIndepSet_compl_iff_isVertexCover.mpr hC)
    exact iInf₂_le_of_le Cᶜ hSc (by rw [compl_compl])
  · have hC : G.IsVertexCover Sᶜ := isVertexCover_compl.mpr (mem_indepLowerSet_iff.mp hS)
    exact iInf₂_le_of_le Sᶜ hC le_rfl

end VertexCoverAndAlexanderDuality

section FinThreeWitnesses
/-- Over `[CommSemiring R] [Nontrivial R]`, the edge ideal of `⊤ : SimpleGraph (Fin 3)` ($K_3$) is
`Ideal.span {X 0 * X 1, X 0 * X 2, X 1 * X 2}`. -/
theorem edgeIdeal_top_fin_three (R : Type*) [CommSemiring R] [Nontrivial R] :
    (⊤ : SimpleGraph (Fin 3)).edgeIdeal R =
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 1 * MvPolynomial.X 2} : Set (MvPolynomial (Fin 3) R)) := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepComplex, indepComplex_top,
    AbstractSimplicialComplex.stanleyReisnerIdeal_bot_fin_three]

/-- Over any `[CommSemiring R]`, the edge ideal of `⊥ : SimpleGraph (Fin 3)` is `⊥`. -/
theorem edgeIdeal_bot_fin_three (R : Type*) [CommSemiring R] :
    (⊥ : SimpleGraph (Fin 3)).edgeIdeal R = ⊥ := edgeIdeal_bot R

/-- Over `[CommSemiring R] [Nontrivial R]`, the vertex-cover ideal of `⊤ : SimpleGraph (Fin 3)`
($K_3$, whose minimal vertex covers have cardinality `2`) coincides with
`Ideal.span {X 0 * X 1, X 0 * X 2, X 1 * X 2}`. -/
theorem coverIdeal_top_fin_three (R : Type*) [CommSemiring R] [Nontrivial R] :
    (⊤ : SimpleGraph (Fin 3)).coverIdeal R =
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 1 * MvPolynomial.X 2} : Set (MvPolynomial (Fin 3) R)) := by
  rw [coverIdeal_def, ← faceIdeal_indepComplex, indepComplex_top,
    AbstractSimplicialComplex.alexanderDual_faceIdeal_bot_fin_three,
    ← AbstractSimplicialComplex.stanleyReisnerIdeal_def,
    AbstractSimplicialComplex.stanleyReisnerIdeal_bot_fin_three]

/-- Over any `[CommSemiring R]`, the vertex-cover ideal of `⊥ : SimpleGraph (Fin 3)` is `⊤`. -/
theorem coverIdeal_bot_fin_three (R : Type*) [CommSemiring R] :
    (⊥ : SimpleGraph (Fin 3)).coverIdeal R = ⊤ := coverIdeal_bot R

/-- Positive non-vacuity witness on `Fin 3`: there exists a simple graph on `Fin 3` with nonzero
edge ideal over any nontrivial commutative semiring `R`. -/
theorem exists_edgeIdeal_ne_bot_fin_three (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ G : SimpleGraph (Fin 3), G.edgeIdeal R ≠ ⊥ := by
  refine ⟨⊤, ?_⟩
  rw [ne_eq, edgeIdeal_eq_bot_iff]
  intro h
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by simp
  rw [h] at hadj
  exact hadj

/-- Negative non-tautology witness on `Fin 3`: there exists a simple graph on `Fin 3` whose edge
ideal is `⊥`. -/
theorem exists_edgeIdeal_eq_bot_fin_three (R : Type*) [CommSemiring R] :
    ∃ G : SimpleGraph (Fin 3), G.edgeIdeal R = ⊥ := ⟨⊥, edgeIdeal_bot R⟩

end FinThreeWitnesses

end SimpleGraph

end
