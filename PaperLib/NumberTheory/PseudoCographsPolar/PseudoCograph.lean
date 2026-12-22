module

public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import TauCeti.Combinatorics.SimpleGraph.Transitive

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Pseudo-Cographs, Five-Vertex Obstruction, and Vertex-Transitive Rigidity

This module develops the structural and symmetry theory of pseudo-cographs (simple graphs becoming
cographs after deleting at most one vertex) and vertex-transitive simple graphs on arbitrary vertex
types (using `SimpleGraph.IsVertexTransitive` from `TauCeti.Combinatorics.SimpleGraph.Transitive`):

* **Equivalent piercing characterizations and permanence** (`SimpleGraph.IsPseudoCograph`,
  `SimpleGraph.tfae_isPseudoCograph`): equivalence of subsingleton-deletion cograph reduction,
  cograph-or-singleton-deletion reduction, empty-or-singleton-deletion reduction, and single-vertex
  piercing of all induced `P₄`s; decidability on finite vertex types; closure under
  complementation, induced embeddings, induced subgraphs, and isomorphism; and small-order and path
  examples (`≤ 4` vertices, `pathGraph 4`, `pathGraph 5`).
* **Disjoint-sum and complete-join dichotomies** (`SimpleGraph.sum_isPseudoCograph_iff`,
  `SimpleGraph.join_isPseudoCograph_iff`): `G ⊕g H` and `G.join H` are pseudo-cographs if and only
  if one factor is a cograph and the other is a pseudo-cograph, with no nonemptiness hypotheses.
* **Unique five-vertex obstruction** (`SimpleGraph.not_cycleGraph_five_isPseudoCograph`,
  `SimpleGraph.not_isPseudoCograph_iff_nonempty_iso_cycleGraph_five`): on a five-vertex type, a
  simple graph fails to be a pseudo-cograph if and only if it is isomorphic to `cycleGraph 5`.
* **Vertex-transitive rigidity** (`SimpleGraph.IsVertexTransitive.isPseudoCograph_iff_isCograph`,
  `SimpleGraph.mulCayley_isPseudoCograph_iff_isCograph`,
  `SimpleGraph.addCayley_isPseudoCograph_iff_isCograph`,
  `SimpleGraph.circulantGraph_isPseudoCograph_iff_isCograph`): every vertex-transitive
  pseudo-cograph on an arbitrary (possibly infinite) vertex type is already a cograph, specializing
  to multiplicative/additive Cayley graphs and circulant graphs.

## Main declarations

* `SimpleGraph.IsPseudoCograph`, `SimpleGraph.isPseudoCograph_def`,
  `SimpleGraph.isPseudoCograph_iff`: pseudo-cographs via deletion of a subsingleton vertex set.
* `SimpleGraph.isPseudoCograph_iff_isCograph_or_exists`,
  `SimpleGraph.isPseudoCograph_iff_isEmpty_or_exists`,
  `SimpleGraph.isPseudoCograph_iff_isCograph_or_exists_piercing`,
  `SimpleGraph.tfae_isPseudoCograph`, `SimpleGraph.instDecidableIsPseudoCograph`: equivalent
  characterizations and finite decidability.
* `SimpleGraph.IsCograph.isPseudoCograph`, `SimpleGraph.IsPseudoCograph.of_induce_compl_singleton`,
  `SimpleGraph.isPseudoCograph_bot`, `SimpleGraph.isPseudoCograph_top`,
  `SimpleGraph.isPseudoCograph_compl`, `SimpleGraph.IsPseudoCograph.comap`,
  `SimpleGraph.IsPseudoCograph.induce`, `SimpleGraph.Iso.isPseudoCograph_iff`,
  `SimpleGraph.isPseudoCograph_of_subsingleton`, `SimpleGraph.isPseudoCograph_of_card_le_four`,
  `SimpleGraph.pathGraph_four_isPseudoCograph`, `SimpleGraph.pathGraph_five_isPseudoCograph`,
  `SimpleGraph.exists_isPseudoCograph_not_isCograph_fin_four`: constructors, hereditary permanence,
  and small-order witnesses.
* `SimpleGraph.sum_isPseudoCograph_iff`, `SimpleGraph.join_isPseudoCograph_iff`,
  `SimpleGraph.not_pathGraph_four_sum_isPseudoCograph`,
  `SimpleGraph.not_pathGraph_four_join_isPseudoCograph`: disjoint-sum and complete-join dichotomies.
* `SimpleGraph.not_cycleGraph_five_isPseudoCograph`,
  `SimpleGraph.not_isPseudoCograph_iff_nonempty_iso_cycleGraph_five`,
  `SimpleGraph.exists_isPseudoCograph_fin_five`, `SimpleGraph.exists_not_isPseudoCograph_fin_five`:
  unique five-vertex obstruction `cycleGraph 5` and five-vertex witnesses.
* `SimpleGraph.IsVertexTransitive.isPseudoCograph_iff_isCograph`,
  `SimpleGraph.mulCayley_isVertexTransitive`, `SimpleGraph.addCayley_isVertexTransitive`,
  `SimpleGraph.mulCayley_isPseudoCograph_iff_isCograph`,
  `SimpleGraph.addCayley_isPseudoCograph_iff_isCograph`,
  `SimpleGraph.circulantGraph_isVertexTransitive`,
  `SimpleGraph.circulantGraph_isPseudoCograph_iff_isCograph`,
  `SimpleGraph.not_pathGraph_four_isVertexTransitive`,
  `SimpleGraph.exists_isVertexTransitive_fin_four`,
  `SimpleGraph.exists_not_isVertexTransitive_fin_four`: vertex-transitive rigidity, Cayley and
  circulant specializations, and nontrivial witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition of Pseudo-Cographs -/

section Defs

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` on `V` is a *pseudo-cograph* if there exists a subsingleton subset
`s : Set V` (`|s| ≤ 1`) whose complement induces a cograph `G.induce sᶜ`. -/
def IsPseudoCograph (G : SimpleGraph V) : Prop :=
  ∃ s : Set V, s.Subsingleton ∧ (G.induce sᶜ).IsCograph

/-- Definitional equality for `SimpleGraph.IsPseudoCograph`. -/
theorem isPseudoCograph_def (G : SimpleGraph V) :
    G.IsPseudoCograph = ∃ s : Set V, s.Subsingleton ∧ (G.induce sᶜ).IsCograph := rfl

/-- Logical characterization of `SimpleGraph.IsPseudoCograph`. -/
@[grind =]
theorem isPseudoCograph_iff :
    G.IsPseudoCograph ↔ ∃ s : Set V, s.Subsingleton ∧ (G.induce sᶜ).IsCograph := Iff.rfl

end Defs

/-! ### 2. Equivalent Characterizations, Permanence, and Small Orders -/

section Characterizations

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma induce_empty_compl_isCograph_iff :
    (G.induce (∅ : Set V)ᶜ).IsCograph ↔ G.IsCograph := by
  rw [Set.compl_empty]
  exact G.induceUnivIso.isCograph_iff

/-- Every cograph is a pseudo-cograph (deleting the empty vertex set). -/
theorem IsCograph.isPseudoCograph (hG : G.IsCograph) : G.IsPseudoCograph :=
  ⟨∅, Set.subsingleton_empty, induce_empty_compl_isCograph_iff.mpr hG⟩

/-- If deleting a single vertex `v` from `G` yields a cograph, then `G` is a pseudo-cograph. -/
theorem IsPseudoCograph.of_induce_compl_singleton {v : V} (hv : (G.induce {v}ᶜ).IsCograph) :
    G.IsPseudoCograph :=
  ⟨{v}, Set.subsingleton_singleton, hv⟩

/-- `G` is a pseudo-cograph iff `G` is a cograph or `G.induce {v}ᶜ` is a cograph for some `v : V`.
-/
theorem isPseudoCograph_iff_isCograph_or_exists :
    G.IsPseudoCograph ↔ G.IsCograph ∨ ∃ v : V, (G.induce {v}ᶜ).IsCograph := by
  constructor
  · rintro ⟨s, hs, hc⟩
    rcases Set.subsingleton_iff_eq_empty_or_singleton.mp hs with rfl | ⟨v, rfl⟩
    · exact Or.inl (induce_empty_compl_isCograph_iff.mp hc)
    · exact Or.inr ⟨v, hc⟩
  · rintro (hG | ⟨v, hv⟩)
    · exact hG.isPseudoCograph
    · exact .of_induce_compl_singleton hv

/-- `G` is a pseudo-cograph iff `V` is empty or `G.induce {v}ᶜ` is a cograph for some `v : V`. -/
theorem isPseudoCograph_iff_isEmpty_or_exists :
    G.IsPseudoCograph ↔ IsEmpty V ∨ ∃ v : V, (G.induce {v}ᶜ).IsCograph := by
  rw [isPseudoCograph_iff_isCograph_or_exists]
  constructor
  · rintro (hG | hex)
    · by_cases hem : IsEmpty V
      · exact Or.inl hem
      · obtain ⟨v⟩ := not_isEmpty_iff.mp hem
        exact Or.inr ⟨v, hG.induce {v}ᶜ⟩
    · exact Or.inr hex
  · rintro (hem | hex)
    · exact Or.inl isCograph_of_subsingleton
    · exact Or.inr hex

private lemma induce_compl_singleton_isCograph_iff (v : V) :
    (G.induce {v}ᶜ).IsCograph ↔
      ∀ ⦃a b c d : V⦄, G.IsInducedP4 a b c d → v = a ∨ v = b ∨ v = c ∨ v = d := by
  constructor
  · intro hc a b c d hp
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hva, hvb, hvc, hvd⟩
    let a' : ({v}ᶜ : Set V) := ⟨a, fun h ↦ hva (Set.mem_singleton_iff.mp h).symm⟩
    let b' : ({v}ᶜ : Set V) := ⟨b, fun h ↦ hvb (Set.mem_singleton_iff.mp h).symm⟩
    let c' : ({v}ᶜ : Set V) := ⟨c, fun h ↦ hvc (Set.mem_singleton_iff.mp h).symm⟩
    let d' : ({v}ᶜ : Set V) := ⟨d, fun h ↦ hvd (Set.mem_singleton_iff.mp h).symm⟩
    have hp' : (G.induce {v}ᶜ).IsInducedP4 a' b' c' d' := by
      simpa only [isInducedP4_iff, induce_adj] using hp
    exact isCograph_iff_forall_not_isInducedP4.mp hc hp'
  · intro hpierce
    rw [isCograph_iff_forall_not_isInducedP4]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hp'
    have hp : G.IsInducedP4 a b c d := hp'.map (Embedding.induce {v}ᶜ)
    rcases hpierce hp with h | h | h | h
    · exact ha (h ▸ Set.mem_singleton v)
    · exact hb (h ▸ Set.mem_singleton v)
    · exact hc (h ▸ Set.mem_singleton v)
    · exact hd (h ▸ Set.mem_singleton v)

/-- Piercing characterization of pseudo-cographs: `G` is a pseudo-cograph iff `G` is a cograph or
there exists a single vertex meeting every induced `P₄` of `G`. -/
theorem isPseudoCograph_iff_isCograph_or_exists_piercing :
    G.IsPseudoCograph ↔
      G.IsCograph ∨
        ∃ v : V, ∀ ⦃a b c d : V⦄, G.IsInducedP4 a b c d → v = a ∨ v = b ∨ v = c ∨ v = d := by
  rw [isPseudoCograph_iff_isCograph_or_exists]
  exact or_congr_right (exists_congr induce_compl_singleton_isCograph_iff)

/-- Equivalence of the four defining and piercing characterizations of pseudo-cographs. -/
theorem tfae_isPseudoCograph (G : SimpleGraph V) :
    List.TFAE
      [G.IsPseudoCograph,
       G.IsCograph ∨ ∃ v : V, (G.induce {v}ᶜ).IsCograph,
       IsEmpty V ∨ ∃ v : V, (G.induce {v}ᶜ).IsCograph,
       G.IsCograph ∨
         ∃ v : V, ∀ ⦃a b c d : V⦄, G.IsInducedP4 a b c d → v = a ∨ v = b ∨ v = c ∨ v = d] := by
  tfae_have 1 ↔ 2 := isPseudoCograph_iff_isCograph_or_exists
  tfae_have 1 ↔ 3 := isPseudoCograph_iff_isEmpty_or_exists
  tfae_have 1 ↔ 4 := isPseudoCograph_iff_isCograph_or_exists_piercing
  tfae_finish

/-- Decidability of `IsPseudoCograph` on a finite vertex type with decidable equality and decidable
adjacency. -/
instance instDecidableIsPseudoCograph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Decidable G.IsPseudoCograph :=
  decidable_of_iff
    (G.IsCograph ∨
      ∃ v : V, ∀ a b c d : V, G.IsInducedP4 a b c d → v = a ∨ v = b ∨ v = c ∨ v = d)
    isPseudoCograph_iff_isCograph_or_exists_piercing.symm

/-- The edgeless graph `⊥` on any vertex type is a pseudo-cograph. -/
@[simp]
theorem isPseudoCograph_bot : (⊥ : SimpleGraph V).IsPseudoCograph :=
  isCograph_bot.isPseudoCograph

/-- The complete graph `⊤` on any vertex type is a pseudo-cograph. -/
@[simp]
theorem isPseudoCograph_top : (⊤ : SimpleGraph V).IsPseudoCograph :=
  isCograph_top.isPseudoCograph

/-- Complementation preserves the pseudo-cograph property: `Gᶜ` is a pseudo-cograph iff `G` is a
pseudo-cograph. -/
@[simp]
theorem isPseudoCograph_compl : Gᶜ.IsPseudoCograph ↔ G.IsPseudoCograph := by
  refine ⟨fun ⟨s, hs, hc⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, hc⟩ ↦ ⟨s, hs, ?_⟩⟩
  · rwa [induce_compl, isCograph_compl] at hc
  · rwa [induce_compl, isCograph_compl]

/-- Being a pseudo-cograph is hereditary along graph embeddings. -/
theorem IsPseudoCograph.comap (f : H ↪g G) (hG : G.IsPseudoCograph) : H.IsPseudoCograph := by
  rcases hG with ⟨s, hs, hc⟩
  refine ⟨f ⁻¹' s, hs.preimage f.injective, ?_⟩
  let e : H.induce (f ⁻¹' s)ᶜ ↪g G.induce sᶜ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨f x, hx⟩
      inj' := fun ⟨x, _⟩ ⟨y, _⟩ hxy ↦ Subtype.ext (f.injective (congrArg Subtype.val hxy))
      map_rel_iff' := fun {u v} ↦ f.map_rel_iff }
  exact e.isCograph hc

/-- Every induced subgraph of a pseudo-cograph is a pseudo-cograph. -/
theorem IsPseudoCograph.induce (hG : G.IsPseudoCograph) (s : Set V) :
    (G.induce s).IsPseudoCograph :=
  hG.comap (Embedding.induce s)

/-- Graph isomorphisms preserve the pseudo-cograph property. -/
theorem Iso.isPseudoCograph_iff (e : G ≃g H) : G.IsPseudoCograph ↔ H.IsPseudoCograph :=
  ⟨fun hG ↦ hG.comap e.symm.toEmbedding, fun hH ↦ hH.comap e.toEmbedding⟩

/-- Every simple graph on at most one vertex is a pseudo-cograph. -/
theorem isPseudoCograph_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.IsPseudoCograph :=
  isCograph_of_subsingleton.isPseudoCograph

/-- Every simple graph on a finite vertex type of cardinality at most `4` is a pseudo-cograph. -/
theorem isPseudoCograph_of_card_le_four [Fintype V] (h : Fintype.card V ≤ 4) (G : SimpleGraph V) :
    G.IsPseudoCograph := by
  classical
  rw [isPseudoCograph_iff_isEmpty_or_exists]
  by_cases hem : IsEmpty V
  · exact Or.inl hem
  · obtain ⟨v⟩ := not_isEmpty_iff.mp hem
    refine Or.inr ⟨v, isCograph_of_ncard_le_three ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V) _]
    omega

/-- The four-vertex path `pathGraph 4` is a pseudo-cograph. -/
theorem pathGraph_four_isPseudoCograph : (pathGraph 4).IsPseudoCograph :=
  isPseudoCograph_of_card_le_four (by simp) (pathGraph 4)

/-- The five-vertex path `pathGraph 5` is a pseudo-cograph (deleting its central vertex `2` leaves
`K₂ ⊕g K₂`). -/
theorem pathGraph_five_isPseudoCograph : (pathGraph 5).IsPseudoCograph := by decide

/-- Strictness witness on `Fin 4`: `pathGraph 4` is a pseudo-cograph that is not a cograph. -/
theorem exists_isPseudoCograph_not_isCograph_fin_four :
    ∃ G : SimpleGraph (Fin 4), G.IsPseudoCograph ∧ ¬ G.IsCograph :=
  ⟨pathGraph 4, pathGraph_four_isPseudoCograph, not_isCograph_pathGraph_four⟩

end Characterizations

/-! ### 3. Disjoint-Sum and Complete-Join Dichotomies -/

section SumJoin

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def induceSumComplIso (G : SimpleGraph V) (H : SimpleGraph W) (s : Set (V ⊕ W)) :
    G.induce (Sum.inl ⁻¹' s)ᶜ ⊕g H.induce (Sum.inr ⁻¹' s)ᶜ ≃g (G ⊕g H).induce sᶜ where
  toEquiv :=
    { toFun := fun
        | .inl ⟨u, hu⟩ => ⟨.inl u, hu⟩
        | .inr ⟨w, hw⟩ => ⟨.inr w, hw⟩
      invFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | .inl u, hu => .inl ⟨u, hu⟩
        | .inr w, hw => .inr ⟨w, hw⟩
      left_inv := by rintro (⟨u, _⟩ | ⟨w, _⟩) <;> rfl
      right_inv := by rintro ⟨u | w, _⟩ <;> rfl }
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp

/-- Disjoint-sum dichotomy for pseudo-cographs (with no nonemptiness assumptions on `V` or `W`):
`G ⊕g H` is a pseudo-cograph iff one summand is a cograph and the other is a pseudo-cograph. -/
theorem sum_isPseudoCograph_iff :
    (G ⊕g H).IsPseudoCograph ↔
      (G.IsCograph ∧ H.IsPseudoCograph) ∨ (G.IsPseudoCograph ∧ H.IsCograph) := by
  constructor
  · rintro ⟨s, hs, hc⟩
    have hsum : (G.induce (Sum.inl ⁻¹' s)ᶜ ⊕g H.induce (Sum.inr ⁻¹' s)ᶜ).IsCograph :=
      (induceSumComplIso G H s).isCograph_iff.mpr hc
    rw [isCograph_sum_iff] at hsum
    rcases Set.subsingleton_iff_eq_empty_or_singleton.mp hs with rfl | ⟨x, rfl⟩
    · left
      have hG : G.IsCograph := by
        simpa only [Set.preimage_empty] using induce_empty_compl_isCograph_iff.mp hsum.1
      exact ⟨hG, ⟨∅, Set.subsingleton_empty, by simpa only [Set.preimage_empty] using hsum.2⟩⟩
    · rcases x with u | w
      · right
        have hempty : Sum.inr ⁻¹' ({Sum.inl u} : Set (V ⊕ W)) = (∅ : Set W) := by ext; simp
        have hH' : (H.induce (∅ : Set W)ᶜ).IsCograph := hempty ▸ hsum.2
        exact ⟨⟨Sum.inl ⁻¹' {Sum.inl u}, Set.subsingleton_singleton.preimage Sum.inl_injective,
          hsum.1⟩, induce_empty_compl_isCograph_iff.mp hH'⟩
      · left
        have hempty : Sum.inl ⁻¹' ({Sum.inr w} : Set (V ⊕ W)) = (∅ : Set V) := by ext; simp
        have hG' : (G.induce (∅ : Set V)ᶜ).IsCograph := hempty ▸ hsum.1
        exact ⟨induce_empty_compl_isCograph_iff.mp hG',
          ⟨Sum.inr ⁻¹' {Sum.inr w}, Set.subsingleton_singleton.preimage Sum.inr_injective, hsum.2⟩⟩
  · rintro (⟨hG, s₂, hs₂, hc₂⟩ | ⟨⟨s₁, hs₁, hc₁⟩, hH⟩)
    · refine ⟨Sum.inr '' s₂, hs₂.image _,
        (induceSumComplIso G H (Sum.inr '' s₂)).isCograph_iff.mp ?_⟩
      rw [isCograph_sum_iff]
      have hpre₁ : Sum.inl ⁻¹' ((Sum.inr : W → V ⊕ W) '' s₂) = ∅ := by ext; simp
      have hpre₂ : Sum.inr ⁻¹' ((Sum.inr : W → V ⊕ W) '' s₂) = s₂ :=
        Set.preimage_image_eq s₂ Sum.inr_injective
      rw [hpre₁, hpre₂]
      exact ⟨induce_empty_compl_isCograph_iff.mpr hG, hc₂⟩
    · refine ⟨Sum.inl '' s₁, hs₁.image _,
        (induceSumComplIso G H (Sum.inl '' s₁)).isCograph_iff.mp ?_⟩
      rw [isCograph_sum_iff]
      have hpre₁ : Sum.inl ⁻¹' ((Sum.inl : V → V ⊕ W) '' s₁) = s₁ :=
        Set.preimage_image_eq s₁ Sum.inl_injective
      have hpre₂ : Sum.inr ⁻¹' ((Sum.inl : V → V ⊕ W) '' s₁) = ∅ := by ext; simp
      rw [hpre₁, hpre₂]
      exact ⟨hc₁, induce_empty_compl_isCograph_iff.mpr hH⟩

/-- Complete-join dichotomy for pseudo-cographs: `G.join H` is a pseudo-cograph iff one factor is a
cograph and the other is a pseudo-cograph. -/
theorem join_isPseudoCograph_iff :
    (G.join H).IsPseudoCograph ↔
      (G.IsCograph ∧ H.IsPseudoCograph) ∨ (G.IsPseudoCograph ∧ H.IsCograph) := by
  rw [← isPseudoCograph_compl, compl_join_eq_sum_compl, sum_isPseudoCograph_iff, isCograph_compl,
    isPseudoCograph_compl, isPseudoCograph_compl, isCograph_compl]

/-- The disjoint sum `pathGraph 4 ⊕g pathGraph 4` is not a pseudo-cograph. -/
theorem not_pathGraph_four_sum_isPseudoCograph :
    ¬ (pathGraph 4 ⊕g pathGraph 4).IsPseudoCograph := by
  rw [sum_isPseudoCograph_iff]
  rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact not_isCograph_pathGraph_four h

/-- The complete join `(pathGraph 4).join (pathGraph 4)` is not a pseudo-cograph. -/
theorem not_pathGraph_four_join_isPseudoCograph :
    ¬ ((pathGraph 4).join (pathGraph 4)).IsPseudoCograph := by
  rw [join_isPseudoCograph_iff]
  rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact not_isCograph_pathGraph_four h

end SumJoin

/-! ### 4. Unique Five-Vertex Obstruction (`cycleGraph 5`) -/

section FiveVertexObstruction

variable {V : Type*} {G : SimpleGraph V}

/-- The five-cycle `cycleGraph 5` is not a pseudo-cograph: deleting any vertex leaves an induced
`P₄`. -/
theorem not_cycleGraph_five_isPseudoCograph : ¬ (cycleGraph 5).IsPseudoCograph := by decide

private lemma card_edgeFinset_pathGraph_four : (pathGraph 4).edgeFinset.card = 3 := by decide

private lemma no_triangle_pathGraph_four {i j k : Fin 4}
    (h1 : (pathGraph 4).Adj i j) (h2 : (pathGraph 4).Adj j k) (h3 : (pathGraph 4).Adj i k) :
    False := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [pathGraph_adj]

private lemma iso_pathGraph_four_of_not_isCograph {U : Type*} [Fintype U] (hu : Fintype.card U = 4)
    {K : SimpleGraph U} (hK : ¬ K.IsCograph) : Nonempty (pathGraph 4 ≃g K) := by
  rw [not_isCograph_iff_exists_isInducedP4] at hK
  obtain ⟨a, b, c, d, hp⟩ := hK
  let e := hp.pathGraphFourEmbedding
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by simp [hu]⟩
  exact ⟨{ toEquiv := Equiv.ofBijective e hbij
           map_rel_iff' := e.map_rel_iff }⟩

private lemma two_regular_and_triangle_free_of_all_not_cograph [Fintype V]
    [DecidableRel G.Adj] (hcard : Fintype.card V = 5)
    (hall : ∀ v : V, ¬ (G.induce {v}ᶜ).IsCograph) :
    (∀ v : V, G.degree v = 2) ∧ ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj y z → ¬ G.Adj x z := by
  classical
  have hind_card : ∀ v : V, Fintype.card ({v}ᶜ : Set V) = 4 := fun v ↦ by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V) _, hcard]
  have hedge_v : ∀ v : V, (G.deleteIncidenceSet v).edgeFinset.card = 3 := fun v ↦ by
    obtain ⟨e⟩ := iso_pathGraph_four_of_not_isCograph (hind_card v) (hall v)
    rw [← G.card_edgeFinset_induce_compl_singleton v, ← e.card_edgeFinset_eq,
      card_edgeFinset_pathGraph_four]
  have hdeg_le : ∀ v : V, G.degree v ≤ G.edgeFinset.card := fun v ↦ G.degree_le_card_edgeFinset v
  have hsub : ∀ v : V, G.edgeFinset.card - G.degree v = 3 := fun v ↦ by
    rw [← G.card_edgeFinset_deleteIncidenceSet v, hedge_v v]
  have hsum_deg := G.sum_degrees_eq_twice_card_edges
  have hsum_sub : ∑ v : V, (G.edgeFinset.card - G.degree v) = 15 := by simp [hsub, hcard]
  have hsum_add :
      ∑ v : V, (G.edgeFinset.card - G.degree v + G.degree v) = 5 * G.edgeFinset.card := by
    have hcancel : ∀ v : V, G.edgeFinset.card - G.degree v + G.degree v = G.edgeFinset.card :=
      fun v ↦ Nat.sub_add_cancel (hdeg_le v)
    simp [hcancel, hcard]
  rw [Finset.sum_add_distrib, hsum_sub, hsum_deg] at hsum_add
  refine ⟨fun v ↦ ?_, fun x y z hxy hyz hxz ↦ ?_⟩
  · have hv1 := hsub v
    have hv2 := hdeg_le v
    omega
  · have hsub3 : ({x, y, z} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hex : (Finset.univ \ {x, y, z} : Finset V).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hcard]
      omega
    obtain ⟨v, hv⟩ := hex
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hv
    obtain ⟨e⟩ := iso_pathGraph_four_of_not_isCograph (hind_card v) (hall v)
    let x' : ({v}ᶜ : Set V) := ⟨x, fun h ↦ hv.1 (Set.mem_singleton_iff.mp h).symm⟩
    let y' : ({v}ᶜ : Set V) := ⟨y, fun h ↦ hv.2.1 (Set.mem_singleton_iff.mp h).symm⟩
    let z' : ({v}ᶜ : Set V) := ⟨z, fun h ↦ hv.2.2 (Set.mem_singleton_iff.mp h).symm⟩
    have hx'y' : (G.induce {v}ᶜ).Adj x' y' := hxy
    have hy'z' : (G.induce {v}ᶜ).Adj y' z' := hyz
    have hx'z' : (G.induce {v}ᶜ).Adj x' z' := hxz
    exact no_triangle_pathGraph_four (e.symm.map_adj_iff.mpr hx'y')
      (e.symm.map_adj_iff.mpr hy'z') (e.symm.map_adj_iff.mpr hx'z')

private lemma cycleGraph_five_iso_of_pentagon [Fintype V] (hcard : Fintype.card V = 5)
    {v0 v1 v2 v3 v4 : V}
    (h0_1 : v0 ≠ v1) (h0_2 : v0 ≠ v2) (h0_3 : v0 ≠ v3) (h0_4 : v0 ≠ v4)
    (h1_2 : v1 ≠ v2) (h1_3 : v1 ≠ v3) (h1_4 : v1 ≠ v4)
    (h2_3 : v2 ≠ v3) (h2_4 : v2 ≠ v4) (h3_4 : v3 ≠ v4)
    (ha01 : G.Adj v0 v1) (ha12 : G.Adj v1 v2) (ha23 : G.Adj v2 v3)
    (ha34 : G.Adj v3 v4) (ha04 : G.Adj v0 v4)
    (hn02 : ¬ G.Adj v0 v2) (hn03 : ¬ G.Adj v0 v3)
    (hn13 : ¬ G.Adj v1 v3) (hn14 : ¬ G.Adj v1 v4) (hn24 : ¬ G.Adj v2 v4) :
    Nonempty (G ≃g cycleGraph 5) := by
  let f : Fin 5 → V
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | 3 => v3
    | 4 => v4
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first | rfl | exact (h0_1 hij).elim | exact (h0_1 hij.symm).elim |
        exact (h0_2 hij).elim | exact (h0_2 hij.symm).elim |
        exact (h0_3 hij).elim | exact (h0_3 hij.symm).elim |
        exact (h0_4 hij).elim | exact (h0_4 hij.symm).elim |
        exact (h1_2 hij).elim | exact (h1_2 hij.symm).elim |
        exact (h1_3 hij).elim | exact (h1_3 hij.symm).elim |
        exact (h1_4 hij).elim | exact (h1_4 hij.symm).elim |
        exact (h2_3 hij).elim | exact (h2_3 hij.symm).elim |
        exact (h2_4 hij).elim | exact (h2_4 hij.symm).elim |
        exact (h3_4 hij).elim | exact (h3_4 hij.symm).elim
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩
  refine ⟨Iso.symm { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j
  fin_cases i <;> fin_cases j <;> dsimp only [f] <;>
    first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true ha01 (by decide)
    | exact iff_of_true ha01.symm (by decide)
    | exact iff_of_true ha12 (by decide)
    | exact iff_of_true ha12.symm (by decide)
    | exact iff_of_true ha23 (by decide)
    | exact iff_of_true ha23.symm (by decide)
    | exact iff_of_true ha34 (by decide)
    | exact iff_of_true ha34.symm (by decide)
    | exact iff_of_true ha04 (by decide)
    | exact iff_of_true ha04.symm (by decide)
    | exact iff_of_false hn02 (by decide)
    | exact iff_of_false (fun h ↦ hn02 h.symm) (by decide)
    | exact iff_of_false hn03 (by decide)
    | exact iff_of_false (fun h ↦ hn03 h.symm) (by decide)
    | exact iff_of_false hn13 (by decide)
    | exact iff_of_false (fun h ↦ hn13 h.symm) (by decide)
    | exact iff_of_false hn14 (by decide)
    | exact iff_of_false (fun h ↦ hn14 h.symm) (by decide)
    | exact iff_of_false hn24 (by decide)
    | exact iff_of_false (fun h ↦ hn24 h.symm) (by decide)

private lemma iso_cycleGraph_five_of_two_regular_triangle_free [Fintype V]
    [DecidableRel G.Adj] (hcard : Fintype.card V = 5)
    (hdeg : ∀ v : V, G.degree v = 2)
    (htri : ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj y z → ¬ G.Adj x z) :
    Nonempty (G ≃g cycleGraph 5) := by
  classical
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v1, v4, h14, hv0_nb⟩ := Finset.card_eq_two.mp
    ((G.card_neighborFinset_eq_degree v0).trans (hdeg v0))
  have h01 : G.Adj v0 v1 := (G.mem_neighborFinset v0 v1).mp (by simp [hv0_nb])
  have h04 : G.Adj v0 v4 := (G.mem_neighborFinset v0 v4).mp (by simp [hv0_nb])
  have hn14 : ¬ G.Adj v1 v4 := htri h01.symm h04
  obtain ⟨a, b, hab, hv1_nb⟩ := Finset.card_eq_two.mp
    ((G.card_neighborFinset_eq_degree v1).trans (hdeg v1))
  have hv0_in_v1 : v0 ∈ G.neighborFinset v1 := (G.mem_neighborFinset v1 v0).mpr h01.symm
  have ⟨v2, hv2_ne_v0, hv1_eq⟩ : ∃ v2, v2 ≠ v0 ∧ G.neighborFinset v1 = {v0, v2} := by
    rw [hv1_nb, Finset.mem_insert, Finset.mem_singleton] at hv0_in_v1
    rcases hv0_in_v1 with rfl | rfl
    · exact ⟨b, hab.symm, hv1_nb⟩
    · exact ⟨a, hab, by rw [hv1_nb, Finset.pair_comm]⟩
  have h12 : G.Adj v1 v2 := (G.mem_neighborFinset v1 v2).mp (by simp [hv1_eq])
  have hv2_ne_v1 : v2 ≠ v1 := h12.ne.symm
  have hv2_ne_v4 : v2 ≠ v4 := fun h ↦ hn14 (h ▸ h12)
  have h0_ne_1 : v0 ≠ v1 := h01.ne
  have h0_ne_4 : v0 ≠ v4 := h04.ne
  have hcard4 : ({v0, v1, v2, v4} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hv2_ne_v4]
    · simp [h14, hv2_ne_v1.symm]
    · simp [h0_ne_1, hv2_ne_v0.symm, h0_ne_4]
  have hsdiff : (Finset.univ \ {v0, v1, v2, v4} : Finset V).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hcard4]
  obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hv3_mem : v3 ∈ (Finset.univ \ {v0, v1, v2, v4} : Finset V) := by simp [hv3_eq]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hv3_mem
  rcases hv3_mem with ⟨h3_ne_0, h3_ne_1, h3_ne_2, h3_ne_4⟩
  have huniv : (Finset.univ : Finset V) = {v0, v1, v2, v3, v4} := by
    ext x
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hx : x ∈ ({v0, v1, v2, v4} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
    · have hx' : x ∈ (Finset.univ \ {v0, v1, v2, v4} : Finset V) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hv3_eq, Finset.mem_singleton] at hx'; tauto
  have hn02 : ¬ G.Adj v0 v2 := fun h ↦ by
    have hm : v2 ∈ ({v1, v4} : Finset V) := hv0_nb ▸ (G.mem_neighborFinset v0 v2).mpr h
    simp [hv2_ne_v1, hv2_ne_v4] at hm
  have hn03 : ¬ G.Adj v0 v3 := fun h ↦ by
    have hm : v3 ∈ ({v1, v4} : Finset V) := hv0_nb ▸ (G.mem_neighborFinset v0 v3).mpr h
    simp [h3_ne_1, h3_ne_4] at hm
  have hn13 : ¬ G.Adj v1 v3 := fun h ↦ by
    have hm : v3 ∈ ({v0, v2} : Finset V) := hv1_eq ▸ (G.mem_neighborFinset v1 v3).mpr h
    simp [h3_ne_0, h3_ne_2] at hm
  have hsub_v3 : G.neighborFinset v3 ⊆ {v2, v4} := by
    intro x hx
    have hadj : G.Adj v3 x := (G.mem_neighborFinset v3 x).mp hx
    have hmem : x ∈ ({v0, v1, v2, v3, v4} : Finset V) := huniv ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact (hn03 hadj.symm).elim
    · exact (hn13 hadj.symm).elim
    · left; rfl
    · exact (G.loopless.irrefl x hadj).elim
    · right; rfl
  have hv3_nb : G.neighborFinset v3 = {v2, v4} :=
    Finset.eq_of_subset_of_card_le hsub_v3
      (by rw [G.card_neighborFinset_eq_degree, hdeg v3, Finset.card_pair hv2_ne_v4])
  have h23 : G.Adj v2 v3 := ((G.mem_neighborFinset v3 v2).mp (by simp [hv3_nb])).symm
  have h34 : G.Adj v3 v4 := (G.mem_neighborFinset v3 v4).mp (by simp [hv3_nb])
  have hn24 : ¬ G.Adj v2 v4 := htri h23 h34
  exact cycleGraph_five_iso_of_pentagon hcard h0_ne_1 hv2_ne_v0.symm (Ne.symm h3_ne_0) h0_ne_4
    hv2_ne_v1.symm (Ne.symm h3_ne_1) h14 (Ne.symm h3_ne_2) hv2_ne_v4 h3_ne_4
    h01 h12 h23 h34 h04 hn02 hn03 hn13 hn14 hn24

/-- **Unique five-vertex obstruction to pseudo-cographs**: a simple graph `G` on a five-vertex type
fails to be a pseudo-cograph if and only if `G` is isomorphic to `cycleGraph 5`. -/
theorem not_isPseudoCograph_iff_nonempty_iso_cycleGraph_five [Fintype V]
    (hcard : Fintype.card V = 5) :
    ¬ G.IsPseudoCograph ↔ Nonempty (G ≃g cycleGraph 5) := by
  classical
  refine ⟨fun hnot ↦ ?_,
    fun ⟨e⟩ hG ↦ not_cycleGraph_five_isPseudoCograph (e.isPseudoCograph_iff.mp hG)⟩
  rw [isPseudoCograph_iff_isEmpty_or_exists] at hnot
  push Not at hnot
  obtain ⟨hdeg, htri⟩ := two_regular_and_triangle_free_of_all_not_cograph hcard hnot.2
  exact iso_cycleGraph_five_of_two_regular_triangle_free hcard hdeg htri

/-- Nontrivial positive witness on `Fin 5`: `pathGraph 5` has edges and non-edges and is a
pseudo-cograph. -/
theorem exists_isPseudoCograph_fin_five :
    ∃ G : SimpleGraph (Fin 5), G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsPseudoCograph := by
  refine ⟨pathGraph 5, ?_, ?_, pathGraph_five_isPseudoCograph⟩
  · intro h
    have hadj : (pathGraph 5).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  · intro h
    have hnadj : ¬ (pathGraph 5).Adj 0 2 := by decide
    rw [h] at hnadj; exact hnadj (by decide)

/-- Nontrivial negative witness on `Fin 5`: `cycleGraph 5` is not a pseudo-cograph. -/
theorem exists_not_isPseudoCograph_fin_five :
    ∃ G : SimpleGraph (Fin 5), ¬ G.IsPseudoCograph :=
  ⟨cycleGraph 5, not_cycleGraph_five_isPseudoCograph⟩

end FiveVertexObstruction

/-! ### 5. Vertex-Transitive Rigidity and Cayley/Circulant Graphs -/

section VertexTransitive

variable {V : Type*} {G : SimpleGraph V}

/-- **Vertex-transitive rigidity of pseudo-cographs**: on an arbitrary (not necessarily finite)
vertex type, a vertex-transitive simple graph is a pseudo-cograph if and only if it is a cograph. -/
theorem IsVertexTransitive.isPseudoCograph_iff_isCograph (hvt : G.IsVertexTransitive) :
    G.IsPseudoCograph ↔ G.IsCograph := by
  refine ⟨fun hG ↦ ?_, IsCograph.isPseudoCograph⟩
  rw [isPseudoCograph_iff_isCograph_or_exists_piercing] at hG
  rcases hG with hcog | ⟨v₀, hv₀⟩
  · exact hcog
  · by_contra hnot
    rw [not_isCograph_iff_exists_isInducedP4] at hnot
    obtain ⟨a₀, b₀, c₀, d₀, hp₀⟩ := hnot
    rw [isVertexTransitive_iff] at hvt
    have hcov : ∀ w : V, w = a₀ ∨ w = b₀ ∨ w = c₀ ∨ w = d₀ := fun w ↦ by
      obtain ⟨φ, hφ⟩ := hvt v₀ w
      have hp_inv : G.IsInducedP4 (φ.symm a₀) (φ.symm b₀) (φ.symm c₀) (φ.symm d₀) :=
        hp₀.map φ.symm.toEmbedding
      rcases hv₀ hp_inv with h | h | h | h
      · left; rw [← hφ, h, φ.apply_symm_apply]
      · right; left; rw [← hφ, h, φ.apply_symm_apply]
      · right; right; left; rw [← hφ, h, φ.apply_symm_apply]
      · right; right; right; rw [← hφ, h, φ.apply_symm_apply]
    obtain ⟨ψ, hψ⟩ := hvt b₀ a₀
    have hba : G.Adj b₀ a₀ := hp₀.1.symm
    have hbc : G.Adj b₀ c₀ := hp₀.2.1
    have hac_ne : a₀ ≠ c₀ := hp₀.ne_13
    have hadj_a : ∀ x : V, G.Adj a₀ x → x = b₀ := fun x hx ↦ by
      rcases hcov x with rfl | rfl | rfl | rfl
      · exact (G.loopless.irrefl x hx).elim
      · rfl
      · exact (hp₀.2.2.2.1 hx).elim
      · exact (hp₀.2.2.2.2.2 hx).elim
    have hadj_ψa : G.Adj (ψ b₀) (ψ a₀) := ψ.map_adj_iff.mpr hba
    have hadj_ψc : G.Adj (ψ b₀) (ψ c₀) := ψ.map_adj_iff.mpr hbc
    rw [hψ] at hadj_ψa hadj_ψc
    have hψa : ψ a₀ = b₀ := hadj_a (ψ a₀) hadj_ψa
    have hψc : ψ c₀ = b₀ := hadj_a (ψ c₀) hadj_ψc
    exact hac_ne (ψ.injective (hψa.trans hψc.symm))

/-- Every multiplicative Cayley graph `mulCayley s` over a group `M` is vertex-transitive via left
translations. -/
@[to_additive /-- Every additive Cayley graph `addCayley s` over an additive group `M` is
vertex-transitive via left translations. -/]
theorem mulCayley_isVertexTransitive {M : Type*} [Group M] (s : Set M) :
    (mulCayley s).IsVertexTransitive :=
  isVertexTransitive_iff.mpr fun u v ↦
    ⟨{ toEquiv := Equiv.mulLeft (v * u⁻¹)
       map_rel_iff' := by simp },
     by simp⟩

/-- A multiplicative Cayley graph `mulCayley s` over a group `M` is a pseudo-cograph if and only if
it is a cograph. -/
@[to_additive /-- An additive Cayley graph `addCayley s` over an additive group `M` is a
pseudo-cograph if and only if it is a cograph. -/]
theorem mulCayley_isPseudoCograph_iff_isCograph {M : Type*} [Group M] (s : Set M) :
    (mulCayley s).IsPseudoCograph ↔ (mulCayley s).IsCograph :=
  (mulCayley_isVertexTransitive s).isPseudoCograph_iff_isCograph

/-- Every circulant graph `circulantGraph s` over an additive group `A` is vertex-transitive via
right translations. -/
theorem circulantGraph_isVertexTransitive {A : Type*} [AddGroup A] (s : Set A) :
    (circulantGraph s).IsVertexTransitive :=
  isVertexTransitive_iff.mpr fun u v ↦
    ⟨{ toEquiv := Equiv.addRight (-u + v)
       map_rel_iff' := circulantGraph_adj_translate },
     add_neg_cancel_left u v⟩

/-- A circulant graph `circulantGraph s` over an additive group `A` is a pseudo-cograph if and only
if it is a cograph. -/
theorem circulantGraph_isPseudoCograph_iff_isCograph {A : Type*} [AddGroup A] (s : Set A) :
    (circulantGraph s).IsPseudoCograph ↔ (circulantGraph s).IsCograph :=
  (circulantGraph_isVertexTransitive s).isPseudoCograph_iff_isCograph

/-- The four-vertex path `pathGraph 4` is not vertex-transitive. -/
theorem not_pathGraph_four_isVertexTransitive : ¬ (pathGraph 4).IsVertexTransitive := fun hvt ↦
  not_isCograph_pathGraph_four (hvt.isPseudoCograph_iff_isCograph.mp pathGraph_four_isPseudoCograph)

/-- Nontrivial positive witness on `Fin 4` for `IsVertexTransitive`: `cycleGraph 4` has edges and
non-edges and is vertex-transitive. -/
theorem exists_isVertexTransitive_fin_four :
    ∃ G : SimpleGraph (Fin 4), G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsVertexTransitive := by
  refine ⟨cycleGraph 4, ?_, ?_, TauCeti.isVertexTransitive_cycleGraph 4⟩
  · intro h
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  · intro h
    have hnadj : ¬ (cycleGraph 4).Adj 0 2 := by decide
    rw [h] at hnadj; exact hnadj (by decide)

/-- Nontrivial negative witness on `Fin 4` for `IsVertexTransitive`: `pathGraph 4` is not
vertex-transitive. -/
theorem exists_not_isVertexTransitive_fin_four :
    ∃ G : SimpleGraph (Fin 4), ¬ G.IsVertexTransitive :=
  ⟨pathGraph 4, not_pathGraph_four_isVertexTransitive⟩

end VertexTransitive

end SimpleGraph
