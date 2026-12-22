module

public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Probability.GraphicalModel.BayesianNetwork

/-!
# Markov Equivalence, Covered-Arc Reversal, and the Verma–Pearl–Chickering Theorem

This module develops the structural and transformational theory of Markov equivalence for acyclic
directed graphs (`Digraph V`), establishing the Verma–Pearl graphical characterization (same
skeleton and same immoralities) and Chickering's transformational theorem (reachability via
covered-arc reversals):

1. **Markov equivalence and covered arcs (`Digraph.MarkovEquiv`, `Digraph.IsCoveredArc`,
   `Digraph.IsCoveredReversalStep`)**:
   equivalence of d-separation relations across all vertex-subset triples, invariance of directed
   global Markov properties and finite Bayesian network factorizability, and local covered-arc
   reversal steps built on `Digraph.reverseArc`.
2. **Verma–Pearl necessity over arbitrary vertex types**:
   in any acyclic digraph (without finiteness assumptions), non-adjacent distinct vertices are
   d-separated by one endpoint's parent set while avoiding every common child, forcing
   Markov-equivalent acyclic digraphs to share identical skeletons, immoralities, and moral graphs.
3. **Covered-arc reversal invariance over arbitrary vertex types**:
   reversing a covered arc preserves acyclicity, coveredness of the reversed arc, immoralities,
   induced moral graphs `(D.induce W).moralGraph` on all subsets `W`, and full d-separation
   (`D.MarkovEquiv (D.reverseArc x y)`) via simplicial vertex elimination on ancestral closures.
4. **Chickering's covered-arc existence lemma and the Verma–Pearl–Chickering equivalences**:
   for finite acyclic digraphs sharing skeleton and immoralities, extremal topological selection
   produces a covered disagreed arc, yielding finite-step covered-arc connectivity and the three-way
   equivalence between Markov equivalence, shared skeleton and immoralities, and covered-arc
   transformability, accompanied by explicit positive and negative witnesses on `Fin 3`.

## Main declarations

- `Digraph.MarkovEquiv`, `Digraph.equivalence_markovEquiv`,
  `Digraph.MarkovEquiv.isDirectedGlobalMarkov_iff`,
  `Digraph.IsAcyclic.hasBayesianFactorization_iff_of_markovEquiv`
- `Digraph.IsCoveredArc`, `Digraph.IsCoveredReversalStep`
- `Digraph.not_dSeparated_singleton_of_adj_toSimpleGraphInclusive`,
  `Digraph.IsAcyclic.exists_dSeparated_singleton_of_not_adj_toSimpleGraphInclusive`,
  `Digraph.IsAcyclic.toSimpleGraphInclusive_eq_of_markovEquiv`,
  `Digraph.IsAcyclic.isImmorality_iff_of_markovEquiv`,
  `Digraph.IsAcyclic.moralGraph_eq_of_markovEquiv`
- `Digraph.IsAcyclic.isCoveredArc_reverseArc`,
  `Digraph.IsAcyclic.reverseArc_of_isCoveredArc`,
  `Digraph.IsAcyclic.isImmorality_reverseArc_iff`,
  `Digraph.IsAcyclic.moralGraph_induce_reverseArc_eq`,
  `Digraph.IsAcyclic.moralGraph_reverseArc_eq`,
  `Digraph.IsAcyclic.markovEquiv_reverseArc_of_isCoveredArc`,
  `Digraph.IsAcyclic.markovEquiv_of_reflTransGen_isCoveredReversalStep`
- `Digraph.IsAcyclic.exists_isCoveredArc_of_skeleton_eq_of_immorality_iff`,
  `Digraph.IsAcyclic.reflTransGen_isCoveredReversalStep_of_skeleton_eq_of_immorality_iff`,
  `Digraph.IsAcyclic.markovEquiv_iff`,
  `Digraph.IsAcyclic.markovEquiv_iff_reflTransGen_isCoveredReversalStep`,
  `Digraph.IsAcyclic.tfae_markovEquiv`
- `Digraph.chainDigraph`, `Digraph.forkDigraph`, `Digraph.midColliderDigraph`,
  `Digraph.markovEquiv_chainDigraph_forkDigraph_and_not_midColliderDigraph`

## References

* Christine W. Bang, Vanessa Didelez, *Do we become wiser with time? On causal equivalence with
  tiered background knowledge*, arXiv:2306.01638 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Digraph

/-! ### 1. Markov Equivalence, Covered Arcs, and Factorization Invariance -/

section Definitions
variable {V : Type*}

/-- Two digraphs `D₁` and `D₂` on `V` are *Markov equivalent* if they induce identical
d-separation relations across all vertex-subset triples `A, B, C ⊆ V`. -/
def MarkovEquiv (D₁ D₂ : Digraph V) : Prop :=
  ∀ A B C : Set V, D₁.DSeparated A B C ↔ D₂.DSeparated A B C

/-- Definitional equality for `Digraph.MarkovEquiv`. -/
lemma markovEquiv_def (D₁ D₂ : Digraph V) :
    D₁.MarkovEquiv D₂ = ∀ A B C : Set V, D₁.DSeparated A B C ↔ D₂.DSeparated A B C := by
  with_unfolding_all rfl

/-- Pointwise d-separation characterization of `Digraph.MarkovEquiv`. -/
@[simp, grind =] theorem markovEquiv_iff {D₁ D₂ : Digraph V} :
    D₁.MarkovEquiv D₂ ↔ ∀ A B C : Set V, D₁.DSeparated A B C ↔ D₂.DSeparated A B C := by
  rw [markovEquiv_def]

/-- Reflexivity of `Digraph.MarkovEquiv`. -/
@[refl] theorem MarkovEquiv.refl (D : Digraph V) : D.MarkovEquiv D :=
  fun _ _ _ ↦ .rfl

/-- Symmetry of `Digraph.MarkovEquiv`. -/
@[symm] theorem MarkovEquiv.symm {D₁ D₂ : Digraph V} (h : D₁.MarkovEquiv D₂) :
    D₂.MarkovEquiv D₁ :=
  fun A B C ↦ (h A B C).symm

/-- Transitivity of `Digraph.MarkovEquiv`. -/
theorem MarkovEquiv.trans {D₁ D₂ D₃ : Digraph V} (h₁₂ : D₁.MarkovEquiv D₂)
    (h₂₃ : D₂.MarkovEquiv D₃) : D₁.MarkovEquiv D₃ :=
  fun A B C ↦ (h₁₂ A B C).trans (h₂₃ A B C)

/-- Commutativity of `Digraph.MarkovEquiv`. -/
theorem markovEquiv_comm {D₁ D₂ : Digraph V} : D₁.MarkovEquiv D₂ ↔ D₂.MarkovEquiv D₁ :=
  ⟨MarkovEquiv.symm, MarkovEquiv.symm⟩

/-- `Digraph.MarkovEquiv` is an equivalence relation on `Digraph V`. -/
theorem equivalence_markovEquiv : Equivalence (MarkovEquiv (V := V)) :=
  ⟨MarkovEquiv.refl, MarkovEquiv.symm, MarkovEquiv.trans⟩

/-- Markov-equivalent digraphs induce the same directed global Markov condition on any ternary
independence relation `I`. -/
theorem MarkovEquiv.isDirectedGlobalMarkov_iff {D₁ D₂ : Digraph V} (h : D₁.MarkovEquiv D₂)
    {I : Set V → Set V → Set V → Prop} :
    ProbabilityTheory.IsDirectedGlobalMarkov D₁ I ↔
      ProbabilityTheory.IsDirectedGlobalMarkov D₂ I := by
  simp only [ProbabilityTheory.isDirectedGlobalMarkov_iff]
  exact forall_congr' fun A ↦ forall_congr' fun B ↦ forall_congr' fun C ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_left (h A B C)

/-- Over finite acyclic digraphs, Markov equivalence preserves Bayesian network factorizability
of every discrete probability distribution `p`. -/
theorem IsAcyclic.hasBayesianFactorization_iff_of_markovEquiv [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D₁ D₂ : Digraph V} {p : (∀ v, α v) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic)
    (heq : D₁.MarkovEquiv D₂) :
    ProbabilityTheory.HasBayesianFactorization D₁ p ↔
      ProbabilityTheory.HasBayesianFactorization D₂ p := by
  rw [ProbabilityTheory.hasBayesianFactorization_iff_isDirectedGlobalMarkov hp h₁,
    ProbabilityTheory.hasBayesianFactorization_iff_isDirectedGlobalMarkov hp h₂,
    heq.isDirectedGlobalMarkov_iff]

/-- An arc `(x, y)` of `D` is *covered* if `D.Adj x y` and `y` has parent set
`insert x (D.inNeighborSet x)`. -/
def IsCoveredArc (D : Digraph V) (x y : V) : Prop :=
  D.Adj x y ∧ D.inNeighborSet y = insert x (D.inNeighborSet x)

/-- Definitional equality for `Digraph.IsCoveredArc`. -/
lemma isCoveredArc_def (D : Digraph V) (x y : V) :
    D.IsCoveredArc x y = (D.Adj x y ∧ D.inNeighborSet y = insert x (D.inNeighborSet x)) := by
  with_unfolding_all rfl

/-- Adjacency and parent-set characterization of `Digraph.IsCoveredArc`. -/
@[simp, grind =] theorem isCoveredArc_iff {D : Digraph V} {x y : V} :
    D.IsCoveredArc x y ↔ D.Adj x y ∧ D.inNeighborSet y = insert x (D.inNeighborSet x) := by
  rw [isCoveredArc_def]

/-- Every covered arc `(x, y)` is a directed arc of `D`. -/
theorem IsCoveredArc.adj {D : Digraph V} {x y : V} (h : D.IsCoveredArc x y) : D.Adj x y := h.1

/-- Parent-set identity `D.inNeighborSet y = insert x (D.inNeighborSet x)` of a covered arc. -/
theorem IsCoveredArc.inNeighborSet_eq {D : Digraph V} {x y : V} (h : D.IsCoveredArc x y) :
    D.inNeighborSet y = insert x (D.inNeighborSet x) := h.2

/-- Away from `x`, a vertex `z` is a parent of `y` iff `z` is a parent of `x` when `(x, y)` is
covered in `D`. -/
theorem IsCoveredArc.adj_iff_of_ne {D : Digraph V} {x y z : V} (h : D.IsCoveredArc x y)
    (hzx : z ≠ x) : D.Adj z y ↔ D.Adj z x := by
  rw [← mem_inNeighborSet_iff, h.2, Set.mem_insert_iff, or_iff_right hzx, mem_inNeighborSet_iff]

/-- `D₂` is obtained from `D₁` by a single *covered-arc reversal step* if `D₂ = D₁.reverseArc x y`
for some covered arc `(x, y)` of `D₁`. -/
def IsCoveredReversalStep (D₁ D₂ : Digraph V) : Prop :=
  ∃ x y : V, D₁.IsCoveredArc x y ∧ D₂ = D₁.reverseArc x y

/-- Definitional equality for `Digraph.IsCoveredReversalStep`. -/
lemma isCoveredReversalStep_def (D₁ D₂ : Digraph V) :
    D₁.IsCoveredReversalStep D₂ = ∃ x y : V, D₁.IsCoveredArc x y ∧ D₂ = D₁.reverseArc x y := by
  with_unfolding_all rfl

/-- Witness characterization of `Digraph.IsCoveredReversalStep`. -/
@[simp, grind =] theorem isCoveredReversalStep_iff {D₁ D₂ : Digraph V} :
    D₁.IsCoveredReversalStep D₂ ↔ ∃ x y : V, D₁.IsCoveredArc x y ∧ D₂ = D₁.reverseArc x y := by
  rw [isCoveredReversalStep_def]

end Definitions

/-! ### 2. Forward Verma–Pearl Necessity on Arbitrary Acyclic Digraphs -/

section Necessity
variable {V : Type*}

private lemma toSimpleGraphInclusive_adj_iff' {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- Adjacent vertices in `D.toSimpleGraphInclusive` cannot be d-separated by any conditioning set
`C` avoiding both endpoints. -/
theorem not_dSeparated_singleton_of_adj_toSimpleGraphInclusive {D : Digraph V} {u v : V}
    (huv : D.toSimpleGraphInclusive.Adj u v) {C : Set V} (hu : u ∉ C) (hv : v ∉ C) :
    ¬ D.DSeparated {u} {v} C := by
  intro hdsep
  let p : D.toSimpleGraphInclusive.Walk u v := .cons huv .nil
  have hp_path : p.IsPath := SimpleGraph.Walk.cons_isPath_iff _ _ |>.mpr ⟨.nil, by simp [huv.ne]⟩
  have hp_act : D.IsActiveWalk C p :=
    ⟨hu, hv, fun k hk ↦ by simp [p] at hk⟩
  exact dSeparated_iff.mp hdsep rfl rfl p ⟨hp_act, hp_path⟩

/-- In any acyclic digraph `D`, distinct vertices `u ≠ v` non-adjacent in the skeleton are
d-separated by `D.inNeighborSet u` or `D.inNeighborSet v`, which avoids `u`, `v`, and every common
child `w` of `u` and `v`. -/
theorem IsAcyclic.exists_dSeparated_singleton_of_not_adj_toSimpleGraphInclusive {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hne : u ≠ v) (hnadj : ¬ D.toSimpleGraphInclusive.Adj u v) :
    ∃ C : Set V, u ∉ C ∧ v ∉ C ∧ D.DSeparated {u} {v} C ∧
      ∀ w : V, D.Adj u w → D.Adj v w → w ∉ C := by
  have hnuv : ¬ D.Adj u v := fun h ↦ hnadj (toSimpleGraphInclusive_adj_iff'.mpr ⟨hne, .inl h⟩)
  have hnvu : ¬ D.Adj v u := fun h ↦ hnadj (toSimpleGraphInclusive_adj_iff'.mpr ⟨hne, .inr h⟩)
  by_cases hreach : ReflTransGen D.Adj u v
  · have hnreach' : ¬ ReflTransGen D.Adj v u :=
      fun hvu ↦ hne (hD.eq_of_reflTransGen hreach hvu)
    refine ⟨D.inNeighborSet v, ?_, ?_, ?_, ?_⟩
    · rwa [mem_inNeighborSet_iff]
    · rw [mem_inNeighborSet_iff]; exact hD.isLoopless.not_adj_self v
    · have hsub : ({u} : Set V) ⊆ D.nonDescendants v \ D.inNeighborSet v :=
        Set.singleton_subset_iff.mpr ⟨mem_nonDescendants_iff.mpr hnreach',
          by rwa [mem_inNeighborSet_iff]⟩
      exact ((hD.dSeparated_singleton_nonDescendants v).mono_right hsub).symm
    · intro w _ hvw hwC
      exact hD.isOriented hvw (mem_inNeighborSet_iff.mp hwC)
  · refine ⟨D.inNeighborSet u, ?_, ?_, ?_, ?_⟩
    · rw [mem_inNeighborSet_iff]; exact hD.isLoopless.not_adj_self u
    · rwa [mem_inNeighborSet_iff]
    · have hsub : ({v} : Set V) ⊆ D.nonDescendants u \ D.inNeighborSet u :=
        Set.singleton_subset_iff.mpr ⟨mem_nonDescendants_iff.mpr hreach,
          by rwa [mem_inNeighborSet_iff]⟩
      exact (hD.dSeparated_singleton_nonDescendants u).mono_right hsub
    · intro w huw _ hwC
      exact hD.isOriented huw (mem_inNeighborSet_iff.mp hwC)

/-- **Verma–Pearl skeleton necessity**: Markov-equivalent acyclic digraphs over any vertex type
have identical skeletons. -/
theorem IsAcyclic.toSimpleGraphInclusive_eq_of_markovEquiv {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) (heq : D₁.MarkovEquiv D₂) :
    D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive := by
  have hle : ∀ {E₁ E₂ : Digraph V}, E₁.IsAcyclic → E₂.MarkovEquiv E₁ →
      E₂.toSimpleGraphInclusive ≤ E₁.toSimpleGraphInclusive := by
    intro E₁ E₂ hE₁ hEq u v huv
    by_contra hnadj
    obtain ⟨C, huC, hvC, hdsep, -⟩ :=
      hE₁.exists_dSeparated_singleton_of_not_adj_toSimpleGraphInclusive huv.ne hnadj
    exact not_dSeparated_singleton_of_adj_toSimpleGraphInclusive huv huC hvC
      ((hEq {u} {v} C).mpr hdsep)
  exact le_antisymm (hle h₂ heq) (hle h₁ heq.symm)

/-- **Verma–Pearl immorality necessity**: Markov-equivalent acyclic digraphs over any vertex type
have identical immoralities (unshielded colliders). -/
theorem IsAcyclic.isImmorality_iff_of_markovEquiv {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) (heq : D₁.MarkovEquiv D₂) (u w v : V) :
    D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v := by
  have hskel := h₁.toSimpleGraphInclusive_eq_of_markovEquiv h₂ heq
  have himp : ∀ {E₁ E₂ : Digraph V}, E₁.IsAcyclic →
      E₁.toSimpleGraphInclusive = E₂.toSimpleGraphInclusive → E₁.MarkovEquiv E₂ →
      E₁.IsImmorality u w v → E₂.IsImmorality u w v := by
    intro E₁ E₂ hE₁ hsk hEq ⟨hne, huw₁, hvw₁, hnuv₁, hnvu₁⟩
    have hnadj₁ : ¬ E₁.toSimpleGraphInclusive.Adj u v := by
      rw [toSimpleGraphInclusive_adj_iff']; push Not; exact fun _ ↦ ⟨hnuv₁, hnvu₁⟩
    have hnadj₂ : ¬ E₂.toSimpleGraphInclusive.Adj u v := hsk ▸ hnadj₁
    have hnuv₂ : ¬ E₂.Adj u v := fun h ↦ hnadj₂ (toSimpleGraphInclusive_adj_iff'.mpr ⟨hne, .inl h⟩)
    have hnvu₂ : ¬ E₂.Adj v u := fun h ↦ hnadj₂ (toSimpleGraphInclusive_adj_iff'.mpr ⟨hne, .inr h⟩)
    have huw_sk : E₂.toSimpleGraphInclusive.Adj u w := by
      rw [← hsk, toSimpleGraphInclusive_adj_iff']
      exact ⟨hE₁.isLoopless.ne_of_adj huw₁, .inl huw₁⟩
    have hwv_sk : E₂.toSimpleGraphInclusive.Adj w v := by
      rw [← hsk, toSimpleGraphInclusive_adj_iff']
      exact ⟨(hE₁.isLoopless.ne_of_adj hvw₁).symm, .inr hvw₁⟩
    obtain ⟨C, huC, hvC, hdsep₁, hw_not⟩ :=
      hE₁.exists_dSeparated_singleton_of_not_adj_toSimpleGraphInclusive hne hnadj₁
    have hwC : w ∉ C := hw_not w huw₁ hvw₁
    have hdsep₂ : E₂.DSeparated {u} {v} C := (hEq {u} {v} C).mp hdsep₁
    let p : E₂.toSimpleGraphInclusive.Walk u v := .cons huw_sk (.cons hwv_sk .nil)
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨⟨.nil, by simp [hwv_sk.ne]⟩, ?_⟩
      simp [huw_sk.ne, hne]
    have hcol : E₂.Adj u w ∧ E₂.Adj v w := by
      by_contra hnot
      have hp_act : E₂.IsActiveWalk C p := by
        refine ⟨huC, hvC, fun k hk ↦ ?_⟩
        have hk0 : k = 0 := by simp [p] at hk; omega
        subst hk0
        simp only [p, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
        exact ⟨fun hc ↦ (hnot hc).elim, fun _ ↦ hwC⟩
      exact dSeparated_iff.mp hdsep₂ rfl rfl p ⟨hp_act, hp_path⟩
    exact ⟨hne, hcol.1, hcol.2, hnuv₂, hnvu₂⟩
  exact ⟨himp h₁ hskel heq, himp h₂ hskel.symm heq.symm⟩

/-- Markov-equivalent acyclic digraphs over any vertex type have identical moral graphs. -/
theorem IsAcyclic.moralGraph_eq_of_markovEquiv {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) (heq : D₁.MarkovEquiv D₂) :
    D₁.moralGraph = D₂.moralGraph := by
  have hskel := h₁.toSimpleGraphInclusive_eq_of_markovEquiv h₂ heq
  have himm := h₁.isImmorality_iff_of_markovEquiv h₂ heq
  have hle : ∀ {E₁ E₂ : Digraph V}, E₁.toSimpleGraphInclusive = E₂.toSimpleGraphInclusive →
      (∀ u w v, E₁.IsImmorality u w v → E₂.IsImmorality u w v) →
      E₁.moralGraph ≤ E₂.moralGraph := by
    intro E₁ E₂ hsk him u v huv
    rw [moralGraph_adj] at huv ⊢
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with h | h | ⟨w, huw, hvw⟩
    · have hadj : E₂.toSimpleGraphInclusive.Adj u v :=
        hsk ▸ toSimpleGraphInclusive_adj_iff'.mpr ⟨huv.1, .inl h⟩
      exact (toSimpleGraphInclusive_adj_iff'.mp hadj).2.elim .inl (.inr ∘ .inl)
    · have hadj : E₂.toSimpleGraphInclusive.Adj u v :=
        hsk ▸ toSimpleGraphInclusive_adj_iff'.mpr ⟨huv.1, .inr h⟩
      exact (toSimpleGraphInclusive_adj_iff'.mp hadj).2.elim .inl (.inr ∘ .inl)
    · by_cases hsk_uv : E₁.toSimpleGraphInclusive.Adj u v
      · have hadj : E₂.toSimpleGraphInclusive.Adj u v := hsk ▸ hsk_uv
        exact (toSimpleGraphInclusive_adj_iff'.mp hadj).2.elim .inl (.inr ∘ .inl)
      · rw [toSimpleGraphInclusive_adj_iff'] at hsk_uv; push Not at hsk_uv
        obtain ⟨-, huw₂, hvw₂, -, -⟩ := him u w v ⟨huv.1, huw, hvw, hsk_uv huv.1⟩
        exact .inr (.inr ⟨w, huw₂, hvw₂⟩)
  exact le_antisymm (hle hskel fun u w v ↦ (himm u w v).mp)
    (hle hskel.symm fun u w v ↦ (himm u w v).mpr)

end Necessity

/-! ### 3. Covered-Arc Reversal Invariance on Arbitrary Acyclic Digraphs -/

section CoveredArcReversal
variable {V : Type*}

private lemma reverseArc_adj_iff_of_isOriented {D : Digraph V} (hD : D.IsOriented) {x y : V}
    (hxy : D.Adj x y) {u v : V} :
    (D.reverseArc x y).Adj u v ↔ (u = y ∧ v = x) ∨ (¬ (u = x ∧ v = y) ∧ D.Adj u v) := by
  have hxne : x ≠ y := fun h ↦ hD hxy (h ▸ hxy)
  have hnyx : ¬ D.Adj y x := hD hxy
  by_cases h₁ : u = x ∧ v = y
  · rcases h₁ with ⟨rfl, rfl⟩; simp [hxne, hnyx]
  · by_cases h₂ : u = y ∧ v = x
    · rcases h₂ with ⟨rfl, rfl⟩; simp [hxy]
    · simp [h₁, h₂]

/-- Reversing a covered arc `(x, y)` in an acyclic digraph gives `y` the parent set
`D.inNeighborSet x`. -/
theorem IsAcyclic.inNeighborSet_reverseArc_right_of_isCoveredArc {D : Digraph V}
    (hD : D.IsAcyclic) {x y : V} (hcov : D.IsCoveredArc x y) :
    (D.reverseArc x y).inNeighborSet y = D.inNeighborSet x := by
  have hxne : x ≠ y := hD.isLoopless.ne_of_adj hcov.1
  ext z
  simp only [mem_inNeighborSet_iff, reverseArc_adj_iff_of_isOriented hD.isOriented hcov.1]
  by_cases hzx : z = x
  · subst hzx; simp [hxne.symm, hD.isLoopless.not_adj_self z]
  · simp [hzx, hxne.symm, hcov.adj_iff_of_ne hzx]

/-- Reversing a covered arc `(x, y)` in an acyclic digraph gives `x` the parent set
`insert y (D.inNeighborSet x)`. -/
theorem IsAcyclic.inNeighborSet_reverseArc_left_of_isCoveredArc {D : Digraph V}
    (hD : D.IsAcyclic) {x y : V} (hcov : D.IsCoveredArc x y) :
    (D.reverseArc x y).inNeighborSet x = insert y (D.inNeighborSet x) := by
  have hxne : x ≠ y := hD.isLoopless.ne_of_adj hcov.1
  ext z
  simp only [mem_inNeighborSet_iff, Set.mem_insert_iff,
    reverseArc_adj_iff_of_isOriented hD.isOriented hcov.1]
  by_cases hzy : z = y
  · subst hzy; simp [hxne.symm]
  · simp [hzy, hxne]

/-- Reversing a covered arc `(x, y)` in an acyclic digraph makes `(y, x)` a covered arc of
`D.reverseArc x y`. -/
theorem IsAcyclic.isCoveredArc_reverseArc {D : Digraph V} (hD : D.IsAcyclic) {x y : V}
    (hcov : D.IsCoveredArc x y) : (D.reverseArc x y).IsCoveredArc y x := by
  rw [isCoveredArc_iff, reverseArc_adj_right_left,
    hD.inNeighborSet_reverseArc_left_of_isCoveredArc hcov,
    hD.inNeighborSet_reverseArc_right_of_isCoveredArc hcov]
  exact ⟨hcov.1, rfl⟩

private lemma reflTransGen_reverseArc_decomp {D : Digraph V} (hD : D.IsOriented) {x y u v : V}
    (hxy : D.Adj x y) (huv : ReflTransGen (D.reverseArc x y).Adj u v) :
    ReflTransGen D.Adj u v ∨ (ReflTransGen D.Adj u y ∧ ReflTransGen D.Adj x v) := by
  induction huv with
  | refl => exact .inl .refl
  | tail _ hwv ih =>
    rw [reverseArc_adj_iff_of_isOriented hD hxy] at hwv
    rcases hwv with ⟨rfl, rfl⟩ | ⟨-, hwv⟩
    · exact .inr ⟨ih.elim id And.left, .refl⟩
    · exact ih.elim (fun huw ↦ .inl (huw.tail hwv)) (fun ⟨huy, hxw⟩ ↦ .inr ⟨huy, hxw.tail hwv⟩)

private lemma not_step_between_of_isCoveredArc {D : Digraph V} (hD : D.IsAcyclic) {x y v w : V}
    (hcov : D.IsCoveredArc x y) (hne_pair : ¬ (v = x ∧ w = y)) (hxv : ReflTransGen D.Adj x v)
    (hvw : D.Adj v w) (hwy : ReflTransGen D.Adj w y) : False := by
  cases hwy with
  | refl =>
    have hvx : v ≠ x := fun h ↦ hne_pair ⟨h, rfl⟩
    have hadj : D.Adj v x := (hcov.adj_iff_of_ne hvx).mp hvw
    exact hvx (hD.eq_of_reflTransGen (.single hadj) hxv)
  | @tail z _ hwz hzy =>
    have hzx : ReflTransGen D.Adj z x := by
      by_cases h : z = x
      · exact h ▸ .refl
      · exact .single ((hcov.adj_iff_of_ne h).mp hzy)
    exact hD.isLoopless.ne_of_adj hvw
      (hD.eq_of_reflTransGen (.single hvw) ((hwz.trans hzx).trans hxv))

/-- Reversing a covered arc `(x, y)` in an acyclic digraph preserves acyclicity. -/
theorem IsAcyclic.reverseArc_of_isCoveredArc {D : Digraph V} (hD : D.IsAcyclic) {x y : V}
    (hcov : D.IsCoveredArc x y) : (D.reverseArc x y).IsAcyclic := by
  have hxne : x ≠ y := hD.isLoopless.ne_of_adj hcov.1
  rw [isAcyclic_iff]
  intro v hcyc
  obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hcyc
  rw [reverseArc_adj_iff_of_isOriented hD.isOriented hcov.1] at hvw
  rcases hvw with ⟨hvx, hwy⟩ | ⟨hne_pair, hvw⟩
  · subst hvx hwy
    cases hwv with
    | refl => exact hxne rfl
    | @tail z _ hxz hzy =>
      rw [reverseArc_adj_iff_of_isOriented hD.isOriented hcov.1] at hzy
      rcases hzy with ⟨_, hzw_eq⟩ | ⟨hzy_ne, hzy⟩
      · exact hxne hzw_eq.symm
      · have hzx_ne : z ≠ w := fun h ↦ hzy_ne ⟨h, rfl⟩
        have hzx : D.Adj z w := (hcov.adj_iff_of_ne hzx_ne).mp hzy
        have hxz_D : ReflTransGen D.Adj w z :=
          (reflTransGen_reverseArc_decomp hD.isOriented hcov.1 hxz).elim id And.right
        exact hzx_ne (hD.eq_of_reflTransGen (.single hzx) hxz_D)
  · rcases reflTransGen_reverseArc_decomp hD.isOriented hcov.1 hwv with hwv_D | ⟨hwy, hxv⟩
    · exact hD.isLoopless.ne_of_adj hvw (hD.eq_of_reflTransGen (.single hvw) hwv_D)
    · exact not_step_between_of_isCoveredArc hD hcov hne_pair hxv hvw hwy

/-- Reversing a covered arc `(x, y)` in an acyclic digraph preserves and reflects all
immoralities. -/
theorem IsAcyclic.isImmorality_reverseArc_iff {D : Digraph V} (hD : D.IsAcyclic) {x y : V}
    (hcov : D.IsCoveredArc x y) {u w v : V} :
    (D.reverseArc x y).IsImmorality u w v ↔ D.IsImmorality u w v := by
  have himp : ∀ {E : Digraph V} {a b : V}, E.IsAcyclic → E.IsCoveredArc a b →
      E.IsImmorality u w v → (E.reverseArc a b).IsImmorality u w v := by
    intro E a b hE hcovE ⟨hne, huw, hvw, hnuv, hnvu⟩
    have hnadj' : ¬ (E.reverseArc a b).toSimpleGraphInclusive.Adj u v := by
      rw [toSimpleGraphInclusive_reverseArc, toSimpleGraphInclusive_adj_iff']
      push Not; exact fun _ ↦ ⟨hnuv, hnvu⟩
    have hnuv' : ¬ (E.reverseArc a b).Adj u v :=
      fun h ↦ hnadj' (toSimpleGraphInclusive_adj_iff'.mpr ⟨hne, .inl h⟩)
    have hnvu' : ¬ (E.reverseArc a b).Adj v u :=
      fun h ↦ hnadj' (toSimpleGraphInclusive_adj_iff'.mpr ⟨hne, .inr h⟩)
    have h_not_uw : ¬ (u = a ∧ w = b) := by
      rintro ⟨rfl, rfl⟩
      exact hnvu ((hcovE.adj_iff_of_ne hne.symm).mp hvw)
    have h_not_vw : ¬ (v = a ∧ w = b) := by
      rintro ⟨rfl, rfl⟩
      exact hnuv ((hcovE.adj_iff_of_ne hne).mp huw)
    refine ⟨hne, ?_, ?_, hnuv', hnvu'⟩
    · rw [reverseArc_adj_iff_of_isOriented hE.isOriented hcovE.1]
      exact .inr ⟨h_not_uw, huw⟩
    · rw [reverseArc_adj_iff_of_isOriented hE.isOriented hcovE.1]
      exact .inr ⟨h_not_vw, hvw⟩
  refine ⟨fun h ↦ ?_, himp hD hcov⟩
  have h' := himp (hD.reverseArc_of_isCoveredArc hcov) (hD.isCoveredArc_reverseArc hcov) h
  rwa [reverseArc_symm, reverseArc_reverseArc] at h'

/-- Reversing a covered arc `(x, y)` in an acyclic digraph leaves the moral graph of `D.induce W`
unchanged for **every** vertex subset `W : Set V`. -/
theorem IsAcyclic.moralGraph_induce_reverseArc_eq {D : Digraph V} (hD : D.IsAcyclic) {x y : V}
    (hcov : D.IsCoveredArc x y) (W : Set V) :
    ((D.reverseArc x y).induce W).moralGraph = (D.induce W).moralGraph := by
  have hle : ∀ {E : Digraph V} {a b : V}, E.IsAcyclic → E.IsCoveredArc a b →
      (E.induce W).moralGraph ≤ ((E.reverseArc a b).induce W).moralGraph := by
    intro E a b hE hcovE u v huv
    simp only [moralGraph_adj, induce_adj] at huv ⊢
    have hsk_iff : ∀ p q : V, p ≠ q →
        ((E.reverseArc a b).Adj p q ∨ (E.reverseArc a b).Adj q p ↔ E.Adj p q ∨ E.Adj q p) := by
      intro p q hpq
      have hcongr : (E.reverseArc a b).toSimpleGraphInclusive.Adj p q ↔
          E.toSimpleGraphInclusive.Adj p q := by
        rw [E.toSimpleGraphInclusive_reverseArc a b]
      simpa only [toSimpleGraphInclusive_adj_iff', ne_eq, hpq, not_false_eq_true, true_and] using
        hcongr
    have hne_val : u.val ≠ v.val := Subtype.coe_ne_coe.mpr huv.1
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with h | h | ⟨w, huw, hvw⟩
    · exact ((hsk_iff u.val v.val hne_val).mpr (.inl h)).elim .inl (.inr ∘ .inl)
    · exact ((hsk_iff u.val v.val hne_val).mpr (.inr h)).elim .inl (.inr ∘ .inl)
    · by_cases huw_ab : u.val = a ∧ w.val = b
      · rcases huw_ab with ⟨hu, hw⟩
        have hva : v.val ≠ a := hu ▸ hne_val.symm
        have hvx : E.Adj v.val u.val := hu.symm ▸ (hcovE.adj_iff_of_ne hva).mp (hw ▸ hvw)
        exact ((hsk_iff u.val v.val hne_val).mpr (.inr hvx)).elim .inl (.inr ∘ .inl)
      · by_cases hvw_ab : v.val = a ∧ w.val = b
        · rcases hvw_ab with ⟨hv, hw⟩
          have hua : u.val ≠ a := hv ▸ hne_val
          have hux : E.Adj u.val v.val := hv.symm ▸ (hcovE.adj_iff_of_ne hua).mp (hw ▸ huw)
          exact ((hsk_iff u.val v.val hne_val).mpr (.inl hux)).elim .inl (.inr ∘ .inl)
        · refine .inr (.inr ⟨w, ?_, ?_⟩)
          · rw [reverseArc_adj_iff_of_isOriented hE.isOriented hcovE.1]
            exact .inr ⟨huw_ab, huw⟩
          · rw [reverseArc_adj_iff_of_isOriented hE.isOriented hcovE.1]
            exact .inr ⟨hvw_ab, hvw⟩
  refine le_antisymm ?_ (hle hD hcov)
  simpa [reverseArc_symm, reverseArc_reverseArc] using
    hle (hD.reverseArc_of_isCoveredArc hcov) (hD.isCoveredArc_reverseArc hcov)

/-- Reversing a covered arc `(x, y)` in an acyclic digraph leaves `D.moralGraph` unchanged. -/
theorem IsAcyclic.moralGraph_reverseArc_eq {D : Digraph V} (hD : D.IsAcyclic) {x y : V}
    (hcov : D.IsCoveredArc x y) : (D.reverseArc x y).moralGraph = D.moralGraph := by
  have heq := hD.moralGraph_induce_reverseArc_eq hcov Set.univ
  ext u v
  have hcongr := congrArg (fun G ↦ G.Adj ⟨u, trivial⟩ ⟨v, trivial⟩) heq
  simp only [moralGraph_adj, induce_adj] at hcongr
  have hsub_ne : (⟨u, trivial⟩ : (Set.univ : Set V)) ≠ ⟨v, trivial⟩ ↔ u ≠ v :=
    Subtype.coe_ne_coe.symm
  have hex_univ : ∀ a b : V,
      (∃ c : (Set.univ : Set V), (D.reverseArc x y).Adj a c.val ∧ (D.reverseArc x y).Adj b c.val) ↔
        ∃ c : V, (D.reverseArc x y).Adj a c ∧ (D.reverseArc x y).Adj b c :=
    fun _ _ ↦ ⟨fun ⟨c, h1, h2⟩ ↦ ⟨c.val, h1, h2⟩, fun ⟨c, h1, h2⟩ ↦ ⟨⟨c, trivial⟩, h1, h2⟩⟩
  have hex_univD : ∀ a b : V,
      (∃ c : (Set.univ : Set V), D.Adj a c.val ∧ D.Adj b c.val) ↔
        ∃ c : V, D.Adj a c ∧ D.Adj b c :=
    fun _ _ ↦ ⟨fun ⟨c, h1, h2⟩ ↦ ⟨c.val, h1, h2⟩, fun ⟨c, h1, h2⟩ ↦ ⟨⟨c, trivial⟩, h1, h2⟩⟩
  simp only [moralGraph_adj]
  rw [← hsub_ne, ← hex_univ, ← hex_univD]
  exact eq_iff_iff.mp hcongr

private lemma mem_ancestralClosure_reverseArc_of_not_eq {D : Digraph V} (hD : D.IsAcyclic)
    {x y : V} (hcov : D.IsCoveredArc x y) {S : Set V} {z : V}
    (hz : z ∈ D.ancestralClosure S) (hzx : z ≠ x) :
    z ∈ (D.reverseArc x y).ancestralClosure S := by
  classical
  have step_rev : ∀ {a b : V}, D.Adj a b → ¬ (a = x ∧ b = y) → (D.reverseArc x y).Adj a b := by
    intro a b hab hne
    rw [reverseArc_adj_iff_of_isOriented hD.isOriented hcov.1]
    exact .inr ⟨hne, hab⟩
  have hdecomp : ∀ {u v : V}, ReflTransGen D.Adj u v →
      ReflTransGen (D.reverseArc x y).Adj u v ∨
        (ReflTransGen D.Adj u x ∧ ReflTransGen (D.reverseArc x y).Adj y v) := by
    intro u v huv
    induction huv with
    | refl => exact .inl .refl
    | @tail b c hub hbc ih =>
      rcases ih with hub' | ⟨hux, hyb'⟩
      · by_cases hbc_xy : b = x ∧ c = y
        · rcases hbc_xy with ⟨rfl, rfl⟩
          exact .inr ⟨hub, .refl⟩
        · exact .inl (hub'.tail (step_rev hbc hbc_xy))
      · by_cases hbc_xy : b = x ∧ c = y
        · rcases hbc_xy with ⟨rfl, rfl⟩
          exact .inr ⟨hux, .refl⟩
        · exact .inr ⟨hux, hyb'.tail (step_rev hbc hbc_xy)⟩
  rcases hz with ⟨s, hs, hzs⟩
  rcases hdecomp hzs with hrev | ⟨hzx_reach, hys_rev⟩
  · exact ⟨s, hs, hrev⟩
  · have hzx_tr : TransGen D.Adj z x :=
      (reflTransGen_iff_eq_or_transGen.mp hzx_reach).resolve_left hzx.symm
    obtain ⟨k, hzk, hkx⟩ := (TransGen.tail'_iff).mp hzx_tr
    have hkx_ne : k ≠ x := hD.isLoopless.ne_of_adj hkx
    have hky : D.Adj k y := (hcov.adj_iff_of_ne hkx_ne).mpr hkx
    have hky_rev : (D.reverseArc x y).Adj k y :=
      step_rev hky (fun h ↦ hkx_ne h.1)
    have hzk_rev : ReflTransGen (D.reverseArc x y).Adj z k := by
      rcases hdecomp hzk with h | ⟨_, hyk'⟩
      · exact h
      · exfalso
        rcases reflTransGen_reverseArc_decomp hD.isOriented hcov.1 hyk' with hyk_D | ⟨_, hxk_D⟩
        · have hxyk : TransGen D.Adj x k := TransGen.head' hcov.1 hyk_D
          exact hD.not_transGen_self x (hxyk.tail hkx)
        · exact hD.not_transGen_self x (TransGen.tail' hxk_D hkx)
    exact ⟨s, hs, (hzk_rev.tail hky_rev).trans hys_rev⟩

private lemma not_dSeparated_reverseArc_of_not_dSeparated {D : Digraph V} (hD : D.IsAcyclic)
    {x y : V} (hcov : D.IsCoveredArc x y) {A B C : Set V} (hn : ¬ D.DSeparated A B C) :
    ¬ (D.reverseArc x y).DSeparated A B C := by
  classical
  have hD' : (D.reverseArc x y).IsAcyclic := hD.reverseArc_of_isCoveredArc hcov
  rw [hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure] at hn
  rw [hD'.dSeparated_iff_separates_moralGraph_induce_ancestralClosure]
  intro hsep
  apply hn
  rw [SimpleGraph.setSeparates_iff] at hsep ⊢
  intro a haA b hbB p0
  by_contra hp0_not
  push Not at hp0_not
  let D' := D.reverseArc x y
  let U := D.ancestralClosure (A ∪ B ∪ C)
  let U' := D'.ancestralClosure (A ∪ B ∪ C)
  have hsub_ne : ∀ z ∈ U, z ≠ x → z ∈ U' :=
    fun z hz hzx ↦ mem_ancestralClosure_reverseArc_of_not_eq hD hcov hz hzx
  by_cases hxU' : x ∈ U'
  · have hUU' : U ⊆ U' := fun z hz ↦ by
      by_cases hzx : z = x
      · exact hzx ▸ hxU'
      · exact hsub_ne z hz hzx
    let f : (D'.induce U).moralGraph →g (D'.induce U').moralGraph :=
      ⟨fun v ↦ ⟨v.val, hUU' v.property⟩, by
        intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
        rw [moralGraph_adj] at hadj ⊢
        refine ⟨fun h ↦ hadj.1 (Subtype.ext (Subtype.mk.inj h)), ?_⟩
        simp only [induce_adj] at hadj ⊢
        rcases hadj.2 with h | h | ⟨w, huw, hvw⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨⟨w.val, hUU' w.property⟩, huw, hvw⟩)⟩
    have hm_eq := hD.moralGraph_induce_reverseArc_eq hcov U
    let p' : (D'.induce U).moralGraph.Walk a b :=
      SimpleGraph.Walk.map
        ⟨id, by intro u v hadj; rwa [hm_eq]⟩ p0
    obtain ⟨z, hz, hzC⟩ := hsep (a := ⟨a.val, hUU' a.property⟩) haA (b :=
        ⟨b.val, hUU' b.property⟩) hbB (p'.map f)
    have hsup_eq : (p'.map f).support = p'.support.map f := SimpleGraph.Walk.support_map f p'
    rw [hsup_eq, List.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩
    have hw0 : w ∈ p0.support := by
      have hsup0 : p'.support = p0.support := by
        simp [p']
      exact hsup0 ▸ hw
    exact hp0_not w hw0 hzC
  · have hx_not_S : x ∉ A ∪ B ∪ C := fun hxS ↦ hxU' (D'.subset_ancestralClosure _ hxS)
    have hax : a.val ≠ x := fun h ↦ hx_not_S (.inl (.inl (h ▸ haA)))
    have hbx : b.val ≠ x := fun h ↦ hx_not_S (.inl (.inr (h ▸ hbB)))
    have hyU'_of_xU : x ∈ U → y ∈ U' := by
      rintro ⟨s, hs, hxs⟩
      have hdecomp : ∀ {u v : V}, ReflTransGen D.Adj u v →
          u = v ∨ ReflTransGen D'.Adj u v ∨ ReflTransGen D'.Adj y v := by
        intro u v huv
        induction huv with
        | refl => exact .inl rfl
        | @tail b c hub hbc ih =>
          have hstep : ∀ {p q : V}, D.Adj p q → ¬ (p = x ∧ q = y) → D'.Adj p q :=
            fun hpq hne ↦ by
              rw [reverseArc_adj_iff_of_isOriented hD.isOriented hcov.1]
              exact .inr ⟨hne, hpq⟩
          rcases ih with rfl | hub' | hyb'
          · by_cases hbc_xy : u = x ∧ c = y
            · exact .inr (.inr (by rcases hbc_xy with ⟨_, rfl⟩; exact .refl))
            · exact .inr (.inl (.single (hstep hbc hbc_xy)))
          · by_cases hbc_xy : b = x ∧ c = y
            · exact .inr (.inr (by rcases hbc_xy with ⟨_, rfl⟩; exact .refl))
            · exact .inr (.inl (hub'.tail (hstep hbc hbc_xy)))
          · by_cases hbc_xy : b = x ∧ c = y
            · exact .inr (.inr (by rcases hbc_xy with ⟨_, rfl⟩; exact .refl))
            · exact .inr (.inr (hyb'.tail (hstep hbc hbc_xy)))
      rcases hdecomp hxs with rfl | hxs' | hys'
      · exact (hx_not_S hs).elim
      · exact (hxU' ⟨s, hs, hxs'⟩).elim
      · exact ⟨s, hs, hys'⟩
    have step_rev : ∀ {p q : V}, D.Adj p q → p ≠ x → D'.Adj p q := fun hpq hpx ↦ by
      rw [reverseArc_adj_iff_of_isOriented hD.isOriented hcov.1]
      exact .inr ⟨fun h ↦ hpx h.1, hpq⟩
    have hedge_avoid : ∀ {u v : U} (hux : u.val ≠ x) (hvx : v.val ≠ x),
        (D.induce U).moralGraph.Adj u v →
        (D'.induce U').moralGraph.Adj ⟨u.val, hsub_ne u.val u.property hux⟩ ⟨v.val, hsub_ne v.val
            v.property hvx⟩ := by
      intro u v hux hvx hadj
      rw [moralGraph_adj] at hadj ⊢
      refine ⟨fun h ↦ hadj.1 (Subtype.ext (Subtype.mk.inj h)), ?_⟩
      simp only [induce_adj] at hadj ⊢
      rcases hadj.2 with h | h | ⟨w, huw, hvw⟩
      · exact .inl (step_rev h hux)
      · exact .inr (.inl (step_rev h hvx))
      · by_cases hwx : w.val = x
        · have hxU : x ∈ U := hwx ▸ w.property
          have hyU' : y ∈ U' := hyU'_of_xU hxU
          have huw_x : D.Adj u.val x := hwx ▸ huw
          have hvw_x : D.Adj v.val x := hwx ▸ hvw
          have huy : D'.Adj u.val y := step_rev ((hcov.adj_iff_of_ne hux).mpr huw_x) hux
          have hvy : D'.Adj v.val y := step_rev ((hcov.adj_iff_of_ne hvx).mpr hvw_x) hvx
          exact .inr (.inr ⟨⟨y, hyU'⟩, huy, hvy⟩)
        · exact .inr (.inr ⟨⟨w.val, hsub_ne w.val w.property hwx⟩, step_rev huw hux, step_rev hvw
            hvx⟩)
    have hnot_x_out_ne_y : ∀ {c : V}, c ∈ U → D.Adj x c → c = y := by
      intro c hcU hxc
      by_contra hcy
      have hcx : c ≠ x := (hD.isLoopless.ne_of_adj hxc).symm
      obtain ⟨s, hs, hcs'⟩ := hsub_ne c hcU hcx
      have hxc' : D'.Adj x c := by
        rw [reverseArc_adj_iff_of_isOriented hD.isOriented hcov.1]
        exact .inr ⟨fun h ↦ hcy h.2, hxc⟩
      exact hxU' ⟨s, hs, .head hxc' hcs'⟩
    have hx_nbr_pa_or_y : ∀ {u m : U}, m.val = x →
        (D.induce U).moralGraph.Adj u m → u.val = y ∨ D.Adj u.val x := by
      intro u m hmx hadj
      rw [moralGraph_adj] at hadj
      simp only [induce_adj] at hadj
      have hux : u.val ≠ x := fun h ↦ hadj.1 (Subtype.ext (h.trans hmx.symm))
      rcases hadj.2 with h | h | ⟨c, huc, hmc⟩
      · exact .inr (hmx ▸ h)
      · exact .inl (hnot_x_out_ne_y u.property (hmx ▸ h))
      · have hcy : c.val = y := hnot_x_out_ne_y c.property (hmx ▸ hmc)
        exact .inr ((hcov.adj_iff_of_ne hux).mp (hcy ▸ huc))
    have hedge_clique : ∀ {u m v : U} (hm : m.val = x)
        (hux : u.val ≠ x) (hvx : v.val ≠ x) (huv_ne : u ≠ v),
        (D.induce U).moralGraph.Adj u m → (D.induce U).moralGraph.Adj m v →
        (D'.induce U').moralGraph.Adj
          ⟨u.val, hsub_ne u.val u.property hux⟩ ⟨v.val, hsub_ne v.val v.property hvx⟩ := by
      intro u m v hm hux hvx huv_ne hum hmv
      have hyU' : y ∈ U' := hyU'_of_xU (hm ▸ m.property)
      have huv_val : u.val ≠ v.val := fun h ↦ huv_ne (Subtype.ext h)
      rw [moralGraph_adj]
      refine ⟨fun h ↦ huv_val (Subtype.mk.inj h), ?_⟩
      simp only [induce_adj]
      have hu' := hx_nbr_pa_or_y hm hum
      have hv' := hx_nbr_pa_or_y hm hmv.symm
      rcases hu' with huy | hux_adj <;> rcases hv' with hvy | hvx_adj
      · exact (huv_val (huy.trans hvy.symm)).elim
      · have hv_rev : D'.Adj v.val u.val :=
          huy ▸ step_rev ((hcov.adj_iff_of_ne hvx).mpr hvx_adj) hvx
        exact .inr (.inl hv_rev)
      · have hu_rev : D'.Adj u.val v.val :=
          hvy ▸ step_rev ((hcov.adj_iff_of_ne hux).mpr hux_adj) hux
        exact .inl hu_rev
      · have huy_rev : D'.Adj u.val y := step_rev ((hcov.adj_iff_of_ne hux).mpr hux_adj) hux
        have hvy_rev : D'.Adj v.val y := step_rev ((hcov.adj_iff_of_ne hvx).mpr hvx_adj) hvx
        exact .inr (.inr ⟨⟨y, hyU'⟩, huy_rev, hvy_rev⟩)
    have hsplice : ∀ (n : ℕ) {u v : U} (p : (D.induce U).moralGraph.Walk u v),
        p.length ≤ n → p.IsPath → ∀ (hux : u.val ≠ x) (hvx : v.val ≠ x),
        (∀ z ∈ p.support, z.val ∉ C) →
        ∃ q : (D'.induce U').moralGraph.Walk
            ⟨u.val, hsub_ne u.val u.property hux⟩ ⟨v.val, hsub_ne v.val v.property hvx⟩,
          ∀ z ∈ q.support, z.val ∉ C := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u v p hlen hp hux hvx hpC
        cases p with
        | nil =>
          refine ⟨.nil, fun z hz ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]
          exact hpC u (SimpleGraph.Walk.start_mem_support _)
        | @cons _ m _ h₁ q₁ =>
          by_cases hmx : m.val = x
          · cases q₁ with
            | nil => exact (hvx hmx).elim
            | @cons _ w _ h₂ q₂ =>
              have hne_uw : u ≠ w := by
                have hnd := hp.support_nodup
                rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnd
                intro huw
                subst huw
                exact (List.nodup_cons.mp hnd).1 (by simp)
              have hwx : w.val ≠ x := by
                have hnd := hp.support_nodup
                rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnd
                have hmw : m ≠ w := by
                  intro heq
                  subst heq
                  exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
                    (SimpleGraph.Walk.start_mem_support q₂)
                exact fun h ↦ hmw (Subtype.ext (hmx.trans h.symm))
              have hq₂_len : q₂.length < n := by
                simp only [SimpleGraph.Walk.length_cons] at hlen
                omega
              have hq₂_path : q₂.IsPath := hp.of_cons.of_cons
              have hq₂C : ∀ z ∈ q₂.support, z.val ∉ C := fun z hz ↦
                hpC z (by
                  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
              obtain ⟨q₂', hq₂'⟩ := ih q₂.length hq₂_len q₂ le_rfl hq₂_path hwx hvx hq₂C
              have huw' := hedge_clique hmx hux hwx hne_uw h₁ h₂
              refine ⟨.cons huw' q₂', fun z hz ↦ ?_⟩
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact hpC u (SimpleGraph.Walk.start_mem_support (.cons h₁ (.cons h₂ q₂)))
              · exact hq₂' z hz
          · have hq₁_len : q₁.length < n := by
              simp only [SimpleGraph.Walk.length_cons] at hlen
              omega
            have hq₁_path : q₁.IsPath := hp.of_cons
            have hq₁C : ∀ z ∈ q₁.support, z.val ∉ C := fun z hz ↦
              hpC z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
            obtain ⟨q₁', hq₁'⟩ := ih q₁.length hq₁_len q₁ le_rfl hq₁_path hmx hvx hq₁C
            refine ⟨.cons (hedge_avoid hux hmx h₁) q₁', fun z hz ↦ ?_⟩
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hpC u (SimpleGraph.Walk.start_mem_support (.cons h₁ q₁))
            · exact hq₁' z hz
    let p := SimpleGraph.Walk.bypass p0
    have hpC : ∀ z ∈ p.support, z.val ∉ C :=
      fun z hz ↦ hp0_not z (SimpleGraph.Walk.support_bypass_subset_support p0 hz)
    obtain ⟨q, hq⟩ := hsplice p.length p le_rfl (SimpleGraph.Walk.bypass_isPath p0) hax hbx hpC
    obtain ⟨z, hz, hzC⟩ := hsep (a := ⟨a.val, hsub_ne a.val a.property hax⟩) haA
      (b := ⟨b.val, hsub_ne b.val b.property hbx⟩) hbB q
    exact hq z hz hzC

/-- **Chickering's covered-arc reversal lemma (1995)**: reversing a covered arc `(x, y)` of an
acyclic digraph `D` produces a Markov-equivalent acyclic digraph. -/
theorem IsAcyclic.markovEquiv_reverseArc_of_isCoveredArc {D : Digraph V} (hD : D.IsAcyclic)
    {x y : V} (hcov : D.IsCoveredArc x y) : D.MarkovEquiv (D.reverseArc x y) := by
  intro A B C
  constructor
  · intro hdsep
    by_contra hn
    have hn' : ¬ (D.reverseArc x y).DSeparated A B C := hn
    have hcontra := not_dSeparated_reverseArc_of_not_dSeparated
      (hD.reverseArc_of_isCoveredArc hcov) (hD.isCoveredArc_reverseArc hcov) hn'
    rw [reverseArc_symm, reverseArc_reverseArc] at hcontra
    exact hcontra hdsep
  · intro hdsep
    by_contra hn
    exact (not_dSeparated_reverseArc_of_not_dSeparated hD hcov hn) hdsep

/-- Covered-arc reversal steps on acyclic digraphs are symmetric. -/
theorem IsAcyclic.isCoveredReversalStep_symm {D₁ D₂ : Digraph V} (h₁ : D₁.IsAcyclic)
    (hstep : D₁.IsCoveredReversalStep D₂) : D₂.IsCoveredReversalStep D₁ := by
  rcases hstep with ⟨x, y, hcov, rfl⟩
  exact ⟨y, x, h₁.isCoveredArc_reverseArc hcov, by simp [reverseArc_symm]⟩

/-- Any digraph reachable from an acyclic digraph via a finite sequence of covered-arc reversals is
acyclic. -/
theorem IsAcyclic.of_reflTransGen_isCoveredReversalStep {D₁ D₂ : Digraph V} (h₁ : D₁.IsAcyclic)
    (hreach : ReflTransGen IsCoveredReversalStep D₁ D₂) : D₂.IsAcyclic := by
  induction hreach with
  | refl => exact h₁
  | tail _ hstep ih =>
    rcases hstep with ⟨x, y, hcov, rfl⟩
    exact ih.reverseArc_of_isCoveredArc hcov

/-- Finite sequences of covered-arc reversals preserve Markov equivalence on acyclic digraphs. -/
theorem IsAcyclic.markovEquiv_of_reflTransGen_isCoveredReversalStep {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsAcyclic) (hreach : ReflTransGen IsCoveredReversalStep D₁ D₂) :
    D₁.MarkovEquiv D₂ := by
  induction hreach with
  | refl => exact .refl D₁
  | @tail E₂ E₃ h₁₂ h₂₃ ih =>
    have hE₂ : E₂.IsAcyclic := h₁.of_reflTransGen_isCoveredReversalStep h₁₂
    rcases h₂₃ with ⟨x, y, hcov, rfl⟩
    exact ih.trans (hE₂.markovEquiv_reverseArc_of_isCoveredArc hcov)

end CoveredArcReversal

/-! ### 4. Chickering's Theorem and the Verma–Pearl–Chickering Equivalences -/

section ChickeringVermaPearl
variable {V : Type*}

private lemma adj_of_skeleton_eq {D₁ D₂ : Digraph V} (h₁ : D₁.IsAcyclic)
    (hsk : D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive) {u v : V} (huv : D₁.Adj u v) :
    D₂.Adj u v ∨ D₂.Adj v u := by
  have hadj : D₂.toSimpleGraphInclusive.Adj u v :=
    hsk ▸ toSimpleGraphInclusive_adj_iff'.mpr ⟨h₁.isLoopless.ne_of_adj huv, .inl huv⟩
  exact (toSimpleGraphInclusive_adj_iff'.mp hadj).2

/-- **Chickering's covered-arc existence lemma (1995)**: if two finite acyclic digraphs `D₁ ≠ D₂`
have the same skeleton and the same immoralities, there exists a covered arc `(x, y)` of `D₁` whose
orientation in `D₂` is reversed (`D₂.Adj y x`). -/
theorem IsAcyclic.exists_isCoveredArc_of_skeleton_eq_of_immorality_iff [Finite V]
    {D₁ D₂ : Digraph V} (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) (hne : D₁ ≠ D₂)
    (hsk : D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive)
    (himm : ∀ u w v : V, D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v) :
    ∃ x y : V, D₁.IsCoveredArc x y ∧ D₂.Adj y x := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Δ : Set V := {v : V | ∃ u : V, D₁.Adj u v ∧ D₂.Adj v u}
  have hΔne : Δ.Nonempty := by
    by_contra hΔempty
    rw [Set.not_nonempty_iff_eq_empty] at hΔempty
    apply hne
    ext u v
    constructor
    · intro huv
      rcases adj_of_skeleton_eq h₁ hsk huv with h₂uv | h₂vu
      · exact h₂uv
      · have hvΔ : v ∈ Δ := ⟨u, huv, h₂vu⟩
        rw [hΔempty] at hvΔ
        exact hvΔ.elim
    · intro huv
      rcases adj_of_skeleton_eq h₂ hsk.symm huv with h₁uv | h₁vu
      · exact h₁uv
      · have huΔ : u ∈ Δ := ⟨v, h₁vu, huv⟩
        rw [hΔempty] at huΔ
        exact huΔ.elim
  obtain ⟨σ, hσ⟩ := h₁.exists_isTopologicalOrdering
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ σ i ∈ Δ
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hΔne
    exact ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
  let i₀ : Fin (Fintype.card V) := S.min' hSne
  let y : V := σ i₀
  have hyΔ : y ∈ Δ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hy_min : ∀ z : V, z ∈ Δ → σ.symm y ≤ σ.symm z := fun z hz ↦ by
    have hzS : σ.symm z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩
    have hle := S.min'_le (σ.symm z) hzS
    simpa [y] using hle
  let P : Set V := {u : V | D₁.Adj u y ∧ D₂.Adj y u}
  have hPne : P.Nonempty := hyΔ
  let S_P : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ σ i ∈ P
  have hSPne : S_P.Nonempty := by
    obtain ⟨u, hu⟩ := hPne
    exact ⟨σ.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩⟩
  let j₀ : Fin (Fintype.card V) := S_P.max' hSPne
  let x : V := σ j₀
  have hxP : x ∈ P := (Finset.mem_filter.mp (S_P.max'_mem hSPne)).2
  have hx_max : ∀ u : V, u ∈ P → σ.symm u ≤ σ.symm x := fun u hu ↦ by
    have huS : σ.symm u ∈ S_P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩
    have hle := S_P.le_max' (σ.symm u) huS
    simpa [x] using hle
  have hxy : D₁.Adj x y := hxP.1
  have hyx₂ : D₂.Adj y x := hxP.2
  have hx_lt_y : σ.symm x < σ.symm y :=
    (h₁.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) hxy
  refine ⟨x, y, ⟨hxy, ?_⟩, hyx₂⟩
  ext w
  simp only [mem_inNeighborSet_iff, Set.mem_insert_iff]
  have not_sk_adj_iff : ∀ a b : V, ¬ D₁.toSimpleGraphInclusive.Adj a b ↔
      a = b ∨ (¬ D₁.Adj a b ∧ ¬ D₁.Adj b a) := by
    intro a b
    rw [toSimpleGraphInclusive_adj_iff']
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  constructor
  · intro hwy
    by_cases hwx : w = x
    · exact .inl hwx
    · right
      have hw_lt_y : σ.symm w < σ.symm y :=
        (h₁.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) hwy
      have hwx_adj : D₁.toSimpleGraphInclusive.Adj w x := by
        by_contra hnadj
        rcases adj_of_skeleton_eq h₁ hsk hwy with h₂wy | h₂yw
        · have himm₁ : D₁.IsImmorality w y x := by
            have h₁not := (not_sk_adj_iff w x).mp hnadj
            refine ⟨hwx, hwy, hxy, ?_, ?_⟩
            · exact (h₁not.resolve_left hwx).1
            · exact (h₁not.resolve_left hwx).2
          have himm₂ : D₂.IsImmorality w y x := (himm w y x).mp himm₁
          exact h₂.isOriented himm₂.2.2.1 hyx₂
        · have h₁not := ((not_sk_adj_iff w x).mp hnadj).resolve_left hwx
          have himm₂ : D₂.IsImmorality w y x := (himm w y x).mp ⟨hwx, hwy, hxy, h₁not.1, h₁not.2⟩
          exact h₂.isOriented himm₂.2.2.1 hyx₂
      rcases (toSimpleGraphInclusive_adj_iff'.mp hwx_adj).2 with h₁wx | h₁xw
      · exact h₁wx
      · have hx_lt_w : σ.symm x < σ.symm w :=
          (h₁.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) h₁xw
        exfalso
        rcases adj_of_skeleton_eq h₁ hsk hwy with h₂wy | h₂yw
        · have h₂wx : D₂.Adj w x := by
            rcases adj_of_skeleton_eq h₁ hsk h₁xw with h₂xw | h₂wx
            · exact (h₂.not_transGen_self x (.head h₂xw (.head h₂wy (.single hyx₂)))).elim
            · exact h₂wx
          have hwΔ : w ∈ Δ := ⟨x, h₁xw, h₂wx⟩
          exact not_le_of_gt hw_lt_y (hy_min w hwΔ)
        · have hwP : w ∈ P := ⟨hwy, h₂yw⟩
          exact not_le_of_gt hx_lt_w (hx_max w hwP)
  · rintro (rfl | hwx)
    · exact hxy
    · have hw_lt_x : σ.symm w < σ.symm x :=
        (h₁.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) hwx
      have hw_lt_y : σ.symm w < σ.symm y := hw_lt_x.trans hx_lt_y
      have hne_wy : w ≠ y := fun h ↦ hw_lt_y.ne (by simp [h])
      have hx_not_Δ : x ∉ Δ := fun hxΔ ↦ not_le_of_gt hx_lt_y (hy_min x hxΔ)
      have h₂wx : D₂.Adj w x := by
        rcases adj_of_skeleton_eq h₁ hsk hwx with h₂wx | h₂xw
        · exact h₂wx
        · exact (hx_not_Δ ⟨w, hwx, h₂xw⟩).elim
      have hwy_sk : D₁.toSimpleGraphInclusive.Adj w y := by
        by_contra hnadj
        have h₂_nwy : ¬ D₂.Adj w y := fun h ↦
          hnadj (hsk ▸ toSimpleGraphInclusive_adj_iff'.mpr ⟨hne_wy, .inl h⟩)
        have h₂_nyw : ¬ D₂.Adj y w := fun h ↦
          hnadj (hsk ▸ toSimpleGraphInclusive_adj_iff'.mpr ⟨hne_wy, .inr h⟩)
        have himm₂ : D₂.IsImmorality y x w := ⟨hne_wy.symm, hyx₂, h₂wx, h₂_nyw, h₂_nwy⟩
        have himm₁ : D₁.IsImmorality y x w := (himm y x w).mpr himm₂
        exact h₁.isOriented himm₁.2.1 hxy
      rcases (toSimpleGraphInclusive_adj_iff'.mp hwy_sk).2 with h₁wy | h₁yw
      · exact h₁wy
      · exact (h₁.not_transGen_self w (.head hwx (.head hxy (.single h₁yw)))).elim

private def disagreementCount [Fintype V] (D₁ D₂ : Digraph V) [DecidableRel D₁.Adj]
    [DecidableRel D₂.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ D₂.Adj p.2 p.1).card

private lemma disagreementCount_reverseArc_lt [Fintype V]
    {D₁ D₂ : Digraph V} {x y : V} (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic)
    [DecidableRel D₁.Adj] [DecidableRel D₂.Adj] [DecidableRel (D₁.reverseArc x y).Adj]
    (hxy : D₁.Adj x y) (hyx₂ : D₂.Adj y x) :
    disagreementCount (D₁.reverseArc x y) D₂ < disagreementCount D₁ D₂ := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [reverseArc_adj_iff_of_isOriented h₁.isOriented hxy] at hp
    rcases hp.1 with ⟨rfl, rfl⟩ | ⟨-, huv⟩
    · exact (h₂.isOriented hyx₂ hp.2).elim
    · exact ⟨huv, hp.2⟩
  · intro heq
    have hmem : (x, y) ∈ Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ D₂.Adj p.2 p.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyx₂⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [reverseArc_adj_iff_of_isOriented h₁.isOriented hxy] at hmem
    rcases hmem.1 with hrev | hnot
    · exact h₁.isLoopless.ne_of_adj hxy hrev.1
    · exact hnot.1 ⟨rfl, rfl⟩

private lemma reflTransGen_isCoveredReversalStep_aux [Finite V] :
    ∀ (k : ℕ) {D₁ D₂ : Digraph V} [Fintype V] [DecidableRel D₁.Adj] [DecidableRel D₂.Adj],
      disagreementCount D₁ D₂ ≤ k → D₁.IsAcyclic → D₂.IsAcyclic →
      D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive →
      (∀ u w v : V, D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v) →
      ReflTransGen IsCoveredReversalStep D₁ D₂ := by
  intro k
  induction k with
  | zero =>
    intro D₁ D₂ _ _ _ hk h₁ h₂ hsk _
    have hcnt0 : disagreementCount D₁ D₂ = 0 := Nat.eq_zero_of_le_zero hk
    have hD_eq : D₁ = D₂ := by
      ext u v
      constructor
      · intro huv
        rcases adj_of_skeleton_eq h₁ hsk huv with h₂uv | h₂vu
        · exact h₂uv
        · have hmem : (u, v) ∈
              Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ D₂.Adj p.2 p.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, h₂vu⟩
          have hpos : 0 < disagreementCount D₁ D₂ := Finset.card_pos.mpr ⟨(u, v), hmem⟩
          omega
      · intro huv
        rcases adj_of_skeleton_eq h₂ hsk.symm huv with h₁uv | h₁vu
        · exact h₁uv
        · have hmem : (v, u) ∈
              Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ D₂.Adj p.2 p.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁vu, huv⟩
          have hpos : 0 < disagreementCount D₁ D₂ := Finset.card_pos.mpr ⟨(v, u), hmem⟩
          omega
    subst hD_eq
    exact .refl
  | succ k ih =>
    intro D₁ D₂ _ _ _ hk h₁ h₂ hsk himm
    classical
    by_cases heq : D₁ = D₂
    · subst heq; exact .refl
    · obtain ⟨x, y, hcov, hyx₂⟩ :=
        h₁.exists_isCoveredArc_of_skeleton_eq_of_immorality_iff h₂ heq hsk himm
      have h1' : (D₁.reverseArc x y).IsAcyclic := h₁.reverseArc_of_isCoveredArc hcov
      have hsk' : (D₁.reverseArc x y).toSimpleGraphInclusive = D₂.toSimpleGraphInclusive := by
        rwa [toSimpleGraphInclusive_reverseArc]
      have himm' : ∀ u w v : V, (D₁.reverseArc x y).IsImmorality u w v ↔ D₂.IsImmorality u w v :=
        fun u w v ↦ (h₁.isImmorality_reverseArc_iff hcov).trans (himm u w v)
      have hlt : disagreementCount (D₁.reverseArc x y) D₂ < disagreementCount D₁ D₂ :=
        disagreementCount_reverseArc_lt h₁ h₂ hcov.1 hyx₂
      have htail := ih (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk)) h1' h₂ hsk' himm'
      exact ReflTransGen.head ⟨x, y, hcov, rfl⟩ htail

/-- **Chickering's transformational theorem (1995)**: any two finite acyclic digraphs sharing
the same skeleton and the same immoralities are connected by a finite sequence of covered-arc
reversals. -/
theorem IsAcyclic.reflTransGen_isCoveredReversalStep_of_skeleton_eq_of_immorality_iff [Finite V]
    {D₁ D₂ : Digraph V} (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic)
    (hsk : D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive)
    (himm : ∀ u w v : V, D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v) :
    ReflTransGen IsCoveredReversalStep D₁ D₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact reflTransGen_isCoveredReversalStep_aux (disagreementCount D₁ D₂) le_rfl h₁ h₂ hsk himm

/-- **Verma–Pearl Markov equivalence theorem (1990)**: two finite acyclic digraphs are Markov
equivalent if and only if they have the same skeleton and the same immoralities. -/
theorem IsAcyclic.markovEquiv_iff [Finite V] {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) :
    D₁.MarkovEquiv D₂ ↔ D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive ∧
      ∀ u w v : V, D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v := by
  refine ⟨fun heq ↦ ⟨h₁.toSimpleGraphInclusive_eq_of_markovEquiv h₂ heq,
    h₁.isImmorality_iff_of_markovEquiv h₂ heq⟩, fun ⟨hsk, himm⟩ ↦ ?_⟩
  exact h₁.markovEquiv_of_reflTransGen_isCoveredReversalStep
    (h₁.reflTransGen_isCoveredReversalStep_of_skeleton_eq_of_immorality_iff h₂ hsk himm)

/-- **Chickering Markov-equivalence characterization**: two finite acyclic digraphs are Markov
equivalent if and only if one can be obtained from the other via finitely many covered-arc
reversals. -/
theorem IsAcyclic.markovEquiv_iff_reflTransGen_isCoveredReversalStep [Finite V]
    {D₁ D₂ : Digraph V} (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) :
    D₁.MarkovEquiv D₂ ↔ ReflTransGen IsCoveredReversalStep D₁ D₂ :=
  ⟨fun heq ↦ h₁.reflTransGen_isCoveredReversalStep_of_skeleton_eq_of_immorality_iff h₂
      (h₁.toSimpleGraphInclusive_eq_of_markovEquiv h₂ heq)
      (h₁.isImmorality_iff_of_markovEquiv h₂ heq),
    h₁.markovEquiv_of_reflTransGen_isCoveredReversalStep⟩

/-- Three-way `List.TFAE` equivalence between Markov equivalence, Verma–Pearl skeleton-and-
immorality identity, and Chickering covered-arc reversal reachability for finite acyclic digraphs.
-/
theorem IsAcyclic.tfae_markovEquiv [Finite V] {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) :
    List.TFAE [
      D₁.MarkovEquiv D₂,
      D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive ∧
        ∀ u w v : V, D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v,
      ReflTransGen IsCoveredReversalStep D₁ D₂] := by
  tfae_have 1 ↔ 2 := h₁.markovEquiv_iff h₂
  tfae_have 1 ↔ 3 := h₁.markovEquiv_iff_reflTransGen_isCoveredReversalStep h₂
  tfae_finish

end ChickeringVermaPearl

/-! ### 5. Concrete Separating Witnesses on `Fin 3` -/

section Witnesses

/-- The directed chain `0 → 1 → 2` on `Fin 3`. -/
def chainDigraph : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩

/-- Definitional equality for `Digraph.chainDigraph`. -/
lemma chainDigraph_def :
    chainDigraph = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩ := by
  with_unfolding_all rfl

/-- Adjacency characterization for `Digraph.chainDigraph`. -/
@[simp] theorem chainDigraph_adj (u v : Fin 3) :
    chainDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  rw [chainDigraph_def]

/-- The directed fork `0 ← 1 → 2` on `Fin 3`. -/
def forkDigraph : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩

/-- Definitional equality for `Digraph.forkDigraph`. -/
lemma forkDigraph_def :
    forkDigraph = ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩ := by
  with_unfolding_all rfl

/-- Adjacency characterization for `Digraph.forkDigraph`. -/
@[simp] theorem forkDigraph_adj (u v : Fin 3) :
    forkDigraph.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := by
  rw [forkDigraph_def]

/-- The unshielded collider `0 → 1 ← 2` on `Fin 3`. -/
def midColliderDigraph : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩

/-- Definitional equality for `Digraph.midColliderDigraph`. -/
lemma midColliderDigraph_def :
    midColliderDigraph = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩ := by
  with_unfolding_all rfl

/-- Adjacency characterization for `Digraph.midColliderDigraph`. -/
@[simp] theorem midColliderDigraph_adj (u v : Fin 3) :
    midColliderDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := by
  rw [midColliderDigraph_def]

/-- `chainDigraph` is acyclic. -/
theorem isAcyclic_chainDigraph : chainDigraph.IsAcyclic := by
  have htr : ∀ {u v : Fin 3}, TransGen chainDigraph.Adj u v → u.val < v.val := by
    intro u v h
    induction h with
    | single hadj =>
      rcases (chainDigraph_adj _ _).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih =>
      rcases (chainDigraph_adj _ _).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [isAcyclic_iff]
  exact fun v hvv ↦ Nat.lt_irrefl v.val (htr hvv)

/-- `forkDigraph` is acyclic. -/
theorem isAcyclic_forkDigraph : forkDigraph.IsAcyclic := by
  have htr : ∀ {u v : Fin 3}, TransGen forkDigraph.Adj u v → u = 1 ∧ (v = 0 ∨ v = 2) := by
    intro u v h
    induction h with
    | single hadj =>
      rcases (forkDigraph_adj _ _).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inr rfl⟩
    | tail _ hadj ih =>
      rcases ih with ⟨rfl, hv⟩
      rcases (forkDigraph_adj _ _).mp hadj with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
        rcases hv with rfl | rfl <;> simp at hb
  rw [isAcyclic_iff]
  intro v hvv
  rcases htr hvv with ⟨rfl, h⟩
  rcases h with h | h <;> exact absurd h (by decide)

/-- `midColliderDigraph` is acyclic. -/
theorem isAcyclic_midColliderDigraph : midColliderDigraph.IsAcyclic := by
  have htr : ∀ {u v : Fin 3}, TransGen midColliderDigraph.Adj u v → (u = 0 ∨ u = 2) ∧ v = 1 := by
    intro u v h
    induction h with
    | single hadj =>
      rcases (midColliderDigraph_adj _ _).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.inl rfl, rfl⟩
      · exact ⟨.inr rfl, rfl⟩
    | tail _ hadj ih =>
      rcases ih with ⟨_, rfl⟩
      rcases (midColliderDigraph_adj _ _).mp hadj with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        exact absurd ha (by decide)
  rw [isAcyclic_iff]
  intro v hvv
  rcases htr hvv with ⟨h, rfl⟩
  rcases h with h | h <;> exact absurd h (by decide)

/-- On `Fin 3`, `0 → 1 → 2` (`chainDigraph`) and `0 ← 1 → 2` (`forkDigraph`) are Markov equivalent
(and separated by a single covered-arc reversal `(0, 1)`), whereas the unshielded collider
`0 → 1 ← 2` (`midColliderDigraph`) shares their skeleton yet is not Markov equivalent to either.
-/
theorem markovEquiv_chainDigraph_forkDigraph_and_not_midColliderDigraph :
    chainDigraph.MarkovEquiv forkDigraph ∧
      ¬ chainDigraph.MarkovEquiv midColliderDigraph ∧
      chainDigraph.toSimpleGraphInclusive = midColliderDigraph.toSimpleGraphInclusive := by
  have hsk_cf : chainDigraph.toSimpleGraphInclusive = forkDigraph.toSimpleGraphInclusive := by
    ext u v
    simp only [toSimpleGraphInclusive_adj_iff']
    fin_cases u <;> fin_cases v <;> simp
  have hsk_cm :
      chainDigraph.toSimpleGraphInclusive = midColliderDigraph.toSimpleGraphInclusive := by
    ext u v
    simp only [toSimpleGraphInclusive_adj_iff']
    fin_cases u <;> fin_cases v <;> simp
  have himm_cf :
      ∀ u w v : Fin 3, chainDigraph.IsImmorality u w v ↔ forkDigraph.IsImmorality u w v := by
    intro u w v
    simp only [isImmorality_iff, chainDigraph_adj, forkDigraph_adj]
    fin_cases u <;> fin_cases w <;> fin_cases v <;> simp
  have hmeq : chainDigraph.MarkovEquiv forkDigraph :=
    (isAcyclic_chainDigraph.markovEquiv_iff isAcyclic_forkDigraph).mpr ⟨hsk_cf, himm_cf⟩
  have hnmeq : ¬ chainDigraph.MarkovEquiv midColliderDigraph := by
    intro hme
    have himm := isAcyclic_chainDigraph.isImmorality_iff_of_markovEquiv
      isAcyclic_midColliderDigraph hme 0 1 2
    have hm : midColliderDigraph.IsImmorality 0 1 2 := by simp
    have hc := himm.mpr hm
    simp only [isImmorality_iff, chainDigraph_adj] at hc
    rcases hc with ⟨_, h01, h21, _, _⟩
    simp at h21
  exact ⟨hmeq, hnmeq, hsk_cm⟩

end Witnesses

end Digraph
