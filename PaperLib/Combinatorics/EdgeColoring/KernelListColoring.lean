module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.SimpleGraph.ImproperColoring

import Mathlib.Combinatorics.Hall.Finite

/-!
# Kernel-Perfect Digraphs, Galvin's Theorem, and Bipartite Edge List Coloring

This module develops kernel-perfect orientations of digraphs, the Bondy–Boppana–Siegel
list-coloring lemma, Galvin's deferred-acceptance kernel-perfection theorem for bipartite
line-graph orientations, the Borodin–Kostochka–Woodall ranking theorem via Hall's marriage
theorem, and the resulting list edge-coloring theorems for bipartite simple graphs (including
Galvin's proof of the List Coloring Conjecture and Kőnig's edge-coloring theorem
$\chi'(G) = \Delta(G)$).

Note on layering: proper list-coloring bridges target `SimpleGraph.IsImproperListColoring 0`,
`SimpleGraph.IsImproperChoosable 0`, and `SimpleGraph.improperListChromFunc 0` from the
lightweight, module under standard Lean axioms
`PaperLib.Combinatorics.SimpleGraph.ImproperColoring` rather
than `PlanarColoring` (which pulls in topology, geometry, and planar megatheorems); callers
importing `PlanarColoring` obtain `IsChoosable`/`listChromaticNumber` immediately via
`isChoosable_iff_isImproperChoosable_zero`.

## Main declarations

- **Kernel-perfect digraphs & Bondy–Boppana–Siegel (`Digraph`)**:
  `outNeighborsOn`, `outDegreeOn`, `outDegreeOn_sdiff_lt_of_adj`, `IsKernel`,
  `IsKernelPerfectOn`, `IsListColoringOn`, `IsListColorableOn`,
  `IsKernelPerfectOn.exists_isListColoringOn`,
  `IsKernelPerfectOn.exists_isListColoringOn_of_nonempty`,
  `IsKernelPerfectOn.exists_isListColoringOn_univ`.
- **Fibers, Galvin digraphs & Gale–Shapley (`Digraph`)**:
  `fiber`, `IsFiberInjectivePair`, `galvinDigraph`, `isKernelPerfectOn_galvinDigraph`,
  `outDegreeOn_galvinDigraph_le`, `outDegreeOn_galvinDigraph_eq`.
- **Borodin–Kostochka–Woodall ranking theorem (`Digraph`)**:
  `exists_rankings_sum_lt_max_fiber_card`.
- **Bipartite edge list coloring & Galvin's theorem (`SimpleGraph`)**:
  `exists_bipartite_edge_list_coloring`, `exists_bipartite_edge_list_coloring_univ`,
  `IsBipartiteWith.exists_edge_list_coloring_of_max_degree_le`,
  `IsBipartite.exists_edge_list_coloring_of_max_degree_le`,
  `IsBipartiteWith.exists_isImproperListColoring_zero_lineGraph_of_max_degree_le`,
  `IsBipartite.exists_isImproperListColoring_zero_lineGraph_of_max_degree_le`,
  `IsBipartite.isImproperChoosable_zero_lineGraph_maxDegree`,
  `IsBipartite.isImproperChoosable_zero_lineGraph_iff`,
  `IsBipartite.improperListChromFunc_zero_lineGraph_pos`,
  `IsBipartite.colorable_lineGraph_maxDegree`,
  `IsBipartite.chromaticNumber_lineGraph_eq_maxDegree`.
- **Non-vacuity, non-tautology & sharpness witnesses**:
  `Digraph.directedArcFinTwo`, `Digraph.not_exists_isKernel_directedCycleThree`, positive/negative
  witnesses on
  `Fin 2`, `Fin 3`, and `Fin 2 × Fin 2`, empty-alphabet and parallel-edge sharpness witnesses,
  exact evaluations on $K_{2,2}$, and non-bipartite sharpness on $K_3$.
-/

@[expose] public section

open Finset

namespace Digraph

/-! ### 1. Kernel-perfect digraphs and the Bondy–Boppana–Siegel lemma -/

section KernelBasic

variable {V α : Type*}

/-- The finite set of out-neighbors of `u` belonging to `S : Finset V` in `D : Digraph V`. -/
noncomputable def outNeighborsOn (D : Digraph V) (S : Finset V) (u : V) : Finset V :=
  (S.finite_toSet.subset (Set.sep_subset (S : Set V) (D.Adj u))).toFinset

/-- Definitional expansion of `Digraph.outNeighborsOn`. -/
lemma outNeighborsOn_def (D : Digraph V) (S : Finset V) (u : V) :
    D.outNeighborsOn S u =
      (S.finite_toSet.subset (Set.sep_subset (S : Set V) (D.Adj u))).toFinset := rfl

@[simp, grind =]
theorem mem_outNeighborsOn_iff {D : Digraph V} {S : Finset V} {u v : V} :
    v ∈ D.outNeighborsOn S u ↔ v ∈ S ∧ D.Adj u v := by simp [outNeighborsOn]

/-- When `D.Adj u` is decidable, `D.outNeighborsOn S u` coincides with `S.filter (D.Adj u)`. -/
theorem outNeighborsOn_eq_filter (D : Digraph V) (S : Finset V) (u : V) [DecidablePred (D.Adj u)] :
    D.outNeighborsOn S u = S.filter (D.Adj u) := by ext v; simp

@[simp]
theorem outNeighborsOn_empty (D : Digraph V) (u : V) : D.outNeighborsOn ∅ u = ∅ := by ext v; simp

/-- Out-neighbors inside `S` form a subset of `S`. -/
theorem outNeighborsOn_subset (D : Digraph V) (S : Finset V) (u : V) :
    D.outNeighborsOn S u ⊆ S := fun _ hv ↦ (mem_outNeighborsOn_iff.mp hv).1

/-- Monotonicity of `Digraph.outNeighborsOn` in the vertex subset. -/
theorem outNeighborsOn_mono (D : Digraph V) {T S : Finset V} (h : T ⊆ S) (u : V) :
    D.outNeighborsOn T u ⊆ D.outNeighborsOn S u := fun _ hv ↦
  mem_outNeighborsOn_iff.mpr ⟨h (mem_outNeighborsOn_iff.mp hv).1, (mem_outNeighborsOn_iff.mp hv).2⟩

/-- The number of out-neighbors of `u` inside `S : Finset V` in `D : Digraph V`. -/
noncomputable def outDegreeOn (D : Digraph V) (S : Finset V) (u : V) : ℕ :=
  (D.outNeighborsOn S u).card

/-- Definitional expansion of `Digraph.outDegreeOn`. -/
lemma outDegreeOn_def (D : Digraph V) (S : Finset V) (u : V) :
    D.outDegreeOn S u = (D.outNeighborsOn S u).card := rfl

@[simp]
theorem outDegreeOn_empty (D : Digraph V) (u : V) : D.outDegreeOn ∅ u = 0 := by
  simp [outDegreeOn_def]

/-- When `D.Adj u` is decidable, `outDegreeOn` equals `(S.filter (D.Adj u)).card`. -/
theorem outDegreeOn_eq_card_filter (D : Digraph V) (S : Finset V) (u : V)
    [DecidablePred (D.Adj u)] : D.outDegreeOn S u = (S.filter (D.Adj u)).card := by
  rw [outDegreeOn_def, outNeighborsOn_eq_filter]

/-- Monotonicity of `Digraph.outDegreeOn` in the vertex subset. -/
theorem outDegreeOn_mono (D : Digraph V) {T S : Finset V} (h : T ⊆ S) (u : V) :
    D.outDegreeOn T u ≤ D.outDegreeOn S u := Finset.card_le_card (D.outNeighborsOn_mono h u)

/-- Out-degree on `S` is at most `S.card`. -/
theorem outDegreeOn_le_card (D : Digraph V) (S : Finset V) (u : V) :
    D.outDegreeOn S u ≤ S.card := Finset.card_le_card (D.outNeighborsOn_subset S u)

/-- Removing `K` containing an out-neighbor `v ∈ S` of `u` strictly decreases `outDegreeOn`. -/
theorem outDegreeOn_sdiff_lt_of_adj [DecidableEq V] (D : Digraph V) {S K : Finset V} {u v : V}
    (hvS : v ∈ S) (hvK : v ∈ K) (hadj : D.Adj u v) :
    D.outDegreeOn (S \ K) u < D.outDegreeOn S u := by
  rw [outDegreeOn_def, outDegreeOn_def]
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨D.outNeighborsOn_mono sdiff_subset u, fun heq ↦ ?_⟩)
  have hv_mem : v ∈ D.outNeighborsOn S u := mem_outNeighborsOn_iff.mpr ⟨hvS, hadj⟩
  rw [← heq, mem_outNeighborsOn_iff, mem_sdiff] at hv_mem
  exact hv_mem.1.2 hvK

/-- A subset `K ⊆ S` is a *kernel* of `D` on `S` if `K` is independent in `D` and every vertex in
`S \ K` has an out-neighbor in `K`. -/
def IsKernel (D : Digraph V) (S K : Finset V) : Prop :=
  K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, ¬ D.Adj u v) ∧ ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.Adj u v

/-- Definitional expansion of `Digraph.IsKernel`. -/
theorem isKernel_def (D : Digraph V) (S K : Finset V) :
    D.IsKernel S K =
      (K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, ¬ D.Adj u v) ∧ ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.Adj u v) := rfl

@[simp, grind =]
theorem isKernel_iff {D : Digraph V} {S K : Finset V} :
    D.IsKernel S K ↔
      K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, ¬ D.Adj u v) ∧ ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.Adj u v := Iff.rfl

/-- The unique kernel of the empty set is the empty set. -/
theorem isKernel_empty_iff {D : Digraph V} {K : Finset V} : D.IsKernel ∅ K ↔ K = ∅ :=
  ⟨fun h ↦ subset_empty.mp h.1, fun h ↦ by subst h; exact ⟨Subset.rfl, by simp, by simp⟩⟩

/-- Every kernel of a nonempty subset `S` is nonempty. -/
theorem IsKernel.nonempty_of_nonempty {D : Digraph V} {S K : Finset V}
    (hK : D.IsKernel S K) (hS : S.Nonempty) : K.Nonempty := by
  obtain ⟨u, huS⟩ := hS
  by_cases huK : u ∈ K
  · exact ⟨u, huK⟩
  · obtain ⟨v, hvK, _⟩ := hK.2.2 u huS huK; exact ⟨v, hvK⟩

/-- A digraph `D` is *kernel-perfect on `S`* if every subset `T ⊆ S` admits a kernel. -/
def IsKernelPerfectOn (D : Digraph V) (S : Finset V) : Prop :=
  ∀ T ⊆ S, ∃ K : Finset V, D.IsKernel T K

/-- Definitional expansion of `Digraph.IsKernelPerfectOn`. -/
theorem isKernelPerfectOn_def (D : Digraph V) (S : Finset V) :
    D.IsKernelPerfectOn S = ∀ T ⊆ S, ∃ K : Finset V, D.IsKernel T K := rfl

@[simp, grind =]
theorem isKernelPerfectOn_iff {D : Digraph V} {S : Finset V} :
    D.IsKernelPerfectOn S ↔ ∀ T ⊆ S, ∃ K : Finset V, D.IsKernel T K := Iff.rfl

/-- Every digraph is vacuously kernel-perfect on the empty set. -/
theorem isKernelPerfectOn_empty (D : Digraph V) : D.IsKernelPerfectOn ∅ := fun _ hT ↦
  (subset_empty.mp hT) ▸ ⟨∅, isKernel_empty_iff.mpr rfl⟩

/-- Kernel-perfection is hereditary under taking subsets. -/
theorem IsKernelPerfectOn.mono {D : Digraph V} {S T : Finset V}
    (hD : D.IsKernelPerfectOn S) (hT : T ⊆ S) : D.IsKernelPerfectOn T :=
  fun U hU ↦ hD U (hU.trans hT)

/-- A map `c : V → α` is an *`L`-list coloring of `D` on `S`* if `c v ∈ L v` for all `v ∈ S` and
no arc inside `S` connects two vertices of the same color. -/
def IsListColoringOn (D : Digraph V) (S : Finset V) (L : V → Finset α) (c : V → α) : Prop :=
  (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, D.Adj u v → c u ≠ c v

/-- Definitional expansion of `Digraph.IsListColoringOn`. -/
theorem isListColoringOn_def (D : Digraph V) (S : Finset V) (L : V → Finset α) (c : V → α) :
    D.IsListColoringOn S L c =
      ((∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, D.Adj u v → c u ≠ c v) := rfl

@[simp, grind =]
theorem isListColoringOn_iff {D : Digraph V} {S : Finset V} {L : V → Finset α} {c : V → α} :
    D.IsListColoringOn S L c ↔
      (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, D.Adj u v → c u ≠ c v := Iff.rfl

/-- Restricting an `L`-list coloring to a subset `T ⊆ S`. -/
theorem IsListColoringOn.mono_set {D : Digraph V} {S T : Finset V} {L : V → Finset α} {c : V → α}
    (hc : D.IsListColoringOn S L c) (hT : T ⊆ S) : D.IsListColoringOn T L c :=
  ⟨fun v hv ↦ hc.1 v (hT hv), fun u hu v hv hadj ↦ hc.2 u (hT hu) v (hT hv) hadj⟩

/-- Enlarging the color lists preserves `Digraph.IsListColoringOn`. -/
theorem IsListColoringOn.mono_list {D : Digraph V} {S : Finset V} {L₁ L₂ : V → Finset α}
    {c : V → α} (hc : D.IsListColoringOn S L₁ c) (hL : ∀ v ∈ S, L₁ v ⊆ L₂ v) :
    D.IsListColoringOn S L₂ c := ⟨fun v hv ↦ hL v hv (hc.1 v hv), hc.2⟩

/-- A digraph `D` is *`L`-list-colorable on `S`* if it admits an `L`-list coloring on `S`. -/
def IsListColorableOn (D : Digraph V) (S : Finset V) (L : V → Finset α) : Prop :=
  ∃ c : V → α, D.IsListColoringOn S L c

/-- Definitional expansion of `Digraph.IsListColorableOn`. -/
theorem isListColorableOn_def (D : Digraph V) (S : Finset V) (L : V → Finset α) :
    D.IsListColorableOn S L = ∃ c : V → α, D.IsListColoringOn S L c := rfl

@[simp, grind =]
theorem isListColorableOn_iff {D : Digraph V} {S : Finset V} {L : V → Finset α} :
    D.IsListColorableOn S L ↔ ∃ c : V → α, D.IsListColoringOn S L c := Iff.rfl

/-- On the empty set, any digraph is list-colorable whenever the palette type `α` is nonempty. -/
theorem isListColorableOn_empty [Nonempty α] (D : Digraph V) (L : V → Finset α) :
    D.IsListColorableOn ∅ L := ⟨fun _ ↦ Classical.arbitrary α, by simp⟩

/-- **Bondy–Boppana–Siegel Theorem**: if `D` is kernel-perfect on `S` and every vertex `v ∈ S` has
strictly more available colors than out-neighbors in `S`, then `D` admits an `L`-list coloring on
`S`. Requires `[Nonempty α]` for the degenerate empty-set case `S = ∅` when `V` is nonempty. -/
theorem IsKernelPerfectOn.exists_isListColoringOn [Nonempty α] {D : Digraph V} {S : Finset V}
    {L : V → Finset α} (hkp : D.IsKernelPerfectOn S)
    (hdeg : ∀ v ∈ S, D.outDegreeOn S v < (L v).card) : D.IsListColorableOn S L := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S L with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact isListColorableOn_empty D L
    · obtain ⟨a, ha⟩ :=
        Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (hdeg v₀ hv₀))
      let T : Finset V := S.filter (fun v ↦ a ∈ L v)
      have hTS : T ⊆ S := filter_subset _ _
      obtain ⟨K, hK⟩ := hkp T hTS
      have hK_ne : K.Nonempty := hK.nonempty_of_nonempty ⟨v₀, mem_filter.mpr ⟨hv₀, ha⟩⟩
      have hKS : K ⊆ S := hK.1.trans hTS
      have hcard_lt : (S \ K).card < n := by
        rw [← hn, card_sdiff_of_subset hKS]
        exact Nat.sub_lt (card_pos.mpr ⟨v₀, hv₀⟩) (card_pos.mpr hK_ne)
      let L' : V → Finset α := fun v ↦ (L v).erase a
      have hdeg' : ∀ v ∈ S \ K, D.outDegreeOn (S \ K) v < (L' v).card := by
        intro v hv
        obtain ⟨hvS, hvK⟩ := mem_sdiff.mp hv
        by_cases haL : a ∈ L v
        · obtain ⟨w, hwK, hadj⟩ := hK.2.2 v (mem_filter.mpr ⟨hvS, haL⟩) hvK
          have hlt := D.outDegreeOn_sdiff_lt_of_adj (hKS hwK) hwK hadj
          have hcardL' : (L' v).card = (L v).card - 1 := card_erase_of_mem haL
          have hdv := hdeg v hvS
          omega
        · rw [show (L' v).card = (L v).card by simp [L', erase_eq_of_notMem haL]]
          exact lt_of_le_of_lt (D.outDegreeOn_mono sdiff_subset v) (hdeg v hvS)
      obtain ⟨c', hc'L, hc'adj⟩ := ih (S \ K).card hcard_lt (hkp.mono sdiff_subset) hdeg' rfl
      refine ⟨fun v ↦ if v ∈ K then a else c' v, fun v hvS ↦ ?_, fun u huS v hvS hadj ↦ ?_⟩
      · by_cases hvK : v ∈ K
        · simp only [hvK, ↓reduceIte]; exact (mem_filter.mp (hK.1 hvK)).2
        · simp only [hvK, ↓reduceIte]
          exact erase_subset a (L v) (hc'L v (mem_sdiff.mpr ⟨hvS, hvK⟩))
      · by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
        · exact False.elim (hK.2.1 u huK v hvK hadj)
        · simp only [huK, hvK, ↓reduceIte]
          exact (mem_erase.mp (hc'L v (mem_sdiff.mpr ⟨hvS, hvK⟩))).1.symm
        · simp only [huK, hvK, ↓reduceIte]
          exact (mem_erase.mp (hc'L u (mem_sdiff.mpr ⟨huS, huK⟩))).1
        · simp only [huK, hvK, ↓reduceIte]
          exact hc'adj u (mem_sdiff.mpr ⟨huS, huK⟩) v (mem_sdiff.mpr ⟨hvS, hvK⟩) hadj

/-- **Bondy–Boppana–Siegel Theorem (nonempty subset)**: on a nonempty `S`, the degree condition
automatically guarantees `Nonempty α`, so no explicit `[Nonempty α]` hypothesis is needed. -/
theorem IsKernelPerfectOn.exists_isListColoringOn_of_nonempty {D : Digraph V} {S : Finset V}
    {L : V → Finset α} (hS : S.Nonempty) (hkp : D.IsKernelPerfectOn S)
    (hdeg : ∀ v ∈ S, D.outDegreeOn S v < (L v).card) : D.IsListColorableOn S L := by
  obtain ⟨v₀, hv₀⟩ := hS
  obtain ⟨a, _⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (hdeg v₀ hv₀))
  have : Nonempty α := ⟨a⟩
  exact hkp.exists_isListColoringOn hdeg

/-- **Bondy–Boppana–Siegel Theorem (full finite vertex type)**: on `S = Finset.univ`, no
`[Nonempty α]` hypothesis is needed, as empty `V` is handled by `isEmptyElim`. -/
theorem IsKernelPerfectOn.exists_isListColoringOn_univ [Fintype V] {D : Digraph V}
    {L : V → Finset α} (hkp : D.IsKernelPerfectOn Finset.univ)
    (hdeg : ∀ v : V, D.outDegreeOn Finset.univ v < (L v).card) :
    D.IsListColorableOn Finset.univ L := by
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨isEmptyElim, fun v _ ↦ isEmptyElim v, fun u _ ↦ isEmptyElim u⟩
  | inr _ => exact hkp.exists_isListColoringOn_of_nonempty univ_nonempty fun v _ ↦ hdeg v

end KernelBasic

/-! ### 2. Fibers, Galvin digraphs, and Gale–Shapley kernel-perfection -/

section GalvinGaleShapley

variable {E X Y : Type*}

/-- The fiber of `p : E → X` over `a : X` restricted to `S : Finset E`, without requiring
`[DecidableEq X]`. -/
noncomputable def fiber (S : Finset E) (p : E → X) (a : X) : Finset E :=
  (S.finite_toSet.subset (Set.sep_subset (S : Set E) (fun e ↦ p e = a))).toFinset

/-- Definitional expansion of `Digraph.fiber`. -/
lemma fiber_def (S : Finset E) (p : E → X) (a : X) :
    fiber S p a =
      (S.finite_toSet.subset (Set.sep_subset (S : Set E) (fun e ↦ p e = a))).toFinset := rfl

@[simp, grind =]
theorem mem_fiber_iff {S : Finset E} {p : E → X} {a : X} {e : E} :
    e ∈ fiber S p a ↔ e ∈ S ∧ p e = a := by simp [fiber]

/-- When `X` has decidable equality, `fiber S p a` coincides with `S.filter (p · = a)`. -/
theorem fiber_eq_filter [DecidableEq X] (S : Finset E) (p : E → X) (a : X) :
    fiber S p a = S.filter (fun e ↦ p e = a) := by ext e; simp

@[simp]
theorem fiber_empty (p : E → X) (a : X) : fiber (∅ : Finset E) p a = ∅ := by ext e; simp

/-- Every fiber of `p` restricted to `S` is a subset of `S`. -/
theorem fiber_subset (S : Finset E) (p : E → X) (a : X) : fiber S p a ⊆ S :=
  fun _ he ↦ (mem_fiber_iff.mp he).1

/-- Monotonicity of `Digraph.fiber` in the underlying set. -/
theorem fiber_mono {T S : Finset E} (h : T ⊆ S) (p : E → X) (a : X) :
    fiber T p a ⊆ fiber S p a := fun _ he ↦
  mem_fiber_iff.mpr ⟨h (mem_fiber_iff.mp he).1, (mem_fiber_iff.mp he).2⟩

/-- Monotonicity of fiber cardinality in the underlying set. -/
theorem card_fiber_mono {T S : Finset E} (h : T ⊆ S) (p : E → X) (a : X) :
    (fiber T p a).card ≤ (fiber S p a).card := Finset.card_le_card (fiber_mono h p a)

/-- Two maps `p : E → X` and `q : E → Y` form a *fiber-injective pair* on `S` if `(p, q)` is
injective on `S` (no two distinct elements of `S` share both `p`- and `q`-images). -/
def IsFiberInjectivePair (S : Finset E) (p : E → X) (q : E → Y) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → q e₁ = q e₂ → e₁ = e₂

/-- Definitional expansion of `Digraph.IsFiberInjectivePair`. -/
theorem isFiberInjectivePair_def (S : Finset E) (p : E → X) (q : E → Y) :
    IsFiberInjectivePair S p q =
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → q e₁ = q e₂ → e₁ = e₂) := rfl

@[simp, grind =]
theorem isFiberInjectivePair_iff {S : Finset E} {p : E → X} {q : E → Y} :
    IsFiberInjectivePair S p q ↔
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → q e₁ = q e₂ → e₁ = e₂ := Iff.rfl

/-- On the empty set, every pair of maps is vacuously fiber-injective. -/
theorem isFiberInjectivePair_empty (p : E → X) (q : E → Y) :
    IsFiberInjectivePair (∅ : Finset E) p q := fun _ he₁ ↦ by simp at he₁

/-- Restriction of `IsFiberInjectivePair` to a subset `T ⊆ S`. -/
theorem IsFiberInjectivePair.mono {S T : Finset E} {p : E → X} {q : E → Y}
    (h : IsFiberInjectivePair S p q) (hT : T ⊆ S) : IsFiberInjectivePair T p q :=
  fun e₁ he₁ e₂ he₂ ↦ h e₁ (hT he₁) e₂ (hT he₂)

/-- The *Galvin digraph* on `E` determined by endpoint projections `p : E → X`, `q : E → Y` and
natural-number rankings `r₁, r₂ : E → ℕ`: within each `p`-fiber arcs point toward strictly smaller
`r₁`, and within each `q`-fiber arcs point toward strictly smaller `r₂`. -/
def galvinDigraph (p : E → X) (q : E → Y) (r₁ r₂ : E → ℕ) : Digraph E where
  Adj e e' := e ≠ e' ∧ ((p e = p e' ∧ r₁ e' < r₁ e) ∨ (q e = q e' ∧ r₂ e' < r₂ e))

/-- Definitional expansion of `Digraph.galvinDigraph`. -/
lemma galvinDigraph_def (p : E → X) (q : E → Y) (r₁ r₂ : E → ℕ) :
    galvinDigraph p q r₁ r₂ =
      ⟨fun e e' ↦ e ≠ e' ∧ ((p e = p e' ∧ r₁ e' < r₁ e) ∨ (q e = q e' ∧ r₂ e' < r₂ e))⟩ := rfl

@[simp, grind =]
theorem galvinDigraph_adj (p : E → X) (q : E → Y) (r₁ r₂ : E → ℕ) (e e' : E) :
    (galvinDigraph p q r₁ r₂).Adj e e' ↔
      e ≠ e' ∧ ((p e = p e' ∧ r₁ e' < r₁ e) ∨ (q e = q e' ∧ r₂ e' < r₂ e)) := Iff.rfl

/-- `galvinDigraph` has no self-loops. -/
theorem galvinDigraph_irrefl (p : E → X) (q : E → Y) (r₁ r₂ : E → ℕ) (e : E) :
    ¬ (galvinDigraph p q r₁ r₂).Adj e e := fun h ↦ h.1 rfl

private noncomputable def fiberMins (f : E → X) (r : E → ℕ) (A : Finset E) : Finset E :=
  (A.finite_toSet.subset
    (Set.sep_subset (A : Set E) (fun e ↦ ∀ e' ∈ A, f e' = f e → r e ≤ r e'))).toFinset

private lemma mem_fiberMins_iff {f : E → X} {r : E → ℕ} {A : Finset E} {e : E} :
    e ∈ fiberMins f r A ↔ e ∈ A ∧ ∀ e' ∈ A, f e' = f e → r e ≤ r e' := by simp [fiberMins]

private lemma exists_mem_fiberMins {A : Finset E} {f : E → X} {r : E → ℕ} {e : E} (he : e ∈ A) :
    ∃ e' ∈ fiberMins f r A, f e' = f e ∧ r e' ≤ r e := by
  obtain ⟨e', he'mem, he'min⟩ :=
    Finset.exists_min_image (fiber A f (f e)) r ⟨e, mem_fiber_iff.mpr ⟨he, rfl⟩⟩
  obtain ⟨he'A, hfe'⟩ := mem_fiber_iff.mp he'mem
  exact ⟨e', mem_fiberMins_iff.mpr ⟨he'A, fun e'' he'' hfe'' ↦
    he'min e'' (mem_fiber_iff.mpr ⟨he'', hfe''.trans hfe'⟩)⟩, hfe',
    he'min e (mem_fiber_iff.mpr ⟨he, rfl⟩)⟩

/-- **Galvin's Kernel-Perfection Lemma (via Gale–Shapley deferred acceptance)**: whenever `r₁` is
injective on each `p`-fiber in `S` and `r₂` is injective on each `q`-fiber in `S`, the digraph
`galvinDigraph p q r₁ r₂` is kernel-perfect on `S`. Holds even for bipartite multigraphs without
`IsFiberInjectivePair S p q`. -/
theorem isKernelPerfectOn_galvinDigraph {S : Finset E} {p : E → X} {q : E → Y} {r₁ r₂ : E → ℕ}
    (hr₁ : ∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → r₁ e₁ = r₁ e₂ → e₁ = e₂)
    (hr₂ : ∀ e₁ ∈ S, ∀ e₂ ∈ S, q e₁ = q e₂ → r₂ e₁ = r₂ e₂ → e₁ = e₂) :
    (galvinDigraph p q r₁ r₂).IsKernelPerfectOn S := by
  classical
  intro T hTS
  have hclaim : ∀ n (avail : Finset E), avail.card = n → avail ⊆ T →
      (∀ e ∈ T, e ∉ avail → ∃ e' ∈ fiberMins p r₁ avail, q e' = q e ∧ r₂ e' < r₂ e) →
      ∃ K : Finset E, (galvinDigraph p q r₁ r₂).IsKernel T K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro avail hcard havailT hinv
      let P := fiberMins p r₁ avail
      let H := fiberMins q r₂ P
      let R := P \ H
      have hPsub : P ⊆ avail := fun _ hx ↦ (mem_fiberMins_iff.mp hx).1
      have hHsub : H ⊆ P := fun _ hx ↦ (mem_fiberMins_iff.mp hx).1
      have hRsub : R ⊆ avail := sdiff_subset.trans hPsub
      by_cases hR : R = ∅
      · have hPH : P = H := Subset.antisymm (fun x hx ↦ by
          by_contra hxH; exact Finset.notMem_empty x (hR ▸ mem_sdiff.mpr ⟨hx, hxH⟩)) hHsub
        refine ⟨P, hPsub.trans havailT, fun e₁ he₁ e₂ he₂ hadj ↦ ?_, fun e heT heP ↦ ?_⟩
        · obtain ⟨_, ⟨hp, hlt⟩ | ⟨hq, hlt⟩⟩ := (galvinDigraph_adj p q r₁ r₂ e₁ e₂).mp hadj
          · have hle := (mem_fiberMins_iff.mp he₁).2 e₂ (hPsub he₂) hp.symm; omega
          · have hle := (mem_fiberMins_iff.mp (hPH ▸ he₁)).2 e₂ he₂ hq.symm; omega
        · by_cases heA : e ∈ avail
          · obtain ⟨e', he'P, hpe', hle⟩ := exists_mem_fiberMins (f := p) (r := r₁) heA
            have hne : e ≠ e' := fun h ↦ heP (h ▸ he'P)
            have hne_r : r₁ e' ≠ r₁ e := fun heq ↦
              hne (hr₁ e (hTS heT) e' (hTS (havailT (hPsub he'P))) hpe'.symm heq.symm)
            exact ⟨e', he'P, (galvinDigraph_adj p q r₁ r₂ e e').mpr
              ⟨hne, Or.inl ⟨hpe'.symm, by omega⟩⟩⟩
          · obtain ⟨e', he'P, hqe', hlt⟩ := hinv e heT heA
            exact ⟨e', he'P, (galvinDigraph_adj p q r₁ r₂ e e').mpr
              ⟨fun h ↦ heA (h ▸ hPsub he'P), Or.inr ⟨hqe'.symm, hlt⟩⟩⟩
      · have hRne : R.Nonempty := ne_empty_iff_nonempty.mp hR
        let avail' := avail \ R
        have hlt : avail'.card < n := by
          rw [← hcard, card_sdiff_of_subset hRsub]
          exact Nat.sub_lt (card_pos.mpr (hRne.mono hRsub)) (card_pos.mpr hRne)
        have hH_in_P' : H ⊆ fiberMins p r₁ avail' := fun x hxH ↦ mem_fiberMins_iff.mpr
          ⟨mem_sdiff.mpr ⟨hPsub (hHsub hxH), fun hxR ↦ (mem_sdiff.mp hxR).2 hxH⟩,
            fun y hy hp ↦ (mem_fiberMins_iff.mp (hHsub hxH)).2 y (sdiff_subset hy) hp⟩
        refine ih avail'.card hlt avail' rfl (sdiff_subset.trans havailT) fun e heT heA' ↦ ?_
        by_cases heA : e ∈ avail
        · have heR : e ∈ R := by
            by_contra heR; exact heA' (mem_sdiff.mpr ⟨heA, heR⟩)
          obtain ⟨heP, heH⟩ := mem_sdiff.mp heR
          obtain ⟨e', he'H, hqe', hle⟩ := exists_mem_fiberMins (f := q) (r := r₂) heP
          have hne : e' ≠ e := fun h ↦ heH (h ▸ he'H)
          have hne_r : r₂ e' ≠ r₂ e := fun heq ↦
            hne (hr₂ e' (hTS (havailT (hPsub (hHsub he'H)))) e (hTS heT) hqe' heq)
          exact ⟨e', hH_in_P' he'H, hqe', by omega⟩
        · obtain ⟨e₁, he₁P, hqe₁, hlt₁⟩ := hinv e heT heA
          obtain ⟨e₂, he₂H, hqe₂, hle₂⟩ := exists_mem_fiberMins (f := q) (r := r₂) he₁P
          exact ⟨e₂, hH_in_P' he₂H, hqe₂.trans hqe₁, lt_of_le_of_lt hle₂ hlt₁⟩
  exact hclaim T.card T rfl Subset.rfl fun _ he hne ↦ False.elim (hne he)

private lemma card_fiber_lt_le {S : Finset E} {p : E → X} {r : E → ℕ}
    (hr_inj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → r e₁ = r e₂ → e₁ = e₂) (e : E) :
    ((fiber S p (p e)).filter (fun e' ↦ r e' < r e)).card ≤ r e := by
  classical
  let F := (fiber S p (p e)).filter (fun e' ↦ r e' < r e)
  have hinj : Set.InjOn r F := fun e₁ he₁ e₂ he₂ heq ↦ by
    have h₁ := mem_fiber_iff.mp (mem_filter.mp he₁).1
    have h₂ := mem_fiber_iff.mp (mem_filter.mp he₂).1
    exact hr_inj e₁ h₁.1 e₂ h₂.1 (h₁.2.trans h₂.2.symm) heq
  have hsub : F.image r ⊆ Finset.range (r e) := fun k hk ↦ by
    obtain ⟨e', he'F, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (mem_filter.mp he'F).2
  calc
    F.card = (F.image r).card := (card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (r e)).card := Finset.card_le_card hsub
    _ = r e := card_range (r e)

private lemma card_fiber_lt_eq {S : Finset E} {p : E → X} {r : E → ℕ}
    (hr_inj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → r e₁ = r e₂ → e₁ = e₂)
    (hr_lt : ∀ e ∈ S, r e < (fiber S p (p e)).card) {e : E} (he : e ∈ S) :
    ((fiber S p (p e)).filter (fun e' ↦ r e' < r e)).card = r e := by
  classical
  let A := fiber S p (p e)
  have hinjA : Set.InjOn r A := fun e₁ he₁ e₂ he₂ heq ↦ by
    have h₁ := mem_fiber_iff.mp he₁
    have h₂ := mem_fiber_iff.mp he₂
    exact hr_inj e₁ h₁.1 e₂ h₂.1 (h₁.2.trans h₂.2.symm) heq
  have himg_eq : A.image r = Finset.range A.card := eq_of_subset_of_card_le
    (fun k hk ↦ by
      obtain ⟨e', he'A, rfl⟩ := mem_image.mp hk
      obtain ⟨he'S, hpe'⟩ := mem_fiber_iff.mp he'A
      have hlt := hr_lt e' he'S
      rw [hpe'] at hlt
      exact mem_range.mpr hlt)
    (by rw [card_image_of_injOn hinjA, card_range])
  let F := A.filter (fun e' ↦ r e' < r e)
  have hFimg : F.image r = Finset.range (r e) := by
    ext k
    simp only [mem_image, mem_filter, mem_range, F]
    refine ⟨fun ⟨_, ⟨_, hlt⟩, heq⟩ ↦ heq ▸ hlt, fun hk ↦ ?_⟩
    have hkA : k ∈ A.image r := himg_eq ▸ mem_range.mpr (lt_trans hk (hr_lt e he))
    obtain ⟨e', he'A, rfl⟩ := mem_image.mp hkA
    exact ⟨e', ⟨he'A, hk⟩, rfl⟩
  rw [← card_image_of_injOn (hinjA.mono (filter_subset _ _)), hFimg, card_range]

/-- Out-degree upper bound in `galvinDigraph`: whenever `r₁` is injective on each `p`-fiber in `S`
and `r₂` is injective on each `q`-fiber in `S`, every `e : E` has
`outDegreeOn S e ≤ r₁ e + r₂ e`. Holds even for multigraphs without `IsFiberInjectivePair`. -/
theorem outDegreeOn_galvinDigraph_le {S : Finset E} {p : E → X} {q : E → Y} {r₁ r₂ : E → ℕ}
    (hr₁ : ∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → r₁ e₁ = r₁ e₂ → e₁ = e₂)
    (hr₂ : ∀ e₁ ∈ S, ∀ e₂ ∈ S, q e₁ = q e₂ → r₂ e₁ = r₂ e₂ → e₁ = e₂)
    (e : E) : (galvinDigraph p q r₁ r₂).outDegreeOn S e ≤ r₁ e + r₂ e := by
  classical
  let F₁ := (fiber S p (p e)).filter (fun e' ↦ r₁ e' < r₁ e)
  let F₂ := (fiber S q (q e)).filter (fun e' ↦ r₂ e' < r₂ e)
  have hsub : (galvinDigraph p q r₁ r₂).outNeighborsOn S e ⊆ F₁ ∪ F₂ := fun e' he' ↦ by
    obtain ⟨he'S, _, ⟨hp, hlt⟩ | ⟨hq, hlt⟩⟩ := mem_outNeighborsOn_iff.mp he'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_fiber_iff.mpr ⟨he'S, hp.symm⟩, hlt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_fiber_iff.mpr ⟨he'S, hq.symm⟩, hlt⟩)
  calc
    (galvinDigraph p q r₁ r₂).outDegreeOn S e ≤ (F₁ ∪ F₂).card := Finset.card_le_card hsub
    _ ≤ F₁.card + F₂.card := card_union_le F₁ F₂
    _ ≤ r₁ e + r₂ e := Nat.add_le_add (card_fiber_lt_le hr₁ e) (card_fiber_lt_le hr₂ e)

/-- Exact out-degree formula in `galvinDigraph`: under `IsFiberInjectivePair S p q`, if `r₁` and
`r₂` map every `p`-fiber and `q`-fiber bijectively onto `Finset.range card`, then
`(galvinDigraph p q r₁ r₂).outDegreeOn S e = r₁ e + r₂ e` for every `e ∈ S`. -/
theorem outDegreeOn_galvinDigraph_eq {S : Finset E} {p : E → X} {q : E → Y} {r₁ r₂ : E → ℕ}
    (hpair : IsFiberInjectivePair S p q)
    (hr₁_inj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → r₁ e₁ = r₁ e₂ → e₁ = e₂)
    (hr₁_lt : ∀ e ∈ S, r₁ e < (fiber S p (p e)).card)
    (hr₂_inj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, q e₁ = q e₂ → r₂ e₁ = r₂ e₂ → e₁ = e₂)
    (hr₂_lt : ∀ e ∈ S, r₂ e < (fiber S q (q e)).card)
    {e : E} (he : e ∈ S) : (galvinDigraph p q r₁ r₂).outDegreeOn S e = r₁ e + r₂ e := by
  classical
  let F₁ := (fiber S p (p e)).filter (fun e' ↦ r₁ e' < r₁ e)
  let F₂ := (fiber S q (q e)).filter (fun e' ↦ r₂ e' < r₂ e)
  have heq : (galvinDigraph p q r₁ r₂).outNeighborsOn S e = F₁ ∪ F₂ := by
    ext e'
    simp only [mem_outNeighborsOn_iff, galvinDigraph_adj, mem_union, mem_filter, mem_fiber_iff,
      F₁, F₂]
    constructor
    · rintro ⟨he'S, _, ⟨hp, hlt⟩ | ⟨hq, hlt⟩⟩
      · exact Or.inl ⟨⟨he'S, hp.symm⟩, hlt⟩
      · exact Or.inr ⟨⟨he'S, hq.symm⟩, hlt⟩
    · rintro (⟨⟨he'S, hp⟩, hlt⟩ | ⟨⟨he'S, hq⟩, hlt⟩)
      · exact ⟨he'S, fun h ↦ by subst h; exact lt_irrefl _ hlt, Or.inl ⟨hp.symm, hlt⟩⟩
      · exact ⟨he'S, fun h ↦ by subst h; exact lt_irrefl _ hlt, Or.inr ⟨hq.symm, hlt⟩⟩
  have hdisj : Disjoint F₁ F₂ := disjoint_left.mpr fun e' he'₁ he'₂ ↦ by
    obtain ⟨he'F₁, hlt₁⟩ := mem_filter.mp he'₁
    obtain ⟨he'S, hp⟩ := mem_fiber_iff.mp he'F₁
    obtain ⟨_, hq⟩ := mem_fiber_iff.mp (mem_filter.mp he'₂).1
    have heeq : e' = e := hpair e' he'S e he hp hq
    subst heeq; exact lt_irrefl _ hlt₁
  rw [outDegreeOn_def, heq, card_union_of_disjoint hdisj,
    card_fiber_lt_eq hr₁_inj hr₁_lt he, card_fiber_lt_eq hr₂_inj hr₂_lt he]

end GalvinGaleShapley

/-! ### 3. Borodin–Kostochka–Woodall ranking theorem -/

section Rankings

variable {E X Y : Type*}

private lemma card_fiber_eq_sdiff_add [DecidableEq E] [DecidableEq X]
    {S M : Finset E} {p : E → X} (hMS : M ⊆ S) (hpM : Set.InjOn p M) (a : X) :
    (fiber S p a).card = (fiber (S \ M) p a).card + if a ∈ M.image p then 1 else 0 := by
  have hunion : fiber S p a = fiber (S \ M) p a ∪ fiber M p a := by
    ext e; simp only [mem_fiber_iff, mem_union, mem_sdiff]
    refine ⟨fun ⟨heS, hp⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases heM : e ∈ M
      · exact Or.inr ⟨heM, hp⟩
      · exact Or.inl ⟨⟨heS, heM⟩, hp⟩
    · rcases h with ⟨⟨heS, _⟩, hp⟩ | ⟨heM, hp⟩
      · exact ⟨heS, hp⟩
      · exact ⟨hMS heM, hp⟩
  have hdisj : Disjoint (fiber (S \ M) p a) (fiber M p a) := disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_sdiff.mp (mem_fiber_iff.mp h₁).1).2 (mem_fiber_iff.mp h₂).1
  rw [hunion, card_union_of_disjoint hdisj]; congr 1
  by_cases ha : a ∈ M.image p
  · simp only [ha, ↓reduceIte]
    obtain ⟨e₀, he₀M, rfl⟩ := mem_image.mp ha
    have hsing : fiber M p (p e₀) = {e₀} := by
      ext e; simp only [mem_fiber_iff, mem_singleton]
      exact ⟨fun ⟨heM, hpe⟩ ↦ hpM heM he₀M hpe, fun h ↦ by subst h; exact ⟨he₀M, rfl⟩⟩
    rw [hsing, card_singleton]
  · simp only [ha, ↓reduceIte]
    have hemp : fiber M p a = ∅ := by
      ext e; simp only [mem_fiber_iff, notMem_empty, iff_false, not_and]
      exact fun heM hpe ↦ ha (mem_image.mpr ⟨e, heM, hpe⟩)
    rw [hemp, card_empty]

private lemma extend_rankings_of_matching [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    {S M : Finset E} {p : E → X} {q : E → Y} {r'₁ r'₂ : E → ℕ}
    (hMS : M ⊆ S) (hpM : Set.InjOn p M) (hqM : Set.InjOn q M)
    (hsat : ∀ e ∈ S, q e ∈ M.image q → p e ∈ M.image p)
    (hr'₁_inj : ∀ e₁ ∈ S \ M, ∀ e₂ ∈ S \ M, p e₁ = p e₂ → r'₁ e₁ = r'₁ e₂ → e₁ = e₂)
    (hr'₁_lt : ∀ e ∈ S \ M, r'₁ e < (fiber (S \ M) p (p e)).card)
    (hr'₂_inj : ∀ e₁ ∈ S \ M, ∀ e₂ ∈ S \ M, q e₁ = q e₂ → r'₂ e₁ = r'₂ e₂ → e₁ = e₂)
    (hr'₂_lt : ∀ e ∈ S \ M, r'₂ e < (fiber (S \ M) q (q e)).card)
    (hsum' : ∀ e ∈ S \ M,
      r'₁ e + r'₂ e < max (fiber (S \ M) p (p e)).card (fiber (S \ M) q (q e)).card) :
    ∃ r₁ r₂ : E → ℕ,
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → r₁ e₁ = r₁ e₂ → e₁ = e₂) ∧
      (∀ e ∈ S, r₁ e < (fiber S p (p e)).card) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, q e₁ = q e₂ → r₂ e₁ = r₂ e₂ → e₁ = e₂) ∧
      (∀ e ∈ S, r₂ e < (fiber S q (q e)).card) ∧
      (∀ e ∈ S, r₁ e + r₂ e < max (fiber S p (p e)).card (fiber S q (q e)).card) := by
  let r₁ : E → ℕ := fun e ↦ if e ∈ M then (fiber (S \ M) p (p e)).card else r'₁ e
  let r₂ : E → ℕ := fun e ↦ if e ∈ M then 0 else r'₂ e + if q e ∈ M.image q then 1 else 0
  refine ⟨r₁, r₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hp heq
    by_cases h₁ : e₁ ∈ M <;> by_cases h₂ : e₂ ∈ M
    · exact hpM h₁ h₂ hp
    · have hlt := hr'₁_lt e₂ (mem_sdiff.mpr ⟨he₂, h₂⟩)
      simp only [r₁, h₁, h₂, ↓reduceIte] at heq; rw [hp] at heq; omega
    · have hlt := hr'₁_lt e₁ (mem_sdiff.mpr ⟨he₁, h₁⟩)
      simp only [r₁, h₁, h₂, ↓reduceIte] at heq; rw [← hp] at heq; omega
    · simp only [r₁, h₁, h₂, ↓reduceIte] at heq
      exact hr'₁_inj e₁ (mem_sdiff.mpr ⟨he₁, h₁⟩) e₂ (mem_sdiff.mpr ⟨he₂, h₂⟩) hp heq
  · intro e he
    have hcard := card_fiber_eq_sdiff_add hMS hpM (p e)
    by_cases heM : e ∈ M
    · have hmem : p e ∈ M.image p := mem_image_of_mem p heM
      simp only [r₁, heM, ↓reduceIte]; simp only [hmem, ↓reduceIte] at hcard; omega
    · have := hr'₁_lt e (mem_sdiff.mpr ⟨he, heM⟩); simp only [r₁, heM, ↓reduceIte]; omega
  · intro e₁ he₁ e₂ he₂ hq heq
    by_cases h₁ : e₁ ∈ M <;> by_cases h₂ : e₂ ∈ M
    · exact hqM h₁ h₂ hq
    · have hmem : q e₂ ∈ M.image q := hq ▸ mem_image_of_mem q h₁
      simp only [r₂, h₁, h₂, ↓reduceIte, hmem] at heq; omega
    · have hmem : q e₁ ∈ M.image q := hq.symm ▸ mem_image_of_mem q h₂
      simp only [r₂, h₁, h₂, ↓reduceIte, hmem] at heq; omega
    · simp only [r₂, h₁, h₂, ↓reduceIte, hq] at heq
      exact hr'₂_inj e₁ (mem_sdiff.mpr ⟨he₁, h₁⟩) e₂ (mem_sdiff.mpr ⟨he₂, h₂⟩) hq (by omega)
  · intro e he
    have hcard := card_fiber_eq_sdiff_add hMS hqM (q e)
    by_cases heM : e ∈ M
    · have hmem : q e ∈ M.image q := mem_image_of_mem q heM
      simp only [r₂, heM, ↓reduceIte]; simp only [hmem, ↓reduceIte] at hcard; omega
    · have := hr'₂_lt e (mem_sdiff.mpr ⟨he, heM⟩)
      by_cases hqM' : q e ∈ M.image q <;>
        simp only [r₂, heM, hqM', ↓reduceIte] at hcard ⊢ <;> omega
  · intro e he
    have hcp := card_fiber_eq_sdiff_add hMS hpM (p e)
    have hcq := card_fiber_eq_sdiff_add hMS hqM (q e)
    by_cases heM : e ∈ M
    · have hmem : p e ∈ M.image p := mem_image_of_mem p heM
      simp only [r₁, r₂, heM, ↓reduceIte, add_zero]; simp only [hmem, ↓reduceIte] at hcp; omega
    · have hs := hsum' e (mem_sdiff.mpr ⟨he, heM⟩)
      by_cases hqM' : q e ∈ M.image q
      · have hpM' : p e ∈ M.image p := hsat e he hqM'
        simp only [r₁, r₂, heM, hqM', ↓reduceIte]
        simp only [hpM', ↓reduceIte] at hcp; simp only [hqM', ↓reduceIte] at hcq; omega
      · simp only [r₁, r₂, heM, hqM', ↓reduceIte, add_zero]; omega

private lemma exists_matching_of_hall [DecidableEq X] [DecidableEq Y]
    {S : Finset E} {p : E → X} {q : E → Y} {A : Finset X} (hAne : A.Nonempty)
    {f : A → Y} (hfinj : Function.Injective f) (hf : ∀ a : A, f a ∈ (fiber S p a.val).image q) :
    ∃ M ⊆ S, M.Nonempty ∧ Set.InjOn p M ∧ Set.InjOn q M ∧
      M.image p = A ∧ M.image q = (Finset.univ : Finset A).image f := by
  classical
  have hex : ∀ a : A, ∃ e ∈ S, p e = a.val ∧ q e = f a := fun a ↦ by
    obtain ⟨e, heF, hqe⟩ := mem_image.mp (hf a)
    obtain ⟨heS, hpe⟩ := mem_fiber_iff.mp heF
    exact ⟨e, heS, hpe, hqe⟩
  let eOf : A → E := fun a ↦ Classical.choose (hex a)
  have hspec : ∀ a : A, eOf a ∈ S ∧ p (eOf a) = a.val ∧ q (eOf a) = f a :=
    fun a ↦ Classical.choose_spec (hex a)
  let M : Finset E := (Finset.univ : Finset A).image eOf
  refine ⟨M, fun e he ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := mem_image.mp he; exact (hspec a).1
  · obtain ⟨x, hx⟩ := hAne; exact ⟨eOf ⟨x, hx⟩, mem_image_of_mem eOf (mem_univ _)⟩
  · intro e₁ h₁ e₂ h₂ hp
    obtain ⟨a₁, _, rfl⟩ := mem_image.mp h₁; obtain ⟨a₂, _, rfl⟩ := mem_image.mp h₂
    rw [Subtype.ext ((hspec a₁).2.1.symm.trans (hp.trans (hspec a₂).2.1))]
  · intro e₁ h₁ e₂ h₂ hq
    obtain ⟨a₁, _, rfl⟩ := mem_image.mp h₁; obtain ⟨a₂, _, rfl⟩ := mem_image.mp h₂
    rw [hfinj ((hspec a₁).2.2.symm.trans (hq.trans (hspec a₂).2.2))]
  · ext x; simp only [mem_image, mem_univ, true_and, M]
    refine ⟨?_, fun hx ↦ ⟨eOf ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (hspec ⟨x, hx⟩).2.1⟩⟩
    rintro ⟨_, ⟨a, rfl⟩, rfl⟩; rw [(hspec a).2.1]; exact a.property
  · ext y; simp only [mem_image, mem_univ, true_and, M]
    exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ ↦ ⟨a, (hspec a).2.2.symm.trans h⟩,
      fun ⟨a, h⟩ ↦ ⟨eOf a, ⟨a, rfl⟩, (hspec a).2.2.trans h⟩⟩

private lemma exists_saturated_matching_of_ne [DecidableEq X] [DecidableEq Y]
    {S : Finset E} {p : E → X} {q : E → Y} {Xset : Finset X}
    (hXsub : Xset ⊆ S.image p) (hXne : Xset ≠ S.image p)
    (hXmax : ∀ U ⊆ S.image p,
      (U.card : ℤ) - ((U.biUnion fun a ↦ (fiber S p a).image q).card : ℤ) ≤
        (Xset.card : ℤ) - ((Xset.biUnion fun a ↦ (fiber S p a).image q).card : ℤ)) :
    ∃ M ⊆ S, M.Nonempty ∧ Set.InjOn p M ∧ Set.InjOn q M ∧
      ∀ e ∈ S, q e ∈ M.image q → p e ∈ M.image p := by
  classical
  let N : X → Finset Y := fun a ↦ (fiber S p a).image q
  let A₁ := S.image p \ Xset
  let BX := Xset.biUnion N
  have hA₁ne : A₁.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    exact hXne (Subset.antisymm hXsub hemp)
  let t : A₁ → Finset Y := fun a ↦ N a.val \ BX
  have hhall : ∀ U' : Finset A₁, U'.card ≤ (U'.biUnion t).card := fun U' ↦ by
    let U := U'.image Subtype.val
    have hUA₁ : U ⊆ A₁ := fun _ hx ↦ by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact a.property
    have hdisj : Disjoint Xset U := disjoint_left.mpr fun _ hX hU ↦ (mem_sdiff.mp (hUA₁ hU)).2 hX
    have hUcard : U.card = U'.card := card_image_of_injective U' Subtype.coe_injective
    have hmax := hXmax (Xset ∪ U) (union_subset hXsub (hUA₁.trans sdiff_subset))
    have hcard_u : (Xset ∪ U).card = Xset.card + U.card := card_union_of_disjoint hdisj
    have hbi_eq : (Xset ∪ U).biUnion N = BX ∪ U'.biUnion t := by
      ext y; simp only [mem_biUnion, mem_union, mem_image, mem_sdiff, BX, U, t]
      constructor
      · rintro ⟨a, haX | ⟨a', ha'U, rfl⟩, hy⟩
        · exact Or.inl ⟨a, haX, hy⟩
        · by_cases hyB : ∃ x ∈ Xset, y ∈ N x
          · exact Or.inl hyB
          · exact Or.inr ⟨a', ha'U, hy, hyB⟩
      · rintro (⟨a, haX, hy⟩ | ⟨a', ha'U, hy, _⟩)
        · exact ⟨a, Or.inl haX, hy⟩
        · exact ⟨a'.val, Or.inr ⟨a', ha'U, rfl⟩, hy⟩
    have hdisjB : Disjoint BX (U'.biUnion t) := disjoint_left.mpr fun _ hyB hyT ↦ by
      obtain ⟨_, _, hy⟩ := mem_biUnion.mp hyT; exact (mem_sdiff.mp hy).2 hyB
    have hcard_B : ((Xset ∪ U).biUnion N).card = BX.card + (U'.biUnion t).card := by
      rw [hbi_eq, card_union_of_disjoint hdisjB]
    change ((Xset ∪ U).card : ℤ) - (((Xset ∪ U).biUnion N).card : ℤ) ≤
      (Xset.card : ℤ) - (BX.card : ℤ) at hmax
    rw [hcard_u, hcard_B, hUcard] at hmax
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  obtain ⟨M, hMS, hMne, hpM, hqM, hMp, hMq⟩ :=
    exists_matching_of_hall hA₁ne hfinj (fun a ↦ (mem_sdiff.mp (hfmem a)).1)
  refine ⟨M, hMS, hMne, hpM, hqM, fun e heS hqe ↦ ?_⟩
  rw [hMq] at hqe
  obtain ⟨a, _, haq⟩ := mem_image.mp hqe
  have hnotB : q e ∉ BX := haq ▸ (mem_sdiff.mp (hfmem a)).2
  rw [hMp]
  exact mem_sdiff.mpr ⟨mem_image_of_mem p heS, fun hpX ↦ hnotB (mem_biUnion.mpr
    ⟨p e, hpX, mem_image.mpr ⟨e, mem_fiber_iff.mpr ⟨heS, rfl⟩, rfl⟩⟩)⟩

private lemma exists_covering_matching_of_eq [DecidableEq X] [DecidableEq Y]
    {S : Finset E} {p : E → X} {q : E → Y} (hSne : S.Nonempty)
    (hmax : ∀ U ⊆ S.image p,
      (U.card : ℤ) - ((U.biUnion fun a ↦ (fiber S p a).image q).card : ℤ) ≤
        ((S.image p).card : ℤ) -
          (((S.image p).biUnion fun a ↦ (fiber S p a).image q).card : ℤ)) :
    ∃ M ⊆ S, M.Nonempty ∧ Set.InjOn q M ∧ Set.InjOn p M ∧
      ∀ e ∈ S, p e ∈ M.image p → q e ∈ M.image q := by
  classical
  let A₀ := S.image p
  let B₀ := S.image q
  let N : X → Finset Y := fun a ↦ (fiber S p a).image q
  have hA₀bi : A₀.biUnion N = B₀ := by
    ext y; simp only [mem_biUnion, mem_image, mem_fiber_iff, A₀, B₀, N]
    exact ⟨fun ⟨_, _, e, ⟨heS, _⟩, hy⟩ ↦ ⟨e, heS, hy⟩,
      fun ⟨e, heS, hy⟩ ↦ ⟨p e, ⟨e, heS, rfl⟩, e, ⟨heS, rfl⟩, hy⟩⟩
  let t : B₀ → Finset X := fun b ↦ (fiber S q b.val).image p
  have hhall : ∀ T' : Finset B₀, T'.card ≤ (T'.biUnion t).card := fun T' ↦ by
    let T := T'.image Subtype.val
    let W := T'.biUnion t
    have hTB : T ⊆ B₀ := fun _ hy ↦ by obtain ⟨b, _, rfl⟩ := mem_image.mp hy; exact b.property
    have hWA : W ⊆ A₀ := fun _ hx ↦ by
      obtain ⟨_, _, hxNB⟩ := mem_biUnion.mp hx
      obtain ⟨e, heF, rfl⟩ := mem_image.mp hxNB
      exact mem_image_of_mem p (mem_fiber_iff.mp heF).1
    have hTcard : T.card = T'.card := card_image_of_injective T' Subtype.coe_injective
    have hUbi_sub : (A₀ \ W).biUnion N ⊆ B₀ \ T := fun y hy ↦ by
      obtain ⟨a, haU, hyN⟩ := mem_biUnion.mp hy
      obtain ⟨e, heF, rfl⟩ := mem_image.mp hyN
      obtain ⟨heS, hpe⟩ := mem_fiber_iff.mp heF
      refine mem_sdiff.mpr ⟨mem_image_of_mem q heS, fun hmemT ↦ ?_⟩
      obtain ⟨b, hbT', hbv⟩ := mem_image.mp hmemT
      exact (mem_sdiff.mp haU).2 (mem_biUnion.mpr
        ⟨b, hbT', mem_image.mpr ⟨e, mem_fiber_iff.mpr ⟨heS, hbv.symm⟩, hpe⟩⟩)
    have hle1 : ((A₀ \ W).biUnion N).card ≤ (B₀ \ T).card := Finset.card_le_card hUbi_sub
    have hcardBT : (B₀ \ T).card = B₀.card - T.card := card_sdiff_of_subset hTB
    have hcardU : (A₀ \ W).card = A₀.card - W.card := card_sdiff_of_subset hWA
    have hWle : W.card ≤ A₀.card := Finset.card_le_card hWA
    have hTle : T.card ≤ B₀.card := Finset.card_le_card hTB
    have hm : ((A₀ \ W).card : ℤ) - (((A₀ \ W).biUnion N).card : ℤ) ≤
        (A₀.card : ℤ) - ((A₀.biUnion N).card : ℤ) := hmax (A₀ \ W) sdiff_subset
    rw [hA₀bi, hcardU] at hm
    rw [hcardBT, hTcard] at hle1
    rw [hTcard] at hTle
    change T'.card ≤ W.card
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  obtain ⟨M, hMS, hMne, hqM, hpM, hMq, _⟩ :=
    exists_matching_of_hall (p := q) (q := p) (hSne.image q) hfinj hfmem
  exact ⟨M, hMS, hMne, hqM, hpM, fun e heS _ ↦ hMq ▸ mem_image_of_mem q heS⟩

/-- **Borodin–Kostochka–Woodall Ranking Theorem (1997)**: for any finite edge set `S` with maps
`p : E → X` and `q : E → Y`, there exist bijective fiber rankings `r₁, r₂ : E → ℕ` such that
`r₁ e + r₂ e < max (fiber S p (p e)).card (fiber S q (q e)).card` for every `e ∈ S`. Holds even
for bipartite multigraphs without assuming `IsFiberInjectivePair S p q`. -/
theorem exists_rankings_sum_lt_max_fiber_card (S : Finset E) (p : E → X) (q : E → Y) :
    ∃ r₁ r₂ : E → ℕ,
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, p e₁ = p e₂ → r₁ e₁ = r₁ e₂ → e₁ = e₂) ∧
      (∀ e ∈ S, r₁ e < (fiber S p (p e)).card) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, q e₁ = q e₂ → r₂ e₁ = r₂ e₂ → e₁ = e₂) ∧
      (∀ e ∈ S, r₂ e < (fiber S q (q e)).card) ∧
      (∀ e ∈ S, r₁ e + r₂ e < max (fiber S p (p e)).card (fiber S q (q e)).card) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, by simp, by simp, by simp, by simp⟩
    · let A₀ := S.image p
      let defic : Finset X → ℤ :=
        fun U ↦ (U.card : ℤ) - ((U.biUnion fun a ↦ (fiber S p a).image q).card : ℤ)
      obtain ⟨Xset, hXmem, hXmax'⟩ :=
        Finset.exists_max_image A₀.powerset defic ⟨∅, empty_mem_powerset A₀⟩
      have hXmax : ∀ U ⊆ A₀, defic U ≤ defic Xset := fun U hU ↦ hXmax' U (mem_powerset.mpr hU)
      by_cases hXeq : Xset = A₀
      · subst hXeq
        obtain ⟨M, hMS, hMne, hqM, hpM, hsat⟩ :=
          exists_covering_matching_of_eq (p := p) (q := q) hSne hXmax
        have hlt : (S \ M).card < n := by
          rw [← hn, card_sdiff_of_subset hMS]
          exact Nat.sub_lt (card_pos.mpr hSne) (card_pos.mpr hMne)
        obtain ⟨r'₁, r'₂, h1, h2, h3, h4, h5⟩ := ih (S \ M).card hlt (S \ M) rfl
        obtain ⟨s₁, s₂, hs1, hs2, hs3, hs4, hs5⟩ := extend_rankings_of_matching hMS hqM hpM hsat
          h3 h4 h1 h2 (fun e he ↦ by have := h5 e he; omega)
        exact ⟨s₂, s₁, hs3, hs4, hs1, hs2, fun e he ↦ by have := hs5 e he; omega⟩
      · obtain ⟨M, hMS, hMne, hpM, hqM, hsat⟩ :=
          exists_saturated_matching_of_ne (p := p) (q := q) (mem_powerset.mp hXmem) hXeq hXmax
        have hlt : (S \ M).card < n := by
          rw [← hn, card_sdiff_of_subset hMS]
          exact Nat.sub_lt (card_pos.mpr hSne) (card_pos.mpr hMne)
        obtain ⟨r'₁, r'₂, h1, h2, h3, h4, h5⟩ := ih (S \ M).card hlt (S \ M) rfl
        exact extend_rankings_of_matching hMS hpM hqM hsat h1 h2 h3 h4 h5

end Rankings

end Digraph

namespace SimpleGraph

/-! ### 4. Bipartite edge list coloring and Galvin's theorem -/

section AbstractBipartiteListColoring

variable {E X Y α : Type*}

/-- Abstract bipartite edge list-coloring theorem: for any finite set `S` of edges with endpoint
maps `p : E → X` and `q : E → Y`, if every `e ∈ S` has list size at least the maximum of its two
fiber sizes, then `S` admits a proper `L`-list edge coloring (distinct edges sharing a `p`- or
`q`-endpoint receive distinct colors). Requires `[Nonempty α]` for the empty-set case `S = ∅`. -/
theorem exists_bipartite_edge_list_coloring [Nonempty α] (S : Finset E) (p : E → X) (q : E → Y)
    (L : E → Finset α)
    (hL : ∀ e ∈ S,
      max (Digraph.fiber S p (p e)).card (Digraph.fiber S q (q e)).card ≤ (L e).card) :
    ∃ c : E → α, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → (p e₁ = p e₂ ∨ q e₁ = q e₂) → c e₁ ≠ c e₂ := by
  obtain ⟨r₁, r₂, hr₁_inj, _, hr₂_inj, _, hsum⟩ :=
    Digraph.exists_rankings_sum_lt_max_fiber_card S p q
  have hkp := Digraph.isKernelPerfectOn_galvinDigraph hr₁_inj hr₂_inj
  have hdeg : ∀ e ∈ S, (Digraph.galvinDigraph p q r₁ r₂).outDegreeOn S e < (L e).card :=
    fun e he ↦ lt_of_le_of_lt (Digraph.outDegreeOn_galvinDigraph_le hr₁_inj hr₂_inj e)
      (lt_of_lt_of_le (hsum e he) (hL e he))
  obtain ⟨c, hcL, hcadj⟩ := hkp.exists_isListColoringOn hdeg
  refine ⟨c, hcL, fun e₁ he₁ e₂ he₂ hne hshare ↦ ?_⟩
  rcases hshare with hp | hq
  · rcases lt_or_gt_of_ne (fun heq ↦ hne (hr₁_inj e₁ he₁ e₂ he₂ hp heq)) with hlt | hgt
    · exact (hcadj e₂ he₂ e₁ he₁ ((Digraph.galvinDigraph_adj p q r₁ r₂ e₂ e₁).mpr
        ⟨hne.symm, Or.inl ⟨hp.symm, hlt⟩⟩)).symm
    · exact hcadj e₁ he₁ e₂ he₂ ((Digraph.galvinDigraph_adj p q r₁ r₂ e₁ e₂).mpr
        ⟨hne, Or.inl ⟨hp, hgt⟩⟩)
  · rcases lt_or_gt_of_ne (fun heq ↦ hne (hr₂_inj e₁ he₁ e₂ he₂ hq heq)) with hlt | hgt
    · exact (hcadj e₂ he₂ e₁ he₁ ((Digraph.galvinDigraph_adj p q r₁ r₂ e₂ e₁).mpr
        ⟨hne.symm, Or.inr ⟨hq.symm, hlt⟩⟩)).symm
    · exact hcadj e₁ he₁ e₂ he₂ ((Digraph.galvinDigraph_adj p q r₁ r₂ e₁ e₂).mpr
        ⟨hne, Or.inr ⟨hq, hgt⟩⟩)

/-- Abstract bipartite edge list-coloring theorem on a full finite type `E`, without requiring
`[Nonempty α]`. -/
theorem exists_bipartite_edge_list_coloring_univ [Fintype E] (p : E → X) (q : E → Y)
    (L : E → Finset α)
    (hL : ∀ e : E,
      max (Digraph.fiber Finset.univ p (p e)).card
        (Digraph.fiber Finset.univ q (q e)).card ≤ (L e).card) :
    ∃ c : E → α, (∀ e : E, c e ∈ L e) ∧
      ∀ e₁ e₂ : E, e₁ ≠ e₂ → (p e₁ = p e₂ ∨ q e₁ = q e₂) → c e₁ ≠ c e₂ := by
  cases isEmpty_or_nonempty E with
  | inl _ => exact ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun e₁ ↦ isEmptyElim e₁⟩
  | inr hNE =>
    obtain ⟨e₀⟩ := hNE
    have h1 : 1 ≤ (Digraph.fiber Finset.univ p (p e₀)).card :=
      Finset.card_pos.mpr ⟨e₀, Digraph.mem_fiber_iff.mpr ⟨mem_univ e₀, rfl⟩⟩
    obtain ⟨a, _⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le Nat.zero_lt_one (h1.trans ((le_max_left _ _).trans (hL e₀))))
    have : Nonempty α := ⟨a⟩
    obtain ⟨c, hcL, hcprop⟩ :=
      exists_bipartite_edge_list_coloring Finset.univ p q L (fun e _ ↦ hL e)
    exact ⟨c, fun e ↦ hcL e (mem_univ e), fun e₁ e₂ ↦ hcprop e₁ (mem_univ e₁) e₂ (mem_univ e₂)⟩

end AbstractBipartiteListColoring

section BipartiteSimpleGraph

variable {V α : Type*}

private lemma exists_bipartite_endpoints {G : SimpleGraph V} {A B : Set V}
    (h : G.IsBipartiteWith A B) (e : G.edgeSet) :
    ∃ u ∈ A, ∃ v ∈ B, (e : Sym2 V) = s(u, v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x y =>
  rcases h.mem_of_adj he with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
  · exact ⟨x, hxA, y, hyB, rfl⟩
  · exact ⟨y, hyA, x, hxB, Sym2.eq_swap⟩

private lemma card_fiber_bipartite_eq_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype G.edgeSet] {A B : Set V} (h : G.IsBipartiteWith A B)
    (p q : G.edgeSet → V) (hpA : ∀ e, p e ∈ A) (he_eq : ∀ e : G.edgeSet, (e : Sym2 V) = s(p e, q e))
    (e : G.edgeSet) : (Digraph.fiber Finset.univ p (p e)).card = G.degree (p e) := by
  have hadj_pq : ∀ e' : G.edgeSet, G.Adj (p e') (q e') := fun e' ↦ by
    have hm : (e' : Sym2 V) ∈ G.edgeSet := e'.property; rwa [he_eq e'] at hm
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun e' _ ↦ q e') ?_ ?_ ?_
  · intro e' he'
    exact (mem_neighborFinset G (p e) (q e')).mpr
      ((Digraph.mem_fiber_iff.mp he').2 ▸ hadj_pq e')
  · intro e₁ he₁ e₂ he₂ hqeq
    exact Subtype.ext (by rw [he_eq e₁, he_eq e₂, (Digraph.mem_fiber_iff.mp he₁).2,
      (Digraph.mem_fiber_iff.mp he₂).2, hqeq])
  · intro w hw
    have hadj : G.Adj (p e) w := (mem_neighborFinset G (p e) w).mp hw
    let e' : G.edgeSet := ⟨s(p e, w), hadj⟩
    have hs : s(p e', q e') = s(p e, w) := (he_eq e').symm
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨hp', hq'⟩ | ⟨hp', _⟩
    · exact ⟨e', Digraph.mem_fiber_iff.mpr ⟨mem_univ e', hp'⟩, hq'⟩
    · exact False.elim (Set.disjoint_left.mp h.disjoint (hpA e')
        (hp' ▸ h.mem_of_mem_adj (hpA e) hadj))

/-- **Borodin–Kostochka–Woodall / Galvin Local-Degree List Edge-Coloring Theorem** (explicit
bipartition form): for a finite bipartite simple graph `G` (`G.IsBipartiteWith A B`) and arbitrary
palette type `α`, if every edge `e = s(u, v)` has at least `max (G.degree u) (G.degree v)`
available colors in `L e`, then `G` admits a proper `L`-list edge coloring. -/
theorem IsBipartiteWith.exists_edge_list_coloring_of_max_degree_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} (h : G.IsBipartiteWith A B)
    (L : G.edgeSet → Finset α)
    (hL : ∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
      max (G.degree u) (G.degree v) ≤ (L e).card) :
    ∃ c : G.EdgeLabeling α, (∀ e : G.edgeSet, c e ∈ L e) ∧ G.IsProperEdgeColoring c := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let p : G.edgeSet → V := fun e ↦ Classical.choose (exists_bipartite_endpoints h e)
  let q : G.edgeSet → V := fun e ↦
    Classical.choose (Classical.choose_spec (exists_bipartite_endpoints h e)).2
  have hpA : ∀ e, p e ∈ A := fun e ↦ (Classical.choose_spec (exists_bipartite_endpoints h e)).1
  have hqB : ∀ e, q e ∈ B := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (exists_bipartite_endpoints h e)).2).1
  have he_eq : ∀ e : G.edgeSet, (e : Sym2 V) = s(p e, q e) := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (exists_bipartite_endpoints h e)).2).2
  have hfib_p : ∀ e, (Digraph.fiber Finset.univ p (p e)).card = G.degree (p e) :=
    card_fiber_bipartite_eq_degree h p q hpA he_eq
  have hfib_q : ∀ e, (Digraph.fiber Finset.univ q (q e)).card = G.degree (q e) :=
    card_fiber_bipartite_eq_degree h.symm q p hqB (fun e ↦ (he_eq e).trans Sym2.eq_swap)
  have hL' : ∀ e : G.edgeSet,
      max (Digraph.fiber Finset.univ p (p e)).card
        (Digraph.fiber Finset.univ q (q e)).card ≤ (L e).card := fun e ↦ by
    rw [hfib_p e, hfib_q e]; exact hL e (p e) (q e) (he_eq e)
  obtain ⟨c, hcL, hcdiff⟩ := exists_bipartite_edge_list_coloring_univ p q L hL'
  refine ⟨c, hcL, isProperEdgeColoring_iff.mpr fun e₁ e₂ hadj ↦ ?_⟩
  obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
  rw [he_eq e₁, Sym2.mem_iff] at hw₁
  rw [he_eq e₂, Sym2.mem_iff] at hw₂
  refine hcdiff e₁ e₂ hne ?_
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with hEq | hEq
  · exact Or.inl hEq
  · exact False.elim (Set.disjoint_left.mp h.disjoint (hpA e₁) (hEq ▸ hqB e₂))
  · exact False.elim (Set.disjoint_left.mp h.disjoint (hEq ▸ hpA e₂) (hqB e₁))
  · exact Or.inr hEq

/-- **Borodin–Kostochka–Woodall / Galvin Local-Degree List Edge-Coloring Theorem**: unpacked for
`G.IsBipartite`. -/
theorem IsBipartite.exists_edge_list_coloring_of_max_degree_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) (L : G.edgeSet → Finset α)
    (hL : ∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
      max (G.degree u) (G.degree v) ≤ (L e).card) :
    ∃ c : G.EdgeLabeling α, (∀ e : G.edgeSet, c e ∈ L e) ∧ G.IsProperEdgeColoring c :=
  let ⟨_, _, hAB⟩ := h.exists_isBipartiteWith
  hAB.exists_edge_list_coloring_of_max_degree_le L hL

/-- Bridge to `SimpleGraph.lineGraph` and `SimpleGraph.IsImproperListColoring 0` (explicit
bipartition). -/
theorem IsBipartiteWith.exists_isImproperListColoring_zero_lineGraph_of_max_degree_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} (h : G.IsBipartiteWith A B)
    (L : G.edgeSet → Finset α)
    (hL : ∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
      max (G.degree u) (G.degree v) ≤ (L e).card) :
    ∃ c : G.edgeSet → α, G.lineGraph.IsImproperListColoring 0 L c := by
  obtain ⟨c, hcL, hcprop⟩ := h.exists_edge_list_coloring_of_max_degree_le L hL
  exact ⟨c, isImproperListColoring_iff.mpr
    ⟨hcL, isImproperColoring_zero_iff.mpr (isProperEdgeColoring_iff.mp hcprop)⟩⟩

/-- Bridge to `SimpleGraph.lineGraph` and `SimpleGraph.IsImproperListColoring 0` (`IsBipartite`). -/
theorem IsBipartite.exists_isImproperListColoring_zero_lineGraph_of_max_degree_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) (L : G.edgeSet → Finset α)
    (hL : ∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
      max (G.degree u) (G.degree v) ≤ (L e).card) :
    ∃ c : G.edgeSet → α, G.lineGraph.IsImproperListColoring 0 L c :=
  let ⟨_, _, hAB⟩ := h.exists_isBipartiteWith
  hAB.exists_isImproperListColoring_zero_lineGraph_of_max_degree_le L hL

/-- **Galvin's Theorem (1995)**: the line graph of every finite bipartite simple graph `G` is
`G.maxDegree`-choosable (`0`-improper choosable). -/
theorem IsBipartite.isImproperChoosable_zero_lineGraph_maxDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) :
    G.lineGraph.IsImproperChoosable 0 G.maxDegree := by
  rw [isImproperChoosable_iff]
  intro L hL
  refine h.exists_isImproperListColoring_zero_lineGraph_of_max_degree_le L fun e u v _ ↦ ?_
  rw [hL e]
  exact max_le (G.degree_le_maxDegree u) (G.degree_le_maxDegree v)

/-- **Kőnig's Line Coloring Theorem (colorability form)**: the line graph of every finite
bipartite simple graph `G` is `G.maxDegree`-colorable. -/
theorem IsBipartite.colorable_lineGraph_maxDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) :
    G.lineGraph.Colorable G.maxDegree := by
  obtain ⟨c, _, hcprop⟩ := h.exists_edge_list_coloring_of_max_degree_le
    (fun _ : G.edgeSet ↦ (Finset.univ : Finset (Fin G.maxDegree)))
    (fun _ u v _ ↦ by
      rw [card_univ, Fintype.card_fin]
      exact max_le (G.degree_le_maxDegree u) (G.degree_le_maxDegree v))
  exact colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨c, hcprop⟩

/-- **Kőnig's Line Coloring Theorem (exact equality)**: for every finite bipartite simple graph
`G`, the chromatic index equals the maximum degree, $\chi'(G) = \Delta(G)$. -/
theorem IsBipartite.chromaticNumber_lineGraph_eq_maxDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) :
    G.lineGraph.chromaticNumber = G.maxDegree :=
  le_antisymm h.colorable_lineGraph_maxDegree.chromaticNumber_le
    G.maxDegree_le_chromaticNumber_lineGraph

/-- **Galvin's List Coloring Theorem (exact threshold)**: for a finite bipartite simple graph `G`,
`G.lineGraph` is properly `k`-choosable (`IsImproperChoosable 0 k`) if and only if
`G.maxDegree ≤ k`. -/
theorem IsBipartite.isImproperChoosable_zero_lineGraph_iff [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) (k : ℕ) :
    G.lineGraph.IsImproperChoosable 0 k ↔ G.maxDegree ≤ k := by
  refine ⟨fun hk ↦ ?_, fun hle ↦ h.isImproperChoosable_zero_lineGraph_maxDegree.mono_colors hle⟩
  obtain ⟨c, hcL, hcimp⟩ := (isImproperChoosable_iff.mp hk) (fun _ ↦ Finset.range k)
    (fun _ ↦ card_range k)
  have hcol : G.lineGraph.Colorable k := by
    refine ⟨Coloring.mk (fun e ↦ ⟨c e, mem_range.mp (hcL e)⟩) fun {e₁ e₂} hadj heq ↦ ?_⟩
    exact isImproperColoring_zero_iff.mp hcimp hadj (congrArg Fin.val heq)
  have hle : (G.maxDegree : ℕ∞) ≤ (k : ℕ∞) :=
    G.maxDegree_le_chromaticNumber_lineGraph.trans hcol.chromaticNumber_le
  exact Nat.cast_le.mp hle

/-- **Galvin's Theorem (list-chromatic counting positivity)**: for every finite bipartite simple
graph `G`, the `0`-improper list-chromatic function at `Δ(G)` is strictly positive. -/
theorem IsBipartite.improperListChromFunc_zero_lineGraph_pos [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) :
    0 < G.lineGraph.improperListChromFunc 0 G.maxDegree :=
  isImproperChoosable_iff_improperListChromFunc_pos.mp
    h.isImproperChoosable_zero_lineGraph_maxDegree

end BipartiteSimpleGraph

end SimpleGraph

/-! ### 5. Non-vacuity, non-tautology, and sharpness witnesses -/

namespace Digraph

section Witnesses

/-- The directed arc `0 → 1` on `Fin 2`. -/
def directedArcFinTwo : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Definitional expansion of `Digraph.directedArcFinTwo`. -/
lemma directedArcFinTwo_def : directedArcFinTwo = ⟨fun u v ↦ u = 0 ∧ v = 1⟩ := rfl

@[simp, grind =]
theorem directedArcFinTwo_adj (u v : Fin 2) :
    directedArcFinTwo.Adj u v ↔ u = 0 ∧ v = 1 := Iff.rfl

/-- `{1}` is a kernel of `directedArcFinTwo` on `Finset.univ` (non-vacuity of `IsKernel`). -/
theorem isKernel_directedArcFinTwo_one : directedArcFinTwo.IsKernel Finset.univ {1} := by
  refine ⟨subset_univ _, fun u hu v hv hadj ↦ ?_, fun u _ hu ↦ ?_⟩
  · simp only [mem_singleton] at hu hv; subst hu; subst hv
    exact (by decide : (1 : Fin 2) ≠ 0) hadj.1
  · fin_cases u
    · exact ⟨1, mem_singleton_self 1, rfl, rfl⟩
    · exact False.elim (hu (mem_singleton_self 1))

/-- `{0}` is not a kernel of `directedArcFinTwo` on `Finset.univ` (non-tautology of `IsKernel`). -/
theorem not_isKernel_directedArcFinTwo_zero : ¬ directedArcFinTwo.IsKernel Finset.univ {0} := by
  intro h
  obtain ⟨_, _, hadj⟩ := h.2.2 1 (mem_univ 1) (by decide)
  exact (by decide : (1 : Fin 2) ≠ 0) hadj.1

/-- `directedArcFinTwo` is kernel-perfect on `Finset.univ` (non-vacuity of `IsKernelPerfectOn`). -/
theorem isKernelPerfectOn_directedArcFinTwo : directedArcFinTwo.IsKernelPerfectOn Finset.univ := by
  intro T _
  by_cases h1 : (1 : Fin 2) ∈ T
  · refine ⟨{1}, singleton_subset_iff.mpr h1, fun u hu v hv hadj ↦ ?_, fun u _ hu ↦ ?_⟩
    · simp only [mem_singleton] at hu hv; subst hu; subst hv
      exact (by decide : (1 : Fin 2) ≠ 0) hadj.1
    · fin_cases u
      · exact ⟨1, mem_singleton_self 1, rfl, rfl⟩
      · exact False.elim (hu (mem_singleton_self 1))
  · exact ⟨T, Subset.rfl, fun _ _ _ hv hadj ↦ h1 (hadj.2 ▸ hv), fun _ hu h ↦ False.elim (h hu)⟩

/-- The directed 3-cycle (`PaperLib.Digraph.directedCycleThree`) has no kernel on `Finset.univ`. -/
theorem not_exists_isKernel_directedCycleThree :
    ¬ ∃ K : Finset (Fin 3), PaperLib.Digraph.directedCycleThree.IsKernel Finset.univ K := by
  rintro ⟨K, _, hind, habs⟩
  by_cases h0 : (0 : Fin 3) ∈ K
  · have h1 : (1 : Fin 3) ∉ K :=
      fun h1 ↦ hind 0 h0 1 h1 ((PaperLib.Digraph.directedCycleThree_adj 0 1).mpr (by decide))
    have h2 : (2 : Fin 3) ∉ K :=
      fun h2 ↦ hind 2 h2 0 h0 ((PaperLib.Digraph.directedCycleThree_adj 2 0).mpr (by decide))
    obtain ⟨v, hvK, hadj⟩ := habs 1 (mem_univ 1) h1
    rw [PaperLib.Digraph.directedCycleThree_adj] at hadj
    fin_cases v
    · exact (by decide : (1 + 1) % 3 ≠ 0) hadj
    · exact h1 hvK
    · exact h2 hvK
  · obtain ⟨v, hvK, hadj⟩ := habs 0 (mem_univ 0) h0
    rw [PaperLib.Digraph.directedCycleThree_adj] at hadj
    have hv1 : v = 1 := Fin.ext hadj.symm; subst hv1
    have h2 : (2 : Fin 3) ∉ K :=
      fun h2 ↦ hind 1 hvK 2 h2 ((PaperLib.Digraph.directedCycleThree_adj 1 2).mpr (by decide))
    obtain ⟨w, hwK, hadjw⟩ := habs 2 (mem_univ 2) h2
    rw [PaperLib.Digraph.directedCycleThree_adj] at hadjw
    exact h0 ((Fin.ext hadjw.symm : w = 0) ▸ hwK)

/-- The directed 3-cycle is not kernel-perfect on `Finset.univ` (non-tautology of
`IsKernelPerfectOn` on `Fin 3`). -/
theorem not_isKernelPerfectOn_directedCycleThree :
    ¬ PaperLib.Digraph.directedCycleThree.IsKernelPerfectOn Finset.univ := fun h ↦
  not_exists_isKernel_directedCycleThree (h Finset.univ Subset.rfl)

/-- Positive witness for `IsListColoringOn` and `IsListColorableOn` on `Fin 2`. -/
theorem isListColoringOn_directedArcFinTwo :
    directedArcFinTwo.IsListColoringOn Finset.univ (fun i : Fin 2 ↦ {i.val}) (fun i ↦ i.val) :=
  ⟨fun v _ ↦ mem_singleton_self v.val, fun _ _ _ _ ⟨hu, hv⟩ ↦ by subst hu; subst hv; decide⟩

/-- Positive witness for `IsListColorableOn` on `Fin 2`. -/
theorem isListColorableOn_directedArcFinTwo :
    directedArcFinTwo.IsListColorableOn Finset.univ (fun i : Fin 2 ↦ {i.val}) :=
  ⟨fun i ↦ i.val, isListColoringOn_directedArcFinTwo⟩

/-- Negative witness for `IsListColoringOn` on `Fin 2`. -/
theorem not_isListColoringOn_directedArcFinTwo_const :
    ¬ directedArcFinTwo.IsListColoringOn Finset.univ (fun _ ↦ {0, 1}) (fun _ : Fin 2 ↦ (0 : ℕ)) :=
  fun h ↦ h.2 0 (mem_univ 0) 1 (mem_univ 1) ⟨rfl, rfl⟩ rfl

/-- Negative witness for `IsListColorableOn` on `Fin 2`: identical singleton lists `{0}` fail. -/
theorem not_isListColorableOn_directedArcFinTwo_singleton :
    ¬ directedArcFinTwo.IsListColorableOn Finset.univ (fun _ : Fin 2 ↦ ({0} : Finset ℕ)) := by
  rintro ⟨c, hcL, hcadj⟩
  exact hcadj 0 (mem_univ 0) 1 (mem_univ 1) ⟨rfl, rfl⟩
    ((mem_singleton.mp (hcL 0 (mem_univ 0))).trans (mem_singleton.mp (hcL 1 (mem_univ 1))).symm)

/-- Sharpness witness for `[Nonempty α]` in `IsKernelPerfectOn.exists_isListColoringOn` at
`S = ∅`, `V = Fin 2`, `α = Empty`. -/
theorem not_isListColorableOn_empty_alphabet :
    ¬ directedArcFinTwo.IsListColorableOn (∅ : Finset (Fin 2)) (fun _ ↦ (∅ : Finset Empty)) :=
  fun ⟨c, _⟩ ↦ Empty.elim (c 0)

/-- Positive witness for `IsFiberInjectivePair` on `Fin 2 × Fin 2` (`K_{2,2}`). -/
theorem isFiberInjectivePair_prod_fin_two :
    IsFiberInjectivePair (Finset.univ : Finset (Fin 2 × Fin 2)) Prod.fst Prod.snd :=
  fun _ _ _ _ h1 h2 ↦ Prod.ext h1 h2

/-- Negative witness for `IsFiberInjectivePair` on `Fin 2` (two parallel edges). -/
theorem not_isFiberInjectivePair_const_fin_two :
    ¬ IsFiberInjectivePair (Finset.univ : Finset (Fin 2))
        (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (0 : Fin 2)) := fun h ↦
  (by decide : (0 : Fin 2) ≠ 1) (h 0 (mem_univ 0) 1 (mem_univ 1) rfl rfl)

/-- Sharpness witness for `outDegreeOn_galvinDigraph_eq`: on two parallel edges (`Fin 2` with
constant `p, q`), both rankings `Fin.val` are fiber-bijective onto `{0, 1}`, yet
`outDegreeOn = 1 < 2 = r₁ 1 + r₂ 1` because `IsFiberInjectivePair` fails. -/
theorem outDegreeOn_galvinDigraph_parallel_lt :
    (galvinDigraph (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 2))
      Fin.val Fin.val).outDegreeOn Finset.univ (1 : Fin 2) = 1 := by
  have hsub : (galvinDigraph (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 2))
      Fin.val Fin.val).outNeighborsOn Finset.univ (1 : Fin 2) = {0} := by
    ext e; fin_cases e <;> simp
  rw [outDegreeOn_def, hsub, card_singleton]

end Witnesses

end Digraph

namespace SimpleGraph

section Witnesses

private theorem maxDegree_completeBipartite_fin_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).maxDegree = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have hdeg : ∀ v : Fin 2 ⊕ Fin 2, G.degree v = 2 := fun v ↦ by
    cases v with
    | inl i =>
      have hnb : G.neighborFinset (Sum.inl i) = {Sum.inr 0, Sum.inr 1} := by
        ext w; cases w with
        | inl j => simp [G]
        | inr j => fin_cases j <;> simp [G]
      rw [← card_neighborFinset_eq_degree, hnb, card_pair (by decide)]
    | inr j =>
      have hnb : G.neighborFinset (Sum.inr j) = {Sum.inl 0, Sum.inl 1} := by
        ext w; cases w with
        | inl i => fin_cases i <;> simp [G]
        | inr i => simp [G]
      rw [← card_neighborFinset_eq_degree, hnb, card_pair (by decide)]
  exact le_antisymm (G.maxDegree_le_of_forall_degree_le 2 fun v ↦ (hdeg v).le)
    ((hdeg (Sum.inl 0)).symm.le.trans (G.degree_le_maxDegree (Sum.inl 0)))

/-- The line graph of $K_{2,2} \cong C_4$ is properly `2`-choosable (`IsImproperChoosable 0 2`). -/
theorem isImproperChoosable_zero_lineGraph_completeBipartite_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph.IsImproperChoosable 0 2 := by
  classical
  have h := (IsBipartite.completeBipartiteGraph (Fin 2)
    (Fin 2)).isImproperChoosable_zero_lineGraph_maxDegree
  rwa [maxDegree_completeBipartite_fin_two] at h

/-- The line graph of $K_{2,2}$ is not `1`-choosable. -/
theorem not_isImproperChoosable_zero_lineGraph_completeBipartite_fin_two_one :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph.IsImproperChoosable 0 1 := by
  classical
  rw [(IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2)).isImproperChoosable_zero_lineGraph_iff,
    maxDegree_completeBipartite_fin_two]
  decide

/-- Exact chromatic index of $K_{2,2}$: $\chi'(K_{2,2}) = 2 = \Delta(K_{2,2})$. -/
theorem chromaticNumber_lineGraph_completeBipartite_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph.chromaticNumber = 2 := by
  classical
  have h := (IsBipartite.completeBipartiteGraph (Fin 2)
    (Fin 2)).chromaticNumber_lineGraph_eq_maxDegree
  rwa [maxDegree_completeBipartite_fin_two] at h

/-- The line graph of $K_3$ is not `2`-choosable (`0`-improper `2`-choosable); sharpness of
bipartiteness since $K_3$ is non-bipartite (`SimpleGraph.not_isBipartite_top_fin_three`) with
$\Delta(K_3) = 2$. -/
theorem not_isImproperChoosable_zero_lineGraph_top_fin_three_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).lineGraph.IsImproperChoosable 0 2 := by
  intro hk
  obtain ⟨c, hcL, hcimp⟩ := (isImproperChoosable_iff.mp hk) (fun _ ↦ Finset.range 2)
    (fun _ ↦ card_range 2)
  exact not_colorable_lineGraph_top_fin_three_two
    ⟨Coloring.mk (fun e ↦ ⟨c e, mem_range.mp (hcL e)⟩) fun {_ _} hadj heq ↦
      isImproperColoring_zero_iff.mp hcimp hadj (congrArg Fin.val heq)⟩

/-- The line graph of $K_3$ is `3`-choosable (`0`-improper `3`-choosable). -/
theorem isImproperChoosable_zero_lineGraph_top_fin_three_three :
    (⊤ : SimpleGraph (Fin 3)).lineGraph.IsImproperChoosable 0 3 := by
  classical
  have hdeg : (⊤ : SimpleGraph (Fin 3)).lineGraph.maxDegree < 3 * (0 + 1) := by
    have hlt : (⊤ : SimpleGraph (Fin 3)).lineGraph.maxDegree <
        Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet := by
      have : Nonempty (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨⟨s(0, 1), by decide⟩⟩
      obtain ⟨e, he⟩ := (⊤ : SimpleGraph (Fin 3)).lineGraph.exists_maximal_degree_vertex
      rw [he]
      exact (⊤ : SimpleGraph (Fin 3)).lineGraph.degree_lt_card_verts e
    have hcard : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
      rw [← edgeFinset_card]; decide
    omega
  exact isImproperChoosable_of_maxDegree_lt (by decide) hdeg

end Witnesses

end SimpleGraph
