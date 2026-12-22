module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Metric Graph-Directed Iterated Function Systems and Reference Measures

This module develops Mauldin–Williams metric graph-directed iterated function systems on general
metric spaces, independent of the Euclidean self-affine theory in
`PaperLib.Dynamics.IteratedFunctionSystem.GraphDirected`:
1. **Directed graph edges, admissible words, word maps, and cells**: outgoing edge sets
   `Dynamics.gdEdgesFrom` and `Dynamics.gdEdgesFromFinset`, edge sets between vertices
   `Dynamics.gdEdgesBetween` and `Dynamics.gdEdgesBetweenFinset`, admissible path predicates
   `Dynamics.IsAdmissibleGDFrom` and `Dynamics.IsAdmissibleGDWord`, initial/terminal vertex maps
   `Dynamics.gdPathInit` and `Dynamics.gdPathTerm`, length-$m$ admissible word sets
   `Dynamics.gdWordsFrom` and `Dynamics.gdWordsFromFinset`, truncation `Dynamics.gdWordTruncate`,
   composite contractions `Dynamics.gdWordMap`, and graph-directed cells `Dynamics.gdCell`.
2. **Metric graph-directed IFS and Mauldin–Williams attractor theorem**: the unbundled predicate
   `Dynamics.IsMetricGraphDirected`, the graph-directed Hutchinson operator
   `Dynamics.gdHutchinsonOp` on `V → TopologicalSpace.NonemptyCompacts X` with strict contraction
   `Dynamics.contractingWith_gdHutchinsonOp`, Mauldin–Williams existence and uniqueness
   `Dynamics.existsUnique_gdAttractor`, and the $m$-step cell decomposition
   `Dynamics.gdAttractor_eq_iUnion_gdWordsFrom`.
3. **Incidence matrices, cylinder weights, reference measures, and concrete witnesses**: the
   incidence matrix `Dynamics.gdIncidenceMatrix`, normalized matrix `Dynamics.gdNormalizedMatrix`,
   Kolmogorov-consistent cylinder weights `Dynamics.gdCylinderWeight` with one-step and $m$-step
   sum identities `Dynamics.sum_gdEdgesFromFinset_gdCylinderWeight` and
   `Dynamics.sum_gdWordsFromFinset_gdCylinderWeight`, graph-directed reference measures
   `Dynamics.IsGDReferenceMeasure`, and concrete two-vertex positive and negative witnesses on
   $\mathbb{R}$.

## Main declarations

- `Dynamics.gdEdgesFrom`, `Dynamics.gdEdgesBetween`, `Dynamics.gdEdgesFromFinset`,
  `Dynamics.gdEdgesBetweenFinset`, `Dynamics.IsAdmissibleGDFrom`, `Dynamics.IsAdmissibleGDWord`,
  `Dynamics.gdPathInit`, `Dynamics.gdPathTerm`, `Dynamics.gdWordsFrom`,
  `Dynamics.gdWordsFromFinset`, `Dynamics.gdWordTruncate`, `Dynamics.gdWordMap`, `Dynamics.gdCell`:
  directed graph edge sets, admissible paths, composite edge maps, and graph-directed cells.
- `Dynamics.IsMetricGraphDirected`, `Dynamics.gdHutchinsonOp`,
  `Dynamics.contractingWith_gdHutchinsonOp`, `Dynamics.existsUnique_gdAttractor`,
  `Dynamics.gdAttractor_eq_iUnion_gdWordsFrom`: metric graph-directed systems, hyperspace
  contraction, Mauldin–Williams existence and uniqueness, and $m$-step cell decomposition.
- `Dynamics.gdIncidenceMatrix`, `Dynamics.gdNormalizedMatrix`, `Dynamics.gdCylinderWeight`,
  `Dynamics.sum_gdEdgesFromFinset_gdCylinderWeight`,
  `Dynamics.sum_gdWordsFromFinset_gdCylinderWeight`, `Dynamics.IsGDReferenceMeasure`,
  `Dynamics.IsGDReferenceMeasure.measureReal_attractor`,
  `Dynamics.IsGDReferenceMeasure.sum_measureReal_gdCell_concat`,
  `Dynamics.IsGDReferenceMeasure.sum_measureReal_gdWordsFromFinset`: incidence matrix, normalized
  eigenvector cylinder weights, and reference measures.
- `Dynamics.twoCycleInit`, `Dynamics.twoCycleTerm`, `Dynamics.twoCycleMaps`,
  `Dynamics.twoCycleAttractor`, `Dynamics.isMetricGraphDirected_twoCycle`,
  `Dynamics.isGDReferenceMeasure_twoCycle`, `Dynamics.exists_isMetricGraphDirected`,
  `Dynamics.exists_not_isMetricGraphDirected`, `Dynamics.exists_isGDReferenceMeasure`,
  `Dynamics.exists_not_isGDReferenceMeasure`: two-vertex concrete witnesses on $\mathbb{R}$.

## Source correspondence

- `sec:metric-graph-directed`: module overview
- `def:metric-graph-directed-ifs`: `Dynamics.gdEdgesFrom`, `Dynamics.gdEdgesBetween`,
  `Dynamics.gdEdgesFromFinset`, `Dynamics.gdEdgesBetweenFinset`, `Dynamics.IsAdmissibleGDFrom`,
  `Dynamics.IsAdmissibleGDWord`, `Dynamics.gdPathInit`, `Dynamics.gdPathTerm`,
  `Dynamics.gdWordsFrom`, `Dynamics.gdWordsFromFinset`, `Dynamics.gdWordTruncate`,
  `Dynamics.gdWordMap`, `Dynamics.gdCell`, `Dynamics.IsMetricGraphDirected`,
  `Dynamics.gdHutchinsonOp`, `Dynamics.gdIncidenceMatrix`, `Dynamics.gdNormalizedMatrix`,
  `Dynamics.gdCylinderWeight`, `Dynamics.IsGDReferenceMeasure`
- `thm:mauldin-williams-and-reference-measure`: `Dynamics.contractingWith_gdHutchinsonOp`,
  `Dynamics.existsUnique_gdAttractor`, `Dynamics.gdAttractor_eq_iUnion_gdWordsFrom`,
  `Dynamics.gdIncidenceMatrix_mulVec`, `Dynamics.gdNormalizedMatrix_mulVec`,
  `Dynamics.sum_gdEdgesFromFinset_gdCylinderWeight`,
  `Dynamics.sum_gdWordsFromFinset_gdCylinderWeight`,
  `Dynamics.IsGDReferenceMeasure.measureReal_attractor`,
  `Dynamics.IsGDReferenceMeasure.sum_measureReal_gdCell_concat`,
  `Dynamics.IsGDReferenceMeasure.sum_measureReal_gdWordsFromFinset`
- `ex:metric-gd-two-cycle-witnesses`: `Dynamics.twoCycleInit`, `Dynamics.twoCycleTerm`,
  `Dynamics.twoCycleMaps`, `Dynamics.twoCycleAttractor`, `Dynamics.isMetricGraphDirected_twoCycle`,
  `Dynamics.isGDReferenceMeasure_twoCycle`, `Dynamics.exists_isMetricGraphDirected`,
  `Dynamics.exists_not_isMetricGraphDirected`, `Dynamics.exists_isGDReferenceMeasure`,
  `Dynamics.exists_not_isGDReferenceMeasure`
-/

@[expose] public section

namespace Dynamics

section DirectedGraphWords

open Set

variable {V Gamma X : Type*}

/-- The set $\Gamma(i) = \{\eta \in \Gamma \mid I(\eta) = i\}$ of directed edges leaving vertex
$i \in V$. -/
def gdEdgesFrom (I : Gamma → V) (i : V) : Set Gamma := {η : Gamma | I η = i}

lemma gdEdgesFrom_def (I : Gamma → V) (i : V) : gdEdgesFrom I i = {η : Gamma | I η = i} := rfl

@[simp, grind =] lemma mem_gdEdgesFrom_iff {I : Gamma → V} {i : V} {η : Gamma} :
    η ∈ gdEdgesFrom I i ↔ I η = i := Iff.rfl

/-- The set $\Gamma(i, j) = \{\eta \in \Gamma \mid I(\eta) = i,\; T(\eta) = j\}$ of directed
edges from $i$ to $j$. -/
def gdEdgesBetween (I T : Gamma → V) (i j : V) : Set Gamma := {η : Gamma | I η = i ∧ T η = j}

lemma gdEdgesBetween_def (I T : Gamma → V) (i j : V) :
    gdEdgesBetween I T i j = {η : Gamma | I η = i ∧ T η = j} := rfl

@[simp, grind =] lemma mem_gdEdgesBetween_iff {I T : Gamma → V} {i j : V} {η : Gamma} :
    η ∈ gdEdgesBetween I T i j ↔ I η = i ∧ T η = j := Iff.rfl

/-- The finite set $\Gamma(i)$ of directed edges leaving vertex $i \in V$. -/
def gdEdgesFromFinset [Fintype Gamma] [DecidableEq V] (I : Gamma → V) (i : V) : Finset Gamma :=
  Finset.univ.filter fun η : Gamma ↦ I η = i

lemma gdEdgesFromFinset_def [Fintype Gamma] [DecidableEq V] (I : Gamma → V) (i : V) :
    gdEdgesFromFinset I i = Finset.univ.filter (fun η : Gamma ↦ I η = i) := rfl

@[simp, grind =] lemma mem_gdEdgesFromFinset_iff [Fintype Gamma] [DecidableEq V] {I : Gamma → V}
    {i : V} {η : Gamma} : η ∈ gdEdgesFromFinset I i ↔ I η = i := by simp [gdEdgesFromFinset]

lemma coe_gdEdgesFromFinset [Fintype Gamma] [DecidableEq V] (I : Gamma → V) (i : V) :
    (gdEdgesFromFinset I i : Set Gamma) = gdEdgesFrom I i := by ext η; simp

/-- The finite set $\Gamma(i, j)$ of directed edges from $i$ to $j$. -/
def gdEdgesBetweenFinset [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) (i j : V) :
    Finset Gamma := Finset.univ.filter fun η : Gamma ↦ I η = i ∧ T η = j

lemma gdEdgesBetweenFinset_def [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) (i j : V) :
    gdEdgesBetweenFinset I T i j = Finset.univ.filter (fun η : Gamma ↦ I η = i ∧ T η = j) := rfl

@[simp, grind =] lemma mem_gdEdgesBetweenFinset_iff [Fintype Gamma] [DecidableEq V]
    {I T : Gamma → V} {i j : V} {η : Gamma} :
    η ∈ gdEdgesBetweenFinset I T i j ↔ I η = i ∧ T η = j := by simp [gdEdgesBetweenFinset]

lemma coe_gdEdgesBetweenFinset [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) (i j : V) :
    (gdEdgesBetweenFinset I T i j : Set Gamma) = gdEdgesBetween I T i j := by ext η; simp

/-- Partition of the outgoing edge finset $\Gamma(i)$ into disjoint edge finsets $\Gamma(i, j)$
over $j \in V$. -/
lemma gdEdgesFromFinset_eq_disjiUnion [Fintype V] [Fintype Gamma] [DecidableEq V]
    (I T : Gamma → V) (i : V) :
    gdEdgesFromFinset I i =
      Finset.univ.disjiUnion (fun j : V ↦ gdEdgesBetweenFinset I T i j)
        (by
          intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.mpr fun η h₁ h₂ ↦ ?_
          exact hne ((mem_gdEdgesBetweenFinset_iff.mp h₁).2.symm.trans
            (mem_gdEdgesBetweenFinset_iff.mp h₂).2)) := by
  ext η; simp

/-- A finite edge word $w \in \Gamma^*$ is admissible starting at vertex $i \in V$ if the empty
word is always admissible and $\eta :: u$ satisfies $I(\eta) = i$ with $u$ admissible from
$T(\eta)$. -/
def IsAdmissibleGDFrom (I T : Gamma → V) : V → List Gamma → Prop
  | _, [] => True
  | i, η :: w => I η = i ∧ IsAdmissibleGDFrom I T (T η) w

@[simp, grind =] lemma isAdmissibleGDFrom_nil (I T : Gamma → V) (i : V) :
    IsAdmissibleGDFrom I T i [] ↔ True := Iff.rfl

@[simp, grind =] lemma isAdmissibleGDFrom_cons (I T : Gamma → V) (i : V) (η : Gamma)
    (w : List Gamma) :
    IsAdmissibleGDFrom I T i (η :: w) ↔ I η = i ∧ IsAdmissibleGDFrom I T (T η) w := Iff.rfl

@[grind =] lemma isAdmissibleGDFrom_singleton (I T : Gamma → V) (i : V) (η : Gamma) :
    IsAdmissibleGDFrom I T i [η] ↔ I η = i := by simp

/-- A finite edge word $w \in \Gamma^*$ is admissible if every consecutive pair of edges matches
terminal to initial vertex. -/
def IsAdmissibleGDWord (I T : Gamma → V) : List Gamma → Prop
  | [] => True
  | η :: w => IsAdmissibleGDFrom I T (T η) w

@[simp, grind =] lemma isAdmissibleGDWord_nil (I T : Gamma → V) :
    IsAdmissibleGDWord I T [] ↔ True := Iff.rfl

@[simp, grind =] lemma isAdmissibleGDWord_cons (I T : Gamma → V) (η : Gamma) (w : List Gamma) :
    IsAdmissibleGDWord I T (η :: w) ↔ IsAdmissibleGDFrom I T (T η) w := Iff.rfl

lemma isAdmissibleGDWord_of_from {I T : Gamma → V} {i : V} {w : List Gamma}
    (hw : IsAdmissibleGDFrom I T i w) : IsAdmissibleGDWord I T w := by
  cases w with | nil => trivial | cons _ _ => exact hw.2

/-- Initial vertex of an edge path starting at $i$, returning $i$ on the empty word and $I(\eta)$
on $\eta :: w$. -/
def gdPathInit (I : Gamma → V) (i : V) : List Gamma → V
  | [] => i
  | η :: _ => I η

@[simp, grind =] lemma gdPathInit_nil (I : Gamma → V) (i : V) : gdPathInit I i [] = i := rfl

@[simp, grind =] lemma gdPathInit_cons (I : Gamma → V) (i : V) (η : Gamma) (w : List Gamma) :
    gdPathInit I i (η :: w) = I η := rfl

lemma gdPathInit_eq_of_isAdmissibleGDFrom {I T : Gamma → V} {i : V} {w : List Gamma}
    (hw : IsAdmissibleGDFrom I T i w) : gdPathInit I i w = i := by
  cases w with | nil => rfl | cons _ _ => exact hw.1

/-- Terminal vertex $T_i(w)$ of an edge path $w$ starting at $i \in V$, defined recursively by
$T_i(\emptyset) = i$ and $T_i(\eta :: w) = T_{T(\eta)}(w)$. -/
def gdPathTerm (T : Gamma → V) (i : V) : List Gamma → V
  | [] => i
  | η :: w => gdPathTerm T (T η) w

@[simp, grind =] lemma gdPathTerm_nil (T : Gamma → V) (i : V) : gdPathTerm T i [] = i := rfl

@[simp, grind =] lemma gdPathTerm_cons (T : Gamma → V) (i : V) (η : Gamma) (w : List Gamma) :
    gdPathTerm T i (η :: w) = gdPathTerm T (T η) w := rfl

@[simp, grind =] lemma gdPathTerm_singleton (T : Gamma → V) (i : V) (η : Gamma) :
    gdPathTerm T i [η] = T η := rfl

@[simp, grind =] lemma gdPathTerm_append (T : Gamma → V) (i : V) (w₁ w₂ : List Gamma) :
    gdPathTerm T i (w₁ ++ w₂) = gdPathTerm T (gdPathTerm T i w₁) w₂ := by
  induction w₁ generalizing i with | nil => rfl | cons η _ ih => exact ih (T η)

@[grind =] lemma gdPathTerm_concat (T : Gamma → V) (i : V) (w : List Gamma) (η : Gamma) :
    gdPathTerm T i (w ++ [η]) = T η := by rw [gdPathTerm_append, gdPathTerm_singleton]

lemma isAdmissibleGDFrom_append {I T : Gamma → V} {i : V} {w₁ w₂ : List Gamma} :
    IsAdmissibleGDFrom I T i (w₁ ++ w₂) ↔
      IsAdmissibleGDFrom I T i w₁ ∧ IsAdmissibleGDFrom I T (gdPathTerm T i w₁) w₂ := by
  induction w₁ generalizing i with
  | nil => simp
  | cons η _ ih =>
    simp only [List.cons_append, isAdmissibleGDFrom_cons, gdPathTerm_cons, ih, and_assoc]

lemma isAdmissibleGDFrom_concat {I T : Gamma → V} {i : V} {w : List Gamma} {η : Gamma} :
    IsAdmissibleGDFrom I T i (w ++ [η]) ↔ IsAdmissibleGDFrom I T i w ∧ I η = gdPathTerm T i w := by
  rw [isAdmissibleGDFrom_append, isAdmissibleGDFrom_singleton]

/-- The set $\Gamma_m(i)$ of admissible edge words of length $m$ starting at vertex $i \in V$. -/
def gdWordsFrom (I T : Gamma → V) (i : V) (m : ℕ) : Set (List Gamma) :=
  {w : List Gamma | w.length = m ∧ IsAdmissibleGDFrom I T i w}

lemma gdWordsFrom_def (I T : Gamma → V) (i : V) (m : ℕ) :
    gdWordsFrom I T i m = {w : List Gamma | w.length = m ∧ IsAdmissibleGDFrom I T i w} := rfl

@[simp, grind =] lemma mem_gdWordsFrom_iff {I T : Gamma → V} {i : V} {m : ℕ} {w : List Gamma} :
    w ∈ gdWordsFrom I T i m ↔ w.length = m ∧ IsAdmissibleGDFrom I T i w := Iff.rfl

@[simp] lemma gdWordsFrom_zero (I T : Gamma → V) (i : V) : gdWordsFrom I T i 0 = {[]} := by
  ext w; simp only [mem_gdWordsFrom_iff, List.length_eq_zero_iff, mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ trivial⟩⟩

/-- The finite set $\Gamma_m(i)$ of admissible edge words of length $m$ starting at vertex
$i \in V$. -/
def gdWordsFromFinset [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) :
    V → ℕ → Finset (List Gamma)
  | _, 0 => {[]}
  | i, m + 1 =>
    (gdEdgesFromFinset I i).disjiUnion
      (fun η : Gamma ↦
        (gdWordsFromFinset I T (T η) m).map
          ⟨fun u ↦ η :: u, by intro _ _ h; exact (List.cons.inj h).2⟩)
      (by
        intro η₁ _ η₂ _ hne
        refine Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ ?_
        rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h₂ with ⟨_, _, hcons⟩
        exact hne (List.cons.inj hcons).1.symm)

lemma gdWordsFromFinset_zero [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) (i : V) :
    gdWordsFromFinset I T i 0 = {[]} := rfl

@[simp, grind =]
lemma mem_gdWordsFromFinset_iff [Fintype Gamma] [DecidableEq V] {I T : Gamma → V} {i : V}
    {m : ℕ} {w : List Gamma} :
    w ∈ gdWordsFromFinset I T i m ↔ w.length = m ∧ IsAdmissibleGDFrom I T i w := by
  induction m generalizing i w with
  | zero =>
    simp only [gdWordsFromFinset, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ trivial⟩, fun h ↦ h.1⟩
  | succ m ih =>
    rw [gdWordsFromFinset, Finset.mem_disjiUnion]
    simp only [mem_gdEdgesFromFinset_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨η, hη, u, hu, rfl⟩
      rcases ih.mp hu with ⟨hlen, hadm⟩
      exact ⟨by simp [hlen], hη, hadm⟩
    · rintro ⟨hlen, hadm⟩
      cases w with
      | nil => simp at hlen
      | cons η u => exact ⟨η, hadm.1, u, ih.mpr ⟨Nat.succ.inj hlen, hadm.2⟩, rfl⟩

lemma coe_gdWordsFromFinset [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) (i : V) (m : ℕ) :
    (gdWordsFromFinset I T i m : Set (List Gamma)) = gdWordsFrom I T i m := by ext w; simp

/-- Prefix truncation $[w]_n$ of a finite edge word $w \in \Gamma^*$ to length at most $n$. -/
def gdWordTruncate (w : List Gamma) (n : ℕ) : List Gamma := w.take n

lemma gdWordTruncate_def (w : List Gamma) (n : ℕ) : gdWordTruncate w n = w.take n := rfl

@[simp, grind =] lemma gdWordTruncate_zero (w : List Gamma) : gdWordTruncate w 0 = [] := rfl

@[simp, grind =] lemma length_gdWordTruncate (w : List Gamma) (n : ℕ) :
    (gdWordTruncate w n).length = min n w.length := List.length_take

lemma isAdmissibleGDFrom_gdWordTruncate {I T : Gamma → V} {i : V} {w : List Gamma}
    (hw : IsAdmissibleGDFrom I T i w) (n : ℕ) :
    IsAdmissibleGDFrom I T i (gdWordTruncate w n) := by
  induction n generalizing i w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp [gdWordTruncate]
    | cons η u =>
      simp only [gdWordTruncate, List.take_succ_cons, isAdmissibleGDFrom_cons]
      exact ⟨hw.1, ih hw.2⟩

/-- The composite edge map $\Phi_w = \Phi_{\eta_1} \circ \cdots \circ \Phi_{\eta_m}$ for a finite
edge word $w = \eta_1 \cdots \eta_m \in \Gamma^*$. -/
def gdWordMap (Φ : Gamma → X → X) (w : List Gamma) : X → X := w.foldr (fun η g ↦ Φ η ∘ g) id

lemma gdWordMap_def (Φ : Gamma → X → X) (w : List Gamma) :
    gdWordMap Φ w = w.foldr (fun η g ↦ Φ η ∘ g) id := rfl

@[simp, grind =] lemma gdWordMap_nil (Φ : Gamma → X → X) : gdWordMap Φ [] = id := rfl

@[simp, grind =] lemma gdWordMap_cons (Φ : Gamma → X → X) (η : Gamma) (w : List Gamma) :
    gdWordMap Φ (η :: w) = Φ η ∘ gdWordMap Φ w := rfl

@[simp, grind =] lemma gdWordMap_singleton (Φ : Gamma → X → X) (η : Gamma) :
    gdWordMap Φ [η] = Φ η := rfl

@[simp, grind =] lemma gdWordMap_append (Φ : Gamma → X → X) (w₁ w₂ : List Gamma) :
    gdWordMap Φ (w₁ ++ w₂) = gdWordMap Φ w₁ ∘ gdWordMap Φ w₂ := by
  induction w₁ with
  | nil => rfl
  | cons η _ ih => rw [List.cons_append, gdWordMap_cons, gdWordMap_cons, ih]; rfl

/-- The graph-directed cylinder cell $D_w = \Phi_w(D_{T_i(w)})$ associated with a starting vertex
$i \in V$ and edge word $w \in \Gamma^*$. -/
def gdCell (T : Gamma → V) (Φ : Gamma → X → X) (D : V → Set X) (i : V) (w : List Gamma) : Set X :=
  gdWordMap Φ w '' D (gdPathTerm T i w)

lemma gdCell_def (T : Gamma → V) (Φ : Gamma → X → X) (D : V → Set X) (i : V) (w : List Gamma) :
    gdCell T Φ D i w = gdWordMap Φ w '' D (gdPathTerm T i w) := rfl

@[simp, grind =] lemma gdCell_nil (T : Gamma → V) (Φ : Gamma → X → X) (D : V → Set X) (i : V) :
    gdCell T Φ D i [] = D i := by simp [gdCell]

@[simp, grind =] lemma gdCell_cons (T : Gamma → V) (Φ : Gamma → X → X) (D : V → Set X) (i : V)
    (η : Gamma) (w : List Gamma) : gdCell T Φ D i (η :: w) = Φ η '' gdCell T Φ D (T η) w := by
  simp [gdCell, image_comp]

lemma gdCell_append (T : Gamma → V) (Φ : Gamma → X → X) (D : V → Set X) (i : V)
    (w₁ w₂ : List Gamma) :
    gdCell T Φ D i (w₁ ++ w₂) = gdWordMap Φ w₁ '' gdCell T Φ D (gdPathTerm T i w₁) w₂ := by
  rw [gdCell_def, gdCell_def, gdWordMap_append, gdPathTerm_append, image_comp]

end DirectedGraphWords

section MetricGraphDirectedAttractor

open Set TopologicalSpace Metric
open scoped NNReal ENNReal

variable {V Gamma X : Type*}

/-- An unbundled Mauldin–Williams metric graph-directed iterated function system on a metric space
$X$: every vertex has at least one outgoing edge, each edge contraction factor satisfies
$0 < c(\eta) < 1$ with $\Phi_\eta$ being $c(\eta)$-Lipschitz, and $(D_i)_{i \in V}$ is a family
of nonempty compact sets satisfying $D_i = \bigcup_{\eta \in \Gamma(i)} \Phi_\eta(D_{T(\eta)})$. -/
def IsMetricGraphDirected [MetricSpace X] (I T : Gamma → V) (Φ : Gamma → X → X)
    (c : Gamma → ℝ) (D : V → Set X) : Prop :=
  (∀ i : V, (gdEdgesFrom I i).Nonempty) ∧
    (∀ η : Gamma, 0 < c η ∧ c η < 1) ∧
    (∀ η : Gamma, LipschitzWith (Real.toNNReal (c η)) (Φ η)) ∧
    (∀ i : V, (D i).Nonempty ∧ IsCompact (D i) ∧
      D i = ⋃ η ∈ gdEdgesFrom I i, Φ η '' D (T η))

lemma isMetricGraphDirected_def [MetricSpace X] (I T : Gamma → V) (Φ : Gamma → X → X)
    (c : Gamma → ℝ) (D : V → Set X) :
    IsMetricGraphDirected I T Φ c D = ((∀ i : V, (gdEdgesFrom I i).Nonempty) ∧
      (∀ η : Gamma, 0 < c η ∧ c η < 1) ∧
      (∀ η : Gamma, LipschitzWith (Real.toNNReal (c η)) (Φ η)) ∧
      (∀ i : V, (D i).Nonempty ∧ IsCompact (D i) ∧
        D i = ⋃ η ∈ gdEdgesFrom I i, Φ η '' D (T η))) := rfl

@[simp, grind =] lemma isMetricGraphDirected_iff [MetricSpace X] {I T : Gamma → V}
    {Φ : Gamma → X → X} {c : Gamma → ℝ} {D : V → Set X} :
    IsMetricGraphDirected I T Φ c D ↔ (∀ i : V, (gdEdgesFrom I i).Nonempty) ∧
      (∀ η : Gamma, 0 < c η ∧ c η < 1) ∧
      (∀ η : Gamma, LipschitzWith (Real.toNNReal (c η)) (Φ η)) ∧
      (∀ i : V, (D i).Nonempty ∧ IsCompact (D i) ∧
        D i = ⋃ η ∈ gdEdgesFrom I i, Φ η '' D (T η)) := Iff.rfl

lemma IsMetricGraphDirected.edgesFrom_nonempty [MetricSpace X] {I T : Gamma → V}
    {Φ : Gamma → X → X} {c : Gamma → ℝ} {D : V → Set X}
    (h : IsMetricGraphDirected I T Φ c D) (i : V) : (gdEdgesFrom I i).Nonempty := h.1 i

lemma IsMetricGraphDirected.pos [MetricSpace X] {I T : Gamma → V} {Φ : Gamma → X → X}
    {c : Gamma → ℝ} {D : V → Set X} (h : IsMetricGraphDirected I T Φ c D) (η : Gamma) :
    0 < c η := (h.2.1 η).1

lemma IsMetricGraphDirected.lt_one [MetricSpace X] {I T : Gamma → V} {Φ : Gamma → X → X}
    {c : Gamma → ℝ} {D : V → Set X} (h : IsMetricGraphDirected I T Φ c D) (η : Gamma) :
    c η < 1 := (h.2.1 η).2

lemma IsMetricGraphDirected.lipschitzWith [MetricSpace X] {I T : Gamma → V} {Φ : Gamma → X → X}
    {c : Gamma → ℝ} {D : V → Set X} (h : IsMetricGraphDirected I T Φ c D) (η : Gamma) :
    LipschitzWith (Real.toNNReal (c η)) (Φ η) := h.2.2.1 η

lemma IsMetricGraphDirected.continuous [MetricSpace X] {I T : Gamma → V} {Φ : Gamma → X → X}
    {c : Gamma → ℝ} {D : V → Set X} (h : IsMetricGraphDirected I T Φ c D) (η : Gamma) :
    Continuous (Φ η) := (h.lipschitzWith η).continuous

lemma IsMetricGraphDirected.nonempty [MetricSpace X] {I T : Gamma → V} {Φ : Gamma → X → X}
    {c : Gamma → ℝ} {D : V → Set X} (h : IsMetricGraphDirected I T Φ c D) (i : V) :
    (D i).Nonempty := (h.2.2.2 i).1

lemma IsMetricGraphDirected.isCompact [MetricSpace X] {I T : Gamma → V} {Φ : Gamma → X → X}
    {c : Gamma → ℝ} {D : V → Set X} (h : IsMetricGraphDirected I T Φ c D) (i : V) :
    IsCompact (D i) := (h.2.2.2 i).2.1

lemma IsMetricGraphDirected.eq_biUnion [MetricSpace X] {I T : Gamma → V} {Φ : Gamma → X → X}
    {c : Gamma → ℝ} {D : V → Set X} (h : IsMetricGraphDirected I T Φ c D) (i : V) :
    D i = ⋃ η ∈ gdEdgesFrom I i, Φ η '' D (T η) := (h.2.2.2 i).2.2

/-- The graph-directed Hutchinson operator on `V → TopologicalSpace.NonemptyCompacts X`, sending
$(A_i)_{i \in V}$ to $(\bigcup_{\eta \in \Gamma(i)} \Phi_\eta(A_{T(\eta)}))_{i \in V}$. -/
def gdHutchinsonOp [TopologicalSpace X] [Finite Gamma] (I T : Gamma → V) (Φ : Gamma → X → X)
    (hout : ∀ i : V, (gdEdgesFrom I i).Nonempty)
    (hcont : ∀ η : Gamma, Continuous (Φ η))
    (A : V → NonemptyCompacts X) : V → NonemptyCompacts X :=
  fun i ↦
    { carrier := ⋃ η ∈ gdEdgesFrom I i, Φ η '' (A (T η) : Set X)
      isCompact' := isCompact_iUnion fun η ↦
        isCompact_iUnion fun _ ↦ ((A (T η)).map (Φ η) (hcont η)).isCompact
      nonempty' :=
        let ⟨η₀, hη₀⟩ := hout i
        ((A (T η₀)).map (Φ η₀) (hcont η₀)).nonempty.mono
          (subset_biUnion_of_mem (u := fun η ↦ Φ η '' (A (T η) : Set X)) hη₀) }

lemma gdHutchinsonOp_def [TopologicalSpace X] [Finite Gamma] (I T : Gamma → V) (Φ : Gamma → X → X)
    (hout : ∀ i : V, (gdEdgesFrom I i).Nonempty) (hcont : ∀ η : Gamma, Continuous (Φ η))
    (A : V → NonemptyCompacts X) (i : V) :
    (gdHutchinsonOp I T Φ hout hcont A i : Set X) =
      ⋃ η ∈ gdEdgesFrom I i, Φ η '' (A (T η) : Set X) := rfl

@[simp, norm_cast, grind =]
lemma coe_gdHutchinsonOp [TopologicalSpace X] [Finite Gamma] (I T : Gamma → V) (Φ : Gamma → X → X)
    (hout : ∀ i : V, (gdEdgesFrom I i).Nonempty) (hcont : ∀ η : Gamma, Continuous (Φ η))
    (A : V → NonemptyCompacts X) (i : V) :
    (gdHutchinsonOp I T Φ hout hcont A i : Set X) =
      ⋃ η ∈ gdEdgesFrom I i, Φ η '' (A (T η) : Set X) := rfl

/-- Strict contractivity of `Dynamics.gdHutchinsonOp` on `V → TopologicalSpace.NonemptyCompacts X`
with respect to the supremum Hausdorff extended metric, with contraction factor
$\sup_{\eta \in \Gamma} \max(c(\eta), 0) < 1$. -/
theorem contractingWith_gdHutchinsonOp [Fintype V] [Fintype Gamma] [MetricSpace X]
    {I T : Gamma → V} {Φ : Gamma → X → X} {c : Gamma → ℝ}
    (hout : ∀ i : V, (gdEdgesFrom I i).Nonempty)
    (hc : ∀ η : Gamma, 0 < c η ∧ c η < 1)
    (hlip : ∀ η : Gamma, LipschitzWith (Real.toNNReal (c η)) (Φ η)) :
    ContractingWith (Finset.univ.sup fun η : Gamma ↦ Real.toNNReal (c η))
      (gdHutchinsonOp I T Φ hout (fun η ↦ (hlip η).continuous)) := by
  set r : ℝ≥0 := Finset.univ.sup fun η : Gamma ↦ Real.toNNReal (c η)
  have hr_lt : r < 1 :=
    (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun η _ ↦
      Real.toNNReal_lt_one.mpr (hc η).2
  refine ⟨hr_lt, fun A B ↦ ?_⟩
  rw [edist_pi_def]
  refine Finset.sup_le fun i _ ↦ ?_
  change hausdorffEDist (gdHutchinsonOp I T Φ hout _ A i : Set X)
      (gdHutchinsonOp I T Φ hout _ B i : Set X) ≤ _
  rw [coe_gdHutchinsonOp, coe_gdHutchinsonOp, biUnion_eq_iUnion, biUnion_eq_iUnion]
  refine hausdorffEDist_iUnion_le.trans (iSup_le fun η ↦ ?_)
  have hlip_r : LipschitzWith r (Φ η.val) :=
    (hlip η.val).weaken (Finset.le_sup (f :=
      fun e : Gamma ↦ Real.toNNReal (c e)) (Finset.mem_univ _))
  have hr_ne : r ≠ 0 := ne_of_gt <| lt_of_lt_of_le (Real.toNNReal_pos.mpr (hc η.val).1)
    (Finset.le_sup (f := fun e : Gamma ↦ Real.toNNReal (c e)) (Finset.mem_univ _))
  calc hausdorffEDist (Φ η.val '' (A (T η.val) : Set X)) (Φ η.val '' (B (T η.val) : Set X))
      ≤ r * hausdorffEDist (A (T η.val) : Set X) (B (T η.val) : Set X) :=
        hlip_r.hausdorffEDist_image_le hr_ne (A (T η.val) : Set X) (B (T η.val) : Set X)
    _ = r * edist (A (T η.val)) (B (T η.val)) := rfl
    _ ≤ r * edist A B := mul_le_mul_right (edist_le_pi_edist A B (T η.val)) _

/-- Mauldin–Williams existence and uniqueness theorem: on a nonempty complete metric space $X$,
every finite metric graph-directed contraction system with at least one outgoing edge per vertex
admits a unique family $(D_i)_{i \in V}$ of nonempty compact attractors satisfying
`Dynamics.IsMetricGraphDirected`. -/
theorem existsUnique_gdAttractor [Finite V] [Finite Gamma]
    [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {I T : Gamma → V} {Φ : Gamma → X → X} {c : Gamma → ℝ}
    (hout : ∀ i : V, (gdEdgesFrom I i).Nonempty)
    (hc : ∀ η : Gamma, 0 < c η ∧ c η < 1)
    (hlip : ∀ η : Gamma, LipschitzWith (Real.toNNReal (c η)) (Φ η)) :
    ∃! D : V → Set X, IsMetricGraphDirected I T Φ c D := by
  cases nonempty_fintype V
  cases nonempty_fintype Gamma
  have hcont : ∀ η : Gamma, Continuous (Φ η) := fun η ↦ (hlip η).continuous
  have hcontr := contractingWith_gdHutchinsonOp (V := V) (T := T) hout hc hlip
  let K : V → NonemptyCompacts X := hcontr.fixedPoint _
  have hK_fix : gdHutchinsonOp I T Φ hout hcont K = K := hcontr.fixedPoint_isFixedPt
  refine ⟨fun i ↦ (K i : Set X), ⟨hout, hc, hlip, fun i ↦ ⟨(K i).nonempty, (K i).isCompact, ?_⟩⟩,
    fun D hD ↦ ?_⟩
  · exact (congr_arg (fun F : V → NonemptyCompacts X ↦ (F i : Set X)) hK_fix).symm
  · let KD : V → NonemptyCompacts X := fun i ↦ ⟨⟨D i, hD.isCompact i⟩, hD.nonempty i⟩
    have hKD_fix : gdHutchinsonOp I T Φ hout hcont KD = KD :=
      funext fun i ↦ NonemptyCompacts.ext (hD.eq_biUnion i).symm
    have hEq : KD = K := hcontr.fixedPoint_unique hKD_fix
    exact funext fun i ↦ congr_arg (fun F : V → NonemptyCompacts X ↦ (F i : Set X)) hEq

/-- $m$-step decomposition of a graph-directed attractor family into admissible level-$m$ cells:
$D_i = \bigcup_{w \in \Gamma_m(i)} \Phi_w(D_{T_i(w)})$. -/
theorem gdAttractor_eq_iUnion_gdWordsFrom {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X}
    (hD : ∀ i : V, D i = ⋃ η ∈ gdEdgesFrom I i, Φ η '' D (T η)) (m : ℕ) (i : V) :
    D i = ⋃ w ∈ gdWordsFrom I T i m, gdCell T Φ D i w := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    ext x; simp only [mem_iUnion, mem_gdWordsFrom_iff]
    constructor
    · intro hx
      rcases mem_iUnion₂.mp (hD i ▸ hx) with ⟨η, hη, y, hy, rfl⟩
      rcases mem_iUnion₂.mp (ih (T η) ▸ hy) with ⟨u, hu, hyu⟩
      rcases mem_gdWordsFrom_iff.mp hu with ⟨hlen, hadm⟩
      exact ⟨η :: u, ⟨by simp [hlen], mem_gdEdgesFrom_iff.mp hη, hadm⟩,
        by rw [gdCell_cons]; exact mem_image_of_mem (Φ η) hyu⟩
    · rintro ⟨w, ⟨hlen, hadm⟩, hxw⟩
      cases w with
      | nil => simp at hlen
      | cons η u =>
        rw [gdCell_cons] at hxw; rcases hxw with ⟨y, hyu, rfl⟩
        have hyD : y ∈ D (T η) :=
          (ih (T η)).symm ▸ mem_iUnion₂.mpr ⟨u, ⟨Nat.succ.inj hlen, hadm.2⟩, hyu⟩
        exact (hD i).symm ▸ mem_iUnion₂.mpr ⟨η, mem_gdEdgesFrom_iff.mpr hadm.1, ⟨y, hyD, rfl⟩⟩

lemma gdCell_subset_attractor {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X}
    (hD : ∀ i : V, D i = ⋃ η ∈ gdEdgesFrom I i, Φ η '' D (T η))
    {i : V} {w : List Gamma} (hw : IsAdmissibleGDFrom I T i w) : gdCell T Φ D i w ⊆ D i := by
  rw [gdAttractor_eq_iUnion_gdWordsFrom hD w.length i]
  exact subset_biUnion_of_mem (u := fun u ↦ gdCell T Φ D i u) (mem_gdWordsFrom_iff.mpr ⟨rfl, hw⟩)

end MetricGraphDirectedAttractor

section IncidenceAndReferenceMeasures

open Set Matrix MeasureTheory
open scoped ENNReal

variable {V Gamma X : Type*}

/-- The real incidence matrix $A_{ij} = |\Gamma(i, j)|$ of a finite directed multigraph
$(V, \Gamma, I, T)$. -/
def gdIncidenceMatrix [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ((gdEdgesBetweenFinset I T i j).card : ℝ)

lemma gdIncidenceMatrix_def [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) :
    gdIncidenceMatrix I T = Matrix.of fun i j ↦ ((gdEdgesBetweenFinset I T i j).card : ℝ) := rfl

@[simp, grind =] lemma gdIncidenceMatrix_apply [Fintype Gamma] [DecidableEq V] (I T : Gamma → V)
    (i j : V) : gdIncidenceMatrix I T i j = ((gdEdgesBetweenFinset I T i j).card : ℝ) := rfl

lemma gdIncidenceMatrix_nonneg [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) (i j : V) :
    0 ≤ gdIncidenceMatrix I T i j := Nat.cast_nonneg _

/-- Action of `Dynamics.gdIncidenceMatrix` on a vertex vector $b : V \to \mathbb{R}$:
$(A b)_i = \sum_{\eta \in \Gamma(i)} b(T(\eta))$. -/
theorem gdIncidenceMatrix_mulVec [Fintype V] [Fintype Gamma] [DecidableEq V]
    (I T : Gamma → V) (b : V → ℝ) (i : V) :
    (gdIncidenceMatrix I T *ᵥ b) i = ∑ η ∈ gdEdgesFromFinset I i, b (T η) := by
  rw [mulVec, dotProduct, gdEdgesFromFinset_eq_disjiUnion I T i, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∑ η ∈ gdEdgesBetweenFinset I T i j, b (T η) =
      ∑ _η ∈ gdEdgesBetweenFinset I T i j, b j :=
    Finset.sum_congr rfl fun η hη ↦ congr_arg b (mem_gdEdgesBetweenFinset_iff.mp hη).2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, gdIncidenceMatrix_apply]

/-- The normalized incidence matrix $\tilde{A} = \psi^{-1} A$ for a scaling parameter
$\psi \in \mathbb{R}$. -/
noncomputable def gdNormalizedMatrix [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) (ψ : ℝ) :
    Matrix V V ℝ := ψ⁻¹ • gdIncidenceMatrix I T

lemma gdNormalizedMatrix_def [Fintype Gamma] [DecidableEq V] (I T : Gamma → V) (ψ : ℝ) :
    gdNormalizedMatrix I T ψ = ψ⁻¹ • gdIncidenceMatrix I T := rfl

@[simp, grind =] lemma gdNormalizedMatrix_apply [Fintype Gamma] [DecidableEq V] (I T : Gamma → V)
    (ψ : ℝ) (i j : V) :
    gdNormalizedMatrix I T ψ i j = ψ⁻¹ * ((gdEdgesBetweenFinset I T i j).card : ℝ) := rfl

/-- Action of `Dynamics.gdNormalizedMatrix` on a vertex vector $b : V \to \mathbb{R}$:
$(\tilde{A} b)_i = \psi^{-1} \sum_{\eta \in \Gamma(i)} b(T(\eta))$. -/
theorem gdNormalizedMatrix_mulVec [Fintype V] [Fintype Gamma] [DecidableEq V]
    (I T : Gamma → V) (ψ : ℝ) (b : V → ℝ) (i : V) :
    (gdNormalizedMatrix I T ψ *ᵥ b) i = ψ⁻¹ * ∑ η ∈ gdEdgesFromFinset I i, b (T η) := by
  rw [gdNormalizedMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    gdIncidenceMatrix_mulVec]

/-- The cylinder weight $\psi^{-|w|} b(T_i(w))$ associated with scaling factor $\psi$, eigenvector
$b$, starting vertex $i$, and finite edge word $w$. -/
noncomputable def gdCylinderWeight (T : Gamma → V) (ψ : ℝ) (b : V → ℝ) (i : V) (w : List Gamma) :
    ℝ := b (gdPathTerm T i w) / ψ ^ w.length

lemma gdCylinderWeight_def (T : Gamma → V) (ψ : ℝ) (b : V → ℝ) (i : V) (w : List Gamma) :
    gdCylinderWeight T ψ b i w = b (gdPathTerm T i w) / ψ ^ w.length := rfl

@[simp, grind =] lemma gdCylinderWeight_nil (T : Gamma → V) (ψ : ℝ) (b : V → ℝ) (i : V) :
    gdCylinderWeight T ψ b i [] = b i := by simp [gdCylinderWeight]

lemma gdCylinderWeight_pos {T : Gamma → V} {ψ : ℝ} {b : V → ℝ}
    (hψ : 0 < ψ) (hb : ∀ j : V, 0 < b j) (i : V) (w : List Gamma) :
    0 < gdCylinderWeight T ψ b i w := div_pos (hb _) (pow_pos hψ _)

/-- One-step Kolmogorov consistency of cylinder weights for a right $1$-eigenvector $b$ of
$\tilde{A} = \psi^{-1} A$:
$\sum_{\eta \in \Gamma(T_i(w))} \psi^{-|w \eta|} b(T(\eta)) = \psi^{-|w|} b(T_i(w))$. -/
theorem sum_gdEdgesFromFinset_gdCylinderWeight [Fintype V] [Fintype Gamma] [DecidableEq V]
    {I T : Gamma → V} {ψ : ℝ} {b : V → ℝ}
    (hb : gdNormalizedMatrix I T ψ *ᵥ b = b) (i : V) (w : List Gamma) :
    ∑ η ∈ gdEdgesFromFinset I (gdPathTerm T i w), gdCylinderWeight T ψ b i (w ++ [η]) =
      gdCylinderWeight T ψ b i w := by
  have heig : ψ⁻¹ * ∑ η ∈ gdEdgesFromFinset I (gdPathTerm T i w), b (T η) =
      b (gdPathTerm T i w) := by
    rw [← gdNormalizedMatrix_mulVec]; exact congr_fun hb (gdPathTerm T i w)
  have hterm : ∀ η : Gamma,
      gdCylinderWeight T ψ b i (w ++ [η]) = (ψ ^ w.length)⁻¹ * (ψ⁻¹ * b (T η)) := fun η ↦ by
    rw [gdCylinderWeight_def, gdPathTerm_concat, List.length_append, List.length_singleton,
      pow_succ, div_eq_inv_mul, mul_inv, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum, heig, gdCylinderWeight_def, div_eq_inv_mul]

/-- Total level-$m$ cylinder weight identity: for a right $1$-eigenvector $b$ of
$\tilde{A} = \psi^{-1} A$, $\sum_{w \in \Gamma_m(i)} \psi^{-m} b(T_i(w)) = b_i$. -/
theorem sum_gdWordsFromFinset_gdCylinderWeight [Fintype V] [Fintype Gamma] [DecidableEq V]
    {I T : Gamma → V} {ψ : ℝ} {b : V → ℝ}
    (hb : gdNormalizedMatrix I T ψ *ᵥ b = b) (i : V) (m : ℕ) :
    ∑ w ∈ gdWordsFromFinset I T i m, gdCylinderWeight T ψ b i w = b i := by
  induction m generalizing i with
  | zero => simp [gdWordsFromFinset]
  | succ m ih =>
    rw [gdWordsFromFinset, Finset.sum_disjiUnion]
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    have hstep : ∀ η : Gamma,
        ∑ u ∈ gdWordsFromFinset I T (T η) m, gdCylinderWeight T ψ b i (η :: u) =
          ψ⁻¹ * b (T η) := fun η ↦ by
      have hcons : ∀ u : List Gamma,
          gdCylinderWeight T ψ b i (η :: u) = ψ⁻¹ * gdCylinderWeight T ψ b (T η) u := fun u ↦ by
        rw [gdCylinderWeight_def, gdCylinderWeight_def, gdPathTerm_cons, List.length_cons,
          pow_succ', div_eq_inv_mul, div_eq_inv_mul, mul_inv, mul_assoc]
      simp_rw [hcons, ← Finset.mul_sum, ih (T η)]
    simp_rw [hstep, ← Finset.mul_sum, ← gdNormalizedMatrix_mulVec]
    exact congr_fun hb i

/-- A family of finite Borel measures $(\kappa_i)_{i \in V}$ forms a graph-directed reference
measure family for $(I, T, \Phi, D)$ with spectral parameter $\psi > 0$ and strictly positive
right $1$-eigenvector $b$ of $\tilde{A} = \psi^{-1} A$ if each $\kappa_i$ is finite, supported on
$D_i$, and assigns cylinder weight $\psi^{-|w|} b(T_i(w))$ to every admissible cell
$D_w = \Phi_w(D_{T_i(w)})$. -/
def IsGDReferenceMeasure [MeasurableSpace X] [Fintype V] [Fintype Gamma] [DecidableEq V]
    (I T : Gamma → V) (Φ : Gamma → X → X) (D : V → Set X) (ψ : ℝ) (b : V → ℝ)
    (κ : V → Measure X) : Prop :=
  0 < ψ ∧ (∀ i : V, 0 < b i) ∧ (gdNormalizedMatrix I T ψ *ᵥ b = b) ∧
    (∀ i : V, IsFiniteMeasure (κ i)) ∧ (∀ i : V, κ i (D i)ᶜ = 0) ∧
    (∀ (i : V) (w : List Gamma), IsAdmissibleGDFrom I T i w →
      (κ i).real (gdCell T Φ D i w) = gdCylinderWeight T ψ b i w)

lemma isGDReferenceMeasure_def [MeasurableSpace X] [Fintype V] [Fintype Gamma] [DecidableEq V]
    (I T : Gamma → V) (Φ : Gamma → X → X) (D : V → Set X) (ψ : ℝ) (b : V → ℝ)
    (κ : V → Measure X) :
    IsGDReferenceMeasure I T Φ D ψ b κ =
      (0 < ψ ∧ (∀ i : V, 0 < b i) ∧ (gdNormalizedMatrix I T ψ *ᵥ b = b) ∧
        (∀ i : V, IsFiniteMeasure (κ i)) ∧ (∀ i : V, κ i (D i)ᶜ = 0) ∧
        (∀ (i : V) (w : List Gamma), IsAdmissibleGDFrom I T i w →
          (κ i).real (gdCell T Φ D i w) = gdCylinderWeight T ψ b i w)) := rfl

@[simp, grind =] lemma isGDReferenceMeasure_iff [MeasurableSpace X] [Fintype V] [Fintype Gamma]
    [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X} {ψ : ℝ} {b : V → ℝ}
    {κ : V → Measure X} :
    IsGDReferenceMeasure I T Φ D ψ b κ ↔
      0 < ψ ∧ (∀ i : V, 0 < b i) ∧ (gdNormalizedMatrix I T ψ *ᵥ b = b) ∧
        (∀ i : V, IsFiniteMeasure (κ i)) ∧ (∀ i : V, κ i (D i)ᶜ = 0) ∧
        (∀ (i : V) (w : List Gamma), IsAdmissibleGDFrom I T i w →
          (κ i).real (gdCell T Φ D i w) = gdCylinderWeight T ψ b i w) := Iff.rfl

lemma IsGDReferenceMeasure.psi_pos [MeasurableSpace X] [Fintype V] [Fintype Gamma] [DecidableEq V]
    {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X} {ψ : ℝ} {b : V → ℝ} {κ : V → Measure X}
    (h : IsGDReferenceMeasure I T Φ D ψ b κ) : 0 < ψ := h.1

lemma IsGDReferenceMeasure.eigenvector_pos [MeasurableSpace X] [Fintype V] [Fintype Gamma]
    [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X} {ψ : ℝ} {b : V → ℝ}
    {κ : V → Measure X} (h : IsGDReferenceMeasure I T Φ D ψ b κ) (i : V) : 0 < b i := h.2.1 i

lemma IsGDReferenceMeasure.eigenvector_eq [MeasurableSpace X] [Fintype V] [Fintype Gamma]
    [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X} {ψ : ℝ} {b : V → ℝ}
    {κ : V → Measure X} (h : IsGDReferenceMeasure I T Φ D ψ b κ) :
    gdNormalizedMatrix I T ψ *ᵥ b = b := h.2.2.1

lemma IsGDReferenceMeasure.isFiniteMeasure [MeasurableSpace X] [Fintype V] [Fintype Gamma]
    [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X} {ψ : ℝ} {b : V → ℝ}
    {κ : V → Measure X} (h : IsGDReferenceMeasure I T Φ D ψ b κ) (i : V) :
    IsFiniteMeasure (κ i) := h.2.2.2.1 i

lemma IsGDReferenceMeasure.measure_compl [MeasurableSpace X] [Fintype V] [Fintype Gamma]
    [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X} {ψ : ℝ} {b : V → ℝ}
    {κ : V → Measure X} (h : IsGDReferenceMeasure I T Φ D ψ b κ) (i : V) :
    κ i (D i)ᶜ = 0 := h.2.2.2.2.1 i

lemma IsGDReferenceMeasure.measureReal_gdCell [MeasurableSpace X] [Fintype V] [Fintype Gamma]
    [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X} {ψ : ℝ} {b : V → ℝ}
    {κ : V → Measure X} (h : IsGDReferenceMeasure I T Φ D ψ b κ)
    (i : V) {w : List Gamma} (hw : IsAdmissibleGDFrom I T i w) :
    (κ i).real (gdCell T Φ D i w) = gdCylinderWeight T ψ b i w := h.2.2.2.2.2 i w hw

/-- Total reference measure of each graph-directed attractor equals the eigenvector entry:
$\kappa_i(D_i) = b_i$. -/
theorem IsGDReferenceMeasure.measureReal_attractor [MeasurableSpace X] [Fintype V] [Fintype Gamma]
    [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X} {ψ : ℝ} {b : V → ℝ}
    {κ : V → Measure X} (h : IsGDReferenceMeasure I T Φ D ψ b κ) (i : V) :
    (κ i).real (D i) = b i := by simpa using h.measureReal_gdCell i (w := []) trivial

/-- One-step cylinder additivity of a graph-directed reference measure:
$\sum_{\eta \in \Gamma(T_i(w))} \kappa_i(D_{w\eta}) = \kappa_i(D_w)$. -/
theorem IsGDReferenceMeasure.sum_measureReal_gdCell_concat [MeasurableSpace X] [Fintype V]
    [Fintype Gamma] [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X}
    {ψ : ℝ} {b : V → ℝ} {κ : V → Measure X} (h : IsGDReferenceMeasure I T Φ D ψ b κ)
    (i : V) {w : List Gamma} (hw : IsAdmissibleGDFrom I T i w) :
    ∑ η ∈ gdEdgesFromFinset I (gdPathTerm T i w), (κ i).real (gdCell T Φ D i (w ++ [η])) =
      (κ i).real (gdCell T Φ D i w) := by
  have hcongr : ∑ η ∈ gdEdgesFromFinset I (gdPathTerm T i w),
      (κ i).real (gdCell T Φ D i (w ++ [η])) =
      ∑ η ∈ gdEdgesFromFinset I (gdPathTerm T i w), gdCylinderWeight T ψ b i (w ++ [η]) :=
    Finset.sum_congr rfl fun η hη ↦
      h.measureReal_gdCell i (isAdmissibleGDFrom_concat.mpr ⟨hw, mem_gdEdgesFromFinset_iff.mp hη⟩)
  rw [hcongr, sum_gdEdgesFromFinset_gdCylinderWeight h.eigenvector_eq i w,
    h.measureReal_gdCell i hw]

/-- Level-$m$ cell sum of a graph-directed reference measure:
$\sum_{w \in \Gamma_m(i)} \kappa_i(D_w) = b_i$. -/
theorem IsGDReferenceMeasure.sum_measureReal_gdWordsFromFinset [MeasurableSpace X] [Fintype V]
    [Fintype Gamma] [DecidableEq V] {I T : Gamma → V} {Φ : Gamma → X → X} {D : V → Set X}
    {ψ : ℝ} {b : V → ℝ} {κ : V → Measure X} (h : IsGDReferenceMeasure I T Φ D ψ b κ)
    (i : V) (m : ℕ) :
    ∑ w ∈ gdWordsFromFinset I T i m, (κ i).real (gdCell T Φ D i w) = b i := by
  have hcongr : ∑ w ∈ gdWordsFromFinset I T i m, (κ i).real (gdCell T Φ D i w) =
      ∑ w ∈ gdWordsFromFinset I T i m, gdCylinderWeight T ψ b i w :=
    Finset.sum_congr rfl fun w hw ↦ h.measureReal_gdCell i (mem_gdWordsFromFinset_iff.mp hw).2
  rw [hcongr, sum_gdWordsFromFinset_gdCylinderWeight h.eigenvector_eq i m]

end IncidenceAndReferenceMeasures

section TwoCycleWitnesses

open Set Matrix MeasureTheory
open scoped NNReal

/-- Initial vertex map on the two-vertex directed cycle with vertices and edges `Fin 2`. -/
def twoCycleInit : Fin 2 → Fin 2 := id

lemma twoCycleInit_def : twoCycleInit = id := rfl

@[simp, grind =] lemma twoCycleInit_apply (η : Fin 2) : twoCycleInit η = η := rfl

/-- Terminal vertex map on the two-vertex directed cycle, exchanging `0` and `1`. -/
def twoCycleTerm : Fin 2 → Fin 2 := fun η ↦ 1 - η

lemma twoCycleTerm_def : twoCycleTerm = fun η : Fin 2 ↦ 1 - η := rfl

@[simp, grind =] lemma twoCycleTerm_apply (η : Fin 2) : twoCycleTerm η = 1 - η := rfl

/-- Two-branch contracting maps $\Phi_0(x) = x / 2$ and $\Phi_1(x) = (x + 1) / 2$ on
$\mathbb{R}$. -/
noncomputable def twoCycleMaps (η : Fin 2) (x : ℝ) : ℝ := (x + (η : ℝ)) / 2

lemma twoCycleMaps_def : twoCycleMaps = fun (η : Fin 2) (x : ℝ) ↦ (x + (η : ℝ)) / 2 := rfl

@[simp, grind =] lemma twoCycleMaps_apply (η : Fin 2) (x : ℝ) :
    twoCycleMaps η x = (x + (η : ℝ)) / 2 := rfl

/-- Unique compact attractor family $D_0 = \{1 / 3\}$, $D_1 = \{2 / 3\}$ for the two-cycle metric
graph-directed IFS on $\mathbb{R}$. -/
noncomputable def twoCycleAttractor : Fin 2 → Set ℝ
  | 0 => {(1 / 3 : ℝ)}
  | 1 => {(2 / 3 : ℝ)}

lemma twoCycleAttractor_zero : twoCycleAttractor 0 = {(1 / 3 : ℝ)} := rfl

lemma twoCycleAttractor_one : twoCycleAttractor 1 = {(2 / 3 : ℝ)} := rfl

/-- Positive witness: the two-cycle system on $\mathbb{R}$ satisfies
`Dynamics.IsMetricGraphDirected` with contraction factors $1/2$ and distinct attractors
$D_0 = \{1/3\} \ne \{2/3\} = D_1$. -/
theorem isMetricGraphDirected_twoCycle :
    IsMetricGraphDirected twoCycleInit twoCycleTerm twoCycleMaps
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) twoCycleAttractor := by
  refine ⟨fun i ↦ ⟨i, rfl⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun η ↦ ?_, fun i ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [twoCycleMaps_apply, Real.dist_eq,
      Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsub : (x + (η : ℝ)) / 2 - (y + (η : ℝ)) / 2 = (1 / 2 : ℝ) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨singleton_nonempty _, isCompact_singleton, ?_⟩
      ext x
      simp only [twoCycleAttractor_zero, mem_singleton_iff, mem_iUnion, mem_gdEdgesFrom_iff,
        twoCycleInit_apply, mem_image, exists_prop]
      constructor
      · rintro rfl
        refine ⟨0, rfl, 2 / 3, ?_, by simp [twoCycleMaps]; ring⟩
        change (2 / 3 : ℝ) ∈ twoCycleAttractor 1; rfl
      · rintro ⟨η, rfl, y, hy, rfl⟩
        have hy' : y = 2 / 3 := by simpa [twoCycleTerm, twoCycleAttractor_one] using hy
        rw [hy', twoCycleMaps_apply]; norm_num
    · refine ⟨singleton_nonempty _, isCompact_singleton, ?_⟩
      ext x
      simp only [twoCycleAttractor_one, mem_singleton_iff, mem_iUnion, mem_gdEdgesFrom_iff,
        twoCycleInit_apply, mem_image, exists_prop]
      constructor
      · rintro rfl
        refine ⟨1, rfl, 1 / 3, ?_, by simp [twoCycleMaps]; ring⟩
        change (1 / 3 : ℝ) ∈ twoCycleAttractor 0; rfl
      · rintro ⟨η, rfl, y, hy, rfl⟩
        have hy' : y = 1 / 3 := by simpa [twoCycleTerm, twoCycleAttractor_zero] using hy
        rw [hy', twoCycleMaps_apply]; norm_num

private lemma gdCell_twoCycle_eq {i : Fin 2} {w : List (Fin 2)}
    (hw : IsAdmissibleGDFrom twoCycleInit twoCycleTerm i w) :
    gdCell twoCycleTerm twoCycleMaps twoCycleAttractor i w = twoCycleAttractor i := by
  induction w generalizing i with
  | nil => simp
  | cons η u ih =>
    rcases hw with ⟨hη, hu⟩
    rw [gdCell_cons, ih hu]
    have hη_eq : η = i := hη; subst hη_eq
    rcases Fin.exists_fin_two.mp ⟨η, rfl⟩ with rfl | rfl
    · ext x
      simp only [mem_image, twoCycleTerm_apply, twoCycleAttractor_zero, mem_singleton_iff,
        twoCycleMaps_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y = 2 / 3 := by simpa [twoCycleAttractor_one] using hy
        rw [hy']; norm_num
      · rintro rfl; exact ⟨2 / 3, by change (2 / 3 : ℝ) ∈ twoCycleAttractor 1; rfl, by norm_num⟩
    · ext x
      simp only [mem_image, twoCycleTerm_apply, twoCycleAttractor_one, mem_singleton_iff,
        twoCycleMaps_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y = 1 / 3 := by simpa [twoCycleAttractor_zero] using hy
        rw [hy']; norm_num
      · rintro rfl; exact ⟨1 / 3, by change (1 / 3 : ℝ) ∈ twoCycleAttractor 0; rfl, by norm_num⟩

/-- Positive witness: the Dirac measures $\kappa_0 = \delta_{1/3}$, $\kappa_1 = \delta_{2/3}$
form a graph-directed reference measure family for the two-cycle system with $\psi = 1$ and
$b = (1, 1)$. -/
theorem isGDReferenceMeasure_twoCycle :
    IsGDReferenceMeasure twoCycleInit twoCycleTerm twoCycleMaps twoCycleAttractor
      1 (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun i : Fin 2 ↦ match i with
        | 0 => Measure.dirac (1 / 3 : ℝ)
        | 1 => Measure.dirac (2 / 3 : ℝ)) := by
  refine ⟨by norm_num, fun _ ↦ by norm_num, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i w hw ↦ ?_⟩
  · ext i; rw [gdNormalizedMatrix_mulVec]
    have hsing : gdEdgesFromFinset twoCycleInit i = {i} := by ext η; simp
    rw [hsing]; simp
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> infer_instance
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [twoCycleAttractor_zero, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
    · rw [twoCycleAttractor_one, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  · rw [gdCell_twoCycle_eq hw, gdCylinderWeight_def, one_pow, div_one]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [twoCycleAttractor_zero, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp
    · rw [twoCycleAttractor_one, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp

/-- Positive existential witness for `Dynamics.IsMetricGraphDirected` on $\mathbb{R}$ with
distinct attractors $D_0 \ne D_1$. -/
theorem exists_isMetricGraphDirected :
    ∃ (I T : Fin 2 → Fin 2) (Φ : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ) (D : Fin 2 → Set ℝ),
      D 0 ≠ D 1 ∧ IsMetricGraphDirected I T Φ c D := by
  refine ⟨twoCycleInit, twoCycleTerm, twoCycleMaps, fun _ ↦ 1 / 2, twoCycleAttractor, ?_,
    isMetricGraphDirected_twoCycle⟩
  intro h
  have hmem : (1 / 3 : ℝ) ∈ twoCycleAttractor 1 := h ▸ mem_singleton (1 / 3 : ℝ)
  rw [twoCycleAttractor_one, mem_singleton_iff] at hmem; norm_num at hmem

/-- Negative existential witness for `Dynamics.IsMetricGraphDirected` on $\mathbb{R}$. -/
theorem exists_not_isMetricGraphDirected :
    ∃ (I T : Fin 2 → Fin 2) (Φ : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ) (D : Fin 2 → Set ℝ),
      ¬ IsMetricGraphDirected I T Φ c D := by
  refine ⟨twoCycleInit, twoCycleTerm, fun _ x ↦ x, fun _ ↦ 1 / 2, twoCycleAttractor, fun h ↦ ?_⟩
  have hdist := (h.lipschitzWith 0).dist_le_mul (1 : ℝ) (0 : ℝ)
  simp only [Real.dist_eq, sub_zero, abs_one, mul_one,
    Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hdist
  linarith

/-- Positive existential witness for `Dynamics.IsGDReferenceMeasure` on $\mathbb{R}$. -/
theorem exists_isGDReferenceMeasure :
    ∃ (I T : Fin 2 → Fin 2) (Φ : Fin 2 → ℝ → ℝ) (D : Fin 2 → Set ℝ)
      (ψ : ℝ) (b : Fin 2 → ℝ) (κ : Fin 2 → Measure ℝ),
      IsGDReferenceMeasure I T Φ D ψ b κ :=
  ⟨twoCycleInit, twoCycleTerm, twoCycleMaps, twoCycleAttractor, 1, fun _ ↦ 1,
    fun i ↦ match i with | 0 => Measure.dirac (1 / 3 : ℝ) | 1 => Measure.dirac (2 / 3 : ℝ),
    isGDReferenceMeasure_twoCycle⟩

/-- Negative existential witness for `Dynamics.IsGDReferenceMeasure` on $\mathbb{R}$. -/
theorem exists_not_isGDReferenceMeasure :
    ∃ (I T : Fin 2 → Fin 2) (Φ : Fin 2 → ℝ → ℝ) (D : Fin 2 → Set ℝ)
      (ψ : ℝ) (b : Fin 2 → ℝ) (κ : Fin 2 → Measure ℝ),
      ¬ IsGDReferenceMeasure I T Φ D ψ b κ :=
  ⟨twoCycleInit, twoCycleTerm, twoCycleMaps, twoCycleAttractor, 1, fun _ ↦ 1, fun _ ↦ 0,
    fun h ↦ by have h0 := h.measureReal_attractor 0; simp at h0⟩

end TwoCycleWitnesses

end Dynamics
