module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Hamming Graphs, Shortest-Path Metrics, and Hypercube Realizations

This module develops dependent, general, uniform $q$-ary, and binary hypercube Hamming graphs on
`Mathlib` and `TauCeti` carriers, establishing their graph isomorphisms and Cartesian box-product
decompositions, connectedness criteria, exact shortest-path metrics, vertex degrees and regularity,
edge counts, sphere-packing open-to-closed ball bridges, and binary antipodal ball coverings:

1. **Carriers and adjacency**: `SimpleGraph.piHammingGraph` on `∀ i, β i` (without finiteness or
   decidability assumptions), `SimpleGraph.hammingGraph` on `ι → α`,
   `SimpleGraph.uniformHammingGraph` ($H(n, q)$), and `SimpleGraph.hypercubeGraph` ($Q_n$), with
   unique-coordinate, `Function.update`, `hammingDist = 1`, `List.TFAE`, edgelessness, and
   hypercube bipartiteness characterizations.
2. **Isomorphisms and box products**: `SimpleGraph.hammingGraphCongr`,
   `SimpleGraph.hammingGraphUniqueIsoTop`, `SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph`,
   `SimpleGraph.piHammingGraphSumIsoBoxProd`, `SimpleGraph.hammingGraphSumIsoBoxProd`,
   `SimpleGraph.uniformHammingGraphAddIsoBoxProd`, and `SimpleGraph.hypercubeGraphAddIsoBoxProd`.
3. **Connectedness and shortest-path metrics**: coordinate-fixing shortest paths and walk lower
   bounds yielding `SimpleGraph.preconnected_piHammingGraph`, connectedness equivalences, and
   unconditional `@[simp]` formulas for `edist` and `dist` across all four graph families.
4. **Degrees, regularity, edge counts, and ball bridges**: `DecidableRel` instances, bridges from
   `neighborFinset` to `TauCeti.hammingSphere · 1` and from `ball x (k + 1)` to
   `TauCeti.hammingBall x k`, exact degree/regularity/extremal-degree/edge-count formulas, binary
   antipodal covering `SimpleGraph.hammingBall_union_compl_eq_univ`, and `[Nontrivial]` witnesses.

## Main declarations
* `SimpleGraph.piHammingGraph`, `SimpleGraph.hammingGraph`, `SimpleGraph.uniformHammingGraph`,
  `SimpleGraph.indexedHypercubeGraph`, `SimpleGraph.hypercubeGraph`,
  `SimpleGraph.uniformHammingGraph_adj_tfae`, `SimpleGraph.isBipartite_hypercubeGraph`.
* `SimpleGraph.piHammingGraphCongr`, `SimpleGraph.hammingGraphCongr`,
  `SimpleGraph.hammingGraphUniqueIsoTop`,
  `SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph`,
  `SimpleGraph.piHammingGraphSumIsoBoxProd`, `SimpleGraph.hammingGraphSumIsoBoxProd`,
  `SimpleGraph.uniformHammingGraphAddIsoBoxProd`, `SimpleGraph.hypercubeGraphAddIsoBoxProd`.
* `SimpleGraph.preconnected_piHammingGraph`, `SimpleGraph.connected_piHammingGraph`,
  `SimpleGraph.connected_piHammingGraph_iff`, `SimpleGraph.connected_hammingGraph`,
  `SimpleGraph.connected_hammingGraph_iff`, `SimpleGraph.connected_uniformHammingGraph`,
  `SimpleGraph.connected_uniformHammingGraph_iff`, `SimpleGraph.connected_hypercubeGraph`.
* `SimpleGraph.edist_piHammingGraph`, `SimpleGraph.dist_piHammingGraph`,
  `SimpleGraph.edist_hammingGraph`, `SimpleGraph.dist_hammingGraph`,
  `SimpleGraph.edist_uniformHammingGraph`, `SimpleGraph.dist_uniformHammingGraph`,
  `SimpleGraph.edist_hypercubeGraph`, `SimpleGraph.dist_hypercubeGraph`.
* `SimpleGraph.neighborFinset_hammingGraph_eq_hammingSphere`, `SimpleGraph.degree_piHammingGraph`,
  `SimpleGraph.degree_hammingGraph`, `SimpleGraph.isRegularOfDegree_hammingGraph`,
  `SimpleGraph.maxDegree_hammingGraph`, `SimpleGraph.degree_uniformHammingGraph`,
  `SimpleGraph.isRegularOfDegree_uniformHammingGraph`,
  `SimpleGraph.maxDegree_uniformHammingGraph`, `SimpleGraph.degree_hypercubeGraph`,
  `SimpleGraph.isRegularOfDegree_hypercubeGraph`, `SimpleGraph.maxDegree_hypercubeGraph`,
  `SimpleGraph.card_edgeFinset_hypercubeGraph`.
* `SimpleGraph.ball_succ_hammingGraph`, `SimpleGraph.ball_succ_uniformHammingGraph`,
  `SimpleGraph.ball_succ_hypercubeGraph`, `SimpleGraph.hammingDist_add_hammingDist_compl`,
  `SimpleGraph.hammingBall_union_compl_eq_univ`,
  `SimpleGraph.hammingBall_union_compl_eq_univ_iff`,
  `SimpleGraph.hammingDist_add_hammingDist_not`, `SimpleGraph.hammingBall_union_not_eq_univ`.

## References

* David Eppstein, *Cuckoo Filter: Simplification and Analysis*, arXiv:1604.06067 (2016) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
open Finset Function
namespace SimpleGraph
/-! ### Dependent, general, uniform, and hypercube Hamming graphs -/
section Carriers
/-- The dependent Hamming graph on `∀ i, β i`, in which two tuples are adjacent if and only if
they differ at one coordinate and agree at all other coordinates. -/
def piHammingGraph {ι : Type*} (β : ι → Type*) : SimpleGraph (∀ i, β i) where
  Adj x y := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, hne, heq⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.piHammingGraph`. -/
theorem piHammingGraph_def {ι : Type*} (β : ι → Type*) : piHammingGraph β =
      { Adj := fun x y ↦ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
        symm := ⟨fun _ _ ⟨i, hne, heq⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency in `SimpleGraph.piHammingGraph` holds if and only if there is a coordinate at which
the tuples differ while agreeing everywhere else. -/
@[simp, grind =] theorem piHammingGraph_adj {ι : Type*} {β : ι → Type*} {x y : ∀ i, β i} :
    (piHammingGraph β).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := Iff.rfl

/-- Two tuples are adjacent in `SimpleGraph.piHammingGraph` if and only if they differ at a unique
coordinate. -/
theorem piHammingGraph_adj_iff_existsUnique {ι : Type*} {β : ι → Type*} {x y : ∀ i, β i} :
    (piHammingGraph β).Adj x y ↔ ∃! i, x i ≠ y i :=
  ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, hne, fun j hj ↦ by_contra fun hji ↦ hj (heq j hji)⟩,
    fun ⟨i, hne, huniq⟩ ↦ ⟨i, hne, fun j hj ↦ by_contra fun hnej ↦ hj (huniq j hnej)⟩⟩

/-- On a finite index type with decidable fiber equality, adjacency in
`SimpleGraph.piHammingGraph` is equivalent to unit Hamming distance. -/
theorem piHammingGraph_adj_iff_hammingDist_eq_one {ι : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (β i)] {x y : ∀ i, β i} :
    (piHammingGraph β).Adj x y ↔ hammingDist x y = 1 := by
  rw [piHammingGraph_adj_iff_existsUnique, hammingDist, Finset.card_eq_one]
  refine ⟨fun ⟨i, hne, huniq⟩ ↦ ⟨i, Finset.ext fun j ↦ ?_⟩,
    fun ⟨i, hfilter⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq j, fun hji ↦ hji ▸ hne⟩
  · have hi : i ∈ Finset.univ.filter (fun j ↦ x j ≠ y j) := hfilter ▸ Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp hi).2
  · have hj' : j ∈ ({i} : Finset ι) := hfilter ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact Finset.mem_singleton.mp hj'

/-- Updating a single coordinate `i` of `x` to a value `a ≠ x i` produces an adjacent vertex in
`SimpleGraph.piHammingGraph`. -/
theorem adj_piHammingGraph_update {ι : Type*} [DecidableEq ι] {β : ι → Type*} (x : ∀ i, β i)
    (i : ι) {a : β i} (ha : a ≠ x i) :
    (piHammingGraph β).Adj x (Function.update x i a) :=
  ⟨i, by simpa using ha.symm, fun j hj ↦ by simp [hj]⟩

/-- Right-update adjacency equivalence in `piHammingGraph`. -/
theorem piHammingGraph_adj_update_right {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    (x : ∀ i, β i) (i : ι) (a : β i) :
    (piHammingGraph β).Adj x (Function.update x i a) ↔ a ≠ x i := by
  refine ⟨fun ⟨j, hne, _⟩ ↦ ?_, adj_piHammingGraph_update x i⟩
  by_cases hji : j = i
  · subst hji; simpa [eq_comm] using hne
  · exact (hne (by simp [hji])).elim

/-- Left-update adjacency equivalence in `piHammingGraph`. -/
theorem piHammingGraph_adj_update_left {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    (x : ∀ i, β i) (i : ι) (a : β i) :
    (piHammingGraph β).Adj (Function.update x i a) x ↔ a ≠ x i := by
  rw [adj_comm, piHammingGraph_adj_update_right]

/-- Characterization of adjacency in `SimpleGraph.piHammingGraph` via single-coordinate updates. -/
theorem piHammingGraph_adj_iff_exists_update {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    {x y : ∀ i, β i} :
    (piHammingGraph β).Adj x y ↔ ∃ (i : ι) (a : β i), a ≠ x i ∧ y = Function.update x i a := by
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, y i, hne.symm, funext fun j ↦ ?_⟩,
    fun ⟨i, a, ha, hy⟩ ↦ hy ▸ adj_piHammingGraph_update x i ha⟩
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, (heq j hji).symm]

/-- `SimpleGraph.piHammingGraph β` is edgeless if and only if some coordinate fiber is empty or
every coordinate fiber is a subsingleton. -/
theorem piHammingGraph_eq_bot_iff {ι : Type*} {β : ι → Type*} :
    piHammingGraph β = ⊥ ↔ (∃ i, IsEmpty (β i)) ∨ ∀ i, Subsingleton (β i) := by
  classical
  rw [eq_bot_iff_forall_not_adj]
  refine ⟨fun h ↦ ?_, fun h x y ⟨j, hne, _⟩ ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨hne_all, i, hnt⟩ := hnot
    let x : ∀ j, β j := fun j ↦ Classical.choice (hne_all j)
    obtain ⟨a, ha⟩ := exists_ne (x i)
    exact h x (Function.update x i a) (adj_piHammingGraph_update x i ha)
  · exact h.elim (fun ⟨i, hempty⟩ ↦ hempty.false (x i)) fun hsub ↦ hne ((hsub j).elim (x j) (y j))

/-- The Hamming graph on functions `ι → α`, where two functions are adjacent if and only if they
differ at a single coordinate and agree at all others. -/
def hammingGraph (ι α : Type*) : SimpleGraph (ι → α) := piHammingGraph fun _ : ι ↦ α

/-- Definitional expansion of `SimpleGraph.hammingGraph` as a `SimpleGraph` structure. -/
theorem hammingGraph_def (ι α : Type*) : hammingGraph ι α =
      { Adj := fun x y ↦ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
        symm := ⟨fun _ _ ⟨i, hne, heq⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- `SimpleGraph.hammingGraph ι α` coincides with `SimpleGraph.piHammingGraph` for the constant
fiber `fun _ : ι ↦ α`. -/
theorem hammingGraph_eq_piHammingGraph (ι α : Type*) :
    hammingGraph ι α = piHammingGraph fun _ : ι ↦ α := rfl

/-- Adjacency characterization of `SimpleGraph.hammingGraph`. -/
@[simp, grind =] theorem hammingGraph_adj {ι α : Type*} {x y : ι → α} :
    (hammingGraph ι α).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := Iff.rfl

/-- Two words in `SimpleGraph.hammingGraph ι α` are adjacent if and only if they differ at a
unique coordinate. -/
theorem hammingGraph_adj_iff_existsUnique {ι α : Type*} {x y : ι → α} :
    (hammingGraph ι α).Adj x y ↔ ∃! i, x i ≠ y i := piHammingGraph_adj_iff_existsUnique

/-- Over a finite index type and an alphabet with decidable equality, adjacency in
`SimpleGraph.hammingGraph ι α` is equivalent to unit Hamming distance. -/
theorem hammingGraph_adj_iff_hammingDist_eq_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    {x y : ι → α} :
    (hammingGraph ι α).Adj x y ↔ hammingDist x y = 1 := piHammingGraph_adj_iff_hammingDist_eq_one

/-- Updating a single coordinate `i` to `a ≠ x i` produces a neighbor in `hammingGraph ι α`. -/
theorem adj_hammingGraph_update {ι α : Type*} [DecidableEq ι] (x : ι → α) (i : ι) {a : α}
    (ha : a ≠ x i) :
    (hammingGraph ι α).Adj x (Function.update x i a) := adj_piHammingGraph_update x i ha

/-- Right-update adjacency equivalence in `hammingGraph`. -/
theorem hammingGraph_adj_update_right {ι α : Type*} [DecidableEq ι] (x : ι → α) (i : ι) (a : α) :
    (hammingGraph ι α).Adj x (Function.update x i a) ↔ a ≠ x i :=
  piHammingGraph_adj_update_right x i a

/-- Left-update adjacency equivalence in `hammingGraph`. -/
theorem hammingGraph_adj_update_left {ι α : Type*} [DecidableEq ι] (x : ι → α) (i : ι) (a : α) :
    (hammingGraph ι α).Adj (Function.update x i a) x ↔ a ≠ x i :=
  piHammingGraph_adj_update_left x i a

/-- `SimpleGraph.hammingGraph ι α` is edgeless if and only if `ι` is empty or `α` is a
subsingleton. -/
theorem hammingGraph_eq_bot_iff {ι α : Type*} :
    hammingGraph ι α = ⊥ ↔ IsEmpty ι ∨ Subsingleton α := by
  rw [hammingGraph_eq_piHammingGraph, piHammingGraph_eq_bot_iff]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ ↦ Or.inl hι, fun _ ↦ Or.inr fun i ↦ hι.elim i⟩
  · exact ⟨fun h ↦ h.elim (fun ⟨_, hα⟩ ↦ Or.inr inferInstance) fun hsub ↦ Or.inr (hsub i₀),
      fun h ↦ h.elim (fun hι ↦ (hι.false i₀).elim) fun hsub ↦ Or.inr fun _ ↦ hsub⟩

/-- The uniform $q$-ary Hamming graph $H(n, q)$ on words `Fin n → Fin q`. -/
def uniformHammingGraph (n q : ℕ) : SimpleGraph (Fin n → Fin q) := hammingGraph (Fin n) (Fin q)

/-- Definitional expansion of `SimpleGraph.uniformHammingGraph` as a `SimpleGraph` structure. -/
theorem uniformHammingGraph_def (n q : ℕ) : uniformHammingGraph n q =
      { Adj := fun x y ↦ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
        symm := ⟨fun _ _ ⟨i, hne, heq⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- `SimpleGraph.uniformHammingGraph n q` equals `SimpleGraph.hammingGraph (Fin n) (Fin q)`. -/
theorem uniformHammingGraph_eq_hammingGraph (n q : ℕ) :
    uniformHammingGraph n q = hammingGraph (Fin n) (Fin q) := rfl

/-- Adjacency characterization of `SimpleGraph.uniformHammingGraph`. -/
@[simp, grind =] theorem uniformHammingGraph_adj {n q : ℕ} {x y : Fin n → Fin q} :
    (uniformHammingGraph n q).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := Iff.rfl

/-- Two words in `SimpleGraph.uniformHammingGraph n q` are adjacent if and only if they differ at
a unique coordinate. -/
theorem uniformHammingGraph_adj_iff_existsUnique {n q : ℕ} {x y : Fin n → Fin q} :
    (uniformHammingGraph n q).Adj x y ↔ ∃! i, x i ≠ y i := hammingGraph_adj_iff_existsUnique

/-- Adjacency in `SimpleGraph.uniformHammingGraph n q` is equivalent to unit Hamming distance. -/
theorem uniformHammingGraph_adj_iff_hammingDist_eq_one {n q : ℕ} {x y : Fin n → Fin q} :
    (uniformHammingGraph n q).Adj x y ↔ hammingDist x y = 1 :=
  hammingGraph_adj_iff_hammingDist_eq_one

/-- Three-way equivalence (`List.TFAE`) for adjacency in `SimpleGraph.uniformHammingGraph n q`:
graph adjacency, existence of a unique differing coordinate, and unit Hamming distance. -/
theorem uniformHammingGraph_adj_tfae {n q : ℕ} (x y : Fin n → Fin q) : List.TFAE
      [ (uniformHammingGraph n q).Adj x y,
        ∃! i, x i ≠ y i,
        hammingDist x y = 1 ] := by
  tfae_have 1 ↔ 2 := uniformHammingGraph_adj_iff_existsUnique
  tfae_have 1 ↔ 3 := uniformHammingGraph_adj_iff_hammingDist_eq_one
  tfae_finish

/-- Updating coordinate `i` to `a ≠ x i` produces a neighbor in `uniformHammingGraph n q`. -/
theorem adj_uniformHammingGraph_update {n q : ℕ} (x : Fin n → Fin q) (i : Fin n) {a : Fin q}
    (ha : a ≠ x i) :
    (uniformHammingGraph n q).Adj x (Function.update x i a) := adj_hammingGraph_update x i ha

/-- `SimpleGraph.uniformHammingGraph n q` is edgeless if and only if `n = 0` or `q ≤ 1`. -/
theorem uniformHammingGraph_eq_bot_iff {n q : ℕ} : uniformHammingGraph n q = ⊥ ↔ n = 0 ∨ q ≤ 1 := by
  rw [uniformHammingGraph_eq_hammingGraph, hammingGraph_eq_bot_iff, Fin.isEmpty_iff,
    Fin.subsingleton_iff_le_one]

/-- The binary hypercube graph $Q_I$ on `ι → Bool` indexed by an arbitrary type `ι`. -/
def indexedHypercubeGraph (ι : Type*) : SimpleGraph (ι → Bool) := hammingGraph ι Bool

/-- Definitional expansion of `SimpleGraph.indexedHypercubeGraph`. -/
theorem indexedHypercubeGraph_def (ι : Type*) : indexedHypercubeGraph ι =
      { Adj := fun x y ↦ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
        symm := ⟨fun _ _ ⟨i, hne, heq⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- `SimpleGraph.indexedHypercubeGraph ι` equals `SimpleGraph.hammingGraph ι Bool`. -/
theorem indexedHypercubeGraph_eq_hammingGraph (ι : Type*) :
    indexedHypercubeGraph ι = hammingGraph ι Bool := rfl

/-- Adjacency characterization of `SimpleGraph.indexedHypercubeGraph`. -/
@[simp, grind =] theorem indexedHypercubeGraph_adj {ι : Type*} {x y : ι → Bool} :
    (indexedHypercubeGraph ι).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := Iff.rfl

/-- Adjacency in `indexedHypercubeGraph ι` via single-coordinate Boolean negation `!x i`. -/
theorem indexedHypercubeGraph_adj_iff_exists_not {ι : Type*} {x y : ι → Bool} :
    (indexedHypercubeGraph ι).Adj x y ↔ ∃ i, y i = !x i ∧ ∀ j, j ≠ i → y j = x j := by
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ (heq j hj).symm⟩,
    fun ⟨i, hnot, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ (heq j hj).symm⟩⟩
  · cases hxi : x i <;> cases hyi : y i <;> simp_all
  · rw [hnot]; exact (Bool.not_ne_self (x i)).symm

/-- Over `[DecidableEq ι]`, adjacency in `indexedHypercubeGraph ι` via `update x i (!x i)`. -/
theorem indexedHypercubeGraph_adj_iff_exists_update_not {ι : Type*} [DecidableEq ι]
    {x y : ι → Bool} :
    (indexedHypercubeGraph ι).Adj x y ↔ ∃ i : ι, y = Function.update x i (!x i) := by
  rw [indexedHypercubeGraph_adj_iff_exists_not]
  refine ⟨fun ⟨i, hyi, heq⟩ ↦ ⟨i, funext fun j ↦ ?_⟩, fun ⟨i, hy⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩⟩
  · by_cases hji : j = i
    · subst hji; simp [hyi]
    · simp [Function.update_of_ne hji, heq j hji]
  · simp [hy]
  · simp [hy, Function.update_of_ne hj]

/-- On `{0, 1}^I` (`ι → Fin 2`), adjacency in `hammingGraph ι (Fin 2)` holds iff a single
coordinate satisfies `y i = 1 - x i` while all other coordinates agree. -/
theorem hammingGraph_fin_two_adj_iff_exists_one_sub {ι : Type*} {x y : ι → Fin 2} :
    (hammingGraph ι (Fin 2)).Adj x y ↔ ∃ i, y i = 1 - x i ∧ ∀ j, j ≠ i → y j = x j := by
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ (heq j hj).symm⟩,
    fun ⟨i, hsub, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ (heq j hj).symm⟩⟩
  · generalize hx : x i = a at hne; generalize hy : y i = b at hne
    fin_cases a <;> fin_cases b <;> simp_all
  · rw [hsub]; generalize x i = a; fin_cases a <;> simp

/-- The $n$-dimensional hypercube graph $Q_n$ on Boolean bitstrings `Fin n → Bool`. -/
def hypercubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) := indexedHypercubeGraph (Fin n)

/-- `SimpleGraph.hypercubeGraph n` specializes `SimpleGraph.indexedHypercubeGraph` to `Fin n`. -/
theorem hypercubeGraph_eq_indexedHypercubeGraph (n : ℕ) :
    hypercubeGraph n = indexedHypercubeGraph (Fin n) := rfl

/-- Definitional expansion of `SimpleGraph.hypercubeGraph` as a `SimpleGraph` structure. -/
theorem hypercubeGraph_def (n : ℕ) : hypercubeGraph n =
      { Adj := fun x y ↦ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
        symm := ⟨fun _ _ ⟨i, hne, heq⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- `SimpleGraph.hypercubeGraph n` equals `SimpleGraph.hammingGraph (Fin n) Bool`. -/
theorem hypercubeGraph_eq_hammingGraph (n : ℕ) : hypercubeGraph n = hammingGraph (Fin n) Bool := rfl

/-- Adjacency characterization of `SimpleGraph.hypercubeGraph`. -/
@[simp, grind =] theorem hypercubeGraph_adj {n : ℕ} {x y : Fin n → Bool} :
    (hypercubeGraph n).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := Iff.rfl

/-- Two bitstrings in `SimpleGraph.hypercubeGraph n` are adjacent if and only if they differ at a
unique coordinate. -/
theorem hypercubeGraph_adj_iff_existsUnique {n : ℕ} {x y : Fin n → Bool} :
    (hypercubeGraph n).Adj x y ↔ ∃! i, x i ≠ y i := hammingGraph_adj_iff_existsUnique

/-- Adjacency in `SimpleGraph.hypercubeGraph n` is equivalent to unit Hamming distance. -/
theorem hypercubeGraph_adj_iff_hammingDist_eq_one {n : ℕ} {x y : Fin n → Bool} :
    (hypercubeGraph n).Adj x y ↔ hammingDist x y = 1 := hammingGraph_adj_iff_hammingDist_eq_one

/-- Updating coordinate `i` to `b ≠ x i` produces a neighbor in `hypercubeGraph n`. -/
theorem adj_hypercubeGraph_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) {b : Bool}
    (hb : b ≠ x i) :
    (hypercubeGraph n).Adj x (Function.update x i b) := adj_hammingGraph_update x i hb

/-- Two bitstrings in `SimpleGraph.hypercubeGraph n` are adjacent if and only if one is obtained
from the other by negating a single coordinate. -/
theorem hypercubeGraph_adj_iff_exists_update_not {n : ℕ} {x y : Fin n → Bool} :
    (hypercubeGraph n).Adj x y ↔ ∃ i : Fin n, y = Function.update x i (!x i) := by
  rw [hypercubeGraph_eq_hammingGraph, hammingGraph_eq_piHammingGraph,
    piHammingGraph_adj_iff_exists_update]
  refine ⟨fun ⟨i, b, hb, hy⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hy⟩ ↦ ⟨i, !x i, Bool.not_ne_self (x i), hy⟩⟩
  have hbx : b = !x i := by cases hx : x i <;> cases b <;> simp_all
  exact hy.trans (hbx ▸ rfl)

/-- `SimpleGraph.hypercubeGraph n` is edgeless if and only if `n = 0`. -/
theorem hypercubeGraph_eq_bot_iff {n : ℕ} : hypercubeGraph n = ⊥ ↔ n = 0 := by
  rw [hypercubeGraph_eq_hammingGraph, hammingGraph_eq_bot_iff, Fin.isEmpty_iff]
  exact ⟨fun h ↦ h.elim id fun hsub ↦ (Bool.false_ne_true (hsub.elim false true)).elim, Or.inl⟩

/-- Every hypercube graph $Q_n$ is bipartite, witnessed by the parity of the number of `true`
coordinates. -/
theorem isBipartite_hypercubeGraph (n : ℕ) : (hypercubeGraph n).IsBipartite := by
  refine ⟨Coloring.mk (fun x ↦ ⟨(#(Finset.univ.filter fun j ↦ x j = true)) % 2,
    Nat.mod_lt _ (by decide)⟩) fun {x y} hadj hcol ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  have hmod := Fin.mk.inj hcol
  cases hxi : x i
  · have hins : (Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
        insert i (Finset.univ.filter fun j ↦ x j = true) := by
      ext j; by_cases hji : j = i <;> simp_all
    have hnotmem : i ∉ Finset.univ.filter fun j ↦ x j = true := by simp [hxi]
    rw [hins, Finset.card_insert_of_notMem hnotmem] at hmod; omega
  · have herase : (Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
        (Finset.univ.filter fun j ↦ x j = true).erase i := by
      ext j; by_cases hji : j = i <;> simp_all
    have hcard := Finset.card_erase_add_one (by simp [hxi] : i ∈ univ.filter fun j ↦ x j = true)
    rw [herase] at hmod; omega
end Carriers
/-! ### Graph isomorphisms and Cartesian box-product decompositions -/
section Isomorphisms
/-- Graph isomorphism between dependent Hamming graphs induced by `eι : ι₁ ≃ ι₂` and fiberwise
alphabet equivalences `eβ : ∀ i, β₁ i ≃ β₂ (eι i)`. -/
def piHammingGraphCongr {ι₁ ι₂ : Type*} {β₁ : ι₁ → Type*} {β₂ : ι₂ → Type*} (eι : ι₁ ≃ ι₂)
    (eβ : ∀ i, β₁ i ≃ β₂ (eι i)) : piHammingGraph β₁ ≃g piHammingGraph β₂ where
  toEquiv := Equiv.piCongr eι eβ
  map_rel_iff' {x y} := by
    have hc₁ : ∀ i, Equiv.piCongr eι eβ x (eι i) = Equiv.piCongr eι eβ y (eι i) ↔ x i = y i :=
      fun i ↦ by simp [Equiv.piCongr_apply_apply]
    have hc₂ : ∀ j,
        Equiv.piCongr eι eβ x j = Equiv.piCongr eι eβ y j ↔ x (eι.symm j) = y (eι.symm j) :=
      fun j ↦ by conv_lhs => rw [← eι.apply_symm_apply j, hc₁]
    refine ⟨fun ⟨i₂, hne, heq⟩ ↦ ⟨eι.symm i₂, mt (hc₂ i₂).mpr hne, fun j₁ hj₁ ↦
      (hc₁ j₁).mp (heq (eι j₁) fun h ↦ hj₁ (by simpa using congrArg eι.symm h))⟩,
      fun ⟨i₁, hne, heq⟩ ↦ ⟨eι i₁, mt (hc₁ i₁).mp hne, fun j₂ hj₂ ↦
        (hc₂ j₂).mpr (heq (eι.symm j₂) fun h ↦ hj₂ (by simpa using congrArg eι h))⟩⟩

@[simp, grind =] theorem piHammingGraphCongr_apply {ι₁ ι₂ : Type*} {β₁ : ι₁ → Type*}
    {β₂ : ι₂ → Type*} (eι : ι₁ ≃ ι₂) (eβ : ∀ i, β₁ i ≃ β₂ (eι i)) (x : ∀ i, β₁ i) :
    piHammingGraphCongr eι eβ x = Equiv.piCongr eι eβ x := rfl

@[simp, grind =] theorem piHammingGraphCongr_symm_apply {ι₁ ι₂ : Type*} {β₁ : ι₁ → Type*}
    {β₂ : ι₂ → Type*} (eι : ι₁ ≃ ι₂) (eβ : ∀ i, β₁ i ≃ β₂ (eι i)) (y : ∀ j, β₂ j) (i : ι₁) :
    (piHammingGraphCongr eι eβ).symm y i = (eβ i).symm (y (eι i)) := rfl

/-- Graph isomorphism between Hamming graphs induced by equivalences of coordinates `eι : ι₁ ≃ ι₂`
and alphabets `eα : α₁ ≃ α₂`. -/
def hammingGraphCongr {ι₁ ι₂ α₁ α₂ : Type*} (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) :
    hammingGraph ι₁ α₁ ≃g hammingGraph ι₂ α₂ where
  toEquiv := eι.arrowCongr eα
  map_rel_iff' {x y} := by
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, hammingGraph_adj, ne_eq,
      eα.apply_eq_iff_eq]
    refine ⟨fun ⟨i₂, hne, heq⟩ ↦ ⟨eι.symm i₂, hne, fun j₁ hj₁ ↦ ?_⟩,
      fun ⟨i₁, hne, heq⟩ ↦ ⟨eι i₁, by simpa using hne, fun j₂ hj₂ ↦ ?_⟩⟩
    · simpa using heq (eι j₁) fun h ↦ hj₁ (by simp [← h])
    · exact heq (eι.symm j₂) fun h ↦ hj₂ (by simp [← h])

@[simp, grind =] theorem hammingGraphCongr_apply {ι₁ ι₂ α₁ α₂ : Type*} (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂)
    (x : ι₁ → α₁) :
    hammingGraphCongr eι eα x = fun i₂ ↦ eα (x (eι.symm i₂)) := rfl

@[simp, grind =]
theorem hammingGraphCongr_symm_apply {ι₁ ι₂ α₁ α₂ : Type*} (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂)
    (y : ι₂ → α₂) :
    (hammingGraphCongr eι eα).symm y = fun i₁ ↦ eα.symm (y (eι i₁)) := rfl

@[simp] theorem hammingGraphCongr_symm {ι₁ ι₂ α₁ α₂ : Type*} (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) :
    (hammingGraphCongr eι eα).symm = hammingGraphCongr eι.symm eα.symm := rfl

@[simp] theorem hammingGraphCongr_refl (ι α : Type*) :
    hammingGraphCongr (Equiv.refl ι) (Equiv.refl α) = Iso.refl := rfl

/-- Composing `SimpleGraph.hammingGraphCongr` composes coordinate and alphabet equivalences. -/
theorem hammingGraphCongr_trans {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type*} (eι₁ : ι₁ ≃ ι₂) (eι₂ : ι₂ ≃ ι₃)
    (eα₁ : α₁ ≃ α₂) (eα₂ : α₂ ≃ α₃) :
    (hammingGraphCongr eι₁ eα₁).trans (hammingGraphCongr eι₂ eα₂) =
      hammingGraphCongr (eι₁.trans eι₂) (eα₁.trans eα₂) := rfl

/-- Over a single-coordinate index type `[Unique ι]`, `SimpleGraph.hammingGraph ι α` is
isomorphic to the complete graph `⊤ : SimpleGraph α`. -/
def hammingGraphUniqueIsoTop (ι α : Type*) [Unique ι] :
    hammingGraph ι α ≃g (⊤ : SimpleGraph α) where
  toEquiv := Equiv.funUnique ι α
  map_rel_iff' := by
    intro x y
    simp only [top_adj, Equiv.funUnique_apply, hammingGraph_adj]
    exact ⟨fun h ↦ ⟨default, h, fun j hj ↦ (hj (Unique.eq_default j)).elim⟩,
      fun ⟨i, hne, _⟩ ↦ Unique.eq_default i ▸ hne⟩

@[simp, grind =] theorem hammingGraphUniqueIsoTop_apply {ι α : Type*} [Unique ι] (x : ι → α) :
    hammingGraphUniqueIsoTop ι α x = x default := rfl

@[simp, grind =] theorem hammingGraphUniqueIsoTop_symm_apply {ι α : Type*} [Unique ι] (a : α) :
    (hammingGraphUniqueIsoTop ι α).symm a = Function.const ι a := rfl

/-- Canonical isomorphism `SimpleGraph.uniformHammingGraph n 2 ≃g SimpleGraph.hypercubeGraph n`
identifying the binary Hamming graph $H(n, 2)$ with the $n$ -cube $Q_n$ via `finTwoEquiv`. -/
def uniformHammingGraphTwoIsoHypercubeGraph (n : ℕ) : uniformHammingGraph n 2 ≃g hypercubeGraph n :=
  hammingGraphCongr (Equiv.refl (Fin n)) finTwoEquiv

@[simp, grind =] theorem uniformHammingGraphTwoIsoHypercubeGraph_apply (n : ℕ) (x : Fin n → Fin 2) :
    uniformHammingGraphTwoIsoHypercubeGraph n x = fun i ↦ finTwoEquiv (x i) := rfl

@[simp, grind =]
theorem uniformHammingGraphTwoIsoHypercubeGraph_symm_apply (n : ℕ) (y : Fin n → Bool) :
    (uniformHammingGraphTwoIsoHypercubeGraph n).symm y = fun i ↦ finTwoEquiv.symm (y i) := rfl

/-- Canonical isomorphism `hammingGraph ι (Fin 2) ≃g indexedHypercubeGraph ι` on any index type. -/
def hammingGraphFinTwoIsoIndexedHypercubeGraph (ι : Type*) :
    hammingGraph ι (Fin 2) ≃g indexedHypercubeGraph ι :=
  hammingGraphCongr (Equiv.refl ι) finTwoEquiv

/-- Dependent Hamming graph over a disjoint union `ι ⊕ κ` decomposes as the Cartesian box product
of the dependent Hamming graphs on the two summands. -/
def piHammingGraphSumIsoBoxProd {ι κ : Type*} (β : ι ⊕ κ → Type*) : piHammingGraph β ≃g
      piHammingGraph (fun i ↦ β (.inl i)) □ piHammingGraph (fun k ↦ β (.inr k)) where
  toEquiv := Equiv.sumPiEquivProdPi β
  map_rel_iff' := by
    intro x y
    simp only [boxProd_adj, Equiv.sumPiEquivProdPi, Equiv.coe_fn_mk, piHammingGraph_adj]
    constructor
    · rintro (⟨⟨i, hne, heq⟩, hright⟩ | ⟨⟨k, hne, heq⟩, hleft⟩)
      · refine ⟨.inl i, hne, fun s hs ↦ ?_⟩
        rcases s with j | k
        · exact heq j fun h ↦ hs (congrArg Sum.inl h)
        · exact congrFun hright k
      · refine ⟨.inr k, hne, fun s hs ↦ ?_⟩
        rcases s with i | l
        · exact congrFun hleft i
        · exact heq l fun h ↦ hs (congrArg Sum.inr h)
    · rintro ⟨s, hne, heq⟩
      rcases s with i | k
      · exact Or.inl ⟨⟨i, hne, fun j hj ↦ heq (.inl j) (Sum.inl_injective.ne hj)⟩,
          funext fun k ↦ heq (.inr k) Sum.inr_ne_inl⟩
      · exact Or.inr ⟨⟨k, hne, fun l hl ↦ heq (.inr l) (Sum.inr_injective.ne hl)⟩,
          funext fun i ↦ heq (.inl i) Sum.inl_ne_inr⟩

@[simp, grind =]
theorem piHammingGraphSumIsoBoxProd_apply {ι κ : Type*} (β : ι ⊕ κ → Type*) (x : ∀ s, β s) :
    piHammingGraphSumIsoBoxProd β x = (fun i ↦ x (.inl i), fun k ↦ x (.inr k)) := rfl

@[simp, grind =] theorem piHammingGraphSumIsoBoxProd_symm_apply {ι κ : Type*} (β : ι ⊕ κ → Type*)
    (p : (∀ i, β (.inl i)) × (∀ k, β (.inr k))) :
    (piHammingGraphSumIsoBoxProd β).symm p = Sum.rec p.1 p.2 := rfl

/-- Box-product decomposition of `SimpleGraph.hammingGraph` over a disjoint union of coordinate
types: `hammingGraph (ι ⊕ κ) α ≃g hammingGraph ι α □ hammingGraph κ α`. -/
def hammingGraphSumIsoBoxProd {ι κ α : Type*} :
    hammingGraph (ι ⊕ κ) α ≃g hammingGraph ι α □ hammingGraph κ α where
  toEquiv := Equiv.sumArrowEquivProdArrow ι κ α
  map_rel_iff' := (piHammingGraphSumIsoBoxProd fun _ : ι ⊕ κ ↦ α).map_rel_iff'

@[simp, grind =] theorem hammingGraphSumIsoBoxProd_apply {ι κ α : Type*} (x : ι ⊕ κ → α) :
    hammingGraphSumIsoBoxProd x = (x ∘ Sum.inl, x ∘ Sum.inr) := rfl

@[simp, grind =]
theorem hammingGraphSumIsoBoxProd_symm_apply {ι κ α : Type*} (p : (ι → α) × (κ → α)) :
    hammingGraphSumIsoBoxProd.symm p = Sum.elim p.1 p.2 := rfl

/-- Box-product addition law $H(m + n, q) \simeq_g H(m, q) \mathbin{\square} H(n, q)$ for uniform
Hamming graphs. -/
def uniformHammingGraphAddIsoBoxProd (m n q : ℕ) :
    uniformHammingGraph (m + n) q ≃g uniformHammingGraph m q □ uniformHammingGraph n q :=
  (hammingGraphCongr finSumFinEquiv.symm (Equiv.refl (Fin q))).trans hammingGraphSumIsoBoxProd

@[simp, grind =]
theorem uniformHammingGraphAddIsoBoxProd_apply (m n q : ℕ) (x : Fin (m + n) → Fin q) :
    uniformHammingGraphAddIsoBoxProd m n q x =
      (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j)) := rfl

@[simp, grind =] theorem uniformHammingGraphAddIsoBoxProd_symm_apply (m n q : ℕ)
    (p : (Fin m → Fin q) × (Fin n → Fin q)) :
    (uniformHammingGraphAddIsoBoxProd m n q).symm p =
      Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm := rfl

/-- Box-product addition law $Q_{m + n} \simeq_g Q_m \mathbin{\square} Q_n$ for hypercube graphs. -/
def hypercubeGraphAddIsoBoxProd (m n : ℕ) :
    hypercubeGraph (m + n) ≃g hypercubeGraph m □ hypercubeGraph n :=
  (hammingGraphCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans hammingGraphSumIsoBoxProd

@[simp, grind =] theorem hypercubeGraphAddIsoBoxProd_apply (m n : ℕ) (x : Fin (m + n) → Bool) :
    hypercubeGraphAddIsoBoxProd m n x =
      (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j)) := rfl

@[simp, grind =] theorem hypercubeGraphAddIsoBoxProd_symm_apply (m n : ℕ)
    (p : (Fin m → Bool) × (Fin n → Bool)) :
    (hypercubeGraphAddIsoBoxProd m n).symm p =
      Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm := rfl
end Isomorphisms
/-! ### Connectedness and exact shortest-path metrics -/
section MetricAndConnectedness
/-- Every walk in `SimpleGraph.piHammingGraph β` over a finite index type has length at least the
Hamming distance between its endpoints. -/
theorem hammingDist_le_length_walk_piHammingGraph {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, DecidableEq (β i)] {x y : ∀ i, β i} (w : (piHammingGraph β).Walk x y) :
    hammingDist x y ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj w' ih =>
    calc
      hammingDist _ _ ≤ hammingDist _ _ + hammingDist _ _ := hammingDist_triangle _ _ _
      _ ≤ 1 + w'.length := Nat.add_le_add (piHammingGraph_adj_iff_hammingDist_eq_one.mp hadj).le ih
      _ = (Walk.cons hadj w').length := by simp [Nat.add_comm]

private lemma exists_walk_piHammingGraph_of_hammingDist_eq {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, DecidableEq (β i)] :
    ∀ (k : ℕ) (x y : ∀ i, β i),
      hammingDist x y = k → ∃ w : (piHammingGraph β).Walk x y, w.length = k
  | 0, x, y, hk => by
    obtain rfl := hammingDist_eq_zero.mp hk
    exact ⟨.nil, rfl⟩
  | k + 1, x, y, hk => by
    classical
    have hpos : 0 < hammingDist x y := by omega
    obtain ⟨i, hne⟩ := Function.ne_iff.mp (hammingDist_pos.mp hpos)
    let z : ∀ j, β j := Function.update x i (y i)
    have hadj : (piHammingGraph β).Adj x z := adj_piHammingGraph_update x i hne.symm
    have hfilter : (Finset.univ.filter fun j ↦ z j ≠ y j) =
        (Finset.univ.filter fun j ↦ x j ≠ y j).erase i := by
      ext j; by_cases hji : j = i <;> simp_all [z]
    have hi : i ∈ Finset.univ.filter fun j ↦ x j ≠ y j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hcard := Finset.card_erase_add_one hi
    have hdist : hammingDist z y = k := by
      rw [hammingDist, hfilter]; rw [hammingDist] at hk; omega
    obtain ⟨w', hw'⟩ := exists_walk_piHammingGraph_of_hammingDist_eq k z y hdist
    exact ⟨.cons hadj w', by simp [hw']⟩

/-- Between any two vertices in `SimpleGraph.piHammingGraph β` over a finite index type, there
exists a coordinate-updating walk of exact length `hammingDist x y`. -/
theorem exists_walk_piHammingGraph_length_eq_hammingDist {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, DecidableEq (β i)] (x y : ∀ i, β i) :
    ∃ w : (piHammingGraph β).Walk x y, w.length = hammingDist x y :=
  exists_walk_piHammingGraph_of_hammingDist_eq (hammingDist x y) x y rfl

/-- Over any finite index type `ι`, `SimpleGraph.piHammingGraph β` is preconnected. -/
theorem preconnected_piHammingGraph {ι : Type*} [Finite ι] (β : ι → Type*) :
    (piHammingGraph β).Preconnected := fun x y ↦ by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨w, -⟩ := exists_walk_piHammingGraph_length_eq_hammingDist x y
  exact ⟨w⟩

/-- Over a finite index type `ι` with nonempty coordinate fibers, `SimpleGraph.piHammingGraph β`
is connected. -/
theorem connected_piHammingGraph {ι : Type*} [Finite ι] {β : ι → Type*} [∀ i, Nonempty (β i)] :
    (piHammingGraph β).Connected := ⟨preconnected_piHammingGraph β⟩

/-- Over a finite index type `ι`, `SimpleGraph.piHammingGraph β` is connected if and only if
every coordinate fiber `β i` is nonempty. -/
theorem connected_piHammingGraph_iff {ι : Type*} [Finite ι] {β : ι → Type*} :
    (piHammingGraph β).Connected ↔ ∀ i, Nonempty (β i) :=
  ⟨fun h i ↦ let ⟨x⟩ := h.nonempty; ⟨x i⟩, fun h ↦
    let _ := h
    connected_piHammingGraph⟩

/-- Over any finite index type `ι`, `SimpleGraph.hammingGraph ι α` is preconnected. -/
theorem preconnected_hammingGraph {ι : Type*} [Finite ι] (α : Type*) :
    (hammingGraph ι α).Preconnected := preconnected_piHammingGraph fun _ ↦ α

/-- Over a finite index type `ι` and a nonempty alphabet `α`, `SimpleGraph.hammingGraph ι α` is
connected. -/
theorem connected_hammingGraph {ι : Type*} [Finite ι] {α : Type*} [Nonempty α] :
    (hammingGraph ι α).Connected := connected_piHammingGraph

/-- Over a finite index type `ι`, `SimpleGraph.hammingGraph ι α` is connected if and only if `ι`
is empty or `α` is nonempty. -/
theorem connected_hammingGraph_iff_isEmpty_or_nonempty {ι α : Type*} [Finite ι] :
    (hammingGraph ι α).Connected ↔ IsEmpty ι ∨ Nonempty α := by
  rw [hammingGraph_eq_piHammingGraph, connected_piHammingGraph_iff]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ ↦ Or.inl hι, fun _ i ↦ hι.elim i⟩
  · exact ⟨fun h ↦ Or.inr (h i₀), fun h _ ↦ h.resolve_left fun hι ↦ (hι.false i₀).elim⟩

/-- Over a nonempty finite index type `ι`, `SimpleGraph.hammingGraph ι α` is connected if and
only if the alphabet `α` is nonempty. -/
theorem connected_hammingGraph_iff {ι : Type*} [Finite ι] [Nonempty ι] {α : Type*} :
    (hammingGraph ι α).Connected ↔ Nonempty α := by
  rw [connected_hammingGraph_iff_isEmpty_or_nonempty]; simp

/-- For every `n : ℕ`, `SimpleGraph.uniformHammingGraph n q` is preconnected. -/
theorem preconnected_uniformHammingGraph (n q : ℕ) : (uniformHammingGraph n q).Preconnected :=
  preconnected_hammingGraph (Fin q)

/-- For `0 < q`, the uniform Hamming graph `SimpleGraph.uniformHammingGraph n q` is connected. -/
theorem connected_uniformHammingGraph (n : ℕ) {q : ℕ} (hq : 0 < q) :
    (uniformHammingGraph n q).Connected := by
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact connected_hammingGraph

/-- `SimpleGraph.uniformHammingGraph n q` is connected if and only if `n = 0` or `0 < q`. -/
theorem connected_uniformHammingGraph_iff {n q : ℕ} :
    (uniformHammingGraph n q).Connected ↔ n = 0 ∨ 0 < q := by
  rw [uniformHammingGraph_eq_hammingGraph, connected_hammingGraph_iff_isEmpty_or_nonempty,
    Fin.isEmpty_iff, Fin.pos_iff_nonempty]

/-- For every `n : ℕ`, `SimpleGraph.hypercubeGraph n` is preconnected. -/
theorem preconnected_hypercubeGraph (n : ℕ) : (hypercubeGraph n).Preconnected :=
  preconnected_hammingGraph Bool

/-- Every $n$-dimensional hypercube graph `SimpleGraph.hypercubeGraph n` is connected. -/
theorem connected_hypercubeGraph (n : ℕ) : (hypercubeGraph n).Connected := connected_hammingGraph

/-- The extended shortest-path distance in `SimpleGraph.piHammingGraph β` over a finite index type
equals the Hamming distance. -/
@[simp, grind =]
theorem edist_piHammingGraph {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]
    (x y : ∀ i, β i) :
    (piHammingGraph β).edist x y = hammingDist x y := by
  refine le_antisymm ?_
    (le_iInf fun w ↦ Nat.cast_le.mpr (hammingDist_le_length_walk_piHammingGraph w))
  obtain ⟨w, hw⟩ := exists_walk_piHammingGraph_length_eq_hammingDist x y
  exact (edist_le w).trans_eq (by simp [hw])

/-- The shortest-path distance in `SimpleGraph.piHammingGraph β` over a finite index type equals
the Hamming distance. -/
@[simp, grind =]
theorem dist_piHammingGraph {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]
    (x y : ∀ i, β i) :
    (piHammingGraph β).dist x y = hammingDist x y := by simp [SimpleGraph.dist]

/-- Between any two vertices in `SimpleGraph.piHammingGraph β` over a finite index type, there
exists a simple path of exact length `hammingDist x y`. -/
theorem exists_path_piHammingGraph_length_eq_hammingDist {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, DecidableEq (β i)] (x y : ∀ i, β i) :
    ∃ p : (piHammingGraph β).Walk x y, p.IsPath ∧ p.length = hammingDist x y := by
  obtain ⟨p, hp⟩ := exists_walk_piHammingGraph_length_eq_hammingDist x y
  exact ⟨p, p.isPath_of_length_eq_dist (hp.trans (dist_piHammingGraph x y).symm), hp⟩

/-- The extended shortest-path distance in `SimpleGraph.hammingGraph ι α` equals `hammingDist`. -/
@[simp, grind =]
theorem edist_hammingGraph {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    (hammingGraph ι α).edist x y = hammingDist x y := edist_piHammingGraph x y

/-- The shortest-path distance in `SimpleGraph.hammingGraph ι α` equals `hammingDist`. -/
@[simp, grind =] theorem dist_hammingGraph {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    (hammingGraph ι α).dist x y = hammingDist x y := dist_piHammingGraph x y

/-- The extended shortest-path distance in `SimpleGraph.uniformHammingGraph n q` equals
`hammingDist`. -/
@[simp, grind =] theorem edist_uniformHammingGraph {n q : ℕ} (x y : Fin n → Fin q) :
    (uniformHammingGraph n q).edist x y = hammingDist x y := edist_hammingGraph x y

/-- The shortest-path distance in `SimpleGraph.uniformHammingGraph n q` equals `hammingDist`. -/
@[simp, grind =] theorem dist_uniformHammingGraph {n q : ℕ} (x y : Fin n → Fin q) :
    (uniformHammingGraph n q).dist x y = hammingDist x y := dist_hammingGraph x y

/-- The extended shortest-path distance in `SimpleGraph.hypercubeGraph n` equals `hammingDist`. -/
@[simp, grind =] theorem edist_hypercubeGraph {n : ℕ} (x y : Fin n → Bool) :
    (hypercubeGraph n).edist x y = hammingDist x y := edist_hammingGraph x y

/-- The shortest-path distance in `SimpleGraph.hypercubeGraph n` equals `hammingDist`. -/
@[simp, grind =] theorem dist_hypercubeGraph {n : ℕ} (x y : Fin n → Bool) :
    (hypercubeGraph n).dist x y = hammingDist x y := dist_hammingGraph x y
end MetricAndConnectedness
/-! ### Decidability, neighbor finsets, degrees, regularity, and edge counts -/
section DegreesAndRegularity
/-- Decidable adjacency instance for `SimpleGraph.piHammingGraph` over a finite index type with
decidable fiber equality. -/
instance instDecidableRelPiHammingGraphAdj {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, DecidableEq (β i)] :
    DecidableRel (piHammingGraph β).Adj := fun x y ↦
  decidable_of_iff (hammingDist x y = 1) piHammingGraph_adj_iff_hammingDist_eq_one.symm

/-- Decidable adjacency instance for `SimpleGraph.hammingGraph` over a finite index type and an
alphabet with decidable equality. -/
instance instDecidableRelHammingGraphAdj {ι α : Type*} [Fintype ι] [DecidableEq α] :
    DecidableRel (hammingGraph ι α).Adj := fun x y ↦
  decidable_of_iff (hammingDist x y = 1) hammingGraph_adj_iff_hammingDist_eq_one.symm

/-- Decidable adjacency instance for `SimpleGraph.uniformHammingGraph n q`. -/
instance instDecidableRelUniformHammingGraphAdj (n q : ℕ) :
    DecidableRel (uniformHammingGraph n q).Adj := fun x y ↦
  decidable_of_iff (hammingDist x y = 1) uniformHammingGraph_adj_iff_hammingDist_eq_one.symm

/-- Decidable adjacency instance for `SimpleGraph.hypercubeGraph n`. -/
instance instDecidableRelHypercubeGraphAdj (n : ℕ) :
    DecidableRel (hypercubeGraph n).Adj := fun x y ↦
  decidable_of_iff (hammingDist x y = 1) hypercubeGraph_adj_iff_hammingDist_eq_one.symm

/-- Every vertex `x : ∀ i, β i` in `SimpleGraph.piHammingGraph β` has degree
`∑ i, (Fintype.card (β i) - 1)`. -/
@[simp] theorem degree_piHammingGraph {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (x : ∀ i, β i) [Fintype ((piHammingGraph β).neighborSet x)] :
    (piHammingGraph β).degree x = ∑ i, (Fintype.card (β i) - 1) := by
  classical
  have hpart : (piHammingGraph β).neighborFinset x =
      Finset.univ.biUnion fun i ↦ (Finset.univ.erase (x i)).image (Function.update x i) := by
    ext y
    simp only [mem_neighborFinset, piHammingGraph_adj_iff_exists_update, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase, and_true]
    exact ⟨fun ⟨i, a, ha, hy⟩ ↦ ⟨i, a, ha, hy.symm⟩, fun ⟨i, a, ha, hy⟩ ↦ ⟨i, a, ha, hy.symm⟩⟩
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i ↦ (Finset.univ.erase (x i)).image (Function.update x i)) :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      obtain ⟨a₁, ha₁_mem, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨a₂, -, h₂⟩ := Finset.mem_image.mp hy₂
      have hval := congrFun h₂ i₁
      simp only [Function.update_self, Function.update_of_ne hne] at hval
      exact (Finset.mem_erase.mp ha₁_mem).1 hval.symm
  rw [← card_neighborFinset_eq_degree, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_image_of_injective _ (Function.update_injective x i),
    Finset.card_erase_of_mem (Finset.mem_univ (x i)), Finset.card_univ]

/-- The neighbor finset of `x` in `SimpleGraph.hammingGraph ι α` coincides with the unit Hamming
sphere `TauCeti.hammingSphere x 1`. -/
theorem neighborFinset_hammingGraph_eq_hammingSphere {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (x : ι → α) [Fintype ((hammingGraph ι α).neighborSet x)] :
    (hammingGraph ι α).neighborFinset x = TauCeti.hammingSphere x 1 := by
  ext y
  rw [mem_neighborFinset, hammingGraph_adj_iff_hammingDist_eq_one, TauCeti.mem_hammingSphere]

/-- The neighbor finset of `x` in `SimpleGraph.uniformHammingGraph n q` coincides with
`TauCeti.hammingSphere x 1`. -/
theorem neighborFinset_uniformHammingGraph_eq_hammingSphere {n q : ℕ} (x : Fin n → Fin q) :
    (uniformHammingGraph n q).neighborFinset x = TauCeti.hammingSphere x 1 := by
  ext y
  rw [mem_neighborFinset, uniformHammingGraph_adj_iff_hammingDist_eq_one, TauCeti.mem_hammingSphere]

/-- The neighbor finset of `x` in `SimpleGraph.hypercubeGraph n` coincides with
`TauCeti.hammingSphere x 1`. -/
theorem neighborFinset_hypercubeGraph_eq_hammingSphere {n : ℕ} (x : Fin n → Bool) :
    (hypercubeGraph n).neighborFinset x = TauCeti.hammingSphere x 1 := by
  ext y
  rw [mem_neighborFinset, hypercubeGraph_adj_iff_hammingDist_eq_one, TauCeti.mem_hammingSphere]

/-- Every vertex in `SimpleGraph.hammingGraph ι α` has degree
`(Fintype.card α - 1) * Fintype.card ι`, deduced via `TauCeti.card_hammingSphere`. -/
@[simp] theorem degree_hammingGraph {ι α : Type*} [Fintype ι] [Fintype α] (x : ι → α)
    [Fintype ((hammingGraph ι α).neighborSet x)] :
    (hammingGraph ι α).degree x = (Fintype.card α - 1) * Fintype.card ι := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_hammingGraph_eq_hammingSphere,
    TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, Nat.choose_one_right, pow_one,
    mul_comm]

/-- `SimpleGraph.hammingGraph ι α` is regular of degree `(Fintype.card α - 1) * Fintype.card ι`. -/
theorem isRegularOfDegree_hammingGraph {ι α : Type*} [Fintype ι] [Fintype α]
    [(hammingGraph ι α).LocallyFinite] :
    (hammingGraph ι α).IsRegularOfDegree ((Fintype.card α - 1) * Fintype.card ι) :=
  fun x ↦ degree_hammingGraph x

/-- Over a finite coordinate set and a nonempty finite alphabet, `SimpleGraph.hammingGraph ι α`
has maximum degree `(Fintype.card α - 1) * Fintype.card ι`. -/
@[simp] theorem maxDegree_hammingGraph {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [Nonempty α] :
    (hammingGraph ι α).maxDegree = (Fintype.card α - 1) * Fintype.card ι :=
  isRegularOfDegree_hammingGraph.maxDegree_eq

/-- Over a finite coordinate set and a nonempty finite alphabet, `SimpleGraph.hammingGraph ι α`
has minimum degree `(Fintype.card α - 1) * Fintype.card ι`. -/
@[simp] theorem minDegree_hammingGraph {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [Nonempty α] :
    (hammingGraph ι α).minDegree = (Fintype.card α - 1) * Fintype.card ι :=
  isRegularOfDegree_hammingGraph.minDegree_eq

/-- Every vertex in `SimpleGraph.uniformHammingGraph n q` has degree `(q - 1) * n`. -/
@[simp] theorem degree_uniformHammingGraph {n q : ℕ} (x : Fin n → Fin q) :
    (uniformHammingGraph n q).degree x = (q - 1) * n := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_uniformHammingGraph_eq_hammingSphere,
    TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]
  simp [Nat.choose_one_right, mul_comm]

/-- `SimpleGraph.uniformHammingGraph n q` is regular of degree `(q - 1) * n`. -/
theorem isRegularOfDegree_uniformHammingGraph (n q : ℕ) :
    (uniformHammingGraph n q).IsRegularOfDegree ((q - 1) * n) :=
  fun x ↦ degree_uniformHammingGraph x

/-- For `0 < q`, `SimpleGraph.uniformHammingGraph n q` has maximum degree `(q - 1) * n`. -/
@[simp] theorem maxDegree_uniformHammingGraph (n : ℕ) {q : ℕ} (hq : 0 < q) :
    (uniformHammingGraph n q).maxDegree = (q - 1) * n := by
  let _ : Nonempty (Fin n → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  exact (isRegularOfDegree_uniformHammingGraph n q).maxDegree_eq

/-- For `0 < q`, `SimpleGraph.uniformHammingGraph n q` has minimum degree `(q - 1) * n`. -/
@[simp] theorem minDegree_uniformHammingGraph (n : ℕ) {q : ℕ} (hq : 0 < q) :
    (uniformHammingGraph n q).minDegree = (q - 1) * n := by
  let _ : Nonempty (Fin n → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  exact (isRegularOfDegree_uniformHammingGraph n q).minDegree_eq

/-- Every vertex in `SimpleGraph.hypercubeGraph n` has degree `n`. -/
@[simp] theorem degree_hypercubeGraph {n : ℕ} (x : Fin n → Bool) :
    (hypercubeGraph n).degree x = n := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_hypercubeGraph_eq_hammingSphere,
    TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]
  simp [Nat.choose_one_right]

/-- `SimpleGraph.hypercubeGraph n` is regular of degree `n`. -/
theorem isRegularOfDegree_hypercubeGraph (n : ℕ) : (hypercubeGraph n).IsRegularOfDegree n :=
  fun x ↦ degree_hypercubeGraph x

/-- `SimpleGraph.hypercubeGraph n` has maximum degree `n`. -/
@[simp] theorem maxDegree_hypercubeGraph (n : ℕ) : (hypercubeGraph n).maxDegree = n :=
  (isRegularOfDegree_hypercubeGraph n).maxDegree_eq

/-- `SimpleGraph.hypercubeGraph n` has minimum degree `n`. -/
@[simp] theorem minDegree_hypercubeGraph (n : ℕ) : (hypercubeGraph n).minDegree = n :=
  (isRegularOfDegree_hypercubeGraph n).minDegree_eq

/-- Handshake formula for the edge count of `SimpleGraph.hammingGraph ι α`. -/
theorem two_mul_card_edgeFinset_hammingGraph {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] :
    2 * #(hammingGraph ι α).edgeFinset =
      Fintype.card α ^ Fintype.card ι * ((Fintype.card α - 1) * Fintype.card ι) := by
  rw [← sum_degrees_eq_twice_card_edges]; simp [Fintype.card_pi]

/-- Handshake formula for the edge count of `SimpleGraph.uniformHammingGraph n q`:
`2 * #(uniformHammingGraph n q).edgeFinset = q ^ n * ((q - 1) * n)`. -/
theorem two_mul_card_edgeFinset_uniformHammingGraph (n q : ℕ) :
    2 * #(uniformHammingGraph n q).edgeFinset = q ^ n * ((q - 1) * n) := by
  rw [← sum_degrees_eq_twice_card_edges]; simp [Fintype.card_pi]

/-- Exact edge count of the $n$ -dimensional hypercube graph:
`#(hypercubeGraph n).edgeFinset = n * 2 ^ (n - 1)`. -/
@[simp] theorem card_edgeFinset_hypercubeGraph (n : ℕ) :
    #(hypercubeGraph n).edgeFinset = n * 2 ^ (n - 1) := by
  have htwo : 2 * #(hypercubeGraph n).edgeFinset = 2 ^ n * n := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp [Fintype.card_pi]
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    have hpow : 2 ^ (m + 1) * (m + 1) = 2 * ((m + 1) * 2 ^ m) := by ring
    omega
end DegreesAndRegularity
/-! ### Open-to-closed ball bridges, antipodal binary covering, and nontrivial witnesses -/
section BallsAndCovering
/-- The open graph ball `(hammingGraph ι α).ball x (k + 1)` of radius `k + 1` in
`SimpleGraph.hammingGraph ι α` equals the closed Hamming ball `TauCeti.hammingBall x k` as a set. -/
theorem ball_succ_hammingGraph {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (x : ι → α) (k : ℕ) :
    (hammingGraph ι α).ball x (k + 1) = (TauCeti.hammingBall x k : Set (ι → α)) := by
  ext y
  rw [mem_ball, edist_hammingGraph, ENat.lt_natCast_add_one_iff, Nat.cast_le,
    hammingDist_comm y x, Finset.mem_coe, TauCeti.mem_hammingBall]

/-- The open graph ball `(uniformHammingGraph n q).ball x (k + 1)` of radius `k + 1` in
`SimpleGraph.uniformHammingGraph n q` equals `TauCeti.hammingBall x k` as a set. -/
theorem ball_succ_uniformHammingGraph {n q : ℕ} (x : Fin n → Fin q) (k : ℕ) :
    (uniformHammingGraph n q).ball x (k + 1) = (TauCeti.hammingBall x k : Set (Fin n → Fin q)) :=
  ball_succ_hammingGraph x k

/-- The open graph ball `(hypercubeGraph n).ball x (k + 1)` of radius `k + 1` in
`SimpleGraph.hypercubeGraph n` equals `TauCeti.hammingBall x k` as a set. -/
theorem ball_succ_hypercubeGraph {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    (hypercubeGraph n).ball x (k + 1) = (TauCeti.hammingBall x k : Set (Fin n → Bool)) :=
  ball_succ_hammingGraph x k

/-- Exact cardinality of `(hammingGraph ι α).ball x (k + 1)` in terms of
`TauCeti.hammingBallVolume`. -/
@[simp]
theorem ncard_ball_succ_hammingGraph {ι α : Type*} [Fintype ι] [Fintype α] (x : ι → α) (k : ℕ) :
    ((hammingGraph ι α).ball x (k + 1)).ncard =
      TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) k := by
  classical
  rw [ball_succ_hammingGraph, Set.ncard_coe_finset, TauCeti.card_hammingBall]

/-- Exact cardinality of `(uniformHammingGraph n q).ball x (k + 1)` in terms of
`TauCeti.hammingBallVolume`. -/
@[simp] theorem ncard_ball_succ_uniformHammingGraph {n q : ℕ} (x : Fin n → Fin q) (k : ℕ) :
    ((uniformHammingGraph n q).ball x (k + 1)).ncard = TauCeti.hammingBallVolume q n k := by
  simp [uniformHammingGraph_eq_hammingGraph]

/-- Exact cardinality of `(hypercubeGraph n).ball x (k + 1)` in terms of
`TauCeti.hammingBallVolume`. -/
@[simp] theorem ncard_ball_succ_hypercubeGraph {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    ((hypercubeGraph n).ball x (k + 1)).ncard = TauCeti.hammingBallVolume 2 n k := by
  simp [hypercubeGraph_eq_hammingGraph]

/-- **Binary antipodal distance identity**: for any `x, y : ι → Fin 2` and coordinatewise
complement `fun i ↦ 1 - x i`, the Hamming distances to `x` and to its complement sum to
`Fintype.card ι`. -/
theorem hammingDist_add_hammingDist_compl {ι : Type*} [Fintype ι] (x y : ι → Fin 2) :
    hammingDist x y + hammingDist (fun i ↦ 1 - x i) y = Fintype.card ι := by
  have hcompl : ∀ a b : Fin 2, (1 - a ≠ b) ↔ ¬ (a ≠ b) := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> decide
  have hfilter : (Finset.univ.filter fun i ↦ 1 - x i ≠ y i) =
      Finset.univ.filter fun i ↦ ¬ (x i ≠ y i) := by
    ext i; simp [hcompl (x i) (y i)]
  rw [hammingDist, hammingDist, hfilter,
    Finset.card_filter_add_card_filter_not (fun i : ι ↦ x i ≠ y i), Finset.card_univ]

/-- **Antipodal binary Hamming-ball covering**: whenever `(Fintype.card ι + 1) / 2 ≤ b`, the
radius-`b` closed Hamming ball around `x : ι → Fin 2` and the radius-`(b - 1)` closed Hamming ball
around its complement `fun i ↦ 1 - x i` cover `Finset.univ`. -/
theorem hammingBall_union_compl_eq_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Fin 2) {b : ℕ} (hb : (Fintype.card ι + 1) / 2 ≤ b) :
    TauCeti.hammingBall x b ∪ TauCeti.hammingBall (fun i ↦ 1 - x i) (b - 1) = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun y ↦ ?_
  rw [Finset.mem_union, TauCeti.mem_hammingBall, TauCeti.mem_hammingBall]
  have hsum := hammingDist_add_hammingDist_compl x y
  omega

/-- **Sharp antipodal binary covering equivalence**: for `1 ≤ b` (so `b - 1` is non-clamped),
`TauCeti.hammingBall x b ∪ TauCeti.hammingBall (fun i ↦ 1 - x i) (b - 1) = Finset.univ` holds if
and only if `(Fintype.card ι + 1) / 2 ≤ b`. -/
theorem hammingBall_union_compl_eq_univ_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Fin 2) {b : ℕ} (hb : 1 ≤ b) :
    TauCeti.hammingBall x b ∪ TauCeti.hammingBall (fun i ↦ 1 - x i) (b - 1) = Finset.univ ↔
      (Fintype.card ι + 1) / 2 ≤ b := by
  refine ⟨fun huniv ↦ ?_, hammingBall_union_compl_eq_univ x⟩
  by_contra hlt; push Not at hlt
  have hcard : b + 1 ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
  obtain ⟨E, -, hE⟩ := (Finset.univ : Finset ι).exists_subset_card_eq hcard
  let y : ι → Fin 2 := fun i ↦ if i ∈ E then 1 - x i else x i
  have hne_compl : ∀ a : Fin 2, a ≠ 1 - a := fun a ↦ by fin_cases a <;> decide
  have hdist_x : hammingDist x y = b + 1 := by
    have hEq : (Finset.univ.filter fun i ↦ x i ≠ y i) = E := by
      ext i; by_cases hi : i ∈ E <;> simp [y, hi, hne_compl (x i)]
    rw [hammingDist, hEq, hE]
  have hsum := hammingDist_add_hammingDist_compl x y
  have hy_mem : y ∈ TauCeti.hammingBall x b ∪ TauCeti.hammingBall (fun i ↦ 1 - x i) (b - 1) :=
    huniv ▸ Finset.mem_univ y
  rw [Finset.mem_union, TauCeti.mem_hammingBall, TauCeti.mem_hammingBall] at hy_mem
  omega

/-- Boolean complement distance identity: for any `x, y : ι → Bool`,
`hammingDist x y + hammingDist (fun i ↦ !x i) y = Fintype.card ι`. -/
theorem hammingDist_add_hammingDist_not {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    hammingDist x y + hammingDist (fun i ↦ !x i) y = Fintype.card ι := by
  have hnot : ∀ a b : Bool, ((!a) ≠ b) ↔ ¬ (a ≠ b) := fun a b ↦ by cases a <;> cases b <;> decide
  have hfilter : (Finset.univ.filter fun i ↦ (!x i) ≠ y i) =
      Finset.univ.filter fun i ↦ ¬ (x i ≠ y i) := by
    ext i; exact Finset.mem_filter.trans (by simp [hnot (x i) (y i)])
  rw [hammingDist, hammingDist, hfilter,
    Finset.card_filter_add_card_filter_not (fun i : ι ↦ x i ≠ y i), Finset.card_univ]

/-- Boolean antipodal Hamming-ball covering: whenever `(Fintype.card ι + 1) / 2 ≤ b`, the
radius-`b` closed Hamming ball around `x : ι → Bool` and the radius-`(b - 1)` closed Hamming ball
around `fun i ↦ !x i` cover `Finset.univ`. -/
theorem hammingBall_union_not_eq_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) {b : ℕ} (hb : (Fintype.card ι + 1) / 2 ≤ b) :
    TauCeti.hammingBall x b ∪ TauCeti.hammingBall (fun i ↦ !x i) (b - 1) = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun y ↦ ?_
  rw [Finset.mem_union, TauCeti.mem_hammingBall, TauCeti.mem_hammingBall]
  have hsum := hammingDist_add_hammingDist_not x y
  omega
end BallsAndCovering
/-! ### Nontrivial witnesses on `Fin 2 → Fin 2` (`uniformHammingGraph 2 2`) -/
section Witnesses
/-- **Positive `[Nontrivial]` adjacency witness** on `Fin 2 → Fin 2`: `(0, 0)` and `(1, 0)` are
adjacent in `SimpleGraph.uniformHammingGraph 2 2`. -/
theorem adj_uniformHammingGraph_two_two_witness :
    (uniformHammingGraph 2 2).Adj (fun _ ↦ 0) (Function.update (fun _ ↦ 0) 0 1) :=
  adj_uniformHammingGraph_update (fun _ ↦ 0) 0 (by decide)

/-- **Negative `[Nontrivial]` non-adjacency witness** on `Fin 2 → Fin 2`: the distinct antipodal
words `(0, 0)` and `(1, 1)` are at distance `2` and are not adjacent in
`SimpleGraph.uniformHammingGraph 2 2`. -/
theorem not_adj_uniformHammingGraph_two_two_antipodal :
    (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) ∧
      ¬ (uniformHammingGraph 2 2).Adj (fun _ ↦ 0) (fun _ ↦ 1) ∧
      (uniformHammingGraph 2 2).dist (fun _ ↦ 0) (fun _ ↦ 1) = 2 := by
  refine ⟨fun h ↦ by simpa using congrFun h 0, ?_, ?_⟩
  · rw [uniformHammingGraph_adj_iff_hammingDist_eq_one]; decide
  · rw [dist_uniformHammingGraph]; decide

/-- `SimpleGraph.uniformHammingGraph 2 2` is non-empty (has edges). -/
theorem uniformHammingGraph_two_two_ne_bot : uniformHammingGraph 2 2 ≠ ⊥ := by
  rw [ne_eq, uniformHammingGraph_eq_bot_iff]; omega

/-- `SimpleGraph.uniformHammingGraph 2 2` is not a complete graph ($C_4 \ne K_4$). -/
theorem uniformHammingGraph_two_two_ne_top : uniformHammingGraph 2 2 ≠ ⊤ :=
  ne_top_iff_exists_not_adj.mpr
    ⟨fun _ ↦ 0, fun _ ↦ 1, not_adj_uniformHammingGraph_two_two_antipodal.1,
      not_adj_uniformHammingGraph_two_two_antipodal.2.1⟩

/-- **Negative connectedness witness**: `SimpleGraph.uniformHammingGraph 2 0` is not connected
because its alphabet `Fin 0` is empty while `2 ≠ 0`. -/
theorem not_connected_uniformHammingGraph_two_zero : ¬ (uniformHammingGraph 2 0).Connected := by
  rw [connected_uniformHammingGraph_iff]; omega

/-- On `Fin 2 → Fin 2`, a single radius-`1` Hamming ball does not cover `Finset.univ`, whereas
together with the antipodal radius-`0` ball it covers `Finset.univ`. -/
theorem hammingBall_zero_one_ne_univ_fin_two :
    TauCeti.hammingBall (fun _ : Fin 2 ↦ (0 : Fin 2)) 1 ≠ Finset.univ ∧
      TauCeti.hammingBall (fun _ : Fin 2 ↦ (0 : Fin 2)) 1 ∪
          TauCeti.hammingBall (fun _ : Fin 2 ↦ (1 : Fin 2)) 0 = Finset.univ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmem : (fun _ : Fin 2 ↦ (1 : Fin 2)) ∈
        TauCeti.hammingBall (fun _ : Fin 2 ↦ (0 : Fin 2)) 1 := h ▸ Finset.mem_univ _
    rw [TauCeti.mem_hammingBall] at hmem
    revert hmem; decide
  · simpa using hammingBall_union_compl_eq_univ (fun _ : Fin 2 ↦ (0 : Fin 2)) (b := 1) (by decide)
end Witnesses
end SimpleGraph
