module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Tactic.FinCases

/-!
# Finite $k$-Dimensional Grid Graphs

This module defines finite $k$-dimensional Cartesian grid graphs
$G(\alpha_0, \dots, \alpha_{k-1}) = \square_{i=0}^{k-1} P_{\alpha_i + 1}$ on
$\prod_{i=0}^{k-1} \mathrm{Fin}(\alpha_i + 1)$ as indexed Cartesian box products of path graphs,
and develops their canonical isomorphisms, induced subgraph embeddings, exact vertex and edge
counts, connectedness, bipartiteness, triangle-freeness, minimum degree, and girth.

## Main declarations

- `Combinatorics.Grid.gridGraph`, `Combinatorics.Grid.gridGraph_def`,
  `Combinatorics.Grid.gridGraph_adj`, `Combinatorics.Grid.instDecidableRelGridGraphAdj`,
  `Combinatorics.Grid.gridGraph_eq_piBoxProd`: finite $k$-dimensional grid graph and core API.
- `Combinatorics.Grid.gridGraphOneIsoPathGraph`, `Combinatorics.Grid.gridGraphTwoIsoRectGrid`,
  `Combinatorics.Grid.gridGraphOnesIsoHypercube`, `Combinatorics.Grid.gridGraphCongr`,
  `Combinatorics.Grid.gridGraphSnocIso`, `Combinatorics.Grid.gridGraphSumIso`: graph
  isomorphisms identifying $1$-dimensional grids with path graphs, $2$-dimensional grids with
  rectangular grids `Combinatorics.Grid.rectGridGraph`, unit-side grids with hypercubes
  `SimpleGraph.hypercubeGraph`, axis permutations, snoc decomposition, and concatenation box
  products.
- `Combinatorics.Grid.gridGraphEmbOfLe`, `Combinatorics.Grid.gridGraphDropAxisEmb`: induced
  graph embeddings from coordinatewise side-length bounds and coordinate-axis inclusions.
- `Combinatorics.Grid.card_gridGraph_vertex`, `Combinatorics.Grid.card_edgeFinset_gridGraph`,
  `Combinatorics.Grid.card_edgeFinset_gridGraph_rat`, `Combinatorics.Grid.connected_gridGraph`,
  `Combinatorics.Grid.isBipartite_gridGraph`, `Combinatorics.Grid.cliqueFree_gridGraph_three`,
  `Combinatorics.Grid.two_le_degree_gridGraph`, `Combinatorics.Grid.egirth_gridGraph`,
  `Combinatorics.Grid.girth_gridGraph`: exact enumerative, structural, degree, and girth
  theorems under standard Lean axioms.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

section Core

/-- The finite $k$-dimensional grid graph with side lengths $\alpha_0, \dots, \alpha_{k-1}$
(having $\alpha_i + 1$ vertices along axis $i$), defined as the indexed Cartesian box product of
`SimpleGraph.pathGraph (α i + 1)` over `i : Fin k`. -/
def gridGraph {k : ℕ} (α : Fin k → ℕ) : SimpleGraph (∀ i : Fin k, Fin (α i + 1)) :=
  SimpleGraph.piBoxProd fun i ↦ SimpleGraph.pathGraph (α i + 1)

/-- Definitional unfolding of `Combinatorics.Grid.gridGraph`. -/
theorem gridGraph_def {k : ℕ} (α : Fin k → ℕ) :
    gridGraph α =
      { Adj := fun x y ↦
          ∃ i : Fin k, (SimpleGraph.pathGraph (α i + 1)).Adj (x i) (y i) ∧
            ∀ j : Fin k, j ≠ i → x j = y j
        symm.symm := fun _ _ ⟨i, hadj, heq⟩ ↦
          ⟨i, hadj.symm, fun j hj ↦ (heq j hj).symm⟩
        loopless.irrefl := fun _ ⟨i, hadj, _⟩ ↦
          (SimpleGraph.pathGraph (α i + 1)).loopless.irrefl _ hadj } := by
  rfl

/-- `Combinatorics.Grid.gridGraph α` coincides with the indexed Cartesian box product
`SimpleGraph.piBoxProd` of `SimpleGraph.pathGraph (α i + 1)`. -/
theorem gridGraph_eq_piBoxProd {k : ℕ} (α : Fin k → ℕ) :
    gridGraph α = SimpleGraph.piBoxProd fun i ↦ SimpleGraph.pathGraph (α i + 1) := by
  rfl

/-- Adjacency characterization in `Combinatorics.Grid.gridGraph`: two grid vertices are adjacent if
and only if they are adjacent in `SimpleGraph.pathGraph (α i + 1)` at a single axis `i` and agree
at all other axes. -/
@[simp, grind =]
theorem gridGraph_adj {k : ℕ} {α : Fin k → ℕ} {x y : ∀ i : Fin k, Fin (α i + 1)} :
    (gridGraph α).Adj x y ↔
      ∃ i : Fin k, (SimpleGraph.pathGraph (α i + 1)).Adj (x i) (y i) ∧
        ∀ j : Fin k, j ≠ i → x j = y j :=
  Iff.rfl

/- Global `DecidableRel` instance on `(gridGraph α).Adj` is safe because it is keyed on the
opaque constant `Combinatorics.Grid.gridGraph` and cannot collide with `piBoxProd`. -/
/-- Adjacency in `Combinatorics.Grid.gridGraph` is decidable. -/
instance instDecidableRelGridGraphAdj {k : ℕ} (α : Fin k → ℕ) :
    DecidableRel (gridGraph α).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (∃ i : Fin k, (SimpleGraph.pathGraph (α i + 1)).Adj (x i) (y i) ∧
      ∀ j : Fin k, j ≠ i → x j = y j))

end Core

section IsomorphismsAndEmbeddings

/-- Canonical graph isomorphism identifying the $1$-dimensional grid graph `gridGraph ![n]`
with `SimpleGraph.pathGraph (n + 1)`. -/
def gridGraphOneIsoPathGraph (n : ℕ) :
    gridGraph ![n] ≃g SimpleGraph.pathGraph (n + 1) where
  toFun x := x 0
  invFun v i := Fin.cast (congrArg (fun j : Fin 1 ↦ ![n] j + 1) (Fin.eq_zero i).symm) v
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv v := rfl
  map_rel_iff' {x y} := by
    rw [gridGraph_adj]
    refine ⟨fun h ↦ ⟨0, h, fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩, fun ⟨i, hi, _⟩ ↦ ?_⟩
    fin_cases i
    exact hi

/-- Forward action of `Combinatorics.Grid.gridGraphOneIsoPathGraph`. -/
@[simp, grind =]
theorem gridGraphOneIsoPathGraph_apply (n : ℕ) (x : ∀ i : Fin 1, Fin (![n] i + 1)) :
    gridGraphOneIsoPathGraph n x = x 0 := by
  rfl

/-- Inverse action of `Combinatorics.Grid.gridGraphOneIsoPathGraph`. -/
@[simp, grind =]
theorem gridGraphOneIsoPathGraph_symm_apply (n : ℕ) (v : Fin (n + 1)) (i : Fin 1) :
    (gridGraphOneIsoPathGraph n).symm v i =
      Fin.cast (congrArg (fun j : Fin 1 ↦ ![n] j + 1) (Fin.eq_zero i).symm) v := by
  rfl

/-- Canonical graph isomorphism identifying the $2$-dimensional grid graph `gridGraph ![m, n]`
with `Combinatorics.Grid.rectGridGraph (m + 1) (n + 1)`. -/
def gridGraphTwoIsoRectGrid (m n : ℕ) :
    gridGraph ![m, n] ≃g rectGridGraph (m + 1) (n + 1) where
  toFun x := (x 0, x 1)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv p := Prod.ext rfl rfl
  map_rel_iff' {x y} := by
    rw [rectGridGraph_eq_boxProd, SimpleGraph.boxProd_adj, gridGraph_adj]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
      · refine ⟨0, h0, fun j hj ↦ ?_⟩
        fin_cases j
        · exact (hj rfl).elim
        · exact h1
      · refine ⟨1, h1, fun j hj ↦ ?_⟩
        fin_cases j
        · exact h0
        · exact (hj rfl).elim
    · rintro ⟨i, hi, heq⟩
      fin_cases i
      · exact Or.inl ⟨hi, heq 1 (by decide)⟩
      · exact Or.inr ⟨hi, heq 0 (by decide)⟩

/-- Forward action of `Combinatorics.Grid.gridGraphTwoIsoRectGrid`. -/
@[simp, grind =]
theorem gridGraphTwoIsoRectGrid_apply (m n : ℕ) (x : ∀ i : Fin 2, Fin (![m, n] i + 1)) :
    gridGraphTwoIsoRectGrid m n x = (x 0, x 1) := by
  rfl

/-- Inverse action of `Combinatorics.Grid.gridGraphTwoIsoRectGrid` at coordinate `0`. -/
@[simp, grind =]
theorem gridGraphTwoIsoRectGrid_symm_apply_zero (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    (gridGraphTwoIsoRectGrid m n).symm p 0 = p.1 := by
  rfl

/-- Inverse action of `Combinatorics.Grid.gridGraphTwoIsoRectGrid` at coordinate `1`. -/
@[simp, grind =]
theorem gridGraphTwoIsoRectGrid_symm_apply_one (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    (gridGraphTwoIsoRectGrid m n).symm p 1 = p.2 := by
  rfl

/-- Inverse action of `Combinatorics.Grid.gridGraphTwoIsoRectGrid`. -/
@[grind =]
theorem gridGraphTwoIsoRectGrid_symm_apply (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    (gridGraphTwoIsoRectGrid m n).symm p = fun
      | ⟨0, _⟩ => p.1
      | ⟨1, _⟩ => p.2 := by
  rfl

/-- Canonical graph isomorphism identifying the unit-$k$-cube grid `gridGraph (fun _ : Fin k ↦ 1)`
with `SimpleGraph.hypercubeGraph k`. -/
def gridGraphOnesIsoHypercube (k : ℕ) :
    gridGraph (fun _ : Fin k ↦ 1) ≃g SimpleGraph.hypercubeGraph k where
  toEquiv := (Equiv.refl (Fin k)).arrowCongr finTwoEquiv
  map_rel_iff' {x y} := by
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply,
      SimpleGraph.hypercubeGraph_adj, ne_eq, finTwoEquiv.apply_eq_iff_eq, gridGraph_adj]
    refine exists_congr fun i ↦ and_congr ?_ Iff.rfl
    have hxi := (x i).isLt
    have hyi := (y i).isLt
    rw [SimpleGraph.pathGraph_adj, Fin.ext_iff]
    omega

/-- Forward action of `Combinatorics.Grid.gridGraphOnesIsoHypercube`. -/
@[simp, grind =]
theorem gridGraphOnesIsoHypercube_apply (k : ℕ) (x : Fin k → Fin 2) :
    gridGraphOnesIsoHypercube k x = fun i ↦ finTwoEquiv (x i) := by
  rfl

/-- Inverse action of `Combinatorics.Grid.gridGraphOnesIsoHypercube`. -/
@[simp, grind =]
theorem gridGraphOnesIsoHypercube_symm_apply (k : ℕ) (y : Fin k → Bool) :
    (gridGraphOnesIsoHypercube k).symm y = fun i ↦ finTwoEquiv.symm (y i) := by
  rfl

private def congrToFun {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (α : Fin k₂ → ℕ)
    (x : ∀ i : Fin k₁, Fin ((α ∘ e) i + 1)) (j : Fin k₂) : Fin (α j + 1) :=
  Fin.cast (congrArg (fun t ↦ α t + 1) (e.apply_symm_apply j)) (x (e.symm j))

private def congrInvFun {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (α : Fin k₂ → ℕ)
    (y : ∀ j : Fin k₂, Fin (α j + 1)) (i : Fin k₁) : Fin ((α ∘ e) i + 1) :=
  y (e i)

/-- Graph isomorphism between grid graphs induced by an equivalence of coordinate axes
`e : Fin k₁ ≃ Fin k₂`. -/
def gridGraphCongr {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (α : Fin k₂ → ℕ) :
    gridGraph (α ∘ e) ≃g gridGraph α where
  toFun := congrToFun e α
  invFun := congrInvFun e α
  left_inv x := funext fun i ↦ Fin.ext (by
    change (x (e.symm (e i)) : ℕ) = (x i : ℕ)
    exact congrArg (fun t ↦ (x t : ℕ)) (e.symm_apply_apply i))
  right_inv y := funext fun j ↦ Fin.ext (by
    change (y (e (e.symm j)) : ℕ) = (y j : ℕ)
    exact congrArg (fun t ↦ (y t : ℕ)) (e.apply_symm_apply j))
  map_rel_iff' {x y} := by
    change (gridGraph α).Adj (congrToFun e α x) (congrToFun e α y) ↔
      (gridGraph (α ∘ e)).Adj x y
    rw [gridGraph_adj, gridGraph_adj]
    constructor
    · rintro ⟨j, hj, heq⟩
      refine ⟨e.symm j, ?_, fun i hi ↦ ?_⟩
      · simpa only [congrToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hj
      · apply Fin.ext
        have hne : e i ≠ j := fun h ↦ hi (by simpa using congrArg e.symm h)
        have hval := congrArg Fin.val (heq (e i) hne)
        simp only [congrToFun, Fin.val_cast] at hval
        have h1 : (x (e.symm (e i)) : ℕ) = (x i : ℕ) :=
          congrArg (fun t ↦ (x t : ℕ)) (e.symm_apply_apply i)
        have h2 : (y (e.symm (e i)) : ℕ) = (y i : ℕ) :=
          congrArg (fun t ↦ (y t : ℕ)) (e.symm_apply_apply i)
        omega
    · rintro ⟨i, hi, heq⟩
      refine ⟨e i, ?_, fun j hj ↦ Fin.ext ?_⟩
      · simp only [congrToFun, SimpleGraph.pathGraph_adj, Fin.val_cast]
        have h1 : (x (e.symm (e i)) : ℕ) = (x i : ℕ) :=
          congrArg (fun t ↦ (x t : ℕ)) (e.symm_apply_apply i)
        have h2 : (y (e.symm (e i)) : ℕ) = (y i : ℕ) :=
          congrArg (fun t ↦ (y t : ℕ)) (e.symm_apply_apply i)
        rw [SimpleGraph.pathGraph_adj] at hi
        omega
      · simp only [congrToFun, Fin.val_cast]
        have hne : e.symm j ≠ i := fun h ↦ hj (by simpa using congrArg e h)
        exact congrArg Fin.val (heq (e.symm j) hne)

/-- Forward action of `Combinatorics.Grid.gridGraphCongr`. -/
@[simp, grind =]
theorem gridGraphCongr_apply {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (α : Fin k₂ → ℕ)
    (x : ∀ i : Fin k₁, Fin ((α ∘ e) i + 1)) (j : Fin k₂) :
    gridGraphCongr e α x j =
      Fin.cast (congrArg (fun t ↦ α t + 1) (e.apply_symm_apply j)) (x (e.symm j)) := by
  rfl

/-- Inverse action of `Combinatorics.Grid.gridGraphCongr`. -/
@[simp, grind =]
theorem gridGraphCongr_symm_apply {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (α : Fin k₂ → ℕ)
    (y : ∀ j : Fin k₂, Fin (α j + 1)) (i : Fin k₁) :
    (gridGraphCongr e α).symm y i = y (e i) := by
  rfl

private def snocToFun {k : ℕ} (α : Fin k → ℕ) (n : ℕ)
    (x : ∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1)) :
    (∀ i : Fin k, Fin (α i + 1)) × Fin (n + 1) :=
  (fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) n α i)) (x i.castSucc),
    Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) n α)) (x (Fin.last k)))

private def snocInvFun {k : ℕ} (α : Fin k → ℕ) (n : ℕ)
    (p : (∀ i : Fin k, Fin (α i + 1)) × Fin (n + 1)) :
    ∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1) :=
  Fin.snoc (α := fun i ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1))
    (fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) n α i)).symm (p.1 i))
    (Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) n α)).symm p.2)

/-- Box-product decomposition for appending a single axis via `Fin.snoc`:
`gridGraph (Fin.snoc α n) ≃g (gridGraph α) □ SimpleGraph.pathGraph (n + 1)`. -/
def gridGraphSnocIso {k : ℕ} (α : Fin k → ℕ) (n : ℕ) :
    gridGraph (Fin.snoc α n) ≃g (gridGraph α) □ SimpleGraph.pathGraph (n + 1) where
  toFun := snocToFun α n
  invFun := snocInvFun α n
  left_inv x := funext fun i ↦ i.lastCases
    (Fin.ext (by simp [snocToFun, snocInvFun]))
    (fun j ↦ Fin.ext (by simp [snocToFun, snocInvFun]))
  right_inv p := Prod.ext
    (funext fun i ↦ Fin.ext (by simp [snocToFun, snocInvFun]))
    (Fin.ext (by simp [snocToFun, snocInvFun]))
  map_rel_iff' {x y} := by
    change ((gridGraph α) □ SimpleGraph.pathGraph (n + 1)).Adj
      (snocToFun α n x) (snocToFun α n y) ↔ (gridGraph (Fin.snoc α n)).Adj x y
    rw [SimpleGraph.boxProd_adj, gridGraph_adj, gridGraph_adj]
    constructor
    · rintro (⟨⟨i, hi, heq⟩, hlast⟩ | ⟨hlast, hinit⟩)
      · refine ⟨i.castSucc, ?_, fun j hj ↦ ?_⟩
        · simpa only [snocToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hi
        · refine j.lastCases (fun _ ↦ Fin.ext ?_) (fun j' hj' ↦ Fin.ext ?_) hj
          · simpa only [snocToFun, Fin.val_cast] using congrArg Fin.val hlast
          · have hne : j' ≠ i := fun h ↦ hj' (congrArg Fin.castSucc h)
            simpa only [snocToFun, Fin.val_cast] using congrArg Fin.val (heq j' hne)
      · refine ⟨Fin.last k, ?_, fun j hj ↦ ?_⟩
        · simpa only [snocToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hlast
        · refine j.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ Fin.ext ?_) hj
          simpa only [snocToFun, Fin.val_cast] using congrArg Fin.val (congrFun hinit j')
    · rintro ⟨i, hi, heq⟩
      refine i.lastCases (fun hi' heq' ↦ ?_) (fun i' hi' heq' ↦ ?_) hi heq
      · refine Or.inr ⟨?_, funext fun j ↦ Fin.ext ?_⟩
        · simpa only [snocToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hi'
        · simpa only [snocToFun, Fin.val_cast] using
            congrArg Fin.val (heq' j.castSucc (Fin.castSucc_lt_last j).ne)
      · refine Or.inl ⟨⟨i', ?_, fun j hj ↦ Fin.ext ?_⟩, Fin.ext ?_⟩
        · simpa only [snocToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hi'
        · simpa only [snocToFun, Fin.val_cast] using
            congrArg Fin.val (heq' j.castSucc (Fin.castSucc_inj.ne.mpr hj))
        · simpa only [snocToFun, Fin.val_cast] using
            congrArg Fin.val (heq' (Fin.last k) (Fin.castSucc_lt_last i').ne')

/-- Forward action of `Combinatorics.Grid.gridGraphSnocIso`. -/
@[simp, grind =]
theorem gridGraphSnocIso_apply {k : ℕ} (α : Fin k → ℕ) (n : ℕ)
    (x : ∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1)) :
    gridGraphSnocIso α n x =
      (fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) n α i))
          (x i.castSucc),
        Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) n α)) (x (Fin.last k))) := by
  rfl

/-- Inverse action of `Combinatorics.Grid.gridGraphSnocIso`. -/
@[simp, grind =]
theorem gridGraphSnocIso_symm_apply {k : ℕ} (α : Fin k → ℕ) (n : ℕ)
    (p : (∀ i : Fin k, Fin (α i + 1)) × Fin (n + 1)) :
    (gridGraphSnocIso α n).symm p =
      Fin.snoc (α := fun i ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1))
        (fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) n α i)).symm
          (p.1 i))
        (Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) n α)).symm p.2) := by
  rfl

private def sumToFun {k₁ k₂ : ℕ} (α : Fin k₁ → ℕ) (β : Fin k₂ → ℕ)
    (x : ∀ i : Fin (k₁ + k₂), Fin (Fin.append α β i + 1)) :
    (∀ i : Fin k₁, Fin (α i + 1)) × (∀ j : Fin k₂, Fin (β j + 1)) :=
  (fun i ↦ Fin.cast (congrArg (· + 1) (Fin.append_left α β i)) (x (Fin.castAdd k₂ i)),
    fun j ↦ Fin.cast (congrArg (· + 1) (Fin.append_right α β j)) (x (Fin.natAdd k₁ j)))

private def sumInvFun {k₁ k₂ : ℕ} (α : Fin k₁ → ℕ) (β : Fin k₂ → ℕ)
    (p : (∀ i : Fin k₁, Fin (α i + 1)) × (∀ j : Fin k₂, Fin (β j + 1))) :
    ∀ l : Fin (k₁ + k₂), Fin (Fin.append α β l + 1) :=
  Fin.addCases (motive := fun l ↦ Fin (Fin.append α β l + 1))
    (fun i ↦ Fin.cast (congrArg (· + 1) (Fin.append_left α β i)).symm (p.1 i))
    (fun j ↦ Fin.cast (congrArg (· + 1) (Fin.append_right α β j)).symm (p.2 j))

/-- Box-product decomposition for concatenating axis tuples via `Fin.append`:
`gridGraph (Fin.append α β) ≃g (gridGraph α) □ (gridGraph β)`. -/
def gridGraphSumIso {k₁ k₂ : ℕ} (α : Fin k₁ → ℕ) (β : Fin k₂ → ℕ) :
    gridGraph (Fin.append α β) ≃g (gridGraph α) □ (gridGraph β) where
  toFun := sumToFun α β
  invFun := sumInvFun α β
  left_inv x := funext fun l ↦ Fin.addCases
    (fun i ↦ Fin.ext (by simp [sumToFun, sumInvFun]))
    (fun j ↦ Fin.ext (by simp [sumToFun, sumInvFun])) l
  right_inv p := Prod.ext
    (funext fun i ↦ Fin.ext (by simp [sumToFun, sumInvFun]))
    (funext fun j ↦ Fin.ext (by simp [sumToFun, sumInvFun]))
  map_rel_iff' {x y} := by
    change ((gridGraph α) □ (gridGraph β)).Adj (sumToFun α β x) (sumToFun α β y) ↔
      (gridGraph (Fin.append α β)).Adj x y
    rw [SimpleGraph.boxProd_adj, gridGraph_adj, gridGraph_adj, gridGraph_adj]
    constructor
    · rintro (⟨⟨i, hi, heq⟩, hright⟩ | ⟨⟨j, hj, heq⟩, hleft⟩)
      · refine ⟨Fin.castAdd k₂ i, ?_, fun l hl ↦ ?_⟩
        · simpa only [sumToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hi
        · refine Fin.addCases (fun i' hi' ↦ Fin.ext ?_) (fun j' _ ↦ Fin.ext ?_) l hl
          · have hne : i' ≠ i := fun h ↦ hi' (congrArg (Fin.castAdd k₂) h)
            simpa only [sumToFun, Fin.val_cast] using congrArg Fin.val (heq i' hne)
          · simpa only [sumToFun, Fin.val_cast] using congrArg Fin.val (congrFun hright j')
      · refine ⟨Fin.natAdd k₁ j, ?_, fun l hl ↦ ?_⟩
        · simpa only [sumToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hj
        · refine Fin.addCases (fun i' _ ↦ Fin.ext ?_) (fun j' hj' ↦ Fin.ext ?_) l hl
          · simpa only [sumToFun, Fin.val_cast] using congrArg Fin.val (congrFun hleft i')
          · have hne : j' ≠ j := fun h ↦ hj' (congrArg (Fin.natAdd k₁) h)
            simpa only [sumToFun, Fin.val_cast] using congrArg Fin.val (heq j' hne)
    · rintro ⟨l, hl, heq⟩
      refine Fin.addCases (fun i hl' heq' ↦ ?_) (fun j hl' heq' ↦ ?_) l hl heq
      · refine Or.inl ⟨⟨i, ?_, fun i' hi' ↦ Fin.ext ?_⟩, funext fun j' ↦ Fin.ext ?_⟩
        · simpa only [sumToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hl'
        · have hne : Fin.castAdd k₂ i' ≠ Fin.castAdd k₂ i :=
            (Fin.castAdd_injective k₁ k₂).ne hi'
          simpa only [sumToFun, Fin.val_cast] using congrArg Fin.val (heq' (Fin.castAdd k₂ i') hne)
        · have hne : Fin.natAdd k₁ j' ≠ Fin.castAdd k₂ i := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          simpa only [sumToFun, Fin.val_cast] using congrArg Fin.val (heq' (Fin.natAdd k₁ j') hne)
      · refine Or.inr ⟨⟨j, ?_, fun j' hj' ↦ Fin.ext ?_⟩, funext fun i' ↦ Fin.ext ?_⟩
        · simpa only [sumToFun, SimpleGraph.pathGraph_adj, Fin.val_cast] using hl'
        · have hne : Fin.natAdd k₁ j' ≠ Fin.natAdd k₁ j := fun h ↦
            hj' (Fin.natAdd_injective _ _ h)
          simpa only [sumToFun, Fin.val_cast] using congrArg Fin.val (heq' (Fin.natAdd k₁ j') hne)
        · have hne : Fin.castAdd k₂ i' ≠ Fin.natAdd k₁ j := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
          simpa only [sumToFun, Fin.val_cast] using congrArg Fin.val (heq' (Fin.castAdd k₂ i') hne)

/-- Forward action of `Combinatorics.Grid.gridGraphSumIso`. -/
@[simp, grind =]
theorem gridGraphSumIso_apply {k₁ k₂ : ℕ} (α : Fin k₁ → ℕ) (β : Fin k₂ → ℕ)
    (x : ∀ i : Fin (k₁ + k₂), Fin (Fin.append α β i + 1)) :
    gridGraphSumIso α β x =
      (fun i ↦ Fin.cast (congrArg (· + 1) (Fin.append_left α β i)) (x (Fin.castAdd k₂ i)),
        fun j ↦ Fin.cast (congrArg (· + 1) (Fin.append_right α β j)) (x (Fin.natAdd k₁ j))) := by
  rfl

/-- Inverse action of `Combinatorics.Grid.gridGraphSumIso`. -/
@[simp, grind =]
theorem gridGraphSumIso_symm_apply {k₁ k₂ : ℕ} (α : Fin k₁ → ℕ) (β : Fin k₂ → ℕ)
    (p : (∀ i : Fin k₁, Fin (α i + 1)) × (∀ j : Fin k₂, Fin (β j + 1))) :
    (gridGraphSumIso α β).symm p =
      Fin.addCases (motive := fun l ↦ Fin (Fin.append α β l + 1))
        (fun i ↦ Fin.cast (congrArg (· + 1) (Fin.append_left α β i)).symm (p.1 i))
        (fun j ↦ Fin.cast (congrArg (· + 1) (Fin.append_right α β j)).symm (p.2 j)) := by
  rfl

private def embOfLeFun {k : ℕ} {α β : Fin k → ℕ} (hle : ∀ i, α i ≤ β i)
    (x : ∀ i : Fin k, Fin (α i + 1)) (i : Fin k) : Fin (β i + 1) :=
  Fin.castLE (Nat.add_le_add_right (hle i) 1) (x i)

/-- Induced graph embedding `gridGraph α ↪g gridGraph β` from coordinatewise side-length
inequalities `∀ i, α i ≤ β i`. -/
def gridGraphEmbOfLe {k : ℕ} {α β : Fin k → ℕ} (hle : ∀ i, α i ≤ β i) :
    gridGraph α ↪g gridGraph β where
  toFun := embOfLeFun hle
  inj' x y h := funext fun i ↦ Fin.ext <| by
    have := congrArg (fun f : ∀ j : Fin k, Fin (β j + 1) ↦ (f i : ℕ)) h
    simpa only [embOfLeFun, Fin.val_castLE] using this
  map_rel_iff' {x y} := by
    change (gridGraph β).Adj (embOfLeFun hle x) (embOfLeFun hle y) ↔ (gridGraph α).Adj x y
    simp only [embOfLeFun, gridGraph_adj, SimpleGraph.pathGraph_adj, Fin.val_castLE, Fin.ext_iff]

/-- Coordinate evaluation of `Combinatorics.Grid.gridGraphEmbOfLe`. -/
@[simp, grind =]
theorem gridGraphEmbOfLe_apply {k : ℕ} {α β : Fin k → ℕ} (hle : ∀ i, α i ≤ β i)
    (x : ∀ i : Fin k, Fin (α i + 1)) (i : Fin k) :
    gridGraphEmbOfLe hle x i = Fin.castLE (Nat.add_le_add_right (hle i) 1) (x i) := by
  rfl

private def dropAxisFun {m k : ℕ} (α : Fin k → ℕ) (e : Fin m ↪ Fin k)
    (x : ∀ a : Fin m, Fin ((α ∘ e) a + 1)) (j : Fin k) : Fin (α j + 1) :=
  if h : ∃ a : Fin m, e a = j then
    Fin.cast (congrArg (fun t ↦ α t + 1) (Fin.find_spec h))
      (x (Fin.find (fun a : Fin m ↦ e a = j) h))
  else 0

private lemma dropAxisFun_apply_eq {m k : ℕ} (α : Fin k → ℕ) (e : Fin m ↪ Fin k)
    (x : ∀ a : Fin m, Fin ((α ∘ e) a + 1)) (a : Fin m) :
    dropAxisFun α e x (e a) = x a := by
  have hex : ∃ a' : Fin m, e a' = e a := ⟨a, rfl⟩
  have ha : Fin.find (fun a' : Fin m ↦ e a' = e a) hex = a :=
    e.injective (Fin.find_spec hex)
  rw [dropAxisFun, dite_eq_left hex]
  exact Fin.ext (by simp only [Fin.val_cast]; exact congrArg (fun t ↦ (x t : ℕ)) ha)

private lemma dropAxisFun_apply_notMem {m k : ℕ} (α : Fin k → ℕ) (e : Fin m ↪ Fin k)
    (x : ∀ a : Fin m, Fin ((α ∘ e) a + 1)) {j : Fin k} (hj : ∀ a : Fin m, e a ≠ j) :
    dropAxisFun α e x j = 0 := by
  have h : ¬ ∃ a : Fin m, e a = j := fun ⟨a, ha⟩ ↦ hj a ha
  rw [dropAxisFun, dite_eq_right h]

/-- Induced graph embedding `gridGraph (α ∘ e) ↪g gridGraph α` along a coordinate-axis embedding
`e : Fin m ↪ Fin k`, fixing unused coordinates outside `Set.range e` to `0`. -/
def gridGraphDropAxisEmb {m k : ℕ} (α : Fin k → ℕ) (e : Fin m ↪ Fin k) :
    gridGraph (α ∘ e) ↪g gridGraph α where
  toFun := dropAxisFun α e
  inj' x y h := funext fun a ↦ by
    have hval := congrFun h (e a)
    rwa [dropAxisFun_apply_eq, dropAxisFun_apply_eq] at hval
  map_rel_iff' {x y} := by
    change (gridGraph α).Adj (dropAxisFun α e x) (dropAxisFun α e y) ↔
      (gridGraph (α ∘ e)).Adj x y
    rw [gridGraph_adj, gridGraph_adj]
    constructor
    · rintro ⟨j, hj, heq⟩
      by_cases h : ∃ a : Fin m, e a = j
      · obtain ⟨a, rfl⟩ := h
        refine ⟨a, ?_, fun b hb ↦ ?_⟩
        · rwa [dropAxisFun_apply_eq, dropAxisFun_apply_eq] at hj
        · have hne : e b ≠ e a := e.injective.ne hb
          have hval := heq (e b) hne
          rwa [dropAxisFun_apply_eq, dropAxisFun_apply_eq] at hval
      · have hj_all : ∀ a : Fin m, e a ≠ j := fun a ha ↦ h ⟨a, ha⟩
        rw [dropAxisFun_apply_notMem α e x hj_all,
          dropAxisFun_apply_notMem α e y hj_all] at hj
        exact (hj.ne rfl).elim
    · rintro ⟨a, ha, heq⟩
      refine ⟨e a, ?_, fun j hj ↦ ?_⟩
      · rwa [dropAxisFun_apply_eq, dropAxisFun_apply_eq]
      · by_cases h : ∃ b : Fin m, e b = j
        · obtain ⟨b, rfl⟩ := h
          have hne : b ≠ a := fun hba ↦ hj (congrArg e hba)
          rw [dropAxisFun_apply_eq, dropAxisFun_apply_eq]
          exact heq b hne
        · have hj_all : ∀ b : Fin m, e b ≠ j := fun b hb ↦ h ⟨b, hb⟩
          rw [dropAxisFun_apply_notMem α e x hj_all, dropAxisFun_apply_notMem α e y hj_all]

/-- Explicit coordinate formula for `Combinatorics.Grid.gridGraphDropAxisEmb`. -/
theorem gridGraphDropAxisEmb_def_apply {m k : ℕ} (α : Fin k → ℕ) (e : Fin m ↪ Fin k)
    (x : ∀ a : Fin m, Fin ((α ∘ e) a + 1)) (j : Fin k) :
    gridGraphDropAxisEmb α e x j =
      if h : ∃ a : Fin m, e a = j then
        Fin.cast (congrArg (fun t ↦ α t + 1) (Fin.find_spec h))
          (x (Fin.find (fun a : Fin m ↦ e a = j) h))
      else 0 := by
  rfl

/-- Evaluation of `Combinatorics.Grid.gridGraphDropAxisEmb` at an embedded axis `e a`. -/
@[simp, grind =]
theorem gridGraphDropAxisEmb_apply {m k : ℕ} (α : Fin k → ℕ) (e : Fin m ↪ Fin k)
    (x : ∀ a : Fin m, Fin ((α ∘ e) a + 1)) (a : Fin m) :
    gridGraphDropAxisEmb α e x (e a) = x a := by
  exact dropAxisFun_apply_eq α e x a

/-- Evaluation of `Combinatorics.Grid.gridGraphDropAxisEmb` at an unused axis `j ∉ Set.range e`
returns `0`. -/
@[simp, grind =]
theorem gridGraphDropAxisEmb_apply_of_notMem_range {m k : ℕ} (α : Fin k → ℕ) (e : Fin m ↪ Fin k)
    (x : ∀ a : Fin m, Fin ((α ∘ e) a + 1)) {j : Fin k} (hj : j ∉ Set.range e) :
    gridGraphDropAxisEmb α e x j = 0 := by
  exact dropAxisFun_apply_notMem α e x fun a ha ↦ hj ⟨a, ha⟩

end IsomorphismsAndEmbeddings

section CountsAndStructure

/-- Exact vertex count of `Combinatorics.Grid.gridGraph α`. -/
theorem card_gridGraph_vertex {k : ℕ} (α : Fin k → ℕ) :
    Fintype.card (∀ i : Fin k, Fin (α i + 1)) = ∏ i : Fin k, (α i + 1) := by
  simp [Fintype.card_pi]

private lemma degree_gridGraph_eq_sum {k : ℕ} (α : Fin k → ℕ)
    (x : ∀ i : Fin k, Fin (α i + 1)) :
    (gridGraph α).degree x =
      ∑ i : Fin k, (SimpleGraph.pathGraph (α i + 1)).degree (x i) := by
  have hpart : (gridGraph α).neighborFinset x =
      Finset.univ.biUnion fun i : Fin k ↦
        ((SimpleGraph.pathGraph (α i + 1)).neighborFinset (x i)).image (Function.update x i) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, gridGraph_adj, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, heq⟩
      refine ⟨i, y i, hi, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, (heq j hji).symm]
    · rintro ⟨i, a, ha, rfl⟩
      exact ⟨i, by simpa using ha, fun j hj ↦ by simp [hj]⟩
  have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i : Fin k ↦
        ((SimpleGraph.pathGraph (α i + 1)).neighborFinset (x i)).image (Function.update x i)) :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨a₂, _, heq⟩ := Finset.mem_image.mp hy₂
      have hval := congrFun heq i₁
      simp only [Function.update_self, Function.update_of_ne hne] at hval
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp ha₁).ne hval
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_image_of_injective _ (Function.update_injective x i),
    SimpleGraph.card_neighborFinset_eq_degree]

private def piSplitAtEquiv {k : ℕ} (α : Fin k → ℕ) (i : Fin k) :
    (∀ j : Fin k, Fin (α j + 1)) ≃
      Fin (α i + 1) × (∀ j : {j : Fin k // j ∈ Finset.univ.erase i}, Fin (α j.val + 1)) where
  toFun x := (x i, fun j ↦ x j.val)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩
  left_inv x := funext fun j ↦ by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by
    have hj : j.val ≠ i := Finset.ne_of_mem_erase j.property
    simp [hj])

private lemma sum_eval_degree_pathGraph {k : ℕ} (α : Fin k → ℕ) (i : Fin k) :
    ∑ x : (∀ j : Fin k, Fin (α j + 1)), (SimpleGraph.pathGraph (α i + 1)).degree (x i) =
      2 * (α i * ∏ j ∈ Finset.univ.erase i, (α j + 1)) := by
  have hinner (v : Fin (α i + 1)) :
      ∑ _ : (∀ j : {j : Fin k // j ∈ Finset.univ.erase i}, Fin (α j.val + 1)),
          (SimpleGraph.pathGraph (α i + 1)).degree v =
        (∏ j ∈ Finset.univ.erase i, (α j + 1)) * (SimpleGraph.pathGraph (α i + 1)).degree v := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_coe_sort (Finset.univ.erase i) (fun j ↦ α j + 1)]
  calc ∑ x : (∀ j : Fin k, Fin (α j + 1)), (SimpleGraph.pathGraph (α i + 1)).degree (x i)
      = ∑ p : Fin (α i + 1) ×
            (∀ j : {j : Fin k // j ∈ Finset.univ.erase i}, Fin (α j.val + 1)),
          (SimpleGraph.pathGraph (α i + 1)).degree p.1 :=
        Fintype.sum_equiv (piSplitAtEquiv α i) _ _ fun _ ↦ rfl
    _ = ∑ v : Fin (α i + 1),
          (∏ j ∈ Finset.univ.erase i, (α j + 1)) *
            (SimpleGraph.pathGraph (α i + 1)).degree v := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun v _ ↦ hinner v
    _ = (∏ j ∈ Finset.univ.erase i, (α j + 1)) *
          ∑ v : Fin (α i + 1), (SimpleGraph.pathGraph (α i + 1)).degree v := by
        rw [← Finset.mul_sum]
    _ = (∏ j ∈ Finset.univ.erase i, (α j + 1)) * (2 * α i) := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.card_edgeFinset_pathGraph,
          Nat.add_sub_cancel]
    _ = 2 * (α i * ∏ j ∈ Finset.univ.erase i, (α j + 1)) := by ring

/-- Exact edge count of `Combinatorics.Grid.gridGraph α`:
$\sum_{i} \alpha_i \prod_{j \neq i} (\alpha_j + 1)$. -/
theorem card_edgeFinset_gridGraph {k : ℕ} (α : Fin k → ℕ) :
    (gridGraph α).edgeFinset.card =
      ∑ i : Fin k, α i * ∏ j ∈ Finset.univ.erase i, (α j + 1) := by
  have htwo :
      2 * (gridGraph α).edgeFinset.card =
        2 * ∑ i : Fin k, α i * ∏ j ∈ Finset.univ.erase i, (α j + 1) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp_rw [degree_gridGraph_eq_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ sum_eval_degree_pathGraph α i
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) htwo

/-- Rational factored edge count formula for `Combinatorics.Grid.gridGraph α`:
$|E(G(\alpha))| = \Bigl(\prod_{i} (\alpha_i + 1)\Bigr) \sum_{i} \frac{\alpha_i}{\alpha_i + 1}$. -/
theorem card_edgeFinset_gridGraph_rat {k : ℕ} (α : Fin k → ℕ) :
    ((gridGraph α).edgeFinset.card : ℚ) =
      (∏ i : Fin k, ((α i : ℚ) + 1)) * ∑ i : Fin k, (α i : ℚ) / (α i + 1) := by
  rw [card_edgeFinset_gridGraph, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (α i : ℚ) + 1 ≠ 0 := by positivity
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin k ↦ (α j : ℚ) + 1) (Finset.mem_univ i)]
  field_simp [hne]

/-- Every finite $k$-dimensional grid graph `Combinatorics.Grid.gridGraph α` is connected. -/
theorem connected_gridGraph {k : ℕ} (α : Fin k → ℕ) : (gridGraph α).Connected :=
  SimpleGraph.Connected.piBoxProd fun i ↦ SimpleGraph.connected_pathGraph_add_one (α i)

/-- Every finite $k$-dimensional grid graph `Combinatorics.Grid.gridGraph α` is bipartite,
witnessed by the coordinate-sum parity $x \mapsto (\sum_i x_i) \bmod 2$. -/
theorem isBipartite_gridGraph {k : ℕ} (α : Fin k → ℕ) : (gridGraph α).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ ⟨(∑ i : Fin k, (x i : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩) fun {x y} hadj hcol ↦ ?_⟩
  obtain ⟨i, hadj_i, heq⟩ := gridGraph_adj.mp hadj
  have hmod := Fin.mk.inj hcol
  have hx : ∑ j : Fin k, (x j : ℕ) = (x i : ℕ) + ∑ j ∈ Finset.univ.erase i, (x j : ℕ) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ (x j : ℕ)) (Finset.mem_univ i)).symm
  have hy : ∑ j : Fin k, (y j : ℕ) = (y i : ℕ) + ∑ j ∈ Finset.univ.erase i, (y j : ℕ) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ (y j : ℕ)) (Finset.mem_univ i)).symm
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, (x j : ℕ) = ∑ j ∈ Finset.univ.erase i, (y j : ℕ) :=
    Finset.sum_congr rfl fun j hj ↦ congrArg Fin.val (heq j (Finset.ne_of_mem_erase hj))
  rw [SimpleGraph.pathGraph_adj] at hadj_i
  rw [hx, hy, hsum_eq] at hmod
  omega

/-- Every finite $k$-dimensional grid graph `Combinatorics.Grid.gridGraph α` is
triangle-free. -/
theorem cliqueFree_gridGraph_three {k : ℕ} (α : Fin k → ℕ) : (gridGraph α).CliqueFree 3 :=
  (isBipartite_gridGraph α).cliqueFree (by decide : 2 < 3)

private lemma exists_pathGraph_adj {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 1)) :
    ∃ v : Fin (n + 1), (SimpleGraph.pathGraph (n + 1)).Adj u v := by
  by_cases hu : (u : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, by rw [SimpleGraph.pathGraph_adj]; exact Or.inl (by simp [hu])⟩
  · exact ⟨⟨(u : ℕ) - 1, by omega⟩,
      by rw [SimpleGraph.pathGraph_adj]; exact Or.inr (by simp; omega)⟩

/-- Whenever a grid graph has at least two axes of side length $\ge 1$ (`1 ≤ α i` and `1 ≤ α j`
with `i ≠ j`), every vertex has degree at least $2$. -/
theorem two_le_degree_gridGraph {k : ℕ} (α : Fin k → ℕ)
    (h : ∃ i j : Fin k, i ≠ j ∧ 1 ≤ α i ∧ 1 ≤ α j) (x : ∀ i : Fin k, Fin (α i + 1)) :
    2 ≤ (gridGraph α).degree x := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  obtain ⟨a, ha⟩ := exists_pathGraph_adj hi (x i)
  obtain ⟨b, hb⟩ := exists_pathGraph_adj hj (x j)
  let y₁ : ∀ l : Fin k, Fin (α l + 1) := Function.update x i a
  let y₂ : ∀ l : Fin k, Fin (α l + 1) := Function.update x j b
  have hy₁ : y₁ ∈ (gridGraph α).neighborFinset x := by
    rw [SimpleGraph.mem_neighborFinset, gridGraph_adj]
    exact ⟨i, by simpa [y₁] using ha, fun l hl ↦ by simp [y₁, hl]⟩
  have hy₂ : y₂ ∈ (gridGraph α).neighborFinset x := by
    rw [SimpleGraph.mem_neighborFinset, gridGraph_adj]
    exact ⟨j, by simpa [y₂] using hb, fun l hl ↦ by simp [y₂, hl]⟩
  have hne : y₁ ≠ y₂ := fun heq ↦ by
    have hval := congrFun heq i
    simp only [y₁, y₂, Function.update_self, Function.update_of_ne hij] at hval
    exact ha.ne hval.symm
  have hsub : ({y₁, y₂} : Finset _) ⊆ (gridGraph α).neighborFinset x := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
  exact Finset.card_le_card hsub

/-- Whenever a grid graph has at least two axes of side length $\ge 1$ (`1 ≤ α i` and `1 ≤ α j`
with `i ≠ j`), its extended girth equals $4$. -/
theorem egirth_gridGraph {k : ℕ} (α : Fin k → ℕ)
    (h : ∃ i j : Fin k, i ≠ j ∧ 1 ≤ α i ∧ 1 ≤ α j) : (gridGraph α).egirth = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, j, hij, hi, hj⟩ := h
    let v₀ : ∀ l : Fin k, Fin (α l + 1) := fun _ ↦ 0
    let a₁ : Fin (α i + 1) := ⟨1, by omega⟩
    let b₁ : Fin (α j + 1) := ⟨1, by omega⟩
    let v₁ := Function.update v₀ i a₁
    let v₂ := Function.update v₁ j b₁
    let v₃ := Function.update v₀ j b₁
    have h₀₁ : (gridGraph α).Adj v₀ v₁ := gridGraph_adj.mpr
      ⟨i, (by rw [SimpleGraph.pathGraph_adj]; exact Or.inl (by simp [v₀, v₁, a₁])),
        fun l hl ↦ by simp [v₁, hl]⟩
    have h₁₂ : (gridGraph α).Adj v₁ v₂ := gridGraph_adj.mpr
      ⟨j, (by rw [SimpleGraph.pathGraph_adj]; exact Or.inl (by simp [v₀, v₁, v₂, b₁, hij.symm])),
        fun l hl ↦ by simp [v₂, hl]⟩
    have h₂₃ : (gridGraph α).Adj v₂ v₃ := gridGraph_adj.mpr
      ⟨i, (by rw [SimpleGraph.pathGraph_adj]; exact Or.inr (by simp [v₀, v₁, v₂, v₃, a₁, hij])),
        fun l hl ↦ by
          by_cases hlj : l = j
          · subst hlj; simp [v₂, v₃]
          · simp [v₁, v₂, v₃, hl, hlj]⟩
    have h₃₀ : (gridGraph α).Adj v₃ v₀ := gridGraph_adj.mpr
      ⟨j, (by rw [SimpleGraph.pathGraph_adj]; exact Or.inr (by simp [v₀, v₃, b₁])),
        fun l hl ↦ by simp [v₃, hl]⟩
    let w : (gridGraph α).Walk v₀ v₀ := .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₀ .nil)))
    have hv₁₃ : v₁ ≠ v₃ := fun heq ↦ by
      have := congrArg (fun f ↦ (f i : ℕ)) heq; simp [v₀, v₁, v₃, a₁, hij] at this
    have hv₂₀ : v₂ ≠ v₀ := fun heq ↦ by
      have := congrArg (fun f ↦ (f i : ℕ)) heq; simp [v₀, v₁, v₂, a₁, hij] at this
    have htail : w.tail.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      change ([v₁, v₂, v₃, v₀] : List _).Nodup
      simp [h₁₂.ne, hv₁₃, h₀₁.ne.symm, h₂₃.ne, hv₂₀, h₃₀.ne]
    exact (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨htail, by simp [w]⟩).egirth_le_length
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := fun hlen ↦ by
      obtain ⟨s, hs⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mpr ⟨a, w, hw, hlen⟩
      exact cliqueFree_gridGraph_three α s hs
    exact_mod_cast (by omega : (4 : ℕ) ≤ w.length)

/-- Whenever a grid graph has at least two axes of side length $\ge 1$ (`1 ≤ α i` and `1 ≤ α j`
with `i ≠ j`), its girth equals $4$. -/
theorem girth_gridGraph {k : ℕ} (α : Fin k → ℕ)
    (h : ∃ i j : Fin k, i ≠ j ∧ 1 ≤ α i ∧ 1 ≤ α j) :
    (gridGraph α).girth = 4 := by
  simp [SimpleGraph.girth, egirth_gridGraph α h]

end CountsAndStructure

section Witnesses

/-- Concrete $2 \times 2$ square witness (`gridGraph ![1, 1]`): $4$ vertices, $4$ edges, minimum
degree at least $2$, and girth $4$. -/
theorem gridGraph_one_one_witness :
    Fintype.card (∀ i : Fin 2, Fin (![1, 1] i + 1)) = 4 ∧
      (gridGraph ![1, 1]).edgeFinset.card = 4 ∧
      (gridGraph ![1, 1]).girth = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_gridGraph_vertex]; decide
  · rw [card_edgeFinset_gridGraph]; decide
  · exact girth_gridGraph ![1, 1] ⟨0, 1, by decide, by decide, by decide⟩

end Witnesses

end Combinatorics.Grid
