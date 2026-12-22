module

public import PaperLib.Algebra.FreeAlgebra.MinDegree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Algebraic Formulas: Syntax, Complexity Measures, and Semantics

This module defines unbounded fan-in algebraic formulas over arbitrary coefficient rings/fields `F`
and variable index types `ι`, together with their structural complexity measures, validity and
structural predicates, and evaluation semantics in both the non-commutative free algebra
`FreeAlgebra F ι` and the commutative multivariate polynomial ring `MvPolynomial ι F`.

## Main definitions

- `PaperLib.AlgFormula`: rooted tree syntax of unbounded fan-in algebraic formulas (`constOne`,
  `var`, `sum`, `prod`), with induction principle `PaperLib.AlgFormula.ind`.
- `PaperLib.AlgFormula.size`, `PaperLib.AlgFormula.depth`, `PaperLib.AlgFormula.prodDepth`,
  `PaperLib.AlgFormula.sumDepth`, `PaperLib.AlgFormula.syntacticDegree`,
  `PaperLib.AlgFormula.gateCount`, `PaperLib.AlgFormula.varList`, `PaperLib.AlgFormula.mapVars`:
  structural complexity measures and variable renaming.
- `PaperLib.AlgFormula.ForallGates`, `PaperLib.AlgFormula.Subformula`,
  `PaperLib.AlgFormula.IsNonConstSubformula`, `PaperLib.AlgFormula.IsWellFormed`,
  `PaperLib.AlgFormula.HasFanInLe`, `PaperLib.AlgFormula.HasMinProdFanIn`,
  `PaperLib.AlgFormula.HasExactProdFanIn`, `PaperLib.AlgFormula.IsSkew`,
  `PaperLib.AlgFormula.IsSyntacticallyHomogeneous`: structural well-formedness and formula classes.
- `PaperLib.AlgFormula.evalIn`, `PaperLib.AlgFormula.evalNC`, `PaperLib.AlgFormula.evalComm`:
  functorial evaluation in `F`-algebras, `FreeAlgebra F ι`, and `MvPolynomial ι F`.

## Main results

- `PaperLib.AlgFormula.IsWellFormed.one_le_size`,
  `PaperLib.AlgFormula.one_le_syntacticDegree_of_nonConst`: basic lower bounds on well-formed
  formulas.
- `PaperLib.AlgFormula.abelianize_evalNC`, `PaperLib.AlgFormula.evalNC_mapVars`,
  `PaperLib.AlgFormula.evalComm_mapVars`: functoriality and renaming naturality.
- `PaperLib.AlgFormula.totalDegree_evalComm_le_syntacticDegree`,
  `PaperLib.AlgFormula.evalNC_degreeLe`,
  `PaperLib.AlgFormula.IsSyntacticallyHomogeneous.evalComm_isHomogeneous`,
  `PaperLib.AlgFormula.IsSyntacticallyHomogeneous.evalNC_isHomogeneous`: degree and homogeneity
  bounds.

## References

- A. Shpilka and A. Yehudayoff, *Arithmetic Circuits: A survey of recent results and open
  questions*, Foundations and Trends in Theoretical Computer Science 5 (2010), 207–388,
  doi:10.1561/0400000039.
- R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity* (2021), GitHub
  survey.
-/

public section

namespace PaperLib

/-- An unbounded fan-in algebraic formula over coefficient type `F` and variable index type `ι`.
Internal `+`-gates (`sum`) and ordered `×`-gates (`prod`) take lists of `(edgeWeight, child)`
pairs. -/
inductive AlgFormula (F ι : Type*) : Type _ where
  /-- Constant leaf labelled by `1`. -/
  | constOne : AlgFormula F ι
  /-- Input variable leaf labelled by `x : ι`. -/
  | var (x : ι) : AlgFormula F ι
  /-- Addition gate computing a weighted linear combination of its children. -/
  | sum (children : List (F × AlgFormula F ι)) : AlgFormula F ι
  /-- Ordered multiplication gate computing the product of its weighted children. -/
  | prod (children : List (F × AlgFormula F ι)) : AlgFormula F ι

namespace AlgFormula

/-- Helper bound showing each child formula in a child list has strictly smaller `sizeOf` than the
parent gate. -/
theorem sizeOf_snd_lt_list {F ι : Type*} {cs : List (F × AlgFormula F ι)}
    {cg : F × AlgFormula F ι} (hmem : cg ∈ cs) : sizeOf cg.2 < 1 + sizeOf cs := by
  have h1 : sizeOf cg < sizeOf cs := List.sizeOf_lt_of_mem hmem
  have h2 : sizeOf cg.2 < sizeOf cg := by
    have : sizeOf cg = 1 + sizeOf cg.1 + sizeOf cg.2 := by
      rcases cg with ⟨a, b⟩
      rfl
    omega
  omega

private lemma attach_map_val {α β : Type*} (l : List α) (g : α → β) :
    (l.attach.map fun x ↦ g x.val) = l.map g := by
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

section SyntaxAndMeasures

variable {F ι κ : Type*}

/-- `AlgFormula F ι` is nontrivial over any `F` and `ι` since `constOne` and `sum []` differ. -/
instance instNontrivial : Nontrivial (AlgFormula F ι) :=
  ⟨⟨.constOne, .sum [], fun h ↦ by cases h⟩⟩

/-- Structural induction principle for `AlgFormula F ι` avoiding nested `List` recursion. -/
theorem ind {motive : AlgFormula F ι → Prop}
    (constOne : motive .constOne)
    (var : ∀ x, motive (.var x))
    (sum : ∀ cs, (∀ cg ∈ cs, motive cg.2) → motive (.sum cs))
    (prod : ∀ cs, (∀ cg ∈ cs, motive cg.2) → motive (.prod cs)) :
    ∀ f : AlgFormula F ι, motive f
  | .constOne => constOne
  | .var x => var x
  | .sum cs => sum cs fun cg hcg ↦
    have := sizeOf_snd_lt_list hcg
    ind constOne var sum prod cg.2
  | .prod cs => prod cs fun cg hcg ↦
    have := sizeOf_snd_lt_list hcg
    ind constOne var sum prod cg.2
termination_by f => sizeOf f

/-- Returns `true` iff the formula is a leaf (`constOne` or `var`). -/
@[expose] def isLeaf : AlgFormula F ι → Bool
  | .constOne | .var _ => true
  | .sum _ | .prod _ => false

@[simp, grind =] theorem isLeaf_constOne : (.constOne : AlgFormula F ι).isLeaf = true := rfl

@[simp, grind =] theorem isLeaf_var (x : ι) : (.var x : AlgFormula F ι).isLeaf = true := rfl

@[simp, grind =] theorem isLeaf_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).isLeaf = false := rfl

@[simp, grind =] theorem isLeaf_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).isLeaf = false := rfl

/-- The direct list of `(edgeWeight, child)` pairs of an internal gate (`[]` on leaves). -/
@[expose] def children : AlgFormula F ι → List (F × AlgFormula F ι)
  | .constOne | .var _ => []
  | .sum cs | .prod cs => cs

@[simp, grind =] theorem children_constOne :
    (.constOne : AlgFormula F ι).children = [] := rfl

@[simp, grind =] theorem children_var (x : ι) :
    (.var x : AlgFormula F ι).children = [] := rfl

@[simp, grind =] theorem children_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).children = cs := rfl

@[simp, grind =] theorem children_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).children = cs := rfl

/-- The size of an algebraic formula, defined as the number of leaves in the underlying tree. -/
def size : AlgFormula F ι → ℕ
  | .constOne | .var _ => 1
  | .sum cs | .prod cs => (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.size).sum
termination_by f => sizeOf f

private theorem size_eq_match (f : AlgFormula F ι) :
    f.size = match f with
      | .constOne | .var _ => 1
      | .sum cs | .prod cs => (cs.map fun cg ↦ cg.2.size).sum := by
  cases f with
  | constOne => rw [size]
  | var x => rw [size]
  | sum cs | prod cs =>
    rw [size]
    exact congrArg List.sum (attach_map_val cs fun cg ↦ cg.2.size)

@[simp, grind =] theorem size_constOne : (.constOne : AlgFormula F ι).size = 1 := by
  rw [size_eq_match]

@[simp, grind =] theorem size_var (x : ι) : (.var x : AlgFormula F ι).size = 1 := by
  rw [size_eq_match]

@[simp, grind =] theorem size_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).size = (cs.map fun cg ↦ cg.2.size).sum := by
  rw [size_eq_match]

@[simp, grind =] theorem size_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).size = (cs.map fun cg ↦ cg.2.size).sum := by
  rw [size_eq_match]

/-- The depth of an algebraic formula, defined as the longest leaf-to-root path length. -/
def depth : AlgFormula F ι → ℕ
  | .constOne | .var _ => 0
  | .sum cs | .prod cs => 1 + (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.depth).foldr max 0
termination_by f => sizeOf f

private theorem depth_eq_match (f : AlgFormula F ι) :
    f.depth = match f with
      | .constOne | .var _ => 0
      | .sum cs | .prod cs => 1 + (cs.map fun cg ↦ cg.2.depth).foldr max 0 := by
  cases f with
  | constOne => rw [depth]
  | var x => rw [depth]
  | sum cs | prod cs =>
    rw [depth]
    exact congrArg (fun l ↦ 1 + l.foldr max 0) (attach_map_val cs fun cg ↦ cg.2.depth)

@[simp, grind =] theorem depth_constOne : (.constOne : AlgFormula F ι).depth = 0 := by
  rw [depth_eq_match]

@[simp, grind =] theorem depth_var (x : ι) : (.var x : AlgFormula F ι).depth = 0 := by
  rw [depth_eq_match]

@[simp, grind =] theorem depth_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).depth = 1 + (cs.map fun cg ↦ cg.2.depth).foldr max 0 := by
  rw [depth_eq_match]

@[simp, grind =] theorem depth_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).depth = 1 + (cs.map fun cg ↦ cg.2.depth).foldr max 0 := by
  rw [depth_eq_match]

/-- The product-depth of a formula: maximum number of `×`-gates on a leaf-to-root path. -/
def prodDepth : AlgFormula F ι → ℕ
  | .constOne | .var _ => 0
  | .sum cs => (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.prodDepth).foldr max 0
  | .prod cs => 1 + (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.prodDepth).foldr max 0
termination_by f => sizeOf f

private theorem prodDepth_eq_match (f : AlgFormula F ι) :
    f.prodDepth = match f with
      | .constOne | .var _ => 0
      | .sum cs => (cs.map fun cg ↦ cg.2.prodDepth).foldr max 0
      | .prod cs => 1 + (cs.map fun cg ↦ cg.2.prodDepth).foldr max 0 := by
  cases f with
  | constOne => rw [prodDepth]
  | var x => rw [prodDepth]
  | sum cs =>
    rw [prodDepth]
    exact congrArg (List.foldr max 0) (attach_map_val cs fun cg ↦ cg.2.prodDepth)
  | prod cs =>
    rw [prodDepth]
    exact congrArg (fun l ↦ 1 + l.foldr max 0) (attach_map_val cs fun cg ↦ cg.2.prodDepth)

@[simp, grind =] theorem prodDepth_constOne : (.constOne : AlgFormula F ι).prodDepth = 0 := by
  rw [prodDepth_eq_match]

@[simp, grind =] theorem prodDepth_var (x : ι) : (.var x : AlgFormula F ι).prodDepth = 0 := by
  rw [prodDepth_eq_match]

@[simp, grind =] theorem prodDepth_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).prodDepth = (cs.map fun cg ↦ cg.2.prodDepth).foldr max 0 := by
  rw [prodDepth_eq_match]

@[simp, grind =] theorem prodDepth_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).prodDepth = 1 + (cs.map fun cg ↦ cg.2.prodDepth).foldr max 0 := by
  rw [prodDepth_eq_match]

/-- The sum-depth of an algebraic formula: maximum number of `+`-gates on a leaf-to-root path. -/
def sumDepth : AlgFormula F ι → ℕ
  | .constOne | .var _ => 0
  | .sum cs => 1 + (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.sumDepth).foldr max 0
  | .prod cs => (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.sumDepth).foldr max 0
termination_by f => sizeOf f

private theorem sumDepth_eq_match (f : AlgFormula F ι) :
    f.sumDepth = match f with
      | .constOne | .var _ => 0
      | .sum cs => 1 + (cs.map fun cg ↦ cg.2.sumDepth).foldr max 0
      | .prod cs => (cs.map fun cg ↦ cg.2.sumDepth).foldr max 0 := by
  cases f with
  | constOne => rw [sumDepth]
  | var x => rw [sumDepth]
  | sum cs =>
    rw [sumDepth]
    exact congrArg (fun l ↦ 1 + l.foldr max 0) (attach_map_val cs fun cg ↦ cg.2.sumDepth)
  | prod cs =>
    rw [sumDepth]
    exact congrArg (List.foldr max 0) (attach_map_val cs fun cg ↦ cg.2.sumDepth)

@[simp, grind =] theorem sumDepth_constOne : (.constOne : AlgFormula F ι).sumDepth = 0 := by
  rw [sumDepth_eq_match]

@[simp, grind =] theorem sumDepth_var (x : ι) : (.var x : AlgFormula F ι).sumDepth = 0 := by
  rw [sumDepth_eq_match]

@[simp, grind =] theorem sumDepth_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).sumDepth = 1 + (cs.map fun cg ↦ cg.2.sumDepth).foldr max 0 := by
  rw [sumDepth_eq_match]

@[simp, grind =] theorem sumDepth_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).sumDepth = (cs.map fun cg ↦ cg.2.sumDepth).foldr max 0 := by
  rw [sumDepth_eq_match]

/-- The syntactic degree of an algebraic formula (`0` for `constOne`, `1` for `var`, `max` at `+`,
and sum at `×`). -/
def syntacticDegree : AlgFormula F ι → ℕ
  | .constOne => 0
  | .var _ => 1
  | .sum cs => (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.syntacticDegree).foldr max 0
  | .prod cs => (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.syntacticDegree).sum
termination_by f => sizeOf f

private theorem syntacticDegree_eq_match (f : AlgFormula F ι) :
    f.syntacticDegree = match f with
      | .constOne => 0
      | .var _ => 1
      | .sum cs => (cs.map fun cg ↦ cg.2.syntacticDegree).foldr max 0
      | .prod cs => (cs.map fun cg ↦ cg.2.syntacticDegree).sum := by
  cases f with
  | constOne => rw [syntacticDegree]
  | var x => rw [syntacticDegree]
  | sum cs =>
    rw [syntacticDegree]
    exact congrArg (List.foldr max 0) (attach_map_val cs fun cg ↦ cg.2.syntacticDegree)
  | prod cs =>
    rw [syntacticDegree]
    exact congrArg List.sum (attach_map_val cs fun cg ↦ cg.2.syntacticDegree)

@[simp, grind =] theorem syntacticDegree_constOne :
    (.constOne : AlgFormula F ι).syntacticDegree = 0 := by rw [syntacticDegree_eq_match]

@[simp, grind =] theorem syntacticDegree_var (x : ι) :
    (.var x : AlgFormula F ι).syntacticDegree = 1 := by rw [syntacticDegree_eq_match]

@[simp, grind =] theorem syntacticDegree_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).syntacticDegree =
      (cs.map fun cg ↦ cg.2.syntacticDegree).foldr max 0 := by rw [syntacticDegree_eq_match]

@[simp, grind =] theorem syntacticDegree_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).syntacticDegree = (cs.map fun cg ↦ cg.2.syntacticDegree).sum := by
  rw [syntacticDegree_eq_match]

/-- Number of internal gates (`+` and `×`) in an algebraic formula. -/
def gateCount : AlgFormula F ι → ℕ
  | .constOne | .var _ => 0
  | .sum cs | .prod cs => 1 + (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.gateCount).sum
termination_by f => sizeOf f

private theorem gateCount_eq_match (f : AlgFormula F ι) :
    f.gateCount = match f with
      | .constOne | .var _ => 0
      | .sum cs | .prod cs => 1 + (cs.map fun cg ↦ cg.2.gateCount).sum := by
  cases f with
  | constOne => rw [gateCount]
  | var x => rw [gateCount]
  | sum cs | prod cs =>
    rw [gateCount]
    exact congrArg (fun l ↦ 1 + l.sum) (attach_map_val cs fun cg ↦ cg.2.gateCount)

@[simp, grind =] theorem gateCount_constOne : (.constOne : AlgFormula F ι).gateCount = 0 := by
  rw [gateCount_eq_match]

@[simp, grind =] theorem gateCount_var (x : ι) : (.var x : AlgFormula F ι).gateCount = 0 := by
  rw [gateCount_eq_match]

@[simp, grind =] theorem gateCount_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).gateCount = 1 + (cs.map fun cg ↦ cg.2.gateCount).sum := by
  rw [gateCount_eq_match]

@[simp, grind =] theorem gateCount_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).gateCount = 1 + (cs.map fun cg ↦ cg.2.gateCount).sum := by
  rw [gateCount_eq_match]

/-- Pre-order list of variable labels appearing at variable leaves of `f`. -/
def varList : AlgFormula F ι → List ι
  | .constOne => []
  | .var x => [x]
  | .sum cs | .prod cs => (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.2.varList).flatten
termination_by f => sizeOf f

private theorem varList_eq_match (f : AlgFormula F ι) :
    f.varList = match f with
      | .constOne => []
      | .var x => [x]
      | .sum cs | .prod cs => (cs.map fun cg ↦ cg.2.varList).flatten := by
  cases f with
  | constOne => rw [varList]
  | var x => rw [varList]
  | sum cs | prod cs =>
    rw [varList]
    exact congrArg List.flatten (attach_map_val cs fun cg ↦ cg.2.varList)

@[simp, grind =] theorem varList_constOne : (.constOne : AlgFormula F ι).varList = [] := by
  rw [varList_eq_match]

@[simp, grind =] theorem varList_var (x : ι) : (.var x : AlgFormula F ι).varList = [x] := by
  rw [varList_eq_match]

@[simp, grind =] theorem varList_sum (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).varList = (cs.map fun cg ↦ cg.2.varList).flatten := by
  rw [varList_eq_match]

@[simp, grind =] theorem varList_prod (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).varList = (cs.map fun cg ↦ cg.2.varList).flatten := by
  rw [varList_eq_match]

/-- Functorial relabeling of input variables along `φ : ι → κ`. -/
def mapVars (φ : ι → κ) : AlgFormula F ι → AlgFormula F κ
  | .constOne => .constOne
  | .var x => .var (φ x)
  | .sum cs => .sum (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      (cg.val.1, cg.val.2.mapVars φ))
  | .prod cs => .prod (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      (cg.val.1, cg.val.2.mapVars φ))
termination_by f => sizeOf f

private theorem mapVars_eq_match (φ : ι → κ) (f : AlgFormula F ι) :
    f.mapVars φ = match f with
      | .constOne => .constOne
      | .var x => .var (φ x)
      | .sum cs => .sum (cs.map fun cg ↦ (cg.1, cg.2.mapVars φ))
      | .prod cs => .prod (cs.map fun cg ↦ (cg.1, cg.2.mapVars φ)) := by
  cases f with
  | constOne => rw [mapVars]
  | var x => rw [mapVars]
  | sum cs =>
    rw [mapVars]
    exact congrArg AlgFormula.sum (attach_map_val cs fun cg ↦ (cg.1, cg.2.mapVars φ))
  | prod cs =>
    rw [mapVars]
    exact congrArg AlgFormula.prod (attach_map_val cs fun cg ↦ (cg.1, cg.2.mapVars φ))

@[simp, grind =] theorem mapVars_constOne (φ : ι → κ) :
    (.constOne : AlgFormula F ι).mapVars φ = .constOne := by rw [mapVars_eq_match]

@[simp, grind =] theorem mapVars_var (φ : ι → κ) (x : ι) :
    (.var x : AlgFormula F ι).mapVars φ = .var (φ x) := by rw [mapVars_eq_match]

@[simp, grind =] theorem mapVars_sum (φ : ι → κ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).mapVars φ = .sum (cs.map fun cg ↦ (cg.1, cg.2.mapVars φ)) := by
  rw [mapVars_eq_match]

@[simp, grind =] theorem mapVars_prod (φ : ι → κ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).mapVars φ = .prod (cs.map fun cg ↦ (cg.1, cg.2.mapVars φ)) := by
  rw [mapVars_eq_match]

@[simp, grind =] theorem mapVars_id (f : AlgFormula F ι) : f.mapVars id = f := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    rw [mapVars_sum]
    congr 1
    exact (List.map_congr_left (g := id) fun cg hcg ↦ by rw [ih cg hcg]; rfl).trans
      (List.map_id cs)
  | prod cs ih =>
    rw [mapVars_prod]
    congr 1
    exact (List.map_congr_left (g := id) fun cg hcg ↦ by rw [ih cg hcg]; rfl).trans
      (List.map_id cs)

@[simp, grind =] theorem size_mapVars (φ : ι → κ) (f : AlgFormula F ι) :
    (f.mapVars φ).size = f.size := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih | prod cs ih =>
    simp only [size_sum, size_prod, mapVars_sum, mapVars_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg

@[simp, grind =] theorem depth_mapVars (φ : ι → κ) (f : AlgFormula F ι) :
    (f.mapVars φ).depth = f.depth := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih | prod cs ih =>
    simp only [depth_sum, depth_prod, mapVars_sum, mapVars_prod, List.map_map]
    congr 2
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg

@[simp, grind =] theorem prodDepth_mapVars (φ : ι → κ) (f : AlgFormula F ι) :
    (f.mapVars φ).prodDepth = f.prodDepth := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    simp only [prodDepth_sum, mapVars_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg
  | prod cs ih =>
    simp only [prodDepth_prod, mapVars_prod, List.map_map]
    congr 2
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg

@[simp, grind =] theorem sumDepth_mapVars (φ : ι → κ) (f : AlgFormula F ι) :
    (f.mapVars φ).sumDepth = f.sumDepth := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    simp only [sumDepth_sum, mapVars_sum, List.map_map]
    congr 2
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg
  | prod cs ih =>
    simp only [sumDepth_prod, mapVars_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg

@[simp, grind =] theorem syntacticDegree_mapVars (φ : ι → κ) (f : AlgFormula F ι) :
    (f.mapVars φ).syntacticDegree = f.syntacticDegree := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    simp only [syntacticDegree_sum, mapVars_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg
  | prod cs ih =>
    simp only [syntacticDegree_prod, mapVars_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg

@[simp, grind =] theorem varList_mapVars (φ : ι → κ) (f : AlgFormula F ι) :
    (f.mapVars φ).varList = f.varList.map φ := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih | prod cs ih =>
    simp only [varList_sum, varList_prod, mapVars_sum, mapVars_prod, List.map_flatten,
      List.map_map]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ ih cg hcg

end SyntaxAndMeasures

/-! ### Structural Gate Predicates, Subformulas, and Well-Formedness -/

section StructuralPredicates

variable {F ι : Type*}

/-- Universal quantification of a predicate `P` over all subformulas (gates and leaves) of `f`. -/
def ForallGates (P : AlgFormula F ι → Prop) : AlgFormula F ι → Prop
  | .constOne => P .constOne
  | .var x => P (.var x)
  | .sum cs => P (.sum cs) ∧ ∀ cg : {x // x ∈ cs},
      have := sizeOf_snd_lt_list cg.property
      ForallGates P cg.val.2
  | .prod cs => P (.prod cs) ∧ ∀ cg : {x // x ∈ cs},
      have := sizeOf_snd_lt_list cg.property
      ForallGates P cg.val.2
termination_by f => sizeOf f

@[simp] theorem forallGates_constOne (P : AlgFormula F ι → Prop) :
    ForallGates P .constOne ↔ P .constOne := by rw [ForallGates]

@[simp] theorem forallGates_var (P : AlgFormula F ι → Prop) (x : ι) :
    ForallGates P (.var x) ↔ P (.var x) := by rw [ForallGates]

/-- Characterization of `ForallGates` on a `sum` gate. -/
theorem forallGates_sum_iff (P : AlgFormula F ι → Prop) (cs : List (F × AlgFormula F ι)) :
    ForallGates P (.sum cs) ↔ P (.sum cs) ∧ ∀ cg ∈ cs, ForallGates P cg.2 := by
  rw [ForallGates]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun cg hcg ↦ h ⟨cg, hcg⟩⟩, fun ⟨hp, h⟩ ↦ ⟨hp, fun ⟨cg, hcg⟩ ↦ h cg hcg⟩⟩

/-- Characterization of `ForallGates` on a `prod` gate. -/
theorem forallGates_prod_iff (P : AlgFormula F ι → Prop) (cs : List (F × AlgFormula F ι)) :
    ForallGates P (.prod cs) ↔ P (.prod cs) ∧ ∀ cg ∈ cs, ForallGates P cg.2 := by
  rw [ForallGates]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun cg hcg ↦ h ⟨cg, hcg⟩⟩, fun ⟨hp, h⟩ ↦ ⟨hp, fun ⟨cg, hcg⟩ ↦ h cg hcg⟩⟩

/-- Reflexive-transitive subformula relation `Subformula g f` (`g` is a gate or leaf of `f`). -/
inductive Subformula : AlgFormula F ι → AlgFormula F ι → Prop where
  | refl (f : AlgFormula F ι) : Subformula f f
  | child_sum {g : AlgFormula F ι} {cs : List (F × AlgFormula F ι)} {cg : F × AlgFormula F ι}
      (hmem : cg ∈ cs) (hsub : Subformula g cg.2) : Subformula g (.sum cs)
  | child_prod {g : AlgFormula F ι} {cs : List (F × AlgFormula F ι)} {cg : F × AlgFormula F ι}
      (hmem : cg ∈ cs) (hsub : Subformula g cg.2) : Subformula g (.prod cs)

/-- `ForallGates P f` holds if and only if `P g` holds for every subformula `g` of `f`. -/
theorem forallGates_iff_forall_subformula (P : AlgFormula F ι → Prop) (f : AlgFormula F ι) :
    f.ForallGates P ↔ ∀ g, Subformula g f → P g := by
  constructor
  · intro hf g hsub
    induction hsub with
    | refl =>
      cases g with
      | constOne => exact (forallGates_constOne P).mp hf
      | var x => exact (forallGates_var P x).mp hf
      | sum cs => exact ((forallGates_sum_iff P cs).mp hf).1
      | prod cs => exact ((forallGates_prod_iff P cs).mp hf).1
    | child_sum hmem _ ih => exact ih (((forallGates_sum_iff P _).mp hf).2 _ hmem)
    | child_prod hmem _ ih => exact ih (((forallGates_prod_iff P _).mp hf).2 _ hmem)
  · intro h
    induction f using AlgFormula.ind with
    | constOne => exact (forallGates_constOne P).mpr (h .constOne (.refl _))
    | var x => exact (forallGates_var P x).mpr (h (.var x) (.refl _))
    | sum cs ih =>
      refine (forallGates_sum_iff P cs).mpr
        ⟨h (.sum cs) (.refl _), fun cg hcg ↦ ih cg hcg fun g hg ↦ h g (.child_sum hcg hg)⟩
    | prod cs ih =>
      refine (forallGates_prod_iff P cs).mpr
        ⟨h (.prod cs) (.refl _), fun cg hcg ↦ ih cg hcg fun g hg ↦ h g (.child_prod hcg hg)⟩

/-- `Subformula` is transitive. -/
theorem Subformula.trans {a b c : AlgFormula F ι}
    (hab : Subformula a b) (hbc : Subformula b c) : Subformula a c := by
  induction hbc with
  | refl => exact hab
  | child_sum hmem _ ih => exact .child_sum hmem ih
  | child_prod hmem _ ih => exact .child_prod hmem ih

private lemma syntacticDegree_le_sum_of_mem {cs : List (F × AlgFormula F ι)}
    {cg : F × AlgFormula F ι} (hmem : cg ∈ cs) :
    cg.2.syntacticDegree ≤ (AlgFormula.sum cs).syntacticDegree := by
  induction cs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [syntacticDegree_sum, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact le_max_left _ _
    · exact ((syntacticDegree_sum tl) ▸ ih htl).trans (le_max_right _ _)

private lemma syntacticDegree_le_prod_of_mem {cs : List (F × AlgFormula F ι)}
    {cg : F × AlgFormula F ι} (hmem : cg ∈ cs) :
    cg.2.syntacticDegree ≤ (AlgFormula.prod cs).syntacticDegree := by
  induction cs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [syntacticDegree_prod, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_add_right _ _
    · exact ((syntacticDegree_prod tl) ▸ ih htl).trans (Nat.le_add_left _ _)

/-- Every gate in `f` has syntactic degree bounded by `f.syntacticDegree`. -/
theorem syntacticDegree_le_of_subformula {g f : AlgFormula F ι} (h : Subformula g f) :
    g.syntacticDegree ≤ f.syntacticDegree := by
  induction h with
  | refl => exact le_rfl
  | child_sum hmem _ ih => exact ih.trans (syntacticDegree_le_sum_of_mem hmem)
  | child_prod hmem _ ih => exact ih.trans (syntacticDegree_le_prod_of_mem hmem)

/-- Helper: every internal gate in `g` has non-zero edge weights, non-empty child list,
no `constOne` under `prod`, and no pure-`constOne` sum gate anywhere in `g`. -/
def IsNonConstSubformula [Zero F] : AlgFormula F ι → Prop
  | .constOne | .var _ => True
  | .sum cs =>
    cs ≠ [] ∧ (∃ cg ∈ cs, cg.2 ≠ .constOne) ∧
      ∀ cg : {x // x ∈ cs},
        have := sizeOf_snd_lt_list cg.property
        cg.val.1 ≠ 0 ∧ IsNonConstSubformula cg.val.2
  | .prod cs =>
    cs ≠ [] ∧ ∀ cg : {x // x ∈ cs},
      have := sizeOf_snd_lt_list cg.property
      cg.val.1 ≠ 0 ∧ cg.val.2 ≠ .constOne ∧ IsNonConstSubformula cg.val.2
termination_by f => sizeOf f

@[simp] theorem isNonConstSubformula_constOne [Zero F] :
    IsNonConstSubformula (.constOne : AlgFormula F ι) ↔ True := by rw [IsNonConstSubformula]

@[simp] theorem isNonConstSubformula_var [Zero F] (x : ι) :
    IsNonConstSubformula (.var x : AlgFormula F ι) ↔ True := by rw [IsNonConstSubformula]

/-- Equational characterization of `IsNonConstSubformula` at a `sum` gate. -/
theorem isNonConstSubformula_sum_iff [Zero F] (cs : List (F × AlgFormula F ι)) :
    IsNonConstSubformula (.sum cs) ↔
      cs ≠ [] ∧ (∃ cg ∈ cs, cg.2 ≠ .constOne) ∧
        ∀ cg ∈ cs, cg.1 ≠ 0 ∧ IsNonConstSubformula cg.2 := by
  rw [IsNonConstSubformula]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun cg hcg ↦ h3 ⟨cg, hcg⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun ⟨cg, hcg⟩ ↦ h3 cg hcg⟩⟩

/-- Equational characterization of `IsNonConstSubformula` at a `prod` gate. -/
theorem isNonConstSubformula_prod_iff [Zero F] (cs : List (F × AlgFormula F ι)) :
    IsNonConstSubformula (.prod cs) ↔
      cs ≠ [] ∧ ∀ cg ∈ cs, cg.1 ≠ 0 ∧ cg.2 ≠ .constOne ∧ IsNonConstSubformula cg.2 := by
  rw [IsNonConstSubformula]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun cg hcg ↦ h2 ⟨cg, hcg⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨cg, hcg⟩ ↦ h2 cg hcg⟩⟩

private lemma foldr_max_le_iff {α : Type*} (l : List α) (g : α → ℕ) (n : ℕ) :
    (l.map g).foldr max 0 ≤ n ↔ ∀ a ∈ l, g a ≤ n := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma le_foldr_max_of_mem {α : Type*} {l : List α} {g : α → ℕ} {a : α}
    (ha : a ∈ l) : g a ≤ (l.map g).foldr max 0 :=
  (foldr_max_le_iff l g _).mp le_rfl a ha

private lemma foldr_max_mono {α : Type*} (l : List α) (g h : α → ℕ)
    (hgh : ∀ a ∈ l, g a ≤ h a) :
    (l.map g).foldr max 0 ≤ (l.map h).foldr max 0 :=
  (foldr_max_le_iff l g _).mpr fun a ha ↦ (hgh a ha).trans (le_foldr_max_of_mem ha)

/-- A formula is well-formed (`IsWellFormed f`) when all edge weights are non-zero, all internal
gates have non-empty child lists, no `constOne` leaf appears as a child of a `prod` gate, and any
`+`-gate whose children are all `constOne` can only be the root of `f`. -/
@[expose] def IsWellFormed [Zero F] : AlgFormula F ι → Prop
  | .constOne | .var _ => True
  | .sum cs => cs ≠ [] ∧ ∀ cg ∈ cs, cg.1 ≠ 0 ∧ IsNonConstSubformula cg.2
  | .prod cs =>
    cs ≠ [] ∧ ∀ cg ∈ cs, cg.1 ≠ 0 ∧ cg.2 ≠ .constOne ∧ IsNonConstSubformula cg.2

/-- Every non-constant subformula is well-formed. -/
theorem isWellFormed_of_isNonConstSubformula [Zero F] {g : AlgFormula F ι}
    (hg : IsNonConstSubformula g) : IsWellFormed g := by
  cases g with
  | constOne | var _ => trivial
  | sum cs =>
    obtain ⟨h1, _, h3⟩ := (isNonConstSubformula_sum_iff cs).mp hg
    exact ⟨h1, h3⟩
  | prod cs =>
    exact (isNonConstSubformula_prod_iff cs).mp hg

/-- Well-formedness is inherited by direct children of a formula. -/
theorem IsWellFormed.child [Zero F] {f : AlgFormula F ι} (hf : IsWellFormed f)
    {cg : F × AlgFormula F ι} (hmem : cg ∈ f.children) : IsWellFormed cg.2 := by
  cases f with
  | constOne | var _ => cases hmem
  | sum cs => exact isWellFormed_of_isNonConstSubformula (hf.2 cg hmem).2
  | prod cs => exact isWellFormed_of_isNonConstSubformula (hf.2 cg hmem).2.2

/-- Well-formedness is inherited by arbitrary subformulas. -/
theorem IsWellFormed.subformula [Zero F] {g f : AlgFormula F ι} (hf : IsWellFormed f)
    (hsub : Subformula g f) : IsWellFormed g := by
  induction hsub with
  | refl => exact hf
  | child_sum hmem _ ih => exact ih (hf.child hmem)
  | child_prod hmem _ ih => exact ih (hf.child hmem)

/-- Every internal gate of a well-formed formula has a non-empty child list. -/
theorem IsWellFormed.nonempty_children [Zero F] {f : AlgFormula F ι} (hf : IsWellFormed f)
    (hleaf : f.isLeaf = false) : f.children ≠ [] := by
  cases f with
  | constOne | var _ => simp at hleaf
  | sum cs => exact hf.1
  | prod cs => exact hf.1

/-- Every incoming edge weight of a well-formed formula is non-zero. -/
theorem IsWellFormed.nonzero_weight [Zero F] {f : AlgFormula F ι} (hf : IsWellFormed f)
    {cg : F × AlgFormula F ι} (hmem : cg ∈ f.children) : cg.1 ≠ 0 := by
  cases f with
  | constOne | var _ => cases hmem
  | sum cs => exact (hf.2 cg hmem).1
  | prod cs => exact (hf.2 cg hmem).1

/-- Every well-formed formula has size at least `1`. -/
theorem IsWellFormed.one_le_size [Zero F] {f : AlgFormula F ι} (hf : IsWellFormed f) :
    1 ≤ f.size := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    obtain ⟨cg, tl, hrest⟩ := List.exists_cons_of_ne_nil hf.1
    have hmem : cg ∈ cs := hrest ▸ List.mem_cons_self
    have h1 : 1 ≤ cg.2.size := ih cg hmem (hf.child hmem)
    rw [size_sum, hrest]
    simp only [List.map_cons, List.sum_cons]
    omega
  | prod cs ih =>
    obtain ⟨cg, tl, hrest⟩ := List.exists_cons_of_ne_nil hf.1
    have hmem : cg ∈ cs := hrest ▸ List.mem_cons_self
    have h1 : 1 ≤ cg.2.size := ih cg hmem (hf.child hmem)
    rw [size_prod, hrest]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Any non-`constOne` non-constant subformula has syntactic degree at least `1`. -/
theorem one_le_syntacticDegree_of_nonConst [Zero F] {g : AlgFormula F ι}
    (hg : IsNonConstSubformula g) (hne : g ≠ .constOne) : 1 ≤ g.syntacticDegree := by
  induction g using AlgFormula.ind with
  | constOne => exact (hne rfl).elim
  | var _ => simp
  | sum cs ih =>
    have hsum := (isNonConstSubformula_sum_iff cs).mp hg
    obtain ⟨⟨c, h⟩, hmem, hne_h⟩ := hsum.2.1
    have h1 : 1 ≤ h.syntacticDegree := ih (c, h) hmem (hsum.2.2 (c, h) hmem).2 hne_h
    exact h1.trans (syntacticDegree_le_of_subformula (.child_sum hmem (.refl h)))
  | prod cs ih =>
    have hprod := (isNonConstSubformula_prod_iff cs).mp hg
    obtain ⟨⟨c, h⟩, tl, hcs⟩ := List.exists_cons_of_ne_nil hprod.1
    have hmem : (c, h) ∈ cs := hcs ▸ List.mem_cons_self
    have h1 : 1 ≤ h.syntacticDegree :=
      ih (c, h) hmem (hprod.2 (c, h) hmem).2.2 (hprod.2 (c, h) hmem).2.1
    exact h1.trans (syntacticDegree_le_of_subformula (.child_prod hmem (.refl h)))

/-- Every gate in `f` has fan-in at most `k`. -/
@[expose] def HasFanInLe (k : ℕ) (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ g.children.length ≤ k

@[simp] theorem hasFanInLe_constOne (k : ℕ) :
    (.constOne : AlgFormula F ι).HasFanInLe k := by simp [HasFanInLe]

@[simp] theorem hasFanInLe_var (k : ℕ) (x : ι) :
    (.var x : AlgFormula F ι).HasFanInLe k := by simp [HasFanInLe]

/-- Characterization of `HasFanInLe` on a `sum` gate. -/
theorem hasFanInLe_sum_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).HasFanInLe k ↔
      cs.length ≤ k ∧ ∀ cg ∈ cs, cg.2.HasFanInLe k := by
  rw [HasFanInLe, forallGates_sum_iff]
  rfl

/-- Characterization of `HasFanInLe` on a `prod` gate. -/
theorem hasFanInLe_prod_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).HasFanInLe k ↔
      cs.length ≤ k ∧ ∀ cg ∈ cs, cg.2.HasFanInLe k := by
  rw [HasFanInLe, forallGates_prod_iff]
  rfl

/-- Semantic characterization of `HasFanInLe k` across all subformulas. -/
theorem hasFanInLe_iff {k : ℕ} {f : AlgFormula F ι} :
    f.HasFanInLe k ↔ ∀ g, Subformula g f → g.children.length ≤ k :=
  forallGates_iff_forall_subformula _ f

/-- `HasFanInLe` is inherited by arbitrary subformulas. -/
theorem HasFanInLe.subformula {k : ℕ} {g f : AlgFormula F ι} (hf : f.HasFanInLe k)
    (hsub : Subformula g f) : g.HasFanInLe k :=
  hasFanInLe_iff.mpr fun g' hg' ↦ hasFanInLe_iff.mp hf g' (hg'.trans hsub)

/-- Every `prod` gate in `f` has fan-in at least `k`. -/
@[expose] def HasMinProdFanIn (k : ℕ) (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ match g with | .prod cs => k ≤ cs.length | _ => True

@[simp] theorem hasMinProdFanIn_constOne (k : ℕ) :
    (.constOne : AlgFormula F ι).HasMinProdFanIn k := by simp [HasMinProdFanIn]

@[simp] theorem hasMinProdFanIn_var (k : ℕ) (x : ι) :
    (.var x : AlgFormula F ι).HasMinProdFanIn k := by simp [HasMinProdFanIn]

/-- Characterization of `HasMinProdFanIn` on a `sum` gate. -/
theorem hasMinProdFanIn_sum_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).HasMinProdFanIn k ↔ ∀ cg ∈ cs, cg.2.HasMinProdFanIn k := by
  rw [HasMinProdFanIn, forallGates_sum_iff]
  exact and_iff_right trivial

/-- Characterization of `HasMinProdFanIn` on a `prod` gate. -/
theorem hasMinProdFanIn_prod_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).HasMinProdFanIn k ↔
      k ≤ cs.length ∧ ∀ cg ∈ cs, cg.2.HasMinProdFanIn k := by
  rw [HasMinProdFanIn, forallGates_prod_iff]
  rfl

/-- Semantic characterization of `HasMinProdFanIn k` across all subformulas. -/
theorem hasMinProdFanIn_iff {k : ℕ} {f : AlgFormula F ι} :
    f.HasMinProdFanIn k ↔
      ∀ g, Subformula g f → match g with | .prod cs => k ≤ cs.length | _ => True :=
  forallGates_iff_forall_subformula _ f

/-- `HasMinProdFanIn` is inherited by arbitrary subformulas. -/
theorem HasMinProdFanIn.subformula {k : ℕ} {g f : AlgFormula F ι} (hf : f.HasMinProdFanIn k)
    (hsub : Subformula g f) : g.HasMinProdFanIn k :=
  hasMinProdFanIn_iff.mpr fun g' hg' ↦ hasMinProdFanIn_iff.mp hf g' (hg'.trans hsub)

/-- Every `prod` gate in `f` has fan-in exactly `k`. -/
@[expose] def HasExactProdFanIn (k : ℕ) (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ match g with | .prod cs => cs.length = k | _ => True

@[simp] theorem hasExactProdFanIn_constOne (k : ℕ) :
    (.constOne : AlgFormula F ι).HasExactProdFanIn k := by simp [HasExactProdFanIn]

@[simp] theorem hasExactProdFanIn_var (k : ℕ) (x : ι) :
    (.var x : AlgFormula F ι).HasExactProdFanIn k := by simp [HasExactProdFanIn]

/-- Characterization of `HasExactProdFanIn` on a `sum` gate. -/
theorem hasExactProdFanIn_sum_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).HasExactProdFanIn k ↔ ∀ cg ∈ cs, cg.2.HasExactProdFanIn k := by
  rw [HasExactProdFanIn, forallGates_sum_iff]
  exact and_iff_right trivial

/-- Characterization of `HasExactProdFanIn` on a `prod` gate. -/
theorem hasExactProdFanIn_prod_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).HasExactProdFanIn k ↔
      cs.length = k ∧ ∀ cg ∈ cs, cg.2.HasExactProdFanIn k := by
  rw [HasExactProdFanIn, forallGates_prod_iff]
  rfl

/-- A formula is skew if every `prod` gate has at most one non-leaf child. -/
@[expose] def IsSkew (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ match g with
    | .prod cs => (cs.filter fun cg ↦ !cg.2.isLeaf).length ≤ 1
    | _ => True

@[simp] theorem isSkew_constOne : (.constOne : AlgFormula F ι).IsSkew := by simp [IsSkew]

@[simp] theorem isSkew_var (x : ι) : (.var x : AlgFormula F ι).IsSkew := by simp [IsSkew]

/-- Characterization of `IsSkew` on a `sum` gate. -/
theorem isSkew_sum_iff (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).IsSkew ↔ ∀ cg ∈ cs, cg.2.IsSkew := by
  rw [IsSkew, forallGates_sum_iff]
  exact and_iff_right trivial

/-- Characterization of `IsSkew` on a `prod` gate. -/
theorem isSkew_prod_iff (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).IsSkew ↔
      (cs.filter fun cg ↦ !cg.2.isLeaf).length ≤ 1 ∧ ∀ cg ∈ cs, cg.2.IsSkew := by
  rw [IsSkew, forallGates_prod_iff]
  rfl

/-- `IsSkew` is inherited by arbitrary subformulas. -/
theorem IsSkew.subformula {g f : AlgFormula F ι} (hf : f.IsSkew) (hsub : Subformula g f) :
    g.IsSkew := by
  rw [IsSkew, forallGates_iff_forall_subformula] at hf ⊢
  exact fun g' hg' ↦ hf g' (hg'.trans hsub)

/-- A formula is syntactically homogeneous if all children of every `+`-gate have the same
syntactic degree. -/
@[expose] def IsSyntacticallyHomogeneous (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ match g with
    | .sum cs => ∀ cg ∈ cs, cg.2.syntacticDegree = g.syntacticDegree
    | _ => True

@[simp] theorem isSyntacticallyHomogeneous_constOne :
    (.constOne : AlgFormula F ι).IsSyntacticallyHomogeneous := by
  simp [IsSyntacticallyHomogeneous]

@[simp] theorem isSyntacticallyHomogeneous_var (x : ι) :
    (.var x : AlgFormula F ι).IsSyntacticallyHomogeneous := by
  simp [IsSyntacticallyHomogeneous]

/-- Characterization of `IsSyntacticallyHomogeneous` on a `sum` gate. -/
theorem isSyntacticallyHomogeneous_sum_iff (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).IsSyntacticallyHomogeneous ↔
      (∀ cg ∈ cs, cg.2.syntacticDegree = (AlgFormula.sum cs).syntacticDegree) ∧
        ∀ cg ∈ cs, cg.2.IsSyntacticallyHomogeneous := by
  rw [IsSyntacticallyHomogeneous, forallGates_sum_iff]
  rfl

/-- Characterization of `IsSyntacticallyHomogeneous` on a `prod` gate. -/
theorem isSyntacticallyHomogeneous_prod_iff (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).IsSyntacticallyHomogeneous ↔
      ∀ cg ∈ cs, cg.2.IsSyntacticallyHomogeneous := by
  rw [IsSyntacticallyHomogeneous, forallGates_prod_iff]
  exact and_iff_right trivial

/-- `IsSyntacticallyHomogeneous` is inherited by arbitrary subformulas. -/
theorem IsSyntacticallyHomogeneous.subformula {g f : AlgFormula F ι}
    (hf : f.IsSyntacticallyHomogeneous) (hsub : Subformula g f) :
    g.IsSyntacticallyHomogeneous := by
  rw [IsSyntacticallyHomogeneous, forallGates_iff_forall_subformula] at hf ⊢
  exact fun g' hg' ↦ hf g' (hg'.trans hsub)

/-- Product-depth is bounded by depth. -/
theorem prodDepth_le_depth (f : AlgFormula F ι) : f.prodDepth ≤ f.depth := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    simp only [prodDepth_sum, depth_sum]
    exact (foldr_max_mono cs _ _ fun cg hcg ↦ ih cg hcg).trans (Nat.le_add_left _ 1)
  | prod cs ih =>
    simp only [prodDepth_prod, depth_prod]
    exact Nat.add_le_add_left (foldr_max_mono cs _ _ fun cg hcg ↦ ih cg hcg) 1

/-- Sum-depth is bounded by depth. -/
theorem sumDepth_le_depth (f : AlgFormula F ι) : f.sumDepth ≤ f.depth := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    simp only [sumDepth_sum, depth_sum]
    exact Nat.add_le_add_left (foldr_max_mono cs _ _ fun cg hcg ↦ ih cg hcg) 1
  | prod cs ih =>
    simp only [sumDepth_prod, depth_prod]
    exact (foldr_max_mono cs _ _ fun cg hcg ↦ ih cg hcg).trans (Nat.le_add_left _ 1)

/-- Depth is bounded by the sum of product-depth and sum-depth. -/
theorem depth_le_prodDepth_add_sumDepth (f : AlgFormula F ι) :
    f.depth ≤ f.prodDepth + f.sumDepth := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    simp only [depth_sum, prodDepth_sum, sumDepth_sum]
    have hfold : (cs.map fun cg ↦ cg.2.depth).foldr max 0 ≤
        (cs.map fun cg ↦ cg.2.prodDepth).foldr max 0 +
          (cs.map fun cg ↦ cg.2.sumDepth).foldr max 0 := by
      refine (foldr_max_le_iff cs _ _).mpr fun cg hcg ↦ ?_
      exact (ih cg hcg).trans (Nat.add_le_add
        (le_foldr_max_of_mem (g := fun cg : F × AlgFormula F ι ↦ cg.2.prodDepth) hcg)
        (le_foldr_max_of_mem (g := fun cg : F × AlgFormula F ι ↦ cg.2.sumDepth) hcg))
    omega
  | prod cs ih =>
    simp only [depth_prod, prodDepth_prod, sumDepth_prod]
    have hfold : (cs.map fun cg ↦ cg.2.depth).foldr max 0 ≤
        (cs.map fun cg ↦ cg.2.prodDepth).foldr max 0 +
          (cs.map fun cg ↦ cg.2.sumDepth).foldr max 0 := by
      refine (foldr_max_le_iff cs _ _).mpr fun cg hcg ↦ ?_
      exact (ih cg hcg).trans (Nat.add_le_add
        (le_foldr_max_of_mem (g := fun cg : F × AlgFormula F ι ↦ cg.2.prodDepth) hcg)
        (le_foldr_max_of_mem (g := fun cg : F × AlgFormula F ι ↦ cg.2.sumDepth) hcg))
    omega

end StructuralPredicates

/-! ### Evaluation Semantics in Algebras, Free Algebras, and Multivariate Polynomials -/

section Evaluation

variable {F ι κ : Type*}

/-- Evaluate an algebraic formula in an arbitrary semiring `A` equipped with an `F`-scalar action
using variable assignment `v : ι → A`. -/
def evalIn (A : Type*) [Semiring A] [SMul F A] (v : ι → A) : AlgFormula F ι → A
  | .constOne => 1
  | .var x => v x
  | .sum cs => (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.1 • evalIn A v cg.val.2).sum
  | .prod cs => (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.property
      cg.val.1 • evalIn A v cg.val.2).prod
termination_by f => sizeOf f

private theorem evalIn_eq_match (A : Type*) [Semiring A] [SMul F A] (v : ι → A)
    (f : AlgFormula F ι) :
    f.evalIn A v = match f with
      | .constOne => 1
      | .var x => v x
      | .sum cs => (cs.map fun cg ↦ cg.1 • evalIn A v cg.2).sum
      | .prod cs => (cs.map fun cg ↦ cg.1 • evalIn A v cg.2).prod := by
  cases f with
  | constOne => rw [evalIn]
  | var x => rw [evalIn]
  | sum cs =>
    rw [evalIn]
    exact congrArg List.sum (attach_map_val cs fun cg ↦ cg.1 • cg.2.evalIn A v)
  | prod cs =>
    rw [evalIn]
    exact congrArg List.prod (attach_map_val cs fun cg ↦ cg.1 • cg.2.evalIn A v)

@[simp, grind =] theorem evalIn_constOne (A : Type*) [Semiring A] [SMul F A] (v : ι → A) :
    (.constOne : AlgFormula F ι).evalIn A v = 1 := by rw [evalIn_eq_match]

@[simp, grind =] theorem evalIn_var (A : Type*) [Semiring A] [SMul F A] (v : ι → A) (x : ι) :
    (.var x : AlgFormula F ι).evalIn A v = v x := by rw [evalIn_eq_match]

@[simp, grind =] theorem evalIn_sum (A : Type*) [Semiring A] [SMul F A] (v : ι → A)
    (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).evalIn A v = (cs.map fun cg ↦ cg.1 • cg.2.evalIn A v).sum := by
  rw [evalIn_eq_match]

@[simp, grind =] theorem evalIn_prod (A : Type*) [Semiring A] [SMul F A] (v : ι → A)
    (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).evalIn A v = (cs.map fun cg ↦ cg.1 • cg.2.evalIn A v).prod := by
  rw [evalIn_eq_match]

/-- Any `F`-algebra homomorphism commutes with `AlgFormula.evalIn`. -/
theorem map_evalIn [CommSemiring F] {A B : Type*} [Semiring A] [Semiring B]
    [Algebra F A] [Algebra F B] (φ : A →ₐ[F] B) (v : ι → A) (f : AlgFormula F ι) :
    φ (f.evalIn A v) = f.evalIn B (φ ∘ v) := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    simp only [evalIn_sum, map_list_sum, List.map_map, Function.comp_def, map_smul]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ by rw [ih cg hcg]; rfl
  | prod cs ih =>
    simp only [evalIn_prod, map_list_prod, List.map_map, Function.comp_def, map_smul]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ by rw [ih cg hcg]; rfl

/-- Non-commutative evaluation of an algebraic formula in `FreeAlgebra F ι`. -/
@[expose] noncomputable def evalNC [CommSemiring F] (f : AlgFormula F ι) : FreeAlgebra F ι :=
  f.evalIn (FreeAlgebra F ι) (FreeAlgebra.ι F)

/-- `evalNC` agrees with `evalIn` at the canonical generators `FreeAlgebra.ι F`. -/
theorem evalNC_eq_evalIn [CommSemiring F] (f : AlgFormula F ι) :
    f.evalNC = f.evalIn (FreeAlgebra F ι) (FreeAlgebra.ι F) := rfl

@[simp, grind =] theorem evalNC_constOne [CommSemiring F] :
    (.constOne : AlgFormula F ι).evalNC = 1 := by rw [evalNC, evalIn_constOne]

@[simp, grind =] theorem evalNC_var [CommSemiring F] (x : ι) :
    (.var x : AlgFormula F ι).evalNC = FreeAlgebra.ι F x := by rw [evalNC, evalIn_var]

@[simp, grind =] theorem evalNC_sum [CommSemiring F] (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).evalNC = (cs.map fun cg ↦ cg.1 • cg.2.evalNC).sum := by
  rw [evalNC, evalIn_sum]; rfl

@[simp, grind =] theorem evalNC_prod [CommSemiring F] (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).evalNC = (cs.map fun cg ↦ cg.1 • cg.2.evalNC).prod := by
  rw [evalNC, evalIn_prod]; rfl

/-- Commutative evaluation of an algebraic formula in `MvPolynomial ι F`. -/
@[expose] noncomputable def evalComm [CommSemiring F] (f : AlgFormula F ι) : MvPolynomial ι F :=
  f.evalIn (MvPolynomial ι F) MvPolynomial.X

@[simp, grind =] theorem evalComm_constOne [CommSemiring F] :
    (.constOne : AlgFormula F ι).evalComm = 1 := by rw [evalComm, evalIn_constOne]

@[simp, grind =] theorem evalComm_var [CommSemiring F] (x : ι) :
    (.var x : AlgFormula F ι).evalComm = MvPolynomial.X x := by rw [evalComm, evalIn_var]

@[simp, grind =] theorem evalComm_sum [CommSemiring F] (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).evalComm = (cs.map fun cg ↦ cg.1 • cg.2.evalComm).sum := by
  rw [evalComm, evalIn_sum]; rfl

@[simp, grind =] theorem evalComm_prod [CommSemiring F] (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).evalComm = (cs.map fun cg ↦ cg.1 • cg.2.evalComm).prod := by
  rw [evalComm, evalIn_prod]; rfl

/-- Abelianization `FreeAlgebra.lift F MvPolynomial.X` maps `f.evalNC` to `f.evalComm`. -/
@[simp, grind =]
theorem abelianize_evalNC [CommSemiring F] (f : AlgFormula F ι) :
    FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F) f.evalNC = f.evalComm := by
  rw [evalNC, map_evalIn]
  simp [evalComm]

/-- Variable renaming commutes with non-commutative evaluation via `FreeAlgebra.lift`. -/
@[simp, grind =]
theorem evalNC_mapVars [CommSemiring F] (φ : ι → κ) (f : AlgFormula F ι) :
    (f.mapVars φ).evalNC = FreeAlgebra.lift F (FreeAlgebra.ι F ∘ φ) f.evalNC := by
  symm
  rw [evalNC, map_evalIn]
  induction f using AlgFormula.ind with
  | constOne => simp [evalNC]
  | var x => simp [evalNC]
  | sum cs ih =>
    simp only [mapVars_sum, evalNC_sum, List.map_map, Function.comp_def, evalIn_sum]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ congrArg (cg.1 • ·) (ih cg hcg)
  | prod cs ih =>
    simp only [mapVars_prod, evalNC_prod, List.map_map, Function.comp_def, evalIn_prod]
    congr 1
    exact List.map_congr_left fun cg hcg ↦ congrArg (cg.1 • ·) (ih cg hcg)

/-- Variable renaming commutes with commutative evaluation via `MvPolynomial.rename`. -/
@[simp, grind =]
theorem evalComm_mapVars [CommSemiring F] (φ : ι → κ) (f : AlgFormula F ι) :
    (f.mapVars φ).evalComm = MvPolynomial.rename φ f.evalComm := by
  rw [← abelianize_evalNC, ← abelianize_evalNC, evalNC_mapVars]
  have hcomp : (FreeAlgebra.lift F (MvPolynomial.X : κ → MvPolynomial κ F)).comp
      (FreeAlgebra.lift F (FreeAlgebra.ι F ∘ φ)) =
      (MvPolynomial.rename φ : MvPolynomial ι F →ₐ[F] MvPolynomial κ F).comp
        (FreeAlgebra.lift F MvPolynomial.X) := by
    ext x
    simp
  exact AlgHom.congr_fun hcomp f.evalNC

/-- Commutative evaluation has total degree bounded by syntactic degree. -/
theorem totalDegree_evalComm_le_syntacticDegree [CommSemiring F] (f : AlgFormula F ι) :
    f.evalComm.totalDegree ≤ f.syntacticDegree := by
  induction f using AlgFormula.ind with
  | constOne => simp
  | var x =>
    rw [evalComm_var, syntacticDegree_var]
    exact (MvPolynomial.isHomogeneous_X F x).totalDegree_le
  | sum cs ih =>
    rw [evalComm_sum, syntacticDegree_sum]
    induction cs with
    | nil => simp
    | cons hd tl ihtl =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
        exact (ih hd List.mem_cons_self).trans (le_max_left _ _)
      · exact (ihtl fun cg hcg ↦ ih cg (List.mem_cons_of_mem hd hcg)).trans (le_max_right _ _)
  | prod cs ih =>
    rw [evalComm_prod, syntacticDegree_prod]
    induction cs with
    | nil => simp
    | cons hd tl ihtl =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
      · exact (MvPolynomial.totalDegree_smul_le _ _).trans (ih hd List.mem_cons_self)
      · exact ihtl fun cg hcg ↦ ih cg (List.mem_cons_of_mem hd hcg)

/-- Every word occurring with non-zero coefficient in `f.evalNC` has length at most
`f.syntacticDegree`. -/
theorem evalNC_degreeLe [CommSemiring F] (f : AlgFormula F ι) :
    ∀ w : FreeMonoid ι, FreeAlgebra.coeff w f.evalNC ≠ 0 → w.toList.length ≤ f.syntacticDegree := by
  induction f using AlgFormula.ind with
  | constOne =>
    intro w hw
    rw [evalNC_constOne, FreeAlgebra.coeff_one] at hw
    by_cases h : w = 1
    · subst h; simp
    · exact False.elim (hw (Finsupp.single_eq_of_ne h))
  | var x =>
    intro w hw
    rw [evalNC_var, FreeAlgebra.coeff_ι] at hw
    by_cases h : w = FreeMonoid.of x
    · subst h; simp
    · exact False.elim (hw (Finsupp.single_eq_of_ne h))
  | sum cs ih =>
    intro w hw
    rw [evalNC_sum, map_list_sum, List.map_map] at hw
    have hex : ∃ p ∈ cs.map fun cg ↦ FreeAlgebra.coeff w (cg.1 • cg.2.evalNC), p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (List.sum_eq_zero hall)
    obtain ⟨_, hmem, hne⟩ := hex
    obtain ⟨cg, hcg, rfl⟩ := List.mem_map.mp hmem
    rw [map_smul, smul_eq_mul] at hne
    have hcoeff : FreeAlgebra.coeff w cg.2.evalNC ≠ 0 := right_ne_zero_of_mul hne
    exact (ih cg hcg w hcoeff).trans (syntacticDegree_le_sum_of_mem hcg)
  | prod cs ih =>
    rw [evalNC_prod, syntacticDegree_prod]
    induction cs with
    | nil =>
      intro w hw
      simp only [List.map_nil, List.prod_nil, FreeAlgebra.coeff_one] at hw
      by_cases h : w = 1
      · subst h; simp
      · exact False.elim (hw (Finsupp.single_eq_of_ne h))
    | cons hd tl ihtl =>
      intro w hw
      simp only [List.map_cons, List.prod_cons, List.sum_cons] at hw ⊢
      rw [FreeAlgebra.coeff_mul] at hw
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have h1 : FreeAlgebra.coeff (FreeMonoid.ofList (w.toList.take i)) (hd.1 • hd.2.evalNC) ≠ 0 :=
        left_ne_zero_of_mul hne
      rw [map_smul, smul_eq_mul] at h1
      have hhd := ih hd List.mem_cons_self _ (right_ne_zero_of_mul h1)
      have htl := ihtl (fun cg hcg ↦ ih cg (List.mem_cons_of_mem hd hcg)) _
        (right_ne_zero_of_mul hne)
      simp only [List.length_take, List.length_drop] at hhd htl
      simp only [Finset.mem_range] at hi
      omega

/-- Every syntactically homogeneous formula evaluates in `MvPolynomial ι F` to a homogeneous
polynomial of degree `f.syntacticDegree`. -/
theorem IsSyntacticallyHomogeneous.evalComm_isHomogeneous [CommSemiring F]
    {f : AlgFormula F ι} (hf : f.IsSyntacticallyHomogeneous) :
    f.evalComm.IsHomogeneous f.syntacticDegree := by
  induction f using AlgFormula.ind with
  | constOne =>
    rw [evalComm_constOne, syntacticDegree_constOne]
    exact MvPolynomial.isHomogeneous_one ι F
  | var x =>
    rw [evalComm_var, syntacticDegree_var]
    exact MvPolynomial.isHomogeneous_X F x
  | sum cs ih =>
    rw [evalComm_sum, ← MvPolynomial.mem_homogeneousSubmodule]
    refine list_sum_mem fun p hp ↦ ?_
    obtain ⟨cg, hcg, rfl⟩ := List.mem_map.mp hp
    have hgate := (isSyntacticallyHomogeneous_sum_iff cs).mp hf
    rw [MvPolynomial.mem_homogeneousSubmodule, ← hgate.1 cg hcg]
    exact (MvPolynomial.homogeneousSubmodule ι F _).smul_mem cg.1 (ih cg hcg (hgate.2 cg hcg))
  | prod cs ih =>
    rw [evalComm_prod, syntacticDegree_prod]
    have hgate := (isSyntacticallyHomogeneous_prod_iff cs).mp hf
    clear hf
    induction cs with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact MvPolynomial.isHomogeneous_one ι F
    | cons hd tl ihtl =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hhd : (hd.1 • hd.2.evalComm).IsHomogeneous hd.2.syntacticDegree :=
        (MvPolynomial.homogeneousSubmodule ι F _).smul_mem hd.1
          (ih hd List.mem_cons_self (hgate hd List.mem_cons_self))
      have htl := ihtl (fun cg hcg ↦ ih cg (List.mem_cons_of_mem hd hcg))
        (fun cg hcg ↦ hgate cg (List.mem_cons_of_mem hd hcg))
      exact hhd.mul htl

/-- Every syntactically homogeneous formula evaluates in `FreeAlgebra F ι` to a homogeneous
non-commutative polynomial of degree `f.syntacticDegree`. -/
theorem IsSyntacticallyHomogeneous.evalNC_isHomogeneous [CommSemiring F]
    {f : AlgFormula F ι} (hf : f.IsSyntacticallyHomogeneous) :
    f.evalNC.IsHomogeneous f.syntacticDegree := by
  induction f using AlgFormula.ind with
  | constOne =>
    rw [evalNC_constOne, syntacticDegree_constOne]
    exact FreeAlgebra.isHomogeneous_one
  | var x =>
    rw [evalNC_var, syntacticDegree_var]
    exact FreeAlgebra.isHomogeneous_ι x
  | sum cs ih =>
    rw [evalNC_sum]
    have hgate := (isSyntacticallyHomogeneous_sum_iff cs).mp hf
    have hmem : ∀ cg ∈ cs, (cg.1 • cg.2.evalNC).IsHomogeneous
        (AlgFormula.sum cs).syntacticDegree := by
      intro cg hcg
      rw [← hgate.1 cg hcg]
      exact (ih cg hcg (hgate.2 cg hcg)).smul cg.1
    suffices h : ∀ (d : ℕ) (l : List (F × AlgFormula F ι)),
        (∀ cg ∈ l, (cg.1 • cg.2.evalNC).IsHomogeneous d) →
        (l.map fun cg : F × AlgFormula F ι ↦ cg.1 • cg.2.evalNC).sum.IsHomogeneous d from
      h (AlgFormula.sum cs).syntacticDegree cs hmem
    intro d l hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact FreeAlgebra.IsHomogeneous.zero
    | cons hd tl ihtl =>
      simp only [List.map_cons, List.sum_cons]
      exact (hl hd List.mem_cons_self).add
        (ihtl fun cg hcg ↦ hl cg (List.mem_cons_of_mem hd hcg))
  | prod cs ih =>
    rw [evalNC_prod, syntacticDegree_prod]
    have hgate := (isSyntacticallyHomogeneous_prod_iff cs).mp hf
    clear hf
    induction cs with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact FreeAlgebra.isHomogeneous_one
    | cons hd tl ihtl =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hhd := (ih hd List.mem_cons_self (hgate hd List.mem_cons_self)).smul hd.1
      have htl := ihtl (fun cg hcg ↦ ih cg (List.mem_cons_of_mem hd hcg))
        (fun cg hcg ↦ hgate cg (List.mem_cons_of_mem hd hcg))
      exact hhd.mul htl

/-- Over a commutative domain `F`, the free algebra `FreeAlgebra F ι` has no zero divisors. -/
theorem freeAlgebra_mul_ne_zero [CommSemiring F] [NoZeroDivisors F]
    {a b : FreeAlgebra F ι} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  classical
  let fa : FreeMonoid ι →₀ F := (FreeAlgebra.basisFreeMonoid F ι).repr a
  let fb : FreeMonoid ι →₀ F := (FreeAlgebra.basisFreeMonoid F ι).repr b
  have hfa : ∀ w, fa w = FreeAlgebra.coeff w a := fun w ↦ by
    rw [FreeAlgebra.coeff_def]; rfl
  have hfb : ∀ w, fb w = FreeAlgebra.coeff w b := fun w ↦ by
    rw [FreeAlgebra.coeff_def]; rfl
  have hsup_a : fa.support.Nonempty := by
    obtain ⟨u, hu⟩ := FreeAlgebra.exists_coeff_ne_zero ha
    exact ⟨u, Finsupp.mem_support_iff.mpr (by rwa [hfa])⟩
  have hsup_b : fb.support.Nonempty := by
    obtain ⟨v, hv⟩ := FreeAlgebra.exists_coeff_ne_zero hb
    exact ⟨v, Finsupp.mem_support_iff.mpr (by rwa [hfb])⟩
  obtain ⟨u, hu_mem, hu_max⟩ :=
    Finset.exists_max_image fa.support (fun w : FreeMonoid ι ↦ w.toList.length) hsup_a
  obtain ⟨v, hv_mem, hv_max⟩ :=
    Finset.exists_max_image fb.support (fun w : FreeMonoid ι ↦ w.toList.length) hsup_b
  have hu : FreeAlgebra.coeff u a ≠ 0 := by rw [← hfa]; exact Finsupp.mem_support_iff.mp hu_mem
  have hv : FreeAlgebra.coeff v b ≠ 0 := by rw [← hfb]; exact Finsupp.mem_support_iff.mp hv_mem
  intro hab
  have hcoeff := congrArg (FreeAlgebra.coeff (u * v)) hab
  rw [map_zero, FreeAlgebra.coeff_mul] at hcoeff
  have hsum : ∑ i ∈ Finset.range ((u * v).toList.length + 1),
      FreeAlgebra.coeff (FreeMonoid.ofList ((u * v).toList.take i)) a *
        FreeAlgebra.coeff (FreeMonoid.ofList ((u * v).toList.drop i)) b =
      FreeAlgebra.coeff u a * FreeAlgebra.coeff v b := by
    rw [Finset.sum_eq_single u.toList.length]
    · simp
    · intro i hi hne
      have hlen : (u * v).toList.length = u.toList.length + v.toList.length := by
        rw [FreeMonoid.toList_mul, List.length_append]
      rw [Finset.mem_range, hlen] at hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hb0 : FreeAlgebra.coeff (FreeMonoid.ofList ((u * v).toList.drop i)) b = 0 := by
          by_contra hnz
          have hmem : FreeMonoid.ofList ((u * v).toList.drop i) ∈ fb.support :=
            Finsupp.mem_support_iff.mpr (by rwa [hfb])
          have hle := hv_max _ hmem
          simp only [List.length_drop, hlen] at hle
          omega
        rw [hb0, mul_zero]
      · have ha0 : FreeAlgebra.coeff (FreeMonoid.ofList ((u * v).toList.take i)) a = 0 := by
          by_contra hnz
          have hmem : FreeMonoid.ofList ((u * v).toList.take i) ∈ fa.support :=
            Finsupp.mem_support_iff.mpr (by rwa [hfa])
          have hle := hu_max _ hmem
          simp only [List.length_take, hlen] at hle
          omega
        rw [ha0, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range, FreeMonoid.toList_mul, List.length_append]
      omega
  rw [hsum] at hcoeff
  exact mul_ne_zero hu hv hcoeff

end Evaluation

section Witnesses

private def sampleSkewFormula : AlgFormula ℚ (Fin 3) :=
  .prod [(1, .sum [(1, .var 0), (1, .var 1)]), (1, .var 2)]

example : sampleSkewFormula.IsWellFormed := by
  refine ⟨by decide, fun cg hcg ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
  rcases hcg with rfl | rfl
  · refine ⟨by norm_num, by simp, ?_⟩
    rw [isNonConstSubformula_sum_iff]
    refine ⟨by decide, ⟨(1, .var 0), by simp, by simp⟩, fun cg' hcg' ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg'
    rcases hcg' with rfl | rfl <;> exact ⟨by norm_num, by simp⟩
  · exact ⟨by norm_num, by simp, by simp⟩

example : sampleSkewFormula.IsSkew := by
  simp [sampleSkewFormula, IsSkew, forallGates_prod_iff, forallGates_sum_iff]

example : sampleSkewFormula.evalComm =
    (MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.X 2 := by
  simp [sampleSkewFormula]

end Witnesses

end AlgFormula

end PaperLib
