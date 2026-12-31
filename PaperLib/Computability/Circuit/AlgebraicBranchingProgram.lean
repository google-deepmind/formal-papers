/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Layered Algebraic Branching Programs and Dynamic Programming Evaluation

This module develops the foundational theory of homogeneous layered algebraic branching programs
(ABPs) of degree `d` over a commutative semiring `R` in variables indexed by `X`, evaluated in
arbitrary (not necessarily commutative) associative unital `R`-algebras `A` and universally in
`FreeAlgebra R X`:

- Layered carrier `Computability.AlgebraicBranchingProgram R X d` with finite vertex layers
  `Vertex : Fin (d + 1) → Type w`, unique source at layer `0`, unique sink at layer `Fin.last d`,
  and finitely supported homogeneous linear form edge labels `X →₀ R`.
- Total vertex set `TotalVertex`, `source`, `sink`, `size` identities and bounds (`size_eq_sum`,
  `size_pos`, `two_le_size`), support edges `HasEdge`, support walks `DAGWalk`, layer-length
  identity `level_add_length_of_dagWalk`, and strict acyclicity `eq_nil_of_dagWalk_self`.
- Homogeneous linear form evaluation `evalLinearForm` (`ofCoeff`, `map_evalLinearForm`), layered
  paths `STPath`, ordered path products `pathProdAlgebra`, algebra evaluation `evalAlgebra`,
  universal evaluation `evalFree`, homomorphism naturality (`map_pathProdAlgebra`,
  `map_evalAlgebra`), universal lift `lift_evalFree`, `Computes`, and `ComputesInAlgebra`.
- Layer-by-layer dynamic programming `vertexVal` with main identity
  `evalAlgebra_eq_vertexVal_sink` (`evalFree_eq_vertexVal_sink`), support-walk sum equivalence
  `evalAlgebra_eq_sum_dagWalk`, scalar extension `mapScalars`, the degree-`0` program `constOne`,
  and the degree-`2` commutator program `commutatorABP` over `ℤ` evaluated on
  `Matrix (Fin 2) (Fin 2) ℤ`.

All results hold under standard Lean axioms.

## Main definitions

- `Computability.AlgebraicBranchingProgram`, `TotalVertex`, `source`, `sink`, `size`, `HasEdge`,
  `DAGWalk`: layered ABP structure, size, support edges, and strictly acyclic support walks.
- `Computability.AlgebraicBranchingProgram.evalLinearForm`, `ofCoeff`, `STPath`,
  `pathProdAlgebra`, `evalAlgebra`, `evalFree`, `Computes`, `ComputesInAlgebra`: linear form
  evaluation, `S → T` paths, and computation predicates.
- `Computability.AlgebraicBranchingProgram.vertexVal`, `mapScalars`, `constOne`,
  `commutatorABP`: dynamic programming values, scalar extension, degree-`0` unit program, and
  non-commutative commutator witness.

## Main results

- `Computability.AlgebraicBranchingProgram.size_eq_sum`, `size_pos`, `two_le_size`,
  `level_add_length_of_dagWalk`, `eq_nil_of_dagWalk_self`: size bounds and strict DAG acyclicity.
- `Computability.AlgebraicBranchingProgram.evalAlgebra_eq_vertexVal_sink`,
  `evalFree_eq_vertexVal_sink`: layer-by-layer dynamic programming evaluation identity.
- `Computability.AlgebraicBranchingProgram.evalAlgebra_eq_sum_dagWalk`,
  `map_evalAlgebra`, `lift_evalFree`, `evalAlgebra_mapScalars`: support-walk sum equivalence,
  algebra-homomorphism naturality, universal lift, and scalar-tower invariance.
- `Computability.AlgebraicBranchingProgram.evalAlgebra_commutatorABP_ne_zero`,
  `evalFree_commutatorABP_ne_zero`: non-commutative separation via `2 × 2` matrices.

## References

- N. Nisan, *Lower Bounds for Non-Commutative Computation (Extended Abstract)*, STOC 1991.
- M. Mahajan and V. Vinay, *Determinant: Combinatorics, Algorithms, and Complexity*, Chicago
  Journal of Theoretical Computer Science, 1997.
- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997,
  ISBN 3-540-60582-7.
- X. Chen, N. Kayal, and A. Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*,
  Foundations and Trends in Theoretical Computer Science 6 (2010), doi:10.1561/9781601984814.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.
* Igor Pak, Daniel Soskin, *Quantum determinants in polynomial time*, arXiv:2607.13186 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace Computability

/-- A homogeneous layered algebraic branching program of degree `d` over a commutative semiring
`R` in variables indexed by `X`. Vertices are partitioned into `d + 1` finite layers
`Vertex 0, ..., Vertex d`, with a unique source at layer `0`, a unique sink at layer `Fin.last d`,
and homogeneous linear forms `X →₀ R` labelling edges from layer `i.castSucc` to `i.succ`. -/
structure AlgebraicBranchingProgram (R : Type u) [CommSemiring R] (X : Type v) (d : ℕ) :
    Type (max u v (w + 1)) where
  /-- Finite vertex type at each layer `0, 1, ..., d`. -/
  Vertex : Fin (d + 1) → Type w
  /-- Finiteness of each layer's vertex set. -/
  fintypeVertex : ∀ i : Fin (d + 1), Fintype (Vertex i)
  /-- Uniqueness of the source vertex at layer `0`. -/
  uniqueSource : Unique (Vertex 0)
  /-- Uniqueness of the sink vertex at layer `d`. -/
  uniqueSink : Unique (Vertex (Fin.last d))
  /-- Homogeneous linear form in `X` over `R` labelling each edge from layer `i` to `i + 1`. -/
  edgeWeight : ∀ i : Fin d, Vertex i.castSucc → Vertex i.succ → (X →₀ R)

namespace AlgebraicBranchingProgram

/-! ### Total vertices, size, support edges, and strict acyclicity -/

section StructureAndDAG

variable {R : Type u} [CommSemiring R] {X : Type v} {d : ℕ}
variable (P : AlgebraicBranchingProgram.{u, v, w} R X d)

/-- Each layer `P.Vertex i` of an algebraic branching program is finite. -/
instance instFintypeVertex (i : Fin (d + 1)) : Fintype (P.Vertex i) := P.fintypeVertex i

/-- The source layer `P.Vertex 0` has a unique vertex. -/
instance instUniqueSource : Unique (P.Vertex 0) := P.uniqueSource

/-- The sink layer `P.Vertex (Fin.last d)` has a unique vertex. -/
instance instUniqueSink : Unique (P.Vertex (Fin.last d)) := P.uniqueSink

/-- Disjoint union $\bigsqcup_{i=0}^d V_i$ of all vertex layers of `P`. -/
abbrev TotalVertex : Type w := Σ i : Fin (d + 1), P.Vertex i

/-- The distinguished source vertex at layer `0` of `P`. -/
@[expose]
def source : P.TotalVertex := ⟨0, default⟩

/-- Definitional unfolding of `AlgebraicBranchingProgram.source`. -/
theorem source_def : P.source = ⟨0, default⟩ := by rfl

/-- The distinguished sink vertex at layer `Fin.last d` of `P`. -/
@[expose]
def sink : P.TotalVertex := ⟨Fin.last d, default⟩

/-- Definitional unfolding of `AlgebraicBranchingProgram.sink`. -/
theorem sink_def : P.sink = ⟨Fin.last d, default⟩ := by rfl

@[simp] theorem source_fst : P.source.1 = 0 := by rfl

@[simp] theorem sink_fst : P.sink.1 = Fin.last d := by rfl

/-- Whenever `0 < d`, the source and sink vertices lie in distinct layers and are distinct. -/
theorem source_ne_sink (hd : 0 < d) : P.source ≠ P.sink := by
  intro h
  have hval : P.source.1.val = P.sink.1.val := congrArg (fun u ↦ u.1.val) h
  simp only [source_fst, Fin.val_zero, sink_fst, Fin.val_last] at hval
  omega

/-- Total number of vertices across all layers of `P`. -/
def size : ℕ := Fintype.card P.TotalVertex

/-- Definitional unfolding of `AlgebraicBranchingProgram.size`. -/
theorem size_def : P.size = Fintype.card P.TotalVertex := by rfl

/-- The size of `P` equals the sum of layer widths $\sum_{i=0}^d |V_i|$. -/
@[simp]
theorem size_eq_sum : P.size = ∑ i : Fin (d + 1), Fintype.card (P.Vertex i) := by
  rw [size_def, Fintype.card_sigma]

/-- Every algebraic branching program has at least one vertex. -/
theorem size_pos : 0 < P.size := by
  rw [size_def]
  exact @Fintype.card_pos P.TotalVertex inferInstance ⟨P.source⟩

/-- Every algebraic branching program of positive degree `0 < d` has at least `2` vertices. -/
theorem two_le_size (hd : 0 < d) : 2 ≤ P.size := by
  rw [size_def]
  exact Fintype.one_lt_card_iff.mpr ⟨P.source, P.sink, P.source_ne_sink hd⟩

/-- Support directed edge relation on `P.TotalVertex`: a support edge connects `(i.castSucc, u)`
to `(i.succ, v)` whenever `P.edgeWeight i u v ≠ 0`. -/
inductive HasEdge : P.TotalVertex → P.TotalVertex → Prop where
  /-- A nonzero edge linear form from `u` at layer `i` to `v` at layer `i + 1` yields an edge. -/
  | mk (i : Fin d) (u : P.Vertex i.castSucc) (v : P.Vertex i.succ)
      (h : P.edgeWeight i u v ≠ 0) :
      HasEdge ⟨i.castSucc, u⟩ ⟨i.succ, v⟩

/-- Every support edge advances the layer index by exactly `1`. -/
theorem HasEdge.level_eq {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {u v : P.TotalVertex} (h : P.HasEdge u v) : v.1.val = u.1.val + 1 := by
  cases h
  simp

/-- Directed walks along support edges in `P`. -/
inductive DAGWalk : P.TotalVertex → P.TotalVertex → Type w where
  /-- The trivial zero-edge walk at a vertex `u`. -/
  | nil {u : P.TotalVertex} : DAGWalk u u
  /-- Prepend a support edge `P.HasEdge u v` to a support walk from `v` to `t`. -/
  | cons {u v t : P.TotalVertex} (h : P.HasEdge u v) (w : DAGWalk v t) : DAGWalk u t

/-- Number of edges in a directed support walk `w`. -/
def DAGWalk.length {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {u v : P.TotalVertex} : P.DAGWalk u v → ℕ
  | .nil => 0
  | .cons _ w => w.length + 1

@[simp] theorem DAGWalk.length_nil {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    (u : P.TotalVertex) : (.nil : P.DAGWalk u u).length = 0 := by rfl

@[simp] theorem DAGWalk.length_cons {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {u v t : P.TotalVertex} (h : P.HasEdge u v) (w : P.DAGWalk v t) :
    (DAGWalk.cons h w).length = w.length + 1 := by rfl

/-- Along any support walk `w` from `u` to `v`, `v` lies `w.length` layers after `u`. -/
theorem level_add_length_of_dagWalk {u v : P.TotalVertex} (w : P.DAGWalk u v) :
    u.1.val + w.length = v.1.val := by
  induction w with
  | nil => simp
  | cons h _ ih => have := h.level_eq; simp only [DAGWalk.length_cons]; omega

/-- Strict acyclicity of the support graph: every closed walk from `v` to `v` is `.nil`. -/
theorem eq_nil_of_dagWalk_self (v : P.TotalVertex) (w : P.DAGWalk v v) : w = .nil := by
  match w with
  | .nil => rfl
  | .cons h w' => have := h.level_eq; have := P.level_add_length_of_dagWalk w'; omega

end StructureAndDAG

/-! ### Homogeneous linear forms -/

section LinearForms

variable {R : Type u} [CommSemiring R] {X : Type v}

/-- Evaluate a finitely supported homogeneous linear form `l : X →₀ R` at a variable assignment
`val : X → A` into an associative unital `R`-algebra `A`. -/
def evalLinearForm {A : Type*} [Semiring A] [Algebra R A] (val : X → A) (l : X →₀ R) : A :=
  l.sum fun x r ↦ r • val x

/-- Definitional unfolding of `evalLinearForm`. -/
theorem evalLinearForm_def {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (l : X →₀ R) :
    evalLinearForm val l = l.sum fun x r ↦ r • val x := by rfl

@[simp] theorem evalLinearForm_zero {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    evalLinearForm val (0 : X →₀ R) = 0 := Finsupp.sum_zero_index

@[simp] theorem evalLinearForm_single {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (x : X) (r : R) :
    evalLinearForm val (Finsupp.single x r) = r • val x :=
  Finsupp.sum_single_index (zero_smul R (val x))

@[simp] theorem evalLinearForm_add {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (l₁ l₂ : X →₀ R) :
    evalLinearForm val (l₁ + l₂) = evalLinearForm val l₁ + evalLinearForm val l₂ :=
  Finsupp.sum_add_index' (fun x ↦ zero_smul R (val x)) (fun x r₁ r₂ ↦ add_smul r₁ r₂ (val x))

@[simp] theorem evalLinearForm_smul {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (c : R) (l : X →₀ R) :
    evalLinearForm val (c • l) = c • evalLinearForm val l := by
  rw [evalLinearForm_def, evalLinearForm_def,
    Finsupp.sum_smul_index' (fun x ↦ zero_smul R (val x))]
  simp only [Finsupp.sum, Finset.smul_sum, smul_assoc]

/-- On a finite variable type `X`, `evalLinearForm` expands as the finite sum over all `x : X`. -/
theorem evalLinearForm_eq_sum_fintype [Fintype X] {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (l : X →₀ R) :
    evalLinearForm val l = ∑ x : X, l x • val x :=
  Finsupp.sum_fintype l (fun x r ↦ r • val x) (fun x ↦ zero_smul R (val x))

/-- Package a coefficient function `f : X → R` on a finite variable type `X` as a linear form
`X →₀ R`. -/
noncomputable def ofCoeff [Fintype X] (f : X → R) : X →₀ R := Finsupp.equivFunOnFinite.symm f

/-- Definitional unfolding of `ofCoeff`. -/
theorem ofCoeff_def [Fintype X] (f : X → R) :
    ofCoeff f = Finsupp.equivFunOnFinite.symm f := by rfl

@[simp] theorem ofCoeff_apply [Fintype X] (f : X → R) (x : X) : ofCoeff f x = f x := by rfl

@[simp] theorem evalLinearForm_ofCoeff [Fintype X] {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (f : X → R) :
    evalLinearForm val (ofCoeff f) = ∑ x : X, f x • val x := by
  rw [evalLinearForm_eq_sum_fintype]; rfl

/-- `R`-algebra homomorphisms commute with `evalLinearForm`. -/
theorem map_evalLinearForm {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (val : X → A) (l : X →₀ R) :
    φ (evalLinearForm val l) = evalLinearForm (φ ∘ val) l := by
  simp only [evalLinearForm_def, Finsupp.sum, map_sum, AlgHom.map_smul_of_tower,
    Function.comp_apply]

end LinearForms

section LinearFormsRing

variable {R : Type u} [CommRing R] {X : Type v}

@[simp] theorem evalLinearForm_neg {A : Type*} [Ring A] [Algebra R A]
    (val : X → A) (l : X →₀ R) : evalLinearForm val (-l) = -evalLinearForm val l := by
  rw [← neg_one_smul R l, evalLinearForm_smul, neg_one_smul]

@[simp] theorem evalLinearForm_sub {A : Type*} [Ring A] [Algebra R A]
    (val : X → A) (l₁ l₂ : X →₀ R) :
    evalLinearForm val (l₁ - l₂) = evalLinearForm val l₁ - evalLinearForm val l₂ := by
  rw [sub_eq_add_neg, evalLinearForm_add, evalLinearForm_neg, sub_eq_add_neg]

end LinearFormsRing

/-! ### Layered `S → T` paths, semantics, and naturality -/

section PathsAndNaturality

variable {R : Type u} [CommSemiring R] {X : Type v} {d : ℕ}
variable (P : AlgebraicBranchingProgram.{u, v, w} R X d)

/-- A layered source-to-sink path in `P`: a choice of vertex at each layer `0, ..., d` starting at
the unique source vertex and ending at the unique sink vertex. -/
@[expose] def STPath : Type w :=
  {γ : ∀ i : Fin (d + 1), P.Vertex i // γ 0 = default ∧ γ (Fin.last d) = default}

/-- Extensionality for layered `S → T` paths. -/
@[ext] theorem STPath.ext {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {γ₁ γ₂ : P.STPath} (h : ∀ i : Fin (d + 1), γ₁.val i = γ₂.val i) : γ₁ = γ₂ :=
  Subtype.ext (funext h)

/-- Because `P.Vertex 0` and `P.Vertex (Fin.last d)` are singletons, `P.STPath` is canonically
equivalent to `∀ i : Fin (d + 1), P.Vertex i`. -/
def stPathEquivPi : P.STPath ≃ ∀ i : Fin (d + 1), P.Vertex i where
  toFun γ := γ.val
  invFun γ := ⟨γ, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness of the set of layered `S → T` paths `P.STPath`. -/
instance instFintypeSTPath : Fintype P.STPath :=
  Fintype.ofEquiv (∀ i : Fin (d + 1), P.Vertex i) P.stPathEquivPi.symm

/-- `P.STPath` is nonempty whenever every internal layer `0 < i < d` is nonempty. -/
theorem nonempty_stPath
    (h : ∀ i : Fin (d + 1), i ≠ 0 → i ≠ Fin.last d → Nonempty (P.Vertex i)) :
    Nonempty P.STPath := by
  have hall : ∀ i : Fin (d + 1), Nonempty (P.Vertex i) := fun i ↦ by
    by_cases h0 : i = 0
    · subst h0; exact ⟨default⟩
    · by_cases hd : i = Fin.last d
      · subst hd; exact ⟨default⟩
      · exact h i h0 hd
  exact ⟨P.stPathEquivPi.symm fun i ↦ Classical.choice (hall i)⟩

/-- A degree-`0` algebraic branching program has a unique `S → T` path. -/
instance instUniqueSTPathZero (P : AlgebraicBranchingProgram.{u, v, w} R X 0) :
    Unique P.STPath where
  default := ⟨fun i ↦ Fin.eq_zero i ▸ default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  uniq γ := by ext i; rcases Fin.eq_zero i with rfl; exact Subsingleton.elim _ _

/-- Ordered product in an `R`-algebra `A` of the evaluated edge linear forms along `γ : P.STPath`,
multiplied from layer `0` to layer `d - 1`. -/
def pathProdAlgebra {A : Type*} [Semiring A] [Algebra R A] (val : X → A) (γ : P.STPath) : A :=
  ((List.finRange d).map fun i ↦
    evalLinearForm val (P.edgeWeight i (γ.val i.castSucc) (γ.val i.succ))).prod

/-- Definitional unfolding of `pathProdAlgebra`. -/
theorem pathProdAlgebra_def {A : Type*} [Semiring A] [Algebra R A] (val : X → A) (γ : P.STPath) :
    P.pathProdAlgebra val γ =
      ((List.finRange d).map fun i ↦
        evalLinearForm val (P.edgeWeight i (γ.val i.castSucc) (γ.val i.succ))).prod := by rfl

/-- Sum over all `γ : P.STPath` of `P.pathProdAlgebra val γ` in an `R`-algebra `A`. -/
def evalAlgebra {A : Type*} [Semiring A] [Algebra R A] (val : X → A) : A :=
  ∑ γ : P.STPath, P.pathProdAlgebra val γ

/-- Definitional unfolding of `evalAlgebra`. -/
theorem evalAlgebra_def {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    P.evalAlgebra val = ∑ γ : P.STPath, P.pathProdAlgebra val γ := by rfl

/-- Universal non-commutative polynomial in `FreeAlgebra R X` computed by `P`. -/
def evalFree : FreeAlgebra R X := P.evalAlgebra (FreeAlgebra.ι R)

/-- Definitional unfolding of `evalFree`. -/
theorem evalFree_def : P.evalFree = P.evalAlgebra (FreeAlgebra.ι R) := by rfl

/-- `R`-algebra homomorphisms preserve `pathProdAlgebra`. -/
theorem map_pathProdAlgebra {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (φ : A →ₐ[R] B) (val : X → A) (γ : P.STPath) :
    φ (P.pathProdAlgebra val γ) = P.pathProdAlgebra (φ ∘ val) γ := by
  simp only [pathProdAlgebra_def, map_list_prod, List.map_map, Function.comp_def,
    map_evalLinearForm]

/-- `R`-algebra homomorphisms commute with `evalAlgebra`. -/
theorem map_evalAlgebra {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (φ : A →ₐ[R] B) (val : X → A) :
    φ (P.evalAlgebra val) = P.evalAlgebra (φ ∘ val) := by
  simp only [evalAlgebra_def, map_sum, map_pathProdAlgebra]

/-- Evaluating `P.evalFree` via `FreeAlgebra.lift R val` recovers `P.evalAlgebra val` in any
associative unital `R`-algebra `A`. -/
theorem lift_evalFree {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    FreeAlgebra.lift R val P.evalFree = P.evalAlgebra val := by
  rw [evalFree_def, P.map_evalAlgebra (FreeAlgebra.lift R val) (FreeAlgebra.ι R),
    FreeAlgebra.ι_comp_lift]

/-- Predicate asserting that `P` computes `f : FreeAlgebra R X` universally. -/
def Computes (f : FreeAlgebra R X) : Prop := P.evalFree = f

/-- Definitional unfolding of `Computes`. -/
theorem computes_def (f : FreeAlgebra R X) : P.Computes f ↔ P.evalFree = f := by rfl

/-- Characterization of `Computes` in terms of `evalFree`. -/
theorem computes_iff (f : FreeAlgebra R X) : P.Computes f ↔ P.evalFree = f := by rfl

/-- Predicate asserting that `P` evaluates to `a : A` at the assignment `val : X → A`. -/
def ComputesInAlgebra {A : Type*} [Semiring A] [Algebra R A] (val : X → A) (a : A) : Prop :=
  P.evalAlgebra val = a

/-- Definitional unfolding of `ComputesInAlgebra`. -/
theorem computesInAlgebra_def {A : Type*} [Semiring A] [Algebra R A] (val : X → A) (a : A) :
    P.ComputesInAlgebra val a ↔ P.evalAlgebra val = a := by rfl

/-- Characterization of `ComputesInAlgebra` in terms of `evalAlgebra`. -/
theorem computesInAlgebra_iff {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (a : A) : P.ComputesInAlgebra val a ↔ P.evalAlgebra val = a := by rfl

/-- Characterization of `ComputesInAlgebra` via `FreeAlgebra.lift` of `P.evalFree`. -/
theorem computesInAlgebra_iff_lift_evalFree {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (a : A) :
    P.ComputesInAlgebra val a ↔ FreeAlgebra.lift R val P.evalFree = a := by
  rw [computesInAlgebra_iff, lift_evalFree]

/-- If `P` computes `f : FreeAlgebra R X`, then `P` computes `FreeAlgebra.lift R val f` at every
assignment `val : X → A`. -/
theorem Computes.computesInAlgebra {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {f : FreeAlgebra R X} (h : P.Computes f) {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) :
    P.ComputesInAlgebra val (FreeAlgebra.lift R val f) := by
  rw [computesInAlgebra_iff_lift_evalFree, h]

/-- `ComputesInAlgebra` is preserved under any `R`-algebra homomorphism `φ : A →ₐ[R] B`. -/
theorem ComputesInAlgebra.map {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    {val : X → A} {a : A} (h : P.ComputesInAlgebra val a) (φ : A →ₐ[R] B) :
    P.ComputesInAlgebra (φ ∘ val) (φ a) := by
  rw [computesInAlgebra_iff, ← P.map_evalAlgebra φ val, h]

end PathsAndNaturality

/-! ### Dynamic programming and support-walk evaluation -/

section DynamicProgrammingAndWalks

variable {R : Type u} [CommSemiring R] {X : Type v} {d : ℕ}
variable (P : AlgebraicBranchingProgram.{u, v, w} R X d)

/-- Layer-by-layer dynamic programming values `P.vertexVal val i v` in an `R`-algebra `A`,
multiplying evaluated edge weights on the right to preserve non-commutative factor order. -/
def vertexVal {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    ∀ i : Fin (d + 1), P.Vertex i → A :=
  Fin.induction (fun _ ↦ 1) fun i prev v ↦
    ∑ u : P.Vertex i.castSucc, prev u * evalLinearForm val (P.edgeWeight i u v)

/-- Base value of `vertexVal` at the source layer `0`. -/
@[simp]
theorem vertexVal_zero {A : Type*} [Semiring A] [Algebra R A] (val : X → A) (v : P.Vertex 0) :
    P.vertexVal val 0 v = 1 := by simp [vertexVal]

/-- Step recurrence of `vertexVal` at layer `i.succ`. -/
@[simp] theorem vertexVal_succ {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (i : Fin d) (v : P.Vertex i.succ) :
    P.vertexVal val i.succ v =
      ∑ u : P.Vertex i.castSucc,
        P.vertexVal val i.castSucc u * evalLinearForm val (P.edgeWeight i u v) := by
  simp [vertexVal]

private lemma list_finRange_succ_last (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  rw [← List.ofFn_id, List.ofFn_succ', List.ofFn_eq_map, List.concat_eq_append]; rfl

private abbrev PrefixLayer (k : ℕ) (hk : k ≤ d) (r : Fin (k + 1)) : Type w :=
  P.Vertex ⟨r.val, by omega⟩

private lemma vertexVal_eq_sum_prefix {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (i : Fin (d + 1)) (v : P.Vertex i) :
    P.vertexVal val i v =
      ∑ σ : (∀ j : Fin i.val, P.Vertex ⟨j.val, by omega⟩),
        ((List.finRange i.val).map fun j : Fin i.val ↦
          evalLinearForm val (P.edgeWeight ⟨j.val, by omega⟩
            (Fin.snoc (α := PrefixLayer P i.val (Nat.le_of_lt_succ i.isLt)) σ v j.castSucc)
            (Fin.snoc (α := PrefixLayer P i.val (Nat.le_of_lt_succ i.isLt)) σ v
              j.succ))).prod := by
  induction i using Fin.induction with
  | zero =>
    rw [P.vertexVal_zero val v]
    let _ : Unique (∀ j : Fin (0 : Fin (d + 1)).val, P.Vertex ⟨j.val, by omega⟩) :=
      ⟨⟨fun j ↦ nomatch j⟩, fun _ ↦ funext fun j ↦ nomatch j⟩
    rw [Fintype.sum_unique]; simp
  | succ m ih =>
    rw [P.vertexVal_succ val m v]
    simp_rw [fun u ↦ ih u, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv (PrefixLayer P m.val (Nat.le_of_lt m.isLt))) _ _
      fun ⟨u, τ⟩ ↦ ?_
    change _ = ((List.finRange (m.val + 1)).map _).prod
    rw [list_finRange_succ_last m.val, List.map_append, List.prod_append, List.map_map,
      List.map_singleton, List.prod_singleton]
    congr 1
    · congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      dsimp [Fin.snocEquiv]
      have h1 : Fin.snoc (α := PrefixLayer P (m.val + 1) m.isLt)
          (Fin.snoc (α := PrefixLayer P m.val (Nat.le_of_lt m.isLt)) τ u) v j.castSucc.castSucc =
          Fin.snoc (α := PrefixLayer P m.val (Nat.le_of_lt m.isLt)) τ u j.castSucc := by
        simp [Fin.snoc_castSucc]
      have h2 : Fin.snoc (α := PrefixLayer P (m.val + 1) m.isLt)
          (Fin.snoc (α := PrefixLayer P m.val (Nat.le_of_lt m.isLt)) τ u) v j.castSucc.succ =
          Fin.snoc (α := PrefixLayer P m.val (Nat.le_of_lt m.isLt)) τ u j.succ := by
        change Fin.snoc (α := PrefixLayer P (m.val + 1) m.isLt)
          (Fin.snoc (α := PrefixLayer P m.val (Nat.le_of_lt m.isLt)) τ u) v j.succ.castSucc = _
        rw [Fin.snoc_castSucc]
      rw [h1, h2]
    · dsimp [Fin.snocEquiv]
      have hlast1 : Fin.snoc (α := PrefixLayer P (m.val + 1) m.isLt)
          (Fin.snoc (α := PrefixLayer P m.val (Nat.le_of_lt m.isLt)) τ u) v
          (Fin.last m.val).castSucc = u := by rw [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hlast1, Fin.snoc_last]

/-- Dynamic programming identity: the sum over all `S → T` paths `P.evalAlgebra val` equals the
recursive dynamic programming value `P.vertexVal val (Fin.last d) default` at the sink vertex. -/
theorem evalAlgebra_eq_vertexVal_sink {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    P.evalAlgebra val = P.vertexVal val (Fin.last d) default := by
  rw [P.vertexVal_eq_sum_prefix val (Fin.last d) default, evalAlgebra_def]
  let e1 : P.STPath ≃ ∀ r : Fin (d + 1), P.Vertex r := P.stPathEquivPi
  let e2 : (∀ r : Fin (d + 1), P.Vertex r) ≃
      P.Vertex (Fin.last d) × (∀ j : Fin d, P.Vertex j.castSucc) := (Fin.snocEquiv P.Vertex).symm
  let e3 : P.Vertex (Fin.last d) × (∀ j : Fin d, P.Vertex j.castSucc) ≃
      (∀ j : Fin d, P.Vertex j.castSucc) :=
    Equiv.uniqueProd (∀ j : Fin d, P.Vertex j.castSucc) (P.Vertex (Fin.last d))
  refine Fintype.sum_equiv (e1.trans (e2.trans e3)) _ _ fun γ ↦ ?_
  have hγ : Fin.snoc (α := P.Vertex) ((e1.trans (e2.trans e3)) γ) default = γ.val := by
    ext r
    refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · simp only [Fin.snoc_last]; exact Subsingleton.elim _ _
    · simp [e1, e2, e3, stPathEquivPi, Fin.snocEquiv, Fin.init]; rfl
  rw [pathProdAlgebra_def]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  exact congrArg₂ (fun a b ↦ evalLinearForm val (P.edgeWeight j a b))
    (congrFun hγ j.castSucc).symm (congrFun hγ j.succ).symm

/-- Universal dynamic programming identity in `FreeAlgebra R X`. -/
theorem evalFree_eq_vertexVal_sink :
    P.evalFree = P.vertexVal (FreeAlgebra.ι R) (Fin.last d) default :=
  P.evalAlgebra_eq_vertexVal_sink (FreeAlgebra.ι R)

/-- Edge linear form extended by zero to all pairs `(x, y)` in `P.TotalVertex`. -/
def totalEdgeWeight (x y : P.TotalVertex) : X →₀ R :=
  if hx : x.1.val < d then
    let i : Fin d := ⟨x.1.val, hx⟩
    if hy : i.succ = y.1 then
      P.edgeWeight i ((Fin.ext rfl : i.castSucc = x.1) ▸ x.2) (hy ▸ y.2)
    else 0
  else 0

@[simp] theorem totalEdgeWeight_castSucc_succ (i : Fin d)
    (u : P.Vertex i.castSucc) (v : P.Vertex i.succ) :
    P.totalEdgeWeight ⟨i.castSucc, u⟩ ⟨i.succ, v⟩ = P.edgeWeight i u v := by
  simp [totalEdgeWeight, i.isLt]

private lemma HasEdge.totalEdgeWeight_ne_zero {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {x y : P.TotalVertex} (h : P.HasEdge x y) : P.totalEdgeWeight x y ≠ 0 := by
  cases h with | mk _ _ _ hne => simpa using hne

/-- Ordered product of evaluated edge weights along a support walk `w : P.DAGWalk u v`. -/
def DAGWalk.prod {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    ∀ {u v : P.TotalVertex}, P.DAGWalk u v → A
  | _, _, .nil => 1
  | u, _, .cons (v := z) _ w => evalLinearForm val (P.totalEdgeWeight u z) * w.prod val

@[simp] theorem DAGWalk.prod_nil {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {A : Type*} [Semiring A] [Algebra R A] (val : X → A) (u : P.TotalVertex) :
    (.nil : P.DAGWalk u u).prod val = 1 := by rfl

@[simp] theorem DAGWalk.prod_cons_mk {P : AlgebraicBranchingProgram.{u, v, w} R X d}
    {A : Type*} [Semiring A] [Algebra R A] (val : X → A)
    (i : Fin d) (u : P.Vertex i.castSucc) (v : P.Vertex i.succ)
    (h : P.edgeWeight i u v ≠ 0) {t : P.TotalVertex} (w : P.DAGWalk ⟨i.succ, v⟩ t) :
    (DAGWalk.cons (HasEdge.mk i u v h) w).prod val =
      evalLinearForm val (P.edgeWeight i u v) * w.prod val := by simp [DAGWalk.prod]

private lemma subsingleton_dagWalk_last (u : P.Vertex (Fin.last d)) :
    Subsingleton (P.DAGWalk ⟨Fin.last d, u⟩ P.sink) := by
  obtain rfl : u = P.sink.2 := Subsingleton.elim _ _
  exact ⟨fun w₁ w₂ ↦ (P.eq_nil_of_dagWalk_self P.sink w₁).trans
    (P.eq_nil_of_dagWalk_self P.sink w₂).symm⟩

private def dagWalkLastEquiv (u : P.Vertex (Fin.last d)) :
    P.DAGWalk ⟨Fin.last d, u⟩ P.sink ≃ PUnit.{w + 1} where
  toFun _ := PUnit.unit
  invFun _ := congrArg (Sigma.mk (Fin.last d)) (Subsingleton.elim u P.sink.2).symm ▸
    (DAGWalk.nil : P.DAGWalk P.sink P.sink)
  left_inv _ := (subsingleton_dagWalk_last P u).elim _ _
  right_inv _ := rfl

private def dagWalkStepAux (i : Fin d) (u : P.Vertex i.castSucc) :
    ∀ (zi : Fin (d + 1)) (zv : P.Vertex zi), zi = i.succ →
      P.HasEdge ⟨i.castSucc, u⟩ ⟨zi, zv⟩ → P.DAGWalk ⟨zi, zv⟩ P.sink →
      Σ v : {v : P.Vertex i.succ // P.edgeWeight i u v ≠ 0}, P.DAGWalk ⟨i.succ, v.val⟩ P.sink
  | _, zv, rfl, h, w' => ⟨⟨zv, by simpa using h.totalEdgeWeight_ne_zero⟩, w'⟩

private def dagWalkStepToFun (i : Fin d) (u : P.Vertex i.castSucc) :
    ∀ {x : P.TotalVertex}, x = ⟨i.castSucc, u⟩ → P.DAGWalk x P.sink →
      Σ v : {v : P.Vertex i.succ // P.edgeWeight i u v ≠ 0}, P.DAGWalk ⟨i.succ, v.val⟩ P.sink
  | _, hx, .nil => False.elim (by
      have hval := congrArg (fun z : P.TotalVertex ↦ z.1.val) hx
      simp only [sink_fst, Fin.val_last, Fin.val_castSucc] at hval
      exact Nat.ne_of_gt i.isLt hval)
  | _, rfl, .cons (v := ⟨zi, zv⟩) h w' =>
    dagWalkStepAux P i u zi zv
      (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using h.level_eq)) h w'

private lemma dagWalkStep_left_inv (i : Fin d) (u : P.Vertex i.castSucc) :
    ∀ {x : P.TotalVertex} (hx : x = ⟨i.castSucc, u⟩) (w : P.DAGWalk x P.sink),
      (let p := dagWalkStepToFun P i u hx w;
        hx.symm ▸ DAGWalk.cons (HasEdge.mk i u p.1.val p.1.property) p.2) = w
  | _, hx, .nil => False.elim (by
      have hval := congrArg (fun z : P.TotalVertex ↦ z.1.val) hx
      simp only [sink_fst, Fin.val_last, Fin.val_castSucc] at hval
      exact Nat.ne_of_gt i.isLt hval)
  | _, rfl, .cons (v := ⟨zi, zv⟩) h w' => by
    have hzi : zi = i.succ := Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using h.level_eq)
    subst hzi
    exact congrArg (DAGWalk.cons · w') (Subsingleton.elim _ _)

private def dagWalkStepEquiv (i : Fin d) (u : P.Vertex i.castSucc) :
    P.DAGWalk ⟨i.castSucc, u⟩ P.sink ≃
      Σ v : {v : P.Vertex i.succ // P.edgeWeight i u v ≠ 0}, P.DAGWalk ⟨i.succ, v.val⟩ P.sink where
  toFun w := dagWalkStepToFun P i u rfl w
  invFun p := DAGWalk.cons (HasEdge.mk i u p.1.val p.1.property) p.2
  left_inv w := dagWalkStep_left_inv P i u rfl w
  right_inv _ := rfl

/-- For every layer `i` and vertex `u`, the type of support walks from `(i, u)` to `P.sink` is
finite. -/
theorem finite_dagWalk_sink :
    ∀ (i : Fin (d + 1)) (u : P.Vertex i), Finite (P.DAGWalk ⟨i, u⟩ P.sink) :=
  Fin.reverseInduction (fun u ↦ Finite.of_equiv PUnit (dagWalkLastEquiv P u).symm)
    fun i ih u ↦ by
      classical
      let _ : ∀ v : {v : P.Vertex i.succ // P.edgeWeight i u v ≠ 0},
          Fintype (P.DAGWalk ⟨i.succ, v.val⟩ P.sink) := fun v ↦ @Fintype.ofFinite _ (ih v.val)
      let _ : Fintype (Σ v : {v : P.Vertex i.succ // P.edgeWeight i u v ≠ 0},
          P.DAGWalk ⟨i.succ, v.val⟩ P.sink) := Sigma.instFintype
      exact Finite.of_equiv _ (dagWalkStepEquiv P i u).symm

/-- Finiteness of the type of support walks from `P.source` to `P.sink`. -/
noncomputable instance instFintypeDAGWalkSourceSink : Fintype (P.DAGWalk P.source P.sink) :=
  @Fintype.ofFinite _ (P.finite_dagWalk_sink 0 P.source.2)

private def suffixVal {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    ∀ i : Fin (d + 1), P.Vertex i → A :=
  Fin.reverseInduction (fun _ ↦ 1) fun i next u ↦
    ∑ v : P.Vertex i.succ, evalLinearForm val (P.edgeWeight i u v) * next v

private lemma suffixVal_last {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (u : P.Vertex (Fin.last d)) : suffixVal P val (Fin.last d) u = 1 := by
  simp [suffixVal]

private lemma suffixVal_castSucc {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (j : Fin d) (u : P.Vertex j.castSucc) :
    suffixVal P val j.castSucc u =
      ∑ v : P.Vertex j.succ,
        evalLinearForm val (P.edgeWeight j u v) * suffixVal P val j.succ v := by
  simp [suffixVal]

private lemma dagWalkStepEquiv_symm_prod {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (j : Fin d) (u : P.Vertex j.castSucc)
    (v : {v : P.Vertex j.succ // P.edgeWeight j u v ≠ 0})
    (w' : P.DAGWalk ⟨j.succ, v.val⟩ P.sink) :
    ((dagWalkStepEquiv P j u).symm ⟨v, w'⟩).prod val =
      evalLinearForm val (P.edgeWeight j u v.val) * w'.prod val :=
  DAGWalk.prod_cons_mk val j u v.val v.property w'

private lemma sum_dagWalk_prod_eq_suffixVal {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (i : Fin (d + 1)) (u : P.Vertex i) [Fintype (P.DAGWalk ⟨i, u⟩ P.sink)] :
    (∑ w : P.DAGWalk ⟨i, u⟩ P.sink, w.prod val) = suffixVal P val i u := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [suffixVal_last]
    have hsum : (∑ w : P.DAGWalk ⟨Fin.last d, u⟩ P.sink, w.prod val) =
        ∑ x : PUnit.{w + 1}, ((dagWalkLastEquiv P u).symm x).prod val :=
      Fintype.sum_equiv (dagWalkLastEquiv P u) _ _ fun w ↦
        congrArg (DAGWalk.prod val) ((dagWalkLastEquiv P u).symm_apply_apply w).symm
    rw [hsum, Finset.univ_unique, Finset.sum_singleton]
    obtain rfl : u = P.sink.2 := Subsingleton.elim _ _
    have hw : (dagWalkLastEquiv P P.sink.2).symm default = (.nil : P.DAGWalk P.sink P.sink) :=
      P.eq_nil_of_dagWalk_self P.sink _
    exact (congrArg (DAGWalk.prod val) hw).trans (DAGWalk.prod_nil val P.sink)
  | cast j ih =>
    classical
    rw [suffixVal_castSucc]
    let _ : ∀ v : P.Vertex j.succ, Fintype (P.DAGWalk ⟨j.succ, v⟩ P.sink) := fun v ↦
      @Fintype.ofFinite _ (P.finite_dagWalk_sink j.succ v)
    have hsum : (∑ w : P.DAGWalk ⟨j.castSucc, u⟩ P.sink, w.prod val) =
        ∑ p : (Σ v : {v : P.Vertex j.succ // P.edgeWeight j u v ≠ 0},
          P.DAGWalk ⟨j.succ, v.val⟩ P.sink), ((dagWalkStepEquiv P j u).symm p).prod val :=
      Fintype.sum_equiv (dagWalkStepEquiv P j u) _ _ fun w ↦
        congrArg (DAGWalk.prod val) ((dagWalkStepEquiv P j u).symm_apply_apply w).symm
    rw [hsum, Fintype.sum_sigma]
    have hinner : ∀ v : {v : P.Vertex j.succ // P.edgeWeight j u v ≠ 0},
        (∑ w' : P.DAGWalk ⟨j.succ, v.val⟩ P.sink,
          ((dagWalkStepEquiv P j u).symm ⟨v, w'⟩).prod val) =
          evalLinearForm val (P.edgeWeight j u v.val) * suffixVal P val j.succ v.val := fun v ↦ by
      simp_rw [dagWalkStepEquiv_symm_prod, ← Finset.mul_sum, ih v.val]
    simp_rw [hinner]
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun v : P.Vertex j.succ ↦ P.edgeWeight j u v ≠ 0)
      (fun v ↦ evalLinearForm val (P.edgeWeight j u v) * suffixVal P val j.succ v)]
    suffices hzero : (∑ v : {v : P.Vertex j.succ // ¬P.edgeWeight j u v ≠ 0},
        evalLinearForm val (P.edgeWeight j u v.val) * suffixVal P val j.succ v.val) = 0 by
      rw [hzero, add_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Classical.not_not.mp v.property, evalLinearForm_zero, zero_mul]

private lemma sum_vertexVal_mul_suffixVal_eq {A : Type*} [Semiring A] [Algebra R A]
    (val : X → A) (k : Fin (d + 1)) :
    (∑ u : P.Vertex k, P.vertexVal val k u * suffixVal P val k u) =
      ∑ u : P.Vertex 0, P.vertexVal val 0 u * suffixVal P val 0 u := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih =>
    simp_rw [vertexVal_succ, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hstep : ∀ u : P.Vertex i.castSucc,
        (∑ v : P.Vertex i.succ, P.vertexVal val i.castSucc u *
          (evalLinearForm val (P.edgeWeight i u v) * suffixVal P val i.succ v)) =
          P.vertexVal val i.castSucc u * suffixVal P val i.castSucc u := fun u ↦ by
      rw [← Finset.mul_sum, ← suffixVal_castSucc]
    simp_rw [hstep]
    exact ih

/-- Summing `pathProdAlgebra` over all layered paths `P.STPath` coincides with summing
`DAGWalk.prod` over support walks `P.DAGWalk P.source P.sink`, since zero-weight edges contribute
`0` to path products. -/
theorem evalAlgebra_eq_sum_dagWalk {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    P.evalAlgebra val = ∑ w : P.DAGWalk P.source P.sink, w.prod val := by
  rw [P.evalAlgebra_eq_vertexVal_sink val]
  have hsum : (∑ w : P.DAGWalk P.source P.sink, w.prod val) = suffixVal P val 0 P.source.2 := by
    let _ : Fintype (P.DAGWalk ⟨0, P.source.2⟩ P.sink) := P.instFintypeDAGWalkSourceSink
    exact sum_dagWalk_prod_eq_suffixVal P val 0 P.source.2
  rw [hsum]
  have hcut := sum_vertexVal_mul_suffixVal_eq P val (Fin.last d)
  rw [Fintype.sum_unique, Fintype.sum_unique, suffixVal_last, mul_one, vertexVal_zero,
    one_mul] at hcut
  exact hcut.trans (congrArg (suffixVal P val 0) (Subsingleton.elim _ _))

end DynamicProgrammingAndWalks

/-! ### Base-ring scalar extension, identity witness, and commutator witness -/

section ConstructionsAndWitnesses

/-- Push the edge-weight coefficients of an algebraic branching program along a ring homomorphism
`f : R →+* S` between commutative semirings. -/
noncomputable def mapScalars {R : Type u} [CommSemiring R] {S : Type*} [CommSemiring S]
    {X : Type v} {d : ℕ} (f : R →+* S) (P : AlgebraicBranchingProgram.{u, v, w} R X d) :
    AlgebraicBranchingProgram S X d where
  Vertex := P.Vertex
  fintypeVertex := P.fintypeVertex
  uniqueSource := P.uniqueSource
  uniqueSink := P.uniqueSink
  edgeWeight i u v := Finsupp.mapRange f f.map_zero (P.edgeWeight i u v)

/-- Scalar extension along `f : R →+* S` preserves the total vertex count `size`. -/
theorem size_mapScalars {R : Type u} [CommSemiring R] {S : Type*} [CommSemiring S]
    {X : Type v} {d : ℕ} (f : R →+* S) (P : AlgebraicBranchingProgram.{u, v, w} R X d) :
    (P.mapScalars f).size = P.size := by rfl

/-- In any scalar tower `(R, S, A)`, extending scalars along `algebraMap R S` preserves
`evalAlgebra`. -/
theorem evalAlgebra_mapScalars {R : Type u} [CommSemiring R] {S : Type*} [CommSemiring S]
    [Algebra R S] {X : Type v} {d : ℕ} (P : AlgebraicBranchingProgram.{u, v, w} R X d)
    {A : Type*} [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] (val : X → A) :
    (P.mapScalars (algebraMap R S)).evalAlgebra val = P.evalAlgebra val := by
  have hlin : ∀ l : X →₀ R,
      evalLinearForm val (Finsupp.mapRange (algebraMap R S) (map_zero _) l) =
        evalLinearForm val l := fun l ↦ by
    rw [evalLinearForm_def, evalLinearForm_def,
      Finsupp.sum_mapRange_index (fun x ↦ zero_smul S (val x))]
    exact Finsupp.sum_congr fun x _ ↦ algebraMap_smul S (l x) (val x)
  rw [evalAlgebra_def, evalAlgebra_def]
  refine Fintype.sum_equiv
    ((P.mapScalars (algebraMap R S)).stPathEquivPi.trans P.stPathEquivPi.symm) _ _ fun γ ↦ ?_
  rw [pathProdAlgebra_def, pathProdAlgebra_def]
  congr 1
  exact List.map_congr_left fun i _ ↦ hlin (P.edgeWeight i (γ.val i.castSucc) (γ.val i.succ))

/-- Canonical degree-`0` algebraic branching program of size `1` computing `1`. -/
def constOne (R : Type u) [CommSemiring R] (X : Type v) :
    AlgebraicBranchingProgram.{u, v, w} R X 0 where
  Vertex := fun _ ↦ PUnit.{w + 1}
  fintypeVertex := fun _ ↦ inferInstance
  uniqueSource := inferInstance
  uniqueSink := inferInstance
  edgeWeight i := Fin.elim0 i

/-- The canonical degree-`0` program `constOne R X` has size `1`. -/
theorem size_constOne (R : Type u) [CommSemiring R] (X : Type v) :
    (constOne.{u, v, w} R X).size = 1 := by simp [constOne]

/-- `constOne R X` evaluates to `1` in every associative unital `R`-algebra. -/
@[simp] theorem evalAlgebra_constOne (R : Type u) [CommSemiring R] (X : Type v)
    {A : Type*} [Semiring A] [Algebra R A] (val : X → A) :
    (constOne.{u, v, w} R X).evalAlgebra val = 1 := by
  rw [evalAlgebra_eq_vertexVal_sink]
  exact vertexVal_zero (constOne.{u, v, w} R X) val default

@[simp] theorem evalFree_constOne (R : Type u) [CommSemiring R] (X : Type v) :
    (constOne.{u, v, w} R X).evalFree = 1 := evalAlgebra_constOne R X (FreeAlgebra.ι R)

/-- `constOne R X` computes `1 : FreeAlgebra R X`. -/
theorem computes_constOne (R : Type u) [CommSemiring R] (X : Type v) :
    (constOne.{u, v, w} R X).Computes 1 := evalFree_constOne R X

/-- Explicit degree-`2`, size-`4` algebraic branching program over `ℤ` on two variables `Fin 2`
computing the non-commutative commutator $x_0 x_1 - x_1 x_0$. -/
noncomputable def commutatorABP : AlgebraicBranchingProgram.{0, 0, 0} ℤ (Fin 2) 2 where
  Vertex
    | ⟨0, _⟩ => Unit
    | ⟨1, _⟩ => Fin 2
    | ⟨2, _⟩ => Unit
  fintypeVertex
    | ⟨0, _⟩ => inferInstanceAs (Fintype Unit)
    | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 2))
    | ⟨2, _⟩ => inferInstanceAs (Fintype Unit)
  uniqueSource := inferInstanceAs (Unique Unit)
  uniqueSink := inferInstanceAs (Unique Unit)
  edgeWeight
    | ⟨0, _⟩, _, ⟨0, _⟩ => Finsupp.single 0 1
    | ⟨0, _⟩, _, ⟨1, _⟩ => Finsupp.single 1 (-1)
    | ⟨1, _⟩, ⟨0, _⟩, _ => Finsupp.single 1 1
    | ⟨1, _⟩, ⟨1, _⟩, _ => Finsupp.single 0 1

/-- The commutator program `commutatorABP` has `4` total vertices across its `3` layers. -/
theorem size_commutatorABP : commutatorABP.size = 4 := by
  rw [size_eq_sum, Fin.sum_univ_three]; decide

/-- In any ring `A`, `commutatorABP` evaluates at `val : Fin 2 → A` to the commutator
`val 0 * val 1 - val 1 * val 0`. -/
theorem evalAlgebra_commutatorABP {A : Type*} [Ring A] [Algebra ℤ A] (val : Fin 2 → A) :
    commutatorABP.evalAlgebra val = val 0 * val 1 - val 1 * val 0 := by
  rw [evalAlgebra_eq_vertexVal_sink]
  have hstep2 : commutatorABP.vertexVal val (Fin.last 2) default =
      ∑ u : Fin 2, commutatorABP.vertexVal val (0 : Fin 2).succ u *
        evalLinearForm val (commutatorABP.edgeWeight 1 u ()) :=
    commutatorABP.vertexVal_succ val 1 ()
  have hstep10 : commutatorABP.vertexVal val (0 : Fin 2).succ (0 : Fin 2) =
      ∑ u : Unit, commutatorABP.vertexVal val 0 u *
        evalLinearForm val (commutatorABP.edgeWeight 0 u (0 : Fin 2)) :=
    commutatorABP.vertexVal_succ val 0 (0 : Fin 2)
  have hstep11 : commutatorABP.vertexVal val (0 : Fin 2).succ (1 : Fin 2) =
      ∑ u : Unit, commutatorABP.vertexVal val 0 u *
        evalLinearForm val (commutatorABP.edgeWeight 0 u (1 : Fin 2)) :=
    commutatorABP.vertexVal_succ val 0 (1 : Fin 2)
  rw [hstep2, Fin.sum_univ_two, hstep10, hstep11]
  simp [commutatorABP, sub_eq_add_neg, Algebra.smul_def]

/-- `commutatorABP` universally computes `ι 0 * ι 1 - ι 1 * ι 0` in `FreeAlgebra ℤ (Fin 2)`. -/
theorem evalFree_commutatorABP :
    commutatorABP.evalFree =
      FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 1 - FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0 :=
  evalAlgebra_commutatorABP (FreeAlgebra.ι ℤ)

/-- `commutatorABP` satisfies `Computes` for the commutator in `FreeAlgebra ℤ (Fin 2)`. -/
theorem computes_commutatorABP :
    commutatorABP.Computes
      (FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 1 - FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0) :=
  evalFree_commutatorABP

/-- Elementary `2 × 2` matrix assignment sending `0 ↦ E₀₁` and `1 ↦ E₁₀` in
`Matrix (Fin 2) (Fin 2) ℤ`. -/
def commutatorMatrixVal : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then 1 else 0
  | 1 => Matrix.of fun r c ↦ if r = 1 ∧ c = 0 then 1 else 0

/-- `commutatorABP` evaluates to a nonzero matrix on `Matrix (Fin 2) (Fin 2) ℤ`, witnessing
genuine non-commutativity of ABP evaluation. -/
theorem evalAlgebra_commutatorABP_ne_zero :
    commutatorABP.evalAlgebra commutatorMatrixVal ≠ 0 := by
  intro h
  have hmat := evalAlgebra_commutatorABP commutatorMatrixVal
  rw [h] at hmat
  have h00 := congrFun (congrFun hmat.symm 0) 0
  simp [commutatorMatrixVal, Matrix.sub_apply, Matrix.mul_apply] at h00

/-- Consequently, the universal free-algebra polynomial `commutatorABP.evalFree` is nonzero. -/
theorem evalFree_commutatorABP_ne_zero : commutatorABP.evalFree ≠ 0 := by
  intro h
  apply evalAlgebra_commutatorABP_ne_zero
  rw [← commutatorABP.lift_evalFree commutatorMatrixVal, h, map_zero]

end ConstructionsAndWitnesses

/-- The forward path equivalence forgets the endpoint proofs and retains the chosen vertices. -/
theorem stPathEquivPi_apply {R : Type u} [CommSemiring R] {X : Type v} {d : ℕ}
    (P : AlgebraicBranchingProgram.{u, v, w} R X d) (γ : P.STPath) :
    P.stPathEquivPi γ = γ.val := by
  rfl

/-- The inverse path equivalence retains the chosen vertices, with the unique endpoints supplied. -/
theorem stPathEquivPi_symm_val {R : Type u} [CommSemiring R] {X : Type v} {d : ℕ}
    (P : AlgebraicBranchingProgram.{u, v, w} R X d) (f : ∀ i : Fin (d + 1), P.Vertex i) :
    (P.stPathEquivPi.symm f).val = f := by
  rfl

end AlgebraicBranchingProgram

end Computability
