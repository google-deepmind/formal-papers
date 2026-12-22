module

public import PaperLib.Computability.Circuit.AlgebraicFormula

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Commutative Algebraic Branching Programs, Path Semantics, and Bilinear Lower Bounds

This module develops commutative algebraic branching programs (`PaperLib.AlgebraicBranchingProgram`)
over coefficient semirings `F` and variable types `σ`: finite directed acyclic graphs with a
designated in-degree-zero source vertex, a designated out-degree-zero sink vertex, affine forms
(`PaperLib.AffineForm`) on directed edges, edge-count size (`edgeSize`), dynamic-programming and
explicit source-to-sink path-sum semantics (`toMvPolynomial`, `toMvPolynomial_eq_sum_stPaths`),
structural combinators (`zero`, `ofAffine`, `ofConst`, `ofVar`, `smul`, `rename`, `partialEval`,
`mul`, `add`, `sumFin`, `ofFormula`), and a determinant-based bilinear-rank edge lower bound
(`bilinearIdentity_le_two_mul_edgeSize`) under standard Lean axioms.

## Main definitions

- `PaperLib.AffineForm`: affine linear forms `c₀ + ∑ x, c_x X_x` labeling ABP edges.
- `PaperLib.AlgebraicBranchingProgram`: topologically ordered directed acyclic ABPs with designated
  source, designated sink, forward edge set `edges`, and edge-count measure `edgeSize`.
- `PaperLib.AlgebraicBranchingProgram.stPaths`, `PaperLib.AlgebraicBranchingProgram.pathWeight`:
  explicit directed `source`-to-`sink` paths and path product weights.
- `PaperLib.AlgebraicBranchingProgram.add`, `PaperLib.AlgebraicBranchingProgram.mul`,
  `PaperLib.AlgebraicBranchingProgram.sumFin`, `PaperLib.AlgebraicBranchingProgram.ofFormula`:
  parallel sum, series product, finite sums, and formula compilation.

## Main results

- `PaperLib.AlgebraicBranchingProgram.toMvPolynomial_eq_sum_stPaths`,
  `PaperLib.AlgebraicBranchingProgram.eval_toMvPolynomial`,
  `PaperLib.AlgebraicBranchingProgram.totalDegree_toMvPolynomial_le_edgeSize`: equivalence between
  topological evaluation and sum-over-paths semantics, evaluation soundness, and degree bound.
- `PaperLib.AlgebraicBranchingProgram.edgeSize_add_le`,
  `PaperLib.AlgebraicBranchingProgram.edgeSize_mul_le`,
  `PaperLib.AlgebraicBranchingProgram.edgeSize_ofFormula_le`: additive edge bounds and
  edge-preserving simulation of algebraic formulas.
- `PaperLib.AlgebraicBranchingProgram.bilinearIdentity_le_two_mul_edgeSize`: any ABP over a
  nontrivial commutative ring whose mixed degree-2 coefficients on `X_{2i} X_{2j+1}` form the
  `m × m` identity matrix satisfies `m ≤ 2 * B.edgeSize`.

## References

* N. Nisan, *Lower bounds for non-commutative computation*, in Proc. 23rd Annual ACM Symposium on
  Theory of Computing (STOC), pp. 410–418, 1991, `doi:10.1145/103418.103462`.
* P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der
  mathematischen Wissenschaften 315, Springer, 1997, ISBN `978-3-540-60582-9`,
  `doi:10.1007/978-3-662-03338-8`.
* A. Shpilka, A. Yehudayoff, *Arithmetic circuits: A survey of recent results and open questions*,
  Found. Trends Theor. Comput. Sci. 5(3–4):207–388, 2010, `doi:10.1561/0400000039`.
* Prerona Chatterjee, Mrinal Kumar, Adrian She, Ben Lee Volk, *A Quadratic Lower Bound for
  Algebraic Branching Programs*, doi:10.4230/LIPIcs.CCC.2020.2 (2020) (CC BY 3.0).
-/

public section

namespace PaperLib

/-! ### 1. Affine Edge Labels -/

/-- An affine linear form `c₀ + ∑ x, c_x X_x` over coefficient type `F` and variables `σ`. -/
@[ext]
structure AffineForm (F σ : Type*) [Zero F] where
  /-- Constant term of the affine form. -/
  const : F
  /-- Finitely supported linear variable coefficients. -/
  linear : σ →₀ F

namespace AffineForm
section Basic
variable {F σ τ : Type*}

instance instZero [Zero F] : Zero (AffineForm F σ) := ⟨⟨0, 0⟩⟩

instance instInhabited [Zero F] : Inhabited (AffineForm F σ) := ⟨0⟩

@[simp] theorem zero_const [Zero F] : (0 : AffineForm F σ).const = 0 := by rfl

@[simp] theorem zero_linear [Zero F] : (0 : AffineForm F σ).linear = 0 := by rfl

noncomputable instance instAdd [AddZeroClass F] : Add (AffineForm F σ) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.const + L₂.const, L₁.linear + L₂.linear⟩⟩

@[simp] theorem add_const [AddZeroClass F] (L₁ L₂ : AffineForm F σ) :
    (L₁ + L₂).const = L₁.const + L₂.const := by rfl

@[simp] theorem add_linear [AddZeroClass F] (L₁ L₂ : AffineForm F σ) :
    (L₁ + L₂).linear = L₁.linear + L₂.linear := by rfl

noncomputable instance instSMul [Semiring F] : SMul F (AffineForm F σ) :=
  ⟨fun c L ↦ ⟨c * L.const, L.linear.mapRange (c * ·) (mul_zero c)⟩⟩

/-- Constant affine form `c`. -/
def ofConst [Zero F] (c : F) : AffineForm F σ := ⟨c, 0⟩

/-- Single-variable affine form `X x`. -/
noncomputable def ofVar [Zero F] [One F] (x : σ) : AffineForm F σ := ⟨0, Finsupp.single x 1⟩

/-- Evaluates an affine form `L` at variable assignment `v : σ → F`. -/
def eval [Semiring F] (L : AffineForm F σ) (v : σ → F) : F :=
  L.const + L.linear.sum fun x c ↦ c * v x

/-- Multivariate polynomial `C L.const + ∑ x, C (L.linear x) * X x` denoted by `L`. -/
@[expose]
noncomputable def toMvPolynomial [CommSemiring F] (L : AffineForm F σ) : MvPolynomial σ F :=
  MvPolynomial.C L.const + L.linear.sum fun x c ↦ MvPolynomial.C c * MvPolynomial.X x

/-- Explicit expansion of `(⟨c, lin⟩ : AffineForm F σ).toMvPolynomial`. -/
theorem toMvPolynomial_mk [CommSemiring F] (c : F) (lin : σ →₀ F) :
    (⟨c, lin⟩ : AffineForm F σ).toMvPolynomial =
      MvPolynomial.C c + lin.sum fun x a ↦ MvPolynomial.C a * MvPolynomial.X x := rfl

/-- Evaluating `L.toMvPolynomial` under `MvPolynomial.aeval g` substitutes `g x` for each `X x`. -/
theorem aeval_toMvPolynomial [CommSemiring F] (g : σ → MvPolynomial τ F) (L : AffineForm F σ) :
    MvPolynomial.aeval g L.toMvPolynomial =
      MvPolynomial.C L.const + L.linear.sum fun x c ↦ MvPolynomial.C c * g x := by
  simp [toMvPolynomial, Finsupp.sum, map_sum]

@[simp, grind =] theorem eval_toMvPolynomial [CommSemiring F] (L : AffineForm F σ) (v : σ → F) :
    MvPolynomial.eval v L.toMvPolynomial = L.eval v := by
  simp [toMvPolynomial, eval, Finsupp.sum, map_sum]

@[simp, grind =] theorem toMvPolynomial_zero [CommSemiring F] :
    (0 : AffineForm F σ).toMvPolynomial = 0 := by simp [toMvPolynomial]

@[simp, grind =] theorem toMvPolynomial_ofConst [CommSemiring F] (c : F) :
    (ofConst c : AffineForm F σ).toMvPolynomial = MvPolynomial.C c := by
  simp [ofConst, toMvPolynomial]

@[simp, grind =] theorem toMvPolynomial_ofVar [CommSemiring F] (x : σ) :
    (ofVar x : AffineForm F σ).toMvPolynomial = MvPolynomial.X x := by
  simp [ofVar, toMvPolynomial]

@[simp, grind =] theorem toMvPolynomial_add [CommSemiring F] (L₁ L₂ : AffineForm F σ) :
    (L₁ + L₂).toMvPolynomial = L₁.toMvPolynomial + L₂.toMvPolynomial := by
  simp only [toMvPolynomial, add_const, add_linear, map_add]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
  ring

@[simp, grind =] theorem toMvPolynomial_smul [CommSemiring F] (c : F) (L : AffineForm F σ) :
    (c • L).toMvPolynomial = MvPolynomial.C c * L.toMvPolynomial := by
  change MvPolynomial.C (c * L.const) +
    (L.linear.mapRange (c * ·) (mul_zero c)).sum (fun x a ↦ MvPolynomial.C a * MvPolynomial.X x) =
      MvPolynomial.C c * (MvPolynomial.C L.const +
        L.linear.sum fun x a ↦ MvPolynomial.C a * MvPolynomial.X x)
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp), mul_add, ← MvPolynomial.C_mul]
  simp_rw [Finsupp.sum]
  rw [Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MvPolynomial.C_mul, mul_assoc]

/-- Every affine form has total degree at most `1`. -/
theorem totalDegree_toMvPolynomial_le_one [CommSemiring F] (L : AffineForm F σ) :
    L.toMvPolynomial.totalDegree ≤ 1 := by
  rw [toMvPolynomial, Finsupp.sum]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun x _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- Relabels variables in an affine form along `f : σ → τ`. -/
noncomputable def rename [AddCommMonoid F] (f : σ → τ) (L : AffineForm F σ) : AffineForm F τ :=
  ⟨L.const, L.linear.mapDomain f⟩

@[simp, grind =] theorem toMvPolynomial_rename [CommSemiring F] (f : σ → τ)
    (L : AffineForm F σ) :
    (L.rename f).toMvPolynomial = MvPolynomial.rename f L.toMvPolynomial := by
  simp only [rename, toMvPolynomial, map_add, MvPolynomial.rename_C]
  congr 1
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
  simp_rw [Finsupp.sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- Partially evaluates an affine form along `a : σ → Option F`. -/
noncomputable def partialEval [Semiring F] (a : σ → Option F) (L : AffineForm F σ) :
    AffineForm F σ where
  const := L.const + L.linear.sum fun x c ↦ match a x with | none => 0 | some v => c * v
  linear := Finsupp.onFinset L.linear.support
    (fun x ↦ match a x with | none => L.linear x | some _ => 0)
    (fun x hx ↦ by
      cases hax : a x with
      | none => simp only [hax] at hx; exact Finsupp.mem_support_iff.mpr hx
      | some _ => simp [hax] at hx)

private lemma zero_partialEval [Semiring F] (a : σ → Option F) :
    (0 : AffineForm F σ).partialEval a = 0 := by
  ext x
  · simp [partialEval]
  · simp only [partialEval, zero_linear, Finsupp.onFinset_apply, FunLike.coe_zero, Pi.zero_apply]
    cases a x <;> rfl

@[simp, grind =] theorem toMvPolynomial_partialEval [CommSemiring F] (a : σ → Option F)
    (L : AffineForm F σ) :
    (L.partialEval a).toMvPolynomial =
      MvPolynomial.aeval
        (fun x ↦ match a x with | none => MvPolynomial.X x | some v => MvPolynomial.C v)
        L.toMvPolynomial := by
  have hsupp : ((L.partialEval a).linear.sum fun x c ↦ MvPolynomial.C c * MvPolynomial.X x) =
      ∑ x ∈ L.linear.support,
        (match a x with | none => MvPolynomial.C (L.linear x) * MvPolynomial.X x | some _ => 0)
          := by
    rw [Finsupp.sum_of_support_subset _
      (fun x hx ↦ by dsimp [partialEval] at hx; exact Finsupp.support_onFinset_subset hx)
      _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [partialEval]
    cases a x <;> simp
  rw [toMvPolynomial, hsupp]
  dsimp only [partialEval]
  rw [toMvPolynomial]
  simp_rw [Finsupp.sum]
  simp only [map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_sum, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
  cases a x <;> simp
end Basic

end AffineForm

/-! ### 2. Commutative Algebraic Branching Programs and Path-Sum Semantics -/

/-- A commutative algebraic branching program over `F` and `σ`: a finite topologically ordered
directed acyclic graph on `Fin (internalVerts + 2)` with designated `source = 0` (in-degree `0`),
designated `sink = Fin.last (internalVerts + 1)` (out-degree `0`), forward edge set `edges`, and
affine edge labels `label` vanishing outside `edges`. -/
@[ext]
structure AlgebraicBranchingProgram (F σ : Type*) [Zero F] where
  /-- Number of internal vertices strictly between `source` and `sink`. -/
  internalVerts : ℕ
  /-- Finite set of directed edges in the underlying DAG. -/
  edges : Finset (Fin (internalVerts + 2) × Fin (internalVerts + 2))
  /-- Topological acyclicity and endpoint conditions (`e.1 < e.2`). -/
  isForward : ∀ e ∈ edges, e.1 < e.2
  /-- Affine form labeling each directed edge. -/
  label : (Fin (internalVerts + 2) × Fin (internalVerts + 2)) → AffineForm F σ
  /-- Non-edges carry label `0`. -/
  label_zero_of_notMem : ∀ e ∉ edges, label e = 0

namespace AlgebraicBranchingProgram

section Semantics

variable {F σ : Type*}

/-- Designated starting vertex `0` of an ABP. -/
@[expose]
def source [Zero F] (B : AlgebraicBranchingProgram F σ) : Fin (B.internalVerts + 2) := 0

/-- Designated end vertex `Fin.last (B.internalVerts + 1)` of an ABP. -/
@[expose]
def sink [Zero F] (B : AlgebraicBranchingProgram F σ) : Fin (B.internalVerts + 2) :=
  Fin.last (B.internalVerts + 1)

@[simp] theorem val_sink [Zero F] (B : AlgebraicBranchingProgram F σ) :
    B.sink.val = B.internalVerts + 1 := rfl

/-- Size of an ABP, defined as the number of edges in the underlying graph. -/
@[expose]
def edgeSize [Zero F] (B : AlgebraicBranchingProgram F σ) : ℕ := B.edges.card

/-- Source vertex `B.source` has in-degree zero (`(u, B.source) ∉ B.edges`). -/
theorem inDegree_source_eq_zero [Zero F] (B : AlgebraicBranchingProgram F σ) :
    (B.edges.filter fun e ↦ e.2 = B.source).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hsrc
  have hlt := B.isForward e he
  rw [hsrc, source] at hlt
  exact Fin.not_lt_zero e.1 hlt

/-- Sink vertex `B.sink` has out-degree zero (`(B.sink, v) ∉ B.edges`). -/
theorem outDegree_sink_eq_zero [Zero F] (B : AlgebraicBranchingProgram F σ) :
    (B.edges.filter fun e ↦ e.1 = B.sink).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hsnk
  have hlt := B.isForward e he
  rw [hsnk, sink] at hlt
  exact absurd hlt (not_lt_of_ge (Fin.le_last e.2))

/-- Value computed at vertex `k` of `B` under assignment `v : σ → F`. -/
def nodeVal [Semiring F] (B : AlgebraicBranchingProgram F σ) (v : σ → F)
    (k : Fin (B.internalVerts + 2)) : F :=
  if k.val = 0 then 1
  else ∑ u : Fin k.val,
    B.nodeVal v ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩ *
      (B.label (⟨u.val, Nat.lt_trans u.isLt k.isLt⟩, k)).eval v
termination_by k.val

private lemma nodeVal_eq [Semiring F] (B : AlgebraicBranchingProgram F σ) (v : σ → F)
    (k : Fin (B.internalVerts + 2)) :
    B.nodeVal v k =
      if k.val = 0 then 1
      else ∑ u : Fin k.val,
        B.nodeVal v ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩ *
          (B.label (⟨u.val, Nat.lt_trans u.isLt k.isLt⟩, k)).eval v := by
  rw [nodeVal]

/-- Output value computed at `B.sink` under assignment `v : σ → F`. -/
def eval [Semiring F] (B : AlgebraicBranchingProgram F σ) (v : σ → F) : F :=
  B.nodeVal v B.sink

/-- Multivariate polynomial computed from `B.source` to vertex `k`. -/
noncomputable def nodePoly [CommSemiring F] (B : AlgebraicBranchingProgram F σ)
    (k : Fin (B.internalVerts + 2)) : MvPolynomial σ F :=
  if k.val = 0 then 1
  else ∑ u : Fin k.val,
    B.nodePoly ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩ *
      (B.label (⟨u.val, Nat.lt_trans u.isLt k.isLt⟩, k)).toMvPolynomial
termination_by k.val

/-- Unfolding recurrence for `nodePoly` at vertex `k`. -/
theorem nodePoly_eq [CommSemiring F] (B : AlgebraicBranchingProgram F σ)
    (k : Fin (B.internalVerts + 2)) :
    B.nodePoly k =
      if k.val = 0 then 1
      else ∑ u : Fin k.val,
        B.nodePoly ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩ *
          (B.label (⟨u.val, Nat.lt_trans u.isLt k.isLt⟩, k)).toMvPolynomial := by
  rw [nodePoly]

/-- Multivariate polynomial computed by `B` at `B.sink`. -/
@[expose] noncomputable def toMvPolynomial [CommSemiring F] (B : AlgebraicBranchingProgram F σ) :
    MvPolynomial σ F := B.nodePoly B.sink

@[simp, grind =] theorem eval_nodePoly [CommSemiring F] (B : AlgebraicBranchingProgram F σ)
    (v : σ → F) (k : Fin (B.internalVerts + 2)) :
    MvPolynomial.eval v (B.nodePoly k) = B.nodeVal v k := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn; rw [nodePoly_eq, nodeVal_eq]
    split_ifs with h0
    · simp
    · simp only [map_sum, map_mul, AffineForm.eval_toMvPolynomial]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ih u.val u.isLt ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩ rfl]

@[simp, grind =] theorem eval_toMvPolynomial [CommSemiring F] (B : AlgebraicBranchingProgram F σ)
    (v : σ → F) : MvPolynomial.eval v B.toMvPolynomial = B.eval v :=
  B.eval_nodePoly v B.sink

/-- Finite set of directed paths in `B.edges` from `B.source` to vertex `k`, represented as
vertex lists `[v₀, v₁, …, v_r]`. -/
def pathsTo [Zero F] (B : AlgebraicBranchingProgram F σ)
    (k : Fin (B.internalVerts + 2)) : Finset (List (Fin (B.internalVerts + 2))) :=
  if k.val = 0 then {[0]}
  else
    ((Finset.univ : Finset (Fin k.val)).filter fun u ↦
      (⟨u.val, Nat.lt_trans u.isLt k.isLt⟩, k) ∈ B.edges).biUnion fun u ↦
      (B.pathsTo ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩).map
        ⟨fun p ↦ p ++ [k], fun _ _ h ↦ List.append_inj_left' h rfl⟩
termination_by k.val

private lemma pathsTo_eq [Zero F] (B : AlgebraicBranchingProgram F σ)
    (k : Fin (B.internalVerts + 2)) :
    B.pathsTo k =
      if k.val = 0 then {[0]}
      else
        ((Finset.univ : Finset (Fin k.val)).filter fun u ↦
          (⟨u.val, Nat.lt_trans u.isLt k.isLt⟩, k) ∈ B.edges).biUnion fun u ↦
          (B.pathsTo ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩).map
            ⟨fun p ↦ p ++ [k], fun _ _ h ↦ List.append_inj_left' h rfl⟩ := by
  rw [pathsTo]

/-- Finite set of all directed paths in `B.edges` from `B.source` to `B.sink`. -/
def stPaths [Zero F] (B : AlgebraicBranchingProgram F σ) :
    Finset (List (Fin (B.internalVerts + 2))) :=
  B.pathsTo B.sink

/-- Product of affine edge polynomials along consecutive edges of a vertex list `p`. -/
noncomputable def pathWeight [CommSemiring F] (B : AlgebraicBranchingProgram F σ) :
    List (Fin (B.internalVerts + 2)) → MvPolynomial σ F
  | [] | [_] => 1
  | u :: v :: rest => (B.label (u, v)).toMvPolynomial * B.pathWeight (v :: rest)

private lemma ne_nil_and_last_of_mem_pathsTo [Zero F] (B : AlgebraicBranchingProgram F σ) :
    ∀ (k : Fin (B.internalVerts + 2)) {p : List (Fin (B.internalVerts + 2))},
      p ∈ B.pathsTo k → ∃ init, p = init ++ [k] := by
  intro k
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn; intro p hp; rw [pathsTo_eq] at hp
    split_ifs at hp with h0
    · rw [Finset.mem_singleton] at hp; subst hp
      have hk0 : k = 0 := Fin.ext h0
      subst hk0; exact ⟨[], rfl⟩
    · rcases Finset.mem_biUnion.mp hp with ⟨u, _, hpu⟩
      rcases Finset.mem_map.mp hpu with ⟨q, _, rfl⟩
      exact ⟨q, rfl⟩

private lemma pathWeight_append_edge [CommSemiring F] (B : AlgebraicBranchingProgram F σ) :
    ∀ (init : List (Fin (B.internalVerts + 2))) (u k : Fin (B.internalVerts + 2)),
      B.pathWeight (init ++ [u, k]) =
        B.pathWeight (init ++ [u]) * (B.label (u, k)).toMvPolynomial
  | [], u, k => by simp [pathWeight]
  | [x], u, k => by simp [pathWeight]
  | x :: y :: rest, u, k => by
    change (B.label (x, y)).toMvPolynomial * B.pathWeight ((y :: rest) ++ [u, k]) =
      ((B.label (x, y)).toMvPolynomial * B.pathWeight ((y :: rest) ++ [u])) *
        (B.label (u, k)).toMvPolynomial
    rw [pathWeight_append_edge B (y :: rest) u k, mul_assoc]

/-- Sum of `pathWeight` over `B.pathsTo k` coincides with `B.nodePoly k`. -/
theorem sum_pathsTo_pathWeight_eq_nodePoly [CommSemiring F] (B : AlgebraicBranchingProgram F σ)
    (k : Fin (B.internalVerts + 2)) :
    ∑ p ∈ B.pathsTo k, B.pathWeight p = B.nodePoly k := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn; rw [pathsTo_eq, nodePoly_eq]
    split_ifs with h0
    · simp [pathWeight]
    · set S := (Finset.univ : Finset (Fin k.val)).filter fun u ↦
        (⟨u.val, Nat.lt_trans u.isLt k.isLt⟩, k) ∈ B.edges
      have hdisj : Set.PairwiseDisjoint (↑S) fun u : Fin k.val ↦
          (B.pathsTo ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩).map
            ⟨fun p ↦ p ++ [k], fun _ _ h ↦ List.append_inj_left' h rfl⟩ := by
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
        rcases Finset.mem_map.mp hp₂ with ⟨q₂, hq₂, heq⟩
        have hqeq : q₁ = q₂ := (List.append_inj_left' heq rfl).symm
        subst hqeq
        rcases B.ne_nil_and_last_of_mem_pathsTo _ hq₁ with ⟨init₁, he₁⟩
        rcases B.ne_nil_and_last_of_mem_pathsTo _ hq₂ with ⟨init₂, he₂⟩
        have hlast := he₁.symm.trans he₂
        have huval : u₁.val = u₂.val :=
          congrArg (Fin.val : Fin (B.internalVerts + 2) → ℕ)
            (List.cons.inj (List.append_inj_right' hlast rfl)).1
        exact hne (Fin.ext huval)
      rw [Finset.sum_biUnion hdisj]
      have hterm : ∀ u ∈ S,
          (∑ p ∈ (B.pathsTo ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩).map
              ⟨fun p ↦ p ++ [k], fun _ _ h ↦ List.append_inj_left' h rfl⟩, B.pathWeight p) =
            B.nodePoly ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩ *
              (B.label (⟨u.val, Nat.lt_trans u.isLt k.isLt⟩, k)).toMvPolynomial := by
        intro u _
        rw [Finset.sum_map, ← ih u.val u.isLt ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩ rfl,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rcases B.ne_nil_and_last_of_mem_pathsTo _ hq with ⟨init, rfl⟩
        change B.pathWeight ((init ++ [⟨u.val, Nat.lt_trans u.isLt k.isLt⟩]) ++ [k]) = _
        simpa using B.pathWeight_append_edge init ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩ k
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [B.label_zero_of_notMem _ hu, AffineForm.toMvPolynomial_zero, mul_zero]

/-- **Path-sum theorem**: `B.toMvPolynomial` equals the sum over all directed `source`-to-`sink`
paths in `B.edges` of the product of affine edge labels along each path. -/
theorem toMvPolynomial_eq_sum_stPaths [CommSemiring F] (B : AlgebraicBranchingProgram F σ) :
    B.toMvPolynomial = ∑ p ∈ B.stPaths, B.pathWeight p :=
  (B.sum_pathsTo_pathWeight_eq_nodePoly B.sink).symm

/-- An ABP with `0` edges computes the `0` polynomial. -/
theorem toMvPolynomial_eq_zero_of_edgeSize_eq_zero [CommSemiring F]
    (B : AlgebraicBranchingProgram F σ) (h0 : B.edgeSize = 0) : B.toMvPolynomial = 0 := by
  have hempty : B.edges = ∅ := Finset.card_eq_zero.mp h0
  rw [toMvPolynomial, nodePoly_eq]
  have hne : B.sink.val ≠ 0 := by simp [sink]
  simp only [hne, ↓reduceIte]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [B.label_zero_of_notMem _ (by simp [hempty]), AffineForm.toMvPolynomial_zero, mul_zero]

private lemma zip_tail_append_two {α : Type*} (init : List α) (u k : α) :
    ((init ++ [u]) ++ [k]).zip ((init ++ [u]) ++ [k]).tail =
      (init ++ [u]).zip (init ++ [u]).tail ++ [(u, k)] := by
  induction init with
  | nil => rfl
  | cons a rest ihr =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons]
      exact congrArg _ ihr

private lemma edgesOfPath_subset_and_nodup [Zero F] (B : AlgebraicBranchingProgram F σ) :
    ∀ (k : Fin (B.internalVerts + 2)) {p : List (Fin (B.internalVerts + 2))},
      p ∈ B.pathsTo k →
        (∀ e ∈ p.zip p.tail, e ∈ B.edges ∧ e.2 ≤ k) ∧ (p.zip p.tail).Nodup := by
  intro k
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn; intro p hp; rw [pathsTo_eq] at hp
    split_ifs at hp with h0
    · rw [Finset.mem_singleton] at hp; subst hp; simp
    · rcases Finset.mem_biUnion.mp hp with ⟨u, huS, hpu⟩
      let uk : Fin (B.internalVerts + 2) := ⟨u.val, Nat.lt_trans u.isLt k.isLt⟩
      have hue : (uk, k) ∈ B.edges := (Finset.mem_filter.mp huS).2
      rcases Finset.mem_map.mp hpu with ⟨q, hq, rfl⟩
      have ihq := ih u.val u.isLt uk rfl hq
      rcases B.ne_nil_and_last_of_mem_pathsTo uk hq with ⟨init, rfl⟩
      let p' : List (Fin (B.internalVerts + 2)) := (init ++ [uk]) ++ [k]
      change (∀ e ∈ p'.zip p'.tail, e ∈ B.edges ∧ e.2 ≤ k) ∧ (p'.zip p'.tail).Nodup
      dsimp only [p']
      rw [zip_tail_append_two init uk k]
      refine ⟨fun e he ↦ ?_, List.nodup_append.mpr ⟨ihq.2, List.nodup_singleton _,
        fun a ha b hb ↦ ?_⟩⟩
      · rcases List.mem_append.mp he with he₁ | he₂
        · exact ⟨(ihq.1 e he₁).1, (ihq.1 e he₁).2.trans (Fin.le_of_lt u.isLt)⟩
        · rw [List.mem_singleton] at he₂; subst he₂; exact ⟨hue, le_rfl⟩
      · rw [List.mem_singleton] at hb; subst hb; rintro rfl
        exact absurd (ihq.1 _ ha).2 (not_le_of_gt u.isLt)

private lemma pathWeight_eq_prod_zip [CommSemiring F] (B : AlgebraicBranchingProgram F σ) :
    ∀ p : List (Fin (B.internalVerts + 2)),
      B.pathWeight p = ((p.zip p.tail).map fun e ↦ (B.label e).toMvPolynomial).prod
  | [] => rfl
  | [_] => by simp [pathWeight]
  | u :: v :: rest => by
    simp only [pathWeight, List.tail_cons, List.zip_cons_cons, List.map_cons, List.prod_cons]
    rw [pathWeight_eq_prod_zip B (v :: rest)]; rfl

/-- The total degree of `B.toMvPolynomial` never exceeds `B.edgeSize`. -/
theorem totalDegree_toMvPolynomial_le_edgeSize [CommSemiring F]
    (B : AlgebraicBranchingProgram F σ) :
    B.toMvPolynomial.totalDegree ≤ B.edgeSize := by
  classical
  rw [B.toMvPolynomial_eq_sum_stPaths]
  refine MvPolynomial.totalDegree_finsetSum_le fun p hp ↦ ?_
  have hpath := B.edgesOfPath_subset_and_nodup B.sink hp
  rw [B.pathWeight_eq_prod_zip p]
  have hlen : (p.zip p.tail).length ≤ B.edges.card := by
    rw [← List.toFinset_card_of_nodup hpath.2]
    exact Finset.card_le_card fun e he ↦ (hpath.1 e (List.mem_toFinset.mp he)).1
  have hprod : ∀ L : List (Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2)),
      ((L.map fun e ↦ (B.label e).toMvPolynomial).prod).totalDegree ≤ L.length := by
    intro L; induction L with
    | nil => simp
    | cons e rest ihr =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have h1 := (B.label e).totalDegree_toMvPolynomial_le_one
      have h2 := MvPolynomial.totalDegree_mul (B.label e).toMvPolynomial
        ((rest.map fun e ↦ (B.label e).toMvPolynomial).prod)
      omega
  exact (hprod _).trans hlen

end Semantics

/-! ### 3. Combinators and Formula Compilation -/

section Combinators

variable {F σ τ : Type*}

/-- Zero-edge ABP computing `0`. -/
@[expose] def zero [Zero F] : AlgebraicBranchingProgram F σ where
  internalVerts := 0
  edges := ∅
  isForward _ h := absurd h (Finset.notMem_empty _)
  label _ := 0
  label_zero_of_notMem _ _ := rfl

@[simp, grind =] theorem edgeSize_zero [Zero F] :
    (zero : AlgebraicBranchingProgram F σ).edgeSize = 0 := by rfl

@[simp, grind =] theorem toMvPolynomial_zero [CommSemiring F] :
    (zero : AlgebraicBranchingProgram F σ).toMvPolynomial = 0 := by
  exact toMvPolynomial_eq_zero_of_edgeSize_eq_zero zero rfl

/-- Single-edge ABP computing an affine form `L` (`0` edges when `L = 0`, `1` edge otherwise). -/
noncomputable def ofAffine [Zero F] (L : AffineForm F σ) : AlgebraicBranchingProgram F σ where
  internalVerts := 0
  edges := @ite _ (L = 0) (Classical.propDecidable _) ∅ {(0, 1)}
  isForward e he := by
    classical
    dsimp at he
    split_ifs at he with hL
    · exact absurd he (Finset.notMem_empty _)
    · rw [Finset.mem_singleton] at he; subst he; decide
  label e := if e = (0, 1) then L else 0
  label_zero_of_notMem e he := by
    classical
    dsimp at he
    split_ifs with heq
    · subst heq; split_ifs at he with hL <;> simp at he; exact hL
    · rfl

/-- `ofAffine L` uses at most `1` edge. -/
theorem edgeSize_ofAffine_le [Zero F] (L : AffineForm F σ) :
    (ofAffine L).edgeSize ≤ 1 := by
  classical
  dsimp [ofAffine, edgeSize]
  split_ifs <;> simp

@[simp, grind =] theorem toMvPolynomial_ofAffine [CommSemiring F] (L : AffineForm F σ) :
    (ofAffine L).toMvPolynomial = L.toMvPolynomial := by
  have ha_lt {n : ℕ} (hn : n < 2) : n < (ofAffine L).internalVerts + 2 := hn
  rw [toMvPolynomial, (ofAffine L).nodePoly_eq]
  have hsnk : (ofAffine L).sink.val ≠ 0 := by dsimp [ofAffine, sink, Fin.last]; omega
  rw [ite_eq_right hsnk]
  change ∑ u : Fin 1, (ofAffine L).nodePoly ⟨u.val, ha_lt (by omega)⟩ *
    ((ofAffine L).label (⟨u.val, ha_lt (by omega)⟩, (ofAffine L).sink)).toMvPolynomial = _
  rw [Fin.sum_univ_one]
  have h0 : (ofAffine L).nodePoly ⟨0, ha_lt (by omega)⟩ = 1 := by
    rw [(ofAffine L).nodePoly_eq]; rfl
  have hlbl : (ofAffine L).label (⟨0, ha_lt (by omega)⟩, (ofAffine L).sink) = L := by rfl
  simp only [Fin.val_zero, h0, one_mul, hlbl]

/-- Single-edge ABP computing constant `c : F`. -/
noncomputable def ofConst [Zero F] (c : F) : AlgebraicBranchingProgram F σ :=
  ofAffine (AffineForm.ofConst c)

/-- `ofConst c` uses at most `1` edge. -/
theorem edgeSize_ofConst_le [Zero F] (c : F) :
    (ofConst c : AlgebraicBranchingProgram F σ).edgeSize ≤ 1 :=
  edgeSize_ofAffine_le _

@[simp, grind =] theorem toMvPolynomial_ofConst [CommSemiring F] (c : F) :
    (ofConst c : AlgebraicBranchingProgram F σ).toMvPolynomial = MvPolynomial.C c := by
  simp [ofConst]

/-- Single-edge ABP computing variable `X x`. -/
noncomputable def ofVar [Zero F] [One F] (x : σ) : AlgebraicBranchingProgram F σ :=
  ofAffine (AffineForm.ofVar x)

/-- `ofVar x` uses at most `1` edge. -/
theorem edgeSize_ofVar_le [Zero F] [One F] (x : σ) :
    (ofVar x : AlgebraicBranchingProgram F σ).edgeSize ≤ 1 :=
  edgeSize_ofAffine_le _

@[simp, grind =] theorem toMvPolynomial_ofVar [CommSemiring F] (x : σ) :
    (ofVar x : AlgebraicBranchingProgram F σ).toMvPolynomial = MvPolynomial.X x := by
  simp [ofVar]

/-- Scales all outgoing edges from `source` by `c : F`, without increasing `edgeSize`. -/
noncomputable def smul [Semiring F] (c : F) (B : AlgebraicBranchingProgram F σ) :
    AlgebraicBranchingProgram F σ where
  internalVerts := B.internalVerts
  edges := by
    classical
    exact B.edges.filter fun e ↦ (if e.1.val = 0 then c • B.label e else B.label e) ≠ 0
  isForward e he := by
    classical
    exact B.isForward e (Finset.mem_filter.mp he).1
  label e := if e.1.val = 0 then c • B.label e else B.label e
  label_zero_of_notMem e he := by
    classical
    by_cases hmem : e ∈ B.edges
    · simp only [Finset.mem_filter, hmem, true_and, not_not] at he; exact he
    · rw [B.label_zero_of_notMem e hmem]
      split_ifs
      · change (⟨c * 0, _⟩ : AffineForm F σ) = ⟨0, 0⟩; ext <;> simp
      · rfl

/-- `B.smul c` never increases `edgeSize`. -/
theorem edgeSize_smul_le [Semiring F] (c : F) (B : AlgebraicBranchingProgram F σ) :
    (B.smul c).edgeSize ≤ B.edgeSize := by
  classical
  dsimp [smul, edgeSize]
  exact Finset.card_filter_le _ _

@[simp, grind =] theorem toMvPolynomial_smul [CommSemiring F] (c : F)
    (B : AlgebraicBranchingProgram F σ) :
    (B.smul c).toMvPolynomial = MvPolynomial.C c * B.toMvPolynomial := by
  have hs_lt {n : ℕ} (hn : n < B.internalVerts + 2) : n < (B.smul c).internalVerts + 2 := hn
  suffices ∀ (n : ℕ) (hn : n < B.internalVerts + 2), n ≠ 0 →
      (B.smul c).nodePoly ⟨n, hs_lt hn⟩ = MvPolynomial.C c * B.nodePoly ⟨n, hn⟩ from
    this (B.internalVerts + 1) (by omega) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hk0
    rw [(B.smul c).nodePoly_eq, B.nodePoly_eq]
    dsimp only []; simp only [hk0, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu_lt : u.val < B.internalVerts + 2 := Nat.lt_trans u.isLt hn
    by_cases hu0 : u.val = 0
    · have h0 : (B.smul c).nodePoly ⟨u.val, hs_lt hu_lt⟩ = 1 := by
        rw [(B.smul c).nodePoly_eq]; simp [hu0]
      have h0' : B.nodePoly ⟨u.val, hu_lt⟩ = 1 := by rw [B.nodePoly_eq]; simp [hu0]
      rw [h0, h0', one_mul, one_mul]
      dsimp [smul]; simp [hu0]
    · rw [ih u.val u.isLt hu_lt hu0]
      dsimp [smul]; simp [hu0, mul_assoc]

/-- Relabels variables along `f : σ → τ` without increasing `edgeSize`. -/
noncomputable def rename [AddCommMonoid F] (f : σ → τ) (B : AlgebraicBranchingProgram F σ) :
    AlgebraicBranchingProgram F τ where
  internalVerts := B.internalVerts
  edges := by classical exact B.edges.filter fun e ↦ (B.label e).rename f ≠ 0
  isForward e he := by
    classical
    exact B.isForward e (Finset.mem_filter.mp he).1
  label e := (B.label e).rename f
  label_zero_of_notMem e he := by
    classical
    by_cases hmem : e ∈ B.edges
    · simp only [Finset.mem_filter, hmem, true_and, not_not] at he; exact he
    · rw [B.label_zero_of_notMem e hmem]; ext <;> simp [AffineForm.rename]

/-- `B.rename f` never increases `edgeSize`. -/
theorem edgeSize_rename_le [AddCommMonoid F] (f : σ → τ) (B : AlgebraicBranchingProgram F σ) :
    (B.rename f).edgeSize ≤ B.edgeSize := by
  classical
  dsimp [rename, edgeSize]
  exact Finset.card_filter_le _ _

@[simp, grind =] theorem toMvPolynomial_rename [CommSemiring F] (f : σ → τ)
    (B : AlgebraicBranchingProgram F σ) :
    (B.rename f).toMvPolynomial = MvPolynomial.rename f B.toMvPolynomial := by
  have hr_lt {n : ℕ} (hn : n < B.internalVerts + 2) : n < (B.rename f).internalVerts + 2 := hn
  suffices ∀ (n : ℕ) (hn : n < B.internalVerts + 2),
      (B.rename f).nodePoly ⟨n, hr_lt hn⟩ = MvPolynomial.rename f (B.nodePoly ⟨n, hn⟩) from
    this (B.internalVerts + 1) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; rw [(B.rename f).nodePoly_eq, B.nodePoly_eq]
    dsimp only []; split_ifs with h0
    · simp
    · simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ih u.val u.isLt (Nat.lt_trans u.isLt hn)]
      congr 1
      exact AffineForm.toMvPolynomial_rename f _

/-- Partially evaluates variables along `a : σ → Option F` without increasing `edgeSize`. -/
noncomputable def partialEval [Semiring F] (a : σ → Option F) (B : AlgebraicBranchingProgram F σ) :
    AlgebraicBranchingProgram F σ where
  internalVerts := B.internalVerts
  edges := by classical exact B.edges.filter fun e ↦ (B.label e).partialEval a ≠ 0
  isForward e he := by
    classical
    exact B.isForward e (Finset.mem_filter.mp he).1
  label e := (B.label e).partialEval a
  label_zero_of_notMem e he := by
    classical
    by_cases hmem : e ∈ B.edges
    · simp only [Finset.mem_filter, hmem, true_and, not_not] at he; exact he
    · rw [B.label_zero_of_notMem e hmem, AffineForm.zero_partialEval]

/-- `B.partialEval a` never increases `edgeSize`. -/
theorem edgeSize_partialEval_le [Semiring F] (a : σ → Option F)
    (B : AlgebraicBranchingProgram F σ) :
    (B.partialEval a).edgeSize ≤ B.edgeSize := by
  classical
  dsimp [partialEval, edgeSize]
  exact Finset.card_filter_le _ _

@[simp, grind =] theorem toMvPolynomial_partialEval [CommSemiring F] (a : σ → Option F)
    (B : AlgebraicBranchingProgram F σ) :
    (B.partialEval a).toMvPolynomial =
      MvPolynomial.aeval
        (fun x ↦ match a x with | none => MvPolynomial.X x | some v => MvPolynomial.C v)
        B.toMvPolynomial := by
  have hp_lt {n : ℕ} (hn : n < B.internalVerts + 2) : n < (B.partialEval a).internalVerts + 2 := hn
  suffices ∀ (n : ℕ) (hn : n < B.internalVerts + 2),
      (B.partialEval a).nodePoly ⟨n, hp_lt hn⟩ =
        MvPolynomial.aeval
          (fun x ↦ match a x with | none => MvPolynomial.X x | some v => MvPolynomial.C v)
          (B.nodePoly ⟨n, hn⟩) from this (B.internalVerts + 1) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; rw [(B.partialEval a).nodePoly_eq, B.nodePoly_eq]
    dsimp only []; split_ifs with h0
    · simp
    · simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ih u.val u.isLt (Nat.lt_trans u.isLt hn)]
      congr 1
      exact AffineForm.toMvPolynomial_partialEval a _

private def mkEmb {α β : Type*} (f : α → β) (hf : ∀ x y, f x = f y → x = y) : α ↪ β :=
  ⟨f, hf⟩

private lemma mkEmb_prodMap_apply {α β γ δ : Type*} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (g : γ → δ) (hg : ∀ x y, g x = g y → x = y) (p : α × γ) :
    ((mkEmb f hf).prodMap (mkEmb g hg)) p = (f p.1, g p.2) := rfl

/-- Series product of `B₁` and `B₂`, identifying `B₁.sink` with `B₂.source`. -/
def mul [Zero F] (B₁ B₂ : AlgebraicBranchingProgram F σ) : AlgebraicBranchingProgram F σ :=
  let emb₁ : Fin (B₁.internalVerts + 2) ↪ Fin (B₁.internalVerts + B₂.internalVerts + 1 + 2) :=
    mkEmb (fun x ↦ ⟨x.val, by omega⟩) (fun _ _ h ↦ Fin.ext (by injection h))
  let emb₂ : Fin (B₂.internalVerts + 2) ↪ Fin (B₁.internalVerts + B₂.internalVerts + 1 + 2) :=
    mkEmb (fun y ↦ ⟨B₁.internalVerts + 1 + y.val, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by injection h with h; omega))
  { internalVerts := B₁.internalVerts + B₂.internalVerts + 1
    edges := B₁.edges.map (emb₁.prodMap emb₁) ∪ B₂.edges.map (emb₂.prodMap emb₂)
    isForward := fun e he ↦ by
      rcases Finset.mem_union.mp he with he₁ | he₂
      · rcases Finset.mem_map.mp he₁ with ⟨⟨u, v⟩, huv, rfl⟩
        exact B₁.isForward (u, v) huv
      · rcases Finset.mem_map.mp he₂ with ⟨⟨u, v⟩, huv, rfl⟩
        have hlt := B₂.isForward (u, v) huv
        rw [Fin.lt_def] at hlt ⊢; dsimp at hlt
        dsimp only [emb₂]; rw [mkEmb_prodMap_apply]; dsimp; omega
    label := fun e ↦
      if h₁ : e.1.val < B₁.internalVerts + 2 ∧ e.2.val < B₁.internalVerts + 2 then
        B₁.label (⟨e.1.val, h₁.1⟩, ⟨e.2.val, h₁.2⟩)
      else if h₂ : B₁.internalVerts + 1 ≤ e.1.val ∧ B₁.internalVerts + 1 ≤ e.2.val then
        B₂.label (⟨e.1.val - (B₁.internalVerts + 1), by have := e.1.isLt; omega⟩,
          ⟨e.2.val - (B₁.internalVerts + 1), by have := e.2.isLt; omega⟩)
      else 0
    label_zero_of_notMem := fun e he ↦ by
      simp only [Finset.mem_union, not_or] at he
      split_ifs with h₁ h₂
      · refine B₁.label_zero_of_notMem _ fun hm ↦ he.1 ?_
        exact Finset.mem_map.mpr ⟨(⟨e.1.val, h₁.1⟩, ⟨e.2.val, h₁.2⟩), hm, by ext <;> rfl⟩
      · refine B₂.label_zero_of_notMem _ fun hm ↦ he.2 ?_
        have := e.1.isLt; have := e.2.isLt
        refine Finset.mem_map.mpr ⟨(⟨e.1.val - (B₁.internalVerts + 1), by omega⟩,
          ⟨e.2.val - (B₁.internalVerts + 1), by omega⟩), hm, ?_⟩
        dsimp only [emb₂]; rw [mkEmb_prodMap_apply]; ext <;> dsimp <;> omega
      · rfl }

/-- Series product uses at most `B₁.edgeSize + B₂.edgeSize` edges. -/
theorem edgeSize_mul_le [Zero F] (B₁ B₂ : AlgebraicBranchingProgram F σ) :
    (B₁.mul B₂).edgeSize ≤ B₁.edgeSize + B₂.edgeSize := by
  dsimp [mul, edgeSize]
  exact (Finset.card_union_le _ _).trans (by simp)

private lemma label_mul [Zero F] (B₁ B₂ : AlgebraicBranchingProgram F σ) {a b : ℕ}
    (ha : a < (B₁.mul B₂).internalVerts + 2) (hb : b < (B₁.mul B₂).internalVerts + 2) :
    (B₁.mul B₂).label (⟨a, ha⟩, ⟨b, hb⟩) =
      if h₁ : a < B₁.internalVerts + 2 ∧ b < B₁.internalVerts + 2 then
        B₁.label (⟨a, h₁.1⟩, ⟨b, h₁.2⟩)
      else if h₂ : B₁.internalVerts + 1 ≤ a ∧ B₁.internalVerts + 1 ≤ b then
        B₂.label (⟨a - (B₁.internalVerts + 1), by dsimp [mul] at ha; omega⟩,
          ⟨b - (B₁.internalVerts + 1), by dsimp [mul] at hb; omega⟩)
      else 0 := rfl

@[simp, grind =] theorem toMvPolynomial_mul [CommSemiring F]
    (B₁ B₂ : AlgebraicBranchingProgram F σ) :
    (B₁.mul B₂).toMvPolynomial = B₁.toMvPolynomial * B₂.toMvPolynomial := by
  have hm_lt {x : ℕ} (hx : x < B₁.internalVerts + B₂.internalVerts + 3) :
      x < (B₁.mul B₂).internalVerts + 2 := by dsimp [mul]; omega
  have hleft : ∀ (n : ℕ) (hn : n < B₁.internalVerts + 2),
      (B₁.mul B₂).nodePoly ⟨n, hm_lt (by omega)⟩ = B₁.nodePoly ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn; rw [(B₁.mul B₂).nodePoly_eq, B₁.nodePoly_eq]
      dsimp only []; split_ifs with h0
      · rfl
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ih u.val u.isLt (Nat.lt_trans u.isLt hn)]
        have h₁ : u.val < B₁.internalVerts + 2 ∧ n < B₁.internalVerts + 2 :=
          ⟨Nat.lt_trans u.isLt hn, hn⟩
        rw [label_mul, dite_eq_left h₁]
  have hright : ∀ (n : ℕ) (hn : n < B₂.internalVerts + 2),
      (B₁.mul B₂).nodePoly ⟨B₁.internalVerts + 1 + n, hm_lt (by omega)⟩ =
        B₁.toMvPolynomial * B₂.nodePoly ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hk0 : n = 0
      · subst hk0
        have hb₂ : B₂.nodePoly ⟨0, hn⟩ = 1 := by rw [B₂.nodePoly_eq]; simp
        rw [hb₂, mul_one]
        simpa [toMvPolynomial, sink, Fin.last] using hleft (B₁.internalVerts + 1) (by omega)
      · rw [(B₁.mul B₂).nodePoly_eq, ite_eq_right (by dsimp; omega)]
        have hsplit : (∑ u : Fin (B₁.internalVerts + 1 + n),
            (B₁.mul B₂).nodePoly ⟨u.val, hm_lt (by omega)⟩ *
              ((B₁.mul B₂).label
                (⟨u.val, hm_lt (by omega)⟩,
                  ⟨B₁.internalVerts + 1 + n, hm_lt (by omega)⟩)).toMvPolynomial) =
            ∑ w : Fin n,
              (B₁.mul B₂).nodePoly ⟨B₁.internalVerts + 1 + w.val, hm_lt (by omega)⟩ *
                (B₂.label (⟨w.val, Nat.lt_trans w.isLt hn⟩, ⟨n, hn⟩)).toMvPolynomial := by
          rw [Fin.sum_univ_add]
          have hzero : ∑ u : Fin (B₁.internalVerts + 1),
              (B₁.mul B₂).nodePoly
                  ⟨(Fin.castAdd n u).val, hm_lt (by rw [Fin.val_castAdd]; omega)⟩ *
                ((B₁.mul B₂).label
                  (⟨(Fin.castAdd n u).val, hm_lt (by rw [Fin.val_castAdd]; omega)⟩,
                    ⟨B₁.internalVerts + 1 + n, hm_lt (by omega)⟩)).toMvPolynomial = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            have hn1 : ¬ ((Fin.castAdd n u).val < B₁.internalVerts + 2 ∧
                B₁.internalVerts + 1 + n < B₁.internalVerts + 2) := by
              rw [Fin.val_castAdd]; omega
            have hn2 : ¬ (B₁.internalVerts + 1 ≤ (Fin.castAdd n u).val ∧
                B₁.internalVerts + 1 ≤ B₁.internalVerts + 1 + n) := by
              rw [Fin.val_castAdd]; omega
            rw [label_mul, dite_eq_right hn1, dite_eq_right hn2, AffineForm.toMvPolynomial_zero,
              mul_zero]
          rw [hzero, zero_add]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [Fin.val_natAdd]
          congr 2
          have hn1 : ¬ (B₁.internalVerts + 1 + w.val < B₁.internalVerts + 2 ∧
              B₁.internalVerts + 1 + n < B₁.internalVerts + 2) := by omega
          have hn2 : B₁.internalVerts + 1 ≤ B₁.internalVerts + 1 + w.val ∧
              B₁.internalVerts + 1 ≤ B₁.internalVerts + 1 + n := ⟨by omega, by omega⟩
          rw [label_mul, dite_eq_right hn1, dite_eq_left hn2]; congr 1; ext <;> dsimp <;> omega
        rw [hsplit]
        have hrhs : B₂.nodePoly ⟨n, hn⟩ =
            ∑ w : Fin n, B₂.nodePoly ⟨w.val, Nat.lt_trans w.isLt hn⟩ *
              (B₂.label (⟨w.val, Nat.lt_trans w.isLt hn⟩, ⟨n, hn⟩)).toMvPolynomial := by
          rw [B₂.nodePoly_eq, ite_eq_right hk0]
        rw [hrhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [ih w.val w.isLt (Nat.lt_trans w.isLt hn), mul_assoc]
  have hlast := hright (B₂.internalVerts + 1) (by omega)
  have hsnk : (B₁.mul B₂).sink =
    ⟨B₁.internalVerts + 1 + (B₂.internalVerts + 1), hm_lt (by omega)⟩ :=
    Fin.ext (by dsimp [mul, sink, Fin.last]; omega)
  rw [toMvPolynomial, hsnk, hlast]; rfl

/-- Parallel sum of two ABPs `B₁` and `B₂` with shared `source` and coalesced direct `(0, sink)`
edge. -/
noncomputable def add [AddZeroClass F] (B₁ B₂ : AlgebraicBranchingProgram F σ) :
    AlgebraicBranchingProgram F σ :=
  let emb₁ : Fin (B₁.internalVerts + 2) ↪ Fin (B₁.internalVerts + B₂.internalVerts + 2) :=
    mkEmb (fun x ↦ if x.val < B₁.internalVerts + 1 then ⟨x.val, by omega⟩
        else ⟨B₁.internalVerts + B₂.internalVerts + 1, by omega⟩)
      (fun x y h ↦ by
        have := x.isLt; have := y.isLt
        have hv := congrArg Fin.val h
        split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega))
  let emb₂ : Fin (B₂.internalVerts + 2) ↪ Fin (B₁.internalVerts + B₂.internalVerts + 2) :=
    mkEmb (fun y ↦ if y.val = 0 then ⟨0, by omega⟩
      else if y.val < B₂.internalVerts + 1 then ⟨B₁.internalVerts + y.val, by omega⟩
      else ⟨B₁.internalVerts + B₂.internalVerts + 1, by omega⟩)
      (fun x y h ↦ by
        have := x.isLt; have := y.isLt
        have hv := congrArg Fin.val h
        split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega))
  let lbl :
      (Fin (B₁.internalVerts + B₂.internalVerts + 2) ×
        Fin (B₁.internalVerts + B₂.internalVerts + 2)) → AffineForm F σ := fun e ↦
    if e.1.val = 0 ∧ e.2.val = B₁.internalVerts + B₂.internalVerts + 1 then
      B₁.label (0, B₁.sink) + B₂.label (0, B₂.sink)
    else if h₁ : e.1.val < B₁.internalVerts + 1 ∧ e.2.val < B₁.internalVerts + 1 then
      B₁.label (⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩)
    else if h₁s : 0 < e.1.val ∧ e.1.val < B₁.internalVerts + 1 ∧
        e.2.val = B₁.internalVerts + B₂.internalVerts + 1 then
      B₁.label (⟨e.1.val, by omega⟩, B₁.sink)
    else if h₂0 : e.1.val = 0 ∧ B₁.internalVerts + 1 ≤ e.2.val ∧
        e.2.val < B₁.internalVerts + B₂.internalVerts + 1 then
      B₂.label (0, ⟨e.2.val - B₁.internalVerts, by omega⟩)
    else if h₂ : B₁.internalVerts + 1 ≤ e.1.val ∧
        e.1.val < B₁.internalVerts + B₂.internalVerts + 1 ∧
        B₁.internalVerts + 1 ≤ e.2.val ∧
        e.2.val < B₁.internalVerts + B₂.internalVerts + 1 then
      B₂.label (⟨e.1.val - B₁.internalVerts, by omega⟩, ⟨e.2.val - B₁.internalVerts, by omega⟩)
    else if h₂s : B₁.internalVerts + 1 ≤ e.1.val ∧
        e.1.val < B₁.internalVerts + B₂.internalVerts + 1 ∧
        e.2.val = B₁.internalVerts + B₂.internalVerts + 1 then
      B₂.label (⟨e.1.val - B₁.internalVerts, by omega⟩, B₂.sink)
    else 0
  { internalVerts := B₁.internalVerts + B₂.internalVerts
    edges := by
      classical
      exact (B₁.edges.map (emb₁.prodMap emb₁) ∪ B₂.edges.map (emb₂.prodMap emb₂)).filter
        fun e ↦ lbl e ≠ 0
    isForward := fun e he ↦ by
      classical
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with he₁ | he₂
      · rcases Finset.mem_map.mp he₁ with ⟨⟨x, y⟩, hxy, rfl⟩
        have := x.isLt; have := y.isLt; have hlt := B₁.isForward (x, y) hxy
        rw [Fin.lt_def] at hlt ⊢; dsimp at hlt; dsimp only [emb₁]; rw [mkEmb_prodMap_apply]
        dsimp only []; split_ifs <;> dsimp <;> omega
      · rcases Finset.mem_map.mp he₂ with ⟨⟨x, y⟩, hxy, rfl⟩
        have := x.isLt; have := y.isLt; have hlt := B₂.isForward (x, y) hxy
        rw [Fin.lt_def] at hlt ⊢; dsimp at hlt; dsimp only [emb₂]; rw [mkEmb_prodMap_apply]
        dsimp only []; split_ifs <;> dsimp <;> omega
    label := lbl
    label_zero_of_notMem := fun e he ↦ by
      classical
      have := e.1.isLt; have := e.2.isLt
      by_cases hmem : e ∈ B₁.edges.map (emb₁.prodMap emb₁) ∪ B₂.edges.map (emb₂.prodMap emb₂)
      · simp only [Finset.mem_filter, hmem, true_and, not_not] at he; exact he
      · simp only [Finset.mem_union, not_or] at hmem; dsimp only [lbl]
        split_ifs with hdir h₁ h₁s h₂0 h₂ h₂s
        · have hz₁ : B₁.label (0, B₁.sink) = 0 := B₁.label_zero_of_notMem _ fun hm ↦ hmem.1
            (Finset.mem_map.mpr ⟨(0, B₁.sink), hm, by
              dsimp only [emb₁]; rw [mkEmb_prodMap_apply]; ext <;>
                (dsimp only []; split_ifs <;> dsimp [sink, Fin.last] at * <;> omega)⟩)
          have hz₂ : B₂.label (0, B₂.sink) = 0 := B₂.label_zero_of_notMem _ fun hm ↦ hmem.2
            (Finset.mem_map.mpr ⟨(0, B₂.sink), hm, by
              dsimp only [emb₂]; rw [mkEmb_prodMap_apply]; ext <;>
                (dsimp only []; split_ifs <;> dsimp [sink, Fin.last] at * <;> omega)⟩)
          rw [hz₁, hz₂]; ext <;> simp
        · refine B₁.label_zero_of_notMem _ fun hm ↦ hmem.1 (Finset.mem_map.mpr
            ⟨(⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩), hm, by
              dsimp only [emb₁]; rw [mkEmb_prodMap_apply]; ext <;>
                (dsimp only []; split_ifs <;> dsimp; omega)⟩)
        · refine B₁.label_zero_of_notMem _ fun hm ↦ hmem.1 (Finset.mem_map.mpr
            ⟨(⟨e.1.val, by omega⟩, B₁.sink), hm, by
              dsimp only [emb₁]; rw [mkEmb_prodMap_apply]; ext <;>
                (dsimp only []; split_ifs <;> dsimp [sink, Fin.last] at * <;> omega)⟩)
        · refine B₂.label_zero_of_notMem _ fun hm ↦ hmem.2 (Finset.mem_map.mpr
            ⟨(0, ⟨e.2.val - B₁.internalVerts, by omega⟩), hm, by
              dsimp only [emb₂]; rw [mkEmb_prodMap_apply]; ext <;>
                (dsimp only []; split_ifs <;> dsimp at * <;> omega)⟩)
        · refine B₂.label_zero_of_notMem _ fun hm ↦ hmem.2 (Finset.mem_map.mpr
            ⟨(⟨e.1.val - B₁.internalVerts, by omega⟩, ⟨e.2.val - B₁.internalVerts, by omega⟩), hm,
              by dsimp only [emb₂]; rw [mkEmb_prodMap_apply]; ext <;>
                (dsimp only []; split_ifs <;> dsimp <;> omega)⟩)
        · refine B₂.label_zero_of_notMem _ fun hm ↦ hmem.2 (Finset.mem_map.mpr
            ⟨(⟨e.1.val - B₁.internalVerts, by omega⟩, B₂.sink), hm, by
              dsimp only [emb₂]; rw [mkEmb_prodMap_apply]; ext <;>
                (dsimp only []; split_ifs <;> dsimp [sink, Fin.last] at * <;> omega)⟩)
        · rfl }

/-- Parallel sum uses at most `B₁.edgeSize + B₂.edgeSize` edges. -/
theorem edgeSize_add_le [AddZeroClass F] (B₁ B₂ : AlgebraicBranchingProgram F σ) :
    (B₁.add B₂).edgeSize ≤ B₁.edgeSize + B₂.edgeSize := by
  classical
  dsimp [add, edgeSize]
  exact (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (by simp))

private lemma label_add [AddZeroClass F] (B₁ B₂ : AlgebraicBranchingProgram F σ) {a b : ℕ}
    (ha : a < (B₁.add B₂).internalVerts + 2) (hb : b < (B₁.add B₂).internalVerts + 2) :
    (B₁.add B₂).label (⟨a, ha⟩, ⟨b, hb⟩) =
      if a = 0 ∧ b = B₁.internalVerts + B₂.internalVerts + 1 then
        B₁.label (0, B₁.sink) + B₂.label (0, B₂.sink)
      else if h₁ : a < B₁.internalVerts + 1 ∧ b < B₁.internalVerts + 1 then
        B₁.label (⟨a, by omega⟩, ⟨b, by omega⟩)
      else if h₁s : 0 < a ∧ a < B₁.internalVerts + 1 ∧
          b = B₁.internalVerts + B₂.internalVerts + 1 then
        B₁.label (⟨a, by omega⟩, B₁.sink)
      else if h₂0 : a = 0 ∧ B₁.internalVerts + 1 ≤ b ∧
          b < B₁.internalVerts + B₂.internalVerts + 1 then
        B₂.label (0, ⟨b - B₁.internalVerts, by omega⟩)
      else if h₂ : B₁.internalVerts + 1 ≤ a ∧ a < B₁.internalVerts + B₂.internalVerts + 1 ∧
          B₁.internalVerts + 1 ≤ b ∧ b < B₁.internalVerts + B₂.internalVerts + 1 then
        B₂.label (⟨a - B₁.internalVerts, by omega⟩, ⟨b - B₁.internalVerts, by omega⟩)
      else if h₂s : B₁.internalVerts + 1 ≤ a ∧ a < B₁.internalVerts + B₂.internalVerts + 1 ∧
          b = B₁.internalVerts + B₂.internalVerts + 1 then
        B₂.label (⟨a - B₁.internalVerts, by omega⟩, B₂.sink)
      else 0 := rfl

@[simp, grind =] theorem toMvPolynomial_add [CommSemiring F]
    (B₁ B₂ : AlgebraicBranchingProgram F σ) :
    (B₁.add B₂).toMvPolynomial = B₁.toMvPolynomial + B₂.toMvPolynomial := by
  classical
  have ha_lt {x : ℕ} (hx : x < B₁.internalVerts + B₂.internalVerts + 2) :
      x < (B₁.add B₂).internalVerts + 2 := by dsimp [add]; omega
  have hleft : ∀ (n : ℕ) (hn : n < B₁.internalVerts + 1),
      (B₁.add B₂).nodePoly ⟨n, ha_lt (by omega)⟩ = B₁.nodePoly ⟨n, by omega⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn; rw [(B₁.add B₂).nodePoly_eq, B₁.nodePoly_eq]
      dsimp only []; split_ifs with h0
      · rfl
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hult : u.val < B₁.internalVerts + 1 := Nat.lt_trans u.isLt hn
        rw [ih u.val u.isLt hult]
        have hndir : ¬ (u.val = 0 ∧ n = B₁.internalVerts + B₂.internalVerts + 1) := by omega
        have h₁ : u.val < B₁.internalVerts + 1 ∧ n < B₁.internalVerts + 1 := ⟨hult, hn⟩
        rw [label_add, ite_eq_right hndir, dite_eq_left h₁]
  have hright : ∀ (n : ℕ) (hn : n < B₂.internalVerts),
      (B₁.add B₂).nodePoly ⟨B₁.internalVerts + (n + 1), ha_lt (by omega)⟩ =
        B₂.nodePoly ⟨n + 1, by omega⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      rw [(B₁.add B₂).nodePoly_eq, ite_eq_right (by dsimp; omega)]
      have hrhs : B₂.nodePoly ⟨n + 1, by omega⟩ =
          ∑ u : Fin (n + 1), B₂.nodePoly ⟨u.val, by omega⟩ *
            (B₂.label (⟨u.val, by omega⟩, ⟨n + 1, by omega⟩)).toMvPolynomial := by
        rw [B₂.nodePoly_eq, ite_eq_right (by dsimp; omega)]
      rw [hrhs]
      have hsplit : B₁.internalVerts + (n + 1) = (B₁.internalVerts + 1) + n := by omega
      have hsum : (∑ x : Fin (B₁.internalVerts + (n + 1)),
          (B₁.add B₂).nodePoly ⟨x.val, ha_lt (by omega)⟩ *
            ((B₁.add B₂).label (⟨x.val, ha_lt (by omega)⟩,
              ⟨B₁.internalVerts + (n + 1), ha_lt (by omega)⟩)).toMvPolynomial) =
          (∑ x : Fin (B₁.internalVerts + 1),
            (B₁.add B₂).nodePoly ⟨x.val, ha_lt (by omega)⟩ *
              ((B₁.add B₂).label (⟨x.val, ha_lt (by omega)⟩,
                ⟨B₁.internalVerts + (n + 1), ha_lt (by omega)⟩)).toMvPolynomial) +
          (∑ z : Fin n,
            (B₁.add B₂).nodePoly ⟨B₁.internalVerts + 1 + z.val, ha_lt (by omega)⟩ *
              ((B₁.add B₂).label (⟨B₁.internalVerts + 1 + z.val, ha_lt (by omega)⟩,
                ⟨B₁.internalVerts + (n + 1), ha_lt (by omega)⟩)).toMvPolynomial) := by
        rw [← Fin.sum_congr' _ hsplit.symm, Fin.sum_univ_add]
        congr 1
      rw [hsum]
      have h1 : (∑ x : Fin (B₁.internalVerts + 1),
          (B₁.add B₂).nodePoly ⟨x.val, ha_lt (by omega)⟩ *
            ((B₁.add B₂).label (⟨x.val, ha_lt (by omega)⟩,
              ⟨B₁.internalVerts + (n + 1), ha_lt (by omega)⟩)).toMvPolynomial) =
          B₂.nodePoly ⟨0, by omega⟩ * (B₂.label (0, ⟨n + 1, by omega⟩)).toMvPolynomial := by
        rw [Finset.sum_eq_single 0]
        · have hd0 : (B₁.add B₂).nodePoly ⟨0, ha_lt (by omega)⟩ = 1 := by
            rw [(B₁.add B₂).nodePoly_eq]; simp
          have hb0 : B₂.nodePoly ⟨0, by omega⟩ = 1 := by rw [B₂.nodePoly_eq]; simp
          simp only [Fin.val_zero]; rw [hd0, hb0, one_mul, one_mul]
          have hndir : ¬ ((0 : ℕ) = 0 ∧ B₁.internalVerts + (n + 1) =
              B₁.internalVerts + B₂.internalVerts + 1) := by omega
          have hn₁ : ¬ ((0 : ℕ) < B₁.internalVerts + 1 ∧
              B₁.internalVerts + (n + 1) < B₁.internalVerts + 1) := by omega
          have hn₁s : ¬ (0 < (0 : ℕ) ∧ (0 : ℕ) < B₁.internalVerts + 1 ∧
              B₁.internalVerts + (n + 1) = B₁.internalVerts + B₂.internalVerts + 1) := by omega
          have h₂0 : (0 : ℕ) = 0 ∧ B₁.internalVerts + 1 ≤ B₁.internalVerts + (n + 1) ∧
              B₁.internalVerts + (n + 1) < B₁.internalVerts + B₂.internalVerts + 1 :=
            ⟨rfl, by omega, by omega⟩
          rw [label_add, ite_eq_right hndir, dite_eq_right hn₁, dite_eq_right hn₁s,
            dite_eq_left h₂0]
          exact congrArg _ (congrArg B₂.label (Prod.ext rfl (Fin.ext (by dsimp; omega))))
        · intro x _ hx0
          have hxv : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
          clear hx0
          have hl0 : (B₁.add B₂).label
              (⟨x.val, ha_lt (by omega)⟩, ⟨B₁.internalVerts + (n + 1), ha_lt (by omega)⟩) = 0 := by
            rw [label_add]; split_ifs <;> first | rfl | omega
          rw [hl0, AffineForm.toMvPolynomial_zero, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have h2 : (∑ z : Fin n,
          (B₁.add B₂).nodePoly ⟨B₁.internalVerts + 1 + z.val, ha_lt (by omega)⟩ *
            ((B₁.add B₂).label (⟨B₁.internalVerts + 1 + z.val, ha_lt (by omega)⟩,
              ⟨B₁.internalVerts + (n + 1), ha_lt (by omega)⟩)).toMvPolynomial) =
          ∑ z : Fin n, B₂.nodePoly ⟨z.val + 1, by omega⟩ *
            (B₂.label (⟨z.val + 1, by omega⟩, ⟨n + 1, by omega⟩)).toMvPolynomial := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have heq_idx : (⟨B₁.internalVerts + 1 + z.val, ha_lt (by omega)⟩ :
            Fin ((B₁.add B₂).internalVerts + 2)) =
            ⟨B₁.internalVerts + (z.val + 1), ha_lt (by omega)⟩ := Fin.ext (by dsimp; omega)
        rw [heq_idx, ih z.val z.isLt (Nat.lt_trans z.isLt hn)]
        have hndir : ¬ (B₁.internalVerts + (z.val + 1) = 0 ∧
            B₁.internalVerts + (n + 1) = B₁.internalVerts + B₂.internalVerts + 1) := by omega
        have hn₁ : ¬ (B₁.internalVerts + (z.val + 1) < B₁.internalVerts + 1 ∧
            B₁.internalVerts + (n + 1) < B₁.internalVerts + 1) := by omega
        have hn₁s : ¬ (0 < B₁.internalVerts + (z.val + 1) ∧
            B₁.internalVerts + (z.val + 1) < B₁.internalVerts + 1 ∧
            B₁.internalVerts + (n + 1) = B₁.internalVerts + B₂.internalVerts + 1) := by omega
        have hn₂0 : ¬ (B₁.internalVerts + (z.val + 1) = 0 ∧
            B₁.internalVerts + 1 ≤ B₁.internalVerts + (n + 1) ∧
            B₁.internalVerts + (n + 1) < B₁.internalVerts + B₂.internalVerts + 1) := by omega
        have h₂ : B₁.internalVerts + 1 ≤ B₁.internalVerts + (z.val + 1) ∧
            B₁.internalVerts + (z.val + 1) < B₁.internalVerts + B₂.internalVerts + 1 ∧
            B₁.internalVerts + 1 ≤ B₁.internalVerts + (n + 1) ∧
            B₁.internalVerts + (n + 1) < B₁.internalVerts + B₂.internalVerts + 1 :=
          ⟨by omega, by omega, by omega, by omega⟩
        rw [label_add, ite_eq_right hndir, dite_eq_right hn₁, dite_eq_right hn₁s,
          dite_eq_right hn₂0, dite_eq_left h₂]
        exact congrArg _ (congrArg _ (congrArg B₂.label
          (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))))
      rw [h1, h2]; conv_rhs => rw [Fin.sum_univ_succ]
      rfl
  rw [toMvPolynomial, (B₁.add B₂).nodePoly_eq (B₁.add B₂).sink]
  have hsnk_ne : (B₁.add B₂).sink.val ≠ 0 := by dsimp [add, sink, Fin.last]; omega
  rw [ite_eq_right hsnk_ne]
  change (∑ x : Fin (B₁.internalVerts + B₂.internalVerts + 1),
      (B₁.add B₂).nodePoly ⟨x.val, ha_lt (by omega)⟩ *
        ((B₁.add B₂).label (⟨x.val, ha_lt (by omega)⟩,
          ⟨B₁.internalVerts + B₂.internalVerts + 1, ha_lt (by omega)⟩)).toMvPolynomial) = _
  have hsplit : B₁.internalVerts + B₂.internalVerts + 1 =
      (B₁.internalVerts + 1) + B₂.internalVerts := by omega
  have hsum : (∑ x : Fin (B₁.internalVerts + B₂.internalVerts + 1),
      (B₁.add B₂).nodePoly ⟨x.val, ha_lt (by omega)⟩ *
        ((B₁.add B₂).label (⟨x.val, ha_lt (by omega)⟩,
          ⟨B₁.internalVerts + B₂.internalVerts + 1, ha_lt (by omega)⟩)).toMvPolynomial) =
      (∑ x : Fin (B₁.internalVerts + 1),
        (B₁.add B₂).nodePoly ⟨x.val, ha_lt (by omega)⟩ *
          ((B₁.add B₂).label (⟨x.val, ha_lt (by omega)⟩,
            ⟨B₁.internalVerts + B₂.internalVerts + 1, ha_lt (by omega)⟩)).toMvPolynomial) +
      (∑ w : Fin B₂.internalVerts,
        (B₁.add B₂).nodePoly ⟨B₁.internalVerts + 1 + w.val, ha_lt (by omega)⟩ *
          ((B₁.add B₂).label (⟨B₁.internalVerts + 1 + w.val, ha_lt (by omega)⟩,
            ⟨B₁.internalVerts + B₂.internalVerts + 1, ha_lt (by omega)⟩)).toMvPolynomial) := by
    rw [← Fin.sum_congr' _ hsplit.symm, Fin.sum_univ_add]
    congr 1
  rw [hsum]
  have h1 : (∑ x : Fin (B₁.internalVerts + 1),
      (B₁.add B₂).nodePoly ⟨x.val, ha_lt (by omega)⟩ *
        ((B₁.add B₂).label (⟨x.val, ha_lt (by omega)⟩,
          ⟨B₁.internalVerts + B₂.internalVerts + 1, ha_lt (by omega)⟩)).toMvPolynomial) =
      B₁.toMvPolynomial + (B₂.label (0, B₂.sink)).toMvPolynomial := by
    rw [Fin.sum_univ_succ]
    have hd0 : (B₁.add B₂).nodePoly ⟨0, ha_lt (by omega)⟩ = 1 := by
      rw [(B₁.add B₂).nodePoly_eq]; simp
    have hb1_0 : B₁.nodePoly ⟨0, by omega⟩ = 1 := by rw [B₁.nodePoly_eq]; simp
    simp only [Fin.val_zero]
    rw [hd0, one_mul, label_add, ite_eq_left ⟨rfl, rfl⟩, AffineForm.toMvPolynomial_add]
    have hrest : (∑ i : Fin B₁.internalVerts,
        (B₁.add B₂).nodePoly ⟨i.succ.val, ha_lt (by rw [Fin.val_succ]; omega)⟩ *
          ((B₁.add B₂).label (⟨i.succ.val, ha_lt (by rw [Fin.val_succ]; omega)⟩,
            ⟨B₁.internalVerts + B₂.internalVerts + 1, ha_lt (by omega)⟩)).toMvPolynomial) =
        ∑ i : Fin B₁.internalVerts, B₁.nodePoly ⟨i.val + 1, by omega⟩ *
          (B₁.label (⟨i.val + 1, by omega⟩, B₁.sink)).toMvPolynomial := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ]; rw [hleft (i.val + 1) (by omega)]
      have hndir : ¬ (i.val + 1 = 0 ∧ B₁.internalVerts + B₂.internalVerts + 1 =
          B₁.internalVerts + B₂.internalVerts + 1) := by omega
      have hn₁ : ¬ (i.val + 1 < B₁.internalVerts + 1 ∧
          B₁.internalVerts + B₂.internalVerts + 1 < B₁.internalVerts + 1) := by omega
      have h₁s : 0 < i.val + 1 ∧ i.val + 1 < B₁.internalVerts + 1 ∧
          B₁.internalVerts + B₂.internalVerts + 1 =
            B₁.internalVerts + B₂.internalVerts + 1 := ⟨by omega, by omega, rfl⟩
      rw [label_add, ite_eq_right hndir, dite_eq_right hn₁, dite_eq_left h₁s]
    rw [hrest]
    have hb1_tot : B₁.toMvPolynomial = (B₁.label (0, B₁.sink)).toMvPolynomial +
        ∑ i : Fin B₁.internalVerts, B₁.nodePoly ⟨i.val + 1, by omega⟩ *
          (B₁.label (⟨i.val + 1, by omega⟩, B₁.sink)).toMvPolynomial := by
      change B₁.nodePoly ⟨B₁.internalVerts + 1, by omega⟩ = _
      rw [B₁.nodePoly_eq, ite_eq_right (by dsimp; omega), Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, hb1_0, one_mul]; rfl
    rw [hb1_tot]; ring
  have h2 : (∑ w : Fin B₂.internalVerts,
      (B₁.add B₂).nodePoly ⟨B₁.internalVerts + 1 + w.val, ha_lt (by omega)⟩ *
        ((B₁.add B₂).label (⟨B₁.internalVerts + 1 + w.val, ha_lt (by omega)⟩,
          ⟨B₁.internalVerts + B₂.internalVerts + 1, ha_lt (by omega)⟩)).toMvPolynomial) =
      ∑ w : Fin B₂.internalVerts, B₂.nodePoly ⟨w.val + 1, by omega⟩ *
        (B₂.label (⟨w.val + 1, by omega⟩, B₂.sink)).toMvPolynomial := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have heq_idx : (⟨B₁.internalVerts + 1 + w.val, ha_lt (by omega)⟩ :
        Fin ((B₁.add B₂).internalVerts + 2)) =
        ⟨B₁.internalVerts + (w.val + 1), ha_lt (by omega)⟩ := Fin.ext (by dsimp; omega)
    rw [heq_idx, hright w.val w.isLt]
    have hndir : ¬ (B₁.internalVerts + (w.val + 1) = 0 ∧
        B₁.internalVerts + B₂.internalVerts + 1 =
          B₁.internalVerts + B₂.internalVerts + 1) := by omega
    have hn₁ : ¬ (B₁.internalVerts + (w.val + 1) < B₁.internalVerts + 1 ∧
        B₁.internalVerts + B₂.internalVerts + 1 < B₁.internalVerts + 1) := by omega
    have hn₁s : ¬ (0 < B₁.internalVerts + (w.val + 1) ∧
        B₁.internalVerts + (w.val + 1) < B₁.internalVerts + 1 ∧
        B₁.internalVerts + B₂.internalVerts + 1 =
          B₁.internalVerts + B₂.internalVerts + 1) := by omega
    have hn₂0 : ¬ (B₁.internalVerts + (w.val + 1) = 0 ∧
        B₁.internalVerts + 1 ≤ B₁.internalVerts + B₂.internalVerts + 1 ∧
        B₁.internalVerts + B₂.internalVerts + 1 <
          B₁.internalVerts + B₂.internalVerts + 1) := by omega
    have hn₂ : ¬ (B₁.internalVerts + 1 ≤ B₁.internalVerts + (w.val + 1) ∧
        B₁.internalVerts + (w.val + 1) < B₁.internalVerts + B₂.internalVerts + 1 ∧
        B₁.internalVerts + 1 ≤ B₁.internalVerts + B₂.internalVerts + 1 ∧
        B₁.internalVerts + B₂.internalVerts + 1 <
          B₁.internalVerts + B₂.internalVerts + 1) := by omega
    have h₂s : B₁.internalVerts + 1 ≤ B₁.internalVerts + (w.val + 1) ∧
        B₁.internalVerts + (w.val + 1) < B₁.internalVerts + B₂.internalVerts + 1 ∧
        B₁.internalVerts + B₂.internalVerts + 1 =
          B₁.internalVerts + B₂.internalVerts + 1 := ⟨by omega, by omega, rfl⟩
    rw [label_add, ite_eq_right hndir, dite_eq_right hn₁, dite_eq_right hn₁s, dite_eq_right hn₂0,
      dite_eq_right hn₂, dite_eq_left h₂s]
    exact congrArg _ (congrArg _ (congrArg B₂.label (Prod.ext (Fin.ext (by dsimp; omega)) rfl)))
  rw [h1, h2, add_assoc]; congr 1
  have hb2_0 : B₂.nodePoly ⟨0, by omega⟩ = 1 := by rw [B₂.nodePoly_eq]; simp
  have hb2_tot : B₂.toMvPolynomial = (B₂.label (0, B₂.sink)).toMvPolynomial +
      ∑ w : Fin B₂.internalVerts, B₂.nodePoly ⟨w.val + 1, by omega⟩ *
        (B₂.label (⟨w.val + 1, by omega⟩, B₂.sink)).toMvPolynomial := by
    change B₂.nodePoly ⟨B₂.internalVerts + 1, by omega⟩ = _
    rw [B₂.nodePoly_eq, ite_eq_right (by dsimp; omega), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, hb2_0, one_mul]; rfl
  exact hb2_tot.symm

/-- Finite indexed sum of ABPs over `Fin k`. -/
noncomputable def sumFin [AddZeroClass F] :
    {k : ℕ} → (Fin k → AlgebraicBranchingProgram F σ) → AlgebraicBranchingProgram F σ
  | 0, _ => zero
  | 1, Q => Q 0
  | k + 2, Q => (Q 0).add (sumFin fun i : Fin (k + 1) ↦ Q i.succ)

/-- Summing `k` ABPs of edge size `≤ s` uses at most `k * s` edges. -/
theorem edgeSize_sumFin_le [AddZeroClass F] :
    ∀ {k s : ℕ} (Q : Fin k → AlgebraicBranchingProgram F σ),
      (∀ i, (Q i).edgeSize ≤ s) → (sumFin Q).edgeSize ≤ k * s
  | 0, _, _, _ => by simp [sumFin]
  | 1, s, Q, hQ => by simpa [sumFin] using hQ 0
  | k + 2, s, Q, hQ => by
    dsimp only [sumFin]
    refine (edgeSize_add_le _ _).trans ?_
    have h0 := hQ 0
    have hrest := edgeSize_sumFin_le (fun i : Fin (k + 1) ↦ Q i.succ) (fun i ↦ hQ i.succ)
    nlinarith

@[simp, grind =] theorem toMvPolynomial_sumFin [CommSemiring F] :
    ∀ {k : ℕ} (Q : Fin k → AlgebraicBranchingProgram F σ),
      (sumFin Q).toMvPolynomial = ∑ i : Fin k, (Q i).toMvPolynomial
  | 0, _ => by simp [sumFin]
  | 1, _ => by simp [sumFin]
  | k + 2, Q => by
    dsimp only [sumFin]
    rw [toMvPolynomial_add, toMvPolynomial_sumFin (fun i : Fin (k + 1) ↦ Q i.succ)]
    exact (Fin.sum_univ_succ fun i : Fin (k + 2) ↦ (Q i).toMvPolynomial).symm

/-- Compiles any binary algebraic formula `φ` into an ABP computing the same polynomial with edge
size at most `φ.leafSize`. -/
noncomputable def ofFormula [AddZeroClass F] [One F] :
    AlgebraicFormula F σ → AlgebraicBranchingProgram F σ
  | .const c => ofConst c
  | .var x => ofVar x
  | .add φ₁ φ₂ => (ofFormula φ₁).add (ofFormula φ₂)
  | .mul φ₁ φ₂ => (ofFormula φ₁).mul (ofFormula φ₂)

/-- `ofFormula φ` uses at most `φ.leafSize` edges. -/
theorem edgeSize_ofFormula_le [AddZeroClass F] [One F] (φ : AlgebraicFormula F σ) :
    (ofFormula φ).edgeSize ≤ φ.leafSize := by
  induction φ with
  | const c => unfold ofFormula; exact edgeSize_ofConst_le c
  | var x => unfold ofFormula; exact edgeSize_ofVar_le x
  | add _ _ ih₁ ih₂ => unfold ofFormula; exact (edgeSize_add_le _ _).trans (Nat.add_le_add ih₁ ih₂)
  | mul _ _ ih₁ ih₂ => unfold ofFormula; exact (edgeSize_mul_le _ _).trans (Nat.add_le_add ih₁ ih₂)

@[simp, grind =] theorem toMvPolynomial_ofFormula [CommSemiring F] (φ : AlgebraicFormula F σ) :
    (ofFormula φ).toMvPolynomial = φ.toMvPolynomial := by
  induction φ with
  | const c => simp [ofFormula]
  | var x => simp [ofFormula]
  | add _ _ ih₁ ih₂ => simp [ofFormula, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ofFormula, ih₁, ih₂]

end Combinators

/-! ### 4. Bilinear Rank Lower Bound on ABP Edge Size -/

section BilinearLowerBound

private lemma coeff_add_apply {F σ : Type*} [CommSemiring F] (P Q : MvPolynomial σ F)
    (d : σ →₀ ℕ) : (P + Q).coeff d = P.coeff d + Q.coeff d := by simp

private lemma coeff_zero_apply {F σ : Type*} [CommSemiring F] (d : σ →₀ ℕ) :
    (0 : MvPolynomial σ F).coeff d = 0 := by simp

private lemma coeff_mul_affineForm_pair {F : Type*} [CommSemiring F] {n : ℕ}
    (R : MvPolynomial (Fin n) F) (L : AffineForm F (Fin n)) {x y : Fin n} (hxy : x ≠ y) :
    (R * L.toMvPolynomial).coeff (Finsupp.single x 1 + Finsupp.single y 1) =
      L.const * R.coeff (Finsupp.single x 1 + Finsupp.single y 1) +
        L.linear x * R.coeff (Finsupp.single y 1) +
        R.coeff (Finsupp.single x 1) * L.linear y := by
  classical
  set d := Finsupp.single x 1 + Finsupp.single y 1
  rw [AffineForm.toMvPolynomial, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), mul_add,
    coeff_add_apply, mul_comm R (MvPolynomial.C L.const),
    MvPolynomial.coeff_C_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ z : Fin n,
      (R * (MvPolynomial.C (L.linear z) * MvPolynomial.X z)).coeff d =
        if z = x then L.linear x * R.coeff (Finsupp.single y 1)
        else if z = y then R.coeff (Finsupp.single x 1) * L.linear y else 0 := fun z ↦ by
    have hmul : R * (MvPolynomial.C (L.linear z) * MvPolynomial.X z) =
        MvPolynomial.C (L.linear z) * (R * MvPolynomial.X z) := by ring
    rw [hmul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X']
    by_cases hzx : z = x
    · subst hzx
      have hmem : z ∈ d.support := by rw [Finsupp.mem_support_iff]; simp [d, hxy]
      simp [hmem, show d - Finsupp.single z 1 = Finsupp.single y 1 from add_tsub_cancel_left _ _]
    · by_cases hzy : z = y
      · subst hzy
        have hmem : z ∈ d.support := by rw [Finsupp.mem_support_iff]; simp [d, Ne.symm hxy]
        simp [hzx, hmem, mul_comm,
          show d - Finsupp.single z 1 = Finsupp.single x 1 from add_tsub_cancel_right _ _]
      · have hnmem : z ∉ d.support := by
          rw [Finsupp.mem_support_iff, not_not]; simp [d, Ne.symm hzx, Ne.symm hzy]
        simp [hzx, hzy, hnmem]
  simp_rw [hterm]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  have hy_mem : y ∈ (Finset.univ : Finset (Fin n)).erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  rw [← Finset.sum_erase_add _ _ hy_mem]
  have hzero : ∑ z ∈ ((Finset.univ : Finset (Fin n)).erase x).erase y,
      (if z = x then L.linear x * R.coeff (Finsupp.single y 1)
       else if z = y then R.coeff (Finsupp.single x 1) * L.linear y else 0) = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1, (Finset.mem_erase.mp hz).1]
  rw [hzero]; simp only [ite_true, hxy.symm, ite_false]; ring

private lemma le_of_outerProduct_identity {F : Type*} [CommRing F] [Nontrivial F] {m N : ℕ}
    (U : Fin m → Fin N → F) (V : Fin N → Fin m → F)
    (hUV : ∀ i j : Fin m, (∑ t : Fin N, U i t * V t j) = if i = j then 1 else 0) :
    m ≤ N := by
  by_contra! hlt
  let U' : Matrix (Fin m) (Fin m) F := fun i k ↦ if hk : k.val < N then U i ⟨k.val, hk⟩ else 0
  let V' : Matrix (Fin m) (Fin m) F := fun k j ↦ if hk : k.val < N then V ⟨k.val, hk⟩ j else 0
  have hmul : U' * V' = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    let emb : Fin N ↪ Fin m := Fin.castLEEmb hlt.le
    have hsub : (Finset.univ : Finset (Fin N)).map emb ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      have hcongr : (∑ t : Fin N, U' i (emb t) * V' (emb t) j) = ∑ t : Fin N, U i t * V t j := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [U', V', emb, t.isLt]
      rw [hcongr, hUV]
    · intro k _ hk
      have hge : ¬ k.val < N := fun h ↦ hk (Finset.mem_map.mpr ⟨⟨k.val, h⟩, Finset.mem_univ _,
        Fin.ext rfl⟩)
      simp [U', hge]
  have hdet0 : U'.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero ⟨m - 1, by omega⟩ fun i ↦ by
      simp [U', show ¬ (m - 1 < N) by omega]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- **Bilinear-rank edge lower bound**: over any nontrivial commutative ring `F`, if `2 * m ≤ n`
and an ABP `B : AlgebraicBranchingProgram F (Fin n)` computes a polynomial whose degree-2
coefficients on `X_{2i} X_{2j+1}` (`i, j : Fin m`) form the `m × m` identity matrix, then
`m ≤ 2 * B.edgeSize`. -/
theorem bilinearIdentity_le_two_mul_edgeSize {F : Type*} [CommRing F] [Nontrivial F] {m n : ℕ}
    (hmn : 2 * m ≤ n) (B : AlgebraicBranchingProgram F (Fin n))
    (hB : ∀ i j : Fin m,
      B.toMvPolynomial.coeff
        (Finsupp.single ⟨2 * i.val, by omega⟩ 1 + Finsupp.single ⟨2 * j.val + 1, by omega⟩ 1) =
        if i = j then 1 else 0) :
    m ≤ 2 * B.edgeSize := by
  classical
  let x : Fin m → Fin n := fun i ↦ ⟨2 * i.val, by omega⟩
  let y : Fin m → Fin n := fun j ↦ ⟨2 * j.val + 1, by omega⟩
  have hxy : ∀ i j, x i ≠ y j := fun i j h ↦ by
    have hv := congrArg Fin.val h; dsimp [x, y] at hv; omega
  let eOf : Fin B.edgeSize ≃ B.edges := B.edges.equivFin.symm
  let U₀ : Fin m → Fin (B.edgeSize + B.edgeSize) → F := fun i t ↦
    Fin.addCases
      (fun r ↦ (B.label (eOf r).val).linear (x i))
      (fun r ↦ (B.nodePoly (eOf r).val.1).coeff (Finsupp.single (x i) 1)) t
  let V₀ : Fin (B.edgeSize + B.edgeSize) → Fin m → F := fun t j ↦
    Fin.addCases
      (fun r ↦ (B.nodePoly (eOf r).val.1).coeff (Finsupp.single (y j) 1))
      (fun r ↦ (B.label (eOf r).val).linear (y j)) t
  have hspan : ∀ k : Fin (B.internalVerts + 2),
      ∃ w : Fin (B.edgeSize + B.edgeSize) → F, ∀ i j : Fin m,
        (B.nodePoly k).coeff (Finsupp.single (x i) 1 + Finsupp.single (y j) 1) =
          ∑ t : Fin (B.edgeSize + B.edgeSize), (w t * U₀ i t) * V₀ t j := by
    suffices ∀ (v : ℕ) (hv : v < B.internalVerts + 2),
        ∃ w : Fin (B.edgeSize + B.edgeSize) → F, ∀ i j : Fin m,
          (B.nodePoly ⟨v, hv⟩).coeff (Finsupp.single (x i) 1 + Finsupp.single (y j) 1) =
            ∑ t : Fin (B.edgeSize + B.edgeSize), (w t * U₀ i t) * V₀ t j from
      fun k ↦ this k.val k.isLt
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro hv
      let k : Fin (B.internalVerts + 2) := ⟨v, hv⟩
      by_cases hk0 : v = 0
      · refine ⟨0, fun i j ↦ ?_⟩
        rw [B.nodePoly_eq]; simp only [hk0, ↓reduceIte]
        have hne0 : Finsupp.single (x i) 1 + Finsupp.single (y j) 1 ≠ 0 := by
          intro h
          have hx1 := congrArg (fun f : Fin n →₀ ℕ ↦ f (x i)) h
          simp only [add_apply, Finsupp.single_apply, ite_true,
            ite_eq_right (hxy i j), FunLike.coe_zero, Pi.zero_apply, add_zero] at hx1
          exact one_ne_zero hx1
        rw [MvPolynomial.coeff_one, ite_eq_right hne0]; simp
      · choose wu hwu using fun u : Fin v ↦ ih u.val u.isLt (Nat.lt_trans u.isLt hv)
        let wEdge : (u : Fin v) → Fin (B.edgeSize + B.edgeSize) → F := fun u t ↦
          let uk : Fin (B.internalVerts + 2) := ⟨u.val, Nat.lt_trans u.isLt hv⟩
          if hm : (uk, k) ∈ B.edges then
            let r : Fin B.edgeSize := eOf.symm ⟨(uk, k), hm⟩
            (B.label (uk, k)).const * wu u t +
              (if t = Fin.castAdd B.edgeSize r then 1 else 0) +
              (if t = Fin.natAdd B.edgeSize r then 1 else 0)
          else 0
        refine ⟨fun t ↦ ∑ u : Fin v, wEdge u t, fun i j ↦ ?_⟩
        rw [B.nodePoly_eq]; simp only [hk0, ↓reduceIte, MvPolynomial.coeff_sum]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        let uk : Fin (B.internalVerts + 2) := ⟨u.val, Nat.lt_trans u.isLt hv⟩
        by_cases hm : (uk, k) ∈ B.edges
        · rw [coeff_mul_affineForm_pair _ _ (hxy i j), hwu u i j, Finset.mul_sum]
          let r : Fin B.edgeSize := eOf.symm ⟨(uk, k), hm⟩
          have heOf : (eOf r).val = (uk, k) :=
            congrArg Subtype.val (eOf.apply_symm_apply ⟨(uk, k), hm⟩)
          have hwE : ∀ t, wEdge u t =
              (B.label (uk, k)).const * wu u t +
                (if t = Fin.castAdd B.edgeSize r then 1 else 0) +
                (if t = Fin.natAdd B.edgeSize r then 1 else 0) := fun t ↦ by
            dsimp [wEdge]; rw [dite_eq_left hm]
          simp_rw [hwE, add_mul]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
            · rw [Finset.sum_eq_single (Fin.castAdd B.edgeSize r)
                (fun t _ hne ↦ by rw [ite_eq_right hne, zero_mul, zero_mul])
                (fun h ↦ False.elim (h (Finset.mem_univ _)))]
              rw [ite_eq_left rfl, one_mul]
              dsimp only [U₀, V₀]
              rw [Fin.addCases_left, Fin.addCases_left, heOf]
          · rw [Finset.sum_eq_single (Fin.natAdd B.edgeSize r)
              (fun t _ hne ↦ by rw [ite_eq_right hne, zero_mul, zero_mul])
              (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            rw [ite_eq_left rfl, one_mul]
            dsimp only [U₀, V₀]
            rw [Fin.addCases_right, Fin.addCases_right, heOf]
        · rw [B.label_zero_of_notMem _ hm, AffineForm.toMvPolynomial_zero, mul_zero,
            coeff_zero_apply]
          symm
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hw0 : wEdge u t = 0 := by dsimp [wEdge]; rw [dite_eq_right hm]
          rw [hw0, zero_mul, zero_mul]
  rcases hspan B.sink with ⟨w, hw⟩
  have hle := le_of_outerProduct_identity (fun i t ↦ w t * U₀ i t) V₀
    (fun i j ↦ (hw i j).symm.trans (hB i j))
  omega

end BilinearLowerBound

end AlgebraicBranchingProgram

end PaperLib
