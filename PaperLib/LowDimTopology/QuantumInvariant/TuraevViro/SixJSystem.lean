/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tetrahedral `6j`-Systems, Pentagon Reductions, and Homologically Trivial Subsystems

This module develops the combinatorial and algebraic theory of tetrahedral `6j`-systems underlying
Turaev–Viro and Turaev–Viro type state-sum invariants of `3`-manifolds: the `Equiv.Perm (Fin 4)`
action on `Fin 6`-indexed edge colourings `(i, j, k, l, m, n)` of a `3`-simplex and its Coxeter
transposition generators, the canonical `Pi.Lex` orbit minimum `tetrahedralOrbitMin`, Matveev's
Biedenharn–Elliott pentagon systems with symmetry and outer-face admissibility reductions, and
Sokolov's homologically trivial even-colour subsystem correspondence with `Fin 2` benchmarks.

## Main declarations

- `PaperLib.TuraevViro.sixTupleOf`, `PaperLib.TuraevViro.applySixTuple`,
  `PaperLib.TuraevViro.tetrahedralEdge`, `PaperLib.TuraevViro.tetrahedralEdgePerm`,
  `PaperLib.TuraevViro.tetrahedralAct`, `PaperLib.TuraevViro.IsTetrahedrallySymmetric`,
  `PaperLib.TuraevViro.isTetrahedrallySymmetric_iff`,
  `PaperLib.TuraevViro.tetrahedralOrbitMin`.
- `PaperLib.TuraevViro.biedenharnElliottLHS`, `PaperLib.TuraevViro.biedenharnElliottRHS`,
  `PaperLib.TuraevViro.IsBiedenharnElliott`, `PaperLib.TuraevViro.IsTuraevViroSystem`,
  `PaperLib.TuraevViro.IsTuraevViroSystem.compEquiv`,
  `PaperLib.TuraevViro.IsTuraevViroSystem.map`,
  `PaperLib.TuraevViro.biedenharnElliott_of_not_outer_adm`,
  `PaperLib.TuraevViro.isBiedenharnElliott_of_reduced`.
- `PaperLib.TuraevViro.evenFinEmbed`, `PaperLib.TuraevViro.evenWeight`,
  `PaperLib.TuraevViro.evenSixJ`, `PaperLib.TuraevViro.IsTuraevViroSystem.evenRestriction`,
  `PaperLib.TuraevViro.homologicallyTrivialWeight`,
  `PaperLib.TuraevViro.homologicallyTrivialSixJ`,
  `PaperLib.TuraevViro.isTuraevViroSystem_homologicallyTrivial_iff`,
  `PaperLib.TuraevViro.zmod2Weight`, `PaperLib.TuraevViro.zmod2SixJ`,
  `PaperLib.TuraevViro.isTuraevViroSystem_zmod2`.

## References

* V. G. Turaev and O. Ya. Viro, *State sum invariants of $3$-manifolds and quantum $6j$-symbols*,
  Topology **31** (1992), no. 4, 865–902, DOI:10.1016/0040-9383(92)90015-A.
* S. V. Matveev, *Algorithmic Topology and Classification of $3$-Manifolds*, Springer, 2003,
  DOI:10.1007/978-3-662-05102-3.
* M. V. Sokolov, *The Turaev–Viro invariant for $3$-manifolds is a sum of three invariants*,
  Canad. Math. Bull. **39** (1996), no. 4, 468–475, DOI:10.4153/CMB-1996-055-1.
* Philipp Korablev, *Homologically trivial part of the Turaev-Viro invariant order 7*,
  arXiv:2310.05802 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.TuraevViro

/-! ### 1. Tetrahedral edge action and `IsTetrahedrallySymmetric` -/

section TetrahedralAction

/-- Pack six edge colours `(i, j, k, l, m, n)` into a `Fin 6`-indexed tuple for the ordered edges
`({0,1}, {1,2}, {0,2}, {2,3}, {0,3}, {1,3})` of the standard `3`-simplex. -/
def sixTupleOf {C : Type*} (i j k l m n : C) : Fin 6 → C := ![i, j, k, l, m, n]

theorem sixTupleOf_def {C : Type*} (i j k l m n : C) :
    sixTupleOf i j k l m n = ![i, j, k, l, m, n] := by rfl

@[simp, grind =] theorem sixTupleOf_zero {C : Type*} (i j k l m n : C) :
    sixTupleOf i j k l m n 0 = i := by rfl

@[simp, grind =] theorem sixTupleOf_one {C : Type*} (i j k l m n : C) :
    sixTupleOf i j k l m n 1 = j := by rfl

@[simp, grind =] theorem sixTupleOf_two {C : Type*} (i j k l m n : C) :
    sixTupleOf i j k l m n 2 = k := by rfl

@[simp, grind =] theorem sixTupleOf_three {C : Type*} (i j k l m n : C) :
    sixTupleOf i j k l m n 3 = l := by rfl

@[simp, grind =] theorem sixTupleOf_four {C : Type*} (i j k l m n : C) :
    sixTupleOf i j k l m n 4 = m := by rfl

@[simp, grind =] theorem sixTupleOf_five {C : Type*} (i j k l m n : C) :
    sixTupleOf i j k l m n 5 = n := by rfl

@[simp] theorem sixTupleOf_eta {C : Type*} (x : Fin 6 → C) :
    sixTupleOf (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by ext a; fin_cases a <;> rfl

/-- Evaluate a six-argument `6j`-symbol `T` on a `Fin 6`-indexed edge-colouring tuple. -/
def applySixTuple {C R : Type*} (T : C → C → C → C → C → C → R) (x : Fin 6 → C) : R :=
  T (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem applySixTuple_def {C R : Type*} (T : C → C → C → C → C → C → R) (x : Fin 6 → C) :
    applySixTuple T x = T (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by rfl

@[simp, grind =] theorem applySixTuple_sixTupleOf {C R : Type*}
    (T : C → C → C → C → C → C → R) (i j k l m n : C) :
    applySixTuple T (sixTupleOf i j k l m n) = T i j k l m n := by rfl

/-- Unordered vertex pair `Sym2 (Fin 4)` of the `a`-th edge of the standard `3`-simplex, ordered as
`({0,1}, {1,2}, {0,2}, {2,3}, {0,3}, {1,3})`. -/
def tetrahedralEdge : Fin 6 → Sym2 (Fin 4)
  | 0 => s(0, 1) | 1 => s(1, 2) | 2 => s(0, 2)
  | 3 => s(2, 3) | 4 => s(0, 3) | 5 => s(1, 3)

/-- The six ordered edges of the `3`-simplex represent pairwise distinct unordered vertex pairs. -/
theorem tetrahedralEdge_injective : Function.Injective tetrahedralEdge := by decide

private def edgeIdxAux : Fin 4 → Fin 4 → Fin 6
  | 0, 1 | 1, 0 => 0 | 1, 2 | 2, 1 => 1 | 0, 2 | 2, 0 => 2
  | 2, 3 | 3, 2 => 3 | 0, 3 | 3, 0 => 4 | 1, 3 | 3, 1 => 5
  | _, _ => 0

private lemma tetrahedralEdge_edgeIdxAux {u v : Fin 4} (huv : u ≠ v) :
    tetrahedralEdge (edgeIdxAux u v) = s(u, v) := by
  revert huv; fin_cases u <;> fin_cases v <;> decide

private def edgePermFun (σ : Equiv.Perm (Fin 4)) : Fin 6 → Fin 6
  | 0 => edgeIdxAux (σ 0) (σ 1) | 1 => edgeIdxAux (σ 1) (σ 2) | 2 => edgeIdxAux (σ 0) (σ 2)
  | 3 => edgeIdxAux (σ 2) (σ 3) | 4 => edgeIdxAux (σ 0) (σ 3) | 5 => edgeIdxAux (σ 1) (σ 3)

private lemma tetrahedralEdge_edgePermFun (σ : Equiv.Perm (Fin 4)) (a : Fin 6) :
    tetrahedralEdge (edgePermFun σ a) = Sym2.map σ (tetrahedralEdge a) := by
  fin_cases a <;> exact tetrahedralEdge_edgeIdxAux (σ.injective.ne (by decide))

private lemma edgePermFun_one (a : Fin 6) : edgePermFun 1 a = a :=
  tetrahedralEdge_injective (by rw [tetrahedralEdge_edgePermFun]; simp)

private lemma edgePermFun_mul (σ τ : Equiv.Perm (Fin 4)) (a : Fin 6) :
    edgePermFun (σ * τ) a = edgePermFun σ (edgePermFun τ a) :=
  tetrahedralEdge_injective (by
    rw [tetrahedralEdge_edgePermFun, tetrahedralEdge_edgePermFun,
      tetrahedralEdge_edgePermFun, Sym2.map_map]; rfl)

/-- Group homomorphism `Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 6)` induced by the action of vertex
permutations on the six unordered edges `({0,1}, {1,2}, {0,2}, {2,3}, {0,3}, {1,3})`. -/
def tetrahedralEdgePerm : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 6) where
  toFun σ :=
    { toFun := edgePermFun σ
      invFun := edgePermFun σ⁻¹
      left_inv a := by rw [← edgePermFun_mul, inv_mul_cancel, edgePermFun_one]
      right_inv a := by rw [← edgePermFun_mul, mul_inv_cancel, edgePermFun_one] }
  map_one' := Equiv.ext edgePermFun_one
  map_mul' σ τ := Equiv.ext (edgePermFun_mul σ τ)

@[simp, grind =] theorem tetrahedralEdge_tetrahedralEdgePerm (σ : Equiv.Perm (Fin 4)) (a : Fin 6) :
    tetrahedralEdge (tetrahedralEdgePerm σ a) = Sym2.map σ (tetrahedralEdge a) :=
  tetrahedralEdge_edgePermFun σ a

/-- Left action of a vertex permutation `σ : Equiv.Perm (Fin 4)` on `Fin 6`-indexed edge colourings
`(i, j, k, l, m, n)` corresponding to `({0,1}, {1,2}, {0,2}, {2,3}, {0,3}, {1,3})`. -/
def tetrahedralAct {C : Type*} (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) : Fin 6 → C :=
  fun a ↦ x (tetrahedralEdgePerm σ⁻¹ a)

theorem tetrahedralAct_def {C : Type*} (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) :
    tetrahedralAct σ x = fun a ↦ x (tetrahedralEdgePerm σ⁻¹ a) := by rfl

/-- Pointwise evaluation of the tetrahedral permutation action `tetrahedralAct`. -/
@[grind =] theorem tetrahedralAct_apply {C : Type*}
    (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) (a : Fin 6) :
    tetrahedralAct σ x a = x (tetrahedralEdgePerm σ⁻¹ a) := by rfl

@[simp, grind =] theorem tetrahedralAct_one {C : Type*} (x : Fin 6 → C) :
    tetrahedralAct 1 x = x := by ext a; simp [tetrahedralAct_apply]

@[simp, grind =] theorem tetrahedralAct_mul {C : Type*}
    (σ τ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) :
    tetrahedralAct (σ * τ) x = tetrahedralAct σ (tetrahedralAct τ x) := by
  ext a; simp [tetrahedralAct_apply, mul_inv_rev]

@[simp, grind =] theorem tetrahedralAct_inv_self {C : Type*}
    (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) :
    tetrahedralAct σ⁻¹ (tetrahedralAct σ x) = x := by
  rw [← tetrahedralAct_mul, inv_mul_cancel, tetrahedralAct_one]

@[simp, grind =] theorem tetrahedralAct_self_inv {C : Type*}
    (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) :
    tetrahedralAct σ (tetrahedralAct σ⁻¹ x) = x := by
  rw [← tetrahedralAct_mul, mul_inv_cancel, tetrahedralAct_one]

private lemma edgePermFun_swap_zero_one :
    (tetrahedralEdgePerm (Equiv.swap 0 1)⁻¹ : Fin 6 → Fin 6) = ![0, 2, 1, 3, 5, 4] := by decide

private lemma edgePermFun_swap_one_two :
    (tetrahedralEdgePerm (Equiv.swap 1 2)⁻¹ : Fin 6 → Fin 6) = ![2, 1, 0, 5, 4, 3] := by decide

private lemma edgePermFun_swap_two_three :
    (tetrahedralEdgePerm (Equiv.swap 2 3)⁻¹ : Fin 6 → Fin 6) = ![0, 5, 4, 3, 2, 1] := by decide

/-- The Coxeter transposition `(0 1)` swaps columns `2` and `3` of `(i, j, k, l, m, n)`. -/
@[simp, grind =] theorem tetrahedralAct_swap_zero_one {C : Type*} (i j k l m n : C) :
    tetrahedralAct (Equiv.swap 0 1) (sixTupleOf i j k l m n) = sixTupleOf i k j l n m := by
  ext a; rw [tetrahedralAct_apply, congrFun edgePermFun_swap_zero_one a]; fin_cases a <;> rfl

/-- The Coxeter transposition `(1 2)` swaps columns `1` and `3` of `(i, j, k, l, m, n)`. -/
@[simp, grind =] theorem tetrahedralAct_swap_one_two {C : Type*} (i j k l m n : C) :
    tetrahedralAct (Equiv.swap 1 2) (sixTupleOf i j k l m n) = sixTupleOf k j i n m l := by
  ext a; rw [tetrahedralAct_apply, congrFun edgePermFun_swap_one_two a]; fin_cases a <;> rfl

/-- The Coxeter transposition `(2 3)` cross-flips columns `2` and `3` of `(i, j, k, l, m, n)`. -/
@[simp, grind =] theorem tetrahedralAct_swap_two_three {C : Type*} (i j k l m n : C) :
    tetrahedralAct (Equiv.swap 2 3) (sixTupleOf i j k l m n) = sixTupleOf i n m l k j := by
  ext a; rw [tetrahedralAct_apply, congrFun edgePermFun_swap_two_three a]; fin_cases a <;> rfl

/-- A six-argument `6j`-symbol `T` is tetrahedrally symmetric if it is invariant under the full
`Equiv.Perm (Fin 4)` edge action on `3`-simplex colourings. -/
def IsTetrahedrallySymmetric {C R : Type*} (T : C → C → C → C → C → C → R) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 4)) (i j k l m n : C),
    applySixTuple T (tetrahedralAct σ (sixTupleOf i j k l m n)) = T i j k l m n

theorem isTetrahedrallySymmetric_def {C R : Type*} (T : C → C → C → C → C → C → R) :
    IsTetrahedrallySymmetric T ↔ ∀ (σ : Equiv.Perm (Fin 4)) (i j k l m n : C),
      applySixTuple T (tetrahedralAct σ (sixTupleOf i j k l m n)) = T i j k l m n := by rfl

/-- Three-generator Coxeter characterization of `IsTetrahedrallySymmetric` via `(0 1)`, `(1 2)`,
and `(2 3)`. -/
theorem isTetrahedrallySymmetric_iff {C R : Type*} {T : C → C → C → C → C → C → R} :
    IsTetrahedrallySymmetric T ↔
      (∀ i j k l m n, T i k j l n m = T i j k l m n) ∧
      (∀ i j k l m n, T k j i n m l = T i j k l m n) ∧
      (∀ i j k l m n, T i n m l k j = T i j k l m n) := by
  refine ⟨fun h ↦ ⟨fun i j k l m n ↦ by simpa using h (Equiv.swap 0 1) i j k l m n,
    fun i j k l m n ↦ by simpa using h (Equiv.swap 1 2) i j k l m n,
    fun i j k l m n ↦ by simpa using h (Equiv.swap 2 3) i j k l m n⟩, ?_⟩
  rintro ⟨h01, h12, h23⟩
  let M : Submonoid (Equiv.Perm (Fin 4)) :=
    { carrier := {σ | ∀ x : Fin 6 → C, applySixTuple T (tetrahedralAct σ x) = applySixTuple T x}
      one_mem' := fun x ↦ by simp
      mul_mem' := fun {σ τ} hσ hτ x ↦ by rw [tetrahedralAct_mul, hσ, hτ] }
  have htop : (⊤ : Submonoid (Equiv.Perm (Fin 4))) ≤ M := by
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ 3, Submonoid.closure_le]
    rintro σ ⟨r, rfl⟩ x; fin_cases r
    · change applySixTuple T (tetrahedralAct (Equiv.swap 0 1) x) = applySixTuple T x
      rw [← sixTupleOf_eta x, tetrahedralAct_swap_zero_one]; exact h01 _ _ _ _ _ _
    · change applySixTuple T (tetrahedralAct (Equiv.swap 1 2) x) = applySixTuple T x
      rw [← sixTupleOf_eta x, tetrahedralAct_swap_one_two]; exact h12 _ _ _ _ _ _
    · change applySixTuple T (tetrahedralAct (Equiv.swap 2 3) x) = applySixTuple T x
      rw [← sixTupleOf_eta x, tetrahedralAct_swap_two_three]; exact h23 _ _ _ _ _ _
  exact fun σ i j k l m n ↦ htop trivial (sixTupleOf i j k l m n)

namespace IsTetrahedrallySymmetric

variable {C R : Type*} {T : C → C → C → C → C → C → R}

/-- Evaluation of a tetrahedrally symmetric `6j`-symbol on any `Equiv.Perm (Fin 4)`-transformed
`Fin 6`-tuple equals its evaluation on the original tuple. -/
theorem applySixTuple_tetrahedralAct
    (h : IsTetrahedrallySymmetric T) (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) :
    applySixTuple T (tetrahedralAct σ x) = applySixTuple T x := by
  have hx := h σ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5); rwa [sixTupleOf_eta] at hx

/-- Swapping columns `2` and `3` preserves a tetrahedrally symmetric `6j`-symbol. -/
theorem swap23 (h : IsTetrahedrallySymmetric T) (i j k l m n : C) :
    T i k j l n m = T i j k l m n := (isTetrahedrallySymmetric_iff.mp h).1 i j k l m n

/-- Swapping columns `1` and `3` preserves a tetrahedrally symmetric `6j`-symbol. -/
theorem swap13 (h : IsTetrahedrallySymmetric T) (i j k l m n : C) :
    T k j i n m l = T i j k l m n := (isTetrahedrallySymmetric_iff.mp h).2.1 i j k l m n

/-- Cross-flipping columns `2` and `3` preserves a tetrahedrally symmetric `6j`-symbol. -/
theorem flip23 (h : IsTetrahedrallySymmetric T) (i j k l m n : C) :
    T i n m l k j = T i j k l m n := (isTetrahedrallySymmetric_iff.mp h).2.2 i j k l m n

/-- Swapping columns `1` and `2` preserves a tetrahedrally symmetric `6j`-symbol. -/
theorem swap12 (h : IsTetrahedrallySymmetric T) (i j k l m n : C) :
    T j i k m l n = T i j k l m n :=
  ((h.swap13 j i k m l n).symm.trans (h.swap23 k j i n m l)).trans (h.swap13 i j k l m n)

/-- Cross-flipping columns `1` and `2` preserves a tetrahedrally symmetric `6j`-symbol. -/
theorem flip12 (h : IsTetrahedrallySymmetric T) (i j k l m n : C) :
    T m l k j i n = T i j k l m n :=
  ((h.flip23 m n i j k l).trans (h.swap13 i n m l k j)).trans (h.flip23 i j k l m n)

/-- Vertically flipping columns `1` and `3` preserves a tetrahedrally symmetric `6j`-symbol. -/
theorem flip13 (h : IsTetrahedrallySymmetric T) (i j k l m n : C) :
    T l j n i m k = T i j k l m n :=
  (((h.flip12 m i n j l k).trans (h.swap23 m n i j k l)).trans
    (h.swap13 i n m l k j)).trans (h.flip23 i j k l m n)

/-- Precomposing all six colour arguments with `f : C' → C` preserves `IsTetrahedrallySymmetric`. -/
theorem comp {C' : Type*} (h : IsTetrahedrallySymmetric T) (f : C' → C) :
    IsTetrahedrallySymmetric (fun i j k l m n ↦ T (f i) (f j) (f k) (f l) (f m) (f n)) :=
  isTetrahedrallySymmetric_iff.mpr ⟨fun _ _ _ _ _ _ ↦ h.swap23 _ _ _ _ _ _,
    fun _ _ _ _ _ _ ↦ h.swap13 _ _ _ _ _ _, fun _ _ _ _ _ _ ↦ h.flip23 _ _ _ _ _ _⟩

/-- Postcomposing a `6j`-symbol with `φ : R → S` preserves `IsTetrahedrallySymmetric`. -/
theorem map {S : Type*} (h : IsTetrahedrallySymmetric T) (φ : R → S) :
    IsTetrahedrallySymmetric (fun i j k l m n ↦ φ (T i j k l m n)) :=
  isTetrahedrallySymmetric_iff.mpr ⟨fun i j k l m n ↦ congrArg φ (h.swap23 i j k l m n),
    fun i j k l m n ↦ congrArg φ (h.swap13 i j k l m n),
    fun i j k l m n ↦ congrArg φ (h.flip23 i j k l m n)⟩

/-- If `Adm : C → C → C → Prop` is symmetric under transpositions and `T` vanishes whenever its
top-row triple fails `Adm`, then any tetrahedrally symmetric `T` vanishes whenever at least one of
its four faces `(i, j, k)`, `(k, l, m)`, `(m, n, i)`, or `(j, l, n)` fails `Adm`. -/
theorem eq_zero_of_face [Zero R] (h : IsTetrahedrallySymmetric T) {Adm : C → C → C → Prop}
    (hAdm12 : ∀ a b c, Adm a b c → Adm b a c) (hAdm23 : ∀ a b c, Adm a b c → Adm a c b)
    (hZero : ∀ a b c d e f, ¬ Adm a b c → T a b c d e f = 0) {i j k l m n : C}
    (hFace : ¬ (Adm i j k ∧ Adm k l m ∧ Adm m n i ∧ Adm j l n)) : T i j k l m n = 0 := by
  by_cases h1 : Adm i j k
  · by_cases h2 : Adm k l m
    · by_cases h3 : Adm m n i
      · rw [← h.flip13 i j k l m n]
        exact hZero l j n i m k (fun hljn ↦ hFace ⟨h1, h2, h3, hAdm12 l j n hljn⟩)
      · rw [← h.flip23 i j k l m n]
        exact hZero i n m l k j (fun hinm ↦ h3 (hAdm12 n m i (hAdm23 n i m (hAdm12 i n m hinm))))
    · rw [← h.flip12 i j k l m n]
      exact hZero m l k j i n (fun hmlk ↦ h2 (hAdm12 l k m (hAdm23 l m k (hAdm12 m l k hmlk))))
  · exact hZero i j k l m n h1

end IsTetrahedrallySymmetric

end TetrahedralAction

/-! ### 2. Canonical lexicographic orbit minimum (`tetrahedralOrbitMin`) -/

section OrbitMin

variable {C : Type*} [LinearOrder C]

/-- Canonical lexicographic minimum of the `Equiv.Perm (Fin 4)`-orbit of `x : Fin 6 → C` with
respect to `Pi.Lex` on a linearly ordered colour set `C`. -/
noncomputable def tetrahedralOrbitMin (x : Fin 6 → C) : Fin 6 → C :=
  ofLex ((Finset.univ.image (fun σ : Equiv.Perm (Fin 4) ↦ toLex (tetrahedralAct σ x))).min'
    (by simp))

theorem tetrahedralOrbitMin_def (x : Fin 6 → C) :
    tetrahedralOrbitMin x =
      ofLex ((Finset.univ.image (fun σ : Equiv.Perm (Fin 4) ↦ toLex (tetrahedralAct σ x))).min'
        (by simp)) := by rw [tetrahedralOrbitMin]

/-- Every `x : Fin 6 → C` has a vertex permutation sending it to `tetrahedralOrbitMin x`. -/
theorem exists_tetrahedralAct_eq_tetrahedralOrbitMin (x : Fin 6 → C) :
    ∃ σ : Equiv.Perm (Fin 4), tetrahedralAct σ x = tetrahedralOrbitMin x := by
  rw [tetrahedralOrbitMin]
  rcases Finset.mem_image.mp (Finset.min'_mem
    (Finset.univ.image (fun σ : Equiv.Perm (Fin 4) ↦ toLex (tetrahedralAct σ x))) (by simp)) with
    ⟨σ, -, hσ⟩
  exact ⟨σ, congrArg ofLex hσ⟩

/-- `tetrahedralOrbitMin x` is lexicographically at most every `tetrahedralAct σ x`. -/
theorem tetrahedralOrbitMin_le (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) :
    toLex (tetrahedralOrbitMin x) ≤ toLex (tetrahedralAct σ x) := by
  rw [tetrahedralOrbitMin, toLex_ofLex]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))

/-- `tetrahedralOrbitMin x` is lexicographically at most `x` itself. -/
theorem tetrahedralOrbitMin_le_self (x : Fin 6 → C) : toLex (tetrahedralOrbitMin x) ≤ toLex x := by
  simpa using tetrahedralOrbitMin_le 1 x

private lemma orbitMin_act_le (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) :
    toLex (tetrahedralOrbitMin (tetrahedralAct σ x)) ≤ toLex (tetrahedralOrbitMin x) := by
  obtain ⟨τ, hτ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
  calc toLex (tetrahedralOrbitMin (tetrahedralAct σ x))
    _ ≤ toLex (tetrahedralAct (τ * σ⁻¹) (tetrahedralAct σ x)) :=
        tetrahedralOrbitMin_le (τ * σ⁻¹) (tetrahedralAct σ x)
    _ = toLex (tetrahedralOrbitMin x) := by
        rw [← tetrahedralAct_mul, mul_assoc, inv_mul_cancel, mul_one, hτ]

@[simp, grind =] theorem tetrahedralOrbitMin_tetrahedralAct
    (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → C) :
    tetrahedralOrbitMin (tetrahedralAct σ x) = tetrahedralOrbitMin x :=
  toLex.injective (le_antisymm (orbitMin_act_le σ x)
    (by simpa using orbitMin_act_le σ⁻¹ (tetrahedralAct σ x)))

@[simp, grind =] theorem tetrahedralOrbitMin_idem (x : Fin 6 → C) :
    tetrahedralOrbitMin (tetrahedralOrbitMin x) = tetrahedralOrbitMin x := by
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
  nth_rw 1 [← hσ]; exact tetrahedralOrbitMin_tetrahedralAct σ x

/-- Two edge-colouring tuples have the same `tetrahedralOrbitMin` if and only if they lie in the
same `Equiv.Perm (Fin 4)`-orbit. -/
theorem tetrahedralOrbitMin_eq_iff (x y : Fin 6 → C) :
    tetrahedralOrbitMin x = tetrahedralOrbitMin y ↔
      ∃ σ : Equiv.Perm (Fin 4), tetrahedralAct σ x = y := by
  refine ⟨fun h ↦ ?_, by rintro ⟨σ, rfl⟩; exact (tetrahedralOrbitMin_tetrahedralAct σ x).symm⟩
  obtain ⟨σ₁, hσ₁⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
  obtain ⟨σ₂, hσ₂⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin y
  exact ⟨σ₂⁻¹ * σ₁, by rw [tetrahedralAct_mul, hσ₁, h, ← hσ₂, tetrahedralAct_inv_self]⟩

/-- Any six-argument function factoring through `tetrahedralOrbitMin` is automatically
tetrahedrally symmetric. -/
theorem isTetrahedrallySymmetric_of_orbitMin {R : Type*} (f : (Fin 6 → C) → R) :
    IsTetrahedrallySymmetric
      (fun i j k l m n ↦ f (tetrahedralOrbitMin (sixTupleOf i j k l m n))) := by
  intro σ i j k l m n
  rw [applySixTuple_def, sixTupleOf_eta, tetrahedralOrbitMin_tetrahedralAct]

/-- A tetrahedrally symmetric `6j`-symbol takes the same value on `tetrahedralOrbitMin x` as on
`x`. -/
theorem IsTetrahedrallySymmetric.applySixTuple_tetrahedralOrbitMin {R : Type*}
    {T : C → C → C → C → C → C → R} (h : IsTetrahedrallySymmetric T) (x : Fin 6 → C) :
    applySixTuple T (tetrahedralOrbitMin x) = applySixTuple T x := by
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
  rw [← hσ, h.applySixTuple_tetrahedralAct]

end OrbitMin

/-! ### 3. Biedenharn–Elliott pentagon equations and `IsTuraevViroSystem` -/

section BiedenharnElliottLHS

variable {C R : Type*} [CommSemiring R]

/-- Left-hand side `T(i, j, k, l, m, n) * T(i, j, k, l', m', n')` of the Biedenharn–Elliott
pentagon equation across the shared face `(i, j, k)`. -/
def biedenharnElliottLHS (T : C → C → C → C → C → C → R) (i j k l m n l' m' n' : C) : R :=
  T i j k l m n * T i j k l' m' n'

theorem biedenharnElliottLHS_def (T : C → C → C → C → C → C → R) (i j k l m n l' m' n' : C) :
    biedenharnElliottLHS T i j k l m n l' m' n' = T i j k l m n * T i j k l' m' n' := by rfl

/-- Symmetry of `biedenharnElliottLHS` under exchanging `(l, m, n)` and `(l', m', n')`. -/
theorem biedenharnElliottLHS_symm_primed
    (T : C → C → C → C → C → C → R) (i j k l m n l' m' n' : C) :
    biedenharnElliottLHS T i j k l' m' n' l m n = biedenharnElliottLHS T i j k l m n l' m' n' :=
  mul_comm _ _

/-- Symmetry of `biedenharnElliottLHS` under simultaneously swapping positions `1 ↔ 2` when `T`
is tetrahedrally symmetric. -/
theorem biedenharnElliottLHS_swap12 {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (i j k l m n l' m' n' : C) :
    biedenharnElliottLHS T j i k m l n m' l' n' = biedenharnElliottLHS T i j k l m n l' m' n' := by
  simp only [biedenharnElliottLHS, hSym.swap12 i j k l m n, hSym.swap12 i j k l' m' n']

/-- Symmetry of `biedenharnElliottLHS` under simultaneously swapping positions `2 ↔ 3` when `T`
is tetrahedrally symmetric. -/
theorem biedenharnElliottLHS_swap23 {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (i j k l m n l' m' n' : C) :
    biedenharnElliottLHS T i k j l n m l' n' m' = biedenharnElliottLHS T i j k l m n l' m' n' := by
  simp only [biedenharnElliottLHS, hSym.swap23 i j k l m n, hSym.swap23 i j k l' m' n']

end BiedenharnElliottLHS

section BiedenharnElliott

variable {C R : Type*} [Fintype C] [CommSemiring R]

/-- Right-hand side `∑ z, w(z) * T(i, m, n, z, n', m') * T(j, l, n, z, n', l') *
T(k, l, m, z, m', l')` of the Biedenharn–Elliott pentagon equation. -/
def biedenharnElliottRHS
    (w : C → R) (T : C → C → C → C → C → C → R) (i j k l m n l' m' n' : C) : R :=
  ∑ z : C, w z * T i m n z n' m' * T j l n z n' l' * T k l m z m' l'

theorem biedenharnElliottRHS_def
    (w : C → R) (T : C → C → C → C → C → C → R) (i j k l m n l' m' n' : C) :
    biedenharnElliottRHS w T i j k l m n l' m' n' =
      ∑ z : C, w z * T i m n z n' m' * T j l n z n' l' * T k l m z m' l' := by rfl

/-- Predicate asserting that `(w, T)` satisfies all Biedenharn–Elliott pentagon equations on `C`. -/
def IsBiedenharnElliott (w : C → R) (T : C → C → C → C → C → C → R) : Prop :=
  ∀ i j k l m n l' m' n' : C,
    biedenharnElliottLHS T i j k l m n l' m' n' = biedenharnElliottRHS w T i j k l m n l' m' n'

theorem isBiedenharnElliott_def (w : C → R) (T : C → C → C → C → C → C → R) :
    IsBiedenharnElliott w T ↔ ∀ i j k l m n l' m' n' : C,
      biedenharnElliottLHS T i j k l m n l' m' n' =
        biedenharnElliottRHS w T i j k l m n l' m' n' := by rfl

/-- Matveev's Turaev–Viro type `6j`-system predicate: `T` is tetrahedrally symmetric and `(w, T)`
satisfies the Biedenharn–Elliott pentagon identity. -/
def IsTuraevViroSystem (w : C → R) (T : C → C → C → C → C → C → R) : Prop :=
  IsTetrahedrallySymmetric T ∧ IsBiedenharnElliott w T

theorem isTuraevViroSystem_def (w : C → R) (T : C → C → C → C → C → C → R) :
    IsTuraevViroSystem w T ↔ IsTetrahedrallySymmetric T ∧ IsBiedenharnElliott w T := by rfl

/-- Pullback of `IsBiedenharnElliott` along an equivalence of finite palettes `e : C' ≃ C`. -/
theorem IsBiedenharnElliott.compEquiv {C' : Type*} [Fintype C']
    {w : C → R} {T : C → C → C → C → C → C → R} (hBE : IsBiedenharnElliott w T) (e : C' ≃ C) :
    IsBiedenharnElliott (fun i ↦ w (e i))
      (fun i j k l m n ↦ T (e i) (e j) (e k) (e l) (e m) (e n)) := by
  intro i j k l m n l' m' n'
  simpa only [biedenharnElliottLHS, biedenharnElliottRHS,
    ← Fintype.sum_equiv e _ (fun z ↦ w z * T (e i) (e m) (e n) z (e n') (e m') *
      T (e j) (e l) (e n) z (e n') (e l') * T (e k) (e l) (e m) z (e m') (e l'))
      (fun _ ↦ rfl)] using hBE (e i) (e j) (e k) (e l) (e m) (e n) (e l') (e m') (e n')

/-- Pullback of `IsTuraevViroSystem` along an equivalence of finite palettes `e : C' ≃ C`. -/
theorem IsTuraevViroSystem.compEquiv {C' : Type*} [Fintype C']
    {w : C → R} {T : C → C → C → C → C → C → R} (hTV : IsTuraevViroSystem w T) (e : C' ≃ C) :
    IsTuraevViroSystem (fun i ↦ w (e i))
      (fun i j k l m n ↦ T (e i) (e j) (e k) (e l) (e m) (e n)) :=
  ⟨hTV.1.comp e, hTV.2.compEquiv e⟩

/-- Pushforward of `IsBiedenharnElliott` along a semiring homomorphism `φ : R →+* S`. -/
theorem IsBiedenharnElliott.map {S : Type*} [CommSemiring S]
    {w : C → R} {T : C → C → C → C → C → C → R} (hBE : IsBiedenharnElliott w T) (φ : R →+* S) :
    IsBiedenharnElliott (fun i ↦ φ (w i)) (fun i j k l m n ↦ φ (T i j k l m n)) := by
  intro i j k l m n l' m' n'
  simpa [biedenharnElliottLHS, biedenharnElliottRHS] using congrArg φ (hBE i j k l m n l' m' n')

/-- Pushforward of `IsTuraevViroSystem` along a semiring homomorphism `φ : R →+* S`. -/
theorem IsTuraevViroSystem.map {S : Type*} [CommSemiring S]
    {w : C → R} {T : C → C → C → C → C → C → R} (hTV : IsTuraevViroSystem w T) (φ : R →+* S) :
    IsTuraevViroSystem (fun i ↦ φ (w i)) (fun i j k l m n ↦ φ (T i j k l m n)) :=
  ⟨hTV.1.map φ, hTV.2.map φ⟩

/-- Symmetry of `biedenharnElliottRHS` under exchanging `(l, m, n)` and `(l', m', n')` when `T` is
tetrahedrally symmetric. -/
theorem biedenharnElliottRHS_symm_primed {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (w : C → R) (i j k l m n l' m' n' : C) :
    biedenharnElliottRHS w T i j k l' m' n' l m n =
      biedenharnElliottRHS w T i j k l m n l' m' n' := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hSym.flip23 i m n z n' m', hSym.flip23 j l n z n' l', hSym.flip23 k l m z m' l']

/-- Exchanging `(l, m, n) ↔ (l', m', n')` preserves validity of an individual Biedenharn–Elliott
equation whenever `T` is tetrahedrally symmetric. -/
theorem biedenharnElliott_symm_primed {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (w : C → R) (i j k l m n l' m' n' : C) :
    (biedenharnElliottLHS T i j k l' m' n' l m n =
      biedenharnElliottRHS w T i j k l' m' n' l m n) ↔
      (biedenharnElliottLHS T i j k l m n l' m' n' =
        biedenharnElliottRHS w T i j k l m n l' m' n') := by
  rw [biedenharnElliottLHS_symm_primed, biedenharnElliottRHS_symm_primed hSym]

/-- Symmetry of `biedenharnElliottRHS` under simultaneously swapping positions `1 ↔ 2` when `T`
is tetrahedrally symmetric. -/
theorem biedenharnElliottRHS_swap12 {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (w : C → R) (i j k l m n l' m' n' : C) :
    biedenharnElliottRHS w T j i k m l n m' l' n' =
      biedenharnElliottRHS w T i j k l m n l' m' n' := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [hSym.swap23 k l m z m' l']; ring

/-- Simultaneously swapping positions `1 ↔ 2` in `(i, j, k)`, `(l, m, n)`, and `(l', m', n')`
preserves validity of an individual Biedenharn–Elliott equation when `T` is symmetric. -/
theorem biedenharnElliott_swap12 {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (w : C → R) (i j k l m n l' m' n' : C) :
    (biedenharnElliottLHS T j i k m l n m' l' n' =
      biedenharnElliottRHS w T j i k m l n m' l' n') ↔
      (biedenharnElliottLHS T i j k l m n l' m' n' =
        biedenharnElliottRHS w T i j k l m n l' m' n') := by
  rw [biedenharnElliottLHS_swap12 hSym, biedenharnElliottRHS_swap12 hSym]

/-- Symmetry of `biedenharnElliottRHS` under simultaneously swapping positions `2 ↔ 3` when `T`
is tetrahedrally symmetric. -/
theorem biedenharnElliottRHS_swap23 {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (w : C → R) (i j k l m n l' m' n' : C) :
    biedenharnElliottRHS w T i k j l n m l' n' m' =
      biedenharnElliottRHS w T i j k l m n l' m' n' := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [hSym.swap23 i m n z n' m']; ring

/-- Simultaneously swapping positions `2 ↔ 3` in `(i, j, k)`, `(l, m, n)`, and `(l', m', n')`
preserves validity of an individual Biedenharn–Elliott equation when `T` is symmetric. -/
theorem biedenharnElliott_swap23 {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (w : C → R) (i j k l m n l' m' n' : C) :
    (biedenharnElliottLHS T i k j l n m l' n' m' =
      biedenharnElliottRHS w T i k j l n m l' n' m') ↔
      (biedenharnElliottLHS T i j k l m n l' m' n' =
        biedenharnElliottRHS w T i j k l m n l' m' n') := by
  rw [biedenharnElliottLHS_swap23 hSym, biedenharnElliottRHS_swap23 hSym]

private lemma unprimed_outer_vanish {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (w : C → R) {Adm : C → C → C → Prop}
    (hAdm12 : ∀ a b c, Adm a b c → Adm b a c) (hAdm23 : ∀ a b c, Adm a b c → Adm a c b)
    (hZero : ∀ a b c d e f, ¬ Adm a b c → T a b c d e f = 0) {i j k l m n l' m' n' : C}
    (hUnprimed : ¬ (Adm k l m ∧ Adm m n i ∧ Adm j l n)) :
    biedenharnElliottLHS T i j k l m n l' m' n' = 0 ∧
      biedenharnElliottRHS w T i j k l m n l' m' n' = 0 := by
  have hLHS : biedenharnElliottLHS T i j k l m n l' m' n' = 0 := by
    rw [biedenharnElliottLHS, hSym.eq_zero_of_face hAdm12 hAdm23 hZero
      (fun hAll ↦ hUnprimed ⟨hAll.2.1, hAll.2.2.1, hAll.2.2.2⟩), zero_mul]
  refine ⟨hLHS, Finset.sum_eq_zero fun z _ ↦ ?_⟩
  by_cases h1 : Adm k l m
  · by_cases h2 : Adm m n i
    · rw [hZero j l n z n' l' (fun h3 ↦ hUnprimed ⟨h1, h2, h3⟩)]; ring
    · rw [hZero i m n z n' m' (fun himn ↦ h2 (hAdm23 m i n (hAdm12 i m n himn)))]; ring
  · rw [hZero k l m z m' l' h1]; ring

/-- Both sides of the Biedenharn–Elliott equation vanish identically whenever at least one of the
six outer bipyramid triples `(k, l, m)`, `(m, n, i)`, `(j, l, n)`, `(k, l', m')`, `(m', n', i)`,
or `(j, l', n')` fails a symmetric admissibility predicate `Adm`. -/
theorem biedenharnElliott_of_not_outer_adm {T : C → C → C → C → C → C → R}
    (hSym : IsTetrahedrallySymmetric T) (w : C → R) {Adm : C → C → C → Prop}
    (hAdm12 : ∀ a b c, Adm a b c → Adm b a c) (hAdm23 : ∀ a b c, Adm a b c → Adm a c b)
    (hZero : ∀ a b c d e f, ¬ Adm a b c → T a b c d e f = 0) {i j k l m n l' m' n' : C}
    (hNot : ¬ (Adm k l m ∧ Adm m n i ∧ Adm j l n ∧ Adm k l' m' ∧ Adm m' n' i ∧ Adm j l' n')) :
    biedenharnElliottLHS T i j k l m n l' m' n' =
      biedenharnElliottRHS w T i j k l m n l' m' n' := by
  by_cases hU : Adm k l m ∧ Adm m n i ∧ Adm j l n
  · rw [← biedenharnElliott_symm_primed hSym]
    obtain ⟨hL, hR⟩ := unprimed_outer_vanish hSym w hAdm12 hAdm23 hZero (l' := l) (m' := m)
      (n' := n) (fun hP ↦ hNot ⟨hU.1, hU.2.1, hU.2.2, hP.1, hP.2.1, hP.2.2⟩)
    rw [hL, hR]
  · obtain ⟨hL, hR⟩ := unprimed_outer_vanish hSym w hAdm12 hAdm23 hZero (l' := l') (m' := m')
      (n' := n') hU
    rw [hL, hR]

end BiedenharnElliott

section BiedenharnElliottReduced

/-- Canonical symmetry and outer-face reduction for `IsBiedenharnElliott` on a linearly ordered
finite colour set `C`: it suffices to verify the pentagon equation when `i ≤ j ≤ k`,
`toLex ![l, m, n] ≤ toLex ![l', m', n']`, and all six outer bipyramid triples satisfy `Adm`. -/
theorem isBiedenharnElliott_of_reduced {C R : Type*} [Fintype C] [LinearOrder C] [CommSemiring R]
    {w : C → R} {T : C → C → C → C → C → C → R} (hSym : IsTetrahedrallySymmetric T)
    {Adm : C → C → C → Prop} (hAdm12 : ∀ a b c, Adm a b c → Adm b a c)
    (hAdm23 : ∀ a b c, Adm a b c → Adm a c b)
    (hZero : ∀ a b c d e f, ¬ Adm a b c → T a b c d e f = 0)
    (hRed : ∀ i j k l m n l' m' n' : C, i ≤ j → j ≤ k →
      toLex ![l, m, n] ≤ toLex ![l', m', n'] →
      Adm k l m → Adm m n i → Adm j l n → Adm k l' m' → Adm m' n' i → Adm j l' n' →
      biedenharnElliottLHS T i j k l m n l' m' n' =
        biedenharnElliottRHS w T i j k l m n l' m' n') :
    IsBiedenharnElliott w T := by
  have hSorted : ∀ i j k l m n l' m' n' : C, i ≤ j → j ≤ k →
      biedenharnElliottLHS T i j k l m n l' m' n' =
        biedenharnElliottRHS w T i j k l m n l' m' n' := by
    intro i j k l m n l' m' n' hij hjk
    by_cases hOuter :
        Adm k l m ∧ Adm m n i ∧ Adm j l n ∧ Adm k l' m' ∧ Adm m' n' i ∧ Adm j l' n'
    · rcases hOuter with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases le_total (toLex ![l, m, n]) (toLex ![l', m', n']) with hlex | hlex
      · exact hRed i j k l m n l' m' n' hij hjk hlex h1 h2 h3 h4 h5 h6
      · rw [← biedenharnElliott_symm_primed hSym]
        exact hRed i j k l' m' n' l m n hij hjk hlex h4 h5 h6 h1 h2 h3
    · exact biedenharnElliott_of_not_outer_adm hSym w hAdm12 hAdm23 hZero hOuter
  intro i j k l m n l' m' n'
  rcases le_total i j with hij | hji <;> rcases le_total j k with hjk | hkj
  · exact hSorted i j k l m n l' m' n' hij hjk
  · rcases le_total i k with hik | hki
    · rw [← biedenharnElliott_swap23 hSym]; exact hSorted i k j l n m l' n' m' hik hkj
    · rw [← biedenharnElliott_swap23 hSym, ← biedenharnElliott_swap12 hSym]
      exact hSorted k i j n l m n' l' m' hki hij
  · rcases le_total i k with hik | hki
    · rw [← biedenharnElliott_swap12 hSym]; exact hSorted j i k m l n m' l' n' hji hik
    · rw [← biedenharnElliott_swap12 hSym, ← biedenharnElliott_swap23 hSym]
      exact hSorted j k i m n l m' n' l' hjk hki
  · rw [← biedenharnElliott_swap12 hSym, ← biedenharnElliott_swap23 hSym,
      ← biedenharnElliott_swap12 hSym]; exact hSorted k j i n m l n' m' l' hkj hji

end BiedenharnElliottReduced

/-! ### 4. Sokolov's homologically trivial even-colour subsystem and `Fin 2` benchmarks -/

section EvenEmbed

/-- Doubling embedding `x ↦ 2 * x` from `Fin n` into the even colours of `Fin (2 * n)`, linking
Turaev–Viro type order `n + 1 = (r + 1) / 2` to odd order `r = 2 * n + 1`. -/
def evenFinEmbed {n : ℕ} (x : Fin n) : Fin (2 * n) := ⟨2 * x.val, by omega⟩

theorem evenFinEmbed_def {n : ℕ} (x : Fin n) : evenFinEmbed x = ⟨2 * x.val, by omega⟩ := by rfl

@[simp, grind =] theorem val_evenFinEmbed {n : ℕ} (x : Fin n) :
    (evenFinEmbed x).val = 2 * x.val := by rfl

/-- The value of `evenFinEmbed x` is even. -/
theorem even_val_evenFinEmbed {n : ℕ} (x : Fin n) : Even (evenFinEmbed x).val :=
  ⟨x.val, by simp [two_mul]⟩

/-- The doubling embedding `evenFinEmbed` is injective. -/
theorem evenFinEmbed_injective {n : ℕ} : Function.Injective (@evenFinEmbed n) := by
  intro x y h; ext; have hval := congrArg Fin.val h; simp only [val_evenFinEmbed] at hval; omega

/-- A colour in `Fin (2 * n)` lies in the range of `evenFinEmbed` iff its value is even. -/
theorem exists_evenFinEmbed_iff {n : ℕ} (y : Fin (2 * n)) :
    (∃ x : Fin n, evenFinEmbed x = y) ↔ Even y.val :=
  ⟨by rintro ⟨x, rfl⟩; exact even_val_evenFinEmbed x,
    by rintro ⟨k, hk⟩; exact ⟨⟨k, by omega⟩, Fin.ext (by simp only [val_evenFinEmbed]; omega)⟩⟩

/-- Even-colour weight restriction `w'(i) = w(2i)` on `Fin n` induced by `w : Fin (2 * n) → R`. -/
def evenWeight {n : ℕ} {R : Type*} (w : Fin (2 * n) → R) (i : Fin n) : R := w (evenFinEmbed i)

theorem evenWeight_def {n : ℕ} {R : Type*} (w : Fin (2 * n) → R) :
    evenWeight w = fun i ↦ w (evenFinEmbed i) := by rfl

/-- Pointwise evaluation of the even-colour weight restriction `evenWeight`. -/
@[grind =] theorem evenWeight_apply {n : ℕ} {R : Type*} (w : Fin (2 * n) → R) (i : Fin n) :
    evenWeight w i = w (evenFinEmbed i) := by rfl

/-- Even-colour `6j`-symbol restriction `T'(i, j, k, l, m, p) = T(2i, 2j, 2k, 2l, 2m, 2p)` on
`Fin n` induced by `T` on `Fin (2 * n)`. -/
def evenSixJ {n : ℕ} {R : Type*}
    (T : Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → R)
    (i j k l m p : Fin n) : R :=
  T (evenFinEmbed i) (evenFinEmbed j) (evenFinEmbed k)
    (evenFinEmbed l) (evenFinEmbed m) (evenFinEmbed p)

theorem evenSixJ_def {n : ℕ} {R : Type*}
    (T : Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → R) :
    evenSixJ T = fun i j k l m p ↦ T (evenFinEmbed i) (evenFinEmbed j) (evenFinEmbed k)
      (evenFinEmbed l) (evenFinEmbed m) (evenFinEmbed p) := by rfl

/-- Pointwise evaluation of the even-colour `6j`-symbol restriction `evenSixJ`. -/
@[grind =] theorem evenSixJ_apply {n : ℕ} {R : Type*}
    (T : Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → R)
    (i j k l m p : Fin n) :
    evenSixJ T i j k l m p = T (evenFinEmbed i) (evenFinEmbed j) (evenFinEmbed k)
      (evenFinEmbed l) (evenFinEmbed m) (evenFinEmbed p) := by rfl

end EvenEmbed

section EvenZero

variable {n : ℕ} {R : Type*} [Zero R]

/-- Zero-extended homologically trivial weight on `Fin (2 * n)` supported on even colours. -/
def homologicallyTrivialWeight (w' : Fin n → R) (y : Fin (2 * n)) : R :=
  if y.val % 2 = 0 then w' ⟨y.val / 2, by omega⟩ else 0

theorem homologicallyTrivialWeight_def (w' : Fin n → R) (y : Fin (2 * n)) :
    homologicallyTrivialWeight w' y = if y.val % 2 = 0 then w' ⟨y.val / 2, by omega⟩ else 0 := by
      rfl

@[simp, grind =] theorem homologicallyTrivialWeight_evenFinEmbed (w' : Fin n → R) (x : Fin n) :
    homologicallyTrivialWeight w' (evenFinEmbed x) = w' x := by
  have hmod : (2 * x.val) % 2 = 0 := by omega
  simp [homologicallyTrivialWeight, hmod]

/-- The zero-extended weight `homologicallyTrivialWeight w'` vanishes on odd colours. -/
theorem homologicallyTrivialWeight_eq_zero_of_not_even
    (w' : Fin n → R) {y : Fin (2 * n)} (hy : ¬ Even y.val) :
    homologicallyTrivialWeight w' y = 0 := by
  have hmod : y.val % 2 ≠ 0 := fun h0 ↦ hy ⟨y.val / 2, by omega⟩
  simp [homologicallyTrivialWeight, hmod]

@[simp, grind =] theorem evenWeight_homologicallyTrivialWeight (w' : Fin n → R) :
    evenWeight (homologicallyTrivialWeight w') = w' := by ext x; simp [evenWeight_apply]

/-- Zero-extended homologically trivial `6j`-symbol on `Fin (2 * n)` supported on all-even
`6`-tuples. -/
def homologicallyTrivialSixJ
    (T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) (a b c d e f : Fin (2 * n)) : R :=
  if a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 ∧ d.val % 2 = 0 ∧ e.val % 2 = 0 ∧
    f.val % 2 = 0 then
    T' ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩
      ⟨d.val / 2, by omega⟩ ⟨e.val / 2, by omega⟩ ⟨f.val / 2, by omega⟩
  else 0

theorem homologicallyTrivialSixJ_def
    (T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) (a b c d e f : Fin (2 * n)) :
    homologicallyTrivialSixJ T' a b c d e f =
      if a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 ∧ d.val % 2 = 0 ∧ e.val % 2 = 0 ∧
        f.val % 2 = 0 then
        T' ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩
          ⟨d.val / 2, by omega⟩ ⟨e.val / 2, by omega⟩ ⟨f.val / 2, by omega⟩
      else 0 := by rfl

@[simp, grind =] theorem homologicallyTrivialSixJ_evenFinEmbed
    (T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) (i j k l m p : Fin n) :
    homologicallyTrivialSixJ T' (evenFinEmbed i) (evenFinEmbed j) (evenFinEmbed k)
      (evenFinEmbed l) (evenFinEmbed m) (evenFinEmbed p) = T' i j k l m p := by
  simp [homologicallyTrivialSixJ, Nat.mul_mod_right]

@[simp, grind =] theorem evenSixJ_homologicallyTrivialSixJ
    (T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) :
    evenSixJ (homologicallyTrivialSixJ T') = T' := by
  ext i j k l m p; simp [evenSixJ_apply]

/-- `homologicallyTrivialSixJ` automatically satisfies the face-sum parity selection rule on
`Fin (2 * n)`. -/
theorem homologicallyTrivialSixJ_eq_zero_of_not_even_face_sum
    (T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R)
    (a b c d e f : Fin (2 * n)) (hOdd : ¬ Even (c.val + d.val + e.val)) :
    homologicallyTrivialSixJ T' a b c d e f = 0 := by
  rw [homologicallyTrivialSixJ, ite_eq_right_iff]
  rintro ⟨-, -, hc, hd, he, -⟩
  exact False.elim (hOdd ⟨c.val / 2 + d.val / 2 + e.val / 2, by omega⟩)

private lemma evenFinEmbed_half {x : Fin (2 * n)} (hx : x.val % 2 = 0) :
    evenFinEmbed (⟨x.val / 2, by omega⟩ : Fin n) = x :=
  Fin.ext (by simp only [val_evenFinEmbed]; omega)

private lemma homologicallyTrivialSixJ_eq_zero
    (T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) {a b c d e f : Fin (2 * n)}
    (h : ¬ (a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 ∧ d.val % 2 = 0 ∧ e.val % 2 = 0 ∧
      f.val % 2 = 0)) :
    homologicallyTrivialSixJ T' a b c d e f = 0 := by simp [homologicallyTrivialSixJ, h]

private lemma lift_even_eq {T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R}
    {π : Fin 6 → Fin 6} (hπ : Function.Surjective π)
    (hEq : ∀ x : Fin 6 → Fin n,
      T' (x (π 0)) (x (π 1)) (x (π 2)) (x (π 3)) (x (π 4)) (x (π 5)) =
        T' (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) (y : Fin 6 → Fin (2 * n)) :
    homologicallyTrivialSixJ T' (y (π 0)) (y (π 1)) (y (π 2)) (y (π 3)) (y (π 4)) (y (π 5)) =
      homologicallyTrivialSixJ T' (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) := by
  by_cases hall : ∀ r : Fin 6, (y r).val % 2 = 0
  · let x : Fin 6 → Fin n := fun r ↦ ⟨(y r).val / 2, by omega⟩
    have hy : ∀ r, y r = evenFinEmbed (x r) := fun r ↦ (evenFinEmbed_half (hall r)).symm
    conv_lhs => rw [hy (π 0), hy (π 1), hy (π 2), hy (π 3), hy (π 4), hy (π 5)]
    conv_rhs => rw [hy 0, hy 1, hy 2, hy 3, hy 4, hy 5]
    simp only [homologicallyTrivialSixJ_evenFinEmbed]; exact hEq x
  · have h1 : ¬ ((y 0).val % 2 = 0 ∧ (y 1).val % 2 = 0 ∧ (y 2).val % 2 = 0 ∧
        (y 3).val % 2 = 0 ∧ (y 4).val % 2 = 0 ∧ (y 5).val % 2 = 0) := by
      intro hAll; apply hall; intro r; fin_cases r <;> tauto
    have h2 : ¬ ((y (π 0)).val % 2 = 0 ∧ (y (π 1)).val % 2 = 0 ∧ (y (π 2)).val % 2 = 0 ∧
        (y (π 3)).val % 2 = 0 ∧ (y (π 4)).val % 2 = 0 ∧ (y (π 5)).val % 2 = 0) := by
      intro hAll; apply hall; intro r; obtain ⟨s, rfl⟩ := hπ r; fin_cases s <;> tauto
    rw [homologicallyTrivialSixJ_eq_zero T' h2, homologicallyTrivialSixJ_eq_zero T' h1]

/-- `homologicallyTrivialSixJ T'` is tetrahedrally symmetric on `Fin (2 * n)` if and only if `T'`
is tetrahedrally symmetric on `Fin n`. -/
@[simp, grind =] theorem isTetrahedrallySymmetric_homologicallyTrivialSixJ_iff
    {T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R} :
    IsTetrahedrallySymmetric (homologicallyTrivialSixJ T') ↔ IsTetrahedrallySymmetric T' := by
  refine ⟨fun h ↦ by simpa only [homologicallyTrivialSixJ_evenFinEmbed] using
    IsTetrahedrallySymmetric.comp h (@evenFinEmbed n), fun h ↦ isTetrahedrallySymmetric_iff.mpr
      ⟨fun a b c d e f ↦ lift_even_eq (π := ![0, 2, 1, 3, 5, 4]) (by decide)
        (fun x ↦ h.swap23 _ _ _ _ _ _) ![a, b, c, d, e, f],
      fun a b c d e f ↦ lift_even_eq (π := ![2, 1, 0, 5, 4, 3]) (by decide)
        (fun x ↦ h.swap13 _ _ _ _ _ _) ![a, b, c, d, e, f],
      fun a b c d e f ↦ lift_even_eq (π := ![0, 5, 4, 3, 2, 1]) (by decide)
        (fun x ↦ h.flip23 _ _ _ _ _ _) ![a, b, c, d, e, f]⟩⟩

end EvenZero

section EvenSystem

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- **Sokolov's Homologically Trivial Even-Colour Subsystem Theorem**: if `(w, T)` is a
Turaev–Viro type `6j`-system on `Fin (2 * n)` satisfying the face-sum parity selection rule
`¬ Even (n'.1 + z.1 + n''.1) → T i m' n' z n'' m'' = 0`, then `(evenWeight w, evenSixJ T)` is a
Turaev–Viro type `6j`-system on `Fin n`. -/
theorem IsTuraevViroSystem.evenRestriction {w : Fin (2 * n) → R}
    {T : Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → R}
    (hTV : IsTuraevViroSystem w T)
    (hParity : ∀ i m' n' z n'' m'', ¬ Even (n'.val + z.val + n''.val) → T i m' n' z n'' m'' = 0) :
    IsTuraevViroSystem (evenWeight w) (evenSixJ T) := by
  refine ⟨hTV.1.comp evenFinEmbed, fun i j k l m p l' m' p' ↦ ?_⟩
  have hEq := hTV.2 (evenFinEmbed i) (evenFinEmbed j) (evenFinEmbed k) (evenFinEmbed l)
    (evenFinEmbed m) (evenFinEmbed p) (evenFinEmbed l') (evenFinEmbed m') (evenFinEmbed p')
  simp only [biedenharnElliottLHS, biedenharnElliottRHS, evenWeight_apply, evenSixJ_apply] at hEq ⊢
  rw [hEq]
  let emb : Fin n ↪ Fin (2 * n) := ⟨evenFinEmbed, evenFinEmbed_injective⟩
  let F : Fin (2 * n) → R := fun z ↦
    w z * T (evenFinEmbed i) (evenFinEmbed m) (evenFinEmbed p) z
        (evenFinEmbed p') (evenFinEmbed m') *
      T (evenFinEmbed j) (evenFinEmbed l) (evenFinEmbed p) z
        (evenFinEmbed p') (evenFinEmbed l') *
      T (evenFinEmbed k) (evenFinEmbed l) (evenFinEmbed m) z
        (evenFinEmbed m') (evenFinEmbed l')
  change ∑ z : Fin (2 * n), F z = ∑ x : Fin n, F (emb x)
  rw [← Finset.sum_map Finset.univ emb F]
  refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_).symm
  have hzNotEven : ¬ Even z.val := by rw [← exists_evenFinEmbed_iff]; simpa [emb] using hz
  have hFaceOdd : ¬ Even ((evenFinEmbed p).val + z.val + (evenFinEmbed p').val) := by
    rintro ⟨r, hr⟩
    exact hzNotEven ⟨r - p.val - p'.val, by simp only [val_evenFinEmbed] at hr; omega⟩
  dsimp only [F]; rw [hParity _ _ _ _ _ _ hFaceOdd]; ring

/-- `(homologicallyTrivialWeight w', homologicallyTrivialSixJ T')` satisfies the Biedenharn–Elliott
identity on `Fin (2 * n)` if and only if `(w', T')` satisfies it on `Fin n`. -/
@[simp, grind =] theorem isBiedenharnElliott_homologicallyTrivial_iff
    {w' : Fin n → R} {T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R} :
    IsBiedenharnElliott (homologicallyTrivialWeight w') (homologicallyTrivialSixJ T') ↔
      IsBiedenharnElliott w' T' := by
  let emb : Fin n ↪ Fin (2 * n) := ⟨evenFinEmbed, evenFinEmbed_injective⟩
  have hSumEven : ∀ i j k l m p l' m' p' : Fin n,
      biedenharnElliottRHS (homologicallyTrivialWeight w') (homologicallyTrivialSixJ T')
        (evenFinEmbed i) (evenFinEmbed j) (evenFinEmbed k) (evenFinEmbed l) (evenFinEmbed m)
        (evenFinEmbed p) (evenFinEmbed l') (evenFinEmbed m') (evenFinEmbed p') =
      biedenharnElliottRHS w' T' i j k l m p l' m' p' := by
    intro i j k l m p l' m' p'; simp only [biedenharnElliottRHS]
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun z _ ↦ ?_; simp [emb]
    · intro z _ hz
      have hzNotEven : ¬ Even z.val := by rw [← exists_evenFinEmbed_iff]; simpa [emb] using hz
      rw [homologicallyTrivialWeight_eq_zero_of_not_even w' hzNotEven]; ring
  refine ⟨fun hBE i j k l m p l' m' p' ↦ ?_, fun hBE a b c d e f d' e' f' ↦ ?_⟩
  · have h := hBE (evenFinEmbed i) (evenFinEmbed j) (evenFinEmbed k) (evenFinEmbed l)
      (evenFinEmbed m) (evenFinEmbed p) (evenFinEmbed l') (evenFinEmbed m') (evenFinEmbed p')
    rw [hSumEven] at h; simpa [biedenharnElliottLHS] using h
  · by_cases hAll : a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 ∧
        d.val % 2 = 0 ∧ e.val % 2 = 0 ∧ f.val % 2 = 0 ∧ d'.val % 2 = 0 ∧ e'.val % 2 = 0 ∧
          f'.val % 2 = 0
    · rcases hAll with ⟨ha, hb, hc, hd, he, hf, hd', he', hf'⟩
      rw [← evenFinEmbed_half ha, ← evenFinEmbed_half hb, ← evenFinEmbed_half hc,
        ← evenFinEmbed_half hd, ← evenFinEmbed_half he, ← evenFinEmbed_half hf,
        ← evenFinEmbed_half hd', ← evenFinEmbed_half he', ← evenFinEmbed_half hf', hSumEven]
      simpa [biedenharnElliottLHS] using hBE _ _ _ _ _ _ _ _ _
    · have hLHS : biedenharnElliottLHS (homologicallyTrivialSixJ T') a b c d e f d' e' f' = 0 := by
        rw [biedenharnElliottLHS]
        by_cases h1 :
            a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 ∧ d.val % 2 = 0 ∧ e.val % 2 = 0 ∧
              f.val % 2 = 0
        · rw [homologicallyTrivialSixJ_eq_zero T' (a := a) (b := b) (c := c) (d := d') (e := e')
            (f := f') (by tauto), mul_zero]
        · rw [homologicallyTrivialSixJ_eq_zero T' h1, zero_mul]
      rw [hLHS, biedenharnElliottRHS]
      refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
      by_cases hF1 : a.val % 2 = 0 ∧ e.val % 2 = 0 ∧ f.val % 2 = 0 ∧
          z.val % 2 = 0 ∧ f'.val % 2 = 0 ∧ e'.val % 2 = 0
      · by_cases hF2 : b.val % 2 = 0 ∧ d.val % 2 = 0 ∧ f.val % 2 = 0 ∧
            z.val % 2 = 0 ∧ f'.val % 2 = 0 ∧ d'.val % 2 = 0
        · rw [homologicallyTrivialSixJ_eq_zero T' (a := c) (b := d) (c := e) (d := z) (e := e')
            (f := d') (by tauto)]; ring
        · rw [homologicallyTrivialSixJ_eq_zero T' hF2]; ring
      · rw [homologicallyTrivialSixJ_eq_zero T' hF1]; ring

/-- Equivalence between Turaev–Viro type `6j`-systems on `Fin n` and their homologically trivial
zero-extensions on `Fin (2 * n)`. -/
@[simp, grind =] theorem isTuraevViroSystem_homologicallyTrivial_iff
    {w' : Fin n → R} {T' : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R} :
    IsTuraevViroSystem (homologicallyTrivialWeight w') (homologicallyTrivialSixJ T') ↔
      IsTuraevViroSystem w' T' := by simp [IsTuraevViroSystem]

end EvenSystem

/-! #### Concrete positive, negative, and parity-sharpness benchmarks on `Fin 2` over `ℚ` -/

section Benchmarks

/-- Unit colour weights `w ≡ 1` on `Fin 2` over `ℚ` for the untwisted `ℤ/2ℤ` cohomology system. -/
def zmod2Weight : Fin 2 → ℚ := fun _ ↦ 1

/-- Untwisted `ℤ/2ℤ` cohomology `6j`-symbol on `Fin 2` over `ℚ`, equal to `1` when all four
tetrahedral face sums are even and `0` otherwise. -/
def zmod2SixJ (i j k l m n : Fin 2) : ℚ :=
  if (i.val + j.val + k.val) % 2 = 0 ∧ (k.val + l.val + m.val) % 2 = 0 ∧
      (m.val + n.val + i.val) % 2 = 0 ∧ (j.val + l.val + n.val) % 2 = 0 then 1 else 0

@[simp, grind =] theorem zmod2SixJ_zero : zmod2SixJ 0 0 0 0 0 0 = 1 := by rfl

@[simp, grind =] theorem zmod2SixJ_apex_one : zmod2SixJ 0 0 0 1 1 1 = 1 := by rfl

@[simp, grind =] theorem zmod2SixJ_one_zero_eq_zero : zmod2SixJ 1 0 0 0 0 0 = 0 := by rfl

/-- `zmod2SixJ` is tetrahedrally symmetric on `Fin 2`. -/
theorem isTetrahedrallySymmetric_zmod2 : IsTetrahedrallySymmetric zmod2SixJ :=
  isTetrahedrallySymmetric_iff.mpr ⟨by decide, by decide, by decide⟩

/-- Positive non-constant benchmark: `(zmod2Weight, zmod2SixJ)` is a genuine `IsTuraevViroSystem`
on `Fin 2` over `ℚ`. -/
theorem isTuraevViroSystem_zmod2 : IsTuraevViroSystem zmod2Weight zmod2SixJ := by
  refine ⟨isTetrahedrallySymmetric_zmod2, ?_⟩
  refine isBiedenharnElliott_of_reduced isTetrahedrallySymmetric_zmod2
    (Adm := fun a b c : Fin 2 ↦ (a.val + b.val + c.val) % 2 = 0)
    (fun a b c h ↦ by omega) (fun a b c h ↦ by omega)
    (fun a b c d e f h ↦ by simp [zmod2SixJ, h]) ?_
  intro i j k l m n l' m' n' _ _ _ hklm hmni hjln hklm' hmni' hjln'
  have hijk : (i.val + j.val + k.val) % 2 = 0 := by omega
  have hLHS : biedenharnElliottLHS zmod2SixJ i j k l m n l' m' n' = 1 := by
    simp [biedenharnElliottLHS, zmod2SixJ, hijk, hklm, hmni, hjln, hklm', hmni', hjln']
  rw [hLHS, biedenharnElliottRHS, Fin.sum_univ_two]
  have himn : (i.val + m.val + n.val) % 2 = 0 := by omega
  have hnmi' : (n'.val + m'.val + i.val) % 2 = 0 := by omega
  have hnlj' : (n'.val + l'.val + j.val) % 2 = 0 := by omega
  have hmlk' : (m'.val + l'.val + k.val) % 2 = 0 := by omega
  rcases (by omega : (n.val + n'.val) % 2 = 0 ∨ (n.val + n'.val) % 2 = 1) with hpar | hpar
  · have hmm' : (m.val + m'.val) % 2 = 0 := by omega
    have hll' : (l.val + l'.val) % 2 = 0 := by omega
    have hn1 : (n.val + 1 + n'.val) % 2 ≠ 0 := by omega
    simp [zmod2Weight, zmod2SixJ, himn, hnmi', hjln, hnlj', hklm, hmlk', hpar, hmm', hll', hn1]
  · have hn0 : (n.val + n'.val) % 2 ≠ 0 := by omega
    have hm1 : (m.val + 1 + m'.val) % 2 = 0 := by omega
    have hl1 : (l.val + 1 + l'.val) % 2 = 0 := by omega
    have hn1 : (n.val + 1 + n'.val) % 2 = 0 := by omega
    simp [zmod2Weight, zmod2SixJ, himn, hnmi', hjln, hnlj', hklm, hmlk', hn0, hm1, hl1, hn1]

/-- Constant-one six-argument symbol on `Fin 2` over `ℚ`. -/
def constOneSixJ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := fun _ _ _ _ _ _ ↦ 1

/-- `constOneSixJ` is tetrahedrally symmetric. -/
theorem isTetrahedrallySymmetric_constOneSixJ : IsTetrahedrallySymmetric constOneSixJ := by
  intro _ _ _ _ _ _ _; rfl

/-- Negative benchmark: `(zmod2Weight, constOneSixJ)` is tetrahedrally symmetric on `Fin 2` over
`ℚ`, yet fails `IsBiedenharnElliott` (and hence fails `IsTuraevViroSystem`). -/
theorem not_isTuraevViroSystem_zmod2Weight_constOneSixJ :
    ¬ IsTuraevViroSystem zmod2Weight constOneSixJ := by
  rintro ⟨-, hBE⟩
  have h := hBE 0 0 0 0 0 0 0 0 0
  simp [biedenharnElliottLHS, biedenharnElliottRHS, zmod2Weight, constOneSixJ] at h

/-- Uniform half-weight `w ≡ 1 / 2` on `Fin (2 * 1)` over `ℚ`. -/
def halfWeight : Fin (2 * 1) → ℚ := fun _ ↦ 1 / 2

/-- `(halfWeight, constOneSixJ)` is a genuine `IsTuraevViroSystem` on `Fin (2 * 1)` over `ℚ` that
violates face-sum parity (`constOneSixJ 0 0 0 1 0 0 = 1 ≠ 0`). -/
theorem isTuraevViroSystem_halfWeight_constOneSixJ :
    IsTuraevViroSystem halfWeight constOneSixJ := by
  refine ⟨isTetrahedrallySymmetric_constOneSixJ, fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  simp [biedenharnElliottLHS, biedenharnElliottRHS, halfWeight, constOneSixJ]

/-- Sharpness of the face-sum parity hypothesis in `IsTuraevViroSystem.evenRestriction`:
restricting the parity-violating system `(halfWeight, constOneSixJ)` from `Fin (2 * 1)` to `Fin 1`
fails `IsTuraevViroSystem`. -/
theorem not_isTuraevViroSystem_evenRestriction_halfWeight :
    ¬ IsTuraevViroSystem (evenWeight halfWeight) (evenSixJ constOneSixJ) := by
  rintro ⟨-, hBE⟩
  have h := hBE 0 0 0 0 0 0 0 0 0
  simp [biedenharnElliottLHS, biedenharnElliottRHS, evenWeight_apply, evenSixJ_apply,
    halfWeight, constOneSixJ] at h

end Benchmarks

end PaperLib.TuraevViro
