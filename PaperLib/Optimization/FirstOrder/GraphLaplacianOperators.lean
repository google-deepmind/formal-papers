/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Vector-Valued Graph Laplacian, Signless Laplacian, and Dart Operators

Graph degree, Laplacian, signless Laplacian, oriented dart incidence, and dart boundary operators
on node signals $V \to E$ and dart signals $G.\mathrm{Dart} \to E$ over a finite simple graph $G$,
including operator-splitting identities, inner-product adjointness, kernel characterization, and
exact range surjectivity onto zero-sum node signals over finite-dimensional real inner product
spaces.

## Main declarations

* **Operators (`Optimization`)**: `graphDegOp`, `graphLapOp`, `graphSignlessLapOp`,
  `dartIncidence`, `dartBoundary`.
* **Linearity & splitting identities**: `graphLapOp_add`, `graphLapOp_sub`, `graphLapOp_smul`,
  `graphLapOp_const`, `graphSignlessLapOp_add`, `graphSignlessLapOp_sub`,
  `graphSignlessLapOp_smul`, `dartIncidence_add`, `dartIncidence_sub`, `dartIncidence_smul`,
  `dartIncidence_const`, `dartBoundary_add`, `dartBoundary_sub`, `dartBoundary_smul`,
  `two_smul_graphDegOp_eq`, `dartBoundary_dartIncidence`, `sum_graphLapOp_eq_zero`.
* **Inner-product forms, kernel & range**: `sum_inner_dartBoundary`, `sum_inner_graphLapOp`,
  `sum_inner_graphLapOp_bilin`, `sum_inner_graphSignlessLapOp_bilin`,
  `sum_inner_graphSignlessLapOp`, `graphLapOp_eq_zero_iff_const`,
  `exists_dartBoundary_eq_of_sum_eq_zero`, `exists_graphLapOp_range_fin2`,
  `exists_graphLapOp_disconnected_nonconst_fin2`.

## References

* Abhishek Bhardwaj, Wilhiam de Carvalho, Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin,
  *Communication-Censored-ADMM for Electric Vehicle Charging in Unbalanced Distribution Grids*,
  arXiv:2207.12664 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Optimization

section Operators

/-- Degree operator $(D x)_v = \deg(v) x_v$ on node signals $V \to E$. -/
@[expose] def graphDegOp {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [SMul ℝ E] (x : V → E) (v : V) : E :=
  (G.degree v : ℝ) • x v

theorem graphDegOp_def {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [SMul ℝ E] (x : V → E) (v : V) :
    graphDegOp G x v = (G.degree v : ℝ) • x v := rfl

@[simp, grind =]
theorem graphDegOp_apply {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [SMul ℝ E] (x : V → E) (v : V) :
    graphDegOp G x v = (G.degree v : ℝ) • x v := rfl

/-- Graph Laplacian operator $(L_- x)_v = \sum_{u \in N(v)} (x_v - x_u)$ on $V \to E$. -/
@[expose] def graphLapOp {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] (x : V → E) (v : V) : E :=
  ∑ u ∈ G.neighborFinset v, (x v - x u)

theorem graphLapOp_def {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] (x : V → E) (v : V) :
    graphLapOp G x v = ∑ u ∈ G.neighborFinset v, (x v - x u) := rfl

@[simp, grind =]
theorem graphLapOp_apply {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] (x : V → E) (v : V) :
    graphLapOp G x v = ∑ u ∈ G.neighborFinset v, (x v - x u) := rfl

/-- Signless graph Laplacian operator $(L_+ x)_v = \sum_{u \in N(v)} (x_v + x_u)$ on $V \to E$. -/
@[expose] def graphSignlessLapOp {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommMonoid E] (x : V → E) (v : V) : E :=
  ∑ u ∈ G.neighborFinset v, (x v + x u)

theorem graphSignlessLapOp_def {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommMonoid E] (x : V → E) (v : V) :
    graphSignlessLapOp G x v = ∑ u ∈ G.neighborFinset v, (x v + x u) := rfl

@[simp, grind =]
theorem graphSignlessLapOp_apply {V E : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommMonoid E] (x : V → E) (v : V) :
    graphSignlessLapOp G x v = ∑ u ∈ G.neighborFinset v, (x v + x u) := rfl

/-- Oriented dart incidence operator $(B^\top x)_d = x_{d.\mathrm{fst}} - x_{d.\mathrm{snd}}$. -/
@[expose] def dartIncidence {V E : Type*} (G : SimpleGraph V) [Sub E] (x : V → E)
    (d : G.Dart) : E :=
  x d.fst - x d.snd

theorem dartIncidence_def {V E : Type*} (G : SimpleGraph V) [Sub E] (x : V → E) (d : G.Dart) :
    dartIncidence G x d = x d.fst - x d.snd := rfl

@[simp, grind =]
theorem dartIncidence_apply {V E : Type*} (G : SimpleGraph V) [Sub E] (x : V → E) (d : G.Dart) :
    dartIncidence G x d = x d.fst - x d.snd := rfl

/-- Dart boundary operator
$(B q)_v = \frac{1}{2} \sum_{d.\mathrm{fst} = v} (q_d - q_{d.\mathrm{symm}})$
on $G.\mathrm{Dart} \to E$. -/
@[expose] def dartBoundary {V E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (q : G.Dart → E) (v : V) : E :=
  (1 / 2 : ℝ) • ∑ d : G.Dart, if d.fst = v then q d - q d.symm else 0

theorem dartBoundary_def {V E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (q : G.Dart → E) (v : V) :
    dartBoundary G q v =
      (1 / 2 : ℝ) • ∑ d : G.Dart, if d.fst = v then q d - q d.symm else 0 := rfl

@[simp, grind =]
theorem dartBoundary_apply {V E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (q : G.Dart → E) (v : V) :
    dartBoundary G q v =
      (1 / 2 : ℝ) • ∑ d : G.Dart, if d.fst = v then q d - q d.symm else 0 := rfl

end Operators

section Linearity

lemma graphLapOp_add {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] (x y : V → E) :
    graphLapOp G (x + y) = graphLapOp G x + graphLapOp G y := by
  ext v; simp [Finset.sum_add_distrib, sub_add_sub_comm]

lemma graphLapOp_sub {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] (x y : V → E) :
    graphLapOp G (x - y) = graphLapOp G x - graphLapOp G y := by
  ext v; simp only [graphLapOp_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ sub_sub_sub_comm _ _ _ _

lemma graphLapOp_smul {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] [Module ℝ E] (a : ℝ) (x : V → E) :
    graphLapOp G (a • x) = a • graphLapOp G x := by
  ext v
  simp only [Pi.smul_apply, graphLapOp_apply]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (smul_sub a (x v) (x u)).symm

lemma graphLapOp_const {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] (c : E) : graphLapOp G (fun _ : V ↦ c) = 0 := by
  ext v; simp only [graphLapOp_apply, Pi.zero_apply, sub_self, Finset.sum_const_zero]

lemma graphSignlessLapOp_add {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommMonoid E] (x y : V → E) :
    graphSignlessLapOp G (x + y) = graphSignlessLapOp G x + graphSignlessLapOp G y := by
  ext v; simp [Finset.sum_add_distrib, add_add_add_comm]

lemma graphSignlessLapOp_sub {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] (x y : V → E) :
    graphSignlessLapOp G (x - y) = graphSignlessLapOp G x - graphSignlessLapOp G y := by
  ext v; simp only [graphSignlessLapOp_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by abel

lemma graphSignlessLapOp_smul {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] [Module ℝ E] (a : ℝ) (x : V → E) :
    graphSignlessLapOp G (a • x) = a • graphSignlessLapOp G x := by
  ext v
  simp only [Pi.smul_apply, graphSignlessLapOp_apply]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (smul_add a (x v) (x u)).symm

lemma dartIncidence_add {V E : Type*} (G : SimpleGraph V) [AddCommGroup E] (x y : V → E) :
    dartIncidence G (x + y) = dartIncidence G x + dartIncidence G y := by
  ext d; simp [sub_add_sub_comm]

lemma dartIncidence_sub {V E : Type*} (G : SimpleGraph V) [AddCommGroup E] (x y : V → E) :
    dartIncidence G (x - y) = dartIncidence G x - dartIncidence G y := by
  ext d; simp [sub_sub_sub_comm]

lemma dartIncidence_smul {V E : Type*} (G : SimpleGraph V) [AddCommGroup E] [Module ℝ E]
    (a : ℝ) (x : V → E) :
    dartIncidence G (a • x) = a • dartIncidence G x := by
  ext d; simp [smul_sub]

lemma dartIncidence_const {V E : Type*} (G : SimpleGraph V) [AddCommGroup E] (c : E) :
    dartIncidence G (fun _ : V ↦ c) = 0 := by
  ext d; simp

lemma dartBoundary_add {V E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (p q : G.Dart → E) :
    dartBoundary G (p + q) = dartBoundary G p + dartBoundary G q := by
  ext v
  simp only [dartBoundary_apply, Pi.add_apply, ← smul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> [abel; simp]

lemma dartBoundary_sub {V E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (p q : G.Dart → E) :
    dartBoundary G (p - q) = dartBoundary G p - dartBoundary G q := by
  ext v
  simp only [dartBoundary_apply, Pi.sub_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> [abel; simp]

lemma dartBoundary_smul {V E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (a : ℝ) (q : G.Dart → E) :
    dartBoundary G (a • q) = a • dartBoundary G q := by
  ext v
  simp only [dartBoundary_apply, Pi.smul_apply]
  rw [smul_comm a (1 / 2 : ℝ)]
  congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp [smul_sub]

private lemma sum_dart_fst_eq_neighbor {V M : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [AddCommMonoid M] (v : V) (h : V → M) :
    (∑ d : G.Dart, if d.fst = v then h d.snd else 0) =
      ∑ u ∈ G.neighborFinset v, h u := by
  classical
  let s := Finset.univ.filter fun d : G.Dart ↦ d.fst = v
  let e : s ≃ G.neighborFinset v :=
    { toFun := fun d ↦ ⟨d.val.snd, (G.mem_neighborFinset v _).mpr <| by
        have hd : d.val.fst = v := (Finset.mem_filter.mp d.property).2
        simpa only [hd] using d.val.adj⟩
      invFun := fun u ↦ ⟨⟨(v, u.val), (G.mem_neighborFinset v u.val).mp u.property⟩, by simp [s]⟩
      left_inv := fun ⟨d, hd⟩ ↦ Subtype.ext <| SimpleGraph.Dart.ext _ _ <|
        Prod.ext (Finset.mem_filter.mp hd).2.symm rfl
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext rfl }
  rw [← Finset.sum_filter (p := fun d : G.Dart ↦ d.fst = v)]
  change (∑ d ∈ s, h d.snd) = ∑ u ∈ G.neighborFinset v, h u
  rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort (G.neighborFinset v)]
  exact Fintype.sum_equiv e (fun d ↦ h d.val.snd) (fun u ↦ h u.val) fun _ ↦ rfl

/-- Operator splitting identity $2 D x = L_- x + L_+ x$. -/
theorem two_smul_graphDegOp_eq {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] [Module ℝ E] (x : V → E) :
    (2 : ℝ) • graphDegOp G x = graphLapOp G x + graphSignlessLapOp G x := by
  ext v
  simp only [Pi.smul_apply, Pi.add_apply, graphDegOp_apply, graphLapOp_apply,
    graphSignlessLapOp_apply, ← Finset.sum_add_distrib]
  have hsum : ∑ u ∈ G.neighborFinset v, ((x v - x u) + (x v + x u)) =
      ∑ _u ∈ G.neighborFinset v, (2 : ℝ) • x v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [two_smul]; abel
  rw [hsum, Finset.sum_const, ← G.card_neighborFinset_eq_degree, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, mul_comm]

/-- `dartBoundary` applied to `dartIncidence` equals `graphLapOp`. -/
theorem dartBoundary_dartIncidence {V E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (x : V → E) :
    dartBoundary G (dartIncidence G x) = graphLapOp G x := by
  ext v
  have hsymm : ∀ d : G.Dart, d.symm.fst = d.snd ∧ d.symm.snd = d.fst := fun _ ↦ ⟨rfl, rfl⟩
  simp only [dartBoundary_apply, dartIncidence_apply, hsymm]
  have hsplit : (∑ d : G.Dart, if d.fst = v then (x d.fst - x d.snd) - (x d.snd - x d.fst) else 0) =
      (2 : ℝ) • ∑ d : G.Dart, if d.fst = v then x v - x d.snd else 0 := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h
    · rw [h, two_smul]; abel
    · simp
  have hsum : (∑ d : G.Dart, if d.fst = v then x v - x d.snd else 0) =
      ∑ u ∈ G.neighborFinset v, (x v - x u) :=
    sum_dart_fst_eq_neighbor G v fun u ↦ x v - x u
  rw [hsplit, hsum, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, graphLapOp_apply]

private lemma sum_ite_fst_eq {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (v₀ : V) (a : M) : (∑ v : V, if v₀ = v then a else 0) = a :=
  (Finset.sum_eq_single v₀ (fun _ _ hv ↦ by simp [Ne.symm hv])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)

/-- The vertex sum of `graphLapOp G x` vanishes for every node signal `x`. -/
theorem sum_graphLapOp_eq_zero {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] [Module ℝ E] (x : V → E) :
    ∑ v : V, graphLapOp G x v = 0 := by
  classical
  have h1 : ∑ v : V, graphLapOp G x v = ∑ d : G.Dart, (x d.fst - x d.snd) := by
    have hv : ∀ v : V, graphLapOp G x v =
        ∑ d : G.Dart, if d.fst = v then x d.fst - x d.snd else 0 := fun v ↦ by
      rw [graphLapOp_apply, ← sum_dart_fst_eq_neighbor G v fun u ↦ x v - x u]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs with h
      · rw [h]
      · rfl
    have hite : ∀ d : G.Dart, (∑ v : V, if d.fst = v then x d.fst - x d.snd else 0) =
        x d.fst - x d.snd := fun d ↦ sum_ite_fst_eq d.fst _
    simp_rw [hv]; rw [Finset.sum_comm]; simp_rw [hite]
  rw [h1]
  have hsymm : ∀ d : G.Dart, d.symm.fst = d.snd ∧ d.symm.snd = d.fst := fun _ ↦ ⟨rfl, rfl⟩
  have hneg : ∑ d : G.Dart, (x d.fst - x d.snd) = ∑ d : G.Dart, (x d.snd - x d.fst) :=
    Fintype.sum_equiv (SimpleGraph.Dart.symm_involutive.toPerm _) _ _ fun d ↦ by
      simp only [Function.Involutive.coe_toPerm, hsymm]
  have hadd : (2 : ℝ) • ∑ d : G.Dart, (x d.fst - x d.snd) = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hneg]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun d _ ↦ (sub_add_sub_cancel _ _ _).trans (sub_self _)
  exact (smul_eq_zero.mp hadd).resolve_left (by norm_num)

end Linearity

section InnerProducts

variable {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adjoint relation between `dartBoundary` and `dartIncidence`. -/
theorem sum_inner_dartBoundary [DecidableEq V] (q : G.Dart → E) (x : V → E) :
    ∑ v : V, ⟪dartBoundary G q v, x v⟫ =
      (1 / 2 : ℝ) * ∑ d : G.Dart, ⟪q d, dartIncidence G x d⟫ := by
  have h1 : ∀ v : V, ⟪dartBoundary G q v, x v⟫ =
      (1 / 2 : ℝ) * ∑ d : G.Dart, if d.fst = v then ⟪q d - q d.symm, x d.fst⟫ else 0 := by
    intro v
    rw [dartBoundary_apply, real_inner_smul_left, sum_inner]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [h1, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  have hite : ∀ d : G.Dart, (∑ v : V, if d.fst = v then ⟪q d - q d.symm, x d.fst⟫ else 0) =
      ⟪q d, x d.fst⟫ - ⟪q d.symm, x d.fst⟫ := fun d ↦
    (sum_ite_fst_eq d.fst _).trans (inner_sub_left _ _ _)
  simp_rw [hite, Finset.sum_sub_distrib]
  have hsymm : ∀ d : G.Dart, d.symm.fst = d.snd ∧ d.symm.snd = d.fst := fun _ ↦ ⟨rfl, rfl⟩
  have hswap : ∑ d : G.Dart, ⟪q d.symm, x d.fst⟫ = ∑ d : G.Dart, ⟪q d, x d.snd⟫ :=
    Fintype.sum_equiv (SimpleGraph.Dart.symm_involutive.toPerm _) _ _ fun d ↦ by
      simp only [Function.Involutive.coe_toPerm, hsymm]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [dartIncidence_apply, inner_sub_right]

/-- Quadratic form of `graphLapOp`: $\sum_v \langle (L_- x)_v, x_v \rangle =
\frac{1}{2} \sum_d \|x_{d.\mathrm{fst}} - x_{d.\mathrm{snd}}\|^2$. -/
theorem sum_inner_graphLapOp (x : V → E) :
    ∑ v : V, ⟪graphLapOp G x v, x v⟫ =
      (1 / 2 : ℝ) * ∑ d : G.Dart, ‖x d.fst - x d.snd‖ ^ 2 := by
  classical
  rw [← dartBoundary_dartIncidence, sum_inner_dartBoundary]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [dartIncidence_apply, real_inner_self_eq_norm_sq]

/-- Symmetry of `graphLapOp`: $\sum_v \langle (L_- x)_v, y_v \rangle =
\frac{1}{2} \sum_d \langle x_{d.\mathrm{fst}} - x_{d.\mathrm{snd}},
y_{d.\mathrm{fst}} - y_{d.\mathrm{snd}} \rangle$. -/
theorem sum_inner_graphLapOp_bilin (x y : V → E) :
    ∑ v : V, ⟪graphLapOp G x v, y v⟫ =
      (1 / 2 : ℝ) * ∑ d : G.Dart, ⟪x d.fst - x d.snd, y d.fst - y d.snd⟫ := by
  classical
  rw [← dartBoundary_dartIncidence, sum_inner_dartBoundary]; rfl

/-- Symmetry of `graphSignlessLapOp`: $\sum_v \langle (L_+ x)_v, y_v \rangle =
\frac{1}{2} \sum_d \langle x_{d.\mathrm{fst}} + x_{d.\mathrm{snd}},
y_{d.\mathrm{fst}} + y_{d.\mathrm{snd}} \rangle$. -/
theorem sum_inner_graphSignlessLapOp_bilin (x y : V → E) :
    ∑ v : V, ⟪graphSignlessLapOp G x v, y v⟫ =
      (1 / 2 : ℝ) * ∑ d : G.Dart, ⟪x d.fst + x d.snd, y d.fst + y d.snd⟫ := by
  classical
  have h1 : ∀ v : V, ⟪graphSignlessLapOp G x v, y v⟫ =
      ∑ d : G.Dart, if d.fst = v then ⟪x d.fst + x d.snd, y d.fst⟫ else 0 := fun v ↦ by
    rw [graphSignlessLapOp_apply, sum_inner,
      ← sum_dart_fst_eq_neighbor G v fun u ↦ ⟪x v + x u, y v⟫]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h
    · rw [h]
    · rfl
  have hite : ∀ d : G.Dart,
      (∑ v : V, if d.fst = v then ⟪x d.fst + x d.snd, y d.fst⟫ else 0) =
        ⟪x d.fst + x d.snd, y d.fst⟫ := fun d ↦ sum_ite_fst_eq d.fst _
  simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [hite]
  have hsymm : ∀ d : G.Dart, d.symm.fst = d.snd ∧ d.symm.snd = d.fst := fun _ ↦ ⟨rfl, rfl⟩
  have hswap : ∑ d : G.Dart, ⟪x d.fst + x d.snd, y d.fst⟫ =
      ∑ d : G.Dart, ⟪x d.fst + x d.snd, y d.snd⟫ :=
    Fintype.sum_equiv (SimpleGraph.Dart.symm_involutive.toPerm _) _ _ fun d ↦ by
      simp only [Function.Involutive.coe_toPerm, hsymm, add_comm]
  have hadd : 2 * ∑ d : G.Dart, ⟪x d.fst + x d.snd, y d.fst⟫ =
      ∑ d : G.Dart, ⟪x d.fst + x d.snd, y d.fst + y d.snd⟫ := by
    rw [two_mul]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ (inner_add_right _ _ _).symm
  linarith

/-- Quadratic form of `graphSignlessLapOp`: $\sum_v \langle (L_+ x)_v, x_v \rangle =
\frac{1}{2} \sum_d \|x_{d.\mathrm{fst}} + x_{d.\mathrm{snd}}\|^2$. -/
theorem sum_inner_graphSignlessLapOp (x : V → E) :
    ∑ v : V, ⟪graphSignlessLapOp G x v, x v⟫ =
      (1 / 2 : ℝ) * ∑ d : G.Dart, ‖x d.fst + x d.snd‖ ^ 2 := by
  rw [sum_inner_graphSignlessLapOp_bilin]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ real_inner_self_eq_norm_sq _

/-- On a connected graph, `graphLapOp G x = 0` holds iff `x` is constant across all vertices. -/
theorem graphLapOp_eq_zero_iff_const (hconn : G.Connected) (x : V → E) :
    graphLapOp G x = 0 ↔ ∀ u v : V, x u = x v := by
  refine ⟨fun h u v ↦ ?_, fun h ↦ by
    ext v; simp only [graphLapOp_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun u _ ↦ sub_eq_zero.mpr (h v u)⟩
  have hsq : ∑ d : G.Dart, ‖x d.fst - x d.snd‖ ^ 2 = 0 := by
    have h0 := congr_arg (fun y : V → E ↦ ∑ w : V, ⟪y w, x w⟫) h
    simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero] at h0
    rw [sum_inner_graphLapOp] at h0; linarith
  have hadj : ∀ a b : V, G.Adj a b → x a = x b := fun a b hab ↦ by
    have hd : ‖x (SimpleGraph.Dart.mk (a, b) hab).fst -
        x (SimpleGraph.Dart.mk (a, b) hab).snd‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ sq_nonneg _).mp hsq
        (SimpleGraph.Dart.mk (a, b) hab) (Finset.mem_univ _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
  obtain ⟨w⟩ := hconn u v
  induction w with
  | nil => rfl
  | cons hA _ ih => exact (hadj _ _ hA).trans ih

/-- On a finite connected graph with finite-dimensional `E`, every zero-sum node vector `ν`
lies in the range of `dartBoundary G` (via `dartIncidence G x` with `graphLapOp G x = ν`). -/
theorem exists_dartBoundary_eq_of_sum_eq_zero [DecidableEq V] [FiniteDimensional ℝ E]
    (hconn : G.Connected) {ν : V → E} (hsum : ∑ v : V, ν v = 0) :
    ∃ q : G.Dart → E, (∀ d, q d.symm = -q d) ∧ dartBoundary G q = ν := by
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := (G.lapMatrix ℝ).toEuclideanLin
  have hL_apply : ∀ a : EuclideanSpace ℝ V, L a = WithLp.toLp 2 ((G.lapMatrix ℝ).mulVec a.ofLp) :=
    fun a ↦ rfl
  have hL_symm : ∀ a b : EuclideanSpace ℝ V, ⟪L a, b⟫ = ⟪a, L b⟫ := fun a b ↦ by
    rw [hL_apply, hL_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hs := (G.isSymm_lapMatrix ℝ).eq
    calc ∑ v : V, b v * (G.lapMatrix ℝ).mulVec a.ofLp v
        = b.ofLp ⬝ᵥ (G.lapMatrix ℝ).mulVec a.ofLp := by simp [dotProduct]
      _ = (Matrix.transpose (G.lapMatrix ℝ)).mulVec b.ofLp ⬝ᵥ a.ofLp := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (G.lapMatrix ℝ).mulVec b.ofLp ⬝ᵥ a.ofLp := by rw [hs]
      _ = ∑ v : V, (G.lapMatrix ℝ).mulVec b.ofLp v * a v := by simp [dotProduct]
  have hker : LinearMap.ker L = (LinearMap.range L)ᗮ := by
    ext a
    simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range]
    refine ⟨fun ha _ ⟨b, hb⟩ ↦ by rw [← hb, hL_symm, ha, inner_zero_right], fun ha ↦ ?_⟩
    have h0 := ha (L (L a)) ⟨L a, rfl⟩
    rw [hL_symm] at h0
    exact inner_self_eq_zero.mp h0
  have hrange : (LinearMap.ker L)ᗮ = LinearMap.range L := by
    rw [hker, Submodule.orthogonal_orthogonal]
  have hscalar : ∀ c : V → ℝ, ∑ v : V, c v = 0 →
      ∃ x : V → ℝ, (G.lapMatrix ℝ).mulVec x = c := fun c hc ↦ by
    have hc_mem : (WithLp.toLp 2 c : EuclideanSpace ℝ V) ∈ (LinearMap.ker L)ᗮ := by
      intro y hy
      rw [LinearMap.mem_ker, hL_apply] at hy
      have hy_mul : (G.lapMatrix ℝ).mulVec y.ofLp = 0 := congr_arg WithLp.ofLp hy
      have hy_adj := (G.lapMatrix_mulVec_eq_zero_iff_forall_adj).mp hy_mul
      have hy_const : ∀ u v : V, y u = y v := fun u v ↦ by
        obtain ⟨w⟩ := hconn u v
        induction w with
        | nil => rfl
        | cons hA _ ih => exact (hy_adj _ _ hA).trans ih
      obtain ⟨v₀⟩ := hconn.nonempty
      have hdot : ⟪y, WithLp.toLp 2 c⟫ = y v₀ * ∑ v : V, c v := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by
          change c v * y v = y v₀ * c v
          rw [hy_const v v₀, mul_comm]
      rw [hdot, hc, mul_zero]
    rw [hrange, LinearMap.mem_range] at hc_mem
    obtain ⟨x, hx⟩ := hc_mem
    rw [hL_apply] at hx
    exact ⟨x.ofLp, congr_arg WithLp.ofLp hx⟩
  let b := Module.finBasis ℝ E
  have hc_sum : ∀ i, ∑ v : V, b.coord i (ν v) = 0 := fun i ↦ by
    rw [← map_sum, hsum, map_zero]
  choose y hy using fun i ↦ hscalar (fun v ↦ b.coord i (ν v)) (hc_sum i)
  let x : V → E := fun v ↦ ∑ i, y i v • b i
  have hx_lap : graphLapOp G x = ν := by
    ext v
    simp only [graphLapOp_apply, x, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have hcoeff : ∀ i, ∑ u ∈ G.neighborFinset v, (y i v • b i - y i u • b i) =
        b.coord i (ν v) • b i := fun i ↦ by
      simp_rw [← sub_smul, ← Finset.sum_smul]
      congr 1
      have hvi := congr_fun (hy i) v
      rwa [G.lapMatrix_mulVec_apply'] at hvi
    simp_rw [hcoeff, b.coord_apply]
    exact b.sum_repr (ν v)
  refine ⟨dartIncidence G x, fun d ↦ ?_, ?_⟩
  · simp [dartIncidence_apply]
  · rw [dartBoundary_dartIncidence, hx_lap]

end InnerProducts

section Witnesses

/-- Non-degenerate positive range witness on `K_2` (`Fin 2`) for `dartBoundary` and `graphLapOp`. -/
theorem exists_graphLapOp_range_fin2 :
    ∃ (q : (⊤ : SimpleGraph (Fin 2)).Dart → ℝ) (ν : Fin 2 → ℝ),
      ν ≠ 0 ∧ ∑ v : Fin 2, ν v = 0 ∧
        (∀ d, q d.symm = -q d) ∧ dartBoundary (⊤ : SimpleGraph (Fin 2)) q = ν := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ .refl u else SimpleGraph.Adj.reachable (by simp [h])⟩
  let ν : Fin 2 → ℝ := ![1, -1]
  have hν_ne : ν ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num [ν] at this
  have hsum : ∑ v : Fin 2, ν v = 0 := by simp [ν, Fin.sum_univ_two]
  obtain ⟨q, hskew, hbd⟩ := exists_dartBoundary_eq_of_sum_eq_zero (⊤ : SimpleGraph (Fin 2))
    hconn hsum
  exact ⟨q, ν, hν_ne, hsum, hskew, hbd⟩

/-- Sharpness witness: on a disconnected graph on `Fin 2` (`⊥`), `graphLapOp ⊥ x = 0` holds for a
non-constant signal `x`, showing `G.Connected` is necessary in `graphLapOp_eq_zero_iff_const`. -/
theorem exists_graphLapOp_disconnected_nonconst_fin2 :
    ∃ x : Fin 2 → ℝ, graphLapOp (⊥ : SimpleGraph (Fin 2)) x = 0 ∧ x 0 ≠ x 1 := by
  refine ⟨![1, 0], ?_, by norm_num⟩
  ext v; simp [graphLapOp_apply]

end Witnesses

end Optimization
