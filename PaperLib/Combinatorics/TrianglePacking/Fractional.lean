module

public import PaperLib.Combinatorics.PlanarExtremal.EdgeWeights
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fractional Triangle Packing, Covering, and LP Duality

Weighted fractional and integral triangle packings and triangle covers on finite simple graphs,
together with unconditional strong LP duality (`ν*_w(G) = τ*_w(G)`), integral-to-fractional
sandwich inequalities for both integer-weighted and real-weighted covers, unweighted bridges to
`SimpleGraph.maxEdgeDisjointTriangles` (`τ(G) ≤ 3 ν(G)`), and the `K₄` fractional gap witness.

## Main declarations

* **Weights and totals**: `SimpleGraph.totalEdgeWeight_one`, `SimpleGraph.triPackingTotal`,
  `SimpleGraph.triCoverWeight`.
* **Fractional and integral packing/covering predicates**: `SimpleGraph.IsFracTriPacking`,
  `SimpleGraph.IsIntTriPacking`, `SimpleGraph.IsFracTriCover`, `SimpleGraph.IsIntTriCover`,
  together with `_def`/`_iff`/projection/monotonicity/coercion APIs.
* **Optimal packing and covering numbers**: `SimpleGraph.weightedTriPackingNum` (`ν_w(G)`),
  `SimpleGraph.weightedTriCoverNum` (`τ_w(G)`), `SimpleGraph.weightedRealTriCoverNum`
  (real-weighted `τ_w(G)`), `SimpleGraph.fracTriPackingNum` (`ν*_w(G)`),
  `SimpleGraph.fracTriCoverNum` (`τ*_w(G)`), and attainment theorems.
* **LP duality and integral bounds**: `SimpleGraph.triPackingTotal_le_triCoverWeight`,
  `SimpleGraph.exists_optimal_isFracTriPacking`, `SimpleGraph.exists_optimal_isFracTriCover`,
  `SimpleGraph.fracTriPackingNum_eq_fracTriCoverNum`,
  `SimpleGraph.weightedTriPackingNum_le_fracTriPackingNum`,
  `SimpleGraph.fracTriCoverNum_le_weightedRealTriCoverNum`,
  `SimpleGraph.weightedTriCoverNum_cast_eq_weightedRealTriCoverNum`,
  `SimpleGraph.fracTriCoverNum_le_weightedTriCoverNum`,
  `SimpleGraph.weightedTriPackingNum_le_weightedTriCoverNum`.
* **Unweighted bridges and `K₄` gap witnesses**:
  `SimpleGraph.maxEdgeDisjointTriangles_eq_weightedTriPackingNum_one`,
  `SimpleGraph.weightedTriCoverNum_one_le_three_mul_maxEdgeDisjointTriangles`,
  `SimpleGraph.top_fin_four_fractional_gap_witness`,
  `SimpleGraph.top_fin_four_negative_witnesses`.

## Formalization notes

None.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Edge weights, packing totals, and cover weights -/

section EdgeWeights

/-- The weighted total cost `∑ e ∈ G.edgeFinset, w e * y e` of a triangle cover `y` under edge
weights `w`. -/
def triCoverWeight {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w y : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * y e

theorem triCoverWeight_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w y : Sym2 V → ℝ) : G.triCoverWeight w y = ∑ e ∈ G.edgeFinset, w e * y e := rfl

/-- The empty graph `⊥` has zero triangle cover weight. -/
@[simp, grind =]
theorem triCoverWeight_bot {V : Type*} [Fintype V] (w y : Sym2 V → ℝ) :
    (⊥ : SimpleGraph V).triCoverWeight w y = 0 := by
  rw [triCoverWeight_def]
  exact Finset.sum_eq_zero fun e he ↦ by simp at he

/-- `SimpleGraph.totalEdgeWeight` is additive in the weight function. -/
theorem totalEdgeWeight_add {V : Type*} [Finite V] (G : SimpleGraph V) (w₁ w₂ : Sym2 V → ℝ) :
    G.totalEdgeWeight (w₁ + w₂) = G.totalEdgeWeight w₁ + G.totalEdgeWeight w₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp [totalEdgeWeight_eq_sum_edgeFinset, Finset.sum_add_distrib]

/-- `SimpleGraph.totalEdgeWeight` is homogeneous under scalar multiplication. -/
theorem totalEdgeWeight_smul {V : Type*} [Finite V] (G : SimpleGraph V) (c : ℝ)
    (w : Sym2 V → ℝ) :
    G.totalEdgeWeight (c • w) = c * G.totalEdgeWeight w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp [totalEdgeWeight_eq_sum_edgeFinset, Finset.mul_sum]

section EdgeWeightsContext
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- Under unit edge weights, `G.totalEdgeWeight` equals `#G.edgeFinset`. -/
@[simp, grind =]
theorem totalEdgeWeight_one : G.totalEdgeWeight (fun _ ↦ 1) = (#G.edgeFinset : ℝ) := by
  simp [totalEdgeWeight_eq_sum_edgeFinset]

/-- Nonnegative edge weights produce a nonnegative total edge weight. -/
theorem totalEdgeWeight_nonneg {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    0 ≤ G.totalEdgeWeight w := by
  rw [totalEdgeWeight_eq_sum_edgeFinset]
  exact Finset.sum_nonneg hw

/-- Total edge weight is monotone in the edge weight function on `G.edgeFinset`. -/
theorem totalEdgeWeight_mono_edgeFinset {w₁ w₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, w₁ e ≤ w₂ e) :
    G.totalEdgeWeight w₁ ≤ G.totalEdgeWeight w₂ := by
  simp_rw [totalEdgeWeight_eq_sum_edgeFinset]
  exact Finset.sum_le_sum hw

/-- Zero edge weights produce zero triangle cover weight. -/
@[simp, grind =]
theorem triCoverWeight_zero_left (y : Sym2 V → ℝ) : G.triCoverWeight 0 y = 0 := by
  simp [triCoverWeight_def]

/-- The zero cover function has zero triangle cover weight. -/
@[simp, grind =]
theorem triCoverWeight_zero_right (w : Sym2 V → ℝ) : G.triCoverWeight w 0 = 0 := by
  simp [triCoverWeight_def]

/-- Under unit edge weights, `G.triCoverWeight` equals `G.totalEdgeWeight y`. -/
@[simp, grind =]
theorem triCoverWeight_one_left (y : Sym2 V → ℝ) :
    G.triCoverWeight (fun _ ↦ 1) y = G.totalEdgeWeight y := by
  simp [triCoverWeight_def, totalEdgeWeight_eq_sum_edgeFinset]

/-- Under the all-ones cover, `G.triCoverWeight` equals `G.totalEdgeWeight w`. -/
@[simp, grind =]
theorem triCoverWeight_one_right (w : Sym2 V → ℝ) :
    G.triCoverWeight w (fun _ ↦ 1) = G.totalEdgeWeight w := by
  simp [triCoverWeight_def, totalEdgeWeight_eq_sum_edgeFinset]

/-- Nonnegative edge weights and nonnegative cover values give nonnegative cover weight. -/
theorem triCoverWeight_nonneg {w y : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hy : ∀ e ∈ G.edgeFinset, 0 ≤ y e) :
    0 ≤ G.triCoverWeight w y :=
  Finset.sum_nonneg fun e he ↦ mul_nonneg (hw e he) (hy e he)

/-- Under nonnegative edge weights, `G.triCoverWeight` is monotone in the cover `y`. -/
theorem triCoverWeight_mono_right {w y₁ y₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hy : ∀ e ∈ G.edgeFinset, y₁ e ≤ y₂ e) :
    G.triCoverWeight w y₁ ≤ G.triCoverWeight w y₂ :=
  Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hy e he) (hw e he)

end EdgeWeightsContext
end EdgeWeights

section PackingTotals

/-- The total weight `∑ T ∈ G.cliqueFinset 3, x T` of a fractional triangle packing `x`. -/
def triPackingTotal {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (x : Finset V → ℝ) : ℝ :=
  ∑ T ∈ G.cliqueFinset 3, x T

theorem triPackingTotal_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (x : Finset V → ℝ) :
    G.triPackingTotal x = ∑ T ∈ G.cliqueFinset 3, x T := rfl

@[simp, grind =]
theorem triPackingTotal_bot {V : Type*} [Fintype V] [DecidableEq V] (x : Finset V → ℝ) :
    (⊥ : SimpleGraph V).triPackingTotal x = 0 := by
  simp [triPackingTotal_def, (cliqueFree_bot (n := 3) (by decide)).cliqueFinset]

section PackingTotalsContext
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

@[simp, grind =]
theorem triPackingTotal_zero : G.triPackingTotal 0 = 0 := by simp [triPackingTotal_def]

@[simp, grind =]
theorem triPackingTotal_one : G.triPackingTotal (fun _ ↦ 1) = (G.triangleCount : ℝ) := by
  simp [triPackingTotal_def, triangleCount_def]

/-- Any triangle-free graph has zero triangle packing total for every weight function `x`. -/
theorem triPackingTotal_eq_zero_of_cliqueFree (hfree : G.CliqueFree 3) (x : Finset V → ℝ) :
    G.triPackingTotal x = 0 := by
  simp [triPackingTotal_def, hfree.cliqueFinset]

/-- `SimpleGraph.triPackingTotal` is additive in `x`. -/
theorem triPackingTotal_add (x₁ x₂ : Finset V → ℝ) :
    G.triPackingTotal (x₁ + x₂) = G.triPackingTotal x₁ + G.triPackingTotal x₂ := by
  simp [triPackingTotal_def, Finset.sum_add_distrib]

/-- `SimpleGraph.triPackingTotal` is homogeneous under scalar multiplication. -/
theorem triPackingTotal_smul (c : ℝ) (x : Finset V → ℝ) :
    G.triPackingTotal (c • x) = c * G.triPackingTotal x := by
  simp [triPackingTotal_def, Finset.mul_sum]

/-- Nonnegative triangle weights give a nonnegative packing total. -/
theorem triPackingTotal_nonneg {x : Finset V → ℝ} (hx : ∀ T ∈ G.cliqueFinset 3, 0 ≤ x T) :
    0 ≤ G.triPackingTotal x :=
  Finset.sum_nonneg hx

/-- `SimpleGraph.triPackingTotal` is monotone on `G.cliqueFinset 3`. -/
theorem triPackingTotal_mono {x₁ x₂ : Finset V → ℝ}
    (hx : ∀ T ∈ G.cliqueFinset 3, x₁ T ≤ x₂ T) :
    G.triPackingTotal x₁ ≤ G.triPackingTotal x₂ :=
  Finset.sum_le_sum hx

end PackingTotalsContext
end PackingTotals

/-! ### Triangle-edge incidence and fractional/integral predicates -/

section Incidence

private lemma filter_edgeFinset_mem_sym2_of_is3Clique {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {T : Finset V} (hT : T ∈ G.cliqueFinset 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} ∧
      G.edgeFinset.filter (· ∈ T.sym2) = {s(a, b), s(a, c), s(b, c)} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hT)
  refine ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl, ?_⟩
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Finset.mk_mem_sym2_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨huv, hu, hv⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [Sym2.eq_swap]
  · intro h
    rcases h with h | h | h <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨hac, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨hac.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩

/-- Every triangle `T ∈ G.cliqueFinset 3` contains exactly `3` edges of `G.edgeFinset`. -/
theorem card_filter_edgeFinset_mem_sym2_eq_three {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {T : Finset V} (hT : T ∈ G.cliqueFinset 3) :
    #{e ∈ G.edgeFinset | e ∈ T.sym2} = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, _, hEq⟩ := filter_edgeFinset_mem_sym2_of_is3Clique G hT
  rw [hEq]
  refine Finset.card_eq_three.mpr ⟨s(a, b), s(a, c), s(b, c), ?_, ?_, ?_, rfl⟩ <;>
    simp [hab, hac, hbc]

private lemma sum_edgeFinset_sum_cliqueFinset_eq_three_nsmul {V M : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddCommMonoid M] (f : Finset V → M) :
    ∑ e ∈ G.edgeFinset, ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, f T =
      3 • ∑ T ∈ G.cliqueFinset 3, f T := by
  classical
  calc
    ∑ e ∈ G.edgeFinset, ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, f T
      = ∑ e ∈ G.edgeFinset, ∑ T ∈ G.cliqueFinset 3, (if e ∈ T.sym2 then f T else 0) :=
          Finset.sum_congr rfl fun e _ ↦ Finset.sum_filter _ _
    _ = ∑ T ∈ G.cliqueFinset 3, ∑ e ∈ G.edgeFinset, (if e ∈ T.sym2 then f T else 0) :=
          Finset.sum_comm
    _ = ∑ T ∈ G.cliqueFinset 3, ∑ e ∈ G.edgeFinset with e ∈ T.sym2, f T :=
          Finset.sum_congr rfl fun T _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ T ∈ G.cliqueFinset 3, 3 • f T := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [Finset.sum_const, card_filter_edgeFinset_mem_sym2_eq_three G hT]
    _ = 3 • ∑ T ∈ G.cliqueFinset 3, f T := (Finset.smul_sum ..).symm

end Incidence

section PackingPredicates

/-- A function `x : Finset V → ℝ` is a *weighted fractional triangle packing* of `G` with respect
to edge weights `w : Sym2 V → ℝ` if `0 ≤ x T` on every triangle `T ∈ G.cliqueFinset 3` and
`∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T ≤ w e` for every edge `e ∈ G.edgeFinset`. -/
def IsFracTriPacking {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (x : Finset V → ℝ) : Prop :=
  (∀ T ∈ G.cliqueFinset 3, 0 ≤ x T) ∧
    ∀ e ∈ G.edgeFinset, (∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T) ≤ w e

theorem isFracTriPacking_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (x : Finset V → ℝ) :
    G.IsFracTriPacking w x =
      ((∀ T ∈ G.cliqueFinset 3, 0 ≤ x T) ∧
        ∀ e ∈ G.edgeFinset, (∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T) ≤ w e) := rfl

theorem isFracTriPacking_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {x : Finset V → ℝ} :
    G.IsFracTriPacking w x ↔
      (∀ T ∈ G.cliqueFinset 3, 0 ≤ x T) ∧
        ∀ e ∈ G.edgeFinset, (∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T) ≤ w e := Iff.rfl

/-- Every triangle weighting is a fractional packing on the empty graph `⊥`. -/
theorem isFracTriPacking_bot {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (x : Finset V → ℝ) : (⊥ : SimpleGraph V).IsFracTriPacking w x := by
  simp [isFracTriPacking_iff, (cliqueFree_bot (n := 3) (by decide)).cliqueFinset]

/-- The zero packing is feasible whenever edge weights `w` are nonnegative on `G.edgeFinset`. -/
theorem isFracTriPacking_zero {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    G.IsFracTriPacking w 0 :=
  ⟨fun _ _ ↦ le_rfl, fun e he ↦ by simpa using hw e he⟩

section FracPackingAPI
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {w w₁ w₂ : Sym2 V → ℝ} {x : Finset V → ℝ}

/-- Every triangle `T ∈ G.cliqueFinset 3` receives a nonnegative weight in a fractional packing. -/
theorem IsFracTriPacking.nonneg (hx : G.IsFracTriPacking w x) {T : Finset V}
    (hT : T ∈ G.cliqueFinset 3) : 0 ≤ x T := hx.1 T hT

/-- On every edge `e ∈ G.edgeFinset`, the sum of triangle weights containing `e` is at most
`w e`. -/
theorem IsFracTriPacking.sum_le (hx : G.IsFracTriPacking w x) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) : (∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T) ≤ w e := hx.2 e he

/-- Increasing edge capacities preserves fractional triangle packings. -/
theorem IsFracTriPacking.mono_weight (hw : ∀ e ∈ G.edgeFinset, w₁ e ≤ w₂ e)
    (hx : G.IsFracTriPacking w₁ x) : G.IsFracTriPacking w₂ x :=
  ⟨hx.1, fun e he ↦ (hx.sum_le he).trans (hw e he)⟩

/-- Any fractional triangle packing has nonnegative total weight. -/
theorem IsFracTriPacking.triPackingTotal_nonneg (hx : G.IsFracTriPacking w x) :
    0 ≤ G.triPackingTotal x :=
  G.triPackingTotal_nonneg hx.1

/-- Three times the total weight of a fractional triangle packing is at most `G.totalEdgeWeight w`.
-/
theorem IsFracTriPacking.three_mul_triPackingTotal_le_totalEdgeWeight
    (hx : G.IsFracTriPacking w x) : 3 * G.triPackingTotal x ≤ G.totalEdgeWeight w := by
  have hsum := sum_edgeFinset_sum_cliqueFinset_eq_three_nsmul G x
  rw [nsmul_eq_mul, Nat.cast_ofNat, ← triPackingTotal_def] at hsum
  rw [← hsum, totalEdgeWeight_eq_sum_edgeFinset]
  exact Finset.sum_le_sum fun e he ↦ hx.sum_le he

end FracPackingAPI

/-- A function `x : Finset V → ℕ` is a *weighted integral triangle packing* of `G` with respect
to edge capacities `w : Sym2 V → ℕ` if `∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T ≤ w e` for
every edge `e ∈ G.edgeFinset`. -/
def IsIntTriPacking {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : Sym2 V → ℕ) (x : Finset V → ℕ) : Prop :=
  ∀ e ∈ G.edgeFinset, (∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T) ≤ w e

theorem isIntTriPacking_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : Sym2 V → ℕ) (x : Finset V → ℕ) :
    G.IsIntTriPacking w x =
      ∀ e ∈ G.edgeFinset, (∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T) ≤ w e := rfl

theorem isIntTriPacking_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : Sym2 V → ℕ} {x : Finset V → ℕ} :
    G.IsIntTriPacking w x ↔
      ∀ e ∈ G.edgeFinset, (∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T) ≤ w e := Iff.rfl

/-- Every triangle multiplicity function is an integral packing on the empty graph `⊥`. -/
theorem isIntTriPacking_bot {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) (x : Finset V → ℕ) : (⊥ : SimpleGraph V).IsIntTriPacking w x := by
  simp [isIntTriPacking_iff]

/-- The zero multiplicity function is always a weighted integral triangle packing. -/
theorem isIntTriPacking_zero {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : Sym2 V → ℕ) : G.IsIntTriPacking w 0 := fun _ _ ↦ by simp

/-- An integral triangle packing is equivalently a real fractional triangle packing after coercing
`ℕ → ℝ`. -/
theorem isIntTriPacking_iff_isFracTriPacking {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {w : Sym2 V → ℕ} {x : Finset V → ℕ} :
    G.IsIntTriPacking w x ↔ G.IsFracTriPacking (fun e ↦ (w e : ℝ)) (fun T ↦ (x T : ℝ)) := by
  rw [isIntTriPacking_def, isFracTriPacking_iff]
  refine ⟨fun hx ↦ ⟨fun _ _ ↦ Nat.cast_nonneg _, fun e he ↦ ?_⟩, fun ⟨_, hx⟩ e he ↦ ?_⟩
  · exact_mod_cast hx e he
  · exact_mod_cast hx e he

section IntPackingAPI
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {w w₁ w₂ : Sym2 V → ℕ} {x : Finset V → ℕ}

/-- Edge-capacity bound for a weighted integral triangle packing. -/
theorem IsIntTriPacking.sum_le (hx : G.IsIntTriPacking w x) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) : (∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T) ≤ w e := hx e he

/-- Increasing integer edge capacities preserves integral triangle packings. -/
theorem IsIntTriPacking.mono_weight (hw : ∀ e ∈ G.edgeFinset, w₁ e ≤ w₂ e)
    (hx : G.IsIntTriPacking w₁ x) : G.IsIntTriPacking w₂ x :=
  fun e he ↦ (hx.sum_le he).trans (hw e he)

/-- Inclusion of an integral triangle packing into the fractional triangle packing polytope. -/
theorem IsIntTriPacking.isFracTriPacking (hx : G.IsIntTriPacking w x) :
    G.IsFracTriPacking (fun e ↦ (w e : ℝ)) (fun T ↦ (x T : ℝ)) :=
  (isIntTriPacking_iff_isFracTriPacking G).mp hx

/-- Three times the total multiplicity of an integral triangle packing is at most the total edge
capacity. -/
theorem IsIntTriPacking.three_mul_sum_le_sum (hx : G.IsIntTriPacking w x) :
    3 * ∑ T ∈ G.cliqueFinset 3, x T ≤ ∑ e ∈ G.edgeFinset, w e := by
  have hsum := sum_edgeFinset_sum_cliqueFinset_eq_three_nsmul G x
  rw [smul_eq_mul] at hsum
  rw [← hsum]
  exact Finset.sum_le_sum fun e he ↦ hx.sum_le he

end IntPackingAPI
end PackingPredicates

section CoverPredicates

/-- A function `y : Sym2 V → ℝ` is a *fractional triangle cover* of `G` if `0 ≤ y e` for every
edge `e ∈ G.edgeFinset` and `1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e` for every triangle
`T ∈ G.cliqueFinset 3`. -/
def IsFracTriCover {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (y : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ y e) ∧
    ∀ T ∈ G.cliqueFinset 3, 1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e

theorem isFracTriCover_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (y : Sym2 V → ℝ) :
    G.IsFracTriCover y =
      ((∀ e ∈ G.edgeFinset, 0 ≤ y e) ∧
        ∀ T ∈ G.cliqueFinset 3, 1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e) := rfl

theorem isFracTriCover_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} :
    G.IsFracTriCover y ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ y e) ∧
        ∀ T ∈ G.cliqueFinset 3, 1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e := Iff.rfl

/-- Every edge weighting is a fractional triangle cover on the empty graph `⊥`. -/
theorem isFracTriCover_bot {V : Type*} [Fintype V] [DecidableEq V] (y : Sym2 V → ℝ) :
    (⊥ : SimpleGraph V).IsFracTriCover y := by
  simp [isFracTriCover_iff, (cliqueFree_bot (n := 3) (by decide)).cliqueFinset]

/-- The all-ones edge function is always a fractional triangle cover of `G`. -/
theorem isFracTriCover_one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : G.IsFracTriCover (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ zero_le_one, fun T hT ↦ ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_edgeFinset_mem_sym2_eq_three G hT]
  norm_num

section FracCoverAPI
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {w y : Sym2 V → ℝ}

/-- Every edge receives a nonnegative weight in a fractional triangle cover. -/
theorem IsFracTriCover.nonneg (hy : G.IsFracTriCover y) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) : 0 ≤ y e := hy.1 e he

/-- Every triangle has total edge weight at least `1` in a fractional triangle cover. -/
theorem IsFracTriCover.one_le_sum (hy : G.IsFracTriCover y) {T : Finset V}
    (hT : T ∈ G.cliqueFinset 3) : 1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e := hy.2 T hT

/-- Under nonnegative edge weights `w`, any fractional triangle cover has nonnegative cost. -/
theorem IsFracTriCover.triCoverWeight_nonneg (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (hy : G.IsFracTriCover y) : 0 ≤ G.triCoverWeight w y :=
  G.triCoverWeight_nonneg hw hy.1

end FracCoverAPI

/-- A function `y : Sym2 V → ℕ` is an *integral triangle cover* of `G` if every triangle
`T ∈ G.cliqueFinset 3` satisfies `1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e`. -/
def IsIntTriCover {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (y : Sym2 V → ℕ) : Prop :=
  ∀ T ∈ G.cliqueFinset 3, 1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e

theorem isIntTriCover_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (y : Sym2 V → ℕ) :
    G.IsIntTriCover y =
      ∀ T ∈ G.cliqueFinset 3, 1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e := rfl

theorem isIntTriCover_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {y : Sym2 V → ℕ} :
    G.IsIntTriCover y ↔
      ∀ T ∈ G.cliqueFinset 3, 1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e := Iff.rfl

/-- Every edge multiplicity function is an integral triangle cover on the empty graph `⊥`. -/
theorem isIntTriCover_bot {V : Type*} [Fintype V] [DecidableEq V] (y : Sym2 V → ℕ) :
    (⊥ : SimpleGraph V).IsIntTriCover y := by
  simp [isIntTriCover_iff, (cliqueFree_bot (n := 3) (by decide)).cliqueFinset]

/-- The all-ones integer edge function is always an integral triangle cover of `G`. -/
theorem isIntTriCover_one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : G.IsIntTriCover (fun _ ↦ 1) := fun T hT ↦ by
  simp only [Finset.sum_const, smul_eq_mul, mul_one,
    card_filter_edgeFinset_mem_sym2_eq_three G hT]
  decide

/-- An integral triangle cover is equivalently a real fractional triangle cover after coercing
`ℕ → ℝ`. -/
theorem isIntTriCover_iff_isFracTriCover {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {y : Sym2 V → ℕ} :
    G.IsIntTriCover y ↔ G.IsFracTriCover (fun e ↦ (y e : ℝ)) := by
  rw [isIntTriCover_def, isFracTriCover_iff]
  refine ⟨fun hy ↦ ⟨fun _ _ ↦ Nat.cast_nonneg _, fun T hT ↦ ?_⟩, fun ⟨_, hy⟩ T hT ↦ ?_⟩
  · exact_mod_cast hy T hT
  · exact_mod_cast hy T hT

section IntCoverAPI
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {y : Sym2 V → ℕ}

/-- Every triangle receives total edge multiplicity at least `1` in an integral triangle cover. -/
theorem IsIntTriCover.one_le_sum (hy : G.IsIntTriCover y) {T : Finset V}
    (hT : T ∈ G.cliqueFinset 3) : 1 ≤ ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e := hy T hT

/-- Inclusion of an integral triangle cover into the fractional triangle cover polyhedron. -/
theorem IsIntTriCover.isFracTriCover (hy : G.IsIntTriCover y) :
    G.IsFracTriCover (fun e ↦ (y e : ℝ)) :=
  (isIntTriCover_iff_isFracTriCover G).mp hy

end IntCoverAPI
end CoverPredicates

/-! ### Weighted integral and fractional triangle packing/covering numbers -/

section OptimalValues

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The weighted integral triangle packing number `ν_w(G)`. -/
noncomputable def weightedTriPackingNum (w : Sym2 V → ℕ) : ℕ :=
  sSup {n | ∃ x, G.IsIntTriPacking w x ∧ ∑ T ∈ G.cliqueFinset 3, x T = n}

theorem weightedTriPackingNum_def (w : Sym2 V → ℕ) :
    G.weightedTriPackingNum w =
      sSup {n | ∃ x, G.IsIntTriPacking w x ∧ ∑ T ∈ G.cliqueFinset 3, x T = n} := rfl

/-- The integer-weighted integral triangle cover number `τ_w(G)`. -/
noncomputable def weightedTriCoverNum (w : Sym2 V → ℕ) : ℕ :=
  sInf {n | ∃ y, G.IsIntTriCover y ∧ ∑ e ∈ G.edgeFinset, w e * y e = n}

theorem weightedTriCoverNum_def (w : Sym2 V → ℕ) :
    G.weightedTriCoverNum w =
      sInf {n | ∃ y, G.IsIntTriCover y ∧ ∑ e ∈ G.edgeFinset, w e * y e = n} := rfl

/-- The real-weighted integral triangle cover number `τ_w(G)` for edge weights `w : Sym2 V → ℝ`.
-/
noncomputable def weightedRealTriCoverNum (w : Sym2 V → ℝ) : ℝ :=
  sInf ((fun y : Sym2 V → ℕ ↦ G.triCoverWeight w (fun e ↦ (y e : ℝ))) ''
    {y | G.IsIntTriCover y})

theorem weightedRealTriCoverNum_def (w : Sym2 V → ℝ) :
    G.weightedRealTriCoverNum w =
      sInf ((fun y : Sym2 V → ℕ ↦ G.triCoverWeight w (fun e ↦ (y e : ℝ))) ''
        {y | G.IsIntTriCover y}) := rfl

/-- The weighted fractional triangle packing number `ν*_w(G)`. -/
noncomputable def fracTriPackingNum (w : Sym2 V → ℝ) : ℝ :=
  sSup ((G.triPackingTotal ·) '' {x | G.IsFracTriPacking w x})

theorem fracTriPackingNum_def (w : Sym2 V → ℝ) :
    G.fracTriPackingNum w = sSup ((G.triPackingTotal ·) '' {x | G.IsFracTriPacking w x}) := rfl

/-- The weighted fractional triangle cover number `τ*_w(G)`. -/
noncomputable def fracTriCoverNum (w : Sym2 V → ℝ) : ℝ :=
  sInf ((G.triCoverWeight w ·) '' {y | G.IsFracTriCover y})

theorem fracTriCoverNum_def (w : Sym2 V → ℝ) :
    G.fracTriCoverNum w = sInf ((G.triCoverWeight w ·) '' {y | G.IsFracTriCover y}) := rfl

private lemma bddAbove_intTriPacking (w : Sym2 V → ℕ) :
    BddAbove {n | ∃ x, G.IsIntTriPacking w x ∧ ∑ T ∈ G.cliqueFinset 3, x T = n} := by
  refine ⟨∑ e ∈ G.edgeFinset, w e, ?_⟩
  rintro n ⟨x, hx, rfl⟩
  have h3 := hx.three_mul_sum_le_sum
  omega

/-- Every weighted integral triangle packing has total multiplicity at most
`G.weightedTriPackingNum w`. -/
theorem sum_le_weightedTriPackingNum {w : Sym2 V → ℕ} {x : Finset V → ℕ}
    (hx : G.IsIntTriPacking w x) :
    ∑ T ∈ G.cliqueFinset 3, x T ≤ G.weightedTriPackingNum w :=
  le_csSup (bddAbove_intTriPacking G w) ⟨x, hx, rfl⟩

/-- The weighted integral triangle packing number `ν_w(G)` is always attained. -/
theorem exists_optimal_isIntTriPacking (w : Sym2 V → ℕ) :
    ∃ x, G.IsIntTriPacking w x ∧ ∑ T ∈ G.cliqueFinset 3, x T = G.weightedTriPackingNum w := by
  have hne : {n | ∃ x, G.IsIntTriPacking w x ∧ ∑ T ∈ G.cliqueFinset 3, x T = n}.Nonempty :=
    ⟨0, 0, G.isIntTriPacking_zero w, by simp⟩
  exact Nat.sSup_mem hne (bddAbove_intTriPacking G w)

/-- Every weighted integral triangle cover has total cost at least `G.weightedTriCoverNum w`. -/
theorem weightedTriCoverNum_le_sum {w : Sym2 V → ℕ} {y : Sym2 V → ℕ}
    (hy : G.IsIntTriCover y) :
    G.weightedTriCoverNum w ≤ ∑ e ∈ G.edgeFinset, w e * y e :=
  Nat.sInf_le ⟨y, hy, rfl⟩

/-- The integer-weighted integral triangle cover number `τ_w(G)` is always attained. -/
theorem exists_optimal_isIntTriCover (w : Sym2 V → ℕ) :
    ∃ y, G.IsIntTriCover y ∧ ∑ e ∈ G.edgeFinset, w e * y e = G.weightedTriCoverNum w := by
  have hne : {n | ∃ y, G.IsIntTriCover y ∧ ∑ e ∈ G.edgeFinset, w e * y e = n}.Nonempty :=
    ⟨∑ e ∈ G.edgeFinset, w e, fun _ ↦ 1, G.isIntTriCover_one, by simp⟩
  exact Nat.sInf_mem hne

/-- Under nonnegative edge weights `w`, every integral triangle cover `y` has real-weighted
cost at least `G.weightedRealTriCoverNum w`. -/
theorem weightedRealTriCoverNum_le_triCoverWeight {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {y : Sym2 V → ℕ} (hy : G.IsIntTriCover y) :
    G.weightedRealTriCoverNum w ≤ G.triCoverWeight w (fun e ↦ (y e : ℝ)) := by
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨y', hy', rfl⟩
  exact hy'.isFracTriCover.triCoverWeight_nonneg hw

/-- Any lower bound on all integral triangle covers is at most `G.weightedRealTriCoverNum w`. -/
theorem le_weightedRealTriCoverNum_of_forall (w : Sym2 V → ℝ) {a : ℝ}
    (ha : ∀ y, G.IsIntTriCover y → a ≤ G.triCoverWeight w (fun e ↦ (y e : ℝ))) :
    a ≤ G.weightedRealTriCoverNum w := by
  refine le_csInf ⟨G.totalEdgeWeight w, ⟨fun _ ↦ 1, G.isIntTriCover_one, by simp⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ha y hy

/-- Under nonnegative edge weights `w`, the real-weighted integral triangle cover number
`τ_w(G)` is attained by a `{0, 1}`-valued integral triangle cover. -/
theorem exists_optimal_isIntTriCover_real {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ y : Sym2 V → ℕ, G.IsIntTriCover y ∧ (∀ e, y e ≤ 1) ∧
      G.triCoverWeight w (fun e ↦ (y e : ℝ)) = G.weightedRealTriCoverNum w := by
  classical
  let ℱ : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter fun E' ↦ G.IsIntTriCover fun e ↦ if e ∈ E' then 1 else 0
  have hmem_full : G.edgeFinset ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, fun T hT ↦ ?_⟩
    refine (G.isIntTriCover_one T hT).trans_eq (Finset.sum_congr rfl fun e he ↦ ?_)
    simp [(Finset.mem_filter.mp he).1]
  obtain ⟨E₀, hE₀, hmin⟩ := ℱ.exists_min_image (fun E' ↦ ∑ e ∈ E', w e) ⟨G.edgeFinset, hmem_full⟩
  obtain ⟨hE₀_sub, hy₀⟩ := Finset.mem_filter.mp hE₀
  have hE₀_edge : E₀ ⊆ G.edgeFinset := Finset.mem_powerset.mp hE₀_sub
  let y₀ : Sym2 V → ℕ := fun e ↦ if e ∈ E₀ then 1 else 0
  have hy₀_le : ∀ e, y₀ e ≤ 1 := fun e ↦ by dsimp [y₀]; split_ifs <;> omega
  have hy₀_cost : G.triCoverWeight w (fun e ↦ (y₀ e : ℝ)) = ∑ e ∈ E₀, w e := by
    rw [triCoverWeight_def]
    calc
      ∑ e ∈ G.edgeFinset, w e * (y₀ e : ℝ)
        = ∑ e ∈ G.edgeFinset, if e ∈ E₀ then w e else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            dsimp [y₀]
            split_ifs <;> simp
      _ = ∑ e ∈ E₀, w e := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hE₀_edge]
  refine ⟨y₀, hy₀, hy₀_le, le_antisymm ?_ (G.weightedRealTriCoverNum_le_triCoverWeight hw hy₀)⟩
  refine G.le_weightedRealTriCoverNum_of_forall w fun y hy ↦ ?_
  let E' : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ 0 < y e
  have hE'_mem : E' ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    intro T hT
    by_contra! hlt
    have hzero : ∀ e ∈ G.edgeFinset, e ∈ T.sym2 → y e = 0 := fun e heG heT ↦ by
      by_contra hpos
      have he' : e ∈ E' := Finset.mem_filter.mpr ⟨heG, Nat.pos_of_ne_zero hpos⟩
      have hle : (if e ∈ E' then (1 : ℕ) else 0) ≤
          ∑ e' ∈ G.edgeFinset with e' ∈ T.sym2, if e' ∈ E' then 1 else 0 :=
        Finset.single_le_sum (f := fun e' ↦ if e' ∈ E' then (1 : ℕ) else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨heG, heT⟩)
      simp only [he', ↓reduceIte] at hle
      exact absurd hle (not_le_of_gt hlt)
    have hsum0 : ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e = 0 :=
      Finset.sum_eq_zero fun e he ↦
        hzero e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    have h1 := hy T hT
    omega
  have hE₀_le : ∑ e ∈ E₀, w e ≤ ∑ e ∈ E', w e := hmin E' hE'_mem
  have hE'_le : ∑ e ∈ E', w e ≤ G.triCoverWeight w (fun e ↦ (y e : ℝ)) := by
    rw [triCoverWeight_def, ← Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e ↦ 0 < y e)]
    have h1 : ∑ e ∈ E', w e ≤ ∑ e ∈ G.edgeFinset.filter (fun e ↦ 0 < y e), w e * (y e : ℝ) := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      obtain ⟨heG, hpos⟩ := Finset.mem_filter.mp he
      have hy1 : (1 : ℝ) ≤ (y e : ℝ) := by exact_mod_cast hpos
      simpa using mul_le_mul_of_nonneg_left hy1 (hw e heG)
    have h2 : 0 ≤ ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ 0 < y e), w e * (y e : ℝ) :=
      Finset.sum_nonneg fun e he ↦
        mul_nonneg (hw e (Finset.mem_filter.mp he).1) (Nat.cast_nonneg _)
    linarith
  linarith [hy₀_cost]

private lemma bddAbove_fracTriPacking (w : Sym2 V → ℝ) :
    BddAbove ((G.triPackingTotal ·) '' {x | G.IsFracTriPacking w x}) := by
  refine ⟨G.totalEdgeWeight w / 3, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  linarith [hx.three_mul_triPackingTotal_le_totalEdgeWeight]

/-- Every weighted fractional triangle packing has total weight at most
`G.fracTriPackingNum w`. -/
theorem triPackingTotal_le_fracTriPackingNum {w : Sym2 V → ℝ} {x : Finset V → ℝ}
    (hx : G.IsFracTriPacking w x) : G.triPackingTotal x ≤ G.fracTriPackingNum w :=
  le_csSup (bddAbove_fracTriPacking G w) ⟨x, hx, rfl⟩

/-- Under nonnegative edge weights, every fractional triangle cover has cost at least
`G.fracTriCoverNum w`. -/
theorem fracTriCoverNum_le_triCoverWeight {w y : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hy : G.IsFracTriCover y) :
    G.fracTriCoverNum w ≤ G.triCoverWeight w y := by
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨y', hy', rfl⟩
  exact hy'.triCoverWeight_nonneg hw

/-- Under nonnegative edge weights, `G.fracTriPackingNum w ≤ a` whenever every feasible packing
has total weight at most `a`. -/
theorem fracTriPackingNum_le_of_forall {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {a : ℝ} (ha : ∀ x, G.IsFracTriPacking w x → G.triPackingTotal x ≤ a) :
    G.fracTriPackingNum w ≤ a := by
  refine csSup_le ⟨0, ⟨0, G.isFracTriPacking_zero hw, by simp⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ha x hx

/-- Any feasible lower bound on all fractional triangle covers is at most `G.fracTriCoverNum w`.
-/
theorem le_fracTriCoverNum_of_forall (w : Sym2 V → ℝ) {a : ℝ}
    (ha : ∀ y, G.IsFracTriCover y → a ≤ G.triCoverWeight w y) :
    a ≤ G.fracTriCoverNum w := by
  refine le_csInf ⟨G.totalEdgeWeight w, ⟨fun _ ↦ 1, G.isFracTriCover_one, by simp⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ha y hy

omit G [DecidableRel G.Adj] in
@[simp, grind =]
theorem weightedTriPackingNum_bot (w : Sym2 V → ℕ) :
    (⊥ : SimpleGraph V).weightedTriPackingNum w = 0 := by
  obtain ⟨x, _, hx⟩ := (⊥ : SimpleGraph V).exists_optimal_isIntTriPacking w
  rw [(cliqueFree_bot (n := 3) (by decide)).cliqueFinset, Finset.sum_empty] at hx
  exact hx.symm

omit G [DecidableRel G.Adj] in
@[simp, grind =]
theorem weightedTriCoverNum_bot (w : Sym2 V → ℕ) :
    (⊥ : SimpleGraph V).weightedTriCoverNum w = 0 := by
  have hle := (⊥ : SimpleGraph V).weightedTriCoverNum_le_sum (w := w) (isIntTriCover_bot 0)
  rw [Finset.sum_eq_zero fun e he ↦ by simp at he] at hle
  exact Nat.le_zero.mp hle

omit G [DecidableRel G.Adj] in
@[simp, grind =]
theorem weightedRealTriCoverNum_bot (w : Sym2 V → ℝ) :
    (⊥ : SimpleGraph V).weightedRealTriCoverNum w = 0 := by
  refine le_antisymm ?_ ?_
  · have hle := (⊥ : SimpleGraph V).weightedRealTriCoverNum_le_triCoverWeight
      (w := w) (by simp) (isIntTriCover_bot 0)
    have h0 : (⊥ : SimpleGraph V).triCoverWeight w (fun e ↦ ((0 : Sym2 V → ℕ) e : ℝ)) = 0 := by
      rw [triCoverWeight_def]
      exact Finset.sum_eq_zero fun e he ↦ by simp at he
    rwa [h0] at hle
  · refine (⊥ : SimpleGraph V).le_weightedRealTriCoverNum_of_forall w fun y _ ↦ ?_
    rw [triCoverWeight_def]
    exact le_of_eq (Finset.sum_eq_zero fun e he ↦ by simp at he).symm

omit G [DecidableRel G.Adj] in
@[simp, grind =]
theorem fracTriPackingNum_bot (w : Sym2 V → ℝ) :
    (⊥ : SimpleGraph V).fracTriPackingNum w = 0 := by
  refine le_antisymm ?_ ?_
  · exact (⊥ : SimpleGraph V).fracTriPackingNum_le_of_forall (by simp) fun _ _ ↦ by simp
  · simpa using (⊥ : SimpleGraph V).triPackingTotal_le_fracTriPackingNum (w := w) (x := 0)
      (isFracTriPacking_bot w 0)

omit G [DecidableRel G.Adj] in
@[simp, grind =]
theorem fracTriCoverNum_bot (w : Sym2 V → ℝ) :
    (⊥ : SimpleGraph V).fracTriCoverNum w = 0 := by
  refine le_antisymm ?_ ?_
  · simpa using (⊥ : SimpleGraph V).fracTriCoverNum_le_triCoverWeight (w := w) (y := 0)
      (by simp) (isFracTriCover_bot 0)
  · exact (⊥ : SimpleGraph V).le_fracTriCoverNum_of_forall w fun _ _ ↦ by simp

/-- A triangle-free graph has `weightedTriPackingNum w = 0`. -/
theorem weightedTriPackingNum_eq_zero_of_cliqueFree (hfree : G.CliqueFree 3) (w : Sym2 V → ℕ) :
    G.weightedTriPackingNum w = 0 := by
  obtain ⟨x, _, hx⟩ := G.exists_optimal_isIntTriPacking w
  rw [hfree.cliqueFinset, Finset.sum_empty] at hx
  exact hx.symm

/-- A triangle-free graph has `weightedTriCoverNum w = 0`. -/
theorem weightedTriCoverNum_eq_zero_of_cliqueFree (hfree : G.CliqueFree 3) (w : Sym2 V → ℕ) :
    G.weightedTriCoverNum w = 0 := by
  have hy0 : G.IsIntTriCover 0 := fun T hT ↦ by simp [hfree.cliqueFinset] at hT
  have hle := G.weightedTriCoverNum_le_sum (w := w) hy0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hle
  exact Nat.le_zero.mp hle

/-- A triangle-free graph has `weightedRealTriCoverNum w = 0` under nonnegative weights. -/
theorem weightedRealTriCoverNum_eq_zero_of_cliqueFree {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hfree : G.CliqueFree 3) :
    G.weightedRealTriCoverNum w = 0 := by
  have hy0 : G.IsIntTriCover 0 := fun T hT ↦ by simp [hfree.cliqueFinset] at hT
  refine le_antisymm ?_ ?_
  · have hle := G.weightedRealTriCoverNum_le_triCoverWeight hw hy0
    have h0 : G.triCoverWeight w (fun e ↦ ((0 : Sym2 V → ℕ) e : ℝ)) = 0 := by
      simp [triCoverWeight_def]
    rwa [h0] at hle
  · exact G.le_weightedRealTriCoverNum_of_forall w fun y hy ↦
      hy.isFracTriCover.triCoverWeight_nonneg hw

/-- A triangle-free graph has `fracTriPackingNum w = 0` under nonnegative weights. -/
theorem fracTriPackingNum_eq_zero_of_cliqueFree {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hfree : G.CliqueFree 3) :
    G.fracTriPackingNum w = 0 := by
  refine le_antisymm ?_ ?_
  · exact G.fracTriPackingNum_le_of_forall hw fun x _ ↦
      (G.triPackingTotal_eq_zero_of_cliqueFree hfree x).le
  · have hle := G.triPackingTotal_le_fracTriPackingNum (G.isFracTriPacking_zero hw)
    rwa [G.triPackingTotal_eq_zero_of_cliqueFree hfree] at hle

/-- A triangle-free graph has `fracTriCoverNum w = 0` under nonnegative weights. -/
theorem fracTriCoverNum_eq_zero_of_cliqueFree {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hfree : G.CliqueFree 3) :
    G.fracTriCoverNum w = 0 := by
  have hy0 : G.IsFracTriCover 0 :=
    ⟨fun _ _ ↦ le_rfl, fun T hT ↦ by simp [hfree.cliqueFinset] at hT⟩
  refine le_antisymm ?_ ?_
  · simpa using G.fracTriCoverNum_le_triCoverWeight hw hy0
  · exact G.le_fracTriCoverNum_of_forall w fun y hy ↦ hy.triCoverWeight_nonneg hw

end OptimalValues

/-! ### Linear programming duality bridge -/

section LPDuality

open scoped Matrix

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private noncomputable def triIncidenceMatrix : Matrix ↥(G.cliqueFinset 3) ↥G.edgeFinset ℝ :=
  Matrix.of fun T e ↦ if e.val ∈ T.val.sym2 then 1 else 0

private noncomputable def extendCover (y' : ↥G.edgeFinset → ℝ) : Sym2 V → ℝ :=
  fun e ↦ if he : e ∈ G.edgeFinset then y' ⟨e, he⟩ else 0

private noncomputable def extendPacking (x' : ↥(G.cliqueFinset 3) → ℝ) : Finset V → ℝ :=
  fun T ↦ if hT : T ∈ G.cliqueFinset 3 then x' ⟨T, hT⟩ else 0

private lemma restrict_extendCover (y' : ↥G.edgeFinset → ℝ) :
    (fun e : ↥G.edgeFinset ↦ extendCover G y' e.val) = y' := by
  ext e; simp [extendCover, e.property]

private lemma restrict_extendPacking (x' : ↥(G.cliqueFinset 3) → ℝ) :
    (fun T : ↥(G.cliqueFinset 3) ↦ extendPacking G x' T.val) = x' := by
  ext T; simp [extendPacking, T.property]

private lemma triIncidenceMatrix_mulVec (y : Sym2 V → ℝ) (T : ↥(G.cliqueFinset 3)) :
    (triIncidenceMatrix G *ᵥ fun e : ↥G.edgeFinset ↦ y e.val) T =
      ∑ e ∈ G.edgeFinset with e ∈ T.val.sym2, y e := by
  classical
  calc
    (triIncidenceMatrix G *ᵥ fun e : ↥G.edgeFinset ↦ y e.val) T
      = ∑ e : ↥G.edgeFinset, (if e.val ∈ T.val.sym2 then (1 : ℝ) else 0) * y e.val := rfl
    _ = ∑ e ∈ G.edgeFinset.attach, (if e.val ∈ T.val.sym2 then y e.val else 0) := by
          rw [← Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    _ = ∑ e ∈ G.edgeFinset, (if e ∈ T.val.sym2 then y e else 0) :=
          Finset.sum_attach G.edgeFinset (fun e ↦ if e ∈ T.val.sym2 then y e else 0)
    _ = ∑ e ∈ G.edgeFinset with e ∈ T.val.sym2, y e := (Finset.sum_filter _ _).symm

private lemma triIncidenceMatrix_transpose_mulVec (x : Finset V → ℝ) (e : ↥G.edgeFinset) :
    ((triIncidenceMatrix G)ᵀ *ᵥ fun T : ↥(G.cliqueFinset 3) ↦ x T.val) e =
      ∑ T ∈ G.cliqueFinset 3 with e.val ∈ T.sym2, x T := by
  classical
  calc
    ((triIncidenceMatrix G)ᵀ *ᵥ fun T : ↥(G.cliqueFinset 3) ↦ x T.val) e
      = ∑ T : ↥(G.cliqueFinset 3), (if e.val ∈ T.val.sym2 then (1 : ℝ) else 0) * x T.val := rfl
    _ = ∑ T ∈ (G.cliqueFinset 3).attach, (if e.val ∈ T.val.sym2 then x T.val else 0) := by
          rw [← Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp
    _ = ∑ T ∈ G.cliqueFinset 3, (if e.val ∈ T.sym2 then x T else 0) :=
          Finset.sum_attach (G.cliqueFinset 3) (fun T ↦ if e.val ∈ T.sym2 then x T else 0)
    _ = ∑ T ∈ G.cliqueFinset 3 with e.val ∈ T.sym2, x T := (Finset.sum_filter _ _).symm

omit [DecidableEq V] in
private lemma triCoverWeight_eq_dotProduct (w y : Sym2 V → ℝ) :
    G.triCoverWeight w y = (fun e : ↥G.edgeFinset ↦ w e.val) ⬝ᵥ (fun e ↦ y e.val) := by
  rw [triCoverWeight_def, dotProduct]
  exact (Finset.sum_coe_sort G.edgeFinset (fun e ↦ w e * y e)).symm

private lemma triPackingTotal_eq_dotProduct (x : Finset V → ℝ) :
    G.triPackingTotal x =
      (fun _ : ↥(G.cliqueFinset 3) ↦ (1 : ℝ)) ⬝ᵥ (fun T ↦ x T.val) := by
  rw [triPackingTotal_def, dotProduct]
  simpa using (Finset.sum_coe_sort (G.cliqueFinset 3) x).symm

private lemma isIneqPrimalFeasible_triIncidenceMatrix_iff (y : Sym2 V → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (triIncidenceMatrix G) (fun _ ↦ 1)
        (fun e ↦ y e.val) ↔
      G.IsFracTriCover y := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isFracTriCover_iff, and_comm]
  refine and_congr ⟨fun h e he ↦ h ⟨e, he⟩, fun h e ↦ h e.val e.property⟩ ?_
  exact ⟨fun h T hT ↦ by simpa [triIncidenceMatrix_mulVec] using h ⟨T, hT⟩,
    fun h T ↦ by simpa [triIncidenceMatrix_mulVec] using h T.val T.property⟩

private lemma isIneqDualFeasible_triIncidenceMatrix_iff (w : Sym2 V → ℝ) (x : Finset V → ℝ) :
    LinearProgramming.IsIneqDualFeasible (triIncidenceMatrix G) (fun e ↦ w e.val)
        (fun T ↦ x T.val) ↔
      G.IsFracTriPacking w x := by
  rw [LinearProgramming.isIneqDualFeasible_iff, isFracTriPacking_iff, and_comm]
  refine and_congr ⟨fun h T hT ↦ h ⟨T, hT⟩, fun h T ↦ h T.val T.property⟩ ?_
  exact ⟨fun h e he ↦ by simpa [triIncidenceMatrix_transpose_mulVec] using h ⟨e, he⟩,
    fun h e ↦ by simpa [triIncidenceMatrix_transpose_mulVec] using h e.val e.property⟩

private lemma image_triCoverWeight_eq (w : Sym2 V → ℝ) :
    ((G.triCoverWeight w ·) '' {y | G.IsFracTriCover y}) =
      (((fun e : ↥G.edgeFinset ↦ w e.val) ⬝ᵥ ·) ''
        {y' | LinearProgramming.IsIneqPrimalFeasible (triIncidenceMatrix G) (fun _ ↦ 1) y'}) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun e ↦ y e.val, (isIneqPrimalFeasible_triIncidenceMatrix_iff G y).mpr hy,
      (triCoverWeight_eq_dotProduct G w y).symm⟩
  · rintro ⟨y', hy', rfl⟩
    refine ⟨extendCover G y', (isIneqPrimalFeasible_triIncidenceMatrix_iff G _).mp
      (by simpa [restrict_extendCover] using hy'), ?_⟩
    dsimp only
    rw [triCoverWeight_eq_dotProduct, restrict_extendCover]

private lemma image_triPackingTotal_eq (w : Sym2 V → ℝ) :
    ((G.triPackingTotal ·) '' {x | G.IsFracTriPacking w x}) =
      (((fun _ : ↥(G.cliqueFinset 3) ↦ (1 : ℝ)) ⬝ᵥ ·) ''
        {x' | LinearProgramming.IsIneqDualFeasible (triIncidenceMatrix G)
          (fun e ↦ w e.val) x'}) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun T ↦ x T.val, (isIneqDualFeasible_triIncidenceMatrix_iff G w x).mpr hx,
      (triPackingTotal_eq_dotProduct G x).symm⟩
  · rintro ⟨x', hx', rfl⟩
    refine ⟨extendPacking G x', (isIneqDualFeasible_triIncidenceMatrix_iff G w _).mp
      (by simpa [restrict_extendPacking] using hx'), ?_⟩
    dsimp only
    rw [triPackingTotal_eq_dotProduct, restrict_extendPacking]

/-- **Weak LP duality for fractional triangle packing and covering**: every fractional triangle
packing has total weight at most the weighted cost of any fractional triangle cover. -/
theorem triPackingTotal_le_triCoverWeight {w : Sym2 V → ℝ} {x : Finset V → ℝ} {y : Sym2 V → ℝ}
    (hx : G.IsFracTriPacking w x) (hy : G.IsFracTriCover y) :
    G.triPackingTotal x ≤ G.triCoverWeight w y := by
  rw [triPackingTotal_eq_dotProduct, triCoverWeight_eq_dotProduct]
  exact LinearProgramming.ineq_weak_duality
    ((isIneqPrimalFeasible_triIncidenceMatrix_iff G y).mpr hy)
    ((isIneqDualFeasible_triIncidenceMatrix_iff G w x).mpr hx)

/-- Any fractional triangle packing has total weight at most `G.fracTriCoverNum w`. -/
theorem triPackingTotal_le_fracTriCoverNum {w : Sym2 V → ℝ} {x : Finset V → ℝ}
    (hx : G.IsFracTriPacking w x) : G.triPackingTotal x ≤ G.fracTriCoverNum w :=
  G.le_fracTriCoverNum_of_forall w fun _ hy ↦ G.triPackingTotal_le_triCoverWeight hx hy

/-- Under nonnegative edge weights, `G.fracTriPackingNum w` is at most the weight of any
fractional triangle cover. -/
theorem fracTriPackingNum_le_triCoverWeight {w y : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hy : G.IsFracTriCover y) :
    G.fracTriPackingNum w ≤ G.triCoverWeight w y :=
  G.fracTriPackingNum_le_of_forall hw fun _ hx ↦ G.triPackingTotal_le_triCoverWeight hx hy

/-- Under nonnegative edge weights, weak duality holds between `ν*_w(G)` and `τ*_w(G)`. -/
theorem fracTriPackingNum_le_fracTriCoverNum {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    G.fracTriPackingNum w ≤ G.fracTriCoverNum w :=
  G.fracTriPackingNum_le_of_forall hw fun _ hx ↦ G.triPackingTotal_le_fracTriCoverNum hx

private lemma exists_optimal_fractional_pair {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ (x : Finset V → ℝ) (y : Sym2 V → ℝ),
      G.IsFracTriPacking w x ∧ G.IsFracTriCover y ∧
        G.triPackingTotal x = G.fracTriPackingNum w ∧
        G.triCoverWeight w y = G.fracTriCoverNum w ∧
        G.fracTriPackingNum w = G.fracTriCoverNum w := by
  have hP : ∃ y' : ↥G.edgeFinset → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (triIncidenceMatrix G) (fun _ ↦ 1) y' :=
    ⟨fun _ ↦ 1, (isIneqPrimalFeasible_triIncidenceMatrix_iff G (fun _ ↦ 1)).mpr
      G.isFracTriCover_one⟩
  have hD : ∃ x' : ↥(G.cliqueFinset 3) → ℝ,
      LinearProgramming.IsIneqDualFeasible (triIncidenceMatrix G) (fun e ↦ w e.val) x' :=
    ⟨fun _ ↦ 0, (isIneqDualFeasible_triIncidenceMatrix_iff G w 0).mpr
      (G.isFracTriPacking_zero hw)⟩
  obtain ⟨y', x', hy', hx', hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  refine ⟨extendPacking G x', extendCover G y', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← isIneqDualFeasible_triIncidenceMatrix_iff, restrict_extendPacking]
    exact hx'.isIneqDualFeasible
  · rw [← isIneqPrimalFeasible_triIncidenceMatrix_iff, restrict_extendCover]
    exact hy'.isIneqPrimalFeasible
  · rw [triPackingTotal_eq_dotProduct, restrict_extendPacking, hx'.dotProduct_eq_sSup,
      fracTriPackingNum_def, image_triPackingTotal_eq]
  · rw [triCoverWeight_eq_dotProduct, restrict_extendCover, hy'.dotProduct_eq_sInf,
      fracTriCoverNum_def, image_triCoverWeight_eq]
  · rw [fracTriPackingNum_def, image_triPackingTotal_eq, ← hx'.dotProduct_eq_sSup, ← hEq,
      hy'.dotProduct_eq_sInf, fracTriCoverNum_def, image_triCoverWeight_eq]

/-- **Primal attainment for fractional triangle packing**: under nonnegative edge weights `w`,
there exists a feasible fractional triangle packing achieving `G.fracTriPackingNum w`. -/
theorem exists_optimal_isFracTriPacking {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ x, G.IsFracTriPacking w x ∧ G.triPackingTotal x = G.fracTriPackingNum w := by
  obtain ⟨x, _, hx, _, hx_eq, _, _⟩ := exists_optimal_fractional_pair G hw
  exact ⟨x, hx, hx_eq⟩

/-- **Primal attainment for fractional triangle covering**: under nonnegative edge weights `w`,
there exists a feasible fractional triangle cover achieving `G.fracTriCoverNum w`. -/
theorem exists_optimal_isFracTriCover {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ y, G.IsFracTriCover y ∧ G.triCoverWeight w y = G.fracTriCoverNum w := by
  obtain ⟨_, y, _, hy, _, hy_eq, _⟩ := exists_optimal_fractional_pair G hw
  exact ⟨y, hy, hy_eq⟩

/-- **Strong LP duality for fractional triangle packing and covering**: for any finite simple graph
`G` and nonnegative edge weights `w`, `ν*_w(G) = τ*_w(G)`. -/
theorem fracTriPackingNum_eq_fracTriCoverNum {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    G.fracTriPackingNum w = G.fracTriCoverNum w := by
  obtain ⟨_, _, _, _, _, _, hEq⟩ := exists_optimal_fractional_pair G hw
  exact hEq

/-- Every weighted integral triangle packing number is bounded above by its fractional relaxation:
`ν_w(G) ≤ ν*_w(G)`. -/
theorem weightedTriPackingNum_le_fracTriPackingNum (w : Sym2 V → ℕ) :
    (G.weightedTriPackingNum w : ℝ) ≤ G.fracTriPackingNum (fun e ↦ (w e : ℝ)) := by
  obtain ⟨x, hx, hsum⟩ := G.exists_optimal_isIntTriPacking w
  have hx_real : (G.weightedTriPackingNum w : ℝ) = G.triPackingTotal (fun T ↦ (x T : ℝ)) := by
    rw [triPackingTotal_def, ← hsum, Nat.cast_sum]
  rw [hx_real]
  exact G.triPackingTotal_le_fracTriPackingNum hx.isFracTriPacking

/-- Under nonnegative real edge weights `w`, the fractional triangle cover number is at most the
real-weighted integral triangle cover number: `τ*_w(G) ≤ τ_w(G)`. -/
theorem fracTriCoverNum_le_weightedRealTriCoverNum {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    G.fracTriCoverNum w ≤ G.weightedRealTriCoverNum w := by
  obtain ⟨y, hy, _, hsum⟩ := G.exists_optimal_isIntTriCover_real hw
  rw [← hsum]
  exact G.fracTriCoverNum_le_triCoverWeight hw hy.isFracTriCover

/-- For integer edge weights `w : Sym2 V → ℕ`, the casted integer cover number equals the
real-weighted integral cover number. -/
theorem weightedTriCoverNum_cast_eq_weightedRealTriCoverNum (w : Sym2 V → ℕ) :
    (G.weightedTriCoverNum w : ℝ) = G.weightedRealTriCoverNum (fun e ↦ (w e : ℝ)) := by
  refine le_antisymm ?_ ?_
  · refine G.le_weightedRealTriCoverNum_of_forall _ fun y hy ↦ ?_
    have hle : G.weightedTriCoverNum w ≤ ∑ e ∈ G.edgeFinset, w e * y e :=
      G.weightedTriCoverNum_le_sum hy
    have hcast : ((∑ e ∈ G.edgeFinset, w e * y e : ℕ) : ℝ) =
        G.triCoverWeight (fun e ↦ (w e : ℝ)) (fun e ↦ (y e : ℝ)) := by
      rw [triCoverWeight_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by simp
    rw [← hcast]
    exact_mod_cast hle
  · obtain ⟨y, hy, hsum⟩ := G.exists_optimal_isIntTriCover w
    have hcast : (G.weightedTriCoverNum w : ℝ) =
        G.triCoverWeight (fun e ↦ (w e : ℝ)) (fun e ↦ (y e : ℝ)) := by
      rw [triCoverWeight_def, ← hsum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by simp
    rw [hcast]
    exact G.weightedRealTriCoverNum_le_triCoverWeight (fun _ _ ↦ Nat.cast_nonneg _) hy

/-- Every integer-weighted fractional triangle cover number is bounded above by the integral
cover number: `τ*_w(G) ≤ τ_w(G)`. -/
theorem fracTriCoverNum_le_weightedTriCoverNum (w : Sym2 V → ℕ) :
    G.fracTriCoverNum (fun e ↦ (w e : ℝ)) ≤ (G.weightedTriCoverNum w : ℝ) := by
  rw [G.weightedTriCoverNum_cast_eq_weightedRealTriCoverNum w]
  exact G.fracTriCoverNum_le_weightedRealTriCoverNum (fun _ _ ↦ Nat.cast_nonneg _)

/-- Integral sandwich bound `ν_w(G) ≤ τ_w(G)` for weighted triangle packing and covering. -/
theorem weightedTriPackingNum_le_weightedTriCoverNum (w : Sym2 V → ℕ) :
    G.weightedTriPackingNum w ≤ G.weightedTriCoverNum w := by
  have hle : (G.weightedTriPackingNum w : ℝ) ≤ (G.weightedTriCoverNum w : ℝ) :=
    (G.weightedTriPackingNum_le_fracTriPackingNum w).trans
      ((G.fracTriPackingNum_eq_fracTriCoverNum (fun _ _ ↦ Nat.cast_nonneg _)).trans_le
        (G.fracTriCoverNum_le_weightedTriCoverNum w))
  exact_mod_cast hle

end LPDuality

/-! ### Unweighted bridges and bounds -/

section UnweightedBridges

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma card_inter_le_one_of_not_mem_same_edge {T₁ T₂ : Finset V}
    (hT₁ : T₁ ∈ G.cliqueFinset 3)
    (hno : ∀ e ∈ G.edgeFinset, e ∈ T₁.sym2 → e ∉ T₂.sym2) : #(T₁ ∩ T₂) ≤ 1 := by
  by_contra! hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  have hadj : G.Adj u v := (mem_cliqueFinset_iff.mp hT₁).isClique (Finset.mem_inter.mp hu).1
    (Finset.mem_inter.mp hv).1 huv
  exact hno s(u, v) (mem_edgeFinset.mpr hadj)
    (Finset.mk_mem_sym2_iff.mpr ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1⟩)
    (Finset.mk_mem_sym2_iff.mpr ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2⟩)

/-- **Unweighted triangle packing bridge**: `G.maxEdgeDisjointTriangles` (`t_e(G)`) equals
`G.weightedTriPackingNum (fun _ ↦ 1)` (`ν(G)`). -/
theorem maxEdgeDisjointTriangles_eq_weightedTriPackingNum_one :
    G.maxEdgeDisjointTriangles = G.weightedTriPackingNum (fun _ ↦ 1) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒯, h𝒯, hcard⟩ :=
      G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    let x : Finset V → ℕ := fun T ↦ if T ∈ 𝒯 then 1 else 0
    have hx : G.IsIntTriPacking (fun _ ↦ 1) x := fun e he ↦ by
      have hsub : (G.cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2 ∧ T ∈ 𝒯) =
          ((G.cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2)).filter (· ∈ 𝒯) := by
        ext T; simp only [Finset.mem_filter]; tauto
      have hcard_le : #((G.cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2 ∧ T ∈ 𝒯)) ≤ 1 := by
        refine Finset.card_le_one.mpr fun T₁ h₁ T₂ h₂ ↦ ?_
        by_contra hne
        simp only [Finset.mem_filter] at h₁ h₂
        have hle := h𝒯.card_inter_le_one h₁.2.2 h₂.2.2 hne
        have hdiag := G.not_isDiag_of_mem_edgeFinset he
        induction e using Sym2.ind with | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hdiag
        obtain ⟨hu₁, hv₁⟩ := Finset.mk_mem_sym2_iff.mp h₁.2.1
        obtain ⟨hu₂, hv₂⟩ := Finset.mk_mem_sym2_iff.mp h₂.2.1
        have hsub_pair : ({u, v} : Finset V) ⊆ T₁ ∩ T₂ := fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
          · rw [Finset.mem_singleton.mp hw]; exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
        have h2 : 2 ≤ #(T₁ ∩ T₂) := (Finset.card_pair huv).symm ▸ Finset.card_le_card hsub_pair
        omega
      calc
        ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T
          = ∑ T ∈ (G.cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2), if T ∈ 𝒯 then 1 else 0 := rfl
        _ = #(((G.cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2)).filter (· ∈ 𝒯)) := by
              rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one,
                Finset.filter_mem_eq_inter]
        _ = #((G.cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2 ∧ T ∈ 𝒯)) := by rw [hsub]
        _ ≤ 1 := hcard_le
    have hsum : ∑ T ∈ G.cliqueFinset 3, x T = G.maxEdgeDisjointTriangles := by
      have hsub : 𝒯 ⊆ G.cliqueFinset 3 := (isEdgeDisjointTriangleFamily_iff.mp h𝒯).1
      rw [← hcard]
      simp only [x, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      simp
    exact hsum ▸ G.sum_le_weightedTriPackingNum hx
  · obtain ⟨x, hx, hsum⟩ := G.exists_optimal_isIntTriPacking (fun _ ↦ 1)
    have hx_le : ∀ T ∈ G.cliqueFinset 3, x T ≤ 1 := fun T hT ↦ by
      have hpos : (G.edgeFinset.filter (· ∈ T.sym2)).Nonempty :=
        Finset.card_pos.mp (by rw [card_filter_edgeFinset_mem_sym2_eq_three G hT]; decide)
      obtain ⟨e, he⟩ := hpos
      obtain ⟨heG, heT⟩ := Finset.mem_filter.mp he
      have hle : x T ≤ ∑ T' ∈ G.cliqueFinset 3 with e ∈ T'.sym2, x T' :=
        Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hT, heT⟩)
      exact hle.trans (hx.sum_le heG)
    let 𝒯 : Finset (Finset V) := (G.cliqueFinset 3).filter (fun T ↦ 0 < x T)
    have h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯 := by
      refine isEdgeDisjointTriangleFamily_iff.mpr
        ⟨Finset.filter_subset _ _, fun T₁ h₁ T₂ h₂ hne ↦ ?_⟩
      have h₁' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      have h₂' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      refine card_inter_le_one_of_not_mem_same_edge G h₁'.1 fun e heG he₁ he₂ ↦ ?_
      have h12 : x T₁ + x T₂ ≤ ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T := by
        have hsub : {T₁, T₂} ⊆ (G.cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2) := by
          intro T hT
          rcases Finset.mem_insert.mp hT with rfl | hT
          · exact Finset.mem_filter.mpr ⟨h₁'.1, he₁⟩
          · rw [Finset.mem_singleton.mp hT]; exact Finset.mem_filter.mpr ⟨h₂'.1, he₂⟩
        have hsum_pair := Finset.sum_le_sum_of_subset (f := x) hsub
        rwa [Finset.sum_pair hne] at hsum_pair
      have hle1 := hx.sum_le heG
      omega
    have hcard : #𝒯 = ∑ T ∈ G.cliqueFinset 3, x T := by
      have hsplit : ∑ T ∈ G.cliqueFinset 3, x T =
          ∑ T ∈ 𝒯, x T + ∑ T ∈ (G.cliqueFinset 3).filter (fun T ↦ ¬ 0 < x T), x T := by
        simpa [𝒯] using (Finset.sum_filter_add_sum_filter_not (G.cliqueFinset 3)
          (fun T ↦ 0 < x T) x).symm
      have hzero : ∑ T ∈ (G.cliqueFinset 3).filter (fun T ↦ ¬ 0 < x T), x T = 0 :=
        Finset.sum_eq_zero fun T hT ↦ by
          have hnot : ¬ 0 < x T := (Finset.mem_filter.mp hT).2
          omega
      have hone : ∑ T ∈ 𝒯, x T = #𝒯 := by
        calc
          ∑ T ∈ 𝒯, x T = ∑ _T ∈ 𝒯, (1 : ℕ) := Finset.sum_congr rfl fun T hT ↦ by
            have hT' := Finset.mem_filter.mp hT
            have hle := hx_le T hT'.1
            omega
          _ = #𝒯 := by simp
      omega
    rw [← hsum, ← hcard]
    exact h𝒯.card_le_maxEdgeDisjointTriangles

/-- Unweighted integral triangle packing number is at most the fractional packing number:
`(G.maxEdgeDisjointTriangles : ℝ) ≤ G.fracTriPackingNum (fun _ ↦ 1)`. -/
theorem maxEdgeDisjointTriangles_le_fracTriPackingNum_one :
    (G.maxEdgeDisjointTriangles : ℝ) ≤ G.fracTriPackingNum (fun _ ↦ 1) := by
  rw [G.maxEdgeDisjointTriangles_eq_weightedTriPackingNum_one]
  simpa using G.weightedTriPackingNum_le_fracTriPackingNum (fun _ ↦ 1)

/-- **Trivial `3ν` triangle cover bound**: `τ(G) ≤ 3 ν(G) = 3 t_e(G)` for every finite simple
graph `G`. -/
theorem weightedTriCoverNum_one_le_three_mul_maxEdgeDisjointTriangles :
    G.weightedTriCoverNum (fun _ ↦ 1) ≤ 3 * G.maxEdgeDisjointTriangles := by
  classical
  obtain ⟨𝒯, h𝒯, hcard⟩ :=
    G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  let E_cov : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∃ T ∈ 𝒯, e ∈ T.sym2
  let y : Sym2 V → ℕ := fun e ↦ if e ∈ E_cov then 1 else 0
  have hy : G.IsIntTriCover y := by
    intro T hT
    by_contra! hlt
    have hzero : ∀ e ∈ G.edgeFinset, e ∈ T.sym2 → e ∉ E_cov := by
      intro e heG heT he_cov
      have hle : y e ≤ ∑ e' ∈ G.edgeFinset with e' ∈ T.sym2, y e' :=
        Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨heG, heT⟩)
      have hy1 : y e = 1 := by simp [y, he_cov]
      omega
    have hT_not : T ∉ 𝒯 := fun hT_mem ↦ by
      obtain ⟨e, he⟩ := Finset.card_pos.mp
        (by rw [card_filter_edgeFinset_mem_sym2_eq_three G hT]; decide)
      obtain ⟨heG, heT⟩ := Finset.mem_filter.mp he
      exact hzero e heG heT (Finset.mem_filter.mpr ⟨heG, T, hT_mem, heT⟩)
    have hdisj : ∀ S ∈ 𝒯, #(T ∩ S) ≤ 1 := fun S hS ↦
      card_inter_le_one_of_not_mem_same_edge G hT
        (fun e heG heT heS ↦ hzero e heG heT (Finset.mem_filter.mpr ⟨heG, S, hS, heS⟩))
    have h𝒯' : G.IsEdgeDisjointTriangleFamily (insert T 𝒯) := by
      rw [isEdgeDisjointTriangleFamily_iff]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hT, (isEdgeDisjointTriangleFamily_iff.mp h𝒯).1⟩, ?_⟩
      rw [Finset.coe_insert]
      refine Set.pairwise_insert.mpr ⟨(isEdgeDisjointTriangleFamily_iff.mp h𝒯).2, fun S hS _ ↦ ?_⟩
      exact ⟨hdisj S hS, by rw [Finset.inter_comm]; exact hdisj S hS⟩
    have hle := h𝒯'.card_le_maxEdgeDisjointTriangles
    rw [Finset.card_insert_of_notMem hT_not, hcard] at hle
    omega
  have hsum : ∑ e ∈ G.edgeFinset, 1 * y e = #E_cov := by
    simp only [one_mul, y, Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub : E_cov ⊆ G.edgeFinset := Finset.filter_subset _ _
    rw [Finset.inter_eq_right.mpr hsub]
  have hcov_le : #E_cov ≤ 3 * #𝒯 := by
    have hsub : E_cov ⊆ 𝒯.biUnion fun T ↦ G.edgeFinset.filter (· ∈ T.sym2) := by
      intro e he
      obtain ⟨heG, T, hT, heT⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_filter.mpr ⟨heG, heT⟩⟩
    calc
      #E_cov ≤ #(𝒯.biUnion fun T ↦ G.edgeFinset.filter (· ∈ T.sym2)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ T ∈ 𝒯, #{e ∈ G.edgeFinset | e ∈ T.sym2} := Finset.card_biUnion_le
      _ = ∑ _T ∈ 𝒯, 3 := Finset.sum_congr rfl fun T hT ↦
          card_filter_edgeFinset_mem_sym2_eq_three G ((isEdgeDisjointTriangleFamily_iff.mp h𝒯).1 hT)
      _ = 3 * #𝒯 := by simp [mul_comm]
  calc
    G.weightedTriCoverNum (fun _ ↦ 1) ≤ ∑ e ∈ G.edgeFinset, 1 * y e :=
      G.weightedTriCoverNum_le_sum hy
    _ = #E_cov := hsum
    _ ≤ 3 * #𝒯 := hcov_le
    _ = 3 * G.maxEdgeDisjointTriangles := by rw [hcard]

end UnweightedBridges

/-! ### `K₄` fractional gap and negative witnesses -/

section Witnesses

private lemma k4_mem_cliqueFinset_three_iff (T : Finset (Fin 4)) :
    T ∈ (⊤ : SimpleGraph (Fin 4)).cliqueFinset 3 ↔ ∃ i : Fin 4, T = Finset.univ.erase i := by
  rw [mem_cliqueFinset_iff, isNClique_iff]
  constructor
  · rintro ⟨_, hcard⟩
    have hcompl : (Finset.univ \ T).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Fintype.card_fin, hcard]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨i, ?_⟩
    ext x
    have hmem : x ∈ Finset.univ \ T ↔ x = i := by rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    tauto
  · rintro ⟨i, rfl⟩
    refine ⟨IsClique.top _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma k4_erase_injective :
    Function.Injective (fun i : Fin 4 ↦ (Finset.univ : Finset (Fin 4)).erase i) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hi : i ∈ (Finset.univ : Finset (Fin 4)).erase j :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
  rw [← hij] at hi
  exact (Finset.notMem_erase i _) hi

private lemma k4_card_cliqueFinset_three :
    #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) = 4 := by
  have heq : (⊤ : SimpleGraph (Fin 4)).cliqueFinset 3 =
      (Finset.univ : Finset (Fin 4)).image (fun i ↦ Finset.univ.erase i) := by
    ext T
    rw [k4_mem_cliqueFinset_three_iff, Finset.mem_image]
    simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ k4_erase_injective, Finset.card_univ, Fintype.card_fin]

private lemma k4_card_filter_triangles_of_mem_edgeFinset {e : Sym2 (Fin 4)}
    (he : e ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset) :
    #(((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2)) = 2 := by
  have hdiag := (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeFinset he
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hdiag
  have heq : ((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3).filter (fun T ↦ s(u, v) ∈ T.sym2) =
      ((Finset.univ : Finset (Fin 4)) \ {u, v}).image (fun i ↦ Finset.univ.erase i) := by
    ext T
    simp only [Finset.mem_filter, k4_mem_cliqueFinset_three_iff, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    constructor
    · rintro ⟨⟨i, rfl⟩, hsym⟩
      obtain ⟨hu, hv⟩ := Finset.mk_mem_sym2_iff.mp hsym
      exact ⟨i, ⟨(Finset.mem_erase.mp hu).1.symm, (Finset.mem_erase.mp hv).1.symm⟩, rfl⟩
    · rintro ⟨i, ⟨hiu, hiv⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, Finset.mk_mem_sym2_iff.mpr
        ⟨Finset.mem_erase.mpr ⟨Ne.symm hiu, Finset.mem_univ u⟩,
         Finset.mem_erase.mpr ⟨Ne.symm hiv, Finset.mem_univ v⟩⟩⟩
  rw [heq, Finset.card_image_of_injective _ k4_erase_injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair huv]

/-- **`K₄` fractional integrality gap witness**: on `K₄ = (⊤ : SimpleGraph (Fin 4))` with unit
edge weights, the integral packing number is `1`, the fractional packing and cover numbers are
both `2`, the integral cover number is `2`, and the all-ones triangle weighting fails to be a
fractional packing. -/
theorem top_fin_four_fractional_gap_witness :
    (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles = 1 ∧
      (⊤ : SimpleGraph (Fin 4)).weightedTriPackingNum (fun _ ↦ 1) = 1 ∧
      (⊤ : SimpleGraph (Fin 4)).fracTriPackingNum (fun _ ↦ 1) = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).fracTriCoverNum (fun _ ↦ 1) = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).weightedTriCoverNum (fun _ ↦ 1) = 2 ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsFracTriPacking (fun _ ↦ 1) (fun _ ↦ 1) := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  have hte_ge : 1 ≤ K4.maxEdgeDisjointTriangles := by
    have hfam : K4.IsEdgeDisjointTriangleFamily {({0, 1, 2} : Finset (Fin 4))} :=
      (isEdgeDisjointTriangleFamily_singleton_iff _ _).mpr ⟨IsClique.top _, by decide⟩
    simpa using hfam.card_le_maxEdgeDisjointTriangles
  have hte_le : K4.maxEdgeDisjointTriangles ≤ 1 := by
    obtain ⟨𝒯, h𝒯, hcard⟩ :=
      K4.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    rw [← hcard]
    refine Finset.card_le_one.mpr fun s hs t ht ↦ ?_
    by_contra hne
    have hs3 : s.card = 3 := (h𝒯.isNClique hs).card_eq
    have ht3 : t.card = 3 := (h𝒯.isNClique ht).card_eq
    have hunion : #(s ∪ t) ≤ 4 := by simpa using Finset.card_le_univ (s ∪ t)
    have hiu := Finset.card_union_add_card_inter s t
    have hle := h𝒯.card_inter_le_one hs ht hne
    omega
  have hte : K4.maxEdgeDisjointTriangles = 1 := by omega
  have hnu : K4.weightedTriPackingNum (fun _ ↦ 1) = 1 := by
    rw [← K4.maxEdgeDisjointTriangles_eq_weightedTriPackingNum_one, hte]
  have hx_feas : K4.IsFracTriPacking (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) := by
    refine ⟨fun _ _ ↦ by norm_num, fun e he ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, k4_card_filter_triangles_of_mem_edgeFinset he]
    norm_num
  have hx_val : K4.triPackingTotal (fun _ ↦ (1 / 2 : ℝ)) = 2 := by
    rw [triPackingTotal_def, Finset.sum_const, nsmul_eq_mul, k4_card_cliqueFinset_three]
    norm_num
  have h2_le_frac : 2 ≤ K4.fracTriPackingNum (fun _ ↦ 1) :=
    hx_val ▸ K4.triPackingTotal_le_fracTriPackingNum hx_feas
  let e01 : Sym2 (Fin 4) := s(0, 1)
  let e23 : Sym2 (Fin 4) := s(2, 3)
  have he01 : e01 ∈ K4.edgeFinset := mem_edgeFinset.mpr (by decide : K4.Adj 0 1)
  have he23 : e23 ∈ K4.edgeFinset := mem_edgeFinset.mpr (by decide : K4.Adj 2 3)
  have hne0123 : e01 ≠ e23 := by simp [e01, e23]
  let y : Sym2 (Fin 4) → ℕ := fun e ↦ if e = e01 ∨ e = e23 then 1 else 0
  have hy_cover : K4.IsIntTriCover y := by
    intro T hT
    obtain ⟨i, rfl⟩ := (k4_mem_cliqueFinset_three_iff T).mp hT
    have hit : ∀ e ∈ K4.edgeFinset, e ∈ (Finset.univ.erase i).sym2 → y e = 1 →
        1 ≤ ∑ e' ∈ K4.edgeFinset with e' ∈ (Finset.univ.erase i).sym2, y e' :=
      fun e heG heT hye ↦ hye ▸ Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨heG, heT⟩)
    fin_cases i
    · exact hit e23 he23 (Finset.mk_mem_sym2_iff.mpr ⟨by decide, by decide⟩) (by simp [y])
    · exact hit e23 he23 (Finset.mk_mem_sym2_iff.mpr ⟨by decide, by decide⟩) (by simp [y])
    · exact hit e01 he01 (Finset.mk_mem_sym2_iff.mpr ⟨by decide, by decide⟩) (by simp [y])
    · exact hit e01 he01 (Finset.mk_mem_sym2_iff.mpr ⟨by decide, by decide⟩) (by simp [y])
  have hy_cost : ∑ e ∈ K4.edgeFinset, 1 * y e = 2 := by
    have hfilt : K4.edgeFinset.filter (fun e ↦ e = e01 ∨ e = e23) = {e01, e23} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    calc
      ∑ e ∈ K4.edgeFinset, 1 * y e
        = ∑ e ∈ K4.edgeFinset, if e = e01 ∨ e = e23 then (1 : ℕ) else 0 := by simp [y]
      _ = #(K4.edgeFinset.filter (fun e ↦ e = e01 ∨ e = e23)) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = #({e01, e23} : Finset (Sym2 (Fin 4))) := by rw [hfilt]
      _ = 2 := Finset.card_pair hne0123
  have htau_le : K4.weightedTriCoverNum (fun _ ↦ 1) ≤ 2 :=
    hy_cost ▸ K4.weightedTriCoverNum_le_sum hy_cover
  have hduality : K4.fracTriPackingNum (fun _ ↦ 1) = K4.fracTriCoverNum (fun _ ↦ 1) :=
    K4.fracTriPackingNum_eq_fracTriCoverNum (fun _ _ ↦ zero_le_one)
  have hfrac_le_tau :
      K4.fracTriCoverNum (fun _ ↦ 1) ≤ (K4.weightedTriCoverNum (fun _ ↦ 1) : ℝ) := by
    simpa using K4.fracTriCoverNum_le_weightedTriCoverNum (fun _ ↦ 1)
  have htau_le_real : (K4.weightedTriCoverNum (fun _ ↦ 1) : ℝ) ≤ 2 := by exact_mod_cast htau_le
  have hfrac_p : K4.fracTriPackingNum (fun _ ↦ 1) = 2 := by linarith
  have hfrac_c : K4.fracTriCoverNum (fun _ ↦ 1) = 2 := by linarith
  have htau_ge : 2 ≤ K4.weightedTriCoverNum (fun _ ↦ 1) := by
    have h2 : (2 : ℝ) ≤ (K4.weightedTriCoverNum (fun _ ↦ 1) : ℝ) := by linarith
    exact_mod_cast h2
  have htau : K4.weightedTriCoverNum (fun _ ↦ 1) = 2 := by omega
  have hnot : ¬ K4.IsFracTriPacking (fun _ ↦ 1) (fun _ ↦ 1) := by
    intro h
    have hle := h.sum_le he01
    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      k4_card_filter_triangles_of_mem_edgeFinset he01] at hle
    norm_num at hle
  exact ⟨hte, hnu, hfrac_p, hfrac_c, htau, hnot⟩

/-- Negative feasibility witnesses on `K₄ = (⊤ : SimpleGraph (Fin 4))` showing that unit
triangle weights violate integral packing and zero edge weights violate both fractional and
integral triangle covering. -/
theorem top_fin_four_negative_witnesses :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsIntTriPacking (fun _ ↦ 1) (fun _ ↦ 1) ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsFracTriCover 0 ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsIntTriCover 0 := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  have h1 : ¬ K4.IsIntTriPacking (fun _ ↦ 1) (fun _ ↦ 1) := by
    intro h
    have he : s((0 : Fin 4), (1 : Fin 4)) ∈ K4.edgeFinset :=
      mem_edgeFinset.mpr (by decide : K4.Adj 0 1)
    have hle := h.sum_le he
    rw [Finset.sum_const, smul_eq_mul, mul_one,
      k4_card_filter_triangles_of_mem_edgeFinset he] at hle
    omega
  have hT : ({0, 1, 2} : Finset (Fin 4)) ∈ K4.cliqueFinset 3 :=
    (k4_mem_cliqueFinset_three_iff _).mpr ⟨3, by ext x; fin_cases x <;> decide⟩
  have h2 : ¬ K4.IsFracTriCover 0 := fun h ↦ by
    have hle := h.one_le_sum hT
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hle
    norm_num at hle
  have h3 : ¬ K4.IsIntTriCover 0 := fun h ↦ by
    have hle := h.one_le_sum hT
    simp at hle
  exact ⟨h1, h2, h3⟩

end Witnesses

end SimpleGraph
