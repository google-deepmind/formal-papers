module

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Probability.Concentration.MomentEfronStein
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Multilinear Hypergraph Polynomials, Partial Expectations, and Efron--Stein Variance Bounds

Core definitions and structural identities for multilinear hypergraph polynomials over edge-indexed
finite multi-hypergraphs `MultiHypergraph V E`, partial polynomials and expectations under
independent Bernoulli vertex sampling `Ber((1 : ℕ), 0, p)`, vertex-link and derivative
multi-hypergraphs, exact Bernoulli expectations, and Efron--Stein `V_+` variance bounds.

## Main declarations

- `ProbabilityTheory.hypergraphPoly`, `ProbabilityTheory.hypergraphPolyPartial`,
  `ProbabilityTheory.hypergraphPolyPartialExp`, `ProbabilityTheory.maxPartialExp`,
  `ProbabilityTheory.maxPolyExp`, `ProbabilityTheory.maxDerivExp`: multilinear hypergraph
  polynomials, partial polynomials, partial expectations, and maximal expectation parameters
  `μ` and `μ'`.
- `ProbabilityTheory.integral_hypergraphPolyPartial`, `ProbabilityTheory.integral_hypergraphPoly`:
  exact Bernoulli product expectation formulas for partial and full hypergraph polynomials.
- `ProbabilityTheory.hypergraphVertexLink`, `ProbabilityTheory.derivHypergraph`,
  `ProbabilityTheory.derivWeights`, `ProbabilityTheory.maxSinglePartial`: vertex-link and
  derivative multi-hypergraphs and maximum single-vertex partial derivative.
- `ProbabilityTheory.efronSteinVPlus_hypergraphPoly_le`,
  `ProbabilityTheory.efronSteinVPlus_neg_hypergraphPoly_le`: pointwise Efron--Stein `V_+` bounds
  for `f` and `-f` on the Boolean cube.

## References

* Jop Briët, Davi Castro-Silva, *On the threshold for Szemer\'edi's theorem with random
  differences*, arXiv:2304.03234 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Hypergraph Polynomials and Partial Expectations -/

section Definitions

variable {V E : Type*}

/-- The multilinear hypergraph polynomial `f(x) = ∑ e ∈ H.edges, w e * ∏ v ∈ H.inc e, x v`
associated to an edge-indexed finite multi-hypergraph `H` and edge weights `w`. -/
def hypergraphPoly (H : MultiHypergraph V E) (w : E → ℝ) (x : V → ℝ) : ℝ :=
  ∑ e ∈ H.edges, w e * ∏ v ∈ H.inc e, x v

/-- Definitional unfolding of `hypergraphPoly`. -/
lemma hypergraphPoly_def (H : MultiHypergraph V E) (w : E → ℝ) (x : V → ℝ) :
    hypergraphPoly H w x = ∑ e ∈ H.edges, w e * ∏ v ∈ H.inc e, x v := rfl

/-- Nonnegativity of `hypergraphPoly` for nonnegative edge weights and nonnegative variables. -/
lemma hypergraphPoly_nonneg {H : MultiHypergraph V E} {w : E → ℝ} {x : V → ℝ}
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hx : ∀ v, 0 ≤ x v) : 0 ≤ hypergraphPoly H w x :=
  Finset.sum_nonneg fun e he ↦
    mul_nonneg (hw e he) (Finset.prod_nonneg fun v _ ↦ hx v)

/-- Monotonicity of `hypergraphPoly` in nonnegative variables when edge weights are nonnegative. -/
lemma hypergraphPoly_mono {H : MultiHypergraph V E} {w : E → ℝ} {x y : V → ℝ}
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hx : ∀ v, 0 ≤ x v) (hxy : ∀ v, x v ≤ y v) :
    hypergraphPoly H w x ≤ hypergraphPoly H w y :=
  Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun v _ ↦ hx v) fun v _ ↦ hxy v) (hw e he)

variable [DecidableEq V]

/-- The partial hypergraph polynomial
`f_A(x) = ∑_{e ∈ E(H) : A ⊆ inc(e)} w e * ∏_{v ∈ inc(e) \ A} x v`. -/
def hypergraphPolyPartial (H : MultiHypergraph V E) (w : E → ℝ) (A : Finset V) (x : V → ℝ) :
    ℝ :=
  ∑ e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), w e * ∏ v ∈ H.inc e \ A, x v

/-- Definitional unfolding of `hypergraphPolyPartial`. -/
lemma hypergraphPolyPartial_def (H : MultiHypergraph V E) (w : E → ℝ) (A : Finset V) (x : V → ℝ) :
    hypergraphPolyPartial H w A x =
      ∑ e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), w e * ∏ v ∈ H.inc e \ A, x v := rfl

/-- At `A = ∅`, `hypergraphPolyPartial` coincides with `hypergraphPoly`. -/
@[simp, grind =]
lemma hypergraphPolyPartial_empty (H : MultiHypergraph V E) (w : E → ℝ) (x : V → ℝ) :
    hypergraphPolyPartial H w ∅ x = hypergraphPoly H w x := by
  simp [hypergraphPolyPartial_def, hypergraphPoly_def]

/-- Nonnegativity of `hypergraphPolyPartial` for nonnegative edge weights and variables. -/
lemma hypergraphPolyPartial_nonneg {H : MultiHypergraph V E} {w : E → ℝ} (A : Finset V)
    {x : V → ℝ} (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hx : ∀ v, 0 ≤ x v) :
    0 ≤ hypergraphPolyPartial H w A x :=
  Finset.sum_nonneg fun e he ↦
    mul_nonneg (hw e (Finset.mem_filter.mp he).1) (Finset.prod_nonneg fun v _ ↦ hx v)

/-- If `¬ (A ⊆ H.verts)`, then `hypergraphPolyPartial H w A x = 0`. -/
lemma hypergraphPolyPartial_eq_zero_of_not_subset (H : MultiHypergraph V E) (w : E → ℝ)
    {A : Finset V} (hA : ¬ A ⊆ H.verts) (x : V → ℝ) :
    hypergraphPolyPartial H w A x = 0 := by
  rw [hypergraphPolyPartial_def]
  have hfilt : H.edges.filter (fun e ↦ A ⊆ H.inc e) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hAe⟩
    exact hA (hAe.trans (H.inc_subset_verts heE))
  rw [hfilt, Finset.sum_empty]

/-- The partial expectation `E_p[f_A] = ∑_{e ∈ E(H) : A ⊆ inc(e)} w e * p ^ #(inc(e) \ A)`. -/
def hypergraphPolyPartialExp (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval)
    (A : Finset V) : ℝ :=
  ∑ e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), w e * (p : ℝ) ^ #(H.inc e \ A)

/-- Definitional unfolding of `hypergraphPolyPartialExp`. -/
lemma hypergraphPolyPartialExp_def (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval)
    (A : Finset V) :
    hypergraphPolyPartialExp H w p A =
      ∑ e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), w e * (p : ℝ) ^ #(H.inc e \ A) := rfl

/-- Nonnegativity of `hypergraphPolyPartialExp` for nonnegative edge weights. -/
lemma hypergraphPolyPartialExp_nonneg {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval)
    (A : Finset V) (hw : ∀ e ∈ H.edges, 0 ≤ w e) :
    0 ≤ hypergraphPolyPartialExp H w p A :=
  Finset.sum_nonneg fun e he ↦ mul_nonneg (hw e (Finset.mem_filter.mp he).1)
    (pow_nonneg (unitInterval.nonneg p) _)

/-- If `¬ (A ⊆ H.verts)`, then `hypergraphPolyPartialExp H w p A = 0`. -/
lemma hypergraphPolyPartialExp_eq_zero_of_not_subset (H : MultiHypergraph V E) (w : E → ℝ)
    (p : unitInterval) {A : Finset V} (hA : ¬ A ⊆ H.verts) :
    hypergraphPolyPartialExp H w p A = 0 := by
  rw [hypergraphPolyPartialExp_def]
  have hfilt : H.edges.filter (fun e ↦ A ⊆ H.inc e) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hAe⟩
    exact hA (hAe.trans (H.inc_subset_verts heE))
  rw [hfilt, Finset.sum_empty]

/-- The maximum `i`-th order partial expectation `μ_i = max_{|A| = i, A ⊆ V(H)} E_p[f_A]`
(defined to be `0` when `i > #H.verts`). -/
noncomputable def maxPartialExp (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval)
    (i : ℕ) : ℝ :=
  if h : (H.verts.powersetCard i).Nonempty then
    (H.verts.powersetCard i).sup' h (hypergraphPolyPartialExp H w p)
  else 0

/-- Definitional unfolding of `maxPartialExp`. -/
lemma maxPartialExp_def (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) (i : ℕ) :
    maxPartialExp H w p i =
      if h : (H.verts.powersetCard i).Nonempty then
        (H.verts.powersetCard i).sup' h (hypergraphPolyPartialExp H w p)
      else 0 := rfl

/-- When `#H.verts < i`, `maxPartialExp H w p i = 0`. -/
lemma maxPartialExp_eq_zero_of_lt (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval)
    {i : ℕ} (hi : #H.verts < i) : maxPartialExp H w p i = 0 := by
  have hne : ¬ (H.verts.powersetCard i).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    omega
  rw [maxPartialExp_def, dite_eq_right fun h ↦ absurd h hne]

/-- Nonnegativity of `maxPartialExp` for nonnegative edge weights. -/
lemma maxPartialExp_nonneg {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval) (i : ℕ)
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) : 0 ≤ maxPartialExp H w p i := by
  rw [maxPartialExp_def]
  split_ifs with h
  · obtain ⟨A, hA⟩ := h
    exact (hypergraphPolyPartialExp_nonneg p A hw).trans (Finset.le_sup' _ hA)
  · exact le_rfl

/-- Every partial expectation at a subset `A ⊆ H.verts` is bounded by `maxPartialExp H w p #A`. -/
lemma hypergraphPolyPartialExp_le_maxPartialExp (H : MultiHypergraph V E) (w : E → ℝ)
    (p : unitInterval) {A : Finset V} (hA : A ⊆ H.verts) :
    hypergraphPolyPartialExp H w p A ≤ maxPartialExp H w p #A := by
  have hmem : A ∈ H.verts.powersetCard #A := Finset.mem_powersetCard.mpr ⟨hA, rfl⟩
  have hne : (H.verts.powersetCard #A).Nonempty := ⟨A, hmem⟩
  rw [maxPartialExp_def, dite_eq_left hne]
  exact Finset.le_sup' (hypergraphPolyPartialExp H w p) hmem

/-- The maximum partial expectation `μ = max_{0 ≤ i ≤ #V(H)} μ_i` across all orders `i`. -/
noncomputable def maxPolyExp (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) : ℝ :=
  (Finset.range (#H.verts + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (maxPartialExp H w p)

/-- Definitional unfolding of `maxPolyExp`. -/
lemma maxPolyExp_def (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) :
    maxPolyExp H w p =
      (Finset.range (#H.verts + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (maxPartialExp H w p) := rfl

/-- Nonnegativity of `maxPolyExp` for nonnegative edge weights. -/
lemma maxPolyExp_nonneg {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval)
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) : 0 ≤ maxPolyExp H w p :=
  (maxPartialExp_nonneg p 0 hw).trans
    (Finset.le_sup' (maxPartialExp H w p) (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- Every `maxPartialExp H w p i` is bounded above by `maxPolyExp H w p` when `w ≥ 0`. -/
lemma maxPartialExp_le_maxPolyExp {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval)
    (i : ℕ) (hw : ∀ e ∈ H.edges, 0 ≤ w e) : maxPartialExp H w p i ≤ maxPolyExp H w p := by
  by_cases hi : i ≤ #H.verts
  · exact Finset.le_sup' (maxPartialExp H w p) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [maxPartialExp_eq_zero_of_lt H w p (Nat.lt_of_not_ge hi)]
    exact maxPolyExp_nonneg p hw

/-- Every partial expectation `hypergraphPolyPartialExp H w p A` is bounded by `maxPolyExp H w p`
when `w ≥ 0`. -/
lemma hypergraphPolyPartialExp_le_maxPolyExp {H : MultiHypergraph V E} {w : E → ℝ}
    (p : unitInterval) (A : Finset V) (hw : ∀ e ∈ H.edges, 0 ≤ w e) :
    hypergraphPolyPartialExp H w p A ≤ maxPolyExp H w p := by
  by_cases hA : A ⊆ H.verts
  · exact (hypergraphPolyPartialExp_le_maxPartialExp H w p hA).trans
      (maxPartialExp_le_maxPolyExp p #A hw)
  · rw [hypergraphPolyPartialExp_eq_zero_of_not_subset H w p hA]
    exact maxPolyExp_nonneg p hw

/-- The maximum proper-derivative partial expectation `μ' = max_{1 ≤ i ≤ #V(H)} μ_i`
(defined to be `0` when `H.verts = ∅`). -/
noncomputable def maxDerivExp (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) : ℝ :=
  if h : 1 ≤ #H.verts then
    (Finset.Icc 1 #H.verts).sup' (Finset.nonempty_Icc.mpr h) (maxPartialExp H w p)
  else 0

/-- Definitional unfolding of `maxDerivExp`. -/
lemma maxDerivExp_def (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) :
    maxDerivExp H w p =
      if h : 1 ≤ #H.verts then
        (Finset.Icc 1 #H.verts).sup' (Finset.nonempty_Icc.mpr h) (maxPartialExp H w p)
      else 0 := rfl

/-- Nonnegativity of `maxDerivExp` for nonnegative edge weights. -/
lemma maxDerivExp_nonneg {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval)
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) : 0 ≤ maxDerivExp H w p := by
  rw [maxDerivExp_def]
  split_ifs with h
  · exact (maxPartialExp_nonneg p 1 hw).trans
      (Finset.le_sup' (maxPartialExp H w p) (Finset.mem_Icc.mpr ⟨le_rfl, h⟩))
  · exact le_rfl

/-- Every `maxPartialExp H w p i` with `1 ≤ i` is bounded above by `maxDerivExp H w p` when
`w ≥ 0`. -/
lemma maxPartialExp_le_maxDerivExp {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval)
    {i : ℕ} (hi1 : 1 ≤ i) (hw : ∀ e ∈ H.edges, 0 ≤ w e) :
    maxPartialExp H w p i ≤ maxDerivExp H w p := by
  by_cases hi : i ≤ #H.verts
  · rw [maxDerivExp_def, dite_eq_left (hi1.trans hi)]
    exact Finset.le_sup' (maxPartialExp H w p) (Finset.mem_Icc.mpr ⟨hi1, hi⟩)
  · rw [maxPartialExp_eq_zero_of_lt H w p (Nat.lt_of_not_ge hi)]
    exact maxDerivExp_nonneg p hw

/-- Always `maxDerivExp H w p ≤ maxPolyExp H w p` when `w ≥ 0`. -/
lemma maxDerivExp_le_maxPolyExp {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval)
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) : maxDerivExp H w p ≤ maxPolyExp H w p := by
  rw [maxDerivExp_def]
  split_ifs with h
  · exact Finset.sup'_le _ _ fun i _ ↦ maxPartialExp_le_maxPolyExp p i hw
  · exact maxPolyExp_nonneg p hw

/-- Every proper partial expectation (`A.Nonempty`) is bounded by `maxDerivExp H w p` when
`w ≥ 0`. -/
lemma hypergraphPolyPartialExp_le_maxDerivExp {H : MultiHypergraph V E} {w : E → ℝ}
    (p : unitInterval) {A : Finset V} (hAne : A.Nonempty) (hw : ∀ e ∈ H.edges, 0 ≤ w e) :
    hypergraphPolyPartialExp H w p A ≤ maxDerivExp H w p := by
  by_cases hA : A ⊆ H.verts
  · exact (hypergraphPolyPartialExp_le_maxPartialExp H w p hA).trans
      (maxPartialExp_le_maxDerivExp p hAne.card_pos hw)
  · rw [hypergraphPolyPartialExp_eq_zero_of_not_subset H w p hA]
    exact maxDerivExp_nonneg p hw

end Definitions

/-! ### 2. Algebraic Identities, Bernoulli Expectations, and Efron--Stein Variance Bounds -/

section IdentitiesAndExpectations

private lemma hypergraphPoly_sub_update {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (x : V → ℝ) (v : V) (y : ℝ) :
    hypergraphPoly H w x - hypergraphPoly H w (Function.update x v y) =
      (x v - y) * hypergraphPolyPartial H w {v} x := by
  rw [hypergraphPoly_def, hypergraphPoly_def, ← Finset.sum_sub_distrib,
    hypergraphPolyPartial_def, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hv : v ∈ H.inc e
  · have hsub : {v} ⊆ H.inc e := Finset.singleton_subset_iff.mpr hv
    have hsdiff : (H.inc e).erase v = H.inc e \ {v} := by
      ext u; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton, and_comm]
    have hprod1 : ∏ u ∈ H.inc e, x u = x v * ∏ u ∈ H.inc e \ {v}, x u := by
      rw [← hsdiff]; exact (Finset.mul_prod_erase (H.inc e) x hv).symm
    have hprod2 : ∏ u ∈ H.inc e, Function.update x v y u =
        y * ∏ u ∈ H.inc e \ {v}, x u := by
      have h1 : ∏ u ∈ H.inc e, Function.update x v y u =
          Function.update x v y v * ∏ u ∈ (H.inc e).erase v, Function.update x v y u :=
        (Finset.mul_prod_erase (H.inc e) (Function.update x v y) hv).symm
      rw [h1, Function.update_self, hsdiff]
      congr 1
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hu
      exact Function.update_of_ne hu.2 _ _
    rw [ite_eq_left hsub, hprod1, hprod2]
    ring
  · have hnsub : ¬ ({v} ⊆ H.inc e) := by simpa [Finset.singleton_subset_iff] using hv
    have hprod : ∏ u ∈ H.inc e, Function.update x v y u = ∏ u ∈ H.inc e, x u :=
      Finset.prod_congr rfl fun u hu ↦ Function.update_of_ne (fun huv : u = v ↦ hv (huv ▸ hu)) _ _
    rw [ite_eq_right hnsub, hprod, sub_self]

private lemma sum_mul_hypergraphPolyPartial_singleton {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (x : V → ℝ) :
    ∑ v ∈ H.verts, x v * hypergraphPolyPartial H w {v} x =
      ∑ e ∈ H.edges, (#(H.inc e) : ℝ) * (w e * ∏ u ∈ H.inc e, x u) := by
  simp_rw [hypergraphPolyPartial_def, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hterm : ∀ v ∈ H.verts,
      (if {v} ⊆ H.inc e then x v * (w e * ∏ u ∈ H.inc e \ {v}, x u) else 0) =
        if v ∈ H.inc e then w e * ∏ u ∈ H.inc e, x u else 0 := fun v _ ↦ by
    by_cases hv : v ∈ H.inc e
    · have hsub : {v} ⊆ H.inc e := Finset.singleton_subset_iff.mpr hv
      have hprod : x v * ∏ u ∈ H.inc e \ {v}, x u = ∏ u ∈ H.inc e, x u := by
        rw [show H.inc e \ {v} = (H.inc e).erase v by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase, and_comm]]
        exact Finset.mul_prod_erase (H.inc e) x hv
      rw [ite_eq_left hsub, ite_eq_left hv]
      calc x v * (w e * ∏ u ∈ H.inc e \ {v}, x u)
          = w e * (x v * ∏ u ∈ H.inc e \ {v}, x u) := by ring
        _ = w e * ∏ u ∈ H.inc e, x u := by rw [hprod]
    · have hnsub : ¬ ({v} ⊆ H.inc e) := by simpa [Finset.singleton_subset_iff] using hv
      rw [ite_eq_right hnsub, ite_eq_right hv]
  have hsum : (∑ v ∈ H.verts, if {v} ⊆ H.inc e then x v * (w e * ∏ u ∈ H.inc e \ {v}, x u) else 0) =
      ∑ v ∈ H.verts, if v ∈ H.inc e then w e * ∏ u ∈ H.inc e, x u else 0 :=
    Finset.sum_congr rfl hterm
  rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (H.inc_subset_verts he), Finset.sum_const, nsmul_eq_mul]

private lemma ae_zero_or_one_bernoulliMeasure (p : unitInterval) :
    ∀ᵐ y ∂Ber((1 : ℕ), 0, p), y = 0 ∨ y = 1 := by
  rw [ae_iff]
  have h0 : Ber((1 : ℕ), 0, p) ({0, 1} : Set ℕ)ᶜ = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem p (by measurability) (by simp) (by simp)
  convert h0 using 2
  ext y
  simp

/-- Almost sure `{0, 1}`-valuedness under a finite product of `Ber(1, 0, p)` measures. -/
lemma ae_zero_or_one_berPi {V : Type*} [Fintype V] (p : unitInterval) :
    ∀ᵐ x ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)), ∀ v : V, x v = 0 ∨ x v = 1 := by
  have hcoord : ∀ v : V,
      ∀ᵐ x ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)), x v = 0 ∨ x v = 1 := fun v ↦
    (measurePreserving_eval (fun _ : V ↦ Ber((1 : ℕ), 0, p)) v).quasiMeasurePreserving.ae
      (ae_zero_or_one_bernoulliMeasure p)
  filter_upwards [(Filter.eventually_all_finset Finset.univ).2 fun v _ ↦ hcoord v] with x hx v
  exact hx v (Finset.mem_univ v)

/-- Measurability of a partial hypergraph polynomial on `V → ℕ`. -/
lemma measurable_hypergraphPolyPartial {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (A : Finset V) :
    Measurable (fun x : V → ℕ ↦ hypergraphPolyPartial H w A (fun v ↦ (x v : ℝ))) := by
  simp_rw [hypergraphPolyPartial_def]
  refine Finset.measurable_sum _ fun e _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod _ fun v _ ↦ Measurable.of_discrete.comp (measurable_pi_apply v)

/-- `MemLp` on a Bernoulli product measure from a uniform bound on `{0, 1}^V`. -/
lemma memLp_ae_bound_berPi {V : Type*} [Fintype V] (p : unitInterval)
    {g : (V → ℕ) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x : V → ℕ, (∀ v : V, x v = 0 ∨ x v = 1) → |g x| ≤ C)
    (r : ℝ≥0∞) : MemLp g r (Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) :=
  MemLp.of_bound hg.aestronglyMeasurable C (by
    filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
    rw [Real.norm_eq_abs]
    exact hC x hx)

/-- Pointwise upper bound on `hypergraphPoly` over `{0, 1}^V` by the total edge weight. -/
lemma hypergraphPoly_le_sum_weights {V E : Type*}
    {H : MultiHypergraph V E} {w : E → ℝ} (hw : ∀ e ∈ H.edges, 0 ≤ w e)
    {x : V → ℕ} (hx : ∀ v : V, x v = 0 ∨ x v = 1) :
    hypergraphPoly H w (fun v ↦ (x v : ℝ)) ≤ ∑ e ∈ H.edges, w e := by
  rw [hypergraphPoly_def]
  exact Finset.sum_le_sum fun e he ↦ mul_le_of_le_one_right (hw e he)
    (Finset.prod_le_one₀ (fun _ _ ↦ Nat.cast_nonneg _) fun v _ ↦ by
      rcases hx v with h | h <;> simp [h])

/-- Pointwise upper bound on `hypergraphPolyPartial` over `{0, 1}^V` by total edge weight. -/
lemma hypergraphPolyPartial_le_sum_weights {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} (hw : ∀ e ∈ H.edges, 0 ≤ w e) (A : Finset V)
    {x : V → ℕ} (hx : ∀ v : V, x v = 0 ∨ x v = 1) :
    hypergraphPolyPartial H w A (fun v ↦ (x v : ℝ)) ≤ ∑ e ∈ H.edges, w e := by
  rw [hypergraphPolyPartial_def]
  exact (Finset.sum_le_sum fun e he ↦ mul_le_of_le_one_right (hw e (Finset.mem_filter.mp he).1)
    (Finset.prod_le_one₀ (fun _ _ ↦ Nat.cast_nonneg _) fun v _ ↦ by
      rcases hx v with h | h <;> simp [h])).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      hw _ (by assumption))

private lemma integral_prod_natCast_berPi {V : Type*} [Fintype V]
    (S : Finset V) (p : unitInterval) :
    ∫ x : V → ℕ, ∏ v ∈ S, (x v : ℝ) ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) =
      (p : ℝ) ^ #S := by
  classical
  have heq : (fun x : V → ℕ ↦ ∏ v ∈ S, (x v : ℝ)) =
      fun x ↦ ∏ v : V, (fun w y ↦ if w ∈ S then (y : ℝ) else 1) v (x v) := by
    ext x
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [heq, integral_fintype_prod_eq_prod (fun v (y : ℕ) ↦ if v ∈ S then (y : ℝ) else 1)]
  have hcoord : ∀ v : V,
      (∫ y : ℕ, (if v ∈ S then (y : ℝ) else 1) ∂Ber((1 : ℕ), 0, p)) =
        if v ∈ S then (p : ℝ) else 1 := fun v ↦ by
    split_ifs
    · rw [integral_bernoulliMeasure]; simp
    · rw [integral_const, probReal_univ, one_smul]
  simp_rw [hcoord, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Exact Bernoulli product expectation of a partial hypergraph polynomial `f_A(X)`. -/
theorem integral_hypergraphPolyPartial {V E : Type*} [Fintype V] [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (A : Finset V) (p : unitInterval) :
    ∫ x : V → ℕ, hypergraphPolyPartial H w A (fun v ↦ (x v : ℝ))
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) =
      hypergraphPolyPartialExp H w p A := by
  simp_rw [hypergraphPolyPartial_def]
  rw [integral_finsetSum _ fun e _ ↦ ?_]
  · simp_rw [integral_const_mul, integral_prod_natCast_berPi, hypergraphPolyPartialExp_def]
  · refine Integrable.const_mul (Integrable.of_bound ?_ 1 ?_) _
    · exact (Finset.measurable_prod _ fun v _ ↦
        Measurable.of_discrete.comp (measurable_pi_apply v)).aestronglyMeasurable
    · filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun v _ ↦ by
        rcases hx v with h | h <;> simp [h]

/-- Exact Bernoulli product expectation of a multilinear hypergraph polynomial `f(X)`. -/
theorem integral_hypergraphPoly {V E : Type*} [Fintype V] [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) :
    ∫ x : V → ℕ, hypergraphPoly H w (fun v ↦ (x v : ℝ))
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) =
      hypergraphPolyPartialExp H w p ∅ := by
  simpa only [hypergraphPolyPartial_empty] using integral_hypergraphPolyPartial H w ∅ p

/-- The vertex-link multi-hypergraph `H_v` obtained from edges containing `v`, removing `v`. -/
def hypergraphVertexLink {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (v : V) : MultiHypergraph V E where
  verts := H.verts
  edges := H.edges.filter (fun e ↦ v ∈ H.inc e)
  inc e := if v ∈ H.inc e then H.inc e \ {v} else ∅
  inc_subset_verts e he := by
    rw [Finset.mem_filter] at he
    rw [ite_eq_left he.2]
    exact Finset.sdiff_subset.trans (H.inc_subset_verts he.1)
  inc_eq_empty_of_notMem e he := by
    rw [Finset.mem_filter] at he
    push Not at he
    by_cases hve : v ∈ H.inc e
    · exact absurd (H.mem_edges_of_mem_inc hve) (fun hE ↦ he hE hve)
    · rw [ite_eq_right hve]

/-- Vertices of `hypergraphVertexLink H v`. -/
@[simp] lemma hypergraphVertexLink_verts {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (v : V) : (hypergraphVertexLink H v).verts = H.verts := rfl

/-- Edges of `hypergraphVertexLink H v`. -/
lemma hypergraphVertexLink_edges {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (v : V) :
    (hypergraphVertexLink H v).edges = H.edges.filter (fun e ↦ v ∈ H.inc e) := rfl

/-- Incidence set of `hypergraphVertexLink H v` at edge `e`. -/
lemma hypergraphVertexLink_inc {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (v : V) (e : E) :
    (hypergraphVertexLink H v).inc e = if v ∈ H.inc e then H.inc e \ {v} else ∅ := rfl

/-- Evaluating `hypergraphPoly` on `hypergraphVertexLink H v` equals the `{v}`-partial
polynomial. -/
lemma hypergraphPoly_hypergraphVertexLink {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (v : V) (x : V → ℝ) :
    hypergraphPoly (hypergraphVertexLink H v) w x = hypergraphPolyPartial H w {v} x := by
  rw [hypergraphPoly_def, hypergraphPolyPartial_def]
  have hfilt : (hypergraphVertexLink H v).edges = H.edges.filter (fun e ↦ {v} ⊆ H.inc e) := by
    ext e; simp [hypergraphVertexLink, Finset.singleton_subset_iff]
  rw [hfilt]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases Finset.mem_filter.mp he with ⟨_, hve⟩
  have hv : v ∈ H.inc e := Finset.singleton_subset_iff.mp hve
  simp [hypergraphVertexLink, hv]

/-- Partial expectation of `hypergraphVertexLink H v` at `A`. -/
lemma hypergraphPolyPartialExp_hypergraphVertexLink {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) (v : V) (A : Finset V) :
    hypergraphPolyPartialExp (hypergraphVertexLink H v) w p A =
      if v ∈ A then 0 else hypergraphPolyPartialExp H w p (insert v A) := by
  classical
  split_ifs with hvA
  · rw [hypergraphPolyPartialExp_def]
    have hfilt :
        (hypergraphVertexLink H v).edges.filter
          (fun e ↦ A ⊆ (hypergraphVertexLink H v).inc e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_filter] at he
      have he' : e ∈ H.edges ∧ v ∈ H.inc e := by simpa [hypergraphVertexLink] using he.1
      have hsub : A ⊆ H.inc e \ {v} := by simpa [hypergraphVertexLink, he'.2] using he.2
      exact (Finset.mem_sdiff.mp (hsub hvA)).2 (Finset.mem_singleton_self v)
    rw [hfilt, Finset.sum_empty]
  · simp only [hypergraphPolyPartialExp_def]
    have hfilt :
        (hypergraphVertexLink H v).edges.filter
          (fun e ↦ A ⊆ (hypergraphVertexLink H v).inc e) =
        H.edges.filter (fun e ↦ insert v A ⊆ H.inc e) := by
      ext e
      have h1 : e ∈ (hypergraphVertexLink H v).edges ↔ e ∈ H.edges ∧ v ∈ H.inc e :=
        Finset.mem_filter
      simp only [Finset.mem_filter, h1]
      constructor
      · rintro ⟨⟨heE, hve⟩, hsub⟩
        have hinc : (hypergraphVertexLink H v).inc e = H.inc e \ {v} := by
          dsimp [hypergraphVertexLink]; exact ite_eq_left hve
        rw [hinc] at hsub
        exact ⟨heE, Finset.insert_subset_iff.mpr ⟨hve, hsub.trans Finset.sdiff_subset⟩⟩
      · rintro ⟨heE, hsub⟩
        rcases Finset.insert_subset_iff.mp hsub with ⟨hve, hAsub⟩
        have hinc : (hypergraphVertexLink H v).inc e = H.inc e \ {v} := by
          dsimp [hypergraphVertexLink]; exact ite_eq_left hve
        exact ⟨⟨heE, hve⟩, hinc ▸ Finset.subset_sdiff.mpr
          ⟨hAsub, Finset.disjoint_singleton_right.mpr hvA⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' := Finset.mem_filter.mp he
    have hve : v ∈ H.inc e := (Finset.insert_subset_iff.mp he'.2).1
    have hinc_eq : (hypergraphVertexLink H v).inc e = H.inc e \ {v} := by
      dsimp [hypergraphVertexLink]; exact ite_eq_left hve
    have hinc : (hypergraphVertexLink H v).inc e \ A = H.inc e \ insert v A := by
      rw [hinc_eq]
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
      tauto
    rw [hinc]

/-- `maxPolyExp` of `hypergraphVertexLink H v` is bounded by `maxDerivExp H w p`. -/
lemma maxPolyExp_hypergraphVertexLink_le {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval) (v : V)
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) :
    maxPolyExp (hypergraphVertexLink H v) w p ≤ maxDerivExp H w p := by
  rw [maxPolyExp_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [maxPartialExp_def]
  split_ifs with hne
  · refine Finset.sup'_le _ _ fun A _ ↦ ?_
    rw [hypergraphPolyPartialExp_hypergraphVertexLink]
    split_ifs
    · exact maxDerivExp_nonneg p hw
    · exact hypergraphPolyPartialExp_le_maxDerivExp p (Finset.insert_nonempty v A) hw
  · exact maxDerivExp_nonneg p hw

/-- `maxDerivExp` of `hypergraphVertexLink H v` is bounded by `maxDerivExp H w p`. -/
lemma maxDerivExp_hypergraphVertexLink_le {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} (p : unitInterval) (v : V)
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) :
    maxDerivExp (hypergraphVertexLink H v) w p ≤ maxDerivExp H w p := by
  have hw' : ∀ e ∈ (hypergraphVertexLink H v).edges, 0 ≤ w e := fun e he ↦
    hw e (Finset.mem_filter.mp he).1
  exact (maxDerivExp_le_maxPolyExp p hw').trans (maxPolyExp_hypergraphVertexLink_le p v hw)

/-- The flag-indexed derivative multi-hypergraph `∂H` over edge index type `V × E`. -/
noncomputable def derivHypergraph {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) : MultiHypergraph V (V × E) where
  verts := H.verts
  edges := H.flags
  inc ve := if ve.1 ∈ H.inc ve.2 then H.inc ve.2 \ {ve.1} else ∅
  inc_subset_verts ve hve := by
    rw [ite_eq_left (MultiHypergraph.mem_flags_iff.mp hve).2]
    exact Finset.sdiff_subset.trans (H.inc_subset_verts (MultiHypergraph.mem_flags_iff.mp hve).1)
  inc_eq_empty_of_notMem ve hve := by
    rw [ite_eq_right
      (fun h ↦ hve (MultiHypergraph.mem_flags_iff.mpr ⟨H.mem_edges_of_mem_inc h, h⟩))]

/-- Vertices of `derivHypergraph H`. -/
@[simp] lemma derivHypergraph_verts {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) : (derivHypergraph H).verts = H.verts := rfl

/-- Edges of `derivHypergraph H`. -/
lemma derivHypergraph_edges {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) : (derivHypergraph H).edges = H.flags := rfl

/-- Incidence set of `derivHypergraph H` at flag `(v, e)`. -/
lemma derivHypergraph_inc {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (ve : V × E) :
    (derivHypergraph H).inc ve = if ve.1 ∈ H.inc ve.2 then H.inc ve.2 \ {ve.1} else ∅ := rfl

/-- Scaled edge weights `(v, e) ↦ p * w e` on `derivHypergraph H`. -/
def derivWeights {V E : Type*} (w : E → ℝ) (p : unitInterval) : V × E → ℝ :=
  fun ve ↦ (p : ℝ) * w ve.2

/-- Evaluation of `derivWeights w p` at a flag `(v, e)`. -/
@[simp] lemma derivWeights_apply {V E : Type*} (w : E → ℝ) (p : unitInterval) (ve : V × E) :
    derivWeights w p ve = (p : ℝ) * w ve.2 := rfl

/-- Weighted sum identity relating `hypergraphPoly (derivHypergraph H)` to singleton partials. -/
lemma hypergraphPoly_derivHypergraph {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) (x : V → ℝ) :
    hypergraphPoly (derivHypergraph H) (derivWeights w p) x =
      ∑ v ∈ H.verts, (p : ℝ) * hypergraphPolyPartial H w {v} x := by
  classical
  rw [hypergraphPoly_def]
  simp_rw [hypergraphPolyPartial_def, Finset.mul_sum, Finset.sum_filter]
  have hflags :
      ∑ ve ∈ (derivHypergraph H).edges,
          derivWeights w p ve * ∏ u ∈ (derivHypergraph H).inc ve, x u =
        ∑ ve ∈ H.verts ×ˢ H.edges,
          if ve.1 ∈ H.inc ve.2 then
            (p : ℝ) * w ve.2 * ∏ u ∈ H.inc ve.2 \ {ve.1}, x u
          else 0 := by
    change ∑ ve ∈ H.flags, _ = _
    rw [H.flags_def]
    convert (Finset.sum_filter (p := fun ve : V × E ↦ ve.1 ∈ H.inc ve.2) (s := H.verts ×ˢ H.edges)
      (f := fun ve ↦ derivWeights w p ve * ∏ u ∈ (derivHypergraph H).inc ve, x u)).trans
      (Finset.sum_congr rfl fun ve hve ↦ ?_)
    rcases Finset.mem_product.mp hve with ⟨_, _⟩
    by_cases hinc : ve.1 ∈ H.inc ve.2
    · have hinc_eq : (derivHypergraph H).inc ve = H.inc ve.2 \ {ve.1} := by
        dsimp [derivHypergraph]; exact ite_eq_left hinc
      rw [ite_eq_left hinc, ite_eq_left hinc, hinc_eq]
      simp [derivWeights]
    · rw [ite_eq_right hinc, ite_eq_right hinc]
  rw [hflags, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hv : v ∈ H.inc e
  · have hsub : {v} ⊆ H.inc e := Finset.singleton_subset_iff.mpr hv
    rw [ite_eq_left hv, ite_eq_left hsub]
    ring
  · have hnsub : ¬ ({v} ⊆ H.inc e) := by simpa [Finset.singleton_subset_iff] using hv
    rw [ite_eq_right hv, ite_eq_right hnsub]

/-- Partial expectation bound for `derivHypergraph H` in terms of `H`. -/
lemma hypergraphPolyPartialExp_derivHypergraph_le {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} {k : ℕ}
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hk : ∀ e ∈ H.edges, #(H.inc e) ≤ k)
    (p : unitInterval) (A : Finset V) :
    hypergraphPolyPartialExp (derivHypergraph H) (derivWeights w p) p A ≤
      (k : ℝ) * hypergraphPolyPartialExp H w p A := by
  classical
  rw [hypergraphPolyPartialExp_def, hypergraphPolyPartialExp_def, Finset.mul_sum,
    Finset.sum_filter, Finset.sum_filter]
  have hlhs :
      ∑ ve ∈ (derivHypergraph H).edges,
          (if A ⊆ (derivHypergraph H).inc ve then
            derivWeights w p ve * (p : ℝ) ^ #((derivHypergraph H).inc ve \ A)
          else 0) =
        ∑ ve ∈ H.verts ×ˢ H.edges,
          if ve.1 ∈ H.inc ve.2 ∧ A ⊆ H.inc ve.2 \ {ve.1} then
            (p : ℝ) * w ve.2 * (p : ℝ) ^ #((H.inc ve.2 \ {ve.1}) \ A)
          else 0 := by
    change ∑ ve ∈ H.flags, _ = _
    rw [H.flags_def]
    convert (Finset.sum_filter (p := fun ve : V × E ↦ ve.1 ∈ H.inc ve.2) (s := H.verts ×ˢ H.edges)
      (f := fun ve ↦ if A ⊆ (derivHypergraph H).inc ve then
        derivWeights w p ve * (p : ℝ) ^ #((derivHypergraph H).inc ve \ A) else 0)).trans
      (Finset.sum_congr rfl fun ve hve ↦ ?_)
    rcases Finset.mem_product.mp hve with ⟨_, _⟩
    by_cases hinc : ve.1 ∈ H.inc ve.2
    · have hinc_eq : (derivHypergraph H).inc ve = H.inc ve.2 \ {ve.1} := by
        dsimp [derivHypergraph]; exact ite_eq_left hinc
      rw [ite_eq_left hinc, hinc_eq]
      by_cases hsub : A ⊆ H.inc ve.2 \ {ve.1}
      · rw [ite_eq_left hsub, ite_eq_left ⟨hinc, hsub⟩]; rfl
      · rw [ite_eq_right hsub, ite_eq_right (fun h ↦ hsub h.2)]
    · rw [ite_eq_right hinc, ite_eq_right (fun h ↦ hinc h.1)]
  rw [hlhs, Finset.sum_product_right]
  refine Finset.sum_le_sum fun e he ↦ ?_
  by_cases hAe : A ⊆ H.inc e
  · rw [ite_eq_left hAe]
    have hinner : ∀ v ∈ H.verts,
        (if v ∈ H.inc e ∧ A ⊆ H.inc e \ {v} then
          (p : ℝ) * w e * (p : ℝ) ^ #((H.inc e \ {v}) \ A)
        else 0) =
          if v ∈ H.inc e \ A then w e * (p : ℝ) ^ #(H.inc e \ A) else 0 := fun v _ ↦ by
      by_cases hv : v ∈ H.inc e \ A
      · rcases Finset.mem_sdiff.mp hv with ⟨hve, hvA⟩
        have hsub : A ⊆ H.inc e \ {v} :=
          Finset.subset_sdiff.mpr ⟨hAe, Finset.disjoint_singleton_right.mpr hvA⟩
        have hsdiff : (H.inc e \ {v}) \ A = (H.inc e \ A).erase v := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]; tauto
        have hcard : 1 ≤ #(H.inc e \ A) := Finset.card_pos.mpr ⟨v, hv⟩
        rw [ite_eq_left ⟨hve, hsub⟩, ite_eq_left hv, hsdiff, Finset.card_erase_of_mem hv]
        calc (p : ℝ) * w e * (p : ℝ) ^ (#(H.inc e \ A) - 1)
            = w e * ((p : ℝ) ^ (#(H.inc e \ A) - 1) * (p : ℝ)) := by ring
          _ = w e * (p : ℝ) ^ (#(H.inc e \ A) - 1 + 1) := by rw [← pow_succ]
          _ = w e * (p : ℝ) ^ #(H.inc e \ A) := by rw [Nat.sub_add_cancel hcard]
      · have hnot : ¬ (v ∈ H.inc e ∧ A ⊆ H.inc e \ {v}) := by
          rintro ⟨hve, hsub⟩
          have hvA : v ∉ A := fun h ↦
            (Finset.mem_sdiff.mp (hsub h)).2 (Finset.mem_singleton_self v)
          exact hv (Finset.mem_sdiff.mpr ⟨hve, hvA⟩)
        rw [ite_eq_right hnot, ite_eq_right hv]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans (H.inc_subset_verts he)),
      Finset.sum_const, nsmul_eq_mul]
    have hle : #(H.inc e \ A) ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans (hk e he)
    have hnn : 0 ≤ w e * (p : ℝ) ^ #(H.inc e \ A) :=
      mul_nonneg (hw e he) (pow_nonneg (unitInterval.nonneg p) _)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hnn
  · have hzero : ∀ v ∈ H.verts,
        (if v ∈ H.inc e ∧ A ⊆ H.inc e \ {v} then
          (p : ℝ) * w e * (p : ℝ) ^ #((H.inc e \ {v}) \ A)
        else 0) = 0 := fun v _ ↦
      ite_eq_right fun ⟨_, hsub⟩ ↦ hAe (hsub.trans Finset.sdiff_subset)
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, ite_eq_right hAe]

/-- `maxPolyExp` bound for `derivHypergraph H` when hyperedges have size at most `k`. -/
lemma maxPolyExp_derivHypergraph_le {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} {k : ℕ}
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hk : ∀ e ∈ H.edges, #(H.inc e) ≤ k) (p : unitInterval) :
    maxPolyExp (derivHypergraph H) (derivWeights w p) p ≤ (k : ℝ) * maxPolyExp H w p := by
  rw [maxPolyExp_def]
  change (Finset.range (#H.verts + 1)).sup' _ _ ≤ _
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [maxPartialExp_def]
  split_ifs with hne
  · refine Finset.sup'_le _ _ fun A _ ↦ ?_
    exact (hypergraphPolyPartialExp_derivHypergraph_le hw hk p A).trans
      (mul_le_mul_of_nonneg_left (hypergraphPolyPartialExp_le_maxPolyExp p A hw)
        (Nat.cast_nonneg k))
  · exact mul_nonneg (Nat.cast_nonneg k) (maxPolyExp_nonneg p hw)

/-- `maxDerivExp` bound for `derivHypergraph H` when hyperedges have size at most `k`. -/
lemma maxDerivExp_derivHypergraph_le {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} {k : ℕ}
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hk : ∀ e ∈ H.edges, #(H.inc e) ≤ k) (p : unitInterval) :
    maxDerivExp (derivHypergraph H) (derivWeights w p) p ≤ (k : ℝ) * maxDerivExp H w p := by
  rw [maxDerivExp_def]
  change (if h : 1 ≤ #H.verts then _ else 0) ≤ _
  split_ifs with h1
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [maxPartialExp_def]
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun A hA ↦ ?_
      have hA_card : #A = i := (Finset.mem_powersetCard.mp hA).2
      have hAne : A.Nonempty := Finset.card_pos.mp (hA_card ▸ hi1)
      exact (hypergraphPolyPartialExp_derivHypergraph_le hw hk p A).trans
        (mul_le_mul_of_nonneg_left (hypergraphPolyPartialExp_le_maxDerivExp p hAne hw)
          (Nat.cast_nonneg k))
    · exact mul_nonneg (Nat.cast_nonneg k) (maxDerivExp_nonneg p hw)
  · exact mul_nonneg (Nat.cast_nonneg k) (maxDerivExp_nonneg p hw)

/-- Maximum single-vertex partial derivative `max_{v ∈ V(H)} f_{v}(x)`. -/
def maxSinglePartial {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (x : V → ℝ) : ℝ :=
  if h : H.verts.Nonempty then
    H.verts.sup' h (fun v ↦ hypergraphPolyPartial H w {v} x)
  else 0

/-- Definitional unfolding of `maxSinglePartial`. -/
lemma maxSinglePartial_def {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (x : V → ℝ) :
    maxSinglePartial H w x =
      if h : H.verts.Nonempty then
        H.verts.sup' h (fun v ↦ hypergraphPolyPartial H w {v} x)
      else 0 := rfl

/-- Nonnegativity of `maxSinglePartial` for nonnegative weights and variables. -/
lemma maxSinglePartial_nonneg {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} {x : V → ℝ}
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hx : ∀ v, 0 ≤ x v) :
    0 ≤ maxSinglePartial H w x := by
  rw [maxSinglePartial]
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    exact (hypergraphPolyPartial_nonneg {v} hw hx).trans
      (Finset.le_sup' (fun u ↦ hypergraphPolyPartial H w {u} x) hv)
  · exact le_rfl

private lemma hypergraphPolyPartial_singleton_le_maxSinglePartial {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (x : V → ℝ) {v : V} (hv : v ∈ H.verts) :
    hypergraphPolyPartial H w {v} x ≤ maxSinglePartial H w x := by
  have hne : H.verts.Nonempty := ⟨v, hv⟩
  rw [maxSinglePartial, dite_eq_left hne]
  exact Finset.le_sup' (fun u ↦ hypergraphPolyPartial H w {u} x) hv

/-- Pointwise Efron--Stein `V_+` bound for `f(X)` on `{0, 1}^V`. -/
lemma efronSteinVPlus_hypergraphPoly_le {V E : Type*} [Fintype V] [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} {k : ℕ}
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hk : ∀ e ∈ H.edges, #(H.inc e) ≤ k)
    (p : unitInterval) {x : V → ℕ} (hx : ∀ v : V, x v = 0 ∨ x v = 1) :
    efronSteinVPlus (fun _ : V ↦ Ber((1 : ℕ), 0, p))
        (fun z ↦ hypergraphPoly H w (fun v ↦ (z v : ℝ))) x ≤
      ((k : ℝ) * hypergraphPoly H w (fun v ↦ (x v : ℝ))) *
        maxSinglePartial H w (fun v ↦ (x v : ℝ)) := by
  rw [efronSteinVPlus_apply]
  let xr : V → ℝ := fun v ↦ (x v : ℝ)
  have hxr0 : ∀ v, 0 ≤ xr v := fun v ↦ Nat.cast_nonneg _
  have hterm : ∀ v : V,
      ∫ y : ℕ, (max (hypergraphPoly H w xr -
          hypergraphPoly H w (fun u ↦ (Function.update x v y u : ℝ))) 0) ^ 2
        ∂Ber((1 : ℕ), 0, p) ≤
        if v ∈ H.verts then
          xr v * hypergraphPolyPartial H w {v} xr * maxSinglePartial H w xr
        else 0 := fun v ↦ by
    have hdiff : ∀ y : ℕ,
        hypergraphPoly H w xr - hypergraphPoly H w (fun u ↦ (Function.update x v y u : ℝ)) =
          (xr v - (y : ℝ)) * hypergraphPolyPartial H w {v} xr := fun y ↦ by
      have hupd : (fun u ↦ (Function.update x v y u : ℝ)) = Function.update xr v (y : ℝ) := by
        ext u; by_cases huv : u = v <;> simp [xr, huv]
      rw [hupd, hypergraphPoly_sub_update]
    simp_rw [hdiff]
    rw [integral_bernoulliMeasure]
    by_cases hv : v ∈ H.verts
    · rw [ite_eq_left hv]
      have hfv : 0 ≤ hypergraphPolyPartial H w {v} xr := hypergraphPolyPartial_nonneg {v} hw hxr0
      have hfv_le := hypergraphPolyPartial_singleton_le_maxSinglePartial H w xr hv
      rcases hx v with h0 | h1
      · have hxr_v : xr v = 0 := by simp [xr, h0]
        rw [hxr_v]
        have hmax1 : max ((0 - (1 : ℝ)) * hypergraphPolyPartial H w {v} xr) 0 = 0 :=
          max_eq_right (by linarith)
        simp only [Nat.cast_one, Nat.cast_zero, sub_self, zero_mul, max_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul, mul_zero,
          add_zero, hmax1]
        norm_num
      · have hxr_v : xr v = 1 := by simp [xr, h1]
        rw [hxr_v]
        have hmax0 : max ((1 - (0 : ℝ)) * hypergraphPolyPartial H w {v} xr) 0 =
            hypergraphPolyPartial H w {v} xr := by
          rw [sub_zero, one_mul]; exact max_eq_left hfv
        simp only [Nat.cast_one, sub_self, zero_mul, max_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, smul_eq_mul, mul_zero, zero_add, Nat.cast_zero, hmax0,
          one_mul]
        calc (1 - (p : ℝ)) * (hypergraphPolyPartial H w {v} xr) ^ 2
            ≤ 1 * (hypergraphPolyPartial H w {v} xr) ^ 2 :=
              mul_le_mul_of_nonneg_right (sub_le_self 1 (unitInterval.nonneg p)) (sq_nonneg _)
          _ = hypergraphPolyPartial H w {v} xr * hypergraphPolyPartial H w {v} xr := by ring
          _ ≤ hypergraphPolyPartial H w {v} xr * maxSinglePartial H w xr :=
              mul_le_mul_of_nonneg_left hfv_le hfv
    · rw [ite_eq_right hv]
      have hv0 : hypergraphPolyPartial H w {v} xr = 0 :=
        hypergraphPolyPartial_eq_zero_of_not_subset H w
          (by simpa [Finset.singleton_subset_iff] using hv) xr
      simp [hv0]
  calc ∑ v : V, ∫ y : ℕ,
        (max (hypergraphPoly H w xr -
          hypergraphPoly H w (fun u ↦ (Function.update x v y u : ℝ))) 0) ^ 2
        ∂Ber((1 : ℕ), 0, p)
      ≤ ∑ v : V, if v ∈ H.verts then
          xr v * hypergraphPolyPartial H w {v} xr * maxSinglePartial H w xr else 0 :=
        Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (∑ v ∈ H.verts, xr v * hypergraphPolyPartial H w {v} xr) * maxSinglePartial H w xr := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
    _ = (∑ e ∈ H.edges, (#(H.inc e) : ℝ) * (w e * ∏ u ∈ H.inc e, xr u)) *
          maxSinglePartial H w xr := by
        rw [sum_mul_hypergraphPolyPartial_singleton]
    _ ≤ ((k : ℝ) * hypergraphPoly H w xr) * maxSinglePartial H w xr := by
        refine mul_le_mul_of_nonneg_right ?_ (maxSinglePartial_nonneg hw hxr0)
        rw [hypergraphPoly_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hnn : 0 ≤ w e * ∏ u ∈ H.inc e, xr u :=
          mul_nonneg (hw e he) (Finset.prod_nonneg fun u _ ↦ hxr0 u)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk e he)) hnn

/-- Pointwise Efron--Stein `V_+` bound for `-f(X)` on `{0, 1}^V`. -/
lemma efronSteinVPlus_neg_hypergraphPoly_le {V E : Type*} [Fintype V] [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} (hw : ∀ e ∈ H.edges, 0 ≤ w e)
    (p : unitInterval) {x : V → ℕ} (hx : ∀ v : V, x v = 0 ∨ x v = 1) :
    efronSteinVPlus (fun _ : V ↦ Ber((1 : ℕ), 0, p))
        (fun z ↦ -hypergraphPoly H w (fun v ↦ (z v : ℝ))) x ≤
      hypergraphPoly (derivHypergraph H) (derivWeights w p) (fun v ↦ (x v : ℝ)) *
        maxSinglePartial H w (fun v ↦ (x v : ℝ)) := by
  rw [efronSteinVPlus_apply]
  let xr : V → ℝ := fun v ↦ (x v : ℝ)
  have hxr0 : ∀ v, 0 ≤ xr v := fun v ↦ Nat.cast_nonneg _
  have hterm : ∀ v : V,
      ∫ y : ℕ, (max (-hypergraphPoly H w xr -
          (-hypergraphPoly H w (fun u ↦ (Function.update x v y u : ℝ)))) 0) ^ 2
        ∂Ber((1 : ℕ), 0, p) ≤
        if v ∈ H.verts then
          (p : ℝ) * hypergraphPolyPartial H w {v} xr * maxSinglePartial H w xr
        else 0 := fun v ↦ by
    have hdiff : ∀ y : ℕ,
        -hypergraphPoly H w xr - (-hypergraphPoly H w (fun u ↦ (Function.update x v y u : ℝ))) =
          ((y : ℝ) - xr v) * hypergraphPolyPartial H w {v} xr := fun y ↦ by
      have hupd : (fun u ↦ (Function.update x v y u : ℝ)) = Function.update xr v (y : ℝ) := by
        ext u; by_cases huv : u = v <;> simp [xr, huv]
      have hsub := hypergraphPoly_sub_update H w xr v (y : ℝ)
      linarith [show hypergraphPoly H w (fun u ↦ (Function.update x v y u : ℝ)) =
        hypergraphPoly H w (Function.update xr v (y : ℝ)) from congrArg _ hupd]
    simp_rw [hdiff]
    rw [integral_bernoulliMeasure]
    by_cases hv : v ∈ H.verts
    · rw [ite_eq_left hv]
      have hfv : 0 ≤ hypergraphPolyPartial H w {v} xr := hypergraphPolyPartial_nonneg {v} hw hxr0
      have hfv_le := hypergraphPolyPartial_singleton_le_maxSinglePartial H w xr hv
      rcases hx v with h0 | h1
      · have hxr_v : xr v = 0 := by simp [xr, h0]
        rw [hxr_v]
        have hmax1 : max (((1 : ℝ) - 0) * hypergraphPolyPartial H w {v} xr) 0 =
            hypergraphPolyPartial H w {v} xr := by
          rw [sub_zero, one_mul]; exact max_eq_left hfv
        simp only [Nat.cast_one, Nat.cast_zero, sub_self, zero_mul, max_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul, mul_zero, add_zero,
          hmax1]
        calc (p : ℝ) * (hypergraphPolyPartial H w {v} xr) ^ 2
            = (p : ℝ) * hypergraphPolyPartial H w {v} xr *
                hypergraphPolyPartial H w {v} xr := by ring
          _ ≤ (p : ℝ) * hypergraphPolyPartial H w {v} xr * maxSinglePartial H w xr :=
              mul_le_mul_of_nonneg_left hfv_le (mul_nonneg (unitInterval.nonneg p) hfv)
      · have hxr_v : xr v = 1 := by simp [xr, h1]
        rw [hxr_v]
        have hmax0 : max (((0 : ℝ) - 1) * hypergraphPolyPartial H w {v} xr) 0 = 0 :=
          max_eq_right (by linarith)
        simp only [Nat.cast_one, sub_self, zero_mul, max_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, smul_eq_mul, mul_zero, zero_add, Nat.cast_zero, hmax0]
        exact mul_nonneg (mul_nonneg (unitInterval.nonneg p) hfv) (maxSinglePartial_nonneg hw hxr0)
    · rw [ite_eq_right hv]
      have hv0 : hypergraphPolyPartial H w {v} xr = 0 :=
        hypergraphPolyPartial_eq_zero_of_not_subset H w
          (by simpa [Finset.singleton_subset_iff] using hv) xr
      simp [hv0]
  calc ∑ v : V, ∫ y : ℕ,
        (max (-hypergraphPoly H w xr -
          (-hypergraphPoly H w (fun u ↦ (Function.update x v y u : ℝ)))) 0) ^ 2
        ∂Ber((1 : ℕ), 0, p)
      ≤ ∑ v : V, if v ∈ H.verts then
          (p : ℝ) * hypergraphPolyPartial H w {v} xr * maxSinglePartial H w xr else 0 :=
        Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (∑ v ∈ H.verts, (p : ℝ) * hypergraphPolyPartial H w {v} xr) *
          maxSinglePartial H w xr := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
    _ = hypergraphPoly (derivHypergraph H) (derivWeights w p) xr * maxSinglePartial H w xr := by
        rw [hypergraphPoly_derivHypergraph]

end IdentitiesAndExpectations


end ProbabilityTheory
