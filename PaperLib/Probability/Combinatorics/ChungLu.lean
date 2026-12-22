module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Chung--Lu Inhomogeneous Random Graph Model

This module constructs the canonical Chung--Lu inhomogeneous random graph model $G(\mathbf{w})$ on
`SimpleGraph (Fin n)` with independent edges, proves exact edge marginals, mutual independence of
edges, exact subset-degree and total-degree expectations, additive Chernoff concentration bounds for
subset degrees, an exponential edge-avoidance bound for vertex subsets, and Chung--Lu (2006)
Lemma 5.7 on simultaneous degree concentration across all vertices:

- **Admissibility & edge probabilities**:
  - `ProbabilityTheory.IsChungLuAdmissible`: admissibility predicate
    `(∀ i, 0 ≤ w i) ∧ ∀ i j, w i * w j ≤ ∑ k, w k`, with upper bound `w i ≤ n`;
  - `ProbabilityTheory.chungLuEdgeProb`: pairwise edge probability `w i * w j / ∑ k, w k`
    (zero when `∑ k, w k = 0`), with symmetry, nonnegativity, `[0, 1]` bounds, and exact row-sum
    identity `∑ j, chungLuEdgeProb w i j = w i`;
  - `ProbabilityTheory.chungLuClampedProb`: unit-interval clamped edge probability
    `max 0 (min 1 (chungLuEdgeProb w i j))`, coinciding with `chungLuEdgeProb` under admissibility.
- **Canonical product construction & `chungLuMeasure`**:
  - `ProbabilityTheory.EdgeIdx`: upper-triangular unordered vertex pairs
    `{p : Fin n × Fin n // p.1 < p.2}`, together with canonical normalization
    `ProbabilityTheory.edgeIdxOfNe` and graph decoder `ProbabilityTheory.edgeConfigToGraph`;
  - `ProbabilityTheory.chungLuMeasure`: pushforward of the independent Bernoulli product law
    `Measure.pi fun e : EdgeIdx n ↦ Ber((1 : ℕ), 0, chungLuClampedProb w e.1.1 e.1.2)` to
    `SimpleGraph (Fin n)`, with `IsProbabilityMeasure`, exact edge probabilities
    `(chungLuMeasure w).real {G | G.Adj i j} = chungLuEdgeProb w i j` for `i ≠ j` under
    admissibility, and mutual independence (`iIndepFun`) of all edge indicators and all edges
    incident to a fixed vertex `i`.
- **Subset degrees, expectations, Chernoff tails, and edge avoidance**:
  - `ProbabilityTheory.subsetDegree`: number of neighbors of `i` in a finset `S : Finset (Fin n)`,
    with `subsetDegree G i Finset.univ = G.degree i`;
  - exact expectations `∫ G, (subsetDegree G i S : ℝ) ∂(chungLuMeasure w) = ∑ j ∈ S.erase i,
    chungLuEdgeProb w i j` and `∫ G, ((G.neighborSet i).ncard : ℝ) ∂(chungLuMeasure w) = w i -
    chungLuEdgeProb w i i`;
  - additive upper-tail (`exp (- t ^ 2 / (2 * (μ + t / 3)))` for `0 ≤ t`, `0 < μ + t`, plus exact
    vanishing when `μ = 0 < t`) and lower-tail (`exp (- t ^ 2 / (2 * μ))` for `0 ≤ t`, `0 < μ`)
    Chernoff bounds derived from `PaperLib.Probability.Concentration.MultiplicativeChernoff`;
  - exact product formula and unconditional exponential upper bound for avoiding all edges inside a
    vertex finset `H : Finset (Fin n)`.
- **Simultaneous degree concentration & non-vacuity witnesses**:
  - `ProbabilityTheory.chungLu_degree_concentration_lemma57`: for every `1 ≤ n` and admissible
    `w : Fin n → ℝ`, simultaneous degree deviation
    `|G.degree i - w i| ≤ 2 * (√(w i * log n) + log n)` holds for all `i : Fin n` with
    probability at least `1 - (n : ℝ) ^ (-(1 / 5 : ℝ))`;
  - `ProbabilityTheory.exists_nontrivial_chungLuMeasure_witness` (`Fin 4`, `w = 1`) and
    `ProbabilityTheory.not_isChungLuAdmissible_finTwo_const_three` (`Fin 2`, `w = 3`).

## Main declarations

- `ProbabilityTheory.IsChungLuAdmissible`, `ProbabilityTheory.isChungLuAdmissible_def`,
  `ProbabilityTheory.isChungLuAdmissible_iff`, `ProbabilityTheory.IsChungLuAdmissible.le_card`.
- `ProbabilityTheory.chungLuEdgeProb`, `ProbabilityTheory.chungLuEdgeProb_def`,
  `ProbabilityTheory.chungLuEdgeProb_comm`, `ProbabilityTheory.chungLuEdgeProb_nonneg`,
  `ProbabilityTheory.chungLuEdgeProb_le_one`, `ProbabilityTheory.sum_chungLuEdgeProb`,
  `ProbabilityTheory.chungLuClampedProb`.
- `ProbabilityTheory.EdgeIdx`, `ProbabilityTheory.edgeIdxOfNe`,
  `ProbabilityTheory.edgeConfigToGraph`, `ProbabilityTheory.chungLuEdgeConfigMeasure`,
  `ProbabilityTheory.chungLuMeasure`, `ProbabilityTheory.chungLuMeasure_def`,
  `ProbabilityTheory.chungLuMeasure_real_adj`,
  `ProbabilityTheory.iIndepFun_edgeIndicator_chungLuMeasure`,
  `ProbabilityTheory.iIndepFun_incidentEdgeIndicator_chungLuMeasure`.
- `ProbabilityTheory.subsetDegree`, `ProbabilityTheory.subsetDegree_def`,
  `ProbabilityTheory.subsetDegree_univ`, `ProbabilityTheory.integral_subsetDegree_chungLuMeasure`,
  `ProbabilityTheory.integral_degree_chungLuMeasure`,
  `ProbabilityTheory.chungLuMeasure_real_subsetDegree_ge_eq_zero_of_sum_eq_zero`,
  `ProbabilityTheory.chungLuMeasure_real_subsetDegree_ge_le_exp`,
  `ProbabilityTheory.chungLuMeasure_real_subsetDegree_le_le_exp`,
  `ProbabilityTheory.chungLuMeasure_real_no_edges_eq_prod`,
  `ProbabilityTheory.chungLuMeasure_real_no_edges_in_finset_eq_prod`,
  `ProbabilityTheory.chungLuMeasure_real_no_edges_in_finset_le_exp`.
- `ProbabilityTheory.chungLu_degree_concentration_lemma57`.
- `ProbabilityTheory.exists_nontrivial_chungLuMeasure_witness`,
  `ProbabilityTheory.not_isChungLuAdmissible_finTwo_const_three`.

## References

* Zheng Bian, Jeroen S. W. Lamb, Tiago Pereira, *Mean-field and fluctuations for hub dynamics in
  heterogeneous random networks*, arXiv:2408.11178 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Real Set SimpleGraph
open scoped ProbabilityTheory unitInterval ENNReal Finset

namespace ProbabilityTheory

/-! ### 1. Admissibility and edge probabilities -/

section AdmissibilityAndEdgeProb

/-- Admissibility condition for a Chung--Lu expected-degree weight sequence `w : Fin n → ℝ`:
all weights are nonnegative and `w i * w j ≤ ∑ k, w k` for all `i, j : Fin n`, ensuring that
all pairwise ratios `w i * w j / ∑ k, w k` lie in `[0, 1]`. -/
def IsChungLuAdmissible {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i j, w i * w j ≤ ∑ k, w k

/-- Definitional unfolding of `ProbabilityTheory.IsChungLuAdmissible`. -/
theorem isChungLuAdmissible_def {n : ℕ} (w : Fin n → ℝ) :
    IsChungLuAdmissible w ↔ (∀ i, 0 ≤ w i) ∧ ∀ i j, w i * w j ≤ ∑ k, w k :=
  Iff.rfl

@[simp, grind =]
theorem isChungLuAdmissible_iff {n : ℕ} {w : Fin n → ℝ} :
    IsChungLuAdmissible w ↔ (∀ i, 0 ≤ w i) ∧ ∀ i j, w i * w j ≤ ∑ k, w k :=
  Iff.rfl

/-- Every weight in an admissible Chung--Lu sequence is nonnegative. -/
theorem IsChungLuAdmissible.nonneg {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w)
    (i : Fin n) : 0 ≤ w i :=
  hw.1 i

/-- Every pairwise product in an admissible Chung--Lu sequence is bounded by the total weight. -/
theorem IsChungLuAdmissible.mul_le_sum {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w)
    (i j : Fin n) : w i * w j ≤ ∑ k, w k :=
  hw.2 i j

/-- The total weight of an admissible Chung--Lu sequence is nonnegative. -/
theorem IsChungLuAdmissible.sum_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w) :
    0 ≤ ∑ k, w k :=
  Finset.sum_nonneg fun k _ ↦ hw.1 k

/-- If the total weight of an admissible Chung--Lu sequence is zero, every individual weight
vanishes. -/
theorem IsChungLuAdmissible.eq_zero_of_sum_eq_zero {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (hsum : ∑ k, w k = 0) (i : Fin n) : w i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw.1 k).mp hsum i (Finset.mem_univ i)

/-- Every weight in an admissible Chung--Lu sequence on `Fin n` is at most `n`. -/
theorem IsChungLuAdmissible.le_card {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w)
    (i : Fin n) : w i ≤ n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ w hne
  have him : w i ≤ w m := hm i (Finset.mem_univ i)
  have hsum_le : ∑ k : Fin n, w k ≤ (n : ℝ) * w m := by
    calc
      ∑ k : Fin n, w k ≤ ∑ _k : Fin n, w m := Finset.sum_le_sum fun k _ ↦ hm k (Finset.mem_univ k)
      _ = (n : ℝ) * w m := by simp [nsmul_eq_mul]
  have hsq : w m * w m ≤ (n : ℝ) * w m := (hw.2 m m).trans hsum_le
  rcases (hw.1 m).eq_or_lt with hm0 | hm_pos
  · linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hm_le : w m ≤ n := by nlinarith
    exact him.trans hm_le

/-- The Chung--Lu pairwise edge probability `w i * w j / ∑ k, w k`, taking the convention `0`
when the total weight `∑ k, w k` vanishes. -/
noncomputable def chungLuEdgeProb {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if ∑ k, w k = 0 then 0 else w i * w j / ∑ k, w k

/-- Definitional unfolding of `ProbabilityTheory.chungLuEdgeProb`. -/
theorem chungLuEdgeProb_def {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    chungLuEdgeProb w i j = if ∑ k, w k = 0 then 0 else w i * w j / ∑ k, w k :=
  rfl

@[simp, grind =]
theorem chungLuEdgeProb_zero {n : ℕ} (i j : Fin n) :
    chungLuEdgeProb (fun _ : Fin n ↦ (0 : ℝ)) i j = 0 := by
  simp [chungLuEdgeProb_def]

/-- When the total weight vanishes, every Chung--Lu edge probability equals `0`. -/
theorem chungLuEdgeProb_eq_zero_of_sum_eq_zero {n : ℕ} {w : Fin n → ℝ}
    (hsum : ∑ k, w k = 0) (i j : Fin n) : chungLuEdgeProb w i j = 0 := by
  simp [chungLuEdgeProb_def, hsum]

/-- When the total weight is nonzero, `chungLuEdgeProb w i j = w i * w j / ∑ k, w k`. -/
theorem chungLuEdgeProb_eq_div_of_sum_ne_zero {n : ℕ} {w : Fin n → ℝ}
    (hsum : ∑ k, w k ≠ 0) (i j : Fin n) :
    chungLuEdgeProb w i j = w i * w j / ∑ k, w k := by
  simp [chungLuEdgeProb_def, hsum]

/-- Symmetry of Chung--Lu edge probabilities in the two vertex indices. -/
@[grind =]
theorem chungLuEdgeProb_comm {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    chungLuEdgeProb w i j = chungLuEdgeProb w j i := by
  simp only [chungLuEdgeProb_def, mul_comm (w i) (w j)]

/-- Chung--Lu edge probabilities are nonnegative for any nonnegative weight vector. -/
theorem chungLuEdgeProb_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (i j : Fin n) :
    0 ≤ chungLuEdgeProb w i j := by
  rw [chungLuEdgeProb_def]
  split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (hw i) (hw j)) (Finset.sum_nonneg fun k _ ↦ hw k)

/-- Under admissibility, every Chung--Lu edge probability is at most `1`. -/
theorem chungLuEdgeProb_le_one {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w)
    (i j : Fin n) : chungLuEdgeProb w i j ≤ 1 := by
  rw [chungLuEdgeProb_def]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : 0 < ∑ k, w k := lt_of_le_of_ne hw.sum_nonneg (Ne.symm h0)
    exact (div_le_one hpos).mpr (hw.2 i j)

/-- Under admissibility, every Chung--Lu edge probability belongs to `[0, 1]`. -/
theorem chungLuEdgeProb_mem_Icc {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w)
    (i j : Fin n) : chungLuEdgeProb w i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨chungLuEdgeProb_nonneg hw.1 i j, chungLuEdgeProb_le_one hw i j⟩

/-- Under admissibility, the Chung--Lu edge probabilities incident to vertex `i` (including the
diagonal term `j = i`) sum exactly to `w i`. -/
theorem sum_chungLuEdgeProb {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w) (i : Fin n) :
    ∑ j : Fin n, chungLuEdgeProb w i j = w i := by
  by_cases hsum : ∑ k, w k = 0
  · simp [chungLuEdgeProb_eq_zero_of_sum_eq_zero hsum, hw.eq_zero_of_sum_eq_zero hsum i]
  · simp_rw [chungLuEdgeProb_eq_div_of_sum_ne_zero hsum]
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hsum]

/-- Under admissibility, the off-diagonal Chung--Lu edge probabilities incident to vertex `i` sum
to `w i - chungLuEdgeProb w i i`. -/
theorem sum_erase_chungLuEdgeProb {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w)
    (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, chungLuEdgeProb w i j = w i - chungLuEdgeProb w i i := by
  have h := Finset.add_sum_erase Finset.univ (fun j ↦ chungLuEdgeProb w i j) (Finset.mem_univ i)
  rw [sum_chungLuEdgeProb hw i] at h
  linarith

/-- Unit-interval clamped Chung--Lu edge probability `max 0 (min 1 (chungLuEdgeProb w i j))`,
defined unconditionally for every weight vector `w : Fin n → ℝ`. -/
noncomputable def chungLuClampedProb {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : unitInterval :=
  ⟨max 0 (min 1 (chungLuEdgeProb w i j)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- Definitional unfolding of `ProbabilityTheory.chungLuClampedProb`. -/
theorem chungLuClampedProb_def {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    chungLuClampedProb w i j =
      ⟨max 0 (min 1 (chungLuEdgeProb w i j)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_chungLuClampedProb {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    (chungLuClampedProb w i j : ℝ) = max 0 (min 1 (chungLuEdgeProb w i j)) :=
  rfl

/-- Symmetry of the clamped Chung--Lu edge probability. -/
theorem chungLuClampedProb_comm {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    chungLuClampedProb w i j = chungLuClampedProb w j i :=
  Subtype.ext (by simp [chungLuEdgeProb_comm])

/-- Under admissibility, the clamped Chung--Lu edge probability coincides with
`chungLuEdgeProb w i j`. -/
theorem coe_chungLuClampedProb_eq_of_admissible {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (i j : Fin n) :
    (chungLuClampedProb w i j : ℝ) = chungLuEdgeProb w i j := by
  rw [coe_chungLuClampedProb, min_eq_right (chungLuEdgeProb_le_one hw i j),
    max_eq_right (chungLuEdgeProb_nonneg hw.1 i j)]

end AdmissibilityAndEdgeProb

/-! ### 2. Canonical upper-triangular edge index and Chung--Lu probability measure -/

section ChungLuMeasure

/-- Canonical index type of unordered pairs of distinct vertices on `Fin n`, represented as
strictly ordered pairs `(i, j)` with `i < j`. -/
abbrev EdgeIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- Canonical orientation of two distinct vertices `i ≠ j` in `Fin n` into `EdgeIdx n`. -/
def edgeIdxOfNe {n : ℕ} {i j : Fin n} (hij : i ≠ j) : EdgeIdx n :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

/-- Definitional unfolding of `ProbabilityTheory.edgeIdxOfNe`. -/
theorem edgeIdxOfNe_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    edgeIdxOfNe hij =
      if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩ :=
  rfl

@[simp, grind =]
theorem edgeIdxOfNe_of_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    edgeIdxOfNe h.ne = ⟨(i, j), h⟩ := by
  simp [edgeIdxOfNe_def, h]

@[simp, grind =]
theorem edgeIdxOfNe_of_gt {n : ℕ} {i j : Fin n} (h : j < i) :
    edgeIdxOfNe h.ne' = ⟨(j, i), h⟩ := by
  simp [edgeIdxOfNe_def, not_lt.mpr h.le]

/-- Symmetry of `edgeIdxOfNe` under swapping its endpoints. -/
theorem edgeIdxOfNe_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    edgeIdxOfNe hij = edgeIdxOfNe hij.symm := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [edgeIdxOfNe_of_lt h, edgeIdxOfNe_of_gt h]
  · rw [edgeIdxOfNe_of_gt h, edgeIdxOfNe_of_lt h]

/-- For a fixed vertex `i : Fin n`, the map `j ↦ edgeIdxOfNe (i ≠ j)` is injective on
`{j : Fin n // j ≠ i}`. -/
theorem edgeIdxOfNe_injective_right {n : ℕ} (i : Fin n) :
    Function.Injective (fun j : {j : Fin n // j ≠ i} ↦ edgeIdxOfNe j.property.symm) := by
  rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
  dsimp only at heq
  apply Subtype.ext
  rcases lt_or_gt_of_ne hj₁.symm with h₁ | h₁ <;> rcases lt_or_gt_of_ne hj₂.symm with h₂ | h₂
  · rw [edgeIdxOfNe_of_lt h₁, edgeIdxOfNe_of_lt h₂] at heq
    exact congrArg (fun e : EdgeIdx n ↦ e.val.2) heq
  · rw [edgeIdxOfNe_of_lt h₁, edgeIdxOfNe_of_gt h₂] at heq
    have hcontra : i = j₂ := congrArg (fun e : EdgeIdx n ↦ e.val.1) heq
    exact (hj₂ hcontra.symm).elim
  · rw [edgeIdxOfNe_of_gt h₁, edgeIdxOfNe_of_lt h₂] at heq
    have hcontra : j₁ = i := congrArg (fun e : EdgeIdx n ↦ e.val.1) heq
    exact (hj₁ hcontra).elim
  · rw [edgeIdxOfNe_of_gt h₁, edgeIdxOfNe_of_gt h₂] at heq
    exact congrArg (fun e : EdgeIdx n ↦ e.val.1) heq

/-- The clamped Chung--Lu probability evaluated at `edgeIdxOfNe hij` equals
`chungLuClampedProb w i j`. -/
theorem chungLuClampedProb_edgeIdxOfNe {n : ℕ} (w : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    chungLuClampedProb w (edgeIdxOfNe hij).val.1 (edgeIdxOfNe hij).val.2 =
      chungLuClampedProb w i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp [edgeIdxOfNe_of_lt h]
  · simp [edgeIdxOfNe_of_gt h, chungLuClampedProb_comm]

/-- Decode an upper-triangular edge configuration `x : EdgeIdx n → ℕ` into a `SimpleGraph (Fin n)`
whose edges are those pairs `e : EdgeIdx n` with `x e = 1`. -/
def edgeConfigToGraph {n : ℕ} (x : EdgeIdx n → ℕ) : SimpleGraph (Fin n) where
  Adj i j := (∃ h : i < j, x ⟨(i, j), h⟩ = 1) ∨ (∃ h : j < i, x ⟨(j, i), h⟩ = 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl i h⟩

/-- Definitional unfolding of `ProbabilityTheory.edgeConfigToGraph`. -/
theorem edgeConfigToGraph_def {n : ℕ} (x : EdgeIdx n → ℕ) :
    edgeConfigToGraph x =
      { Adj := fun i j ↦ (∃ h : i < j, x ⟨(i, j), h⟩ = 1) ∨ (∃ h : j < i, x ⟨(j, i), h⟩ = 1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun i h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl i h⟩ } :=
  rfl

/-- Adjacency characterization for `ProbabilityTheory.edgeConfigToGraph`. -/
theorem edgeConfigToGraph_adj {n : ℕ} (x : EdgeIdx n → ℕ) (i j : Fin n) :
    (edgeConfigToGraph x).Adj i j ↔
      (∃ h : i < j, x ⟨(i, j), h⟩ = 1) ∨ (∃ h : j < i, x ⟨(j, i), h⟩ = 1) :=
  Iff.rfl

@[simp, grind =]
theorem edgeConfigToGraph_adj_edgeIdx {n : ℕ} (x : EdgeIdx n → ℕ) (e : EdgeIdx n) :
    (edgeConfigToGraph x).Adj e.val.1 e.val.2 ↔ x e = 1 := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  simp only [edgeConfigToGraph_adj]
  refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl ⟨hij, hx⟩⟩
  rcases h with ⟨_, hx⟩ | ⟨hji, _⟩
  · exact hx
  · exact (lt_asymm hij hji).elim

/-- For any distinct vertices `i ≠ j`, adjacency in `edgeConfigToGraph x` is equivalent to
`x (edgeIdxOfNe hij) = 1`. -/
theorem edgeConfigToGraph_adj_of_ne {n : ℕ} (x : EdgeIdx n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    (edgeConfigToGraph x).Adj i j ↔ x (edgeIdxOfNe hij) = 1 := by
  rcases lt_or_gt_of_ne hij with h | h
  · simpa [edgeIdxOfNe_of_lt h] using edgeConfigToGraph_adj_edgeIdx x ⟨(i, j), h⟩
  · rw [SimpleGraph.adj_comm]
    simpa [edgeIdxOfNe_of_gt h] using edgeConfigToGraph_adj_edgeIdx x ⟨(j, i), h⟩

/-- The graph decoder `edgeConfigToGraph : (EdgeIdx n → ℕ) → SimpleGraph (Fin n)` is measurable. -/
@[fun_prop]
theorem measurable_edgeConfigToGraph (n : ℕ) :
    Measurable (edgeConfigToGraph (n := n)) := by
  refine SimpleGraph.measurable_iff_adj.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [SimpleGraph.irrefl]
  · have hfun : (fun x : EdgeIdx n → ℕ ↦ (edgeConfigToGraph x).Adj i j) =
        fun x ↦ x (edgeIdxOfNe hij) = 1 :=
      funext fun x ↦ propext (edgeConfigToGraph_adj_of_ne x hij)
    rw [hfun]
    exact (measurable_of_countable (fun k : ℕ ↦ k = 1)).comp (measurable_pi_apply (edgeIdxOfNe hij))

/-- Product probability measure on upper-triangular Bernoulli edge configurations
`EdgeIdx n → ℕ`, with independent `Ber((1 : ℕ), 0, chungLuClampedProb w e.1.1 e.1.2)` factors. -/
noncomputable def chungLuEdgeConfigMeasure {n : ℕ} (w : Fin n → ℝ) : Measure (EdgeIdx n → ℕ) :=
  Measure.pi fun e : EdgeIdx n ↦ Ber((1 : ℕ), 0, chungLuClampedProb w e.val.1 e.val.2)

/-- Definitional unfolding of `ProbabilityTheory.chungLuEdgeConfigMeasure`. -/
theorem chungLuEdgeConfigMeasure_def {n : ℕ} (w : Fin n → ℝ) :
    chungLuEdgeConfigMeasure w =
      Measure.pi fun e : EdgeIdx n ↦ Ber((1 : ℕ), 0, chungLuClampedProb w e.val.1 e.val.2) :=
  rfl

instance instIsProbabilityMeasureChungLuEdgeConfigMeasure {n : ℕ} (w : Fin n → ℝ) :
    IsProbabilityMeasure (chungLuEdgeConfigMeasure w) := by
  rw [chungLuEdgeConfigMeasure_def]
  infer_instance

/-- The canonical Chung--Lu inhomogeneous random graph probability measure on `SimpleGraph (Fin n)`
defined as the pushforward of `chungLuEdgeConfigMeasure w` along `edgeConfigToGraph`. -/
noncomputable def chungLuMeasure {n : ℕ} (w : Fin n → ℝ) : Measure (SimpleGraph (Fin n)) :=
  (chungLuEdgeConfigMeasure w).map edgeConfigToGraph

/-- Definitional unfolding of `ProbabilityTheory.chungLuMeasure`. -/
theorem chungLuMeasure_def {n : ℕ} (w : Fin n → ℝ) :
    chungLuMeasure w = (chungLuEdgeConfigMeasure w).map edgeConfigToGraph :=
  rfl

/-- Evaluation of `chungLuMeasure w` on any set of simple graphs on `Fin n`. -/
theorem chungLuMeasure_apply {n : ℕ} (w : Fin n → ℝ) (A : Set (SimpleGraph (Fin n))) :
    chungLuMeasure w A = chungLuEdgeConfigMeasure w (edgeConfigToGraph ⁻¹' A) :=
  Measure.map_apply (measurable_edgeConfigToGraph n) (Set.toFinite A).measurableSet

/-- Evaluation of `(chungLuMeasure w).real` on any set of simple graphs on `Fin n`. -/
theorem chungLuMeasure_real_apply {n : ℕ} (w : Fin n → ℝ) (A : Set (SimpleGraph (Fin n))) :
    (chungLuMeasure w).real A = (chungLuEdgeConfigMeasure w).real (edgeConfigToGraph ⁻¹' A) := by
  rw [measureReal_def, measureReal_def, chungLuMeasure_apply]

/-- `chungLuMeasure w` is a probability measure on `SimpleGraph (Fin n)` for every weight vector
`w : Fin n → ℝ`. -/
instance instIsProbabilityMeasureChungLuMeasure {n : ℕ} (w : Fin n → ℝ) :
    IsProbabilityMeasure (chungLuMeasure w) := by
  refine ⟨?_⟩
  rw [chungLuMeasure_apply, Set.preimage_univ, measure_univ]

private lemma measurable_of_simpleGraph_fin {n : ℕ} {α : Type*} [MeasurableSpace α]
    (f : SimpleGraph (Fin n) → α) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-- Under `chungLuMeasure w`, the probability that distinct vertices `i ≠ j` are adjacent equals
the clamped edge probability `(chungLuClampedProb w i j : ℝ)`. -/
theorem chungLuMeasure_real_adj_clamped {n : ℕ} (w : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    (chungLuMeasure w).real {G : SimpleGraph (Fin n) | G.Adj i j} =
      (chungLuClampedProb w i j : ℝ) := by
  rw [chungLuMeasure_real_apply]
  have hpre : edgeConfigToGraph ⁻¹' {G : SimpleGraph (Fin n) | G.Adj i j} =
      {x : EdgeIdx n → ℕ | x (edgeIdxOfNe hij) = 1} := by
    ext x
    exact edgeConfigToGraph_adj_of_ne x hij
  rw [hpre]
  have hlaw : HasLaw (fun x : EdgeIdx n → ℕ ↦ x (edgeIdxOfNe hij))
      Ber((1 : ℕ), 0, chungLuClampedProb w (edgeIdxOfNe hij).val.1 (edgeIdxOfNe hij).val.2)
      (chungLuEdgeConfigMeasure w) := by
    rw [chungLuEdgeConfigMeasure_def]
    exact (measurePreserving_eval
      (fun e : EdgeIdx n ↦ Ber((1 : ℕ), 0, chungLuClampedProb w e.val.1 e.val.2))
      (edgeIdxOfNe hij)).hasLaw
  rw [measureReal_eq_one_of_hasLaw_bernoulliMeasure hlaw, chungLuClampedProb_edgeIdxOfNe]

/-- Under `chungLuMeasure w` with an admissible weight vector `w`, distinct vertices `i ≠ j` are
adjacent with exact probability `chungLuEdgeProb w i j`. -/
theorem chungLuMeasure_real_adj {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w)
    {i j : Fin n} (hij : i ≠ j) :
    (chungLuMeasure w).real {G : SimpleGraph (Fin n) | G.Adj i j} = chungLuEdgeProb w i j := by
  rw [chungLuMeasure_real_adj_clamped w hij, coe_chungLuClampedProb_eq_of_admissible hw i j]

private lemma iIndepFun_edgeIte_chungLuMeasure {n : ℕ} (w : Fin n → ℝ)
    [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] :
    iIndepFun (fun (e : EdgeIdx n) (G : SimpleGraph (Fin n)) ↦
      if G.Adj e.val.1 e.val.2 then (1 : ℝ) else 0) (chungLuMeasure w) := by
  let EInd : EdgeIdx n → SimpleGraph (Fin n) → ℝ :=
    fun e G ↦ if G.Adj e.val.1 e.val.2 then (1 : ℝ) else 0
  let Y : EdgeIdx n → (EdgeIdx n → ℕ) → ℝ :=
    fun e x ↦ if x e = 1 then (1 : ℝ) else 0
  have hY_indep : iIndepFun Y (chungLuEdgeConfigMeasure w) := by
    have hpi : iIndepFun (fun (e : EdgeIdx n) (x : EdgeIdx n → ℕ) ↦ x e)
        (chungLuEdgeConfigMeasure w) := by
      rw [chungLuEdgeConfigMeasure_def]
      exact iIndepFun_pi fun _ ↦ aemeasurable_id
    simpa [Y, Function.comp_def] using
      hpi.comp (fun _ (k : ℕ) ↦ if k = 1 then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hcomp : ∀ e x, EInd e (edgeConfigToGraph x) = Y e x := fun e x ↦ by
    dsimp only [EInd, Y]
    by_cases hx : x e = 1
    · rw [ite_eq_left hx, ite_eq_left ((edgeConfigToGraph_adj_edgeIdx x e).mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt (edgeConfigToGraph_adj_edgeIdx x e).mp hx)]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  have hinter : edgeConfigToGraph ⁻¹' (⋂ e ∈ s, EInd e ⁻¹' sets e) = ⋂ e ∈ s, Y e ⁻¹' sets e := by
    ext x
    simp [hcomp]
  have hsingle : ∀ e ∈ s, edgeConfigToGraph ⁻¹' (EInd e ⁻¹' sets e) = Y e ⁻¹' sets e := fun e _ ↦ by
    ext x
    simp [hcomp]
  rw [chungLuMeasure_apply, hinter, hY_indep.measure_inter_preimage_eq_mul s hsets]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [chungLuMeasure_apply, hsingle e he]

/-- Under `chungLuMeasure w`, the edge indicators
`e ↦ ({G | G.Adj e.1.1 e.1.2}).indicator 1` over all distinct unordered vertex pairs
`e : EdgeIdx n` are mutually independent. -/
theorem iIndepFun_edgeIndicator_chungLuMeasure {n : ℕ} (w : Fin n → ℝ) :
    iIndepFun (fun (e : EdgeIdx n) ↦
      ({G : SimpleGraph (Fin n) | G.Adj e.val.1 e.val.2}).indicator (1 : SimpleGraph (Fin n) → ℝ))
      (chungLuMeasure w) := by
  classical
  have hEq : (fun (e : EdgeIdx n) ↦
      ({G : SimpleGraph (Fin n) | G.Adj e.val.1 e.val.2}).indicator (1 : SimpleGraph (Fin n) → ℝ)) =
      fun (e : EdgeIdx n) (G : SimpleGraph (Fin n)) ↦
        if G.Adj e.val.1 e.val.2 then (1 : ℝ) else 0 := by
    funext e G
    by_cases h : G.Adj e.val.1 e.val.2 <;> simp [h]
  rw [hEq]
  exact iIndepFun_edgeIte_chungLuMeasure w

private lemma iIndepFun_incidentEdgeIte_chungLuMeasure {n : ℕ} (w : Fin n → ℝ) (i : Fin n)
    [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] :
    iIndepFun (fun (j : Fin n) (G : SimpleGraph (Fin n)) ↦
      if G.Adj i j then (1 : ℝ) else 0) (chungLuMeasure w) := by
  let X : Fin n → SimpleGraph (Fin n) → ℝ := fun j G ↦ if G.Adj i j then (1 : ℝ) else 0
  have hsub : iIndepFun (fun (j : {j : Fin n // j ≠ i}) (G : SimpleGraph (Fin n)) ↦ X j.val G)
      (chungLuMeasure w) := by
    have hpre := (iIndepFun_edgeIte_chungLuMeasure w).precomp
      (edgeIdxOfNe_injective_right i)
    have hEq : (fun (j : {j : Fin n // j ≠ i}) (G : SimpleGraph (Fin n)) ↦
        if G.Adj (edgeIdxOfNe j.property.symm).val.1 (edgeIdxOfNe j.property.symm).val.2 then
            (1 : ℝ) else 0) =
        fun j G ↦ X j.val G := by
      funext ⟨j, hj⟩ G
      dsimp only [X]
      rcases lt_or_gt_of_ne hj.symm with h | h
      · simp [edgeIdxOfNe_of_lt h]
      · simp [edgeIdxOfNe_of_gt h, SimpleGraph.adj_comm]
    rwa [hEq] at hpre
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  have hsub_prod : ∀ t : Finset (Fin n), t ⊆ s → i ∉ t →
      chungLuMeasure w (⋂ j ∈ t, X j ⁻¹' sets j) = ∏ j ∈ t, chungLuMeasure w (X j ⁻¹' sets j) := by
    intro t hts ht
    let t' : Finset {j : Fin n // j ≠ i} :=
      t.attach.map ⟨fun j ↦ ⟨j.val, fun h ↦ ht (h ▸ j.property)⟩,
        fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    let sets' : {j : Fin n // j ≠ i} → Set ℝ := fun j ↦ sets j.val
    have hinter : (⋂ j ∈ t, X j ⁻¹' sets j) = ⋂ j ∈ t', X j.val ⁻¹' sets' j := by
      ext G
      simp only [Set.mem_iInter, Set.mem_preimage, t', sets', Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists]
      refine ⟨fun h j ⟨a, ha, hab⟩ ↦ ?_, fun h a ha ↦ ?_⟩
      · cases hab
        exact h a ha
      · exact h ⟨a, fun h' ↦ ht (h' ▸ ha)⟩ ⟨a, ha, rfl⟩
    have hprod : ∏ j ∈ t', chungLuMeasure w (X j.val ⁻¹' sets' j) =
        ∏ j ∈ t, chungLuMeasure w (X j ⁻¹' sets j) := by
      simp only [t', sets', Finset.prod_map]
      exact Finset.prod_attach t fun j ↦ chungLuMeasure w (X j ⁻¹' sets j)
    rw [hinter, ← hprod]
    exact hsub.measure_inter_preimage_eq_mul t' fun j hj ↦ by
      simp only [t', Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hj
      rcases hj with ⟨a, ha, hab⟩
      cases hab
      exact hsets a (hts ha)
  by_cases hi : i ∈ s
  · have hXi : ∀ G : SimpleGraph (Fin n), X i G = 0 := fun G ↦ by simp [X]
    have hsplit : (⋂ j ∈ s, X j ⁻¹' sets j) =
        (X i ⁻¹' sets i) ∩ ⋂ j ∈ s.erase i, X j ⁻¹' sets j := by
      ext G
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h i hi, fun j ⟨_, hjs⟩ ↦ h j hjs⟩, fun ⟨h1, h2⟩ j hjs ↦ by
        by_cases hji : j = i
        · exact hji ▸ h1
        · exact h2 j ⟨hji, hjs⟩⟩
    rw [hsplit, ← Finset.mul_prod_erase s (fun j ↦ chungLuMeasure w (X j ⁻¹' sets j)) hi]
    by_cases h0 : (0 : ℝ) ∈ sets i
    · have hpre_i : X i ⁻¹' sets i = Set.univ := by ext G; simp [hXi G, h0]
      rw [hpre_i, Set.univ_inter, measure_univ, one_mul]
      exact hsub_prod (s.erase i) (Finset.erase_subset i s) (Finset.notMem_erase i s)
    · have hpre_i : X i ⁻¹' sets i = ∅ := by ext G; simp [hXi G, h0]
      rw [hpre_i, Set.empty_inter, measure_empty, zero_mul]
  · exact hsub_prod s Finset.Subset.rfl hi

/-- Under `chungLuMeasure w`, all edge indicators incident to a fixed vertex `i : Fin n`
(`j ↦ ({G | G.Adj i j}).indicator 1`) are mutually independent. -/
theorem iIndepFun_incidentEdgeIndicator_chungLuMeasure {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    iIndepFun (fun (j : Fin n) ↦
      ({G : SimpleGraph (Fin n) | G.Adj i j}).indicator (1 : SimpleGraph (Fin n) → ℝ))
      (chungLuMeasure w) := by
  classical
  have hEq : (fun (j : Fin n) ↦
      ({G : SimpleGraph (Fin n) | G.Adj i j}).indicator (1 : SimpleGraph (Fin n) → ℝ)) =
      fun (j : Fin n) (G : SimpleGraph (Fin n)) ↦
        if G.Adj i j then (1 : ℝ) else 0 := by
    funext j G
    by_cases h : G.Adj i j <;> simp [h]
  rw [hEq]
  exact iIndepFun_incidentEdgeIte_chungLuMeasure w i

end ChungLuMeasure

/-! ### 3. Subset degrees, exact expectations, Chernoff bounds, and edge avoidance -/

section SubsetDegreeAndConcentration

/-- Number of neighbors of vertex `i` inside a finset `S : Finset (Fin n)` in a simple graph `G`
on `Fin n`. -/
noncomputable def subsetDegree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n)
    (S : Finset (Fin n)) : ℕ := by
  classical
  exact (S.filter (G.Adj i)).card

/-- Definitional unfolding of `ProbabilityTheory.subsetDegree` for any decidable adjacency
predicate at `i`. -/
theorem subsetDegree_def {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) (S : Finset (Fin n))
    [DecidablePred (G.Adj i)] :
    subsetDegree G i S = (S.filter (G.Adj i)).card := by
  classical
  unfold subsetDegree
  congr 1
  ext j
  simp

@[simp, grind =]
theorem subsetDegree_empty {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    subsetDegree G i ∅ = 0 := by
  classical
  rw [subsetDegree_def]
  simp

@[simp, grind =]
theorem subsetDegree_erase_self {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n)
    (S : Finset (Fin n)) :
    subsetDegree G i (S.erase i) = subsetDegree G i S := by
  classical
  rw [subsetDegree_def, subsetDegree_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hj⟩, hadj⟩ ↦ ⟨hj, hadj⟩, fun ⟨hj, hadj⟩ ↦ ⟨⟨hadj.ne', hj⟩, hadj⟩⟩

/-- When `S = Finset.univ`, `subsetDegree G i Finset.univ` equals the vertex degree `G.degree i`. -/
theorem subsetDegree_univ {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n)
    [Fintype (G.neighborSet i)] :
    subsetDegree G i Finset.univ = G.degree i := by
  classical
  rw [subsetDegree_def, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp

/-- Real-cast `subsetDegree G i S` as a finite sum of incident edge indicators over `S.erase i`. -/
theorem subsetDegree_eq_sum_ite {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n)
    (S : Finset (Fin n)) [DecidablePred (G.Adj i)] :
    (subsetDegree G i S : ℝ) = ∑ j ∈ S.erase i, if G.Adj i j then (1 : ℝ) else 0 := by
  rw [← subsetDegree_erase_self, subsetDegree_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- `subsetDegree G i S` is at most the cardinality of `S`. -/
theorem subsetDegree_le_card {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) (S : Finset (Fin n)) :
    subsetDegree G i S ≤ S.card := by
  classical
  rw [subsetDegree_def]
  exact Finset.card_filter_le S (G.Adj i)

private lemma integral_edgeIndicator_chungLuMeasure {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) {i j : Fin n} (hij : i ≠ j)
    [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] :
    ∫ G, (if G.Adj i j then (1 : ℝ) else 0) ∂(chungLuMeasure w) = chungLuEdgeProb w i j := by
  have hfn : (fun G : SimpleGraph (Fin n) ↦ if G.Adj i j then (1 : ℝ) else 0) =
      ({G : SimpleGraph (Fin n) | G.Adj i j}).indicator (1 : SimpleGraph (Fin n) → ℝ) := by
    funext G
    by_cases h : G.Adj i j <;> simp [h]
  rw [hfn, integral_indicator_one (Set.toFinite _).measurableSet, chungLuMeasure_real_adj hw hij]

/-- Exact expected subset degree under `chungLuMeasure w`: for an admissible weight sequence `w`,
`∫ G, (subsetDegree G i S : ℝ) ∂(chungLuMeasure w) = ∑ j ∈ S.erase i, chungLuEdgeProb w i j`. -/
theorem integral_subsetDegree_chungLuMeasure {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (i : Fin n) (S : Finset (Fin n)) :
    ∫ G, (subsetDegree G i S : ℝ) ∂(chungLuMeasure w) =
      ∑ j ∈ S.erase i, chungLuEdgeProb w i j := by
  classical
  have hfn : (fun G : SimpleGraph (Fin n) ↦ (subsetDegree G i S : ℝ)) =
      fun G ↦ ∑ j ∈ S.erase i, if G.Adj i j then (1 : ℝ) else 0 :=
    funext fun G ↦ subsetDegree_eq_sum_ite G i S
  rw [hfn, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact integral_edgeIndicator_chungLuMeasure hw (Finset.ne_of_mem_erase hj).symm

/-- Exact expected total vertex degree under `chungLuMeasure w`: for an admissible weight sequence
`w`, `∫ G, ((G.neighborSet i).ncard : ℝ) ∂(chungLuMeasure w) = w i - chungLuEdgeProb w i i`. -/
theorem integral_degree_chungLuMeasure {n : ℕ} {w : Fin n → ℝ} (hw : IsChungLuAdmissible w)
    (i : Fin n) :
    ∫ G, ((G.neighborSet i).ncard : ℝ) ∂(chungLuMeasure w) = w i - chungLuEdgeProb w i i := by
  classical
  have hfn : (fun G : SimpleGraph (Fin n) ↦ ((G.neighborSet i).ncard : ℝ)) =
      fun G ↦ (subsetDegree G i Finset.univ : ℝ) := by
    funext G
    have hcard : (G.neighborSet i).ncard = G.degree i := by
      rw [Set.ncard_eq_toFinset_card', ← G.card_neighborFinset_eq_degree]
      congr 1
    rw [hcard, subsetDegree_univ G i]
  rw [hfn, integral_subsetDegree_chungLuMeasure hw i Finset.univ, sum_erase_chungLuEdgeProb hw i]

/-- Degenerate upper-tail vanishing for `subsetDegree`: when the expected subset degree vanishes
and `0 < t`, the event `{G | μ + t ≤ subsetDegree G i S}` has probability `0`. -/
theorem chungLuMeasure_real_subsetDegree_ge_eq_zero_of_sum_eq_zero {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (i : Fin n) (S : Finset (Fin n))
    (hμ : ∑ j ∈ S.erase i, chungLuEdgeProb w i j = 0) {t : ℝ} (ht : 0 < t) :
    (chungLuMeasure w).real
      {G : SimpleGraph (Fin n) |
        (∑ j ∈ S.erase i, chungLuEdgeProb w i j) + t ≤ (subsetDegree G i S : ℝ)} = 0 := by
  classical
  have hterm0 : ∀ j ∈ S.erase i, chungLuEdgeProb w i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ chungLuEdgeProb_nonneg hw.1 i j).mp hμ
  have hae_not_adj : ∀ j ∈ S.erase i, ∀ᵐ G ∂(chungLuMeasure w), ¬ G.Adj i j := fun j hj ↦ by
    rw [ae_iff]
    have hreal : (chungLuMeasure w).real {G : SimpleGraph (Fin n) | G.Adj i j} = 0 := by
      rw [chungLuMeasure_real_adj hw (Finset.ne_of_mem_erase hj).symm, hterm0 j hj]
    have hfin : chungLuMeasure w {G : SimpleGraph (Fin n) | G.Adj i j} ≠ ⊤ :=
      measure_ne_top _ _
    have hzero : chungLuMeasure w {G : SimpleGraph (Fin n) | G.Adj i j} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right hfin
    simpa [not_not] using hzero
  have hae_zero : ∀ᵐ G ∂(chungLuMeasure w), (subsetDegree G i S : ℝ) = 0 := by
    filter_upwards [(Filter.eventually_all_finset (S.erase i)).2 hae_not_adj] with G hG
    rw [subsetDegree_eq_sum_ite]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [hG j hj]
  have hnull : chungLuMeasure w
      {G : SimpleGraph (Fin n) |
        (∑ j ∈ S.erase i, chungLuEdgeProb w i j) + t ≤ (subsetDegree G i S : ℝ)} = 0 := by
    refine measure_mono_null (fun G hG ↦ ?_) (ae_iff.1 hae_zero)
    simp only [Set.mem_ofPred_eq, hμ, zero_add] at hG ⊢
    linarith
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Additive Chernoff upper-tail bound for subset degrees in Chung--Lu graphs**: for an
admissible weight vector `w`, any vertex `i`, any finset `S : Finset (Fin n)`, and `0 ≤ t` with
`0 < μ + t` where `μ = ∑ j ∈ S.erase i, chungLuEdgeProb w i j`,
`(chungLuMeasure w).real {G | μ + t ≤ subsetDegree G i S} ≤ exp (-t ^ 2 / (2 * (μ + t / 3)))`. -/
theorem chungLuMeasure_real_subsetDegree_ge_le_exp {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (i : Fin n) (S : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (hpos : 0 < (∑ j ∈ S.erase i, chungLuEdgeProb w i j) + t) :
    (chungLuMeasure w).real
        {G : SimpleGraph (Fin n) |
          (∑ j ∈ S.erase i, chungLuEdgeProb w i j) + t ≤ (subsetDegree G i S : ℝ)} ≤
      Real.exp (-(t ^ 2) / (2 * ((∑ j ∈ S.erase i, chungLuEdgeProb w i j) + t / 3))) := by
  classical
  set μ : ℝ := ∑ j ∈ S.erase i, chungLuEdgeProb w i j
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun j _ ↦ chungLuEdgeProb_nonneg hw.1 i j
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · have ht_pos : 0 < t := by linarith
    rw [chungLuMeasure_real_subsetDegree_ge_eq_zero_of_sum_eq_zero hw i S hμ0.symm ht_pos]
    exact (Real.exp_pos _).le
  · let X : Fin n → SimpleGraph (Fin n) → ℝ := fun j G ↦ if G.Adj i j then (1 : ℝ) else 0
    have hind : iIndepFun X (chungLuMeasure w) :=
      iIndepFun_incidentEdgeIte_chungLuMeasure w i
    have hsum_int : ∑ j ∈ S.erase i, ∫ G, X j G ∂(chungLuMeasure w) = μ :=
      Finset.sum_congr rfl fun j hj ↦
        integral_edgeIndicator_chungLuMeasure hw (Finset.ne_of_mem_erase hj).symm
    have hX_meas : ∀ j ∈ S.erase i, AEMeasurable (X j) (chungLuMeasure w) :=
      fun j _ ↦ (measurable_of_simpleGraph_fin (X j)).aemeasurable
    have hX_01 : ∀ j ∈ S.erase i, ∀ᵐ G ∂(chungLuMeasure w), X j G ∈ Set.Icc (0 : ℝ) 1 :=
      fun j _ ↦ Filter.Eventually.of_forall fun G ↦ by
        dsimp only [X]
        split_ifs <;> simp
    have hδ : 0 ≤ t / μ := div_nonneg ht hμ_pos.le
    have hbase := hind.measureReal_sum_ge_one_add_mul_le_exp hX_meas hX_01 hδ
    rw [hsum_int] at hbase
    have hset : {G : SimpleGraph (Fin n) | μ + t ≤ (subsetDegree G i S : ℝ)} =
        {G : SimpleGraph (Fin n) | (1 + t / μ) * μ ≤ ∑ j ∈ S.erase i, X j G} := by
      ext G
      have hmul : (1 + t / μ) * μ = μ + t := by field_simp [hμ_pos.ne']
      simp [subsetDegree_eq_sum_ite, X, hmul]
    have hexp : -μ * (t / μ) ^ 2 / (2 + 2 * (t / μ) / 3) =
        -(t ^ 2) / (2 * (μ + t / 3)) := by
      have hden1 : (2 + 2 * (t / μ) / 3 : ℝ) ≠ 0 := by positivity
      have hden2 : (2 * (μ + t / 3) : ℝ) ≠ 0 := by positivity
      field_simp [hμ_pos.ne', hden1, hden2]
    rw [hset, ← hexp]
    exact hbase

/-- **Additive Chernoff lower-tail bound for subset degrees in Chung--Lu graphs**: for an
admissible weight vector `w`, any vertex `i`, any finset `S : Finset (Fin n)`, and `0 ≤ t` with
`0 < μ` where `μ = ∑ j ∈ S.erase i, chungLuEdgeProb w i j`,
`(chungLuMeasure w).real {G | subsetDegree G i S ≤ μ - t} ≤ exp (-t ^ 2 / (2 * μ))`. -/
theorem chungLuMeasure_real_subsetDegree_le_le_exp {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (i : Fin n) (S : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (hμ : 0 < ∑ j ∈ S.erase i, chungLuEdgeProb w i j) :
    (chungLuMeasure w).real
        {G : SimpleGraph (Fin n) |
          (subsetDegree G i S : ℝ) ≤ (∑ j ∈ S.erase i, chungLuEdgeProb w i j) - t} ≤
      Real.exp (-(t ^ 2) / (2 * ∑ j ∈ S.erase i, chungLuEdgeProb w i j)) := by
  classical
  set μ : ℝ := ∑ j ∈ S.erase i, chungLuEdgeProb w i j
  let X : Fin n → SimpleGraph (Fin n) → ℝ := fun j G ↦ if G.Adj i j then (1 : ℝ) else 0
  have hind : iIndepFun X (chungLuMeasure w) :=
    iIndepFun_incidentEdgeIte_chungLuMeasure w i
  have hsum_int : ∑ j ∈ S.erase i, ∫ G, X j G ∂(chungLuMeasure w) = μ :=
    Finset.sum_congr rfl fun j hj ↦
      integral_edgeIndicator_chungLuMeasure hw (Finset.ne_of_mem_erase hj).symm
  have hX_meas : ∀ j ∈ S.erase i, AEMeasurable (X j) (chungLuMeasure w) :=
    fun j _ ↦ (measurable_of_simpleGraph_fin (X j)).aemeasurable
  have hX_01 : ∀ j ∈ S.erase i, ∀ᵐ G ∂(chungLuMeasure w), X j G ∈ Set.Icc (0 : ℝ) 1 :=
    fun j _ ↦ Filter.Eventually.of_forall fun G ↦ by
      dsimp only [X]
      split_ifs <;> simp
  have hδ : 0 ≤ t / μ := div_nonneg ht hμ.le
  have hbase := hind.measureReal_sum_le_one_sub_mul_le_exp hX_meas hX_01 hδ
  rw [hsum_int] at hbase
  have hset : {G : SimpleGraph (Fin n) | (subsetDegree G i S : ℝ) ≤ μ - t} =
      {G : SimpleGraph (Fin n) | ∑ j ∈ S.erase i, X j G ≤ (1 - t / μ) * μ} := by
    ext G
    have hmul : (1 - t / μ) * μ = μ - t := by field_simp [hμ.ne']
    simp [subsetDegree_eq_sum_ite, X, hmul]
  have hexp : -μ * (t / μ) ^ 2 / 2 = -(t ^ 2) / (2 * μ) := by
    field_simp [hμ.ne']
  rw [hset, ← hexp]
  exact hbase

/-- Exact product formula for the probability that no pair in a finset `E : Finset (EdgeIdx n)`
forms an edge under `chungLuMeasure w`. -/
theorem chungLuMeasure_real_no_edges_eq_prod {n : ℕ} (w : Fin n → ℝ) (E : Finset (EdgeIdx n)) :
    (chungLuMeasure w).real {G : SimpleGraph (Fin n) | ∀ e ∈ E, ¬ G.Adj e.val.1 e.val.2} =
      ∏ e ∈ E, (1 - (chungLuClampedProb w e.val.1 e.val.2 : ℝ)) := by
  classical
  let EInd : EdgeIdx n → SimpleGraph (Fin n) → ℝ :=
    fun e G ↦ if G.Adj e.val.1 e.val.2 then (1 : ℝ) else 0
  have hind : iIndepFun EInd (chungLuMeasure w) := iIndepFun_edgeIte_chungLuMeasure w
  have hset : {G : SimpleGraph (Fin n) | ∀ e ∈ E, ¬ G.Adj e.val.1 e.val.2} =
      ⋂ e ∈ E, EInd e ⁻¹' ({0} : Set ℝ) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, EInd]
    refine ⟨fun h e he ↦ by simp [h e he], fun h e he hadj ↦ ?_⟩
    have h0 := h e he
    simp [hadj] at h0
  rw [hset, measureReal_def,
    hind.measure_inter_preimage_eq_mul E fun _ _ ↦ measurableSet_singleton (0 : ℝ),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hpre : EInd e ⁻¹' ({0} : Set ℝ) = ({G : SimpleGraph (Fin n) | G.Adj e.val.1 e.val.2})ᶜ := by
    ext G
    simp [EInd]
  rw [← measureReal_def, hpre,
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    chungLuMeasure_real_adj_clamped w e.property.ne]

/-- Exact product formula for avoiding all edges inside a vertex finset `H : Finset (Fin n)` under
`chungLuMeasure w` for an admissible weight sequence `w`. -/
theorem chungLuMeasure_real_no_edges_in_finset_eq_prod {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (H : Finset (Fin n)) :
    (chungLuMeasure w).real {G : SimpleGraph (Fin n) | ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j} =
      ∏ e ∈ Finset.univ.filter (fun e : EdgeIdx n ↦ e.val.1 ∈ H ∧ e.val.2 ∈ H),
        (1 - chungLuEdgeProb w e.val.1 e.val.2) := by
  let E : Finset (EdgeIdx n) :=
    Finset.univ.filter (fun e : EdgeIdx n ↦ e.val.1 ∈ H ∧ e.val.2 ∈ H)
  have hset : {G : SimpleGraph (Fin n) | ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j} =
      {G : SimpleGraph (Fin n) | ∀ e ∈ E, ¬ G.Adj e.val.1 e.val.2} := by
    ext G
    simp only [Set.mem_ofPred_eq, E, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h e ⟨h1, h2⟩ ↦ h e.val.1 h1 e.val.2 h2, fun h i hi j hj hadj ↦ ?_⟩
    rcases lt_or_gt_of_ne hadj.ne with hij | hji
    · exact h ⟨(i, j), hij⟩ ⟨hi, hj⟩ hadj
    · exact h ⟨(j, i), hji⟩ ⟨hj, hi⟩ hadj.symm
  rw [hset, chungLuMeasure_real_no_edges_eq_prod]
  exact Finset.prod_congr rfl fun e _ ↦ by
    rw [coe_chungLuClampedProb_eq_of_admissible hw e.val.1 e.val.2]

/-- **Subset-pair edge avoidance bound**: for any weight vector `w : Fin n → ℝ` and any vertex
finset `H : Finset (Fin n)`, the probability that `H` is an independent set under
`chungLuMeasure w` is at most
`exp (- ∑ e ∈ Finset.univ.filter (fun e : EdgeIdx n ↦ e.1.1 ∈ H ∧ e.1.2 ∈ H),
  chungLuEdgeProb w e.1.1 e.1.2)`. -/
theorem chungLuMeasure_real_no_edges_in_finset_le_exp {n : ℕ} (w : Fin n → ℝ)
    (H : Finset (Fin n)) :
    (chungLuMeasure w).real {G : SimpleGraph (Fin n) | ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j} ≤
      Real.exp (- ∑ e ∈ Finset.univ.filter (fun e : EdgeIdx n ↦ e.val.1 ∈ H ∧ e.val.2 ∈ H),
        chungLuEdgeProb w e.val.1 e.val.2) := by
  let E : Finset (EdgeIdx n) :=
    Finset.univ.filter (fun e : EdgeIdx n ↦ e.val.1 ∈ H ∧ e.val.2 ∈ H)
  have hset : {G : SimpleGraph (Fin n) | ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j} =
      {G : SimpleGraph (Fin n) | ∀ e ∈ E, ¬ G.Adj e.val.1 e.val.2} := by
    ext G
    simp only [Set.mem_ofPred_eq, E, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h e ⟨h1, h2⟩ ↦ h e.val.1 h1 e.val.2 h2, fun h i hi j hj hadj ↦ ?_⟩
    rcases lt_or_gt_of_ne hadj.ne with hij | hji
    · exact h ⟨(i, j), hij⟩ ⟨hi, hj⟩ hadj
    · exact h ⟨(j, i), hji⟩ ⟨hj, hi⟩ hadj.symm
  rw [hset, chungLuMeasure_real_no_edges_eq_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun e _ ↦ sub_nonneg.mpr
      (chungLuClampedProb w e.val.1 e.val.2).property.2)
    fun e _ ↦ ?_
  rw [coe_chungLuClampedProb]
  set p : ℝ := chungLuEdgeProb w e.val.1 e.val.2
  by_cases hp1 : 1 ≤ p
  · rw [min_eq_left hp1, max_eq_right zero_le_one, sub_self]
    exact (Real.exp_pos _).le
  · rw [min_eq_right (le_of_not_ge hp1)]
    by_cases hp0 : 0 ≤ p
    · rw [max_eq_right hp0]
      linarith [Real.add_one_le_exp (-p)]
    · rw [max_eq_left (le_of_not_ge hp0), sub_zero]
      exact Real.one_le_exp (by linarith)

end SubsetDegreeAndConcentration

/-! ### 4. Chung--Lu Lemma 5.7: simultaneous degree concentration -/

section Lemma57

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog4 : (1 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_trans Real.exp_one_lt_d9 (by norm_num))

private lemma two_mul_rpow_neg_one_le_rpow_neg_one_fifth {n : ℕ} (hn : 3 ≤ n) :
    2 * (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow5 : (2 : ℝ) ^ (5 : ℕ) ≤ ((n : ℝ) ^ ((4 / 5 : ℝ))) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((4 / 5 : ℝ))) 5, ← Real.rpow_mul hn_pos.le]
    norm_num
    calc
      (32 : ℝ) ≤ (3 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (n : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hn3 4
  have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ ((4 / 5 : ℝ)) :=
    le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (Real.rpow_nonneg hn_pos.le _) hpow5
  have hmul := mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hn_pos.le (-1 : ℝ))
  rw [← Real.rpow_add hn_pos] at hmul
  convert hmul using 2
  norm_num

private lemma chungLu_lemma57_case_two {n : ℕ} (hn2 : n = 2) {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w)
    [∀ G : SimpleGraph (Fin n), ∀ i : Fin n, Fintype (G.neighborSet i)] :
    1 - (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (chungLuMeasure w).real
        {G : SimpleGraph (Fin n) |
          ∀ i : Fin n, |(G.degree i : ℝ) - w i| ≤ 2 * (√(w i * Real.log n) + Real.log n)} := by
  subst hn2
  have hall : {G : SimpleGraph (Fin 2) |
      ∀ i : Fin 2, |(G.degree i : ℝ) - w i| ≤ 2 * (√(w i * Real.log 2) + Real.log 2)} =
      Set.univ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i
    have hdeg_le_one : (G.degree i : ℝ) ≤ 1 := by
      have hnat : G.degree i ≤ 1 := by
        have hlt : G.degree i < Fintype.card (Fin 2) := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_lt_card
            (Finset.ssubset_univ_iff.mpr fun huniv ↦
              G.notMem_neighborFinset_self i (by simp [huniv]))
        simp only [Fintype.card_fin] at hlt
        omega
      exact_mod_cast hnat
    have hdeg_nn : (0 : ℝ) ≤ G.degree i := Nat.cast_nonneg _
    have hw_nn : 0 ≤ w i := hw.nonneg i
    have hw_le_two : w i ≤ 2 := by simpa using hw.le_card i
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
    by_cases hw1 : w i ≤ 1
    · have habs : |(G.degree i : ℝ) - w i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsqrt_nn : 0 ≤ √(w i * Real.log 2) := Real.sqrt_nonneg _
      linarith
    · have hw_gt : 1 < w i := lt_of_not_ge hw1
      have habs : |(G.degree i : ℝ) - w i| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hprod : (1 / 4 : ℝ) ≤ w i * Real.log 2 := by nlinarith
      have hsqrt : (1 / 2 : ℝ) ≤ √(w i * Real.log 2) := by
        calc
          (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ = √(1 / 4 : ℝ) := by norm_num
          _ ≤ √(w i * Real.log 2) := Real.sqrt_le_sqrt hprod
      linarith
  simp only [Nat.cast_ofNat]
  rw [hall, probReal_univ]
  linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 5 : ℝ))]

private lemma chungLu_lemma57_vertex_upper_tail {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (hn : 3 ≤ n) (i : Fin n)
    [∀ G : SimpleGraph (Fin n), ∀ j : Fin n, Fintype (G.neighborSet j)] :
    (chungLuMeasure w).real
        {G : SimpleGraph (Fin n) |
          w i + 2 * (√(w i * Real.log n) + Real.log n) < (G.degree i : ℝ)} ≤
      (n : ℝ) ^ (-2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 1 < Real.log n := lt_of_lt_of_le one_lt_log_three
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  set L : ℝ := Real.log n
  set R : ℝ := 2 * (√(w i * L) + L)
  set μ : ℝ := ∑ j ∈ Finset.univ.erase i, chungLuEdgeProb w i j
  have hμ_eq : μ = w i - chungLuEdgeProb w i i := sum_erase_chungLuEdgeProb hw i
  have hμ_le : μ ≤ w i := by linarith [chungLuEdgeProb_nonneg hw.1 i i]
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun j _ ↦ chungLuEdgeProb_nonneg hw.1 i j
  have hR_pos : 0 < R := by
    have : 0 ≤ √(w i * L) := Real.sqrt_nonneg _
    linarith
  have hsub : {G : SimpleGraph (Fin n) | w i + R < (G.degree i : ℝ)} ⊆
      {G : SimpleGraph (Fin n) | μ + R ≤ (subsetDegree G i Finset.univ : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [subsetDegree_univ G i]
    linarith
  calc
    (chungLuMeasure w).real {G : SimpleGraph (Fin n) | w i + R < (G.degree i : ℝ)}
      ≤ (chungLuMeasure w).real
          {G : SimpleGraph (Fin n) | μ + R ≤ (subsetDegree G i Finset.univ : ℝ)} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-(R ^ 2) / (2 * (μ + R / 3))) :=
        chungLuMeasure_real_subsetDegree_ge_le_exp hw i Finset.univ hR_pos.le (by linarith)
    _ ≤ Real.exp (-(2 * L)) := by
        refine Real.exp_le_exp.mpr ?_
        have hden_pos : 0 < 2 * (μ + R / 3) := by linarith
        rw [div_le_iff₀ hden_pos]
        have hsq : √(w i * L) ^ 2 = w i * L := Real.sq_sqrt (mul_nonneg (hw.nonneg i) (by linarith))
        have hRsq : R ^ 2 = 4 * (w i * L + 2 * L * √(w i * L) + L ^ 2) := by
          dsimp only [R]
          nlinarith [hsq]
        have hsqrt_nn : 0 ≤ √(w i * L) := Real.sqrt_nonneg _
        nlinarith [hRsq, hμ_le, hsqrt_nn, hL]
    _ = (n : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_def_of_pos hn_pos]
        congr 1
        ring

private lemma chungLu_lemma57_vertex_lower_tail {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (hn : 3 ≤ n) (i : Fin n)
    [∀ G : SimpleGraph (Fin n), ∀ j : Fin n, Fintype (G.neighborSet j)] :
    (chungLuMeasure w).real
        {G : SimpleGraph (Fin n) |
          (G.degree i : ℝ) < w i - 2 * (√(w i * Real.log n) + Real.log n)} ≤
      (n : ℝ) ^ (-2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 1 < Real.log n := lt_of_lt_of_le one_lt_log_three
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  set L : ℝ := Real.log n
  set R : ℝ := 2 * (√(w i * L) + L)
  set μ : ℝ := ∑ j ∈ Finset.univ.erase i, chungLuEdgeProb w i j
  have hμ_eq : μ = w i - chungLuEdgeProb w i i := sum_erase_chungLuEdgeProb hw i
  have hpii_mem := chungLuEdgeProb_mem_Icc hw i i
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun j _ ↦ chungLuEdgeProb_nonneg hw.1 i j
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · have hempty : {G : SimpleGraph (Fin n) | (G.degree i : ℝ) < w i - R} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hwi : w i = chungLuEdgeProb w i i := by linarith
      have hsqrt_nn : 0 ≤ √(w i * L) := Real.sqrt_nonneg _
      have hdeg_nn : (0 : ℝ) ≤ G.degree i := Nat.cast_nonneg _
      linarith [hpii_mem.2]
    rw [hempty, measureReal_empty]
    exact Real.rpow_nonneg hn_pos.le (-2 : ℝ)
  · set t' : ℝ := R - chungLuEdgeProb w i i
    have ht'_ge : 2 * √(μ * L) ≤ t' := by
      have hsqrt_mono : √(μ * L) ≤ √(w i * L) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith [hpii_mem.1]) (by linarith))
      dsimp only [t', R]
      linarith [hpii_mem.2]
    have ht'_nn : 0 ≤ t' := le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ht'_ge
    have hsub : {G : SimpleGraph (Fin n) | (G.degree i : ℝ) < w i - R} ⊆
        {G : SimpleGraph (Fin n) | (subsetDegree G i Finset.univ : ℝ) ≤ μ - t'} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      rw [subsetDegree_univ G i]
      dsimp only [t']
      linarith
    calc
      (chungLuMeasure w).real {G : SimpleGraph (Fin n) | (G.degree i : ℝ) < w i - R}
        ≤ (chungLuMeasure w).real
            {G : SimpleGraph (Fin n) | (subsetDegree G i Finset.univ : ℝ) ≤ μ - t'} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-(t' ^ 2) / (2 * μ)) :=
          chungLuMeasure_real_subsetDegree_le_le_exp hw i Finset.univ ht'_nn hμ_pos
      _ ≤ Real.exp (-(2 * L)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [div_le_iff₀ (by linarith : 0 < 2 * μ)]
          have hsq_le : (2 * √(μ * L)) ^ 2 ≤ t' ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ht'_ge 2
          have hsqrt_sq : √(μ * L) ^ 2 = μ * L :=
            Real.sq_sqrt (mul_nonneg hμ_pos.le (by linarith))
          nlinarith
      _ = (n : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_def_of_pos hn_pos]
          congr 1
          ring

private lemma setOf_forall_decidableRel {n : ℕ}
    (P : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Prop)
    [inst₀ : ∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] :
    {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj], P G} =
      {G : SimpleGraph (Fin n) | @P G (inst₀ G)} := by
  ext G
  exact ⟨fun h ↦ @h (inst₀ G), fun h inst ↦ Subsingleton.elim inst (inst₀ G) ▸ h⟩

/-- **Chung--Lu (2006) Lemma 5.7 (Simultaneous Degree Concentration)**: for every `n ≥ 1` and
every admissible expected-degree sequence `w : Fin n → ℝ`, all vertex degrees in a Chung--Lu
random graph `G ~ chungLuMeasure w` simultaneously satisfy
`|(G.degree i : ℝ) - w i| ≤ 2 * (√(w i * Real.log n) + Real.log n)` with probability at least
`1 - (n : ℝ) ^ (-(1 / 5 : ℝ))`. -/
theorem chungLu_degree_concentration_lemma57 {n : ℕ} {w : Fin n → ℝ}
    (hw : IsChungLuAdmissible w) (hn : 1 ≤ n) :
    1 - (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (chungLuMeasure w).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
          ∀ i : Fin n, |(G.degree i : ℝ) - w i| ≤ 2 * (√(w i * Real.log n) + Real.log n)} := by
  classical
  rw [setOf_forall_decidableRel]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.cast_one, Real.one_rpow, sub_self]
    exact measureReal_nonneg
  · by_cases hn2 : n = 2
    · exact chungLu_lemma57_case_two hn2 hw
    · have hn3 : 3 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      let Good : Set (SimpleGraph (Fin n)) :=
        {G : SimpleGraph (Fin n) |
          ∀ i : Fin n, |(G.degree i : ℝ) - w i| ≤ 2 * (√(w i * Real.log n) + Real.log n)}
      have hbad_sub : Goodᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)),
          ({G : SimpleGraph (Fin n) |
              w i + 2 * (√(w i * Real.log n) + Real.log n) < (G.degree i : ℝ)} ∪
            {G : SimpleGraph (Fin n) |
              (G.degree i : ℝ) < w i - 2 * (√(w i * Real.log n) + Real.log n)}) := by
        intro G hG
        simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hG
        rcases hG with ⟨i, hi⟩
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_union,
          Set.mem_ofPred_eq]
        refine ⟨i, ?_⟩
        rcases lt_abs.mp hi with hpos | hneg
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hbad_le : (chungLuMeasure w).real Goodᶜ ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        calc
          (chungLuMeasure w).real Goodᶜ
            ≤ (chungLuMeasure w).real
                (⋃ i ∈ (Finset.univ : Finset (Fin n)),
                  ({G : SimpleGraph (Fin n) |
                      w i + 2 * (√(w i * Real.log n) + Real.log n) < (G.degree i : ℝ)} ∪
                    {G : SimpleGraph (Fin n) |
                      (G.degree i : ℝ) < w i - 2 * (√(w i * Real.log n) + Real.log n)})) :=
              measureReal_mono hbad_sub (measure_ne_top _ _)
          _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
                (chungLuMeasure w).real
                  ({G : SimpleGraph (Fin n) |
                      w i + 2 * (√(w i * Real.log n) + Real.log n) < (G.degree i : ℝ)} ∪
                    {G : SimpleGraph (Fin n) |
                      (G.degree i : ℝ) < w i - 2 * (√(w i * Real.log n) + Real.log n)}) :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
                ((n : ℝ) ^ (-2 : ℝ) + (n : ℝ) ^ (-2 : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ (measureReal_union_le _ _).trans ?_
              exact add_le_add (chungLu_lemma57_vertex_upper_tail hw hn3 i)
                (chungLu_lemma57_vertex_lower_tail hw hn3 i)
          _ = 2 * (n : ℝ) ^ (-1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hmul : (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
                calc
                  (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
                    rw [Real.rpow_one]
                  _ = (n : ℝ) ^ ((1 : ℝ) + (-2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
                  _ = (n : ℝ) ^ (-1 : ℝ) := by norm_num
              linarith
          _ ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := two_mul_rpow_neg_one_le_rpow_neg_one_fifth hn3
      have hcompl : (chungLuMeasure w).real Goodᶜ = 1 - (chungLuMeasure w).real Good :=
        probReal_compl_eq_one_sub (Set.toFinite Good).measurableSet
      linarith

end Lemma57

/-! ### 5. Non-vacuity and negative witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness for the Chung--Lu model on `Fin 4` with uniform
weights `w = fun _ ↦ 1`: `w` is admissible, every edge probability equals `1 / 4`, every vertex
has expected degree `3 / 4`, and the Lemma 5.7 simultaneous concentration lower bound
`1 - 4 ^ (-1 / 5)` is strictly positive. -/
theorem exists_nontrivial_chungLuMeasure_witness :
    ∃ (w : Fin 4 → ℝ),
      Nontrivial (Fin 4) ∧
      IsChungLuAdmissible w ∧
      chungLuEdgeProb w 0 1 = 1 / 4 ∧
      (chungLuMeasure w).real {G : SimpleGraph (Fin 4) | G.Adj 0 1} = 1 / 4 ∧
      (∀ (i : Fin 4),
        ∫ G, ((G.neighborSet i).ncard : ℝ) ∂(chungLuMeasure w) = 3 / 4) ∧
      0 < 1 - (4 : ℝ) ^ (-(1 / 5 : ℝ)) := by
  refine ⟨fun _ ↦ 1, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ zero_le_one, fun _ _ ↦ ?_⟩
    simp
  · rw [chungLuEdgeProb_def]
    norm_num
  · have hw : IsChungLuAdmissible (fun _ : Fin 4 ↦ (1 : ℝ)) :=
      ⟨fun _ ↦ zero_le_one, fun _ _ ↦ by simp⟩
    rw [chungLuMeasure_real_adj hw (by decide : (0 : Fin 4) ≠ 1), chungLuEdgeProb_def]
    norm_num
  · intro i
    have hw : IsChungLuAdmissible (fun _ : Fin 4 ↦ (1 : ℝ)) :=
      ⟨fun _ ↦ zero_le_one, fun _ _ ↦ by simp⟩
    rw [integral_degree_chungLuMeasure hw i, chungLuEdgeProb_def]
    norm_num
  · have hlt : (4 : ℝ) ^ (-(1 / 5 : ℝ)) < 1 := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4)
        (by norm_num : -(1 / 5 : ℝ) < 0)
      simpa using h
    linarith

/-- Concrete `[Nontrivial]` negative witness showing that `IsChungLuAdmissible` is non-vacuous:
on `Fin 2`, the constant weight sequence `w = fun _ ↦ 3` fails admissibility since `3 * 3 > 6`. -/
theorem not_isChungLuAdmissible_finTwo_const_three :
    Nontrivial (Fin 2) ∧ ¬ IsChungLuAdmissible (fun _ : Fin 2 ↦ (3 : ℝ)) := by
  refine ⟨inferInstance, fun hw ↦ ?_⟩
  have h := hw.2 0 0
  norm_num at h

end Witnesses

end ProbabilityTheory
