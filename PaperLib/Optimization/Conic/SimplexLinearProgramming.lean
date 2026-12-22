module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Sion

/-!
# Simplex Linear Programming Duality, Discrete Kantorovich Programs, and Alternating Best Response

This module develops finite-dimensional linear programming over the standard probability simplex,
its reduction to discrete Kantorovich ambiguity-ball optimization, and convergence and sharpness
theory for alternating best-response min–max sequences:

1. **Standard probability simplex**: `Optimization.probSimplex`, closedness, compactness, convexity,
   nonemptiness for positive dimension, coordinate bounds, standard basis vertices, and concrete
   positive and negative witnesses on `Fin 2`.
2. **Unconditional simplex linear programming strong duality**: inequality-constrained programs
   (`Optimization.simplexLPFeasible`, `Optimization.simplexLPDualFeasible`,
   `Optimization.simplexLPOptVal`, `Optimization.simplexLPDualOptVal`) with primal attainment,
   exact duality gap identity, weak duality, complementary slackness, and unconditional zero-gap
   strong duality (`Optimization.simplexLPOptVal_eq_simplexLPDualOptVal`) proved via Sion's minimax
   theorem (`Mathlib.Topology.Sion`) without any Slater or interiority assumption; plus the
   equality-and-inequality extension (`Optimization.simplexLPEqIneqFeasible`,
   `Optimization.simplexLPEqIneqDualFeasible`, `Optimization.simplexLPEqIneqOptVal`,
   `Optimization.simplexLPEqIneqDualOptVal`) deduced by splitting each equality into two opposing
   inequalities.
3. **Discrete Kantorovich ball LP reformulation and strong duality**:
   `Optimization.discreteKantorovichBall`, `Optimization.kantorovichDualFeasible`, monotonicity in
   the radius, compactness, convexity, weak duality, and strong duality in both the two-variable
   potential form (`Optimization.discreteKantorovich_strong_duality`) and the reduced
   one-dimensional scalar-multiplier form
   (`Optimization.discreteKantorovich_strong_duality_oneDim`).
4. **Alternating best-response min–max sequences and saddle-point sharpness**:
   `Optimization.IsAltMinMaxSeq` paired with Mathlib's `IsSaddlePointOn`, fixed-step saddle-point
   certification (`Optimization.IsAltMinMaxSeq.isSaddlePointOn_of_fixed_step`), unconditional
   min-side inequality at cluster points
   (`Optimization.IsAltMinMaxSeq.right_saddle_of_clusterPoint`), full saddle-point convergence
   under asymptotic regularity
   (`Optimization.IsAltMinMaxSeq.isSaddlePointOn_of_clusterPoint_of_asymptotic_regularity`), and an
   explicit bilinear 2-cycle counterexample showing asymptotic regularity is sharp
   (`Optimization.exists_isAltMinMaxSeq_clusterPoint_not_isSaddlePointOn`).

## Main declarations

- `Optimization.probSimplex`, `Optimization.isClosed_probSimplex`,
  `Optimization.isCompact_probSimplex`, `Optimization.convex_probSimplex`,
  `Optimization.probSimplex_nonempty`, `Optimization.single_mem_probSimplex`,
  `Optimization.probSimplex_le_one`.
- `Optimization.simplexLPFeasible`, `Optimization.simplexLPDualFeasible`,
  `Optimization.simplexLPOptVal`, `Optimization.simplexLPDualOptVal`,
  `Optimization.isCompact_simplexLPFeasible`, `Optimization.convex_simplexLPFeasible`,
  `Optimization.exists_isMaxOn_simplexLP`, `Optimization.simplexLP_weak_duality`,
  `Optimization.simplexLP_complementary_slackness_iff`,
  `Optimization.simplexLPOptVal_eq_simplexLPDualOptVal`.
- `Optimization.simplexLPEqIneqFeasible`, `Optimization.simplexLPEqIneqDualFeasible`,
  `Optimization.simplexLPEqIneqOptVal`, `Optimization.simplexLPEqIneqDualOptVal`,
  `Optimization.simplexLPEqIneqOptVal_eq_simplexLPEqIneqDualOptVal`.
- `Optimization.discreteKantorovichBall`, `Optimization.kantorovichDualFeasible`,
  `Optimization.self_mem_discreteKantorovichBall`,
  `Optimization.discreteKantorovichBall_mono_radius`,
  `Optimization.convex_discreteKantorovichBall`,
  `Optimization.isCompact_discreteKantorovichBall`,
  `Optimization.discreteKantorovich_weak_duality`,
  `Optimization.discreteKantorovich_strong_duality`,
  `Optimization.discreteKantorovich_strong_duality_oneDim`.
- `Optimization.IsAltMinMaxSeq`,
  `Optimization.IsAltMinMaxSeq.isSaddlePointOn_of_fixed_step`,
  `Optimization.IsAltMinMaxSeq.right_saddle_of_clusterPoint`,
  `Optimization.IsAltMinMaxSeq.isSaddlePointOn_of_clusterPoint_of_asymptotic_regularity`,
  `Optimization.exists_isAltMinMaxSeq_clusterPoint_not_isSaddlePointOn`.

## References

* Mengmeng Li, Tobias Sutter, Daniel Kuhn, *Distributionally Robust Optimization with Markovian
  Data*, arXiv:2106.06741 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### 1. Standard Probability Simplex -/

/-- The standard probability simplex in `Fin n → ℝ`: vectors with nonnegative coordinates summing
to `1`. -/
def probSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

theorem probSimplex_def (n : ℕ) :
    probSimplex n = {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1} := rfl

@[simp, grind =]
theorem mem_probSimplex_iff {n : ℕ} {q : Fin n → ℝ} :
    q ∈ probSimplex n ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 := Iff.rfl

/-- Every coordinate of a point in `probSimplex n` is bounded above by `1`. -/
theorem probSimplex_le_one {n : ℕ} {q : Fin n → ℝ} (hq : q ∈ probSimplex n) (i : Fin n) :
    q i ≤ 1 := by
  have hle : q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ ↦ hq.1 j) (Finset.mem_univ i)
  linarith [hq.2]

/-- The standard probability simplex `probSimplex n` is contained in the unit hypercube
`[0, 1]^n`. -/
theorem probSimplex_subset_Icc (n : ℕ) :
    probSimplex n ⊆ Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 1) :=
  fun _ hq ↦ ⟨hq.1, fun i ↦ probSimplex_le_one hq i⟩

/-- The standard probability simplex `probSimplex n` is closed in `Fin n → ℝ`. -/
theorem isClosed_probSimplex (n : ℕ) : IsClosed (probSimplex n) := by
  have h1 : IsClosed {q : Fin n → ℝ | ∀ i, 0 ≤ q i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {q : Fin n → ℝ | ∑ i, q i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
  exact h1.inter h2

/-- The standard probability simplex `probSimplex n` is compact in `Fin n → ℝ`. -/
theorem isCompact_probSimplex (n : ℕ) : IsCompact (probSimplex n) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_probSimplex n) (probSimplex_subset_Icc n)

/-- The standard probability simplex `probSimplex n` is convex. -/
theorem convex_probSimplex (n : ℕ) : Convex ℝ (probSimplex n) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- Every standard basis vector `Pi.single i 1` belongs to `probSimplex n`. -/
theorem single_mem_probSimplex {n : ℕ} (i : Fin n) : Pi.single i (1 : ℝ) ∈ probSimplex n := by
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

/-- The probability simplex `probSimplex n` is nonempty whenever `0 < n`. -/
theorem probSimplex_nonempty {n : ℕ} (hn : 0 < n) : (probSimplex n).Nonempty :=
  ⟨Pi.single ⟨0, hn⟩ 1, single_mem_probSimplex ⟨0, hn⟩⟩

/-- If `probSimplex n` is nonempty, then `0 < n`. -/
theorem pos_of_probSimplex_nonempty {n : ℕ} (hne : (probSimplex n).Nonempty) : 0 < n := by
  rcases hne with ⟨q, hq⟩
  by_contra h
  have h0 : n = 0 := Nat.eq_zero_of_not_pos h
  subst h0
  have hsum := hq.2
  simp at hsum

/-- The zero-dimensional probability simplex is empty. -/
theorem probSimplex_zero : probSimplex 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun q hq ↦
    (Nat.lt_irrefl 0) (pos_of_probSimplex_nonempty ⟨q, hq⟩)

/-- Nontrivial positive witness: `probSimplex 2` is inhabited. -/
theorem exists_mem_probSimplex_fin_two : ∃ q : Fin 2 → ℝ, q ∈ probSimplex 2 :=
  probSimplex_nonempty (by decide)

/-- Nontrivial negative witness: the zero vector does not belong to `probSimplex 2`. -/
theorem exists_not_mem_probSimplex_fin_two : ∃ q : Fin 2 → ℝ, q ∉ probSimplex 2 :=
  ⟨0, fun h ↦ by have hsum := h.2; simp at hsum⟩

/-! ### 2. Unconditional Simplex Linear Programming Strong Duality -/

/-- The primal feasible set of a simplex linear program with inequality constraints
`∑ i, A j i * m i ≤ b j` for `m ∈ probSimplex N`. -/
def simplexLPFeasible {J N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) : Set (Fin N → ℝ) :=
  {m ∈ probSimplex N | ∀ j, ∑ i, A j i * m i ≤ b j}

theorem simplexLPFeasible_def {J N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) :
    simplexLPFeasible A b = {m ∈ probSimplex N | ∀ j, ∑ i, A j i * m i ≤ b j} := rfl

@[simp, grind =]
theorem mem_simplexLPFeasible_iff {J N : ℕ} {A : Fin J → Fin N → ℝ} {b : Fin J → ℝ}
    {m : Fin N → ℝ} :
    m ∈ simplexLPFeasible A b ↔ m ∈ probSimplex N ∧ ∀ j, ∑ i, A j i * m i ≤ b j := Iff.rfl

/-- The dual feasible set of a simplex linear program: pairs `(η, λ) ∈ ℝ × (Fin J → ℝ)` with
`λ ≥ 0` and `c i ≤ η + ∑ j, λ j * A j i` for all `i`. -/
def simplexLPDualFeasible {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ) :
    Set (ℝ × (Fin J → ℝ)) :=
  {p | (∀ j, 0 ≤ p.2 j) ∧ ∀ i, c i ≤ p.1 + ∑ j, p.2 j * A j i}

theorem simplexLPDualFeasible_def {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ) :
    simplexLPDualFeasible c A =
      {p | (∀ j, 0 ≤ p.2 j) ∧ ∀ i, c i ≤ p.1 + ∑ j, p.2 j * A j i} := rfl

@[simp, grind =]
theorem mem_simplexLPDualFeasible_iff {J N : ℕ} {c : Fin N → ℝ} {A : Fin J → Fin N → ℝ}
    {p : ℝ × (Fin J → ℝ)} :
    p ∈ simplexLPDualFeasible c A ↔
      (∀ j, 0 ≤ p.2 j) ∧ ∀ i, c i ≤ p.1 + ∑ j, p.2 j * A j i := Iff.rfl

/-- The primal optimal value of a simplex linear program. -/
noncomputable def simplexLPOptVal {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) : ℝ :=
  sSup ((fun m ↦ ∑ i, m i * c i) '' simplexLPFeasible A b)

theorem simplexLPOptVal_def {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) :
    simplexLPOptVal c A b = sSup ((fun m ↦ ∑ i, m i * c i) '' simplexLPFeasible A b) := rfl

/-- The dual optimal value of a simplex linear program. -/
noncomputable def simplexLPDualOptVal {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) : ℝ :=
  sInf ((fun p : ℝ × (Fin J → ℝ) ↦ p.1 + ∑ j, p.2 j * b j) '' simplexLPDualFeasible c A)

theorem simplexLPDualOptVal_def {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) :
    simplexLPDualOptVal c A b =
      sInf ((fun p : ℝ × (Fin J → ℝ) ↦ p.1 + ∑ j, p.2 j * b j) ''
        simplexLPDualFeasible c A) := rfl

/-- Every feasible point of a simplex linear program lies in the standard probability simplex
`probSimplex N`. -/
theorem simplexLPFeasible_subset_probSimplex {J N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) :
    simplexLPFeasible A b ⊆ probSimplex N :=
  fun _ hm ↦ hm.1

/-- The primal feasible set `simplexLPFeasible A b` is closed. -/
theorem isClosed_simplexLPFeasible {J N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) :
    IsClosed (simplexLPFeasible A b) := by
  have hcon : IsClosed {m : Fin N → ℝ | ∀ j, ∑ i, A j i * m i ≤ b j} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter fun j ↦
      isClosed_le
        (continuous_finsetSum (Finset.univ : Finset (Fin N))
          (f := fun i (m : Fin N → ℝ) ↦ A j i * m i) fun i _ ↦
            continuous_const.mul (continuous_apply i))
        continuous_const
  exact (isClosed_probSimplex N).inter hcon

/-- The primal feasible set `simplexLPFeasible A b` is compact. -/
theorem isCompact_simplexLPFeasible {J N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) :
    IsCompact (simplexLPFeasible A b) :=
  IsCompact.of_isClosed_subset (isCompact_probSimplex N) (isClosed_simplexLPFeasible A b)
    (simplexLPFeasible_subset_probSimplex A b)

/-- The primal feasible set `simplexLPFeasible A b` is convex. -/
theorem convex_simplexLPFeasible {J N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) :
    Convex ℝ (simplexLPFeasible A b) := by
  intro m₁ hm₁ m₂ hm₂ α β hα hβ hαβ
  refine ⟨convex_probSimplex N hm₁.1 hm₂.1 hα hβ hαβ, fun j ↦ ?_⟩
  have hsum : ∑ i, A j i * ((α • m₁ + β • m₂) i) =
      α * (∑ i, A j i * m₁ i) + β * (∑ i, A j i * m₂ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  calc α * (∑ i, A j i * m₁ i) + β * (∑ i, A j i * m₂ i)
      ≤ α * b j + β * b j := add_le_add
        (mul_le_mul_of_nonneg_left (hm₁.2 j) hα) (mul_le_mul_of_nonneg_left (hm₂.2 j) hβ)
    _ = b j := by rw [← add_mul, hαβ, one_mul]

/-- The dual feasible set `simplexLPDualFeasible c A` is always nonempty. -/
theorem simplexLPDualFeasible_nonempty {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ) :
    (simplexLPDualFeasible c A).Nonempty := by
  refine ⟨(∑ k, |c k|, 0), fun _ ↦ le_rfl, fun i ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact (le_abs_self (c i)).trans
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (c k)) (Finset.mem_univ i))

private lemma continuous_linearObj {N : ℕ} (c : Fin N → ℝ) :
    Continuous fun m : Fin N → ℝ ↦ ∑ i, m i * c i :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const

/-- The primal objective image over `simplexLPFeasible A b` is bounded above. -/
theorem bddAbove_image_simplexLPFeasible {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) :
    BddAbove ((fun m ↦ ∑ i, m i * c i) '' simplexLPFeasible A b) :=
  ((isCompact_simplexLPFeasible A b).image (continuous_linearObj c)).bddAbove

/-- **Primal attainment** for simplex linear programming: whenever `simplexLPFeasible A b` is
nonempty, the linear objective attains its maximum on the feasible set. -/
theorem exists_isMaxOn_simplexLP {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (hfeas : (simplexLPFeasible A b).Nonempty) :
    ∃ m ∈ simplexLPFeasible A b,
      IsMaxOn (fun x ↦ ∑ i, x i * c i) (simplexLPFeasible A b) m :=
  (isCompact_simplexLPFeasible A b).exists_isMaxOn hfeas (continuous_linearObj c).continuousOn

/-- At any primal maximizer `m`, the objective value equals `simplexLPOptVal c A b`. -/
theorem IsMaxOn.simplexLPOptVal_eq {J N : ℕ} {c : Fin N → ℝ} {A : Fin J → Fin N → ℝ}
    {b : Fin J → ℝ} {m : Fin N → ℝ} (hm : m ∈ simplexLPFeasible A b)
    (hmax : IsMaxOn (fun x ↦ ∑ i, x i * c i) (simplexLPFeasible A b) m) :
    simplexLPOptVal c A b = ∑ i, m i * c i := by
  rw [simplexLPOptVal_def]
  exact le_antisymm
    (csSup_le ⟨_, ⟨m, hm, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
    (le_csSup (bddAbove_image_simplexLPFeasible c A b) ⟨m, hm, rfl⟩)

/-- Exact algebraic duality-gap identity for any `m ∈ probSimplex N` and dual multiplier pair
`p : ℝ × (Fin J → ℝ)`. -/
theorem simplexLP_duality_gap_identity {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) {m : Fin N → ℝ} (hm : m ∈ probSimplex N) (p : ℝ × (Fin J → ℝ)) :
    (p.1 + ∑ j, p.2 j * b j) - ∑ i, m i * c i =
      (∑ i, m i * (p.1 + (∑ j, p.2 j * A j i) - c i)) +
        ∑ j, p.2 j * (b j - ∑ i, A j i * m i) := by
  have h1 : ∑ i, m i * (p.1 + (∑ j, p.2 j * A j i) - c i) =
      p.1 + (∑ i, ∑ j, m i * (p.2 j * A j i)) - ∑ i, m i * c i := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hm.2, one_mul, Finset.mul_sum]
  have h2 : ∑ j, p.2 j * (b j - ∑ i, A j i * m i) =
      (∑ j, p.2 j * b j) - ∑ j, ∑ i, p.2 j * (A j i * m i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hswap : (∑ i, ∑ j, m i * (p.2 j * A j i)) = ∑ j, ∑ i, p.2 j * (A j i * m i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, hswap]
  ring

/-- **Weak duality** for simplex linear programming: every primal feasible value is bounded above
by every dual feasible value. -/
theorem simplexLP_weak_duality {J N : ℕ} {c : Fin N → ℝ} {A : Fin J → Fin N → ℝ}
    {b : Fin J → ℝ} {m : Fin N → ℝ} {p : ℝ × (Fin J → ℝ)}
    (hm : m ∈ simplexLPFeasible A b) (hp : p ∈ simplexLPDualFeasible c A) :
    ∑ i, m i * c i ≤ p.1 + ∑ j, p.2 j * b j := by
  have hgap := simplexLP_duality_gap_identity c A b hm.1 p
  have h1 : 0 ≤ ∑ i, m i * (p.1 + (∑ j, p.2 j * A j i) - c i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm.1.1 i) (sub_nonneg.mpr (hp.2 i))
  have h2 : 0 ≤ ∑ j, p.2 j * (b j - ∑ i, A j i * m i) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.1 j) (sub_nonneg.mpr (hm.2 j))
  linarith

/-- When `simplexLPFeasible A b` is nonempty, the dual objective image is bounded below. -/
theorem bddBelow_image_simplexLPDualFeasible {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (hfeas : (simplexLPFeasible A b).Nonempty) :
    BddBelow ((fun p : ℝ × (Fin J → ℝ) ↦ p.1 + ∑ j, p.2 j * b j) ''
      simplexLPDualFeasible c A) := by
  rcases hfeas with ⟨m, hm⟩
  exact ⟨∑ i, m i * c i, by rintro _ ⟨p, hp, rfl⟩; exact simplexLP_weak_duality hm hp⟩

/-- **Weak duality for optimal values**: `simplexLPOptVal c A b ≤ simplexLPDualOptVal c A b`
whenever the primal feasible set is nonempty. -/
theorem simplexLPOptVal_le_simplexLPDualOptVal {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (hfeas : (simplexLPFeasible A b).Nonempty) :
    simplexLPOptVal c A b ≤ simplexLPDualOptVal c A b := by
  rw [simplexLPOptVal_def, simplexLPDualOptVal_def]
  refine csSup_le (hfeas.image _) ?_
  rintro _ ⟨m, hm, rfl⟩
  refine le_csInf ((simplexLPDualFeasible_nonempty c A).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact simplexLP_weak_duality hm hp

/-- **Complementary slackness** for simplex linear programming: a primal feasible vector and a
dual feasible pair have equal objective values if and only if both primal and dual slack products
vanish coordinatewise. -/
theorem simplexLP_complementary_slackness_iff {J N : ℕ} {c : Fin N → ℝ} {A : Fin J → Fin N → ℝ}
    {b : Fin J → ℝ} {m : Fin N → ℝ} {p : ℝ × (Fin J → ℝ)}
    (hm : m ∈ simplexLPFeasible A b) (hp : p ∈ simplexLPDualFeasible c A) :
    ∑ i, m i * c i = p.1 + ∑ j, p.2 j * b j ↔
      (∀ i, m i ≠ 0 → c i = p.1 + ∑ j, p.2 j * A j i) ∧
        (∀ j, p.2 j ≠ 0 → ∑ i, A j i * m i = b j) := by
  have h1nn : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ m i * (p.1 + (∑ j, p.2 j * A j i) - c i) :=
    fun i _ ↦ mul_nonneg (hm.1.1 i) (sub_nonneg.mpr (hp.2 i))
  have h2nn : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      0 ≤ p.2 j * (b j - ∑ i, A j i * m i) :=
    fun j _ ↦ mul_nonneg (hp.1 j) (sub_nonneg.mpr (hm.2 j))
  have h1sum : 0 ≤ ∑ i, m i * (p.1 + (∑ j, p.2 j * A j i) - c i) := Finset.sum_nonneg h1nn
  have h2sum : 0 ≤ ∑ j, p.2 j * (b j - ∑ i, A j i * m i) := Finset.sum_nonneg h2nn
  have hgap := simplexLP_duality_gap_identity c A b hm.1 p
  constructor
  · intro heq
    have hz1 : ∑ i, m i * (p.1 + (∑ j, p.2 j * A j i) - c i) = 0 := by linarith
    have hz2 : ∑ j, p.2 j * (b j - ∑ i, A j i * m i) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg h1nn] at hz1
    rw [Finset.sum_eq_zero_iff_of_nonneg h2nn] at hz2
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have := (mul_eq_zero.mp (hz1 i (Finset.mem_univ i))).resolve_left hi; linarith
    · have := (mul_eq_zero.mp (hz2 j (Finset.mem_univ j))).resolve_left hj; linarith
  · rintro ⟨hcs1, hcs2⟩
    have hz1 : ∑ i, m i * (p.1 + (∑ j, p.2 j * A j i) - c i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : m i = 0
        · simp [hi]
        · have : p.1 + (∑ j, p.2 j * A j i) - c i = 0 := by linarith [hcs1 i hi]
          simp [this]
    have hz2 : ∑ j, p.2 j * (b j - ∑ i, A j i * m i) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : p.2 j = 0
        · simp [hj]
        · have : b j - ∑ i, A j i * m i = 0 := by linarith [hcs2 j hj]
          simp [this]
    linarith

/-! #### Sion Minimax Proof of Unconditional Strong Duality -/

private def nonnegCone (J : ℕ) : Set (Fin J → ℝ) := {lam | ∀ j, 0 ≤ lam j}

private lemma convex_nonnegCone (J : ℕ) : Convex ℝ (nonnegCone J) :=
  fun _ hx _ hy _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

private def simplexNegLagrangian {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (m : Fin N → ℝ) (lam : Fin J → ℝ) : ℝ :=
  (∑ j, lam j * ((∑ i, A j i * m i) - b j)) - ∑ i, m i * c i

private lemma simplexNegLagrangian_eq_dual {J N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (m : Fin N → ℝ) (lam : Fin J → ℝ) :
    simplexNegLagrangian c A b m lam =
      (∑ i, m i * ((∑ j, lam j * A j i) - c i)) - ∑ j, lam j * b j := by
  simp only [simplexNegLagrangian, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hswap : (∑ j, ∑ i, lam j * (A j i * m i)) = ∑ i, ∑ j, m i * (lam j * A j i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]
  ring

private lemma continuous_simplexNegLagrangian_left {J N : ℕ} (c : Fin N → ℝ)
    (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) (lam : Fin J → ℝ) :
    Continuous fun m ↦ simplexNegLagrangian c A b m lam := by
  simp only [simplexNegLagrangian]
  exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).sub
      continuous_const)).sub (continuous_linearObj c)

private lemma continuous_simplexNegLagrangian_right {J N : ℕ} (c : Fin N → ℝ)
    (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) (m : Fin N → ℝ) :
    Continuous fun lam ↦ simplexNegLagrangian c A b m lam := by
  simp only [simplexNegLagrangian]
  exact (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const).sub
    continuous_const

private lemma convexOn_simplexNegLagrangian_left {J N : ℕ} (c : Fin N → ℝ)
    (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) (lam : Fin J → ℝ) :
    ConvexOn ℝ (probSimplex N) fun m ↦ simplexNegLagrangian c A b m lam := by
  refine ⟨convex_probSimplex N, fun m₁ _ m₂ _ α β _ _ hαβ ↦ ?_⟩
  have hlin : simplexNegLagrangian c A b (α • m₁ + β • m₂) lam =
      α * simplexNegLagrangian c A b m₁ lam + β * simplexNegLagrangian c A b m₂ lam := by
    simp only [simplexNegLagrangian_eq_dual, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i, (α * m₁ i + β * m₂ i) * ((∑ j, lam j * A j i) - c i) =
        α * (∑ i, m₁ i * ((∑ j, lam j * A j i) - c i)) +
          β * (∑ i, m₂ i * ((∑ j, lam j * A j i) - c i)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, show α = 1 - β by linarith]; ring
  simpa [smul_eq_mul] using le_of_eq hlin

private lemma concaveOn_simplexNegLagrangian_right {J N : ℕ} (c : Fin N → ℝ)
    (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) (m : Fin N → ℝ) :
    ConcaveOn ℝ (nonnegCone J) fun lam ↦ simplexNegLagrangian c A b m lam := by
  refine ⟨convex_nonnegCone J, fun lam₁ _ lam₂ _ α β _ _ hαβ ↦ ?_⟩
  have hlin : simplexNegLagrangian c A b m (α • lam₁ + β • lam₂) =
      α * simplexNegLagrangian c A b m lam₁ + β * simplexNegLagrangian c A b m lam₂ := by
    simp only [simplexNegLagrangian, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j, (α * lam₁ j + β * lam₂ j) * ((∑ i, A j i * m i) - b j) =
        α * (∑ j, lam₁ j * ((∑ i, A j i * m i) - b j)) +
          β * (∑ j, lam₂ j * ((∑ i, A j i * m i) - b j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, show α = 1 - β by linarith]; ring
  simpa [smul_eq_mul] using le_of_eq hlin.symm

private lemma iSup_simplexNegLagrangian_of_mem {J N : ℕ} {c : Fin N → ℝ}
    {A : Fin J → Fin N → ℝ} {b : Fin J → ℝ} {m : Fin N → ℝ} (hm : m ∈ simplexLPFeasible A b) :
    (⨆ lam ∈ nonnegCone J, ((simplexNegLagrangian c A b m lam : ℝ) : EReal)) =
      ((-(∑ i, m i * c i) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iSup₂_of_le (0 : Fin J → ℝ) (fun _ ↦ le_rfl)
    (by simp [simplexNegLagrangian]))
  refine iSup₂_le fun lam hlam ↦ EReal.coe_le_coe_iff.mpr ?_
  have hle : ∑ j, lam j * ((∑ i, A j i * m i) - b j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam j) (sub_nonpos.mpr (hm.2 j))
  simp only [simplexNegLagrangian]; linarith

private lemma iSup_simplexNegLagrangian_of_notMem {J N : ℕ} {c : Fin N → ℝ}
    {A : Fin J → Fin N → ℝ} {b : Fin J → ℝ} {m : Fin N → ℝ}
    (hm : m ∈ probSimplex N) (hnot : m ∉ simplexLPFeasible A b) :
    (⨆ lam ∈ nonnegCone J, ((simplexNegLagrangian c A b m lam : ℝ) : EReal)) = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).2 fun y ↦ ?_
  have hviol : ¬ ∀ j, ∑ i, A j i * m i ≤ b j := fun h ↦ hnot ⟨hm, h⟩
  push Not at hviol
  rcases hviol with ⟨j₀, hj₀⟩
  have hδ : 0 < (∑ i, A j₀ i * m i) - b j₀ := sub_pos.mpr hj₀
  set t : ℝ := max 0 ((y + 1 + ∑ i, m i * c i) / ((∑ i, A j₀ i * m i) - b j₀))
  have ht0 : 0 ≤ t := le_max_left _ _
  let lam : Fin J → ℝ := Pi.single j₀ t
  have hmem : lam ∈ nonnegCone J := fun j ↦ by
    dsimp only [lam]
    by_cases hjj : j = j₀
    · subst hjj; simpa using ht0
    · simp [Pi.single_eq_of_ne hjj]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_)
    (le_iSup₂ (f := fun l _ ↦ ((simplexNegLagrangian c A b m l : ℝ) : EReal)) lam hmem)
  have hsum : ∑ j, lam j * ((∑ i, A j i * m i) - b j) = t * ((∑ i, A j₀ i * m i) - b j₀) := by
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [lam, Pi.single_eq_of_ne hne]) (by simp)]
    simp [lam]
  have hmul : y + 1 + ∑ i, m i * c i ≤ t * ((∑ i, A j₀ i * m i) - b j₀) :=
    (div_le_iff₀ hδ).mp (le_max_right _ _)
  simp only [simplexNegLagrangian, hsum]; linarith

/-- **Unconditional strong duality for simplex linear programs**: whenever `simplexLPFeasible A b`
is nonempty, the primal supremum equals the dual infimum with zero duality gap and without any
Slater or interiority condition. -/
theorem simplexLPOptVal_eq_simplexLPDualOptVal {J N : ℕ} (c : Fin N → ℝ)
    (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) (hfeas : (simplexLPFeasible A b).Nonempty) :
    simplexLPOptVal c A b = simplexLPDualOptVal c A b := by
  refine le_antisymm (simplexLPOptVal_le_simplexLPDualOptVal c A b hfeas) ?_
  have hneX : (probSimplex N).Nonempty := hfeas.mono (simplexLPFeasible_subset_probSimplex A b)
  have hN : 0 < N := pos_of_probSimplex_nonempty hneX
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have key :
      (⨅ m ∈ probSimplex N, ⨆ lam ∈ nonnegCone J,
          ((simplexNegLagrangian c A b m lam : ℝ) : EReal)) =
        ⨆ lam ∈ nonnegCone J, ⨅ m ∈ probSimplex N,
          ((simplexNegLagrangian c A b m lam : ℝ) : EReal) :=
    Sion.minimax' (ne_X := hneX) (cX := convex_probSimplex N) (kX := isCompact_probSimplex N)
      (cY := convex_nonnegCone J)
      (hfy := fun lam _ ↦ (continuous_coe_real_ereal.comp
        (continuous_simplexNegLagrangian_left c A b lam)).lowerSemicontinuous.lowerSemicontinuousOn
        _)
      (hfy' := fun lam _ ↦
        (convexOn_simplexNegLagrangian_left c A b lam).quasiconvexOn.monotone_comp
        (g := Real.toEReal) EReal.coe_strictMono.monotone)
      (hfx := fun m _ ↦ (continuous_coe_real_ereal.comp
        (continuous_simplexNegLagrangian_right c A b m)).upperSemicontinuous.upperSemicontinuousOn
        _)
      (hfx' := fun m _ ↦
        (concaveOn_simplexNegLagrangian_right c A b m).quasiconcaveOn.monotone_comp
        (g := Real.toEReal) EReal.coe_strictMono.monotone)
  have h1 : ((-(simplexLPOptVal c A b) : ℝ) : EReal) ≤
      ⨅ m ∈ probSimplex N, ⨆ lam ∈ nonnegCone J,
        ((simplexNegLagrangian c A b m lam : ℝ) : EReal) := by
    refine le_iInf₂ fun m hm ↦ ?_
    by_cases hmem : m ∈ simplexLPFeasible A b
    · rw [iSup_simplexNegLagrangian_of_mem hmem, EReal.coe_le_coe_iff]
      have hle : ∑ i, m i * c i ≤ simplexLPOptVal c A b :=
        le_csSup (bddAbove_image_simplexLPFeasible c A b) ⟨m, hmem, rfl⟩
      linarith
    · rw [iSup_simplexNegLagrangian_of_notMem hm hmem]; exact le_top
  have h2 : (⨆ lam ∈ nonnegCone J, ⨅ m ∈ probSimplex N,
        ((simplexNegLagrangian c A b m lam : ℝ) : EReal)) ≤
      ((-(simplexLPDualOptVal c A b) : ℝ) : EReal) := by
    refine iSup₂_le fun lam hlam ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Fin N ↦ c i - ∑ j, lam j * A j i
    set η : ℝ := c i₀ - ∑ j, lam j * A j i₀
    have hdual : (η, lam) ∈ simplexLPDualFeasible c A :=
      ⟨hlam, fun i ↦ by linarith [hi₀ i]⟩
    have hval : simplexLPDualOptVal c A b ≤ η + ∑ j, lam j * b j :=
      csInf_le (bddBelow_image_simplexLPDualFeasible c A b hfeas) ⟨(η, lam), hdual, rfl⟩
    let e : Fin N → ℝ := Pi.single i₀ (1 : ℝ)
    refine (iInf₂_le e (single_mem_probSimplex i₀)).trans ?_
    rw [EReal.coe_le_coe_iff, simplexNegLagrangian_eq_dual]
    have hsingle : ∑ i, e i * ((∑ j, lam j * A j i) - c i) = -η := by
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [e, Pi.single_eq_of_ne hne]) (by simp)]
      simp only [e, Pi.single_eq_same, one_mul, η]; ring
    rw [hsingle]; linarith
  rw [key] at h1
  have hneg := EReal.coe_le_coe_iff.mp (h1.trans h2)
  linarith

/-! #### Equality-and-Inequality Simplex Linear Programming Variant -/

/-- The primal feasible set of a simplex linear program with both inequality constraints
`∑ i, A j i * m i ≤ b j` and equality constraints `∑ i, E l i * m i = d l`. -/
def simplexLPEqIneqFeasible {J L N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ)
    (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) : Set (Fin N → ℝ) :=
  {m ∈ probSimplex N | (∀ j, ∑ i, A j i * m i ≤ b j) ∧ ∀ l, ∑ i, E l i * m i = d l}

theorem simplexLPEqIneqFeasible_def {J L N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ)
    (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) :
    simplexLPEqIneqFeasible A b E d =
      {m ∈ probSimplex N | (∀ j, ∑ i, A j i * m i ≤ b j) ∧ ∀ l, ∑ i, E l i * m i = d l} := rfl

@[simp, grind =]
theorem mem_simplexLPEqIneqFeasible_iff {J L N : ℕ} {A : Fin J → Fin N → ℝ} {b : Fin J → ℝ}
    {E : Fin L → Fin N → ℝ} {d : Fin L → ℝ} {m : Fin N → ℝ} :
    m ∈ simplexLPEqIneqFeasible A b E d ↔
      m ∈ probSimplex N ∧ (∀ j, ∑ i, A j i * m i ≤ b j) ∧ ∀ l, ∑ i, E l i * m i = d l := Iff.rfl

/-- The dual feasible set for an equality-and-inequality simplex linear program: triples
`(η, λ, μ)` with `λ ≥ 0`, unrestricted `μ`, and
`c i ≤ η + ∑ j, λ j * A j i + ∑ l, μ l * E l i` for all `i`. -/
def simplexLPEqIneqDualFeasible {J L N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (E : Fin L → Fin N → ℝ) : Set (ℝ × (Fin J → ℝ) × (Fin L → ℝ)) :=
  {p | (∀ j, 0 ≤ p.2.1 j) ∧
    ∀ i, c i ≤ p.1 + (∑ j, p.2.1 j * A j i) + ∑ l, p.2.2 l * E l i}

theorem simplexLPEqIneqDualFeasible_def {J L N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (E : Fin L → Fin N → ℝ) :
    simplexLPEqIneqDualFeasible c A E =
      {p | (∀ j, 0 ≤ p.2.1 j) ∧
        ∀ i, c i ≤ p.1 + (∑ j, p.2.1 j * A j i) + ∑ l, p.2.2 l * E l i} := rfl

@[simp, grind =]
theorem mem_simplexLPEqIneqDualFeasible_iff {J L N : ℕ} {c : Fin N → ℝ}
    {A : Fin J → Fin N → ℝ} {E : Fin L → Fin N → ℝ} {p : ℝ × (Fin J → ℝ) × (Fin L → ℝ)} :
    p ∈ simplexLPEqIneqDualFeasible c A E ↔
      (∀ j, 0 ≤ p.2.1 j) ∧
        ∀ i, c i ≤ p.1 + (∑ j, p.2.1 j * A j i) + ∑ l, p.2.2 l * E l i := Iff.rfl

/-- The primal optimal value of an equality-and-inequality simplex linear program. -/
noncomputable def simplexLPEqIneqOptVal {J L N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) : ℝ :=
  sSup ((fun m ↦ ∑ i, m i * c i) '' simplexLPEqIneqFeasible A b E d)

theorem simplexLPEqIneqOptVal_def {J L N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) :
    simplexLPEqIneqOptVal c A b E d =
      sSup ((fun m ↦ ∑ i, m i * c i) '' simplexLPEqIneqFeasible A b E d) := rfl

/-- The dual optimal value of an equality-and-inequality simplex linear program. -/
noncomputable def simplexLPEqIneqDualOptVal {J L N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) : ℝ :=
  sInf ((fun p : ℝ × (Fin J → ℝ) × (Fin L → ℝ) ↦
    p.1 + (∑ j, p.2.1 j * b j) + ∑ l, p.2.2 l * d l) '' simplexLPEqIneqDualFeasible c A E)

theorem simplexLPEqIneqDualOptVal_def {J L N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) :
    simplexLPEqIneqDualOptVal c A b E d =
      sInf ((fun p : ℝ × (Fin J → ℝ) × (Fin L → ℝ) ↦
        p.1 + (∑ j, p.2.1 j * b j) + ∑ l, p.2.2 l * d l) ''
          simplexLPEqIneqDualFeasible c A E) := rfl

private def stackEqIneqA {J L N : ℕ} (A : Fin J → Fin N → ℝ) (E : Fin L → Fin N → ℝ) :
    Fin (J + (L + L)) → Fin N → ℝ :=
  fun k i ↦ Fin.addCases (fun j ↦ A j i) (Fin.addCases (fun l ↦ E l i) (fun l ↦ -E l i)) k

private def stackEqIneqB {J L : ℕ} (b : Fin J → ℝ) (d : Fin L → ℝ) :
    Fin (J + (L + L)) → ℝ :=
  Fin.addCases b (Fin.addCases d (fun l ↦ -d l))

private lemma sum_stackEqIneq_mul {J L : ℕ} (lam' : Fin (J + (L + L)) → ℝ)
    (f : Fin J → ℝ) (g : Fin L → ℝ) :
    ∑ k, lam' k * Fin.addCases f (Fin.addCases g (fun l ↦ -g l)) k =
      (∑ j, lam' (Fin.castAdd (L + L) j) * f j) +
        ∑ l, (lam' (Fin.natAdd J (Fin.castAdd L l)) - lam' (Fin.natAdd J (Fin.natAdd L l))) *
          g l := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma simplexLPEqIneqFeasible_eq_stack {J L N : ℕ} (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) :
    simplexLPEqIneqFeasible A b E d =
      simplexLPFeasible (stackEqIneqA A E) (stackEqIneqB b d) := by
  ext m
  simp only [mem_simplexLPEqIneqFeasible_iff, mem_simplexLPFeasible_iff,
    stackEqIneqA, stackEqIneqB]
  constructor
  · rintro ⟨hm, hA, hE⟩
    refine ⟨hm, fun k ↦ Fin.addCases (fun j ↦ ?_)
      (Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_)) k⟩
    · simpa only [Fin.addCases_left] using hA j
    · simpa only [Fin.addCases_right, Fin.addCases_left] using (hE l).le
    · simp only [Fin.addCases_right, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact (hE l).ge
  · rintro ⟨hm, hstack⟩
    refine ⟨hm, fun j ↦ by simpa only [Fin.addCases_left] using hstack (Fin.castAdd (L + L) j),
      fun l ↦ le_antisymm
        (by simpa only [Fin.addCases_right, Fin.addCases_left] using
          hstack (Fin.natAdd J (Fin.castAdd L l))) ?_⟩
    have hneg := hstack (Fin.natAdd J (Fin.natAdd L l))
    simp only [Fin.addCases_right, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
    exact hneg

private lemma simplexLPEqIneqDualImage_eq_stack {J L N : ℕ} (c : Fin N → ℝ)
    (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) :
    ((fun p : ℝ × (Fin J → ℝ) × (Fin L → ℝ) ↦
        p.1 + (∑ j, p.2.1 j * b j) + ∑ l, p.2.2 l * d l) '' simplexLPEqIneqDualFeasible c A E) =
      ((fun p : ℝ × (Fin (J + (L + L)) → ℝ) ↦
        p.1 + ∑ k, p.2 k * stackEqIneqB b d k) ''
          simplexLPDualFeasible c (stackEqIneqA A E)) := by
  ext v
  constructor
  · rintro ⟨⟨η, lam, μ⟩, ⟨hlam, hci⟩, rfl⟩
    let lam' : Fin (J + (L + L)) → ℝ :=
      Fin.addCases lam (Fin.addCases (fun l ↦ max (μ l) 0) (fun l ↦ max (-μ l) 0))
    have hsplit : ∀ l, max (μ l) 0 - max (-μ l) 0 = μ l := fun l ↦ by
      rcases le_total 0 (μ l) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hlam' : ∀ k, 0 ≤ lam' k := fun k ↦
      Fin.addCases (fun j ↦ by simpa only [lam', Fin.addCases_left] using hlam j)
        (Fin.addCases
          (fun l ↦ by
            simp only [lam', Fin.addCases_right, Fin.addCases_left]; exact le_max_right _ _)
          (fun l ↦ by
            simp only [lam', Fin.addCases_right]; exact le_max_right _ _)) k
    have hsum : ∀ (f : Fin J → ℝ) (g : Fin L → ℝ),
        ∑ k, lam' k * Fin.addCases f (Fin.addCases g (fun l ↦ -g l)) k =
          (∑ j, lam j * f j) + ∑ l, μ l * g l := fun f g ↦ by
      rw [sum_stackEqIneq_mul]
      simp only [lam', Fin.addCases_left, Fin.addCases_right, hsplit]
    refine ⟨(η, lam'), ⟨hlam', fun i ↦ ?_⟩, ?_⟩
    · have hA := hsum (fun j ↦ A j i) (fun l ↦ E l i)
      change c i ≤ η + ∑ k, lam' k *
        Fin.addCases (fun j ↦ A j i) (Fin.addCases (fun l ↦ E l i) (fun l ↦ -E l i)) k
      rw [hA]; linarith [hci i]
    · dsimp only
      rw [show ∑ k, lam' k * stackEqIneqB b d k = (∑ j, lam j * b j) + ∑ l, μ l * d l from
        hsum b d]
      ring
  · rintro ⟨⟨η, lam'⟩, ⟨hlam', hci⟩, rfl⟩
    let lam : Fin J → ℝ := fun j ↦ lam' (Fin.castAdd (L + L) j)
    let μ : Fin L → ℝ := fun l ↦
      lam' (Fin.natAdd J (Fin.castAdd L l)) - lam' (Fin.natAdd J (Fin.natAdd L l))
    refine ⟨(η, lam, μ), ⟨fun j ↦ hlam' _, fun i ↦ ?_⟩, ?_⟩
    · have hi := hci i
      have hA := sum_stackEqIneq_mul lam' (fun j ↦ A j i) (fun l ↦ E l i)
      dsimp only [stackEqIneqA] at hi
      rw [hA] at hi; linarith
    · dsimp only
      rw [show ∑ k, lam' k * stackEqIneqB b d k = (∑ j, lam j * b j) + ∑ l, μ l * d l from
        sum_stackEqIneq_mul lam' b d]
      ring

/-- The feasible set `simplexLPEqIneqFeasible A b E d` is compact. -/
theorem isCompact_simplexLPEqIneqFeasible {J L N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ)
    (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) :
    IsCompact (simplexLPEqIneqFeasible A b E d) := by
  rw [simplexLPEqIneqFeasible_eq_stack]; exact isCompact_simplexLPFeasible _ _

/-- The feasible set `simplexLPEqIneqFeasible A b E d` is convex. -/
theorem convex_simplexLPEqIneqFeasible {J L N : ℕ} (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ)
    (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ) :
    Convex ℝ (simplexLPEqIneqFeasible A b E d) := by
  rw [simplexLPEqIneqFeasible_eq_stack]; exact convex_simplexLPFeasible _ _

/-- **Primal attainment** for equality-and-inequality simplex linear programming. -/
theorem exists_isMaxOn_simplexLPEqIneq {J L N : ℕ} (c : Fin N → ℝ) (A : Fin J → Fin N → ℝ)
    (b : Fin J → ℝ) (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ)
    (hfeas : (simplexLPEqIneqFeasible A b E d).Nonempty) :
    ∃ m ∈ simplexLPEqIneqFeasible A b E d,
      IsMaxOn (fun x ↦ ∑ i, x i * c i) (simplexLPEqIneqFeasible A b E d) m :=
  (isCompact_simplexLPEqIneqFeasible A b E d).exists_isMaxOn hfeas
    (continuous_linearObj c).continuousOn

/-- **Weak duality** for equality-and-inequality simplex linear programming. -/
theorem simplexLPEqIneq_weak_duality {J L N : ℕ} {c : Fin N → ℝ} {A : Fin J → Fin N → ℝ}
    {b : Fin J → ℝ} {E : Fin L → Fin N → ℝ} {d : Fin L → ℝ}
    {m : Fin N → ℝ} {p : ℝ × (Fin J → ℝ) × (Fin L → ℝ)}
    (hm : m ∈ simplexLPEqIneqFeasible A b E d) (hp : p ∈ simplexLPEqIneqDualFeasible c A E) :
    ∑ i, m i * c i ≤ p.1 + (∑ j, p.2.1 j * b j) + ∑ l, p.2.2 l * d l := by
  have h1 : ∑ i, m i * c i ≤
      ∑ i, m i * (p.1 + (∑ j, p.2.1 j * A j i) + ∑ l, p.2.2 l * E l i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp.2 i) (hm.1.1 i)
  have hexp : ∑ i, m i * (p.1 + (∑ j, p.2.1 j * A j i) + ∑ l, p.2.2 l * E l i) =
      p.1 + (∑ j, p.2.1 j * ∑ i, A j i * m i) + ∑ l, p.2.2 l * ∑ i, E l i * m i := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm.1.2, one_mul, Finset.mul_sum]
    have hA : (∑ i, ∑ j, m i * (p.2.1 j * A j i)) = ∑ j, ∑ i, p.2.1 j * (A j i * m i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hE : (∑ i, ∑ l, m i * (p.2.2 l * E l i)) = ∑ l, ∑ i, p.2.2 l * (E l i * m i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hA, hE]
  have hA_le : ∑ j, p.2.1 j * ∑ i, A j i * m i ≤ ∑ j, p.2.1 j * b j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hm.2.1 j) (hp.1 j)
  have hE_eq : ∑ l, p.2.2 l * ∑ i, E l i * m i = ∑ l, p.2.2 l * d l :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hm.2.2 l]
  linarith

/-- **Unconditional strong duality for equality-and-inequality simplex linear programs**: deduced
from `simplexLPOptVal_eq_simplexLPDualOptVal` by splitting each equality into two opposing
inequalities. -/
theorem simplexLPEqIneqOptVal_eq_simplexLPEqIneqDualOptVal {J L N : ℕ} (c : Fin N → ℝ)
    (A : Fin J → Fin N → ℝ) (b : Fin J → ℝ) (E : Fin L → Fin N → ℝ) (d : Fin L → ℝ)
    (hfeas : (simplexLPEqIneqFeasible A b E d).Nonempty) :
    simplexLPEqIneqOptVal c A b E d = simplexLPEqIneqDualOptVal c A b E d := by
  rw [simplexLPEqIneqOptVal_def, simplexLPEqIneqDualOptVal_def,
    simplexLPEqIneqFeasible_eq_stack, simplexLPEqIneqDualImage_eq_stack]
  rw [simplexLPEqIneqFeasible_eq_stack] at hfeas
  exact simplexLPOptVal_eq_simplexLPDualOptVal c (stackEqIneqA A E) (stackEqIneqB b d) hfeas

/-! ### 3. Discrete Kantorovich Ball LP Reformulation and Strong Duality -/

/-- The discrete Kantorovich ambiguity ball of radius `r` centered at `p` under ground cost `d`:
probability distributions `q ∈ probSimplex V` admitting a nonnegative transport coupling `π` with
column marginals `p`, row marginals `q`, and total transport cost at most `r`. -/
def discreteKantorovichBall {V : ℕ} (d : Fin V → Fin V → ℝ) (p : Fin V → ℝ) (r : ℝ) :
    Set (Fin V → ℝ) :=
  {q ∈ probSimplex V | ∃ π : Fin V → Fin V → ℝ,
    (∀ i j, 0 ≤ π i j) ∧ (∀ j, ∑ i, π i j = p j) ∧ (∀ i, ∑ j, π i j = q i) ∧
      ∑ i, ∑ j, d i j * π i j ≤ r}

theorem discreteKantorovichBall_def {V : ℕ} (d : Fin V → Fin V → ℝ) (p : Fin V → ℝ) (r : ℝ) :
    discreteKantorovichBall d p r =
      {q ∈ probSimplex V | ∃ π : Fin V → Fin V → ℝ,
        (∀ i j, 0 ≤ π i j) ∧ (∀ j, ∑ i, π i j = p j) ∧ (∀ i, ∑ j, π i j = q i) ∧
          ∑ i, ∑ j, d i j * π i j ≤ r} := rfl

@[simp, grind =]
theorem mem_discreteKantorovichBall_iff {V : ℕ} {d : Fin V → Fin V → ℝ} {p : Fin V → ℝ} {r : ℝ}
    {q : Fin V → ℝ} :
    q ∈ discreteKantorovichBall d p r ↔
      q ∈ probSimplex V ∧ ∃ π : Fin V → Fin V → ℝ,
        (∀ i j, 0 ≤ π i j) ∧ (∀ j, ∑ i, π i j = p j) ∧ (∀ i, ∑ j, π i j = q i) ∧
          ∑ i, ∑ j, d i j * π i j ≤ r := Iff.rfl

/-- The center `p` belongs to `discreteKantorovichBall d p r` whenever `p ∈ probSimplex V`,
`d i i = 0` for all `i`, and `0 ≤ r`. -/
theorem self_mem_discreteKantorovichBall {V : ℕ} {d : Fin V → Fin V → ℝ} {p : Fin V → ℝ} {r : ℝ}
    (hp : p ∈ probSimplex V) (hd : ∀ i, d i i = 0) (hr : 0 ≤ r) :
    p ∈ discreteKantorovichBall d p r := by
  refine ⟨hp, fun i j ↦ if i = j then p i else 0, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hp.1 i
    · exact le_rfl
  · rw [Finset.sum_eq_single j (fun i _ hne ↦ by simp [hne]) (by simp)]; simp
  · rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [Ne.symm hne]) (by simp)]; simp
  · have hzero : ∑ i, ∑ j, d i j * (if i = j then p i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [Ne.symm hne]) (by simp)]
        simp [hd i]
    linarith

/-- The discrete Kantorovich ball is monotone in its radius `r`. -/
theorem discreteKantorovichBall_mono_radius {V : ℕ} (d : Fin V → Fin V → ℝ) (p : Fin V → ℝ)
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    discreteKantorovichBall d p r₁ ⊆ discreteKantorovichBall d p r₂ := by
  rintro q ⟨hq, π, hnn, hcol, hrow, hcost⟩
  exact ⟨hq, π, hnn, hcol, hrow, hcost.trans h⟩

private def kantCostA {V : ℕ} (d : Fin V → Fin V → ℝ) : Fin 1 → Fin (V * V) → ℝ :=
  fun _ k ↦ d (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private def kantMargE {V : ℕ} : Fin V → Fin (V * V) → ℝ :=
  fun l k ↦ if (finProdFinEquiv.symm k).2 = l then 1 else 0

private def kantRowMap {V : ℕ} : (Fin (V * V) → ℝ) → (Fin V → ℝ) :=
  fun m i ↦ ∑ j, m (finProdFinEquiv (i, j))

private lemma sum_finProd_eq {V : ℕ} (f : Fin V × Fin V → ℝ) :
    (∑ k : Fin (V * V), f (finProdFinEquiv.symm k)) = ∑ i : Fin V, ∑ j : Fin V, f (i, j) := by
  rw [← Fintype.sum_prod_type]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ ↦ rfl)

private lemma sum_finProd_apply {V : ℕ} (f : Fin (V * V) → ℝ) :
    (∑ i : Fin V, ∑ j : Fin V, f (finProdFinEquiv (i, j))) = ∑ k : Fin (V * V), f k := by
  rw [← Fintype.sum_prod_type (f := fun x : Fin V × Fin V ↦ f (finProdFinEquiv x))]
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun _ ↦ rfl)

private lemma sum_kantMargE {V : ℕ} (μ : Fin V → ℝ) (k : Fin (V * V)) :
    ∑ l : Fin V, μ l * kantMargE l k = μ (finProdFinEquiv.symm k).2 := by
  rw [Finset.sum_eq_single (finProdFinEquiv.symm k).2
    (fun l _ hne ↦ by
      dsimp only [kantMargE]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero])
    (by simp)]
  simp [kantMargE]

private lemma discreteKantorovichBall_eq_image {V : ℕ} (d : Fin V → Fin V → ℝ)
    {p : Fin V → ℝ} (hp : p ∈ probSimplex V) (r : ℝ) :
    discreteKantorovichBall d p r =
      kantRowMap '' simplexLPEqIneqFeasible (kantCostA d) (fun _ ↦ r) kantMargE p := by
  ext q
  constructor
  · rintro ⟨_, π, hnn, hcol, hrow, hcost⟩
    let m : Fin (V * V) → ℝ := fun k ↦ π (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    refine ⟨m, ⟨⟨fun k ↦ hnn _ _, ?_⟩, fun _ ↦ ?_, fun l ↦ ?_⟩, ?_⟩
    · calc ∑ k, m k = ∑ i, ∑ j, π i j := sum_finProd_eq (fun x ↦ π x.1 x.2)
        _ = ∑ j, ∑ i, π i j := Finset.sum_comm
        _ = ∑ j, p j := Finset.sum_congr rfl fun j _ ↦ hcol j
        _ = 1 := hp.2
    · exact (sum_finProd_eq (fun x ↦ d x.1 x.2 * π x.1 x.2)).trans_le hcost
    · calc ∑ k, kantMargE l k * m k
          = ∑ i, ∑ j, (if j = l then (1 : ℝ) else 0) * π i j :=
            sum_finProd_eq (fun x ↦ (if x.2 = l then (1 : ℝ) else 0) * π x.1 x.2)
        _ = ∑ i, π i l := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_eq_single l (fun j _ hne ↦ by simp [hne]) (by simp)]; simp
        _ = p l := hcol l
    · ext i
      simp only [kantRowMap, m, Equiv.symm_apply_apply]
      exact hrow i
  · rintro ⟨m, ⟨hm, hcost, hmarg⟩, rfl⟩
    let π : Fin V → Fin V → ℝ := fun i j ↦ m (finProdFinEquiv (i, j))
    have hcol : ∀ j, ∑ i, π i j = p j := fun j ↦ by
      calc ∑ i, π i j
          = ∑ i, ∑ j', (if j' = j then (1 : ℝ) else 0) * π i j' :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [hne]) (by simp)]; simp
        _ = ∑ k, kantMargE j k * m k := by
            have h := sum_finProd_apply (V := V) (fun k ↦ kantMargE j k * m k)
            simpa [kantMargE, π] using h
        _ = p j := hmarg j
    have hq_mem : kantRowMap m ∈ probSimplex V := by
      refine ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ hm.1 _, ?_⟩
      calc ∑ i, kantRowMap m i = ∑ j, ∑ i, π i j := Finset.sum_comm
        _ = ∑ j, p j := Finset.sum_congr rfl fun j _ ↦ hcol j
        _ = 1 := hp.2
    have hcost' : ∑ i, ∑ j, d i j * π i j ≤ r := by
      have h := sum_finProd_apply (V := V) (fun k ↦ kantCostA d 0 k * m k)
      have h' : ∑ i, ∑ j, d i j * π i j = ∑ k, kantCostA d 0 k * m k := by
        simpa [kantCostA, π] using h
      exact h'.trans_le (hcost 0)
    exact ⟨hq_mem, π, fun i j ↦ hm.1 _, hcol, fun _ ↦ rfl, hcost'⟩

private lemma center_mem_probSimplex_of_mem_ball {V : ℕ} {d : Fin V → Fin V → ℝ}
    {p q : Fin V → ℝ} {r : ℝ} (hq : q ∈ discreteKantorovichBall d p r) :
    p ∈ probSimplex V := by
  rcases hq with ⟨hq_mem, π, hnn, hcol, hrow, _⟩
  refine ⟨fun j ↦ by rw [← hcol j]; exact Finset.sum_nonneg fun i _ ↦ hnn i j, ?_⟩
  calc ∑ j, p j = ∑ j, ∑ i, π i j := Finset.sum_congr rfl fun j _ ↦ (hcol j).symm
    _ = ∑ i, ∑ j, π i j := Finset.sum_comm
    _ = ∑ i, q i := Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = 1 := hq_mem.2

/-- The discrete Kantorovich ball `discreteKantorovichBall d p r` is convex. -/
theorem convex_discreteKantorovichBall {V : ℕ} (d : Fin V → Fin V → ℝ) (p : Fin V → ℝ) (r : ℝ) :
    Convex ℝ (discreteKantorovichBall d p r) := by
  intro q₁ hq₁ q₂ hq₂ α β hα hβ hαβ
  rcases hq₁ with ⟨hq₁_mem, π₁, hnn₁, hcol₁, hrow₁, hcost₁⟩
  rcases hq₂ with ⟨hq₂_mem, π₂, hnn₂, hcol₂, hrow₂, hcost₂⟩
  refine ⟨convex_probSimplex V hq₁_mem hq₂_mem hα hβ hαβ,
    fun i j ↦ α * π₁ i j + β * π₂ i j,
    fun i j ↦ add_nonneg (mul_nonneg hα (hnn₁ i j)) (mul_nonneg hβ (hnn₂ i j)),
    fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcol₁ j, hcol₂ j]
    rw [← add_mul, hαβ, one_mul]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hrow₁ i, hrow₂ i,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have hsum : ∑ i, ∑ j, d i j * (α * π₁ i j + β * π₂ i j) =
        α * (∑ i, ∑ j, d i j * π₁ i j) + β * (∑ i, ∑ j, d i j * π₂ i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    calc α * (∑ i, ∑ j, d i j * π₁ i j) + β * (∑ i, ∑ j, d i j * π₂ i j)
        ≤ α * r + β * r := add_le_add
          (mul_le_mul_of_nonneg_left hcost₁ hα) (mul_le_mul_of_nonneg_left hcost₂ hβ)
      _ = r := by rw [← add_mul, hαβ, one_mul]

/-- The discrete Kantorovich ball `discreteKantorovichBall d p r` is compact. -/
theorem isCompact_discreteKantorovichBall {V : ℕ} (d : Fin V → Fin V → ℝ) (p : Fin V → ℝ)
    (r : ℝ) : IsCompact (discreteKantorovichBall d p r) := by
  by_cases hp : p ∈ probSimplex V
  · rw [discreteKantorovichBall_eq_image d hp r]
    have hcont : Continuous (kantRowMap (V := V)) :=
      continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ continuous_apply _
    exact (isCompact_simplexLPEqIneqFeasible _ _ _ _).image hcont
  · have hempty : discreteKantorovichBall d p r = ∅ :=
      Set.eq_empty_of_forall_notMem fun q hq ↦ hp (center_mem_probSimplex_of_mem_ball hq)
    rw [hempty]; exact isCompact_empty

/-- The dual feasible set for worst-case linear expectation over a discrete Kantorovich ball:
pairs `(λ, u) ∈ ℝ × (Fin V → ℝ)` with `0 ≤ λ` and `g i - λ * d i j ≤ u j` for all `i, j`. -/
def kantorovichDualFeasible {V : ℕ} (d : Fin V → Fin V → ℝ) (g : Fin V → ℝ) :
    Set (ℝ × (Fin V → ℝ)) :=
  {u | 0 ≤ u.1 ∧ ∀ i j, g i - u.1 * d i j ≤ u.2 j}

theorem kantorovichDualFeasible_def {V : ℕ} (d : Fin V → Fin V → ℝ) (g : Fin V → ℝ) :
    kantorovichDualFeasible d g = {u | 0 ≤ u.1 ∧ ∀ i j, g i - u.1 * d i j ≤ u.2 j} := rfl

@[simp, grind =]
theorem mem_kantorovichDualFeasible_iff {V : ℕ} {d : Fin V → Fin V → ℝ} {g : Fin V → ℝ}
    {u : ℝ × (Fin V → ℝ)} :
    u ∈ kantorovichDualFeasible d g ↔ 0 ≤ u.1 ∧ ∀ i j, g i - u.1 * d i j ≤ u.2 j := Iff.rfl

/-- **Weak duality** for worst-case linear expectation over a discrete Kantorovich ball. -/
theorem discreteKantorovich_weak_duality {V : ℕ} {d : Fin V → Fin V → ℝ} {p : Fin V → ℝ} {r : ℝ}
    {g : Fin V → ℝ} {q : Fin V → ℝ} {u : ℝ × (Fin V → ℝ)}
    (hq : q ∈ discreteKantorovichBall d p r) (hu : u ∈ kantorovichDualFeasible d g) :
    ∑ i, q i * g i ≤ u.1 * r + ∑ j, p j * u.2 j := by
  rcases hq with ⟨_, π, hnn, hcol, hrow, hcost⟩
  have hq_sum : ∑ i, q i * g i = ∑ i, ∑ j, π i j * g i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← hrow i, Finset.sum_mul]
  have hle : ∑ i, ∑ j, π i j * g i ≤ ∑ i, ∑ j, π i j * (u.2 j + u.1 * d i j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (by linarith [hu.2 i j]) (hnn i j)
  have hexp : ∑ i, ∑ j, π i j * (u.2 j + u.1 * d i j) =
      (∑ j, p j * u.2 j) + u.1 * (∑ i, ∑ j, d i j * π i j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i, ∑ j, π i j * u.2 j) = ∑ j, p j * u.2 j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hcol j]
    have h2 : (∑ i, ∑ j, π i j * (u.1 * d i j)) = u.1 * ∑ i, ∑ j, d i j * π i j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
  have hrcost : u.1 * (∑ i, ∑ j, d i j * π i j) ≤ u.1 * r :=
    mul_le_mul_of_nonneg_left hcost hu.1
  linarith

/-- **Strong duality for discrete Kantorovich balls (two-variable potential form)**: whenever
`p ∈ probSimplex V`, `d i i = 0` for all `i`, and `0 ≤ r`, the worst-case linear expectation over
`discreteKantorovichBall d p r` equals the infimum over `kantorovichDualFeasible d g`. -/
theorem discreteKantorovich_strong_duality {V : ℕ} (d : Fin V → Fin V → ℝ) (p : Fin V → ℝ)
    (r : ℝ) (g : Fin V → ℝ) (hp : p ∈ probSimplex V) (hd : ∀ i, d i i = 0) (hr : 0 ≤ r) :
    sSup ((fun q ↦ ∑ i, q i * g i) '' discreteKantorovichBall d p r) =
      sInf ((fun u : ℝ × (Fin V → ℝ) ↦ u.1 * r + ∑ j, p j * u.2 j) ''
        kantorovichDualFeasible d g) := by
  let c : Fin (V * V) → ℝ := fun k ↦ g (finProdFinEquiv.symm k).1
  have hprimal : ((fun q ↦ ∑ i, q i * g i) '' discreteKantorovichBall d p r) =
      ((fun m ↦ ∑ k, m k * c k) ''
        simplexLPEqIneqFeasible (kantCostA d) (fun _ ↦ r) kantMargE p) := by
    rw [discreteKantorovichBall_eq_image d hp r, ← Set.image_comp]
    refine Set.image_congr fun m _ ↦ ?_
    simp only [Function.comp_apply, kantRowMap, c]
    calc ∑ i, (∑ j, m (finProdFinEquiv (i, j))) * g i
        = ∑ i, ∑ j, m (finProdFinEquiv (i, j)) * g i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      _ = ∑ k, m k * g (finProdFinEquiv.symm k).1 := by
          have h := sum_finProd_apply (V := V) (fun k ↦ m k * g (finProdFinEquiv.symm k).1)
          simpa using h
  have hdual : ((fun u : ℝ × (Fin V → ℝ) ↦ u.1 * r + ∑ j, p j * u.2 j) ''
        kantorovichDualFeasible d g) =
      ((fun w : ℝ × (Fin 1 → ℝ) × (Fin V → ℝ) ↦
        w.1 + (∑ j, w.2.1 j * (fun _ : Fin 1 ↦ r) j) + ∑ l, w.2.2 l * p l) ''
          simplexLPEqIneqDualFeasible c (kantCostA d) kantMargE) := by
    ext v
    constructor
    · rintro ⟨⟨lam, u⟩, ⟨hlam, hgu⟩, rfl⟩
      refine ⟨(0, fun _ ↦ lam, u), ⟨fun _ ↦ hlam, fun k ↦ ?_⟩, ?_⟩
      · simp only [c, kantCostA, Fin.sum_univ_one, sum_kantMargE, zero_add]
        linarith [hgu (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2]
      · simp only [Fin.sum_univ_one, zero_add]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm (u j) (p j)
    · rintro ⟨⟨η, lam, μ⟩, ⟨hlam, hci⟩, rfl⟩
      refine ⟨(lam 0, fun j ↦ η + μ j), ⟨hlam 0, fun i j ↦ ?_⟩, ?_⟩
      · have hk := hci (finProdFinEquiv (i, j))
        simp only [c, kantCostA, sum_kantMargE, Equiv.symm_apply_apply, Fin.sum_univ_one] at hk
        linarith
      · have hsum : ∑ j, p j * (η + μ j) = η + ∑ j, μ j * p j := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm (p j) (μ j)
        simp only [Fin.sum_univ_one, hsum]; ring
  have hball_ne : (discreteKantorovichBall d p r).Nonempty :=
    ⟨p, self_mem_discreteKantorovichBall hp hd hr⟩
  have hfeas_ne : (simplexLPEqIneqFeasible (kantCostA d) (fun _ ↦ r) kantMargE p).Nonempty := by
    rw [discreteKantorovichBall_eq_image d hp r] at hball_ne
    rcases hball_ne with ⟨_, m, hm, rfl⟩
    exact ⟨m, hm⟩
  rw [hprimal, hdual]
  exact simplexLPEqIneqOptVal_eq_simplexLPEqIneqDualOptVal c (kantCostA d) (fun _ ↦ r)
    kantMargE p hfeas_ne

/-- **Strong duality for discrete Kantorovich balls (reduced one-dimensional dual form)**: the
dual infimum collapses to a single nonnegative multiplier `λ ≥ 0` by taking the pointwise supremum
of `g i - λ * d i j` over `i`. -/
theorem discreteKantorovich_strong_duality_oneDim {V : ℕ} (d : Fin V → Fin V → ℝ) (p : Fin V → ℝ)
    (r : ℝ) (g : Fin V → ℝ) (hp : p ∈ probSimplex V) (hd : ∀ i, d i i = 0) (hr : 0 ≤ r) :
    sSup ((fun q ↦ ∑ i, q i * g i) '' discreteKantorovichBall d p r) =
      sInf ((fun lam : ℝ ↦
        lam * r + ∑ j, p j * sSup (Set.range fun i ↦ g i - lam * d i j)) '' Set.Ici (0 : ℝ)) := by
  have hV : 0 < V := pos_of_probSimplex_nonempty ⟨p, hp⟩
  have : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
  rw [discreteKantorovich_strong_duality d p r g hp hd hr]
  have hp_ball : p ∈ discreteKantorovichBall d p r := self_mem_discreteKantorovichBall hp hd hr
  have hbdd2 : BddBelow ((fun u : ℝ × (Fin V → ℝ) ↦ u.1 * r + ∑ j, p j * u.2 j) ''
      kantorovichDualFeasible d g) :=
    ⟨∑ i, p i * g i, by rintro _ ⟨u, hu, rfl⟩; exact discreteKantorovich_weak_duality hp_ball hu⟩
  have hbdd1 : BddBelow ((fun lam : ℝ ↦
      lam * r + ∑ j, p j * sSup (Set.range fun i ↦ g i - lam * d i j)) '' Set.Ici (0 : ℝ)) :=
    ⟨∑ i, p i * g i, by
      rintro _ ⟨lam, hlam, rfl⟩
      exact discreteKantorovich_weak_duality
        (u := (lam, fun j ↦ sSup (Set.range fun i ↦ g i - lam * d i j))) hp_ball
        ⟨Set.mem_Ici.mp hlam, fun i j ↦ le_csSup (Set.toFinite _).bddAbove ⟨i, rfl⟩⟩⟩
  have hne2 : (kantorovichDualFeasible d g).Nonempty :=
    ⟨(0, fun j ↦ sSup (Set.range fun i ↦ g i - 0 * d i j)), le_rfl,
      fun i j ↦ le_csSup (Set.toFinite _).bddAbove ⟨i, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.nonempty_Ici.image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    refine csInf_le hbdd2 ⟨(lam, fun j ↦ sSup (Set.range fun i ↦ g i - lam * d i j)),
      ⟨Set.mem_Ici.mp hlam, fun i j ↦ le_csSup (Set.toFinite _).bddAbove ⟨i, rfl⟩⟩, rfl⟩
  · refine le_csInf (hne2.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine (csInf_le hbdd1 ⟨u.1, Set.mem_Ici.mpr hu.1, rfl⟩).trans ?_
    refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
    refine mul_le_mul_of_nonneg_left (csSup_le (Set.range_nonempty _) ?_) (hp.1 j)
    rintro _ ⟨i, rfl⟩; exact hu.2 i j

/-- Nontrivial positive witness: on `Fin 2`, a Dirac distribution lies in its own Kantorovich ball
of radius `0` under the discrete indicator cost. -/
theorem exists_mem_discreteKantorovichBall_fin_two :
    ∃ (d : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ) (r : ℝ),
      q ∈ discreteKantorovichBall d p r :=
  ⟨fun i j ↦ if i = j then 0 else 1, Pi.single 0 1, Pi.single 0 1, 0,
    self_mem_discreteKantorovichBall (single_mem_probSimplex 0) (fun i ↦ by simp) le_rfl⟩

/-- Nontrivial negative witness: on `Fin 2`, a Kantorovich ball of strictly negative radius is
empty under the zero cost. -/
theorem exists_not_mem_discreteKantorovichBall_fin_two :
    ∃ (d : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ) (r : ℝ),
      q ∉ discreteKantorovichBall d p r := by
  refine ⟨fun _ _ ↦ 0, Pi.single 0 1, Pi.single 0 1, -1, ?_⟩
  rintro ⟨_, π, _, _, _, hcost⟩
  simp only [zero_mul, Finset.sum_const_zero] at hcost; linarith

/-! ### 4. Alternating Best-Response Min–Max Convergence and Sharpness -/

/-- An alternating best-response min–max sequence `(z, q)` for `v : X → Y → ℝ` on `Z × Q`:
both iterates stay feasible, `q (ℓ + 1)` maximizes `v (z ℓ)` over `Q`, and `z (ℓ + 1)` minimizes
`fun x ↦ v x (q (ℓ + 1))` over `Z`. -/
def IsAltMinMaxSeq {X Y : Type*} (v : X → Y → ℝ) (Z : Set X) (Q : Set Y)
    (z : ℕ → X) (q : ℕ → Y) : Prop :=
  (∀ ℓ, z ℓ ∈ Z) ∧ (∀ ℓ, q ℓ ∈ Q) ∧
    (∀ ℓ, IsMaxOn (v (z ℓ)) Q (q (ℓ + 1))) ∧
    (∀ ℓ, IsMinOn (fun x ↦ v x (q (ℓ + 1))) Z (z (ℓ + 1)))

theorem isAltMinMaxSeq_def {X Y : Type*} (v : X → Y → ℝ) (Z : Set X) (Q : Set Y)
    (z : ℕ → X) (q : ℕ → Y) :
    IsAltMinMaxSeq v Z Q z q =
      ((∀ ℓ, z ℓ ∈ Z) ∧ (∀ ℓ, q ℓ ∈ Q) ∧
        (∀ ℓ, IsMaxOn (v (z ℓ)) Q (q (ℓ + 1))) ∧
        (∀ ℓ, IsMinOn (fun x ↦ v x (q (ℓ + 1))) Z (z (ℓ + 1)))) := rfl

@[simp, grind =]
theorem isAltMinMaxSeq_iff {X Y : Type*} {v : X → Y → ℝ} {Z : Set X} {Q : Set Y}
    {z : ℕ → X} {q : ℕ → Y} :
    IsAltMinMaxSeq v Z Q z q ↔
      (∀ ℓ, z ℓ ∈ Z) ∧ (∀ ℓ, q ℓ ∈ Q) ∧
        (∀ ℓ, IsMaxOn (v (z ℓ)) Q (q (ℓ + 1))) ∧
        (∀ ℓ, IsMinOn (fun x ↦ v x (q (ℓ + 1))) Z (z (ℓ + 1))) := Iff.rfl

/-- Every left iterate `z ℓ` of an alternating min–max sequence lies in `Z`. -/
theorem IsAltMinMaxSeq.mem_left {X Y : Type*} {v : X → Y → ℝ} {Z : Set X} {Q : Set Y}
    {z : ℕ → X} {q : ℕ → Y} (h : IsAltMinMaxSeq v Z Q z q) (ℓ : ℕ) : z ℓ ∈ Z := h.1 ℓ

/-- Every right iterate `q ℓ` of an alternating min–max sequence lies in `Q`. -/
theorem IsAltMinMaxSeq.mem_right {X Y : Type*} {v : X → Y → ℝ} {Z : Set X} {Q : Set Y}
    {z : ℕ → X} {q : ℕ → Y} (h : IsAltMinMaxSeq v Z Q z q) (ℓ : ℕ) : q ℓ ∈ Q := h.2.1 ℓ

theorem IsAltMinMaxSeq.isMaxOn_succ {X Y : Type*} {v : X → Y → ℝ} {Z : Set X} {Q : Set Y}
    {z : ℕ → X} {q : ℕ → Y} (h : IsAltMinMaxSeq v Z Q z q) (ℓ : ℕ) :
    IsMaxOn (v (z ℓ)) Q (q (ℓ + 1)) := h.2.2.1 ℓ

theorem IsAltMinMaxSeq.isMinOn_succ {X Y : Type*} {v : X → Y → ℝ} {Z : Set X} {Q : Set Y}
    {z : ℕ → X} {q : ℕ → Y} (h : IsAltMinMaxSeq v Z Q z q) (ℓ : ℕ) :
    IsMinOn (fun x ↦ v x (q (ℓ + 1))) Z (z (ℓ + 1)) := h.2.2.2 ℓ

/-- **Fixed-step saddle-point certificate**: if an alternating best-response min–max sequence
satisfies `z (ℓ + 1) = z ℓ`, then `(z ℓ, q (ℓ + 1))` is a saddle point of `v` on `Z × Q`. -/
theorem IsAltMinMaxSeq.isSaddlePointOn_of_fixed_step {X Y : Type*} {v : X → Y → ℝ}
    {Z : Set X} {Q : Set Y} {z : ℕ → X} {q : ℕ → Y} (h : IsAltMinMaxSeq v Z Q z q)
    {ℓ : ℕ} (hfix : z (ℓ + 1) = z ℓ) :
    IsSaddlePointOn Z Q v (z ℓ) (q (ℓ + 1)) := by
  intro x hx y hy
  have hmax : v (z ℓ) y ≤ v (z ℓ) (q (ℓ + 1)) := h.isMaxOn_succ ℓ hy
  have hmin : v (z (ℓ + 1)) (q (ℓ + 1)) ≤ v x (q (ℓ + 1)) := h.isMinOn_succ ℓ hx
  rw [hfix] at hmin
  exact hmax.trans hmin

/-- **Unconditional min-side optimality at cluster points**: for a jointly continuous objective `v`
on `Z ×ˢ Q`, every cluster point `(z*, q*) ∈ Z × Q` of `(z (φ m + 1), q (φ m + 1))` satisfies
`v z* q* ≤ v x q*` for all `x ∈ Z`. -/
theorem IsAltMinMaxSeq.right_saddle_of_clusterPoint {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {v : X → Y → ℝ} {Z : Set X} {Q : Set Y} {z : ℕ → X} {q : ℕ → Y}
    (h : IsAltMinMaxSeq v Z Q z q) (hcont : ContinuousOn (Function.uncurry v) (Z ×ˢ Q))
    {φ : ℕ → ℕ} {zStar : X} {qStar : Y} (hzStar : zStar ∈ Z) (hqStar : qStar ∈ Q)
    (htz : Tendsto (fun m ↦ z (φ m + 1)) atTop (𝓝 zStar))
    (htq : Tendsto (fun m ↦ q (φ m + 1)) atTop (𝓝 qStar)) :
    ∀ x ∈ Z, v zStar qStar ≤ v x qStar := by
  intro x hx
  have hlhs : Tendsto (fun m ↦ v (z (φ m + 1)) (q (φ m + 1))) atTop (𝓝 (v zStar qStar)) :=
    (hcont.continuousWithinAt ⟨hzStar, hqStar⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htz.prodMk_nhds htq)
        (Eventually.of_forall fun m ↦ ⟨h.mem_left _, h.mem_right _⟩))
  have hrhs : Tendsto (fun m ↦ v x (q (φ m + 1))) atTop (𝓝 (v x qStar)) :=
    (hcont.continuousWithinAt ⟨hx, hqStar⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds htq)
        (Eventually.of_forall fun m ↦ ⟨hx, h.mem_right _⟩))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦ h.isMinOn_succ (φ m) hx)

/-- **Saddle-point convergence under asymptotic regularity**: if `z (φ m + 1) → z* ∈ Z`,
`q (φ m + 1) → q* ∈ Q`, and additionally `z (φ m) → z*`, then `(z*, q*)` is a saddle point of `v`
on `Z × Q`. -/
theorem IsAltMinMaxSeq.isSaddlePointOn_of_clusterPoint_of_asymptotic_regularity
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {v : X → Y → ℝ}
    {Z : Set X} {Q : Set Y} {z : ℕ → X} {q : ℕ → Y} (h : IsAltMinMaxSeq v Z Q z q)
    (hcont : ContinuousOn (Function.uncurry v) (Z ×ˢ Q))
    {φ : ℕ → ℕ} {zStar : X} {qStar : Y} (hzStar : zStar ∈ Z) (hqStar : qStar ∈ Q)
    (htz : Tendsto (fun m ↦ z (φ m + 1)) atTop (𝓝 zStar))
    (htq : Tendsto (fun m ↦ q (φ m + 1)) atTop (𝓝 qStar))
    (htzPrev : Tendsto (fun m ↦ z (φ m)) atTop (𝓝 zStar)) :
    IsSaddlePointOn Z Q v zStar qStar := by
  have hright := h.right_saddle_of_clusterPoint hcont hzStar hqStar htz htq
  intro x hx y hy
  have hlhs : Tendsto (fun m ↦ v (z (φ m)) y) atTop (𝓝 (v zStar y)) :=
    (hcont.continuousWithinAt ⟨hzStar, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (htzPrev.prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun m ↦ ⟨h.mem_left _, hy⟩))
  have hrhs : Tendsto (fun m ↦ v (z (φ m)) (q (φ m + 1))) atTop (𝓝 (v zStar qStar)) :=
    (hcont.continuousWithinAt ⟨hzStar, hqStar⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htzPrev.prodMk_nhds htq)
        (Eventually.of_forall fun m ↦ ⟨h.mem_left _, h.mem_right _⟩))
  have hleft : v zStar y ≤ v zStar qStar :=
    le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦ h.isMaxOn_succ (φ m) hy)
  exact hleft.trans (hright x hx)

/-- **Sharpness counterexample**: without asymptotic regularity (`z (φ m) → z*`), alternating best
response on a compact bilinear game `v x y = x * (2 * y - 1)` over `[-1, 1] × [0, 1]` can cycle
between `(-1, 1)` and `(1, 0)` so that every cluster point fails `IsSaddlePointOn`. -/
theorem exists_isAltMinMaxSeq_clusterPoint_not_isSaddlePointOn :
    ∃ (z q : ℕ → ℝ),
      IsAltMinMaxSeq (fun x y : ℝ ↦ x * (2 * y - 1)) (Set.Icc (-1) 1) (Set.Icc 0 1) z q ∧
      (Tendsto (fun m ↦ z (2 * m + 1)) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun m ↦ q (2 * m + 1)) atTop (𝓝 (0 : ℝ))) ∧
      (∀ (φ : ℕ → ℕ) (zStar qStar : ℝ),
        Tendsto (fun m ↦ z (φ m + 1)) atTop (𝓝 zStar) →
        Tendsto (fun m ↦ q (φ m + 1)) atTop (𝓝 qStar) →
        ¬ IsSaddlePointOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
          (fun x y ↦ x * (2 * y - 1)) zStar qStar) := by
  let v : ℝ → ℝ → ℝ := fun x y ↦ x * (2 * y - 1)
  let Z : Set ℝ := Set.Icc (-1) 1
  let Q : Set ℝ := Set.Icc 0 1
  let z : ℕ → ℝ := fun ℓ ↦ if Even ℓ then -1 else 1
  let q : ℕ → ℝ := fun ℓ ↦ if Even ℓ then 1 else 0
  have hseq : IsAltMinMaxSeq v Z Q z q := by
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ y hy ↦ ?_, fun ℓ x hx ↦ ?_⟩
    · dsimp only [z, Z]; split_ifs <;> constructor <;> norm_num
    · dsimp only [q, Q]; split_ifs <;> constructor <;> norm_num
    · rcases Set.mem_Icc.mp hy with ⟨hy0, hy1⟩
      rcases Nat.even_or_odd ℓ with he | ho
      · have hne : ¬ Even (ℓ + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
        change v (z ℓ) y ≤ v (z ℓ) (q (ℓ + 1))
        simp only [v, z, q, he, hne, ↓reduceIte]; linarith
      · have hne : ¬ Even ℓ := Nat.not_even_iff_odd.mpr ho
        have he : Even (ℓ + 1) := by rw [Nat.even_add_one]; exact hne
        change v (z ℓ) y ≤ v (z ℓ) (q (ℓ + 1))
        simp only [v, z, q, hne, he, ↓reduceIte]; linarith
    · rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
      rcases Nat.even_or_odd (ℓ + 1) with he | ho
      · change v (z (ℓ + 1)) (q (ℓ + 1)) ≤ v x (q (ℓ + 1))
        simp only [v, z, q, he, ↓reduceIte]; linarith
      · have hne : ¬ Even (ℓ + 1) := Nat.not_even_iff_odd.mpr ho
        change v (z (ℓ + 1)) (q (ℓ + 1)) ≤ v x (q (ℓ + 1))
        simp only [v, z, q, hne, ↓reduceIte]; linarith
  have hodd : ∀ m : ℕ, ¬ Even (2 * m + 1) := fun m ↦ by
    rw [Nat.even_add_one]; exact not_not.mpr (even_two_mul m)
  have htz_odd : Tendsto (fun m ↦ z (2 * m + 1)) atTop (𝓝 (1 : ℝ)) := by
    have hconst : (fun m ↦ z (2 * m + 1)) = fun _ ↦ (1 : ℝ) :=
      funext fun m ↦ by simp [z, hodd m]
    rw [hconst]; exact tendsto_const_nhds
  have htq_odd : Tendsto (fun m ↦ q (2 * m + 1)) atTop (𝓝 (0 : ℝ)) := by
    have hconst : (fun m ↦ q (2 * m + 1)) = fun _ ↦ (0 : ℝ) :=
      funext fun m ↦ by simp [q, hodd m]
    rw [hconst]; exact tendsto_const_nhds
  refine ⟨z, q, hseq, ⟨htz_odd, htq_odd⟩, fun φ zStar qStar htz htq hsaddle ↦ ?_⟩
  have hmem : ∀ m, (z (φ m + 1), q (φ m + 1)) ∈ ({(-1, 1), (1, 0)} : Set (ℝ × ℝ)) := fun m ↦ by
    by_cases he : Even (φ m + 1) <;> simp [z, q, he]
  have hclosed : IsClosed ({(-1, 1), (1, 0)} : Set (ℝ × ℝ)) :=
    isClosed_singleton.union isClosed_singleton
  have hlim : (zStar, qStar) ∈ ({(-1, 1), (1, 0)} : Set (ℝ × ℝ)) :=
    hclosed.mem_of_tendsto (htz.prodMk_nhds htq) (Eventually.of_forall hmem)
  rcases hlim with h1 | h2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have htest := hsaddle 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    norm_num at htest
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h2)
    have htest := hsaddle 0 (by constructor <;> norm_num) 1 (by constructor <;> norm_num)
    norm_num at htest

/-- Nontrivial positive witness: the constant saddle sequence `(0, 1/2)` is an alternating
best-response min–max sequence for `x * (2 * y - 1)` on `[-1, 1] × [0, 1]`. -/
theorem exists_isAltMinMaxSeq_witness :
    ∃ z q : ℕ → ℝ,
      IsAltMinMaxSeq (fun x y : ℝ ↦ x * (2 * y - 1)) (Set.Icc (-1) 1) (Set.Icc 0 1) z q :=
  ⟨fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ by constructor <;> norm_num,
    fun _ ↦ by constructor <;> norm_num, fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num⟩

/-- Nontrivial negative witness: the constant sequence `(1, 0)` fails `IsAltMinMaxSeq` for
`x * (2 * y - 1)` on `[-1, 1] × [0, 1]`. -/
theorem exists_not_isAltMinMaxSeq_witness :
    ∃ z q : ℕ → ℝ,
      ¬ IsAltMinMaxSeq (fun x y : ℝ ↦ x * (2 * y - 1)) (Set.Icc (-1) 1) (Set.Icc 0 1) z q := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ ?_⟩
  have hmax := h.isMaxOn_succ 0 (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
  norm_num at hmax

end Optimization
