/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Simplex Profile Closures, Upper-Limit Envelopes, and Homothetic Perturbations

Convex-analytic and metric-topological infrastructure for upper-limit envelopes over probability
simplex weight families and homothetic perturbations: standard simplex weights via
`Convexity.StdSimplex`, closed profile sets and convexity via rational weighted averages,
pseudometric `ballSup` and `upperLimitEnvelope` with concavity and upper semicontinuity,
simplex homothetic perturbations, and nontrivial `Fin 2` witnesses. All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Convex.IsSimplexWeight`: predicate that a finite-indexed real vector has nonnegative
  coordinates summing to `1`.
* `PaperLib.Convex.closedProfileSet`: topological closure of the range of a profile family `s`.
* `PaperLib.Convex.HasRationalWeightedAverages`: closure of `(s, v)` under positive rational
  weighted averages with superadditive value bounds.
* `PaperLib.Convex.ballSup`, `PaperLib.Convex.upperLimitEnvelope`: metric ball supremum and
  upper-limit envelope $\limsup_{s(a) \to q} v(a)$ over nested open balls of radius `1 / (k + 1)`.
* `PaperLib.Convex.simplexHomotheticPerturbation`: homothetic perturbation around `q` anchored at
  `qStar` with ratio `μ`.

## Main results

* `PaperLib.Convex.isSimplexWeight_iff_mem_range_stdSimplex`,
  `PaperLib.Convex.isClosed_setOf_isSimplexWeight`,
  `PaperLib.Convex.isCompact_setOf_isSimplexWeight`,
  `PaperLib.Convex.convex_setOf_isSimplexWeight`: identification with `Convexity.StdSimplex`,
  closedness, compactness, and convexity of the standard simplex.
* `PaperLib.Convex.isCompact_closedProfileSet`,
  `PaperLib.Convex.exists_nat_pos_div_add_sub_lt`, `PaperLib.Convex.convex_closedProfileSet`:
  compactness and rational-average convexity of `PaperLib.Convex.closedProfileSet`.
* `PaperLib.Convex.apply_le_ballSup`, `PaperLib.Convex.ballSup_mono`,
  `PaperLib.Convex.upperLimitEnvelope_le_of_mem_closedProfileSet`,
  `PaperLib.Convex.exists_dist_lt_and_sub_lt_apply`,
  `PaperLib.Convex.le_upperLimitEnvelope_of_tendsto`,
  `PaperLib.Convex.exists_tendsto_profile_and_tendsto_upperLimitEnvelope`: boundedness, sequential
  characterization, and attainment of `PaperLib.Convex.upperLimitEnvelope`.
* `PaperLib.Convex.add_mul_upperLimitEnvelope_le`,
  `PaperLib.Convex.concaveOn_upperLimitEnvelope`,
  `PaperLib.Convex.upperSemicontinuousOn_upperLimitEnvelope`: concavity and upper semicontinuity
  of `PaperLib.Convex.upperLimitEnvelope` on `PaperLib.Convex.closedProfileSet s`.
* `PaperLib.Convex.convex_combination_eq_simplexHomotheticPerturbation`,
  `PaperLib.Convex.isSimplexWeight_simplexHomotheticPerturbation`,
  `PaperLib.Convex.isSimplexWeight_simplexHomotheticPerturbation_of_dist_le`,
  `PaperLib.Convex.sum_simplexHomotheticPerturbation_mul_le`,
  `PaperLib.Convex.le_sum_mul_of_simplexHomotheticPerturbation`: simplex preservation and linear
  expectation transfer inequality for homothetic perturbations.
* `PaperLib.Convex.exists_isSimplexWeight_fin_two`,
  `PaperLib.Convex.exists_not_isSimplexWeight_fin_two`,
  `PaperLib.Convex.exists_hasRationalWeightedAverages_fin_two`,
  `PaperLib.Convex.exists_not_hasRationalWeightedAverages_fin_two`: positive and negative witnesses
  on `Fin 2`.

## References

* R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Springer, 1998.
  DOI: `10.1007/978-3-642-02431-3`.
* R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  DOI: `10.1515/9781400873173`.
* Maurice Sion, *On general minimax theorems*, Pacific J. Math. 8 (1958), 171–176.
  DOI: `10.2140/pjm.1958.8.171`.
* Jonathan Borwein and Adrian Lewis, *Convex Analysis and Nonlinear Optimization*, Springer, 2006.
  DOI: `10.1007/978-0-387-31256-9`.
-/

public section

open Filter Metric Set Topology

namespace PaperLib.Convex

/-! ### Standard simplex weights and closed profile sets -/

section SimplexWeights

variable {ι : Type*} [Fintype ι]

/-- A vector `q : ι → ℝ` on a finite index type `ι` is a standard simplex weight if its
coordinates are nonnegative and sum to `1`. -/
def IsSimplexWeight (q : ι → ℝ) : Prop := (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

/-- Definitional formula for `PaperLib.Convex.IsSimplexWeight`. -/
theorem isSimplexWeight_def (q : ι → ℝ) :
    IsSimplexWeight q = ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) := by rfl

@[grind =]
theorem isSimplexWeight_iff {q : ι → ℝ} :
    IsSimplexWeight q ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 := Iff.rfl

/-- Every coordinate of a standard simplex weight is nonnegative. -/
theorem IsSimplexWeight.nonneg {q : ι → ℝ} (hq : IsSimplexWeight q) (i : ι) : 0 ≤ q i :=
  hq.1 i

/-- The coordinates of a standard simplex weight sum to `1`. -/
theorem IsSimplexWeight.sum_eq_one {q : ι → ℝ} (hq : IsSimplexWeight q) : ∑ i, q i = 1 :=
  hq.2

/-- Every coordinate of a standard simplex weight is at most `1`. -/
theorem IsSimplexWeight.le_one {q : ι → ℝ} (hq : IsSimplexWeight q) (i : ι) : q i ≤ 1 :=
  hq.sum_eq_one ▸ Finset.single_le_sum (fun j _ ↦ hq.nonneg j) (Finset.mem_univ i)

/-- Standard simplex weights are precisely the weight vectors of `Convexity.StdSimplex ℝ ι`. -/
theorem isSimplexWeight_iff_mem_range_stdSimplex {q : ι → ℝ} :
    IsSimplexWeight q ↔ q ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.symm

private theorem setOf_isSimplexWeight_eq_range :
    {q : ι → ℝ | IsSimplexWeight q} =
      Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) :=
  Set.ext fun _ ↦ isSimplexWeight_iff_mem_range_stdSimplex

/-- The set of standard simplex weights on `ι` is closed in `ι → ℝ`. -/
theorem isClosed_setOf_isSimplexWeight : IsClosed {q : ι → ℝ | IsSimplexWeight q} := by
  rw [setOf_isSimplexWeight_eq_range]
  exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι).isClosed_range

/-- The set of standard simplex weights on `ι` is compact in `ι → ℝ`. -/
theorem isCompact_setOf_isSimplexWeight : IsCompact {q : ι → ℝ | IsSimplexWeight q} := by
  rw [setOf_isSimplexWeight_eq_range]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

/-- The set of standard simplex weights on `ι` is convex in `ι → ℝ`. -/
theorem convex_setOf_isSimplexWeight : Convex ℝ {q : ι → ℝ | IsSimplexWeight q} := by
  rw [setOf_isSimplexWeight_eq_range]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι

end SimplexWeights

section ClosedProfileSet

variable {α E : Type*} [TopologicalSpace E]

/-- The closed profile set `closure (Set.range s)` of a profile family `s : α → E`. -/
def closedProfileSet (s : α → E) : Set E := closure (Set.range s)

/-- Definitional formula for `PaperLib.Convex.closedProfileSet`. -/
theorem closedProfileSet_def (s : α → E) : closedProfileSet s = closure (Set.range s) := by rfl

@[simp, grind =]
theorem mem_closedProfileSet_iff {s : α → E} {q : E} :
    q ∈ closedProfileSet s ↔ q ∈ closure (Set.range s) := Iff.rfl

/-- Every profile `s a` belongs to `PaperLib.Convex.closedProfileSet s`. -/
theorem apply_mem_closedProfileSet (s : α → E) (a : α) : s a ∈ closedProfileSet s :=
  subset_closure (Set.mem_range_self a)

/-- The closed profile set `PaperLib.Convex.closedProfileSet s` is closed. -/
theorem isClosed_closedProfileSet (s : α → E) : IsClosed (closedProfileSet s) := isClosed_closure

/-- If `α` is nonempty, `PaperLib.Convex.closedProfileSet s` is nonempty. -/
theorem closedProfileSet_nonempty [Nonempty α] (s : α → E) : (closedProfileSet s).Nonempty :=
  (Set.range_nonempty s).mono subset_closure

/-- If every `s a` is a standard simplex weight, `closedProfileSet s` lies in the simplex. -/
theorem closedProfileSet_subset_setOf_isSimplexWeight {ι : Type*} [Fintype ι]
    {s : α → ι → ℝ} (hs : ∀ a, IsSimplexWeight (s a)) :
    closedProfileSet s ⊆ {q : ι → ℝ | IsSimplexWeight q} :=
  closure_minimal (Set.range_subset_iff.mpr hs) isClosed_setOf_isSimplexWeight

/-- If every `s a` is a standard simplex weight on finite `ι`, `closedProfileSet s` is compact. -/
theorem isCompact_closedProfileSet {ι : Type*} [Fintype ι]
    {s : α → ι → ℝ} (hs : ∀ a, IsSimplexWeight (s a)) :
    IsCompact (closedProfileSet s) :=
  isCompact_setOf_isSimplexWeight.of_isClosed_subset
    (isClosed_closedProfileSet s) (closedProfileSet_subset_setOf_isSimplexWeight hs)

end ClosedProfileSet

/-! ### Rational weighted averages and convexity of the closed profile set -/

section RationalAverages

/-- A pair `(s, v)` has *rational weighted averages* if for all `a₀, a₁ : α` and positive
natural weights `w₀, w₁`, some `a : α` realizes the `(w₀, w₁)`-weighted profile average and
achieves `v a` at least the weighted average of `v a₀` and `v a₁`. -/
def HasRationalWeightedAverages {α ι : Type*} (s : α → ι → ℝ) (v : α → ℝ) : Prop :=
  ∀ a₀ a₁ : α, ∀ w₀ w₁ : ℕ, 0 < w₀ → 0 < w₁ → ∃ a : α,
    (∀ i, s a i =
        ((w₀ : ℝ) * s a₀ i + (w₁ : ℝ) * s a₁ i) / ((w₀ : ℝ) + (w₁ : ℝ))) ∧
      ((w₀ : ℝ) * v a₀ + (w₁ : ℝ) * v a₁) / ((w₀ : ℝ) + (w₁ : ℝ)) ≤ v a

/-- Definitional formula for `PaperLib.Convex.HasRationalWeightedAverages`. -/
theorem hasRationalWeightedAverages_def {α ι : Type*} (s : α → ι → ℝ) (v : α → ℝ) :
    HasRationalWeightedAverages s v = (∀ a₀ a₁ : α, ∀ w₀ w₁ : ℕ, 0 < w₀ → 0 < w₁ →
      ∃ a : α, (∀ i, s a i = ((w₀ : ℝ) * s a₀ i + (w₁ : ℝ) * s a₁ i) / ((w₀ : ℝ) + w₁)) ∧
        ((w₀ : ℝ) * v a₀ + (w₁ : ℝ) * v a₁) / ((w₀ : ℝ) + w₁) ≤ v a) := by rfl

@[grind =]
theorem hasRationalWeightedAverages_iff {α ι : Type*} {s : α → ι → ℝ} {v : α → ℝ} :
    HasRationalWeightedAverages s v ↔ ∀ a₀ a₁ : α, ∀ w₀ w₁ : ℕ, 0 < w₀ → 0 < w₁ →
      ∃ a : α, (∀ i, s a i = ((w₀ : ℝ) * s a₀ i + (w₁ : ℝ) * s a₁ i) / ((w₀ : ℝ) + w₁)) ∧
        ((w₀ : ℝ) * v a₀ + (w₁ : ℝ) * v a₁) / ((w₀ : ℝ) + w₁) ≤ v a := Iff.rfl

/-- Every `t ∈ [0, 1]` is within `δ > 0` of `w₁ / (w₀ + w₁)` for some `0 < w₀, w₁`. -/
theorem exists_nat_pos_div_add_sub_lt {t : ℝ} (ht : t ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w₀ w₁ : ℕ, 0 < w₀ ∧ 0 < w₁ ∧
      |((w₁ : ℝ) / ((w₀ : ℝ) + (w₁ : ℝ))) - t| < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set D : ℕ := n + 2
  set w₁ : ℕ := min (n + 1) (max 1 (Nat.floor (t * D)))
  have hw₁_pos : 0 < w₁ :=
    lt_min (Nat.succ_pos n) (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
  have hw₁_le : w₁ ≤ n + 1 := min_le_left _ _
  have hD_pos : (0 : ℝ) < D := by positivity
  have hD_lt : 1 / (D : ℝ) < δ :=
    lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity)
      (by simp only [D]; push_cast; linarith)) hn.le
  refine ⟨D - w₁, w₁, by omega, hw₁_pos, ?_⟩
  have hsum : ((D - w₁ : ℕ) : ℝ) + (w₁ : ℝ) = D := by
    rw [Nat.cast_sub (by omega : w₁ ≤ D)]; ring
  have hlo : t * D - 1 ≤ (w₁ : ℝ) := by
    simp only [w₁, Nat.cast_min, Nat.cast_max, Nat.cast_one]
    refine le_min ?_ ((le_max_right (1 : ℝ) _).trans' (by linarith [Nat.lt_floor_add_one (t * D)]))
    have hle : t * D ≤ D := mul_le_of_le_one_left hD_pos.le ht.2
    simp only [D] at hle ⊢; push_cast at hle ⊢; linarith
  have hhi : (w₁ : ℝ) ≤ t * D + 1 := by
    simp only [w₁, Nat.cast_min, Nat.cast_max, Nat.cast_one]
    exact (min_le_right _ _).trans (max_le
      (le_add_of_nonneg_of_le (mul_nonneg ht.1 hD_pos.le) (by norm_num))
      ((Nat.floor_le (mul_nonneg ht.1 hD_pos.le)).trans (le_add_of_nonneg_right zero_le_one)))
  rw [hsum, abs_sub_lt_iff]
  have hinv : (1 / (D : ℝ)) * D = 1 := one_div_mul_cancel hD_pos.ne'
  have hdiv_lo : t - 1 / (D : ℝ) ≤ (w₁ : ℝ) / D := (le_div_iff₀ hD_pos).mpr (by nlinarith)
  have hdiv_hi : (w₁ : ℝ) / D ≤ t + 1 / (D : ℝ) := (div_le_iff₀ hD_pos).mpr (by nlinarith)
  constructor <;> linarith

/-- Under `PaperLib.Convex.HasRationalWeightedAverages`,
`PaperLib.Convex.closedProfileSet s` is convex on finite index types. -/
theorem convex_closedProfileSet {α ι : Type*} [Finite ι] {s : α → ι → ℝ} {v : α → ℝ}
    (hv : HasRationalWeightedAverages s v) :
    Convex ℝ (closedProfileSet s) := by
  classical
  have := Fintype.ofFinite ι
  intro q₀ hq₀ q₁ hq₁ a b ha hb hab
  rw [mem_closedProfileSet_iff, Metric.mem_closure_range_iff] at hq₀ hq₁ ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨a₀, ha₀⟩ := hq₀ (ε / 3) hε3
  obtain ⟨a₁, ha₁⟩ := hq₁ (ε / 3) hε3
  have hden : 0 < dist q₁ q₀ + 1 := by positivity
  obtain ⟨w₀, w₁, hw₀, hw₁, hr_lt⟩ :=
    exists_nat_pos_div_add_sub_lt ⟨hb, by linarith⟩ (div_pos hε3 hden)
  obtain ⟨c, hc_prof, -⟩ := hv a₀ a₁ w₀ w₁ hw₀ hw₁
  set r : ℝ := (w₁ : ℝ) / ((w₀ : ℝ) + (w₁ : ℝ))
  have hw_pos : (0 : ℝ) < (w₀ : ℝ) + (w₁ : ℝ) := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hw_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) w₀])
  have h1r : 1 - r = (w₀ : ℝ) / ((w₀ : ℝ) + (w₁ : ℝ)) := by dsimp only [r]; field_simp; ring
  have hsc : s c = (1 - r) • s a₀ + r • s a₁ := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1r, r, hc_prof i]; ring
  have h1 : dist ((1 - r) • s a₀ + r • s a₁) ((1 - r) • q₀ + r • q₁) < ε / 3 := by
    rw [dist_eq_norm, show ((1 - r) • s a₀ + r • s a₁) - ((1 - r) • q₀ + r • q₁) =
        (1 - r) • (s a₀ - q₀) + r • (s a₁ - q₁) by ext i; simp; ring]
    rw [dist_comm q₀] at ha₀; rw [dist_comm q₁] at ha₁
    calc ‖(1 - r) • (s a₀ - q₀) + r • (s a₁ - q₁)‖
        ≤ ‖(1 - r) • (s a₀ - q₀)‖ + ‖r • (s a₁ - q₁)‖ := norm_add_le _ _
      _ = (1 - r) * dist (s a₀) q₀ + r * dist (s a₁) q₁ := by
          simp only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1),
            Real.norm_of_nonneg hr0, dist_eq_norm]
      _ ≤ (1 - r) * max (dist (s a₀) q₀) (dist (s a₁) q₁) +
            r * max (dist (s a₀) q₀) (dist (s a₁) q₁) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hr1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hr0)
      _ = max (dist (s a₀) q₀) (dist (s a₁) q₁) := by ring
      _ < ε / 3 := max_lt ha₀ ha₁
  have h2 : dist ((1 - r) • q₀ + r • q₁) ((1 - b) • q₀ + b • q₁) < ε / 3 := by
    rw [dist_eq_norm, show ((1 - r) • q₀ + r • q₁) - ((1 - b) • q₀ + b • q₁) =
        (r - b) • (q₁ - q₀) by ext i; simp; ring,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm q₁ q₀]
    calc |r - b| * dist q₁ q₀ ≤ |r - b| * (dist q₁ q₀ + 1) := by gcongr; linarith
      _ < (ε / 3 / (dist q₁ q₀ + 1)) * (dist q₁ q₀ + 1) := by gcongr
      _ = ε / 3 := by field_simp
  refine ⟨c, ?_⟩
  rw [dist_comm, hsc, show a = 1 - b by linarith]
  calc dist ((1 - r) • s a₀ + r • s a₁) ((1 - b) • q₀ + b • q₁)
      ≤ dist ((1 - r) • s a₀ + r • s a₁) ((1 - r) • q₀ + r • q₁) +
          dist ((1 - r) • q₀ + r • q₁) ((1 - b) • q₀ + b • q₁) :=
        dist_triangle _ _ _
    _ < ε / 3 + ε / 3 := add_lt_add h1 h2
    _ < ε := by linarith

end RationalAverages

/-! ### Upper-limit envelope on pseudometric spaces -/

section UpperLimitEnvelope

variable {α E : Type*} [PseudoMetricSpace E]

/-- Supremum of `v a` over all indices `a` whose profile `s a` lies within `δ` of `q`. -/
noncomputable def ballSup (s : α → E) (v : α → ℝ) (q : E) (δ : ℝ) : ℝ :=
  sSup (v '' {a : α | dist (s a) q < δ})

/-- Definitional formula for `PaperLib.Convex.ballSup`. -/
theorem ballSup_def (s : α → E) (v : α → ℝ) (q : E) (δ : ℝ) :
    ballSup s v q δ = sSup (v '' {a : α | dist (s a) q < δ}) := by rfl

/-- Upper-limit envelope $\limsup_{s(a) \to q} v(a)$ over nested balls of radius `1 / (k + 1)`. -/
noncomputable def upperLimitEnvelope (s : α → E) (v : α → ℝ) (q : E) : ℝ :=
  sInf ((fun k : ℕ ↦ ballSup s v q (1 / ((k : ℝ) + 1))) '' Set.univ)

/-- Definitional formula for `PaperLib.Convex.upperLimitEnvelope`. -/
theorem upperLimitEnvelope_def (s : α → E) (v : α → ℝ) (q : E) :
    upperLimitEnvelope s v q =
      sInf ((fun k : ℕ ↦ ballSup s v q (1 / ((k : ℝ) + 1))) '' Set.univ) := by rfl

private theorem image_ballSup_nonempty (s : α → E) (v : α → ℝ) (q : E) :
    ((fun k : ℕ ↦ ballSup s v q (1 / ((k : ℝ) + 1))) '' Set.univ).Nonempty :=
  ⟨_, 0, Set.mem_univ 0, rfl⟩

/-- For `q ∈ closedProfileSet s` and `δ > 0`, `v '' {a | dist (s a) q < δ}` is nonempty. -/
theorem image_ball_nonempty_of_mem_closedProfileSet {s : α → E} (v : α → ℝ) {q : E}
    (hq : q ∈ closedProfileSet s) {δ : ℝ} (hδ : 0 < δ) :
    (v '' {a : α | dist (s a) q < δ}).Nonempty := by
  obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp hq δ hδ
  exact ⟨v a, a, by simpa [dist_comm] using ha, rfl⟩

/-- If `v` is bounded above by `M`, the `v`-image of any open ball around `q` is bounded above. -/
theorem bddAbove_image_ball {s : α → E} {v : α → ℝ} {M : ℝ} (hM : ∀ a, v a ≤ M) (q : E)
    (δ : ℝ) : BddAbove (v '' {a : α | dist (s a) q < δ}) :=
  ⟨M, by rintro _ ⟨a, _, rfl⟩; exact hM a⟩

/-- If `v` is bounded above and `dist (s a) q < δ`, then `v a ≤ ballSup s v q δ`. -/
theorem apply_le_ballSup {s : α → E} {v : α → ℝ} {M : ℝ} (hM : ∀ a, v a ≤ M)
    {q : E} {δ : ℝ} {a : α} (ha : dist (s a) q < δ) : v a ≤ ballSup s v q δ :=
  le_csSup (bddAbove_image_ball hM q δ) ⟨a, ha, rfl⟩

/-- Monotonicity of `PaperLib.Convex.ballSup` in radius when the inner ball is nonempty and
`v ≤ M`. -/
theorem ballSup_mono {s : α → E} {v : α → ℝ} {M : ℝ} (hM : ∀ a, v a ≤ M) {q : E}
    {δ₁ δ₂ : ℝ} (hne : {a : α | dist (s a) q < δ₁}.Nonempty) (hδ : δ₁ ≤ δ₂) :
    ballSup s v q δ₁ ≤ ballSup s v q δ₂ :=
  csSup_le_csSup (bddAbove_image_ball hM q δ₂) (hne.image v)
    (Set.image_mono fun _ ha ↦ lt_of_lt_of_le ha hδ)

/-- If `m₀ ≤ v ≤ M`, `q ∈ closedProfileSet s`, and `0 < δ`, then `m₀ ≤ ballSup s v q δ`. -/
theorem le_ballSup_of_mem_closedProfileSet {s : α → E} {v : α → ℝ} {m₀ M : ℝ}
    (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M) {q : E} (hq : q ∈ closedProfileSet s)
    {δ : ℝ} (hδ : 0 < δ) : m₀ ≤ ballSup s v q δ := by
  obtain ⟨_, a, ha, rfl⟩ := image_ball_nonempty_of_mem_closedProfileSet v hq hδ
  exact (hm₀ a).trans (apply_le_ballSup hM ha)

/-- Local upper bound on `PaperLib.Convex.ballSup`: if `v a ≤ C` on `{a | dist (s a) q < δ}`,
`q ∈ closedProfileSet s`, and `0 < δ`, then `ballSup s v q δ ≤ C`. -/
theorem ballSup_le_of_dist_lt {s : α → E} {v : α → ℝ} {q : E} {δ C : ℝ}
    (hC : ∀ a, dist (s a) q < δ → v a ≤ C) (hq : q ∈ closedProfileSet s) (hδ : 0 < δ) :
    ballSup s v q δ ≤ C :=
  csSup_le (image_ball_nonempty_of_mem_closedProfileSet v hq hδ)
    (by rintro _ ⟨a, ha, rfl⟩; exact hC a ha)

/-- If `v ≤ M`, `q ∈ closedProfileSet s`, and `0 < δ`, then `ballSup s v q δ ≤ M`. -/
theorem ballSup_le_of_mem_closedProfileSet {s : α → E} {v : α → ℝ} {M : ℝ}
    (hM : ∀ a, v a ≤ M) {q : E} (hq : q ∈ closedProfileSet s) {δ : ℝ} (hδ : 0 < δ) :
    ballSup s v q δ ≤ M :=
  ballSup_le_of_dist_lt (fun a _ ↦ hM a) hq hδ

/-- For `q ∈ closedProfileSet s` and `m₀ ≤ v ≤ M`, the ball-supremum sequence is bounded below
by `m₀`. -/
theorem bddBelow_image_ballSup_of_mem_closedProfileSet {s : α → E} {v : α → ℝ} {m₀ M : ℝ}
    (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M) {q : E} (hq : q ∈ closedProfileSet s) :
    BddBelow ((fun k : ℕ ↦ ballSup s v q (1 / ((k : ℝ) + 1))) '' Set.univ) :=
  ⟨m₀, by rintro _ ⟨k, _, rfl⟩; exact le_ballSup_of_mem_closedProfileSet hm₀ hM hq (by positivity)⟩

/-- For `m₀ ≤ v ≤ M` and `q ∈ closedProfileSet s`, `upperLimitEnvelope s v q` is at most
`ballSup s v q (1 / (k + 1))`. -/
theorem upperLimitEnvelope_le_ballSup_inv_add_one {s : α → E} {v : α → ℝ} {m₀ M : ℝ}
    (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M) {q : E} (hq : q ∈ closedProfileSet s) (k : ℕ) :
    upperLimitEnvelope s v q ≤ ballSup s v q (1 / ((k : ℝ) + 1)) :=
  csInf_le (bddBelow_image_ballSup_of_mem_closedProfileSet hm₀ hM hq) ⟨k, Set.mem_univ k, rfl⟩

/-- At every realized profile `s a`, `v a ≤ upperLimitEnvelope s v (s a)` when `v ≤ M`. -/
theorem le_upperLimitEnvelope_apply {s : α → E} {v : α → ℝ} {M : ℝ} (hM : ∀ a', v a' ≤ M)
    (a : α) : v a ≤ upperLimitEnvelope s v (s a) :=
  le_csInf (image_ballSup_nonempty s v (s a)) fun _ ⟨_, _, hk⟩ ↦
    hk ▸ apply_le_ballSup hM (by rw [dist_self]; positivity)

/-- On `closedProfileSet s`, `m₀ ≤ upperLimitEnvelope s v q` whenever `m₀ ≤ v ≤ M`. -/
theorem le_upperLimitEnvelope_of_mem_closedProfileSet {s : α → E} {v : α → ℝ} {m₀ M : ℝ}
    (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M) {q : E} (hq : q ∈ closedProfileSet s) :
    m₀ ≤ upperLimitEnvelope s v q :=
  le_csInf (image_ballSup_nonempty s v q) fun _ ⟨_, _, hk⟩ ↦
    hk ▸ le_ballSup_of_mem_closedProfileSet hm₀ hM hq (by positivity)

/-- On `closedProfileSet s`, `upperLimitEnvelope s v q ≤ M` whenever `m₀ ≤ v ≤ M`
(`hm₀` rules out `sInf` totalization to `0` when `M < 0`). -/
theorem upperLimitEnvelope_le_of_mem_closedProfileSet {s : α → E} {v : α → ℝ} {m₀ M : ℝ}
    (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M) {q : E} (hq : q ∈ closedProfileSet s) :
    upperLimitEnvelope s v q ≤ M :=
  (upperLimitEnvelope_le_ballSup_inv_add_one hm₀ hM hq 0).trans
    (ballSup_le_of_mem_closedProfileSet hM hq (by positivity))

/-- Any `q ∈ closedProfileSet s` admits `a` with `dist (s a) q < δ` and
`upperLimitEnvelope s v q - v a < ε` when `m₀ ≤ v ≤ M`. -/
theorem exists_dist_lt_and_sub_lt_apply {s : α → E} {v : α → ℝ} {m₀ M : ℝ}
    (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M) {q : E} (hq : q ∈ closedProfileSet s)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ a : α, dist (s a) q < δ ∧ upperLimitEnvelope s v q - v a < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hlt : upperLimitEnvelope s v q - ε < ballSup s v q (1 / ((k : ℝ) + 1)) :=
    (sub_lt_self _ hε).trans_le (upperLimitEnvelope_le_ballSup_inv_add_one hm₀ hM hq k)
  obtain ⟨_, ⟨a, ha, rfl⟩, hya⟩ :=
    exists_lt_of_lt_csSup (image_ball_nonempty_of_mem_closedProfileSet v hq (by positivity)) hlt
  exact ⟨a, ha.trans hk, by linarith⟩

/-- If `s (u n) → q`, `w n → L` along nontrivial `l`, `w n ≤ v (u n)` eventually, and `v ≤ M`,
then `L ≤ upperLimitEnvelope s v q`. -/
theorem le_upperLimitEnvelope_of_le_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : α → E} {v : α → ℝ} {M : ℝ} (hM : ∀ a, v a ≤ M) {u : ι → α} {w : ι → ℝ} {q : E}
    {L : ℝ} (hs : Tendsto (fun n ↦ s (u n)) l (𝓝 q))
    (hwv : ∀ᶠ n in l, w n ≤ v (u n)) (hw : Tendsto w l (𝓝 L)) :
    L ≤ upperLimitEnvelope s v q := by
  refine le_csInf (image_ballSup_nonempty s v q) fun _ ⟨k, _, hk⟩ ↦
    hk ▸ le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hball : ∀ᶠ n in l, dist (s (u n)) q < 1 / ((k : ℝ) + 1) :=
    Metric.tendsto_nhds.mp hs (1 / ((k : ℝ) + 1)) (by positivity)
  have hlow : ∀ᶠ n in l, L - ε / 2 < w n := hw (Ioi_mem_nhds (by linarith))
  obtain ⟨n, hbn, hwn, hle⟩ := (hball.and (hlow.and hwv)).exists
  have hsup : v (u n) ≤ ballSup s v q (1 / ((k : ℝ) + 1)) := apply_le_ballSup hM hbn
  linarith

/-- If `s (u n) → q` and `v (u n) → L` along nontrivial `l` with `v ≤ M`, then
`L ≤ upperLimitEnvelope s v q`. -/
theorem le_upperLimitEnvelope_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : α → E} {v : α → ℝ} {M : ℝ} (hM : ∀ a, v a ≤ M) {u : ι → α} {q : E} {L : ℝ}
    (hs : Tendsto (fun n ↦ s (u n)) l (𝓝 q)) (hv : Tendsto (fun n ↦ v (u n)) l (𝓝 L)) :
    L ≤ upperLimitEnvelope s v q :=
  le_upperLimitEnvelope_of_le_tendsto hM hs (Eventually.of_forall fun _ ↦ le_rfl) hv

/-- Every `q ∈ closedProfileSet s` admits a sequence `a : ℕ → α` with `s (a n) → q` and
`v (a n) → upperLimitEnvelope s v q` when `m₀ ≤ v ≤ M`. -/
theorem exists_tendsto_profile_and_tendsto_upperLimitEnvelope {s : α → E} {v : α → ℝ}
    {m₀ M : ℝ} (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M) {q : E}
    (hq : q ∈ closedProfileSet s) :
    ∃ a : ℕ → α, Tendsto (fun n ↦ s (a n)) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ v (a n)) atTop (𝓝 (upperLimitEnvelope s v q)) := by
  have hex : ∀ n : ℕ, ∃ a : α, dist (s a) q < 1 / ((n : ℝ) + 1) ∧
      upperLimitEnvelope s v q - v a < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_dist_lt_and_sub_lt_apply hm₀ hM hq (by positivity) (by positivity)
  choose a ha_dist ha_val using hex
  have hs_tend : Tendsto (fun n ↦ s (a n)) atTop (𝓝 q) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) (fun n ↦ (ha_dist n).le)
  refine ⟨a, hs_tend, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hinf : upperLimitEnvelope s v q < upperLimitEnvelope s v q + ε := lt_add_of_pos_right _ hε
  rw [upperLimitEnvelope_def] at hinf
  obtain ⟨_, ⟨k, _, rfl⟩, hk⟩ := exists_lt_of_csInf_lt (image_ballSup_nonempty s v q) hinf
  rw [← upperLimitEnvelope_def] at hk
  have h1 : ∀ᶠ n in atTop, dist (s (a n)) q < 1 / ((k : ℝ) + 1) :=
    Metric.tendsto_nhds.mp hs_tend (1 / ((k : ℝ) + 1)) (by positivity)
  have h2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat (Iio_mem_nhds hε)
  filter_upwards [h1, h2] with n hn1 hn2
  have hup : v (a n) ≤ ballSup s v q (1 / ((k : ℝ) + 1)) := apply_le_ballSup hM hn1
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [ha_val n]

end UpperLimitEnvelope

/-! ### Concavity and upper semicontinuity of the upper-limit envelope -/

section ConcaveUsc

/-- Pointwise concavity inequality for `PaperLib.Convex.upperLimitEnvelope` under
`PaperLib.Convex.HasRationalWeightedAverages` and `m₀ ≤ v ≤ M`. -/
theorem add_mul_upperLimitEnvelope_le {α ι : Type*} [Fintype ι] {s : α → ι → ℝ}
    {v : α → ℝ} {m₀ M : ℝ} (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M)
    (hv : HasRationalWeightedAverages s v) {q₀ q₁ : ι → ℝ}
    (hq₀ : q₀ ∈ closedProfileSet s) (hq₁ : q₁ ∈ closedProfileSet s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * upperLimitEnvelope s v q₀ + b * upperLimitEnvelope s v q₁ ≤
      upperLimitEnvelope s v (a • q₀ + b • q₁) := by
  obtain ⟨a₀, hs₀, hv₀⟩ :=
    exists_tendsto_profile_and_tendsto_upperLimitEnvelope hm₀ hM hq₀
  obtain ⟨a₁, hs₁, hv₁⟩ :=
    exists_tendsto_profile_and_tendsto_upperLimitEnvelope hm₀ hM hq₁
  choose w₀ w₁ hw₀ hw₁ hclose using fun n : ℕ ↦
    exists_nat_pos_div_add_sub_lt ⟨hb, by linarith⟩ (by positivity : (0 : ℝ) < 1 / (n + 1))
  choose c hc_s hc_v using fun n ↦ hv (a₀ n) (a₁ n) (w₀ n) (w₁ n) (hw₀ n) (hw₁ n)
  let r : ℕ → ℝ := fun n ↦ (w₁ n : ℝ) / ((w₀ n : ℝ) + (w₁ n : ℝ))
  have hr_tend : Tendsto r atTop (𝓝 b) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat (Iio_mem_nhds hε)] with n hn
    simpa [Real.dist_eq] using (hclose n).trans hn
  have h1r_tend : Tendsto (fun n ↦ 1 - r n) atTop (𝓝 a) := by
    rw [show a = 1 - b by linarith]; exact tendsto_const_nhds.sub hr_tend
  have h1r_eq : ∀ n : ℕ, 1 - r n = (w₀ n : ℝ) / ((w₀ n : ℝ) + (w₁ n : ℝ)) := fun n ↦ by
    have hpos : (0 : ℝ) < (w₀ n : ℝ) + (w₁ n : ℝ) :=
      add_pos (Nat.cast_pos.mpr (hw₀ n)) (Nat.cast_pos.mpr (hw₁ n))
    simp only [r]; field_simp; ring
  have hs_c : Tendsto (fun n ↦ s (c n)) atTop (𝓝 (a • q₀ + b • q₁)) := by
    have hrew : (fun n ↦ s (c n)) = fun n ↦ (1 - r n) • s (a₀ n) + r n • s (a₁ n) := by
      ext n i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1r_eq n, r, hc_s n i]; ring
    rw [hrew]; exact (h1r_tend.smul hs₀).add (hr_tend.smul hs₁)
  refine le_upperLimitEnvelope_of_le_tendsto hM hs_c (Eventually.of_forall fun n ↦ ?_)
    ((h1r_tend.mul hv₀).add (hr_tend.mul hv₁))
  rw [show (1 - r n) * v (a₀ n) + r n * v (a₁ n) =
      ((w₀ n : ℝ) * v (a₀ n) + (w₁ n : ℝ) * v (a₁ n)) / ((w₀ n : ℝ) + (w₁ n : ℝ)) by
    simp only [h1r_eq n, r]; ring]
  exact hc_v n

/-- Under `PaperLib.Convex.HasRationalWeightedAverages` and `m₀ ≤ v ≤ M`, `upperLimitEnvelope s v`
is concave on `PaperLib.Convex.closedProfileSet s`. -/
theorem concaveOn_upperLimitEnvelope {α ι : Type*} [Fintype ι] {s : α → ι → ℝ}
    {v : α → ℝ} {m₀ M : ℝ} (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M)
    (hv : HasRationalWeightedAverages s v) :
    ConcaveOn ℝ (closedProfileSet s) (upperLimitEnvelope s v) :=
  ⟨convex_closedProfileSet hv, fun _ hq₀ _ hq₁ _ _ ha hb hab ↦
    add_mul_upperLimitEnvelope_le hm₀ hM hv hq₀ hq₁ ha hb hab⟩

/-- On any pseudometric space, if `m₀ ≤ v ≤ M`, `upperLimitEnvelope s v` is upper
semicontinuous on `closedProfileSet s` (without `HasRationalWeightedAverages`). -/
theorem upperSemicontinuousOn_upperLimitEnvelope {α E : Type*} [PseudoMetricSpace E]
    {s : α → E} {v : α → ℝ} {m₀ M : ℝ} (hm₀ : ∀ a, m₀ ≤ v a) (hM : ∀ a, v a ≤ M) :
    UpperSemicontinuousOn (upperLimitEnvelope s v) (closedProfileSet s) := by
  intro q _ y hy
  rw [upperLimitEnvelope_def] at hy
  obtain ⟨_, ⟨k, _, rfl⟩, hk⟩ := exists_lt_of_csInf_lt (image_ballSup_nonempty s v q) hy
  set r : ℝ := 1 / ((k : ℝ) + 1)
  have hr : 0 < r := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ?_)
  refine ⟨r / 2, half_pos hr, fun {q'} hq'_ball hq'_mem ↦ ?_⟩
  have hball : ballSup s v q' (1 / ((m : ℝ) + 1)) ≤ ballSup s v q r := by
    refine ballSup_le_of_dist_lt (fun a ha ↦ ?_) hq'_mem (by positivity)
    exact apply_le_ballSup hM ((dist_triangle (s a) q' q).trans_lt
      (by linarith [show dist q' q < r / 2 from hq'_ball]))
  exact ((upperLimitEnvelope_le_ballSup_inv_add_one hm₀ hM hq'_mem m).trans hball).trans_lt hk

end ConcaveUsc

/-! ### Simplex homothetic perturbation -/

section HomotheticPerturbation

/-- Homothetic perturbation around `q` at anchor `qStar` and ratio `μ`:
`qStar i + ((1 - μ) / μ) * (x i - q i)`. -/
noncomputable def simplexHomotheticPerturbation {ι : Type*} (qStar q x : ι → ℝ) (μ : ℝ)
    (i : ι) : ℝ :=
  qStar i + ((1 - μ) / μ) * (x i - q i)

/-- Definitional formula for `PaperLib.Convex.simplexHomotheticPerturbation`. -/
theorem simplexHomotheticPerturbation_def {ι : Type*} (qStar q x : ι → ℝ) (μ : ℝ) :
    simplexHomotheticPerturbation qStar q x μ =
      fun i ↦ qStar i + ((1 - μ) / μ) * (x i - q i) := by rfl

@[simp, grind =]
theorem simplexHomotheticPerturbation_apply {ι : Type*}
    (qStar q x : ι → ℝ) (μ : ℝ) (i : ι) :
    simplexHomotheticPerturbation qStar q x μ i = qStar i + ((1 - μ) / μ) * (x i - q i) := by rfl

/-- Exact convex-combination identity for `PaperLib.Convex.simplexHomotheticPerturbation`
when `μ ≠ 0`. -/
theorem convex_combination_eq_simplexHomotheticPerturbation {ι : Type*}
    {qStar q x : ι → ℝ} {μ : ℝ} (hμ : μ ≠ 0) :
    (1 - μ) • x + μ • qStar =
      (1 - μ) • q + μ • simplexHomotheticPerturbation qStar q x μ := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simplexHomotheticPerturbation_apply]
  field_simp; ring

/-- `simplexHomotheticPerturbation qStar q x μ` is a standard simplex weight whenever `qStar`,
`q`, `x` are standard simplex weights, `0 < μ`, and `(1 - μ) * (q i - x i) ≤ μ * qStar i`. -/
theorem isSimplexWeight_simplexHomotheticPerturbation {ι : Type*} [Fintype ι]
    {qStar q x : ι → ℝ} {μ : ℝ} (hqStar : IsSimplexWeight qStar)
    (hq : IsSimplexWeight q) (hx : IsSimplexWeight x) (hμ : 0 < μ)
    (hle : ∀ i, (1 - μ) * (q i - x i) ≤ μ * qStar i) :
    IsSimplexWeight (simplexHomotheticPerturbation qStar q x μ) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [simplexHomotheticPerturbation_apply,
      show qStar i + (1 - μ) / μ * (x i - q i) =
        (μ * qStar i + (1 - μ) * (x i - q i)) / μ by field_simp]
    exact div_nonneg (by linarith [hle i]) hμ.le
  · simp only [simplexHomotheticPerturbation_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hqStar.sum_eq_one, hx.sum_eq_one, hq.sum_eq_one, sub_self,
      mul_zero, add_zero]

/-- Metric criterion for `simplexHomotheticPerturbation qStar q x μ` to be a simplex weight:
`c ≤ qStar i` and `(1 - μ) * dist x q ≤ μ * c` for `0 < μ ≤ 1`. -/
theorem isSimplexWeight_simplexHomotheticPerturbation_of_dist_le {ι : Type*} [Fintype ι]
    {qStar q x : ι → ℝ} {μ c : ℝ} (hqStar : IsSimplexWeight qStar)
    (hq : IsSimplexWeight q) (hx : IsSimplexWeight x) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hc : ∀ i, c ≤ qStar i) (hdist : (1 - μ) * dist x q ≤ μ * c) :
    IsSimplexWeight (simplexHomotheticPerturbation qStar q x μ) := by
  refine isSimplexWeight_simplexHomotheticPerturbation hqStar hq hx hμ₀ fun i ↦ ?_
  have hcoord : q i - x i ≤ dist x q :=
    (by rw [abs_sub_comm]; exact le_abs_self (q i - x i) : q i - x i ≤ |x i - q i|).trans
      (by simpa [Real.dist_eq] using dist_le_pi_dist x q i)
  exact (mul_le_mul_of_nonneg_left hcoord (sub_nonneg.mpr hμ₁)).trans
    (hdist.trans (mul_le_mul_of_nonneg_left (hc i) hμ₀.le))

/-- Linear expectation bound `∑ i, w i * p i ≤ M` for a simplex weight `w` when `p ≤ M`. -/
theorem sum_mul_le_of_isSimplexWeight {ι : Type*} [Fintype ι] {w p : ι → ℝ} {M : ℝ}
    (hw : IsSimplexWeight w) (hp : ∀ i, p i ≤ M) :
    ∑ i, w i * p i ≤ M := by
  calc ∑ i, w i * p i ≤ ∑ i, w i * M :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp i) (hw.nonneg i)
    _ = (∑ i, w i) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hw.sum_eq_one, one_mul]

/-- Linear expectation upper bound against `PaperLib.Convex.simplexHomotheticPerturbation`. -/
theorem sum_simplexHomotheticPerturbation_mul_le {ι : Type*} [Fintype ι]
    {qStar q x p : ι → ℝ} {μ M : ℝ}
    (hq₀ : IsSimplexWeight (simplexHomotheticPerturbation qStar q x μ))
    (hp : ∀ i, p i ≤ M) :
    ∑ i, simplexHomotheticPerturbation qStar q x μ i * p i ≤ M :=
  sum_mul_le_of_isSimplexWeight hq₀ hp

/-- Transferring a linear expectation lower bound from `(1 - μ) • x + μ • qStar` to `q` via
`PaperLib.Convex.simplexHomotheticPerturbation`. -/
theorem le_sum_mul_of_simplexHomotheticPerturbation {ι : Type*} [Fintype ι]
    {qStar q x p : ι → ℝ} {μ M B : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hq₀ : IsSimplexWeight (simplexHomotheticPerturbation qStar q x μ))
    (hp : ∀ i, p i ≤ M) (hB : B ≤ ∑ i, ((1 - μ) • x + μ • qStar) i * p i) :
    (B - μ * M) / (1 - μ) ≤ ∑ i, q i * p i := by
  have hid : ∑ i, ((1 - μ) • x + μ • qStar) i * p i =
      (1 - μ) * ∑ i, q i * p i +
        μ * ∑ i, simplexHomotheticPerturbation qStar q x μ i * p i := by
    rw [convex_combination_eq_simplexHomotheticPerturbation (q := q) hμ₀.ne']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  have hpert := sum_simplexHomotheticPerturbation_mul_le hq₀ hp
  have hmain : B - μ * M ≤ (1 - μ) * ∑ i, q i * p i := by
    linarith [mul_le_mul_of_nonneg_left hpert hμ₀.le]
  exact (div_le_iff₀' (sub_pos.mpr hμ₁)).mpr hmain

end HomotheticPerturbation

/-! ### Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: `(2⁻¹, 2⁻¹)` is a standard simplex weight. -/
theorem exists_isSimplexWeight_fin_two : ∃ q : Fin 2 → ℝ, IsSimplexWeight q :=
  ⟨fun _ ↦ (2 : ℝ)⁻¹, fun _ ↦ by norm_num, by simp⟩

/-- Negative witness on `Fin 2`: `(-1, 2)` sums to `1` yet fails
`PaperLib.Convex.IsSimplexWeight`. -/
theorem exists_not_isSimplexWeight_fin_two : ∃ q : Fin 2 → ℝ, ¬ IsSimplexWeight q :=
  ⟨fun i ↦ if i = 0 then -1 else 2, fun h ↦ by have h0 := h.nonneg 0; norm_num at h0⟩

/-- Positive witness on `Fin 2`: the full `1`-simplex with linear value function satisfies
`PaperLib.Convex.HasRationalWeightedAverages` and every profile is a standard simplex weight. -/
theorem exists_hasRationalWeightedAverages_fin_two :
    ∃ (s : {q : Fin 2 → ℝ // IsSimplexWeight q} → Fin 2 → ℝ)
      (v : {q : Fin 2 → ℝ // IsSimplexWeight q} → ℝ),
      (∀ a, IsSimplexWeight (s a)) ∧ HasRationalWeightedAverages s v := by
  refine ⟨Subtype.val, fun a ↦ a.val 0, fun a ↦ a.property, ?_⟩
  intro a₀ a₁ w₀ w₁ hw₀ hw₁
  have hden : (0 : ℝ) < w₀ + w₁ := add_pos (Nat.cast_pos.mpr hw₀) (Nat.cast_pos.mpr hw₁)
  let q : Fin 2 → ℝ :=
    fun i ↦ ((w₀ : ℝ) * a₀.val i + (w₁ : ℝ) * a₁.val i) / ((w₀ : ℝ) + (w₁ : ℝ))
  have hq : IsSimplexWeight q := by
    refine ⟨fun i ↦ div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (a₀.property.nonneg i))
      (mul_nonneg (Nat.cast_nonneg _) (a₁.property.nonneg i))) hden.le, ?_⟩
    simp only [q, ← Finset.sum_div]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      a₀.property.sum_eq_one, a₁.property.sum_eq_one, mul_one, mul_one, div_self hden.ne']
  exact ⟨⟨q, hq⟩, fun _ ↦ rfl, le_rfl⟩

/-- Negative witness on `Fin 2`: the two-vertex family `s 0 = (1, 0)`, `s 1 = (0, 1)` consists
of standard simplex weights yet fails `PaperLib.Convex.HasRationalWeightedAverages`. -/
theorem exists_not_hasRationalWeightedAverages_fin_two :
    ∃ (s : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ),
      (∀ a, IsSimplexWeight (s a)) ∧ ¬ HasRationalWeightedAverages s v := by
  let s : Fin 2 → Fin 2 → ℝ := fun a i ↦ if a = i then 1 else 0
  have hs : ∀ a, IsSimplexWeight (s a) := fun a ↦ by
    refine ⟨fun i ↦ by dsimp [s]; split_ifs <;> norm_num, ?_⟩
    fin_cases a <;> simp [s]
  refine ⟨s, fun _ ↦ 0, hs, fun h ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := h 0 1 1 1 Nat.one_pos Nat.one_pos
  have ha0 := ha 0
  fin_cases a <;> norm_num [s] at ha0

end Witnesses

end PaperLib.Convex
