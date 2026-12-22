/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Statistics.Estimation.PairedComparison.AdjacentCategories

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Bradley–Terry–Zermelo–Ford Paired-Comparison Model and Maximum Likelihood Theory

This module develops the textbook statistical and convex-optimization theory of the
Bradley–Terry–Zermelo–Ford paired-comparison model for a finite collection of items indexed by
`ι` with nonnegative pairwise win weights `W : ι → ι → ℝ`:

1. **Win digraph (`PaperLib.ProbabilityTheory.winDigraph`)**: the directed graph on `ι` with an
   arc `i → j` whenever `0 < W i j`, reusing `Digraph` and `Digraph.IsStronglyConnected` from
   `PaperLib.Combinatorics.Digraph.Connectivity`.
2. **Bradley–Terry log-likelihood and convex negative log-likelihood
   (`PaperLib.ProbabilityTheory.bradleyTerryLogLik`,
   `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik`)**: scale invariance under positive rescaling
   of strengths $\pi \mapsto c \pi$, weight homogeneity, nonnegativity, additive shift invariance
   in log-strengths $\theta \in \mathbb{R}^\iota$, exact representation via `Finset.logSumExp`,
   and exact bridge to `PaperLib.ProbabilityTheory.ridgePairedLoss` from
   `PaperLib.Statistics.Estimation.PairedComparison.AdjacentCategories`.
3. **Centered gauge subspace and first-order stationarity
   (`PaperLib.ProbabilityTheory.bradleyTerryCenteredSet`,
   `PaperLib.ProbabilityTheory.bradleyTerryFOC`)**: the closed convex zero-sum subspace
   $\{\theta : \sum_i \theta_i = 0\}$, reduction between centered and unconstrained minimization,
   the Zermelo–Ford score equation and detailed-balance equivalence, global continuity and
   convexity, and strict convexity on `PaperLib.ProbabilityTheory.bradleyTerryCenteredSet`
   whenever `W` is nonnegative and `winDigraph W` is strongly connected.
4. **Existence, uniqueness, anchor normalization, and M-estimator consistency**: cut-expansion
   coercivity on `bradleyTerryCenteredSet`, unique existence of the centered MLE and of the
   anchor-normalized positive MLE ($\pi_{i_0} = 1$), scale uniqueness of positive maximizers, and
   sequential consistency `PaperLib.ProbabilityTheory.tendsto_bradleyTerry_centeredMLE` as
   `W n → WStar` pointwise with `winDigraph WStar` strongly connected.
5. **Sharpness and concrete examples**: an explicit asymmetric strongly connected 3-cycle example
   on `Fin 3` with closed-form centered minimizer and anchor maximizer, and a transitive `Fin 2`
   tournament proving nonexistence of a centered MLE without strong connectivity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.winDigraph`: directed win graph of positive pairwise comparison
  weights.
- `PaperLib.ProbabilityTheory.bradleyTerryLogLik`: positive-strength Bradley–Terry log-likelihood.
- `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik`: log-strength negative log-likelihood.
- `PaperLib.ProbabilityTheory.bradleyTerryCenteredSet`: centered log-strength zero-sum subspace.
- `PaperLib.ProbabilityTheory.bradleyTerryFOC`: Zermelo–Ford first-order optimality condition.

## Main results

- `PaperLib.ProbabilityTheory.bradleyTerryLogLik_smul_pos`,
  `PaperLib.ProbabilityTheory.bradleyTerryLogLik_nonpos`,
  `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik_eq_neg_logLik_exp`,
  `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik_eq_sum_logSumExp`,
  `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik_eq_ridgePairedLoss`,
  `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik_add_const`: symmetries and bridges to
  `Finset.logSumExp` and `ridgePairedLoss`.
- `PaperLib.ProbabilityTheory.isMinOn_bradleyTerryCenteredSet_iff_univ`,
  `PaperLib.ProbabilityTheory.bradleyTerryFOC_iff_balance`,
  `PaperLib.ProbabilityTheory.continuous_bradleyTerryNegLogLik`,
  `PaperLib.ProbabilityTheory.convexOn_univ_bradleyTerryNegLogLik`,
  `PaperLib.ProbabilityTheory.strictConvexOn_centered_bradleyTerryNegLogLik`,
  `PaperLib.ProbabilityTheory.hasGradientAt_bradleyTerryNegLogLik`,
  `PaperLib.ProbabilityTheory.isMinOn_univ_bradleyTerryNegLogLik_iff_foc`,
  `PaperLib.ProbabilityTheory.isMinOn_centered_bradleyTerryNegLogLik_iff_foc`,
  `PaperLib.ProbabilityTheory.isMaxOn_pos_bradleyTerryLogLik_iff_foc`: regularity, convexity,
  strict convexity under strong connectivity, and global optimality equivalences.
- `PaperLib.ProbabilityTheory.isMaxOn_pos_bradleyTerryLogLik_eq_smul`,
  `PaperLib.ProbabilityTheory.bradleyTerryFOC_eq_smul`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_bradleyTerryNegLogLik`,
  `PaperLib.ProbabilityTheory.existsUnique_bradleyTerry_maximizer_at_anchor`: Zermelo–Ford
  existence and uniqueness theorems.
- `PaperLib.ProbabilityTheory.eventually_isStronglyConnected_winDigraph`,
  `PaperLib.ProbabilityTheory.tendsto_bradleyTerry_centeredMLE`,
  `PaperLib.ProbabilityTheory.not_exists_isMinOn_centered_transitive_fin2`: consistency under
  pointwise weight convergence and sharpness of strong connectivity.

## References

- E. Zermelo, *Die Berechnung der Turnier-Ergebnisse als ein Maximumproblem der
  Wahrscheinlichkeitsrechnung*, Mathematische Zeitschrift 29, 436–460, 1929.
  DOI: 10.1007/bf01180541.
- R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block Designs: I. The Method of
  Paired Comparisons*, Biometrika 39(3–4), 324–345, 1952. DOI: 10.2307/2334029.
- L. R. Ford, *Solution of a Ranking Problem from Binary Comparisons*, American Mathematical
  Monthly 64(8, Part 2), 28–33, 1957. DOI: 10.1080/00029890.1957.11989117.
- A. Agresti, *Categorical Data Analysis*, 2nd ed., John Wiley & Sons, 2002.
  DOI: 10.1002/0471249688.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  DOI: 10.1017/cbo9780511804441.
* Mohsen Hariri, Michael Hinczewski, Jing Ma, Vipin Chaudhary, *Ranking Reasoning LLMs under
  Test-Time Scaling*, arXiv:2603.10960 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Win digraph and Bradley–Terry likelihood functionals -/

section WinDigraph

variable {ι : Type*}

/-- Directed win graph associated to a pairwise comparison matrix `W : ι → ι → ℝ`, containing an
arc `(i, j)` whenever `0 < W i j`. -/
def winDigraph (W : ι → ι → ℝ) : Digraph ι where
  Adj i j := 0 < W i j

/-- Definitional expansion of `PaperLib.ProbabilityTheory.winDigraph`. -/
theorem winDigraph_def (W : ι → ι → ℝ) : winDigraph W = ⟨fun i j ↦ 0 < W i j⟩ := by
  rfl

/-- Adjacency characterization for `PaperLib.ProbabilityTheory.winDigraph`. -/
@[simp, grind =]
theorem winDigraph_adj (W : ι → ι → ℝ) (i j : ι) : (winDigraph W).Adj i j ↔ 0 < W i j := by
  rfl

end WinDigraph

section LogLikelihood

variable {ι : Type*} [Fintype ι]

/-- Bradley–Terry log-likelihood `∑ i, ∑ j, W i j * Real.log (π i / (π i + π j))` for positive
strength weights `π : ι → ℝ` and pairwise comparison matrix `W : ι → ι → ℝ`. -/
noncomputable def bradleyTerryLogLik (W : ι → ι → ℝ) (π : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, W i j * Real.log (π i / (π i + π j))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.bradleyTerryLogLik`. -/
theorem bradleyTerryLogLik_def (W : ι → ι → ℝ) (π : ι → ℝ) :
    bradleyTerryLogLik W π = ∑ i : ι, ∑ j : ι, W i j * Real.log (π i / (π i + π j)) := by
  rfl

/-- Positive scale invariance of `PaperLib.ProbabilityTheory.bradleyTerryLogLik`: multiplying `π`
by any `c > 0` leaves the log-likelihood unchanged. -/
theorem bradleyTerryLogLik_smul_pos (W : ι → ι → ℝ) (π : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    bradleyTerryLogLik W (c • π) = bradleyTerryLogLik W π := by
  simp only [bradleyTerryLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiv : (c • π) i / ((c • π) i + (c • π) j) = π i / (π i + π j) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_div_mul_left (π i) (π i + π j) hc.ne'
  rw [hdiv]

/-- Homogeneity of `PaperLib.ProbabilityTheory.bradleyTerryLogLik` under scalar rescaling of the
weight matrix `W`. -/
theorem bradleyTerryLogLik_smul_weights (W : ι → ι → ℝ) (π : ι → ℝ) (c : ℝ) :
    bradleyTerryLogLik (fun i j ↦ c * W i j) π = c * bradleyTerryLogLik W π := by
  simp only [bradleyTerryLogLik_def, mul_assoc, ← Finset.mul_sum]

/-- Nonpositivity of `PaperLib.ProbabilityTheory.bradleyTerryLogLik` when weights are nonnegative
and strengths `π` are strictly positive. -/
theorem bradleyTerryLogLik_nonpos {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    bradleyTerryLogLik W π ≤ 0 := by
  rw [bradleyTerryLogLik_def]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  have hlog : Real.log (π i / (π i + π j)) ≤ 0 :=
    Real.log_nonpos (div_nonneg (hπ i).le (add_pos (hπ i) (hπ j)).le)
      ((div_le_one (add_pos (hπ i) (hπ j))).mpr (by linarith [hπ j]))
  exact mul_nonpos_of_nonneg_of_nonpos (hw i j) hlog

/-- Negative Bradley–Terry log-likelihood in log-strength coordinates `θ : EuclideanSpace ℝ ι`,
defined by `∑ i, ∑ j, W i j * Real.log (1 + Real.exp (θ j - θ i))`. -/
noncomputable def bradleyTerryNegLogLik (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, ∑ j : ι, W i j * Real.log (1 + Real.exp (θ j - θ i))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik`. -/
theorem bradleyTerryNegLogLik_def (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    bradleyTerryNegLogLik W θ =
      ∑ i : ι, ∑ j : ι, W i j * Real.log (1 + Real.exp (θ j - θ i)) := by
  rfl

private lemma log_one_add_exp_sub_eq_neg_log_div (a b : ℝ) :
    Real.log (1 + Real.exp (b - a)) = -Real.log (Real.exp a / (Real.exp a + Real.exp b)) := by
  have ha : 0 < Real.exp a := Real.exp_pos a
  rw [← Real.log_inv (Real.exp a / (Real.exp a + Real.exp b)), inv_div]
  congr 1
  rw [add_div, div_self ha.ne', Real.exp_sub]

/-- Bridge between `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik` and the exponential
parameterization `π i = Real.exp (θ i)` in `PaperLib.ProbabilityTheory.bradleyTerryLogLik`. -/
theorem bradleyTerryNegLogLik_eq_neg_logLik_exp (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    bradleyTerryNegLogLik W θ = -bradleyTerryLogLik W (fun i ↦ Real.exp (θ i)) := by
  rw [bradleyTerryNegLogLik_def, bradleyTerryLogLik_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_neg, log_one_add_exp_sub_eq_neg_log_div]

private lemma log_one_add_exp_sub_eq_logSumExp_sub (a b : ℝ) :
    Real.log (1 + Real.exp (b - a)) = Finset.logSumExp Finset.univ ![a, b] - a := by
  have ha : 0 < Real.exp a := Real.exp_pos a
  rw [Finset.logSumExp_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_rhs => rhs; rw [← Real.log_exp a]
  rw [← Real.log_div (add_pos ha (Real.exp_pos b)).ne' ha.ne']
  congr 1
  rw [add_div, div_self ha.ne', Real.exp_sub]

/-- Representation of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik` via `Finset.logSumExp`. -/
theorem bradleyTerryNegLogLik_eq_sum_logSumExp (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    bradleyTerryNegLogLik W θ =
      ∑ i : ι, ∑ j : ι, W i j * (Finset.logSumExp Finset.univ ![θ i, θ j] - θ i) := by
  rw [bradleyTerryNegLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [log_one_add_exp_sub_eq_logSumExp_sub]

private lemma neg_adjacentCategoryLogLik_eq_log_one_add_exp_neg (z : ℝ) :
    -adjacentCategoryLogLik Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z =
      Real.log (1 + Real.exp (-z)) := by
  rw [adjacentCategoryLogLik_def, Finset.logSumExp_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, zero_mul, one_mul,
    Real.exp_zero, neg_sub]
  conv_lhs => rhs; rw [← Real.log_exp z]
  rw [← Real.log_div (add_pos zero_lt_one (Real.exp_pos z)).ne' (Real.exp_pos z).ne',
    add_div, one_div, div_self (Real.exp_pos z).ne', ← Real.exp_neg, add_comm]

/-- Bridge expressing `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik` as an unregularized (`γ =
0`) instance of `PaperLib.ProbabilityTheory.ridgePairedLoss` with binary logistic loss. -/
theorem bradleyTerryNegLogLik_eq_ridgePairedLoss (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    bradleyTerryNegLogLik W θ =
      ridgePairedLoss W
        (fun _ _ z ↦
          -adjacentCategoryLogLik Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z)
        0 θ := by
  rw [bradleyTerryNegLogLik_def, ridgePairedLoss_def, zero_div, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_adjacentCategoryLogLik_eq_log_one_add_exp_neg, neg_sub]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik` for nonnegative weights
`W`. -/
theorem bradleyTerryNegLogLik_nonneg {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (θ : EuclideanSpace ℝ ι) :
    0 ≤ bradleyTerryNegLogLik W θ := by
  rw [bradleyTerryNegLogLik_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hlog : 0 ≤ Real.log (1 + Real.exp (θ j - θ i)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (θ j - θ i)])
  exact mul_nonneg (hw i j) hlog

/-- Shift invariance of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik` under adding a constant
vector `c • 1`. -/
theorem bradleyTerryNegLogLik_add_const (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) (c : ℝ) :
    bradleyTerryNegLogLik W (θ + WithLp.toLp 2 (fun _ : ι ↦ c)) =
      bradleyTerryNegLogLik W θ := by
  rw [bradleyTerryNegLogLik_def, bradleyTerryNegLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff :
      (θ + WithLp.toLp 2 (fun _ : ι ↦ c)) j - (θ + WithLp.toLp 2 (fun _ : ι ↦ c)) i =
        θ j - θ i := by
    simp only [PiLp.add_apply]
    ring
  rw [hdiff]

/-- Homogeneity of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik` under scalar rescaling of
`W`. -/
theorem bradleyTerryNegLogLik_smul_weights (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) (c : ℝ) :
    bradleyTerryNegLogLik (fun i j ↦ c * W i j) θ = c * bradleyTerryNegLogLik W θ := by
  simp only [bradleyTerryNegLogLik_def, mul_assoc, ← Finset.mul_sum]

end LogLikelihood

/-! ### Centered subspace and Zermelo–Ford first-order conditions -/

section CenteredSet

/-- Centered log-strength gauge subspace `{θ : EuclideanSpace ℝ ι | ∑ i, θ i = 0}`. -/
def bradleyTerryCenteredSet (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {θ | ∑ i : ι, θ i = 0}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.bradleyTerryCenteredSet`. -/
theorem bradleyTerryCenteredSet_def (ι : Type*) [Fintype ι] :
    bradleyTerryCenteredSet ι = {θ | ∑ i : ι, θ i = 0} := by
  rfl

end CenteredSet

section CenteredAndFOC

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `PaperLib.ProbabilityTheory.bradleyTerryCenteredSet`. -/
@[simp, grind =]
theorem mem_bradleyTerryCenteredSet_iff {θ : EuclideanSpace ℝ ι} :
    θ ∈ bradleyTerryCenteredSet ι ↔ ∑ i : ι, θ i = 0 := by
  rfl

/-- The origin `0` belongs to `PaperLib.ProbabilityTheory.bradleyTerryCenteredSet ι`. -/
theorem zero_mem_bradleyTerryCenteredSet :
    (0 : EuclideanSpace ℝ ι) ∈ bradleyTerryCenteredSet ι := by
  simp

/-- `PaperLib.ProbabilityTheory.bradleyTerryCenteredSet ι` is convex. -/
theorem convex_bradleyTerryCenteredSet : Convex ℝ (bradleyTerryCenteredSet ι) := by
  intro u hu v hv a b _ _ _
  rw [mem_bradleyTerryCenteredSet_iff] at hu hv ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hu, hv, mul_zero, add_zero]

/-- `PaperLib.ProbabilityTheory.bradleyTerryCenteredSet ι` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_bradleyTerryCenteredSet : IsClosed (bradleyTerryCenteredSet ι) := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ ι ↦ ∑ i : ι, θ i) :=
    continuous_multiset_sum Finset.univ.val fun i _ ↦
      PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i
  exact isClosed_singleton.preimage hcont

private noncomputable def centerShift (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  φ + WithLp.toLp 2 (fun _ : ι ↦ -((∑ i : ι, φ i) / (Fintype.card ι : ℝ)))

private lemma centerShift_mem (φ : EuclideanSpace ℝ ι) :
    centerShift φ ∈ bradleyTerryCenteredSet ι := by
  rw [mem_bradleyTerryCenteredSet_iff, centerShift]
  by_cases hι : Nonempty ι
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [PiLp.add_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_neg]
    field_simp
    ring
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp

private lemma bradleyTerryNegLogLik_centerShift (W : ι → ι → ℝ) (φ : EuclideanSpace ℝ ι) :
    bradleyTerryNegLogLik W (centerShift φ) = bradleyTerryNegLogLik W φ :=
  bradleyTerryNegLogLik_add_const W φ _

/-- Minimization of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik W` on
`PaperLib.ProbabilityTheory.bradleyTerryCenteredSet ι` is equivalent to unconstrained minimization
on `Set.univ`. -/
theorem isMinOn_bradleyTerryCenteredSet_iff_univ (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet ι) θ ↔
      IsMinOn (bradleyTerryNegLogLik W) Set.univ θ := by
  refine ⟨fun h φ _ ↦ ?_, fun h φ _ ↦ h (Set.mem_univ φ)⟩
  calc
    bradleyTerryNegLogLik W θ ≤ bradleyTerryNegLogLik W (centerShift φ) :=
      h (centerShift_mem φ)
    _ = bradleyTerryNegLogLik W φ := bradleyTerryNegLogLik_centerShift W φ

/-- Zermelo–Ford first-order optimality condition for positive strengths `π : ι → ℝ`:
`(∀ i, 0 < π i)` and for every `k : ι`, total observed wins equal total expected wins,
`∑ j, W k j = ∑ j, (W k j + W j k) * (π k / (π k + π j))`. -/
def bradleyTerryFOC (W : ι → ι → ℝ) (π : ι → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ ∀ k : ι, ∑ j : ι, W k j = ∑ j : ι, (W k j + W j k) * (π k / (π k + π j))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.bradleyTerryFOC`. -/
theorem bradleyTerryFOC_def (W : ι → ι → ℝ) (π : ι → ℝ) :
    bradleyTerryFOC W π =
      ((∀ i, 0 < π i) ∧
        ∀ k : ι, ∑ j : ι, W k j = ∑ j : ι, (W k j + W j k) * (π k / (π k + π j))) := by
  rfl

/-- Detailed-balance equivalence for `PaperLib.ProbabilityTheory.bradleyTerryFOC`:
`∑ j, W k j * (π j / (π k + π j)) = ∑ j, W j k * (π k / (π k + π j))` for all `k`. -/
theorem bradleyTerryFOC_iff_balance (W : ι → ι → ℝ) (π : ι → ℝ) :
    bradleyTerryFOC W π ↔
      (∀ i, 0 < π i) ∧
        ∀ k : ι, ∑ j : ι, W k j * (π j / (π k + π j)) = ∑ j : ι, W j k * (π k / (π k + π j)) := by
  rw [bradleyTerryFOC_def]
  refine and_congr_right fun hπ ↦ forall_congr' fun k ↦ ?_
  have hsum :
      ∑ j : ι, W k j =
        ∑ j : ι, W k j * (π k / (π k + π j)) + ∑ j : ι, W k j * (π j / (π k + π j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : π k + π j ≠ 0 := (add_pos (hπ k) (hπ j)).ne'
    calc
      W k j = W k j * ((π k + π j) / (π k + π j)) := by rw [div_self hden, mul_one]
      _ = W k j * (π k / (π k + π j)) + W k j * (π j / (π k + π j)) := by
          rw [add_div, mul_add]
  have hrhs :
      ∑ j : ι, (W k j + W j k) * (π k / (π k + π j)) =
        ∑ j : ι, W k j * (π k / (π k + π j)) + ∑ j : ι, W j k * (π k / (π k + π j)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsum, hrhs, add_left_cancel_iff]

/-- Positive scale invariance of `PaperLib.ProbabilityTheory.bradleyTerryFOC` under `π ↦ c • π`
(`c > 0`). -/
theorem bradleyTerryFOC_smul_pos (W : ι → ι → ℝ) (π : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    bradleyTerryFOC W (c • π) ↔ bradleyTerryFOC W π := by
  simp only [bradleyTerryFOC_def, Pi.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun k ↦ ?_)
  · exact ⟨fun h ↦ pos_of_mul_pos_right h hc.le, fun h ↦ mul_pos hc h⟩
  · have heq :
        ∑ j : ι, (W k j + W j k) * (c * π k / (c * π k + c * π j)) =
          ∑ j : ι, (W k j + W j k) * (π k / (π k + π j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_add, mul_div_mul_left (π k) (π k + π j) hc.ne']
    rw [heq]

/-- Positive weight-rescaling invariance of `PaperLib.ProbabilityTheory.bradleyTerryFOC`. -/
theorem bradleyTerryFOC_smul_weights (W : ι → ι → ℝ) (π : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    bradleyTerryFOC (fun i j ↦ c * W i j) π ↔ bradleyTerryFOC W π := by
  rw [bradleyTerryFOC_def, bradleyTerryFOC_def]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hl : ∑ j : ι, c * W k j = c * ∑ j : ι, W k j := by rw [← Finset.mul_sum]
  have hr :
      ∑ j : ι, (c * W k j + c * W j k) * (π k / (π k + π j)) =
        c * ∑ j : ι, (W k j + W j k) * (π k / (π k + π j)) := by
    simp_rw [← mul_add, mul_assoc, ← Finset.mul_sum]
  rw [hl, hr]
  exact mul_right_inj' hc.ne'

end CenteredAndFOC

/-! ### Continuity, convexity, strict convexity, and optimality equivalence -/

section ConvexityAndFOC

variable {ι : Type*} [Fintype ι]

/-- Global continuity of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik W`. -/
@[fun_prop]
theorem continuous_bradleyTerryNegLogLik (W : ι → ι → ℝ) :
    Continuous (bradleyTerryNegLogLik W) := by
  have heq :
      bradleyTerryNegLogLik W =
        ridgePairedLoss W
          (fun _ _ z ↦
            -adjacentCategoryLogLik Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z)
          0 :=
    funext (bradleyTerryNegLogLik_eq_ridgePairedLoss W)
  rw [heq]
  refine continuous_ridgePairedLoss W (fun _ _ ↦ ?_) 0
  exact (continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_adjacentCategoryLogLik Finset.univ_nonempty
      (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z).neg.continuousAt)

/-- Global convexity of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik W` on `EuclideanSpace ℝ
ι` when all weights `W i j` are nonnegative. -/
theorem convexOn_univ_bradleyTerryNegLogLik {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j) :
    ConvexOn ℝ Set.univ (bradleyTerryNegLogLik W) := by
  have heq :
      bradleyTerryNegLogLik W =
        fun θ : EuclideanSpace ℝ ι ↦
          ∑ i, ∑ j, W i j *
            (-adjacentCategoryLogLik Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1
              (θ i - θ j)) := by
    ext θ
    rw [bradleyTerryNegLogLik_eq_ridgePairedLoss, ridgePairedLoss_def, zero_div, zero_mul, add_zero]
  rw [heq]
  exact convexOn_univ_sum_pairedLoss hw fun _ _ ↦
    convexOn_univ_neg_adjacentCategoryLogLik Finset.univ_nonempty
      (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1

omit [Fintype ι] in
private lemma eq_of_adj_const {W : ι → ι → ℝ} (hsc : (winDigraph W).IsStronglyConnected)
    {d : ι → ℝ} (hd : ∀ i j, (winDigraph W).Adj i j → d i = d j) (i j : ι) :
    d i = d j := by
  have hgen : ∀ {a b : ι}, Relation.ReflTransGen (winDigraph W).Adj a b → d a = d b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hd _ _ hbc)
  exact hgen (hsc i j)

private lemma log_one_add_exp_neg_sub (a b : ℝ) :
    Real.log (1 + Real.exp (b - a)) =
      -adjacentCategoryLogLik Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 (a - b) := by
  rw [neg_adjacentCategoryLogLik_eq_log_one_add_exp_neg, neg_sub]

/-- Strict convexity of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik W` on
`PaperLib.ProbabilityTheory.bradleyTerryCenteredSet ι` when `W` is nonnegative and `winDigraph W` is
strongly connected. -/
theorem strictConvexOn_centered_bradleyTerryNegLogLik {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hsc : (winDigraph W).IsStronglyConnected) :
    StrictConvexOn ℝ (bradleyTerryCenteredSet ι) (bradleyTerryNegLogLik W) := by
  refine ⟨convex_bradleyTerryCenteredSet, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hloss_strict :
      StrictConvexOn ℝ Set.univ
        (fun z ↦
          -adjacentCategoryLogLik Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z) :=
    strictConvexOn_univ_neg_adjacentCategoryLogLik (fun _ : Fin 2 ↦ (0 : ℝ))
      (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2)) (by norm_num) 1
  have hpair_le (i j : ι) :
      W i j * Real.log (1 + Real.exp ((a • u + b • v) j - (a • u + b • v) i)) ≤
        a * (W i j * Real.log (1 + Real.exp (u j - u i))) +
          b * (W i j * Real.log (1 + Real.exp (v j - v i))) := by
    rw [log_one_add_exp_neg_sub, log_one_add_exp_neg_sub, log_one_add_exp_neg_sub]
    have hlin : (a • u + b • v) i - (a • u + b • v) j = a * (u i - u j) + b * (v i - v j) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    have hcv := hloss_strict.convexOn.2 (Set.mem_univ (u i - u j)) (Set.mem_univ (v i - v j))
      ha.le hb.le hab
    simp only [smul_eq_mul] at hcv
    calc
      W i j * (-adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1
          (a * (u i - u j) + b * (v i - v j)))
        ≤ W i j *
            (a * (-adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1
                (u i - u j)) +
              b * (-adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1
                (v i - v j))) := mul_le_mul_of_nonneg_left hcv (hw i j)
      _ = _ := by ring
  have hex_strict : ∃ p : ι × ι,
      W p.1 p.2 * Real.log (1 + Real.exp ((a • u + b • v) p.2 - (a • u + b • v) p.1)) <
        a * (W p.1 p.2 * Real.log (1 + Real.exp (u p.2 - u p.1))) +
          b * (W p.1 p.2 * Real.log (1 + Real.exp (v p.2 - v p.1))) := by
    by_contra hnone
    push Not at hnone
    have hdiff_eq : ∀ i j : ι, (winDigraph W).Adj i j → u i - v i = u j - v j := by
      intro i j hij
      have hpos_w : 0 < W i j := (winDigraph_adj W i j).mp hij
      by_contra hne
      have hdiff_ne : u i - u j ≠ v i - v j := fun heq ↦ hne (by linarith)
      have hstrict := hloss_strict.2 (Set.mem_univ (u i - u j)) (Set.mem_univ (v i - v j))
        hdiff_ne ha hb hab
      have hlin : (a • u + b • v) i - (a • u + b • v) j = a * (u i - u j) + b * (v i - v j) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hlt :
          W i j * Real.log (1 + Real.exp ((a • u + b • v) j - (a • u + b • v) i)) <
            a * (W i j * Real.log (1 + Real.exp (u j - u i))) +
              b * (W i j * Real.log (1 + Real.exp (v j - v i))) := by
        rw [log_one_add_exp_neg_sub, log_one_add_exp_neg_sub, log_one_add_exp_neg_sub, hlin]
        simp only [smul_eq_mul] at hstrict
        calc
          W i j * (-adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1
              (a * (u i - u j) + b * (v i - v j)))
            < W i j *
                (a * (-adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1
                    (u i - u j)) +
                  b * (-adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1
                    (v i - v j))) := mul_lt_mul_of_pos_left hstrict hpos_w
          _ = _ := by ring
      exact hlt.not_ge (hnone (i, j))
    have hneq_coord : ∃ i₀ : ι, u i₀ ≠ v i₀ := by
      by_contra halleq
      push Not at halleq
      exact huv (PiLp.ext halleq)
    obtain ⟨i₀, hi₀⟩ := hneq_coord
    have hconst : ∀ i : ι, u i - v i = u i₀ - v i₀ := fun i ↦
      eq_of_adj_const hsc hdiff_eq i i₀
    have hsum_zero : ∑ i : ι, (u i - v i) = 0 := by
      rw [Finset.sum_sub_distrib, (mem_bradleyTerryCenteredSet_iff).mp hu,
        (mem_bradleyTerryCenteredSet_iff).mp hv, sub_self]
    rw [Finset.sum_congr rfl (fun i _ ↦ hconst i), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum_zero
    have : Nonempty ι := ⟨i₀⟩
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hc0 : u i₀ - v i₀ = 0 := (mul_eq_zero.mp hsum_zero).resolve_left hcard
    exact hi₀ (sub_eq_zero.mp hc0)
  obtain ⟨⟨i₀, j₀⟩, hlt_pair⟩ := hex_strict
  rw [bradleyTerryNegLogLik_def, bradleyTerryNegLogLik_def, bradleyTerryNegLogLik_def]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_lt_sum (fun p _ ↦ hpair_le p.1 p.2) ⟨(i₀, j₀), Finset.mem_univ _, ?_⟩
  exact hlt_pair

private lemma one_sub_acMean_bin_eq (z : ℝ) :
    -(1 - adjacentCategoryMean Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] z) =
      -(1 / (1 + Real.exp z)) := by
  rw [adjacentCategoryMean_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, one_mul,
    adjacentCategoryProb_def, Finset.softmax_apply, Fin.sum_univ_two, Real.exp_zero]
  field_simp
  ring

private lemma neg_inv_one_add_exp_sub_eq (a b : ℝ) :
    -(1 / (1 + Real.exp (a - b))) = -(Real.exp b / (Real.exp a + Real.exp b)) := by
  have hb : 0 < Real.exp b := Real.exp_pos b
  rw [Real.exp_sub]
  field_simp [hb.ne']
  rw [add_comm (Real.exp b) (Real.exp a)]

/-- Explicit Hilbert-space gradient of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik W` at `θ`.
-/
theorem hasGradientAt_bradleyTerryNegLogLik (W : ι → ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (bradleyTerryNegLogLik W)
      (WithLp.toLp 2 fun k : ι ↦
        ∑ j : ι, (W j k * (Real.exp (θ k) / (Real.exp (θ k) + Real.exp (θ j))) -
          W k j * (Real.exp (θ j) / (Real.exp (θ k) + Real.exp (θ j))))) θ := by
  let loss : ι → ι → ℝ → ℝ := fun _ _ z ↦
    -adjacentCategoryLogLik Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z
  let loss' : ι → ι → ℝ → ℝ := fun _ _ z ↦
    -(1 - adjacentCategoryMean Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] z)
  have hderiv : ∀ i j z, HasDerivAt (loss i j) (loss' i j z) z := fun _ _ z ↦ by
    simpa only [loss, loss', Matrix.cons_val_one, Matrix.cons_val_zero] using
      (hasDerivAt_adjacentCategoryLogLik Finset.univ_nonempty
        (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z).fun_neg
  have hg := hasGradientAt_ridgePairedLoss W hderiv 0 θ
  have heq_fun : bradleyTerryNegLogLik W = ridgePairedLoss W loss 0 :=
    funext (bradleyTerryNegLogLik_eq_ridgePairedLoss W)
  have heq_grad :
      ridgePairedLossGrad W loss' 0 θ =
        WithLp.toLp 2 fun k : ι ↦
          ∑ j : ι, (W j k * (Real.exp (θ k) / (Real.exp (θ k) + Real.exp (θ j))) -
            W k j * (Real.exp (θ j) / (Real.exp (θ k) + Real.exp (θ j)))) := by
    ext k
    rw [ridgePairedLossGrad_apply, PiLp.toLp_apply, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [loss', one_sub_acMean_bin_eq, neg_inv_one_add_exp_sub_eq]
    rw [add_comm (Real.exp (θ j)) (Real.exp (θ k))]
    ring
  rw [heq_fun, ← heq_grad]
  exact hg

/-- Unconstrained global minimization of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik W` on
`EuclideanSpace ℝ ι` is equivalent to `PaperLib.ProbabilityTheory.bradleyTerryFOC W` at `exp ∘ θ`.
-/
theorem isMinOn_univ_bradleyTerryNegLogLik_iff_foc {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (θ : EuclideanSpace ℝ ι) :
    IsMinOn (bradleyTerryNegLogLik W) Set.univ θ ↔
      bradleyTerryFOC W (fun i ↦ Real.exp (θ i)) := by
  let loss : ι → ι → ℝ → ℝ := fun _ _ z ↦
    -adjacentCategoryLogLik Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z
  let loss' : ι → ι → ℝ → ℝ := fun _ _ z ↦
    -(1 - adjacentCategoryMean Finset.univ (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] z)
  have hconv : ∀ i j, ConvexOn ℝ Set.univ (loss i j) := fun _ _ ↦
    convexOn_univ_neg_adjacentCategoryLogLik Finset.univ_nonempty
      (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1
  have hderiv : ∀ i j z, HasDerivAt (loss i j) (loss' i j z) z := fun _ _ z ↦ by
    simpa only [loss, loss', Matrix.cons_val_one, Matrix.cons_val_zero] using
      (hasDerivAt_adjacentCategoryLogLik Finset.univ_nonempty
        (fun _ : Fin 2 ↦ (0 : ℝ)) ![0, (1 : ℝ)] 1 z).fun_neg
  have heq_fun : bradleyTerryNegLogLik W = ridgePairedLoss W loss 0 :=
    funext (bradleyTerryNegLogLik_eq_ridgePairedLoss W)
  rw [heq_fun, isMinOn_univ_ridgePairedLoss_iff hw hconv hderiv (le_refl (0 : ℝ)) θ,
    bradleyTerryFOC_iff_balance]
  refine ⟨fun hk ↦ ⟨fun i ↦ Real.exp_pos (θ i), fun k ↦ ?_⟩, fun ⟨_, hk⟩ k ↦ ?_⟩
  · have h0 := hk k
    simp only [loss', one_sub_acMean_bin_eq, neg_inv_one_add_exp_sub_eq, zero_mul, add_zero] at h0
    have hrew :
        ∑ j : ι, (W j k * (Real.exp (θ k) / (Real.exp (θ j) + Real.exp (θ k))) -
          W k j * (Real.exp (θ j) / (Real.exp (θ k) + Real.exp (θ j)))) = 0 := by
      convert h0 using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hrew
    rw [← hrew]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm (Real.exp (θ j)) (Real.exp (θ k))]
  · have hbal := hk k
    simp only [loss', one_sub_acMean_bin_eq, neg_inv_one_add_exp_sub_eq, zero_mul, add_zero]
    have hrew :
        ∑ j : ι, (W k j * -(Real.exp (θ j) / (Real.exp (θ k) + Real.exp (θ j))) -
            W j k * -(Real.exp (θ k) / (Real.exp (θ j) + Real.exp (θ k)))) =
          ∑ j : ι, W j k * (Real.exp (θ k) / (Real.exp (θ k) + Real.exp (θ j))) -
            ∑ j : ι, W k j * (Real.exp (θ j) / (Real.exp (θ k) + Real.exp (θ j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm (Real.exp (θ j)) (Real.exp (θ k))]
      ring
    rw [hrew, ← hbal, sub_self]

/-- Minimization of `PaperLib.ProbabilityTheory.bradleyTerryNegLogLik W` on
`PaperLib.ProbabilityTheory.bradleyTerryCenteredSet ι` is equivalent to
`PaperLib.ProbabilityTheory.bradleyTerryFOC W` at `exp ∘ θ`. -/
theorem isMinOn_centered_bradleyTerryNegLogLik_iff_foc {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (θ : EuclideanSpace ℝ ι) :
    IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet ι) θ ↔
      bradleyTerryFOC W (fun i ↦ Real.exp (θ i)) :=
  (isMinOn_bradleyTerryCenteredSet_iff_univ W θ).trans
    (isMinOn_univ_bradleyTerryNegLogLik_iff_foc hw θ)

/-- Maximization of `PaperLib.ProbabilityTheory.bradleyTerryLogLik W` over the positive orthant
`{p : ι → ℝ | ∀ i, 0 < p i}` is equivalent to `PaperLib.ProbabilityTheory.bradleyTerryFOC W`. -/
theorem isMaxOn_pos_bradleyTerryLogLik_iff_foc {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} π ↔ bradleyTerryFOC W π := by
  let θ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Real.log (π i)
  have hexp : (fun i ↦ Real.exp (θ i)) = π := by
    ext i
    simp [θ, Real.exp_log (hπ i)]
  have hmax_iff :
      IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} π ↔
        IsMinOn (bradleyTerryNegLogLik W) Set.univ θ := by
    constructor
    · intro hmax φ _
      have hpos : (fun i ↦ Real.exp (φ i)) ∈ {p : ι → ℝ | ∀ i, 0 < p i} :=
        fun i ↦ Real.exp_pos (φ i)
      have hle : bradleyTerryLogLik W (fun i ↦ Real.exp (φ i)) ≤ bradleyTerryLogLik W π :=
        hmax hpos
      have hpi : bradleyTerryLogLik W π = -bradleyTerryNegLogLik W θ := by
        rw [bradleyTerryNegLogLik_eq_neg_logLik_exp, hexp, neg_neg]
      have hphi : bradleyTerryNegLogLik W φ =
          -bradleyTerryLogLik W (fun i ↦ Real.exp (φ i)) :=
        bradleyTerryNegLogLik_eq_neg_logLik_exp W φ
      change bradleyTerryNegLogLik W θ ≤ bradleyTerryNegLogLik W φ
      linarith
    · intro hmin p hp
      let φ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Real.log (p i)
      have hp_exp : (fun i ↦ Real.exp (φ i)) = p := by
        ext i
        simp [φ, Real.exp_log (hp i)]
      have hle : bradleyTerryNegLogLik W θ ≤ bradleyTerryNegLogLik W φ :=
        hmin (Set.mem_univ φ)
      rw [bradleyTerryNegLogLik_eq_neg_logLik_exp, bradleyTerryNegLogLik_eq_neg_logLik_exp,
        hp_exp, hexp] at hle
      change bradleyTerryLogLik W p ≤ bradleyTerryLogLik W π
      linarith
  rw [hmax_iff, isMinOn_univ_bradleyTerryNegLogLik_iff_foc hw θ, hexp]

end ConvexityAndFOC

/-! ### Coercivity, existence, uniqueness, and anchor normalization -/

section ExistenceAndUniqueness

variable {ι : Type*} [Fintype ι]

/-- Any two positive global maximizers of `PaperLib.ProbabilityTheory.bradleyTerryLogLik W` under
nonnegative weights `W` and strongly connected `winDigraph W` differ by a positive constant
multiple. -/
theorem isMaxOn_pos_bradleyTerryLogLik_eq_smul {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hsc : (winDigraph W).IsStronglyConnected) {π₁ π₂ : ι → ℝ}
    (hπ₁ : ∀ i, 0 < π₁ i) (hπ₂ : ∀ i, 0 < π₂ i)
    (hmax₁ : IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} π₁)
    (hmax₂ : IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} π₂) :
    ∃ c : ℝ, 0 < c ∧ π₂ = c • π₁ := by
  by_cases hι : Nonempty ι
  · let θ₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Real.log (π₁ i)
    let θ₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Real.log (π₂ i)
    have hfoc₁ : bradleyTerryFOC W (fun i ↦ Real.exp (θ₁ i)) := by
      have hexp : (fun i ↦ Real.exp (θ₁ i)) = π₁ := by
        ext i; simp [θ₁, Real.exp_log (hπ₁ i)]
      rw [hexp]
      exact (isMaxOn_pos_bradleyTerryLogLik_iff_foc hw hπ₁).mp hmax₁
    have hfoc₂ : bradleyTerryFOC W (fun i ↦ Real.exp (θ₂ i)) := by
      have hexp : (fun i ↦ Real.exp (θ₂ i)) = π₂ := by
        ext i; simp [θ₂, Real.exp_log (hπ₂ i)]
      rw [hexp]
      exact (isMaxOn_pos_bradleyTerryLogLik_iff_foc hw hπ₂).mp hmax₂
    have hmin₁ : IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet ι) (centerShift θ₁) :=
      by
      rw [isMinOn_bradleyTerryCenteredSet_iff_univ]
      intro φ _
      change bradleyTerryNegLogLik W (centerShift θ₁) ≤ bradleyTerryNegLogLik W φ
      rw [bradleyTerryNegLogLik_centerShift]
      exact (isMinOn_univ_bradleyTerryNegLogLik_iff_foc hw θ₁).mpr hfoc₁ (Set.mem_univ φ)
    have hmin₂ : IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet ι) (centerShift θ₂) :=
      by
      rw [isMinOn_bradleyTerryCenteredSet_iff_univ]
      intro φ _
      change bradleyTerryNegLogLik W (centerShift θ₂) ≤ bradleyTerryNegLogLik W φ
      rw [bradleyTerryNegLogLik_centerShift]
      exact (isMinOn_univ_bradleyTerryNegLogLik_iff_foc hw θ₂).mpr hfoc₂ (Set.mem_univ φ)
    have heq : centerShift θ₁ = centerShift θ₂ :=
      (strictConvexOn_centered_bradleyTerryNegLogLik hw hsc).eq_of_isMinOn
        hmin₁ hmin₂ (centerShift_mem θ₁) (centerShift_mem θ₂)
    let m₁ : ℝ := (∑ i : ι, θ₁ i) / (Fintype.card ι : ℝ)
    let m₂ : ℝ := (∑ i : ι, θ₂ i) / (Fintype.card ι : ℝ)
    refine ⟨Real.exp (m₂ - m₁), Real.exp_pos _, ?_⟩
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) heq
    simp only [centerShift, PiLp.add_apply] at hi
    have hlog_eq : Real.log (π₂ i) = (m₂ - m₁) + Real.log (π₁ i) := by
      change θ₂ i = (m₂ - m₁) + θ₁ i
      change θ₁ i + -m₁ = θ₂ i + -m₂ at hi
      linarith
    have hexp_eq := congrArg Real.exp hlog_eq
    rw [Real.exp_log (hπ₂ i), Real.exp_add, Real.exp_log (hπ₁ i)] at hexp_eq
    exact hexp_eq
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨1, zero_lt_one, ?_⟩
    ext i
    exact IsEmpty.elim ‹IsEmpty ι› i

/-- Any two positive solutions to `PaperLib.ProbabilityTheory.bradleyTerryFOC W` under nonnegative
weights `W` and strongly connected `winDigraph W` differ by a positive constant multiple. -/
theorem bradleyTerryFOC_eq_smul {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hsc : (winDigraph W).IsStronglyConnected) {π₁ π₂ : ι → ℝ}
    (hfoc₁ : bradleyTerryFOC W π₁) (hfoc₂ : bradleyTerryFOC W π₂) :
    ∃ c : ℝ, 0 < c ∧ π₂ = c • π₁ :=
  isMaxOn_pos_bradleyTerryLogLik_eq_smul hw hsc hfoc₁.1 hfoc₂.1
    ((isMaxOn_pos_bradleyTerryLogLik_iff_foc hw hfoc₁.1).mpr hfoc₁)
    ((isMaxOn_pos_bradleyTerryLogLik_iff_foc hw hfoc₂.1).mpr hfoc₂)

private lemma single_term_le_bradleyTerryNegLogLik {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (θ : EuclideanSpace ℝ ι) (u v : ι) :
    W u v * Real.log (1 + Real.exp (θ v - θ u)) ≤ bradleyTerryNegLogLik W θ := by
  rw [bradleyTerryNegLogLik_def]
  have hterm_nn : ∀ i j : ι, 0 ≤ W i j * Real.log (1 + Real.exp (θ j - θ i)) := fun i j ↦
    mul_nonneg (hw i j) (Real.log_nonneg (by linarith [Real.exp_pos (θ j - θ i)]))
  have h1 :
      W u v * Real.log (1 + Real.exp (θ v - θ u)) ≤
        ∑ j : ι, W u j * Real.log (1 + Real.exp (θ j - θ u)) :=
    Finset.single_le_sum (fun j _ ↦ hterm_nn u j) (Finset.mem_univ v)
  have h2 :
      (∑ j : ι, W u j * Real.log (1 + Real.exp (θ j - θ u))) ≤
        ∑ i : ι, ∑ j : ι, W i j * Real.log (1 + Real.exp (θ j - θ i)) :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
      (Finset.mem_univ u)
  exact h1.trans h2

private lemma norm_le_of_bradleyTerryNegLogLik_le {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hsc : (winDigraph W).IsStronglyConnected) [Nontrivial ι] :
    ∃ α : ℝ, 0 < α ∧ ∀ θ ∈ bradleyTerryCenteredSet ι, α * ‖θ‖ ≤ bradleyTerryNegLogLik W θ := by
  classical
  let E : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ 0 < W p.1 p.2
  have hE : E.Nonempty := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    have hreach : Relation.ReflTransGen (winDigraph W).Adj a b := hsc a b
    have hstep : ∀ {x y : ι}, Relation.ReflTransGen (winDigraph W).Adj x y → x ≠ y →
        ∃ u v : ι, (winDigraph W).Adj u v := by
      intro x y hxy hne
      induction hxy with
      | refl => exact (hne rfl).elim
      | @tail z w _ hzw _ => exact ⟨z, w, hzw⟩
    obtain ⟨u, v, huv⟩ := hstep hreach hab
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (winDigraph_adj W u v).mp huv⟩⟩
  let w₀ : ℝ := E.inf' hE fun p ↦ W p.1 p.2
  have hw₀ : 0 < w₀ := (Finset.lt_inf'_iff hE).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hadj_le : ∀ {u v : ι}, (winDigraph W).Adj u v → ∀ θ : EuclideanSpace ℝ ι,
      θ v - θ u ≤ bradleyTerryNegLogLik W θ / w₀ := by
    intro u v huv θ
    have hu_pos : 0 < W u v := (winDigraph_adj W u v).mp huv
    have hmem_E : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), hu_pos⟩
    have hw_ge : w₀ ≤ W u v := Finset.inf'_le (fun p : ι × ι ↦ W p.1 p.2) hmem_E
    rw [le_div_iff₀ hw₀]
    by_cases hdiff : θ v - θ u ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hdiff hw₀.le).trans
        (bradleyTerryNegLogLik_nonneg hw θ)
    · have hlog_ge : θ v - θ u ≤ Real.log (1 + Real.exp (θ v - θ u)) := by
        conv_lhs => rw [← Real.log_exp (θ v - θ u)]
        exact Real.log_le_log (Real.exp_pos _) (by linarith)
      calc
        (θ v - θ u) * w₀ ≤ w₀ * Real.log (1 + Real.exp (θ v - θ u)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hlog_ge hw₀.le
        _ ≤ W u v * Real.log (1 + Real.exp (θ v - θ u)) :=
          mul_le_mul_of_nonneg_right hw_ge
            (Real.log_nonneg (by linarith [Real.exp_pos (θ v - θ u)]))
        _ ≤ bradleyTerryNegLogLik W θ := single_term_le_bradleyTerryNegLogLik hw θ u v
  have hpair_bound : ∀ θ : EuclideanSpace ℝ ι, ∀ i j : ι,
      θ j - θ i ≤ (Fintype.card ι : ℝ) * (bradleyTerryNegLogLik W θ / w₀) := by
    intro θ i j
    let d : ℝ := bradleyTerryNegLogLik W θ / w₀
    have hd : 0 ≤ d := div_nonneg (bradleyTerryNegLogLik_nonneg hw θ) hw₀.le
    let S : ℕ → Finset ι := fun n ↦ Finset.univ.filter fun k : ι ↦ θ k ≤ θ i + (n : ℝ) * d
    have hi0 : i ∈ S 0 := by
      simp [S]
    have hmono : ∀ n : ℕ, S n ⊆ S (n + 1) := by
      intro n k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, hk.2.trans ?_⟩
      have hle : (n : ℝ) * d ≤ ((n + 1 : ℕ) : ℝ) * d := by
        push_cast
        nlinarith
      linarith
    have hi_mem : ∀ n : ℕ, i ∈ S n := by
      intro n
      induction n with
      | zero => exact hi0
      | succ m ihm => exact hmono m ihm
    have hcard_or : ∀ n : ℕ, S n = Finset.univ ∨ n + 1 ≤ (S n).card := by
      intro n
      induction n with
      | zero =>
        right
        exact Finset.card_pos.mpr ⟨i, hi0⟩
      | succ n ih =>
        rcases ih with hfull | hcard
        · left
          exact Finset.eq_univ_iff_forall.mpr fun k ↦
            hmono n (hfull ▸ Finset.mem_univ k)
        · by_cases hfull : S n = Finset.univ
          · left
            exact Finset.eq_univ_iff_forall.mpr fun k ↦
              hmono n (hfull ▸ Finset.mem_univ k)
          · right
            have hne_set : (S n : Set ι) ≠ Set.univ := by
              intro hset
              apply hfull
              exact Finset.eq_univ_iff_forall.mpr fun k ↦
                Finset.mem_coe.mp (hset ▸ Set.mem_univ k)
            have hne_ne : (S n : Set ι).Nonempty :=
              ⟨i, Finset.mem_coe.mpr (hi_mem n)⟩
            obtain ⟨u, huS, v, hvS, huv⟩ := hsc.exists_adj_mem_notMem hne_ne hne_set
            have hu_mem : u ∈ S n := Finset.mem_coe.mp huS
            have hv_nmem : v ∉ S n := fun h ↦ hvS (Finset.mem_coe.mpr h)
            have hv_mem : v ∈ S (n + 1) := by
              rw [Finset.mem_filter] at hu_mem ⊢
              refine ⟨Finset.mem_univ v, ?_⟩
              have hstep := hadj_le huv θ
              change θ v - θ u ≤ d at hstep
              push_cast
              linarith
            have hssub : S n ⊂ S (n + 1) :=
              Finset.ssubset_iff_of_subset (hmono n) |>.mpr ⟨v, hv_mem, hv_nmem⟩
            exact Nat.succ_le_of_lt (hcard.trans_lt (Finset.card_lt_card hssub))
    have hN : S (Fintype.card ι) = Finset.univ := by
      rcases hcard_or (Fintype.card ι) with h | h
      · exact h
      · exact absurd (h.trans (Finset.card_le_univ _)) (Nat.not_succ_le_self _)
    have hj_mem : j ∈ S (Fintype.card ι) := hN ▸ Finset.mem_univ j
    rw [Finset.mem_filter] at hj_mem
    linarith [hj_mem.2]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨w₀ / (Fintype.card ι : ℝ) ^ 2, div_pos hw₀ (sq_pos_of_pos hcard_pos), fun θ hθ ↦ ?_⟩
  let d : ℝ := bradleyTerryNegLogLik W θ / w₀
  have hcoord : ∀ i : ι, |θ i| ≤ (Fintype.card ι : ℝ) * d := fun i ↦ by
    have hsum0 : ∑ j : ι, θ j = 0 := (mem_bradleyTerryCenteredSet_iff).mp hθ
    have hupper : θ i ≤ (Fintype.card ι : ℝ) * d := by
      have hle : ∑ j : ι, (θ i - θ j) ≤ ∑ _j : ι, (Fintype.card ι : ℝ) * d :=
        Finset.sum_le_sum fun j _ ↦ hpair_bound θ j i
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hsum0, sub_zero] at hle
      exact le_of_mul_le_mul_left hle hcard_pos
    have hlower : -((Fintype.card ι : ℝ) * d) ≤ θ i := by
      have hle : ∑ j : ι, (θ j - θ i) ≤ ∑ _j : ι, (Fintype.card ι : ℝ) * d :=
        Finset.sum_le_sum fun j _ ↦ hpair_bound θ i j
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hsum0, zero_sub] at hle
      have hle' : (Fintype.card ι : ℝ) * (-θ i) ≤
          (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * d) := by
        linarith
      linarith [le_of_mul_le_mul_left hle' hcard_pos]
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hnorm_sq : ‖θ‖ ^ 2 ≤ ((Fintype.card ι : ℝ) ^ 2 * d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : ι, ‖θ i‖ ^ 2
        = ∑ i : ι, (θ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i : ι, ((Fintype.card ι : ℝ) * d) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (θ i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (Fintype.card ι : ℝ) ^ 3 * d ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (Fintype.card ι : ℝ) ^ 4 * d ^ 2 := by
          have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
            exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
          have hpow : (Fintype.card ι : ℝ) ^ 3 ≤ (Fintype.card ι : ℝ) ^ 4 := by
            calc
              (Fintype.card ι : ℝ) ^ 3 = (Fintype.card ι : ℝ) ^ 3 * 1 := (mul_one _).symm
              _ ≤ (Fintype.card ι : ℝ) ^ 3 * (Fintype.card ι : ℝ) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (Fintype.card ι : ℝ) ^ 4 := by ring
          exact mul_le_mul_of_nonneg_right hpow (sq_nonneg d)
      _ = ((Fintype.card ι : ℝ) ^ 2 * d) ^ 2 := by ring
  have hd_nn : 0 ≤ d := div_nonneg (bradleyTerryNegLogLik_nonneg hw θ) hw₀.le
  have hnorm_le : ‖θ‖ ≤ (Fintype.card ι : ℝ) ^ 2 * d :=
    (abs_of_nonneg (norm_nonneg θ)) ▸ (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hcard_pos)]
  calc
    w₀ * ‖θ‖ ≤ w₀ * ((Fintype.card ι : ℝ) ^ 2 * d) :=
      mul_le_mul_of_nonneg_left hnorm_le hw₀.le
    _ = (Fintype.card ι : ℝ) ^ 2 * (w₀ * (bradleyTerryNegLogLik W θ / w₀)) := by ring
    _ = bradleyTerryNegLogLik W θ * (Fintype.card ι : ℝ) ^ 2 := by
        rw [mul_div_cancel₀ _ hw₀.ne', mul_comm]

/-- Unique existence of the centered maximum-likelihood minimizer of
`PaperLib.ProbabilityTheory.bradleyTerryNegLogLik W` on
`PaperLib.ProbabilityTheory.bradleyTerryCenteredSet ι` when `W` is nonnegative and `winDigraph W`
is strongly connected. -/
theorem existsUnique_isMinOn_bradleyTerryNegLogLik {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hsc : (winDigraph W).IsStronglyConnected) :
    ∃! θStar : EuclideanSpace ℝ ι,
      θStar ∈ bradleyTerryCenteredSet ι ∧
        IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet ι) θStar := by
  by_cases hnt : Nontrivial ι
  · obtain ⟨α, hα, hcoerc⟩ := norm_le_of_bradleyTerryNegLogLik_le hw hsc
    let R : ℝ := bradleyTerryNegLogLik W 0 / α
    let K : Set (EuclideanSpace ℝ ι) :=
      bradleyTerryCenteredSet ι ∩ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
    have h0_mem : (0 : EuclideanSpace ℝ ι) ∈ K := by
      refine ⟨zero_mem_bradleyTerryCenteredSet, Metric.mem_closedBall_self ?_⟩
      exact div_nonneg (bradleyTerryNegLogLik_nonneg hw 0) hα.le
    have hK_closed : IsClosed K := isClosed_bradleyTerryCenteredSet.inter Metric.isClosed_closedBall
    have hK_bdd : Bornology.IsBounded K :=
      Metric.isBounded_closedBall.subset Set.inter_subset_right
    have hK_comp : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩
    obtain ⟨θStar, hθStar_K, hθStar_minK⟩ :=
      hK_comp.exists_isMinOn ⟨0, h0_mem⟩ (continuous_bradleyTerryNegLogLik W).continuousOn
    have hθStar_mem : θStar ∈ bradleyTerryCenteredSet ι := hθStar_K.1
    have hθStar_min : IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet ι) θStar := by
      intro θ hθ
      by_cases hball : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
      · exact hθStar_minK ⟨hθ, hball⟩
      · have hgt : R < ‖θ‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le]
          using hball
        have hlt : bradleyTerryNegLogLik W 0 < bradleyTerryNegLogLik W θ := by
          have h1 : α * R < α * ‖θ‖ := mul_lt_mul_of_pos_left hgt hα
          rw [mul_div_cancel₀ _ hα.ne'] at h1
          exact h1.trans_le (hcoerc θ hθ)
        exact (hθStar_minK h0_mem).trans hlt.le
    refine ⟨θStar, ⟨hθStar_mem, hθStar_min⟩, fun θ ⟨hθ_mem, hθ_min⟩ ↦ ?_⟩
    exact (strictConvexOn_centered_bradleyTerryNegLogLik hw hsc).eq_of_isMinOn
      hθ_min hθStar_min hθ_mem hθStar_mem
  · have hsub : Subsingleton ι := not_nontrivial_iff_subsingleton.mp hnt
    have huniq_mem : ∀ θ ∈ bradleyTerryCenteredSet ι, θ = 0 := by
      intro θ hθ
      by_cases hne : Nonempty ι
      · obtain ⟨i₀⟩ := hne
        have hsum := (mem_bradleyTerryCenteredSet_iff).mp hθ
        have huniv : (Finset.univ : Finset ι) = {i₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i₀, fun x _ ↦ hsub.elim x i₀⟩
        simp only [huniv, Finset.sum_singleton] at hsum
        ext i
        rw [hsub.elim i i₀, hsum, PiLp.zero_apply]
      · have : IsEmpty ι := not_nonempty_iff.mp hne
        ext i
        exact IsEmpty.elim ‹IsEmpty ι› i
    refine ⟨0, ⟨zero_mem_bradleyTerryCenteredSet, isMinOn_iff.mpr fun θ hθ ↦ ?_⟩,
      fun θ ⟨hθ, _⟩ ↦ huniq_mem θ hθ⟩
    rw [huniq_mem θ hθ]

/-- Unique existence of the anchor-normalized positive Bradley–Terry MLE `π` with `π i₀ = 1` when
`W` is nonnegative and `winDigraph W` is strongly connected. -/
theorem existsUnique_bradleyTerry_maximizer_at_anchor {W : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hsc : (winDigraph W).IsStronglyConnected) (i₀ : ι) :
    ∃! π : ι → ℝ,
      (∀ i, 0 < π i) ∧ π i₀ = 1 ∧ IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} π := by
  obtain ⟨θStar, ⟨_, hθStar_min⟩, _⟩ := existsUnique_isMinOn_bradleyTerryNegLogLik hw hsc
  let πStar : ι → ℝ := fun i ↦ Real.exp (θStar i - θStar i₀)
  have hπStar_pos : ∀ i, 0 < πStar i := fun i ↦ Real.exp_pos _
  have hπStar_anchor : πStar i₀ = 1 := by simp [πStar]
  have hfoc_exp : bradleyTerryFOC W (fun i ↦ Real.exp (θStar i)) :=
    (isMinOn_centered_bradleyTerryNegLogLik_iff_foc hw θStar).mp hθStar_min
  have hsmul : πStar = Real.exp (-θStar i₀) • (fun i ↦ Real.exp (θStar i)) := by
    ext i
    simp only [πStar, Pi.smul_apply, smul_eq_mul, ← Real.exp_add, neg_add_eq_sub]
  have hfoc_π : bradleyTerryFOC W πStar := by
    rw [hsmul]
    exact (bradleyTerryFOC_smul_pos W (fun i ↦ Real.exp (θStar i)) (Real.exp_pos _)).mpr hfoc_exp
  have hmax_π : IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} πStar :=
    (isMaxOn_pos_bradleyTerryLogLik_iff_foc hw hπStar_pos).mpr hfoc_π
  refine ⟨πStar, ⟨hπStar_pos, hπStar_anchor, hmax_π⟩, fun π ⟨hπ_pos, hπ_anchor, hπ_max⟩ ↦ ?_⟩
  obtain ⟨c, _, hc_eq⟩ :=
    isMaxOn_pos_bradleyTerryLogLik_eq_smul hw hsc hπStar_pos hπ_pos hmax_π hπ_max
  have hc1 : c = 1 := by
    have h0 := congrFun hc_eq i₀
    simp only [Pi.smul_apply, smul_eq_mul, hπ_anchor, hπStar_anchor, mul_one] at h0
    exact h0.symm
  rw [hc_eq, hc1, one_smul]

end ExistenceAndUniqueness

/-! ### Sequential consistency under converging pairwise win weights -/

section Consistency

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- If `W n → WStar` pointwise on a finite index type `ι` and `winDigraph WStar` is strongly
connected, then `winDigraph (W n)` is eventually strongly connected. -/
theorem eventually_isStronglyConnected_winDigraph [Finite ι] {W : ℕ → ι → ι → ℝ}
    {WStar : ι → ι → ℝ}
    (hlim : ∀ i j, Filter.Tendsto (fun n ↦ W n i j) Filter.atTop (𝓝 (WStar i j)))
    (hsc : (winDigraph WStar).IsStronglyConnected) :
    ∀ᶠ n in Filter.atTop, (winDigraph (W n)).IsStronglyConnected := by
  have hpair : ∀ p : ι × ι,
      ∀ᶠ n in Filter.atTop, (winDigraph WStar).Adj p.1 p.2 → (winDigraph (W n)).Adj p.1 p.2 := by
    intro ⟨i, j⟩
    by_cases hij : 0 < WStar i j
    · filter_upwards [(hlim i j).eventually (Ioi_mem_nhds hij)] with n hn _
      exact (winDigraph_adj (W n) i j).mpr hn
    · exact Filter.Eventually.of_forall fun n hadj ↦
        False.elim (hij ((winDigraph_adj WStar i j).mp hadj))
  filter_upwards [(Filter.eventually_all).mpr hpair] with n hn
  exact hsc.mono fun i j hij ↦ hn (i, j) hij

/-- Sequential consistency of the centered Bradley–Terry MLE: if `W n ≥ 0` converges pointwise to
`WStar` with `winDigraph WStar` strongly connected, then eventually `winDigraph (W n)` is strongly
connected and any sequence of centered minimizers `θ n` for `W n` converges to the unique centered
minimizer `θStar` for `WStar`. -/
theorem tendsto_bradleyTerry_centeredMLE {W : ℕ → ι → ι → ℝ} {WStar : ι → ι → ℝ}
    (hw : ∀ n i j, 0 ≤ W n i j)
    (hlim : ∀ i j, Filter.Tendsto (fun n ↦ W n i j) Filter.atTop (𝓝 (WStar i j)))
    (hsc : (winDigraph WStar).IsStronglyConnected)
    {θ : ℕ → EuclideanSpace ℝ ι} {θStar : EuclideanSpace ℝ ι}
    (hθStar_mem : θStar ∈ bradleyTerryCenteredSet ι)
    (hθStar_min : IsMinOn (bradleyTerryNegLogLik WStar) (bradleyTerryCenteredSet ι) θStar)
    (hθ_mem : ∀ᶠ n in Filter.atTop, θ n ∈ bradleyTerryCenteredSet ι)
    (hθ_min : ∀ᶠ n in Filter.atTop,
      IsMinOn (bradleyTerryNegLogLik (W n)) (bradleyTerryCenteredSet ι) (θ n)) :
    (∀ᶠ n in Filter.atTop, (winDigraph (W n)).IsStronglyConnected) ∧
      Filter.Tendsto θ Filter.atTop (𝓝 θStar) := by
  refine ⟨eventually_isStronglyConnected_winDigraph hlim hsc, ?_⟩
  have hwStar : ∀ i j, 0 ≤ WStar i j := fun i j ↦
    ge_of_tendsto (hlim i j) (Filter.Eventually.of_forall fun n ↦ hw n i j)
  by_cases hnt : Nontrivial ι
  · obtain ⟨α, hα, hcoerc⟩ := norm_le_of_bradleyTerryNegLogLik_le hwStar hsc
    have hlow_pair : ∀ p : ι × ι,
        ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) * WStar p.1 p.2 ≤ W n p.1 p.2 := by
      intro ⟨i, j⟩
      by_cases hij : 0 < WStar i j
      · have hlt : (1 / 2 : ℝ) * WStar i j < WStar i j := by linarith
        filter_upwards [(hlim i j).eventually (Ioi_mem_nhds hlt)] with n hn
        exact hn.le
      · have hij0 : WStar i j = 0 := le_antisymm (not_lt.mp hij) (hwStar i j)
        exact Filter.Eventually.of_forall fun n ↦ by simpa [hij0] using hw n i j
    have hupp_pair : ∀ p : ι × ι, ∀ᶠ n in Filter.atTop, W n p.1 p.2 ≤ WStar p.1 p.2 + 1 := by
      intro ⟨i, j⟩
      exact (hlim i j).eventually (Iio_mem_nhds (lt_add_one (WStar i j)))
        |>.mono fun _ hn ↦ hn.le
    let B : ℝ := 2 * ((∑ i : ι, ∑ j : ι, (WStar i j + 1)) * Real.log 2)
    let R : ℝ := B / α
    let K : Set (EuclideanSpace ℝ ι) :=
      bradleyTerryCenteredSet ι ∩ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
    have hK_comp : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_bradleyTerryCenteredSet.inter Metric.isClosed_closedBall,
        Metric.isBounded_closedBall.subset Set.inter_subset_right⟩
    have h_ev_K : ∀ᶠ n in Filter.atTop, θ n ∈ K := by
      filter_upwards [hθ_mem, hθ_min, (Filter.eventually_all).mpr hlow_pair,
        (Filter.eventually_all).mpr hupp_pair] with n hmem hmin hlow hupp
      refine ⟨hmem, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_zero_right]
      have hcomp_obj : (1 / 2 : ℝ) * bradleyTerryNegLogLik WStar (θ n) ≤
          bradleyTerryNegLogLik (W n) (θ n) := by
        rw [bradleyTerryNegLogLik_def, bradleyTerryNegLogLik_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hlow (i, j))
          (Real.log_nonneg (by linarith [Real.exp_pos (θ n j - θ n i)]))
      have h0_le : bradleyTerryNegLogLik (W n) (θ n) ≤ bradleyTerryNegLogLik (W n) 0 :=
        hmin zero_mem_bradleyTerryCenteredSet
      have h0_bound : bradleyTerryNegLogLik (W n) 0 ≤
          (∑ i : ι, ∑ j : ι, (WStar i j + 1)) * Real.log 2 := by
        rw [bradleyTerryNegLogLik_def, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [PiLp.zero_apply, sub_zero, Real.exp_zero, one_add_one_eq_two]
        exact mul_le_mul_of_nonneg_right (hupp (i, j)) (Real.log_nonneg (by norm_num))
      have hle_B : bradleyTerryNegLogLik WStar (θ n) ≤ B := by
        have : (1 / 2 : ℝ) * bradleyTerryNegLogLik WStar (θ n) ≤
            (∑ i : ι, ∑ j : ι, (WStar i j + 1)) * Real.log 2 :=
          hcomp_obj.trans (h0_le.trans h0_bound)
        dsimp only [B]
        linarith
      exact (le_div_iff₀' hα).mpr ((hcoerc (θ n) hmem).trans hle_B)
    refine hK_comp.tendsto_nhds_of_unique_mapClusterPt h_ev_K fun y hy hcl ↦ ?_
    let l : Filter ℕ := Filter.atTop ⊓ Filter.comap θ (𝓝 y)
    have hne_map : (Filter.map θ l).NeBot := by
      rw [show Filter.map θ l = Filter.map θ Filter.atTop ⊓ 𝓝 y from
        Filter.push_pull θ Filter.atTop (𝓝 y), inf_comm]
      exact hcl.neBot
    have : l.NeBot := hne_map.of_map
    have hl_y : Filter.Tendsto θ l (𝓝 y) := tendsto_comap.mono_left inf_le_right
    have hl_W : ∀ i j, Filter.Tendsto (fun n ↦ W n i j) l (𝓝 (WStar i j)) :=
      fun i j ↦ (hlim i j).mono_left inf_le_left
    have hl_obj_y :
        Filter.Tendsto (fun n ↦ bradleyTerryNegLogLik (W n) (θ n)) l
          (𝓝 (bradleyTerryNegLogLik WStar y)) := by
      simp only [bradleyTerryNegLogLik_def]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      refine (hl_W i j).mul ?_
      have hcont_diff :
          Filter.Tendsto (fun n ↦ θ n j - θ n i) l (𝓝 (y j - y i)) :=
        ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).continuousAt.tendsto.comp hl_y).sub
          ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt.tendsto.comp hl_y)
      have hcont_log : Continuous (fun t : ℝ ↦ Real.log (1 + Real.exp t)) :=
        Continuous.log (continuous_const.add Real.continuous_exp) fun t ↦
          (add_pos zero_lt_one (Real.exp_pos t)).ne'
      exact (hcont_log.continuousAt.tendsto).comp hcont_diff
    have hy_min : IsMinOn (bradleyTerryNegLogLik WStar) (bradleyTerryCenteredSet ι) y := by
      intro φ hφ
      have hl_obj_phi :
          Filter.Tendsto (fun n ↦ bradleyTerryNegLogLik (W n) φ) l
            (𝓝 (bradleyTerryNegLogLik WStar φ)) := by
        simp only [bradleyTerryNegLogLik_def]
        refine tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun j _ ↦ ?_
        exact (hl_W i j).mul tendsto_const_nhds
      refine le_of_tendsto_of_tendsto hl_obj_y hl_obj_phi ?_
      have hmin_l : ∀ᶠ n in l,
          IsMinOn (bradleyTerryNegLogLik (W n)) (bradleyTerryCenteredSet ι) (θ n) :=
        hθ_min.filter_mono inf_le_left
      filter_upwards [hmin_l] with n hn
      exact hn hφ
    exact (strictConvexOn_centered_bradleyTerryNegLogLik hwStar hsc).eq_of_isMinOn
      hy_min hθStar_min hy.1 hθStar_mem
  · have hsub : Subsingleton ι := not_nontrivial_iff_subsingleton.mp hnt
    have huniq_mem : ∀ θ' ∈ bradleyTerryCenteredSet ι, θ' = 0 := by
      intro θ' hθ'
      by_cases hne : Nonempty ι
      · obtain ⟨i₀⟩ := hne
        have huniv : (Finset.univ : Finset ι) = {i₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i₀, fun x _ ↦ hsub.elim x i₀⟩
        have hsum := (mem_bradleyTerryCenteredSet_iff).mp hθ'
        simp only [huniv, Finset.sum_singleton] at hsum
        ext i
        rw [hsub.elim i i₀, hsum, PiLp.zero_apply]
      · have : IsEmpty ι := not_nonempty_iff.mp hne
        ext i
        exact IsEmpty.elim ‹IsEmpty ι› i
    have hθStar_zero : θStar = 0 := huniq_mem θStar hθStar_mem
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hθ_mem] with n hn
    rw [huniq_mem (θ n) hn, hθStar_zero]

end Consistency

/-! ### Sharpness and concrete examples -/

section Examples

/- Positive example on `Fin 3`: for the asymmetric directed 3-cycle with weights
`W 0 1 = 12`, `W 1 2 = 12`, and `W 2 0 = 5`, `winDigraph W` is strongly connected,
`θStar = WithLp.toLp 2 ![Real.log 2, 0, -Real.log 2]` is the unique centered minimizer of
`bradleyTerryNegLogLik W`, and `π₀ = ![1, 1/2, 1/4]` is an anchor-normalized positive maximizer of
`bradleyTerryLogLik W` at anchor `0`. -/
example :
    let W : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 12 else if i = 2 ∧ j = 0 then 5 else 0
    let θStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.log 2, 0, -Real.log 2]
    let π₀ : Fin 3 → ℝ := ![1, (1 / 2 : ℝ), (1 / 4 : ℝ)]
    (∀ i j, 0 ≤ W i j) ∧ (winDigraph W).IsStronglyConnected ∧
      θStar ∈ bradleyTerryCenteredSet (Fin 3) ∧
      IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet (Fin 3)) θStar ∧
      (∀ θ ∈ bradleyTerryCenteredSet (Fin 3),
        IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet (Fin 3)) θ → θ = θStar) ∧
      (∀ i, 0 < π₀ i) ∧ π₀ 0 = 1 ∧
      IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} π₀ := by
  intro W θStar π₀
  have hw : ∀ i j, 0 ≤ W i j := by
    intro i j
    dsimp only [W]
    split_ifs <;> norm_num
  have hsc : (winDigraph W).IsStronglyConnected := by
    have h01 : (winDigraph W).Adj 0 1 := by simp [W]
    have h12 : (winDigraph W).Adj 1 2 := by simp [W]
    have h20 : (winDigraph W).Adj 2 0 := by simp [W]
    intro i j
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact (Relation.ReflTransGen.single h12).tail h20
    · exact .refl
    · exact Relation.ReflTransGen.single h12
    · exact Relation.ReflTransGen.single h20
    · exact (Relation.ReflTransGen.single h20).tail h01
    · exact .refl
  have hmem : θStar ∈ bradleyTerryCenteredSet (Fin 3) := by
    rw [mem_bradleyTerryCenteredSet_iff, Fin.sum_univ_three]
    simp [θStar]
  have hexp_eq : (fun i ↦ Real.exp (θStar i)) = ![2, 1, (1 / 2 : ℝ)] := by
    ext i
    fin_cases i <;> simp [θStar, Real.exp_neg, Real.exp_log]
  have hfoc_exp : bradleyTerryFOC W (fun i ↦ Real.exp (θStar i)) := by
    rw [hexp_eq, bradleyTerryFOC_iff_balance]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun k ↦ ?_⟩
    fin_cases k <;> simp [W] <;> norm_num
  have hmin : IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet (Fin 3)) θStar :=
    (isMinOn_centered_bradleyTerryNegLogLik_iff_foc hw θStar).mpr hfoc_exp
  have huniq :
      ∀ θ ∈ bradleyTerryCenteredSet (Fin 3),
        IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet (Fin 3)) θ → θ = θStar :=
    fun θ hθ hθ_min ↦
      (strictConvexOn_centered_bradleyTerryNegLogLik hw hsc).eq_of_isMinOn
        hθ_min hmin hθ hmem
  have hπ₀_pos : ∀ i, 0 < π₀ i := fun i ↦ by fin_cases i <;> norm_num [π₀]
  have hπ₀_smul : π₀ = (1 / 2 : ℝ) • (fun i ↦ Real.exp (θStar i)) := by
    rw [hexp_eq]
    ext i
    fin_cases i <;> norm_num [π₀]
  have hfoc_π₀ : bradleyTerryFOC W π₀ := by
    rw [hπ₀_smul]
    exact (bradleyTerryFOC_smul_pos W _ (by norm_num : (0 : ℝ) < 1 / 2)).mpr hfoc_exp
  have hmax_π₀ : IsMaxOn (bradleyTerryLogLik W) {p | ∀ i, 0 < p i} π₀ :=
    (isMaxOn_pos_bradleyTerryLogLik_iff_foc hw hπ₀_pos).mpr hfoc_π₀
  exact ⟨hw, hsc, hmem, hmin, huniq, hπ₀_pos, rfl, hmax_π₀⟩

/-- Sharpness theorem on `Fin 2`: for the transitive tournament `W 0 1 = 1` (and `0` elsewhere),
weights are nonnegative yet `winDigraph W` is not strongly connected and no centered minimizer of
`bradleyTerryNegLogLik W` exists on `bradleyTerryCenteredSet (Fin 2)`. -/
theorem not_exists_isMinOn_centered_transitive_fin2 :
    let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    (∀ i j, 0 ≤ W i j) ∧ ¬ (winDigraph W).IsStronglyConnected ∧
      ¬ ∃ θ ∈ bradleyTerryCenteredSet (Fin 2),
        IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet (Fin 2)) θ := by
  intro W
  have hw : ∀ i j, 0 ≤ W i j := fun i j ↦ by
    dsimp only [W]
    split_ifs <;> norm_num
  have hnsc : ¬ (winDigraph W).IsStronglyConnected := by
    intro hsc
    cases hsc 1 0 with
    | tail _ hb0 =>
      rw [winDigraph_adj] at hb0
      dsimp only [W] at hb0
      split_ifs at hb0 with h
      · exact Fin.zero_ne_one h.2
      · exact lt_irrefl (0 : ℝ) hb0
  have hno_min :
      ¬ ∃ θ ∈ bradleyTerryCenteredSet (Fin 2),
        IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet (Fin 2)) θ := by
    rintro ⟨θ, hθ, hmin⟩
    let θ' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ 0 + 1, θ 1 - 1]
    have hθ' : θ' ∈ bradleyTerryCenteredSet (Fin 2) := by
      rw [mem_bradleyTerryCenteredSet_iff, Fin.sum_univ_two]
      have hsum := (mem_bradleyTerryCenteredSet_iff).mp hθ
      rw [Fin.sum_univ_two] at hsum
      simp only [θ', Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have heval (φ : EuclideanSpace ℝ (Fin 2)) :
        bradleyTerryNegLogLik W φ = Real.log (1 + Real.exp (φ 1 - φ 0)) := by
      rw [bradleyTerryNegLogLik_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [W]
    have hlt : bradleyTerryNegLogLik W θ' < bradleyTerryNegLogLik W θ := by
      rw [heval θ', heval θ]
      refine Real.log_lt_log (add_pos zero_lt_one (Real.exp_pos _)) ?_
      refine add_lt_add_right (Real.exp_lt_exp.mpr ?_) 1
      simp only [θ', Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    exact hlt.not_ge (hmin hθ')
  exact ⟨hw, hnsc, hno_min⟩

end Examples

end PaperLib.ProbabilityTheory

