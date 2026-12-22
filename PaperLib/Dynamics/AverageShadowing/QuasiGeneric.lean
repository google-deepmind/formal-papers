module

public import PaperLib.Dynamics.AverageShadowing.JoiningMetric
public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Quasi-Generic Points, Subsequence Besicovitch Pseudometrics, and $\bar{\rho}$-Realization

Topological and ergodic infrastructure for empirical orbit averages and Besicovitch pseudometrics
along arbitrary horizon sequences `n : ℕ → ℕ`: subsequence upper density and Besicovitch
pseudometrics with Kwietniak–Łącka–Oprocha equivalence, quasi-generic points and Portmanteau
null-boundary frequency convergence, Bogachev's countable null-boundary topological basis lemma,
the subsequence Besicovitch limit theorem, Babel–Can–Kwietniak–Oprocha realization, and concrete
`Bool` witnesses.

## Main declarations

* `Dynamics.upperDensityAlong`, `Dynamics.besicovitchDistAlong`,
  `Dynamics.orbitBesicovitchDistAlong`, `Dynamics.besicovitchDensityDistAlong`,
  `Dynamics.orbitBesicovitchDensityDistAlong`.
* `Dynamics.IsQuasiGenericPoint`, `Dynamics.genericPoints`,
  `Dynamics.isQuasiGenericPoint_iff_tendsto_occupationProbMeasure`,
  `Dynamics.IsQuasiGenericPoint.unique`, `Dynamics.IsQuasiGenericPoint.mem_invariantProbMeasures`,
  `Dynamics.IsQuasiGenericPoint.tendsto_card_div_of_measure_frontier_eq_zero`.
* `MeasureTheory.exists_countable_isTopologicalBasis_measure_frontier_eq_zero`.
* `Dynamics.joiningDist_le_orbitBesicovitchDistAlong_of_isQuasiGenericPoint`,
  `Dynamics.exists_isQuasiGenericPoint_of_tendsto_orbitBesicovitchDistAlong_zero`.
* `Dynamics.exists_isGenericPoint_orbitBesicovitchDist_eq_joiningDist`,
  `Dynamics.exists_seq_isGenericPoint_orbitBesicovitchDist_eq_joiningDist`,
  `Dynamics.exists_quasiGenericPoint_tendsto_orbitBesicovitchDistAlong_of_tendsto_joiningDist`,
  `Dynamics.exists_nontrivial_quasiGeneric_witnesses`.

## References

* Sejal Babel, Martha Łącka, *On the closedness of ergodic measures in a characteristic class*,
  arXiv:2510.26564 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Dynamics

/-! ### 1. Subsequence Upper Asymptotic Density -/

section UpperDensityAlong

/-- Upper asymptotic density of `S : Set ℕ` along `n : ℕ → ℕ`. -/
noncomputable def upperDensityAlong (n : ℕ → ℕ) (S : Set ℕ) : ℝ :=
  limsup (fun k : ℕ ↦
    (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range (n k))).card /
      (n k : ℝ)) atTop

/-- Definitional unfolding of `Dynamics.upperDensityAlong`. -/
theorem upperDensityAlong_def (n : ℕ → ℕ) (S : Set ℕ) :
    upperDensityAlong n S = limsup (fun k : ℕ ↦
      (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range (n k))).card /
        (n k : ℝ)) atTop := rfl

/-- Unfolding of `Dynamics.upperDensityAlong` using `[DecidablePred (· ∈ S)]`. -/
theorem upperDensityAlong_eq_limsup_filter (n : ℕ → ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    upperDensityAlong n S =
      limsup (fun k : ℕ ↦ ((Finset.range (n k)).filter (fun j ↦ j ∈ S)).card / (n k : ℝ))
        atTop :=
  limsup_congr (Eventually.of_forall fun k ↦ congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / _)
    (@Finset.filter_congr_decidable ℕ (Finset.range (n k)) (fun j ↦ j ∈ S) (Classical.decPred _) _))

private lemma densityRatioAlong_nonneg (n : ℕ → ℕ) (S : Set ℕ) (k : ℕ) : 0 ≤
    (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range (n k))).card /
      (n k : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma densityRatioAlong_le_one (n : ℕ → ℕ) (S : Set ℕ) (k : ℕ) :
    (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range (n k))).card /
      (n k : ℝ) ≤ 1 := by
  rcases eq_or_ne (n k) 0 with hk | hk
  · simp [hk]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))]
    simpa [Finset.card_range] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card
      (@Finset.filter_subset ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range (n k))))

private lemma isBoundedUnder_densityRatioAlong (n : ℕ → ℕ) (S : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range (n k))).card /
        (n k : ℝ)) := isBoundedUnder_of ⟨1, densityRatioAlong_le_one n S⟩

private lemma isCoboundedUnder_densityRatioAlong (n : ℕ → ℕ) (S : Set ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range (n k))).card /
        (n k : ℝ)) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (densityRatioAlong_nonneg n S))

private lemma isBoundedUnder_ge_densityRatioAlong (n : ℕ → ℕ) (S : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦
      (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range (n k))).card /
        (n k : ℝ)) := isBoundedUnder_of ⟨0, densityRatioAlong_nonneg n S⟩

/-- Nonnegativity of `Dynamics.upperDensityAlong`. -/
theorem upperDensityAlong_nonneg (n : ℕ → ℕ) (S : Set ℕ) : 0 ≤ upperDensityAlong n S :=
  le_limsup_of_frequently_le (Frequently.of_forall (densityRatioAlong_nonneg n S))
    (isBoundedUnder_densityRatioAlong n S)

/-- `Dynamics.upperDensityAlong` is bounded above by `1`. -/
theorem upperDensityAlong_le_one (n : ℕ → ℕ) (S : Set ℕ) : upperDensityAlong n S ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_densityRatioAlong n S)
    (Eventually.of_forall (densityRatioAlong_le_one n S))

/-- The empty set has upper density `0` along `n`. -/
@[simp] theorem upperDensityAlong_empty (n : ℕ → ℕ) : upperDensityAlong n ∅ = 0 := by
  rw [upperDensityAlong_eq_limsup_filter]; simp

/-- When `0 < n k` eventually, `Set.univ` has upper density `1` along `n`. -/
theorem upperDensityAlong_univ {n : ℕ → ℕ} (hn : ∀ᶠ k in atTop, 0 < n k) :
    upperDensityAlong n Set.univ = 1 :=
  upperDensityAlong_eq_limsup_filter n Set.univ ▸ (tendsto_const_nhds.congr' (by
    filter_upwards [hn] with k hk
    rw [Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _), Finset.card_range,
      div_self (Nat.cast_ne_zero.mpr hk.ne')])).limsup_eq

/-- Monotonicity of `Dynamics.upperDensityAlong`. -/
theorem upperDensityAlong_mono {n : ℕ → ℕ} {S T : Set ℕ} (hST : S ⊆ T) :
    upperDensityAlong n S ≤ upperDensityAlong n T := by
  refine limsup_le_limsup ?_ (isCoboundedUnder_densityRatioAlong n S)
    (isBoundedUnder_densityRatioAlong n T)
  refine Eventually.of_forall fun k ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (n k))
  exact_mod_cast Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hST hj.2⟩

/-- Finite subadditivity of `Dynamics.upperDensityAlong`. -/
theorem upperDensityAlong_union_le (n : ℕ → ℕ) (S T : Set ℕ) :
    upperDensityAlong n (S ∪ T) ≤ upperDensityAlong n S + upperDensityAlong n T := by
  let r (A : Set ℕ) (k : ℕ) : ℝ :=
    (@Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range (n k))).card / (n k : ℝ)
  have hle : ∀ k : ℕ, r (S ∪ T) k ≤ r S k + r T k := fun k ↦ by
    dsimp [r]; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (n k))
    let f (A : Set ℕ) :=
      @Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range (n k))
    have hsub : f (S ∪ T) ⊆ f S ∪ f T := fun j hj ↦ by
      simp only [f, Finset.mem_filter, Finset.mem_union] at hj ⊢
      exact hj.2.elim (fun h ↦ Or.inl ⟨hj.1, h⟩) (fun h ↦ Or.inr ⟨hj.1, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact (limsup_le_limsup (Eventually.of_forall hle)
    (isCoboundedUnder_densityRatioAlong n (S ∪ T))
    (isBoundedUnder_le_add (isBoundedUnder_densityRatioAlong n S)
      (isBoundedUnder_densityRatioAlong n T))).trans
    (limsup_add_le (isBoundedUnder_ge_densityRatioAlong n S)
      (isBoundedUnder_densityRatioAlong n S)
      (isCoboundedUnder_densityRatioAlong n T) (isBoundedUnder_densityRatioAlong n T))

/-- Along `id`, `upperDensityAlong` coincides with `upperAsymptoticDensity`. -/
@[simp] theorem upperDensityAlong_id (S : Set ℕ) :
    upperDensityAlong id S = upperAsymptoticDensity S := by
  rw [upperDensityAlong_def, upperAsymptoticDensity_def]; rfl

/-- Along `fun k ↦ k + 1`, `upperDensityAlong` coincides with `upperAsymptoticDensity`. -/
@[simp] theorem upperDensityAlong_add_one (S : Set ℕ) :
    upperDensityAlong (fun k ↦ k + 1) S = upperAsymptoticDensity S := by
  change limsup ((fun m : ℕ ↦ (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _)
    (Finset.range m)).card / (m : ℝ)) ∘ (· + 1)) atTop = upperAsymptoticDensity S
  rw [limsup_comp, Filter.map_add_atTop_eq_nat, upperAsymptoticDensity_def]

end UpperDensityAlong

/-! ### 2. Subsequence Cesàro Besicovitch Pseudometric -/

section BesicovitchDistAlong

variable {X : Type*} [PseudoMetricSpace X]

/-- Sequence Besicovitch pseudometric along `n : ℕ → ℕ`. -/
noncomputable def besicovitchDistAlong (n : ℕ → ℕ) (x y : ℕ → X) : ℝ :=
  limsup (fun k : ℕ ↦ (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ)) atTop

/-- Definitional unfolding of `Dynamics.besicovitchDistAlong`. -/
theorem besicovitchDistAlong_def (n : ℕ → ℕ) (x y : ℕ → X) :
    besicovitchDistAlong n x y =
      limsup (fun k : ℕ ↦ (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ)) atTop := rfl

/-- Dynamical orbit Besicovitch pseudometric along `n : ℕ → ℕ` under `T : X → X`. -/
noncomputable def orbitBesicovitchDistAlong (n : ℕ → ℕ) (T : X → X) (x y : X) : ℝ :=
  besicovitchDistAlong n (fun j ↦ T^[j] x) (fun j ↦ T^[j] y)

/-- Definitional unfolding of `Dynamics.orbitBesicovitchDistAlong`. -/
theorem orbitBesicovitchDistAlong_def (n : ℕ → ℕ) (T : X → X) (x y : X) :
    orbitBesicovitchDistAlong n T x y =
      besicovitchDistAlong n (fun j ↦ T^[j] x) (fun j ↦ T^[j] y) := rfl

private lemma cesaroAvgAlong_nonneg (n : ℕ → ℕ) (x y : ℕ → X) (k : ℕ) :
    0 ≤ (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg _)

private lemma isCoboundedUnder_cesaroAvgAlong (n : ℕ → ℕ) (x y : ℕ → X) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ)) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (cesaroAvgAlong_nonneg n x y))

private lemma isBoundedUnder_ge_cesaroAvgAlong (n : ℕ → ℕ) (x y : ℕ → X) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun k ↦ (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ)) :=
  isBoundedUnder_of ⟨0, cesaroAvgAlong_nonneg n x y⟩

private lemma cesaroAvgAlong_le_diam [BoundedSpace X] (n : ℕ → ℕ) (x y : ℕ → X) (k : ℕ) :
    (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ) ≤
      Metric.diam (Set.univ : Set X) := by
  rcases eq_or_ne (n k) 0 with hk | hk
  · simp [hk, Metric.diam_nonneg]
  · have hpos : (0 : ℝ) < n k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
    rw [div_le_iff₀ hpos]
    exact (Finset.sum_le_sum fun _ _ ↦
      Metric.dist_le_diam_of_mem hbdd (Set.mem_univ _) (Set.mem_univ _)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])

private lemma isBoundedUnder_cesaroAvgAlong [BoundedSpace X] (n : ℕ → ℕ) (x y : ℕ → X) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ)) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), cesaroAvgAlong_le_diam n x y⟩

/-- Nonnegativity of `Dynamics.besicovitchDistAlong`. -/
theorem besicovitchDistAlong_nonneg (n : ℕ → ℕ) (x y : ℕ → X) :
    0 ≤ besicovitchDistAlong n x y := by
  rw [besicovitchDistAlong_def, Filter.limsup_eq]
  exact Real.sInf_nonneg fun _ ha ↦
    let ⟨k, hk⟩ := ha.exists; (cesaroAvgAlong_nonneg n x y k).trans hk

/-- Self-distance vanishes for `Dynamics.besicovitchDistAlong`. -/
@[simp] theorem besicovitchDistAlong_self (n : ℕ → ℕ) (x : ℕ → X) :
    besicovitchDistAlong n x x = 0 := by simp [besicovitchDistAlong_def]

/-- Symmetry of `Dynamics.besicovitchDistAlong`. -/
theorem besicovitchDistAlong_comm (n : ℕ → ℕ) (x y : ℕ → X) :
    besicovitchDistAlong n x y = besicovitchDistAlong n y x := by
  simp only [besicovitchDistAlong_def, dist_comm]

/-- Diameter upper bound for `Dynamics.besicovitchDistAlong` on a bounded pseudometric space. -/
theorem besicovitchDistAlong_le_diam [BoundedSpace X] (n : ℕ → ℕ) (x y : ℕ → X) :
    besicovitchDistAlong n x y ≤ Metric.diam (Set.univ : Set X) :=
  limsup_le_of_le (isCoboundedUnder_cesaroAvgAlong n x y)
    (Eventually.of_forall (cesaroAvgAlong_le_diam n x y))

/-- Triangle inequality for `Dynamics.besicovitchDistAlong` on a bounded pseudometric space. -/
theorem besicovitchDistAlong_triangle [BoundedSpace X] (n : ℕ → ℕ) (x y z : ℕ → X) :
    besicovitchDistAlong n x z ≤ besicovitchDistAlong n x y + besicovitchDistAlong n y z := by
  have hle : ∀ k : ℕ, (∑ j ∈ Finset.range (n k), dist (x j) (z j)) / (n k : ℝ) ≤
      (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ) +
        (∑ j ∈ Finset.range (n k), dist (y j) (z j)) / (n k : ℝ) := fun k ↦ by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ ↦ dist_triangle (x j) (y j) (z j)) (Nat.cast_nonneg (n k))
  exact (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_cesaroAvgAlong n x z)
    (isBoundedUnder_le_add (isBoundedUnder_cesaroAvgAlong n x y)
      (isBoundedUnder_cesaroAvgAlong n y z))).trans
    (limsup_add_le (isBoundedUnder_ge_cesaroAvgAlong n x y) (isBoundedUnder_cesaroAvgAlong n x y)
      (isCoboundedUnder_cesaroAvgAlong n y z) (isBoundedUnder_cesaroAvgAlong n y z))

/-- Along `id`, `besicovitchDistAlong` coincides with `besicovitchDist`. -/
@[simp] theorem besicovitchDistAlong_id (x y : ℕ → X) :
    besicovitchDistAlong id x y = besicovitchDist x y := by
  rw [besicovitchDistAlong_def, besicovitchDist_def]; rfl

/-- Along `fun k ↦ k + 1`, `besicovitchDistAlong` coincides with `besicovitchDist`. -/
@[simp] theorem besicovitchDistAlong_add_one (x y : ℕ → X) :
    besicovitchDistAlong (fun k ↦ k + 1) x y = besicovitchDist x y := by
  change limsup ((fun m : ℕ ↦ (∑ j ∈ Finset.range m, dist (x j) (y j)) / (m : ℝ)) ∘ (· + 1))
    atTop = besicovitchDist x y
  rw [limsup_comp, Filter.map_add_atTop_eq_nat, besicovitchDist_def]

/-- Nonnegativity of `Dynamics.orbitBesicovitchDistAlong`. -/
theorem orbitBesicovitchDistAlong_nonneg (n : ℕ → ℕ) (T : X → X) (x y : X) :
    0 ≤ orbitBesicovitchDistAlong n T x y := besicovitchDistAlong_nonneg n _ _

/-- Self-distance vanishes for `Dynamics.orbitBesicovitchDistAlong`. -/
@[simp] theorem orbitBesicovitchDistAlong_self (n : ℕ → ℕ) (T : X → X) (x : X) :
    orbitBesicovitchDistAlong n T x x = 0 := besicovitchDistAlong_self n _

/-- Symmetry of `Dynamics.orbitBesicovitchDistAlong`. -/
theorem orbitBesicovitchDistAlong_comm (n : ℕ → ℕ) (T : X → X) (x y : X) :
    orbitBesicovitchDistAlong n T x y = orbitBesicovitchDistAlong n T y x :=
  besicovitchDistAlong_comm n _ _

/-- Diameter upper bound for `Dynamics.orbitBesicovitchDistAlong` on a bounded space. -/
theorem orbitBesicovitchDistAlong_le_diam [BoundedSpace X] (n : ℕ → ℕ) (T : X → X) (x y : X) :
    orbitBesicovitchDistAlong n T x y ≤ Metric.diam (Set.univ : Set X) :=
  besicovitchDistAlong_le_diam n _ _

/-- Triangle inequality for `Dynamics.orbitBesicovitchDistAlong` on a bounded space. -/
theorem orbitBesicovitchDistAlong_triangle [BoundedSpace X] (n : ℕ → ℕ) (T : X → X) (x y z : X) :
    orbitBesicovitchDistAlong n T x z ≤
      orbitBesicovitchDistAlong n T x y + orbitBesicovitchDistAlong n T y z :=
  besicovitchDistAlong_triangle n _ _ _

/-- Along `id`, `orbitBesicovitchDistAlong` coincides with `orbitBesicovitchDist`. -/
@[simp] theorem orbitBesicovitchDistAlong_id (T : X → X) (x y : X) :
    orbitBesicovitchDistAlong id T x y = orbitBesicovitchDist T x y := by
  rw [orbitBesicovitchDistAlong_def, orbitBesicovitchDist_def, besicovitchDistAlong_id]

/-- Along `fun k ↦ k + 1`, `orbitBesicovitchDistAlong` coincides with `orbitBesicovitchDist`. -/
@[simp] theorem orbitBesicovitchDistAlong_add_one (T : X → X) (x y : X) :
    orbitBesicovitchDistAlong (fun k ↦ k + 1) T x y = orbitBesicovitchDist T x y := by
  rw [orbitBesicovitchDistAlong_def, orbitBesicovitchDist_def, besicovitchDistAlong_add_one]

end BesicovitchDistAlong

/-! ### 3. Subsequence Density-Threshold Pseudometric and KLO Equivalence -/

section BesicovitchDensityDistAlong

variable {X : Type*} [PseudoMetricSpace X]

/-- Density-threshold Besicovitch pseudometric along `n : ℕ → ℕ`. -/
noncomputable def besicovitchDensityDistAlong (n : ℕ → ℕ) (x y : ℕ → X) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ upperDensityAlong n {j : ℕ | δ ≤ dist (x j) (y j)} < δ}

/-- Definitional unfolding of `Dynamics.besicovitchDensityDistAlong`. -/
theorem besicovitchDensityDistAlong_def (n : ℕ → ℕ) (x y : ℕ → X) :
    besicovitchDensityDistAlong n x y =
      sInf {δ : ℝ | 0 < δ ∧ upperDensityAlong n {j : ℕ | δ ≤ dist (x j) (y j)} < δ} := rfl

/-- Dynamical orbit density-threshold Besicovitch pseudometric along `n : ℕ → ℕ` under `T`. -/
noncomputable def orbitBesicovitchDensityDistAlong (n : ℕ → ℕ) (T : X → X) (x y : X) : ℝ :=
  besicovitchDensityDistAlong n (fun j ↦ T^[j] x) (fun j ↦ T^[j] y)

/-- Definitional unfolding of `Dynamics.orbitBesicovitchDensityDistAlong`. -/
theorem orbitBesicovitchDensityDistAlong_def (n : ℕ → ℕ) (T : X → X) (x y : X) :
    orbitBesicovitchDensityDistAlong n T x y =
      besicovitchDensityDistAlong n (fun j ↦ T^[j] x) (fun j ↦ T^[j] y) := rfl

private lemma densitySetAlong_nonempty (n : ℕ → ℕ) (x y : ℕ → X) :
    {δ : ℝ | 0 < δ ∧ upperDensityAlong n {j : ℕ | δ ≤ dist (x j) (y j)} < δ}.Nonempty :=
  ⟨2, by norm_num, (upperDensityAlong_le_one n _).trans_lt (by norm_num)⟩

private lemma densitySetAlong_bddBelow (n : ℕ → ℕ) (x y : ℕ → X) :
    BddBelow {δ : ℝ | 0 < δ ∧ upperDensityAlong n {j : ℕ | δ ≤ dist (x j) (y j)} < δ} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Nonnegativity of `Dynamics.besicovitchDensityDistAlong`. -/
theorem besicovitchDensityDistAlong_nonneg (n : ℕ → ℕ) (x y : ℕ → X) :
    0 ≤ besicovitchDensityDistAlong n x y := Real.sInf_nonneg fun _ h ↦ h.1.le

/-- `Dynamics.besicovitchDensityDistAlong` is bounded above by `1`. -/
theorem besicovitchDensityDistAlong_le_one (n : ℕ → ℕ) (x y : ℕ → X) :
    besicovitchDensityDistAlong n x y ≤ 1 :=
  le_of_forall_pos_le_add fun ε hε ↦ csInf_le (densitySetAlong_bddBelow n x y)
    ⟨by linarith, (upperDensityAlong_le_one n _).trans_lt (by linarith)⟩

/-- Upper bound for `Dynamics.besicovitchDensityDistAlong` from a threshold witness. -/
theorem besicovitchDensityDistAlong_le_of_upperDensityAlong_lt {n : ℕ → ℕ} {x y : ℕ → X} {δ : ℝ}
    (hδ : 0 < δ) (hd : upperDensityAlong n {j : ℕ | δ ≤ dist (x j) (y j)} < δ) :
    besicovitchDensityDistAlong n x y ≤ δ := csInf_le (densitySetAlong_bddBelow n x y) ⟨hδ, hd⟩

/-- Witness extraction below a strict upper bound on `Dynamics.besicovitchDensityDistAlong`. -/
theorem exists_upperDensityAlong_lt_of_besicovitchDensityDistAlong_lt {n : ℕ → ℕ} {x y : ℕ → X}
    {r : ℝ} (hr : besicovitchDensityDistAlong n x y < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ upperDensityAlong n {j : ℕ | δ ≤ dist (x j) (y j)} < δ :=
  let ⟨δ, ⟨hδ0, hδd⟩, hδr⟩ :=
    (csInf_lt_iff (densitySetAlong_bddBelow n x y) (densitySetAlong_nonempty n x y)).mp hr
  ⟨δ, hδ0, hδr, hδd⟩

/-- Direct density-threshold consequence of `besicovitchDensityDistAlong n x y < δ`. -/
theorem upperDensityAlong_lt_of_besicovitchDensityDistAlong_lt {n : ℕ → ℕ} {x y : ℕ → X} {δ : ℝ}
    (h : besicovitchDensityDistAlong n x y < δ) :
    upperDensityAlong n {j : ℕ | δ ≤ dist (x j) (y j)} < δ := by
  obtain ⟨r, _, hrδ, hrd⟩ := exists_upperDensityAlong_lt_of_besicovitchDensityDistAlong_lt h
  exact (upperDensityAlong_mono fun j hj ↦ hrδ.le.trans hj).trans_lt (hrd.trans hrδ)

/-- Direct density-threshold consequence of `orbitBesicovitchDensityDistAlong n T x y < δ`. -/
theorem upperDensityAlong_lt_of_orbitBesicovitchDensityDistAlong_lt {n : ℕ → ℕ} {T : X → X}
    {x y : X} {δ : ℝ} (h : orbitBesicovitchDensityDistAlong n T x y < δ) :
    upperDensityAlong n {j : ℕ | δ ≤ dist (T^[j] x) (T^[j] y)} < δ :=
  upperDensityAlong_lt_of_besicovitchDensityDistAlong_lt h

/-- Self-distance vanishes for `Dynamics.besicovitchDensityDistAlong`. -/
@[simp]
theorem besicovitchDensityDistAlong_self (n : ℕ → ℕ) (x : ℕ → X) :
    besicovitchDensityDistAlong n x x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (besicovitchDensityDistAlong_nonneg n x x)
  rw [zero_add]; refine besicovitchDensityDistAlong_le_of_upperDensityAlong_lt hε ?_
  have hempty : {j : ℕ | ε ≤ dist (x j) (x j)} = ∅ := by ext j; simp [hε.not_ge]
  rwa [hempty, upperDensityAlong_empty]

/-- Symmetry of `Dynamics.besicovitchDensityDistAlong`. -/
theorem besicovitchDensityDistAlong_comm (n : ℕ → ℕ) (x y : ℕ → X) :
    besicovitchDensityDistAlong n x y = besicovitchDensityDistAlong n y x := by
  simp only [besicovitchDensityDistAlong_def, dist_comm]

/-- Triangle inequality for `Dynamics.besicovitchDensityDistAlong`. -/
theorem besicovitchDensityDistAlong_triangle (n : ℕ → ℕ) (x y z : ℕ → X) :
    besicovitchDensityDistAlong n x z ≤
      besicovitchDensityDistAlong n x y + besicovitchDensityDistAlong n y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁0, _, hδ₁d⟩ := exists_upperDensityAlong_lt_of_besicovitchDensityDistAlong_lt
    (lt_add_of_pos_right (besicovitchDensityDistAlong n x y) (half_pos hε))
  obtain ⟨δ₂, hδ₂0, _, hδ₂d⟩ := exists_upperDensityAlong_lt_of_besicovitchDensityDistAlong_lt
    (lt_add_of_pos_right (besicovitchDensityDistAlong n y z) (half_pos hε))
  have hsub : {j : ℕ | δ₁ + δ₂ ≤ dist (x j) (z j)} ⊆
      {j : ℕ | δ₁ ≤ dist (x j) (y j)} ∪ {j : ℕ | δ₂ ≤ dist (y j) (z j)} := fun j hj ↦ by
    by_contra hmem; simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le] at hmem
    linarith [dist_triangle (x j) (y j) (z j), show δ₁ + δ₂ ≤ dist (x j) (z j) from hj]
  have hd : upperDensityAlong n {j : ℕ | δ₁ + δ₂ ≤ dist (x j) (z j)} < δ₁ + δ₂ :=
    (upperDensityAlong_mono hsub).trans_lt
      ((upperDensityAlong_union_le n _ _).trans_lt (add_lt_add hδ₁d hδ₂d))
  linarith [besicovitchDensityDistAlong_le_of_upperDensityAlong_lt (add_pos hδ₁0 hδ₂0) hd]

/-- Along `id`, `besicovitchDensityDistAlong` coincides with `besicovitchDensityDist`. -/
@[simp] theorem besicovitchDensityDistAlong_id (x y : ℕ → X) :
    besicovitchDensityDistAlong id x y = besicovitchDensityDist x y := by
  simp only [besicovitchDensityDistAlong_def, besicovitchDensityDist_def, upperDensityAlong_id]

/-- Along `fun k ↦ k + 1`, `besicovitchDensityDistAlong` coincides with `besicovitchDensityDist`. -/
@[simp] theorem besicovitchDensityDistAlong_add_one (x y : ℕ → X) :
    besicovitchDensityDistAlong (fun k ↦ k + 1) x y = besicovitchDensityDist x y := by
  simp only [besicovitchDensityDistAlong_def, besicovitchDensityDist_def, upperDensityAlong_add_one]

/-- Nonnegativity of `Dynamics.orbitBesicovitchDensityDistAlong`. -/
theorem orbitBesicovitchDensityDistAlong_nonneg (n : ℕ → ℕ) (T : X → X) (x y : X) :
    0 ≤ orbitBesicovitchDensityDistAlong n T x y := besicovitchDensityDistAlong_nonneg n _ _

/-- `Dynamics.orbitBesicovitchDensityDistAlong` is bounded above by `1`. -/
theorem orbitBesicovitchDensityDistAlong_le_one (n : ℕ → ℕ) (T : X → X) (x y : X) :
    orbitBesicovitchDensityDistAlong n T x y ≤ 1 := besicovitchDensityDistAlong_le_one n _ _

/-- Self-distance vanishes for `Dynamics.orbitBesicovitchDensityDistAlong`. -/
@[simp] theorem orbitBesicovitchDensityDistAlong_self (n : ℕ → ℕ) (T : X → X) (x : X) :
    orbitBesicovitchDensityDistAlong n T x x = 0 := besicovitchDensityDistAlong_self n _

/-- Symmetry of `Dynamics.orbitBesicovitchDensityDistAlong`. -/
theorem orbitBesicovitchDensityDistAlong_comm (n : ℕ → ℕ) (T : X → X) (x y : X) :
    orbitBesicovitchDensityDistAlong n T x y = orbitBesicovitchDensityDistAlong n T y x :=
  besicovitchDensityDistAlong_comm n _ _

/-- Triangle inequality for `Dynamics.orbitBesicovitchDensityDistAlong`. -/
theorem orbitBesicovitchDensityDistAlong_triangle (n : ℕ → ℕ) (T : X → X) (x y z : X) :
    orbitBesicovitchDensityDistAlong n T x z ≤
      orbitBesicovitchDensityDistAlong n T x y + orbitBesicovitchDensityDistAlong n T y z :=
  besicovitchDensityDistAlong_triangle n _ _ _

/-- Along `id`, `orbitBesicovitchDensityDistAlong` coincides with `orbitBesicovitchDensityDist`. -/
@[simp] theorem orbitBesicovitchDensityDistAlong_id (T : X → X) (x y : X) :
    orbitBesicovitchDensityDistAlong id T x y = orbitBesicovitchDensityDist T x y := by
  rw [orbitBesicovitchDensityDistAlong_def, orbitBesicovitchDensityDist_def,
    besicovitchDensityDistAlong_id]

/-- Along `fun k ↦ k + 1`, `orbitBesicovitchDensityDistAlong` coincides with
`orbitBesicovitchDensityDist`. -/
@[simp] theorem orbitBesicovitchDensityDistAlong_add_one (T : X → X) (x y : X) :
    orbitBesicovitchDensityDistAlong (fun k ↦ k + 1) T x y =
      orbitBesicovitchDensityDist T x y := by
  rw [orbitBesicovitchDensityDistAlong_def, orbitBesicovitchDensityDist_def,
    besicovitchDensityDistAlong_add_one]

/-- **Kwietniak–Łącka–Oprocha lower comparison along `n`**. -/
theorem besicovitchDensityDistAlong_sq_le_besicovitchDistAlong [BoundedSpace X]
    (n : ℕ → ℕ) (x y : ℕ → X) :
    (besicovitchDensityDistAlong n x y) ^ 2 ≤ besicovitchDistAlong n x y := by
  by_cases h0 : besicovitchDensityDistAlong n x y = 0
  · simp [h0, besicovitchDistAlong_nonneg]
  have hpos := lt_of_le_of_ne (besicovitchDensityDistAlong_nonneg n x y) (Ne.symm h0)
  have hlt : ∀ r : ℝ, 0 < r → r < besicovitchDensityDistAlong n x y →
      r ^ 2 ≤ besicovitchDistAlong n x y := by
    intro r hr0 hr; classical
    let A : Set ℕ := {j : ℕ | r ≤ dist (x j) (y j)}
    let u (k : ℕ) : ℝ :=
      (@Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range (n k))).card /
        (n k : ℝ)
    have hr_le_d : r ≤ upperDensityAlong n A := by
      by_contra hnot; push Not at hnot
      exact (besicovitchDensityDistAlong_le_of_upperDensityAlong_lt hr0 hnot).not_gt hr
    have hterm : ∀ k : ℕ, u k * r ≤
        (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ) := fun k ↦ by
      dsimp [u]; rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      let S := @Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range (n k))
      calc (S.card : ℝ) * r = ∑ _j ∈ S, r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S, dist (x j) (y j) := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j ∈ Finset.range (n k), dist (x j) (y j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ dist_nonneg
    have hmul_le : upperDensityAlong n A * r ≤ limsup (fun k ↦ u k * r) atTop := by
      have hconst := le_limsup_mul (f := atTop) (u := u) (v := fun _ ↦ r)
        (Frequently.of_forall (densityRatioAlong_nonneg n A))
        (isBoundedUnder_densityRatioAlong n A)
        (Eventually.of_forall fun _ ↦ hr0.le) isBoundedUnder_const
      simpa [upperDensityAlong_def, u, liminf_const, Pi.mul_def] using hconst
    exact (sq r).symm ▸ (mul_le_mul_of_nonneg_right hr_le_d hr0.le).trans (hmul_le.trans
      (limsup_le_limsup (Eventually.of_forall hterm) (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun k ↦ mul_nonneg (densityRatioAlong_nonneg n A k) hr0.le))
        (isBoundedUnder_cesaroAvgAlong n x y)))
  by_contra hnot; push Not at hnot
  set d := besicovitchDensityDistAlong n x y
  set ε := min (d / 2) ((d ^ 2 - besicovitchDistAlong n x y) / (4 * d))
  have hε0 : 0 < ε := lt_min (half_pos hpos) (div_pos (sub_pos.mpr hnot) (by linarith))
  have hε_bound : 4 * d * ε ≤ d ^ 2 - besicovitchDistAlong n x y :=
    (le_div_iff₀' (by linarith)).mp (min_le_right _ _)
  have hsq := hlt (d - ε) (sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self hpos)))
    (sub_lt_self d hε0)
  nlinarith [sq_nonneg ε]

/-- **Kwietniak–Łącka–Oprocha orbit lower comparison along `n`**. -/
theorem orbitBesicovitchDensityDistAlong_sq_le_orbitBesicovitchDistAlong [BoundedSpace X]
    (n : ℕ → ℕ) (T : X → X) (x y : X) :
    (orbitBesicovitchDensityDistAlong n T x y) ^ 2 ≤ orbitBesicovitchDistAlong n T x y :=
  besicovitchDensityDistAlong_sq_le_besicovitchDistAlong n _ _

/-- **Kwietniak–Łącka–Oprocha upper comparison along `n`**. -/
theorem besicovitchDistAlong_le_add_diam_mul_besicovitchDensityDistAlong [BoundedSpace X]
    (n : ℕ → ℕ) (x y : ℕ → X) :
    besicovitchDistAlong n x y ≤
      (1 + Metric.diam (Set.univ : Set X)) * besicovitchDensityDistAlong n x y := by
  classical
  set D : ℝ := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1D : 0 < 1 + D := by linarith
  obtain ⟨δ, hδ0, hδlt, hδd⟩ := exists_upperDensityAlong_lt_of_besicovitchDensityDistAlong_lt
    (lt_add_of_pos_right (besicovitchDensityDistAlong n x y) (div_pos hε h1D))
  let A : Set ℕ := {j : ℕ | δ ≤ dist (x j) (y j)}
  have hev_ratio : ∀ᶠ k in atTop,
      (@Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range (n k))).card /
        (n k : ℝ) < δ :=
    eventually_lt_of_limsup_lt hδd (isBoundedUnder_densityRatioAlong n A)
  have hev_avg : ∀ᶠ k in atTop,
      (∑ j ∈ Finset.range (n k), dist (x j) (y j)) / (n k : ℝ) ≤ (1 + D) * δ := by
    filter_upwards [hev_ratio] with k hk_rat
    rcases eq_or_ne (n k) 0 with hk0 | hk0
    · simp only [hk0, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, div_zero]
      exact mul_nonneg h1D.le hδ0.le
    · have hk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      let S : Finset ℕ :=
        @Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range (n k))
      let R : Finset ℕ := Finset.range (n k) \ S
      have hS : ∑ j ∈ S, dist (x j) (y j) ≤ (S.card : ℝ) * D :=
        (Finset.sum_le_sum fun _ _ ↦ Metric.dist_le_diam_of_mem hbdd (Set.mem_univ _)
          (Set.mem_univ _)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hR : ∑ j ∈ R, dist (x j) (y j) ≤ (n k : ℝ) * δ :=
        (Finset.sum_le_sum fun j hj ↦ by
          by_contra hlt; push Not at hlt
          exact (Finset.mem_sdiff.mp hj).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hlt.le⟩)).trans
          (by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr; simpa [Finset.card_range] using
              (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (Finset.sdiff_subset : R ⊆ _)))
      rw [div_le_iff₀ hk_pos, ← Finset.union_sdiff_of_subset
        (@Finset.filter_subset ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range (n k))),
        Finset.sum_union disjoint_sdiff_self_right]
      calc ∑ j ∈ S, dist (x j) (y j) + ∑ j ∈ R, dist (x j) (y j)
          ≤ (S.card : ℝ) * D + (n k : ℝ) * δ := add_le_add hS hR
        _ = (((S.card : ℝ) / (n k : ℝ)) * D + δ) * (n k : ℝ) := by field_simp [hk_pos.ne']
        _ ≤ (δ * D + δ) * (n k : ℝ) := by gcongr
        _ = (1 + D) * δ * (n k : ℝ) := by ring
  have hmul_lt : (1 + D) * δ < (1 + D) * besicovitchDensityDistAlong n x y + ε := by
    nlinarith [mul_lt_mul_of_pos_left hδlt h1D, mul_div_cancel₀ ε h1D.ne']
  exact (limsup_le_of_le (isCoboundedUnder_cesaroAvgAlong n x y) hev_avg).trans hmul_lt.le

/-- **Kwietniak–Łącka–Oprocha orbit upper comparison along `n`**. -/
theorem orbitBesicovitchDistAlong_le_add_diam_mul_orbitBesicovitchDensityDistAlong [BoundedSpace X]
    (n : ℕ → ℕ) (T : X → X) (x y : X) :
    orbitBesicovitchDistAlong n T x y ≤
      (1 + Metric.diam (Set.univ : Set X)) * orbitBesicovitchDensityDistAlong n T x y :=
  besicovitchDistAlong_le_add_diam_mul_besicovitchDensityDistAlong n _ _

/-- Equivalence of zero-distance pairs for `Dynamics.besicovitchDistAlong` and
`Dynamics.besicovitchDensityDistAlong` on a bounded pseudometric space. -/
theorem besicovitchDistAlong_eq_zero_iff_besicovitchDensityDistAlong_eq_zero [BoundedSpace X]
    (n : ℕ → ℕ) (x y : ℕ → X) :
    besicovitchDistAlong n x y = 0 ↔ besicovitchDensityDistAlong n x y = 0 :=
  ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm
    ((besicovitchDensityDistAlong_sq_le_besicovitchDistAlong n x y).trans_eq h) (sq_nonneg _)),
   fun h ↦ le_antisymm
    (by simpa [h] using besicovitchDistAlong_le_add_diam_mul_besicovitchDensityDistAlong n x y)
    (besicovitchDistAlong_nonneg n x y)⟩

/-- Equivalence of zero-distance pairs for `Dynamics.orbitBesicovitchDistAlong` and
`Dynamics.orbitBesicovitchDensityDistAlong` on a bounded pseudometric space. -/
theorem orbitBesicovitchDistAlong_eq_zero_iff_orbitBesicovitchDensityDistAlong_eq_zero
    [BoundedSpace X] (n : ℕ → ℕ) (T : X → X) (x y : X) :
    orbitBesicovitchDistAlong n T x y = 0 ↔ orbitBesicovitchDensityDistAlong n T x y = 0 :=
  besicovitchDistAlong_eq_zero_iff_besicovitchDensityDistAlong_eq_zero n _ _

end BesicovitchDensityDistAlong

/-! ### 4. Quasi-Generic Points and `genericPoints` -/

section QuasiGenericPoints

/-- A point `x : X` is *quasi-generic* along `n : ℕ → ℕ` for `μ : ProbabilityMeasure X` under `T`
if empirical averages of every `f : C(X, ℝ)` along `n` converge to `∫ y, f y ∂μ`. -/
def IsQuasiGenericPoint {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (n : ℕ → ℕ) (T : X → X) (x : X) (μ : ProbabilityMeasure X) : Prop :=
  ∀ f : C(X, ℝ), Tendsto (fun k : ℕ ↦ (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] x))
    atTop (𝓝 (∫ y, f y ∂(μ : Measure X)))

/-- Definitional unfolding of `Dynamics.IsQuasiGenericPoint`. -/
lemma isQuasiGenericPoint_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (n : ℕ → ℕ) (T : X → X) (x : X) (μ : ProbabilityMeasure X) :
    IsQuasiGenericPoint n T x μ =
      (∀ f : C(X, ℝ), Tendsto (fun k : ℕ ↦ (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] x))
        atTop (𝓝 (∫ y, f y ∂(μ : Measure X)))) := rfl

/-- Characterization of `Dynamics.IsQuasiGenericPoint`. -/
@[simp, grind =] lemma isQuasiGenericPoint_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ → ℕ} {T : X → X} {x : X} {μ : ProbabilityMeasure X} :
    IsQuasiGenericPoint n T x μ ↔
      ∀ f : C(X, ℝ), Tendsto (fun k : ℕ ↦ (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] x))
        atTop (𝓝 (∫ y, f y ∂(μ : Measure X))) := Iff.rfl

/-- The set `Gen(μ)` of generic points for `μ : ProbabilityMeasure X` under `T : X → X`. -/
def genericPoints {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (T : X → X) (μ : ProbabilityMeasure X) : Set X := {x : X | IsGenericPoint T x μ}

/-- Definitional unfolding of `Dynamics.genericPoints`. -/
lemma genericPoints_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (μ : ProbabilityMeasure X) :
    genericPoints T μ = {x : X | IsGenericPoint T x μ} := rfl

/-- Membership characterization for `Dynamics.genericPoints`. -/
@[simp, grind =] lemma mem_genericPoints_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {μ : ProbabilityMeasure X} {x : X} :
    x ∈ genericPoints T μ ↔ IsGenericPoint T x μ := Iff.rfl

/-- Any sequence `n` along which a point is quasi-generic is eventually strictly positive. -/
theorem IsQuasiGenericPoint.eventually_pos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ → ℕ} {T : X → X} {x : X} {μ : ProbabilityMeasure X}
    (hx : IsQuasiGenericPoint n T x μ) : ∀ᶠ k in atTop, 0 < n k := by
  have h1 := hx (ContinuousMap.const X 1); simp at h1
  filter_upwards [h1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
  rcases eq_or_ne (n k) 0 with hk0 | hk0
  · simp [hk0] at hk; linarith
  · exact Nat.pos_of_ne_zero hk0

/-- On a compact space, `IsQuasiGenericPoint n T x μ` is equivalent to `0 < n k` eventually
together with weak* convergence of `occupationProbMeasure (fun j ↦ T^[j] x) (n k - 1)` to `μ`. -/
theorem isQuasiGenericPoint_iff_tendsto_occupationProbMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {n : ℕ → ℕ} {T : X → X} {x : X} {μ : ProbabilityMeasure X} :
    IsQuasiGenericPoint n T x μ ↔
      (∀ᶠ k in atTop, 0 < n k) ∧
        Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] x) (n k - 1)) atTop (𝓝 μ) := by
  refine ⟨fun hx ↦ ⟨hx.eventually_pos, ?_⟩, fun ⟨hn, htend⟩ f ↦ ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    refine (hx g.toContinuousMap).congr' ?_
    filter_upwards [hx.eventually_pos] with k hk
    rw [coe_occupationProbMeasure, Nat.sub_add_cancel hk,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ g.continuous.stronglyMeasurable]
    rfl
  · let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend g).congr' ?_
    filter_upwards [hn] with k hk
    rw [coe_occupationProbMeasure, Nat.sub_add_cancel hk,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ g.continuous.stronglyMeasurable]
    rfl

/-- Along `fun k ↦ k + 1`, quasi-genericity on a compact space coincides with `IsGenericPoint`. -/
theorem isQuasiGenericPoint_add_one_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : ProbabilityMeasure X} :
    IsQuasiGenericPoint (fun k ↦ k + 1) T x μ ↔ IsGenericPoint T x μ := by
  rw [isQuasiGenericPoint_iff_tendsto_occupationProbMeasure, isGenericPoint_iff]; simp

/-- Along `id`, quasi-genericity on a compact space coincides with `Dynamics.IsGenericPoint`. -/
theorem isQuasiGenericPoint_id_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : ProbabilityMeasure X} :
    IsQuasiGenericPoint id T x μ ↔ IsGenericPoint T x μ := by
  rw [isQuasiGenericPoint_iff_tendsto_occupationProbMeasure, isGenericPoint_iff]
  exact ⟨fun ⟨_, htend⟩ ↦ by simpa using (tendsto_add_atTop_iff_nat 1
      (f := fun k ↦ occupationProbMeasure (fun j ↦ T^[j] x) (k - 1))).mpr htend,
    fun htend ↦ ⟨eventually_gt_atTop 0, (tendsto_add_atTop_iff_nat 1
      (f := fun k ↦ occupationProbMeasure (fun j ↦ T^[j] x) (k - 1))).mp (by simpa using htend)⟩⟩

/-- Uniqueness of the probability measure for which `x` is quasi-generic along `n`. -/
theorem IsQuasiGenericPoint.unique {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ → ℕ} {T : X → X} {x : X} {μ₁ μ₂ : ProbabilityMeasure X}
    (h₁ : IsQuasiGenericPoint n T x μ₁) (h₂ : IsQuasiGenericPoint n T x μ₂) : μ₁ = μ₂ :=
  ProbabilityMeasure.eq_of_forall_integral_eq fun g ↦
    tendsto_nhds_unique (h₁ g.toContinuousMap) (h₂ g.toContinuousMap)

/-- On a metric space with continuous `T`, if `n → ∞` and `x` is quasi-generic along `n` for `μ`,
then `μ ∈ invariantProbMeasures T`. -/
theorem IsQuasiGenericPoint.mem_invariantProbMeasures {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {x : X} {μ : ProbabilityMeasure X}
    (hx : IsQuasiGenericPoint n T x μ) : μ ∈ invariantProbMeasures T := by
  rw [mem_invariantProbMeasures_iff_forall_integral_eq hT]; intro g
  let f₁ : C(X, ℝ) := g.toContinuousMap.comp ⟨T, hT⟩; let f₂ : C(X, ℝ) := g.toContinuousMap
  have hdiff : Tendsto (fun k : ℕ ↦
      ((n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f₁ (T^[j] x)) -
        ((n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f₂ (T^[j] x))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ((tendsto_const_nhds (x := 2 * ‖g‖)).div_atTop
        (tendsto_natCast_atTop_atTop.comp hn)) (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have htele : ∑ j ∈ Finset.range (n k), (f₁ (T^[j] x) - f₂ (T^[j] x)) =
        g (T^[n k] x) - g x := by
      simpa [f₁, f₂, Function.iterate_succ_apply'] using
        Finset.sum_range_sub (fun j ↦ g (T^[j] x)) (n k)
    rw [htele, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
      linarith [show |g (T^[n k] x)| ≤ ‖g‖ from g.norm_coe_le_norm _,
        show |g x| ≤ ‖g‖ from g.norm_coe_le_norm _])) (Nat.cast_nonneg _)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hx f₁).sub (hx f₂)) hdiff)

/-- **Portmanteau null-boundary frequency convergence**: empirical visit frequencies of a
`μ`-null-boundary set `B` along `n` converge to `(μ : Measure X).real B`. -/
theorem IsQuasiGenericPoint.tendsto_card_div_of_measure_frontier_eq_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ → ℕ} {T : X → X} {x : X} {μ : ProbabilityMeasure X}
    (hx : IsQuasiGenericPoint n T x μ) {B : Set X} (hB : (μ : Measure X) (frontier B) = 0) :
    Tendsto (fun k : ℕ ↦
      ((@Finset.filter ℕ (fun j ↦ T^[j] x ∈ B) (Classical.decPred _) (Finset.range (n k))).card :
        ℝ) / (n k : ℝ)) atTop (𝓝 ((μ : Measure X).real B)) := by
  obtain ⟨hn, htend⟩ := isQuasiGenericPoint_iff_tendsto_occupationProbMeasure.mp hx
  have hB' : μ (frontier B) = 0 := by ext; simp [hB]
  have hport := (NNReal.continuous_coe.tendsto (μ B)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto htend hB')
  have hrhs : ((μ B : ℝ≥0) : ℝ) = (μ : Measure X).real B := by
    rw [ProbabilityMeasure.coeFn_def]; dsimp; rw [ENNReal.coe_toNNReal_eq_toReal]; rfl
  rw [hrhs] at hport; refine hport.congr' ?_
  filter_upwards [hn] with k hk; classical
  change ((occupationProbMeasure (fun j ↦ T^[j] x) (n k - 1) B : ℝ≥0) : ℝ) = _
  rw [occupationProbMeasure_apply, Nat.sub_add_cancel hk, occupationMeasure_def, smul_apply,
    sum_apply, smul_eq_mul]
  have hsum : ∑ j ∈ Finset.range (n k), Measure.dirac (T^[j] x) B =
      ((@Finset.filter ℕ (fun j ↦ T^[j] x ∈ B) (Classical.decPred _)
        (Finset.range (n k))).card : ℝ≥0∞) := by
    simp_rw [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]; rw [Finset.sum_boole]
  rw [hsum, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

end QuasiGenericPoints

end Dynamics

/-! ### 5. Countable Null-Boundary Topological Basis Lemma -/

namespace MeasureTheory

/-- **Bogachev's countable null-boundary topological basis lemma**: for any countable family of
finite Borel measures `(ν i)_{i : ι}` on a compact metric space `X`, there exists a countable
topological basis `β` generating the Borel `σ`-algebra with `ν i (frontier B) = 0` for all `B ∈ β`
and `i : ι`. -/
theorem exists_countable_isTopologicalBasis_measure_frontier_eq_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [Countable ι] (ν : ι → Measure X) [∀ i, IsFiniteMeasure (ν i)] :
    ∃ β : Set (Set X),
      β.Countable ∧
      TopologicalSpace.IsTopologicalBasis β ∧
      MeasurableSpace.generateFrom β = ‹MeasurableSpace X› ∧
      ∀ B ∈ β, ∀ i : ι, ν i (frontier B) = 0 := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hdisj : ∀ y : X, Pairwise (Disjoint on fun r : ℝ ↦ frontier (Metric.ball y r)) := by
    intro y r₁ r₂ hrne; refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hrne ?_
    have hsp : ∀ r : ℝ, z ∈ frontier (Metric.ball y r) → dist z y = r := fun r hz ↦ by
      rw [Metric.isOpen_ball.frontier_eq, Set.mem_sdiff, Metric.mem_ball, not_lt] at hz
      exact le_antisymm (Metric.mem_closedBall.mp
        ((Metric.isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall) hz.1))
        hz.2
    exact (hsp r₁ hz₁).symm.trans (hsp r₂ hz₂)
  let bad : X → Set ℝ := fun y ↦ ⋃ i : ι, {r : ℝ | 0 < ν i (frontier (Metric.ball y r))}
  have hbad_count : ∀ y : X, (bad y).Countable := fun y ↦
    Set.countable_iUnion fun i ↦ Measure.countable_meas_pos_of_disjoint_iUnion
      (fun _ ↦ isClosed_frontier.measurableSet) (hdisj y)
  have hex_rad : ∀ (y : X) (m : ℕ),
      ∃ r ∈ Set.Ioo (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1)), r ∉ bad y := fun y m ↦ by
    set a : ℝ := 1 / ((m : ℝ) + 2); set b : ℝ := 1 / ((m : ℝ) + 1)
    have hab : a < b := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hvol : volume (Set.Ioo a b \ bad y) = ENNReal.ofReal (b - a) := by
      rw [measure_sdiff_null ((hbad_count y).measure_zero volume), Real.volume_Ioo]
    have hpos : 0 < volume (Set.Ioo a b \ bad y) :=
      hvol ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    obtain ⟨r, hrI, hrnot⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨r, hrI, hrnot⟩
  choose rad hrad_Ioo hrad_good using hex_rad
  let β : Set (Set X) := ⋃ y ∈ D, Set.range (fun m : ℕ ↦ Metric.ball y (rad y m))
  have hβ_count : β.Countable := hD_count.biUnion fun _ _ ↦ Set.countable_range _
  have hβ_basis : TopologicalSpace.IsTopologicalBasis β := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro B hB; simp only [β, Set.mem_iUnion, Set.mem_range] at hB
      obtain ⟨_, _, _, rfl⟩ := hB; exact Metric.isOpen_ball
    · intro x U hx hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
      have hm_eps : 2 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
        nlinarith
      obtain ⟨y, hyx, hyD⟩ := hD_dense.inter_open_nonempty
        (Metric.ball x (1 / ((m : ℝ) + 2))) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (by positivity))
      rw [Metric.mem_ball] at hyx
      refine ⟨Metric.ball y (rad y m), Set.mem_biUnion hyD ⟨m, rfl⟩, ?_, fun z hz ↦ ?_⟩
      · rw [Metric.mem_ball, dist_comm]; exact hyx.trans (hrad_Ioo y m).1
      · rw [Metric.mem_ball] at hz; refine hball (Metric.mem_ball.mpr ?_)
        have h1 := (hrad_Ioo y m).2
        have h2 : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hadd : 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
        linarith [dist_triangle z y x, hadd]
  refine ⟨β, hβ_count, hβ_basis,
    hβ_basis.borel_eq_generateFrom.symm.trans BorelSpace.measurable_eq.symm, fun B hB i ↦ ?_⟩
  simp only [β, Set.mem_iUnion, Set.mem_range] at hB; obtain ⟨y, _, m, rfl⟩ := hB
  have hnot := hrad_good y m
  simp only [bad, Set.mem_iUnion, Set.mem_ofPred, not_exists, not_lt, nonpos_iff_eq_zero] at hnot
  exact hnot i

end MeasureTheory

/-! ### 6. Subsequence Besicovitch Limit Theorem -/

namespace Dynamics

section QuasiGenericLimit

private lemma prodMap_iterate {X : Type*} (T : X → X) (j : ℕ) (x y : X) :
    (Prod.map T T)^[j] (x, y) = (T^[j] x, T^[j] y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Prod.map_apply]
    simp [Function.iterate_succ_apply']

private lemma prob_map_eq_of_forall_continuous_integral_eq {Ω₁ Ω₂ : Type*} [TopologicalSpace Ω₁]
    [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁] [MetricSpace Ω₂] [MeasurableSpace Ω₂]
    [BorelSpace Ω₂] {π : Ω₁ → Ω₂} (hπ : Continuous π) (ρ : ProbabilityMeasure Ω₁)
    (η : ProbabilityMeasure Ω₂)
    (h : ∀ f : C(Ω₂, ℝ), ∫ x, f (π x) ∂(ρ : Measure Ω₁) = ∫ y, f y ∂(η : Measure Ω₂)) :
    (ρ : Measure Ω₁).map π = η := by
  let ν₁ : ProbabilityMeasure Ω₂ := ⟨(ρ : Measure Ω₁).map π,
    ⟨by rw [Measure.map_apply hπ.measurable .univ, preimage_univ, measure_univ]⟩⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (ProbabilityMeasure.eq_of_forall_integral_eq (ν₁ := ν₁) (ν₂ := η) fun g ↦ by
      change ∫ y, g y ∂((ρ : Measure Ω₁).map π) = ∫ y, g y ∂(η : Measure Ω₂)
      rw [integral_map hπ.measurable.aemeasurable g.continuous.aestronglyMeasurable]
      exact h g.toContinuousMap)

private lemma exists_strictMono_tendsto_orbitBesicovitchDistAlong
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] (n : ℕ → ℕ) (T : X → X) (x y : X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ (∑ j ∈ Finset.range (n (φ k)), dist (T^[j] x) (T^[j] y)) / (n (φ k) : ℝ))
        atTop (𝓝 (orbitBesicovitchDistAlong n T x y)) := by
  let a : ℕ → ℝ := fun k ↦ (∑ j ∈ Finset.range (n k), dist (T^[j] x) (T^[j] y)) / (n k : ℝ)
  let L : ℝ := orbitBesicovitchDistAlong n T x y
  have hbdd := isBoundedUnder_cesaroAvgAlong n (fun j ↦ T^[j] x) (fun j ↦ T^[j] y)
  have hcobdd := isCoboundedUnder_cesaroAvgAlong n (fun j ↦ T^[j] x) (fun j ↦ T^[j] y)
  have hL_eq : L = limsup a atTop := rfl
  have hfreq : ∀ (k N : ℕ), ∃ m ≥ N, |a m - L| < 1 / ((k : ℝ) + 1) := fun k N ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨m, hm1, hm2, hmN⟩ := ((frequently_lt_of_lt_limsup hcobdd
      (b := L - 1 / ((k : ℝ) + 1)) (by linarith)).and_eventually
      ((eventually_lt_of_limsup_lt (b := L + 1 / ((k : ℝ) + 1)) (by linarith) hbdd).and
        (eventually_ge_atTop N))).exists
    exact ⟨m, hmN, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose nxt hnxt_ge hnxt_abs using hfreq
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (nxt 0 0) (fun m prev ↦ nxt (m + 1) (prev + 1)) k
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hnxt_ge (m + 1) (φ m + 1)),
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_))⟩
  rw [Real.norm_eq_abs]; cases k with
  | zero => simpa [φ] using (hnxt_abs 0 0).le
  | succ m => simpa [φ] using (hnxt_abs (m + 1) (φ m + 1)).le

/-- **Subsequence $\bar{\rho}$ Besicovitch upper bound**: if `n → ∞` and `x, y` are quasi-generic
along `n` for `μ, ν` under continuous `T` on a compact metric space, then
`joiningDist T (μ : Measure X) (ν : Measure X) ≤ orbitBesicovitchDistAlong n T x y`. -/
theorem joiningDist_le_orbitBesicovitchDistAlong_of_isQuasiGenericPoint
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x y : X} {μ ν : ProbabilityMeasure X}
    (hx : IsQuasiGenericPoint n T x μ) (hy : IsQuasiGenericPoint n T y ν) :
    joiningDist T (μ : Measure X) (ν : Measure X) ≤ orbitBesicovitchDistAlong n T x y := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_orbitBesicovitchDistAlong n T x y
  let ρ : ℕ → ProbabilityMeasure (X × X) :=
    fun k ↦ occupationProbMeasure (fun j ↦ (T^[j] x, T^[j] y)) (n (φ k) - 1)
  obtain ⟨lam, ι, hι_mono, hι_lim⟩ := CompactSpace.tendsto_subseq ρ
  let ψ : ℕ → ℕ := φ ∘ ι
  have hψ_top : Tendsto ψ atTop atTop := hφ_mono.tendsto_atTop.comp hι_mono.tendsto_atTop
  have hnψ_top : Tendsto (n ∘ ψ) atTop atTop := hn.comp hψ_top
  have hnψ_pos : ∀ᶠ k in atTop, 1 ≤ n (ψ k) := hnψ_top.eventually (eventually_ge_atTop 1)
  let m : ℕ → ℕ := fun k ↦ n (ψ k) - 1 + 1
  have hm_top : Tendsto m atTop atTop :=
    hnψ_top.congr' (by filter_upwards [hnψ_pos] with k hk; exact (Nat.sub_add_cancel hk).symm)
  have hlam_inv : (lam : Measure (X × X)).map (Prod.map T T) = lam := by
    refine prob_map_eq_of_forall_continuous_integral_eq (hT.prodMap hT) lam lam fun F ↦ ?_
    let Fc : (X × X) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact F
    have hdiff : Tendsto (fun k : ℕ ↦
        ∫ w, F (Prod.map T T w) ∂(ρ (ι k) : Measure (X × X)) -
          ∫ w, F w ∂(ρ (ι k) : Measure (X × X))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds ((tendsto_const_nhds (x := 2 * ‖Fc‖)).div_atTop
          (tendsto_natCast_atTop_atTop.comp hm_top)) (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
      let F' : C(X × X, ℝ) := F.comp ⟨Prod.map T T, hT.prodMap hT⟩
      change ‖∫ w, F' w ∂(occupationMeasure _ (m k)) -
        ∫ w, F w ∂(occupationMeasure _ (m k))‖ ≤ 2 * ‖Fc‖ / (m k : ℝ)
      rw [integral_occupationMeasure_real_of_stronglyMeasurable _ _
          F'.continuous.stronglyMeasurable,
        integral_occupationMeasure_real_of_stronglyMeasurable _ _ F.continuous.stronglyMeasurable,
        ← mul_sub, ← Finset.sum_sub_distrib]
      have htele : ∑ j ∈ Finset.range (m k), (F' (T^[j] x, T^[j] y) - F (T^[j] x, T^[j] y)) =
          F (T^[m k] x, T^[m k] y) - F (x, y) := by
        simpa [F', Prod.map_apply, Function.iterate_succ_apply'] using
          Finset.sum_range_sub (fun j ↦ F (T^[j] x, T^[j] y)) (m k)
      rw [htele, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
        linarith [show |F (T^[m k] x, T^[m k] y)| ≤ ‖Fc‖ from Fc.norm_coe_le_norm _,
          show |F (x, y)| ≤ ‖Fc‖ from Fc.norm_coe_le_norm _])) (Nat.cast_nonneg _)
    have hF1 : Tendsto (fun k ↦ ∫ w, F (Prod.map T T w) ∂(ρ (ι k) : Measure (X × X))) atTop
        (𝓝 (∫ w, F (Prod.map T T w) ∂(lam : Measure (X × X)))) :=
      (ProbabilityMeasure.continuous_integral_of_compactSpace
        (F.comp ⟨Prod.map T T, hT.prodMap hT⟩)).tendsto lam |>.comp hι_lim
    have hF2 : Tendsto (fun k ↦ ∫ w, F w ∂(ρ (ι k) : Measure (X × X))) atTop
        (𝓝 (∫ w, F w ∂(lam : Measure (X × X)))) :=
      (ProbabilityMeasure.continuous_integral_of_compactSpace F).tendsto lam |>.comp hι_lim
    exact sub_eq_zero.mp (tendsto_nhds_unique (hF1.sub hF2) hdiff)
  have hmarg : ∀ {z : X} {γ : ProbabilityMeasure X} {π : X × X → X} (hπ : Continuous π),
      IsQuasiGenericPoint n T z γ → (∀ j, π (T^[j] x, T^[j] y) = T^[j] z) →
      (lam : Measure (X × X)).map π = γ := fun {z γ π} hπ hz hπ_eq ↦
    prob_map_eq_of_forall_continuous_integral_eq hπ lam γ fun f ↦ tendsto_nhds_unique
      ((ProbabilityMeasure.continuous_integral_of_compactSpace
        (f.comp ⟨π, hπ⟩)).tendsto lam |>.comp hι_lim)
      (((hz f).comp hψ_top).congr' (by
        filter_upwards [hnψ_pos] with k hk
        change (n (ψ k) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n (ψ k)), f (T^[j] z) =
          ∫ w : X × X, (f ∘ π) w ∂(occupationMeasure (fun j ↦ (T^[j] x, T^[j] y)) (m k))
        rw [show m k = n (ψ k) from Nat.sub_add_cancel hk,
          integral_occupationMeasure_real_of_stronglyMeasurable _ _
            (f.continuous.comp hπ).stronglyMeasurable]
        simp_rw [Function.comp_apply, hπ_eq]))
  have hdist_eq : ∫ w, dist w.1 w.2 ∂(lam : Measure (X × X)) =
      orbitBesicovitchDistAlong n T x y :=
    tendsto_nhds_unique
      ((ProbabilityMeasure.continuous_integral_of_compactSpace
        (⟨fun w : X × X ↦ dist w.1 w.2, continuous_dist⟩ : C(X × X, ℝ))).tendsto lam |>.comp
        hι_lim)
      ((hφ_lim.comp hι_mono.tendsto_atTop).congr' (by
        filter_upwards [hnψ_pos] with k hk
        change (∑ j ∈ Finset.range (n (ψ k)), dist (T^[j] x) (T^[j] y)) / (n (ψ k) : ℝ) =
          ∫ w : X × X, dist w.1 w.2 ∂(occupationMeasure _ (m k))
        rw [show m k = n (ψ k) from Nat.sub_add_cancel hk,
          integral_occupationMeasure_real_of_stronglyMeasurable _ _
            continuous_dist.stronglyMeasurable, div_eq_inv_mul]))
  exact (joiningDist_le_of_isJoining (isJoining_iff.mpr ⟨lam.prop,
    hmarg continuous_fst hx (fun _ ↦ rfl),
    hmarg continuous_snd hy (fun _ ↦ rfl), hlam_inv⟩)).trans_eq hdist_eq

private lemma exists_const_bound_continuousMap {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : X, |f u - f v| ≤ ε + C * dist u v := by
  let fc : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  refine ⟨2 * ‖fc‖ / δ, by positivity, fun u v ↦ ?_⟩
  by_cases hlt : dist u v < δ
  · have h1 : |f u - f v| < ε := by simpa [Real.dist_eq] using huc hlt
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * ‖fc‖ / δ) (dist_nonneg (x := u) (y := v))]
  · push Not at hlt
    have h2 : |f u - f v| ≤ 2 * ‖fc‖ := (abs_sub _ _).trans (by
      linarith [show |f u| ≤ ‖fc‖ from fc.norm_coe_le_norm u,
        show |f v| ≤ ‖fc‖ from fc.norm_coe_le_norm v])
    have h3 : 2 * ‖fc‖ ≤ (2 * ‖fc‖ / δ) * dist u v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; exact mul_le_mul_of_nonneg_left hlt (by positivity)
    linarith

private lemma eventually_abs_avg_sub_le_orbitBesicovitchDistAlong
    {X : Type*} [MetricSpace X] [CompactSpace X] (n : ℕ → ℕ) (T : X → X)
    (hn : ∀ᶠ k in atTop, 0 < n k) (f : C(X, ℝ)) {ε C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v : X, |f u - f v| ≤ ε + C * dist u v) (u v : X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop,
      |((n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] u)) -
          ((n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] v))| ≤
        ε + C * (orbitBesicovitchDistAlong n T u v + η) := by
  have hev_dist : ∀ᶠ k in atTop,
      (∑ j ∈ Finset.range (n k), dist (T^[j] u) (T^[j] v)) / (n k : ℝ) <
        orbitBesicovitchDistAlong n T u v + η :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hη)
      (isBoundedUnder_cesaroAvgAlong n (fun j ↦ T^[j] u) (fun j ↦ T^[j] v))
  filter_upwards [hn, hev_dist] with k hk hkd
  have hk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hk
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  calc (n k : ℝ)⁻¹ * |∑ j ∈ Finset.range (n k), (f (T^[j] u) - f (T^[j] v))|
      ≤ (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), |f (T^[j] u) - f (T^[j] v)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hk_pos.le)
    _ ≤ (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), (ε + C * dist (T^[j] u) (T^[j] v)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hC _ _) (inv_nonneg.mpr hk_pos.le)
    _ = ε + C * ((∑ j ∈ Finset.range (n k), dist (T^[j] u) (T^[j] v)) / (n k : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul,
          div_eq_inv_mul, mul_left_comm]
    _ ≤ ε + C * (orbitBesicovitchDistAlong n T u v + η) := by gcongr

private lemma exists_frequently_eq_of_frequently_mem_finset {α : Type*} {L : Filter α}
    {f : α → ℕ} {s : Finset ℕ} (hs : ∃ᶠ a in L, f a ∈ s) : ∃ N ∈ s, ∃ᶠ a in L, f a = N := by
  induction s using Finset.cons_induction with
  | empty => simp at hs
  | cons a s _ ih =>
    simp only [Finset.mem_cons] at hs
    exact (frequently_or_distrib.mp hs).elim (fun h ↦ ⟨a, Finset.mem_cons_self a s, h⟩)
      fun h ↦ let ⟨N, hNs, hNf⟩ := ih h; ⟨N, Finset.mem_cons_of_mem hNs, hNf⟩

private lemma eq_of_tendsto_of_frequently_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {u : ℕ → Y} {y c : Y} (htend : Tendsto u atTop (𝓝 y)) (hfreq : ∃ᶠ k in atTop, u k = c) :
    y = c := by
  by_contra hne
  obtain ⟨U, V, hU, _, hyU, hcV, hdisj⟩ := t2_separation hne
  obtain ⟨k, hk_eq, hkU⟩ := (hfreq.and_eventually (htend.eventually (hU.mem_nhds hyU))).exists
  exact Set.disjoint_left.mp hdisj hkU (hk_eq.symm ▸ hcV)

/-- **Subsequence Besicovitch limit theorem**: if each `x_seq m` is quasi-generic along `n` for
`μ_seq m ∈ invariantProbMeasures T` on a compact metric space with continuous `T`, and
`orbitBesicovitchDistAlong n T (x_seq m) x → 0`, then there exists `μ ∈ invariantProbMeasures T`
such that `x` is quasi-generic along `n` for `μ`, `μ_seq → μ` weakly, and ergodicity of all
`μ_seq m` implies ergodicity of `μ`. -/
theorem exists_isQuasiGenericPoint_of_tendsto_orbitBesicovitchDistAlong_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {n : ℕ → ℕ} {x_seq : ℕ → X} {x : X}
    {μ_seq : ℕ → ProbabilityMeasure X}
    (hμ_inv : ∀ m, μ_seq m ∈ invariantProbMeasures T)
    (hqg : ∀ m, IsQuasiGenericPoint n T (x_seq m) (μ_seq m))
    (hconv : Tendsto (fun m ↦ orbitBesicovitchDistAlong n T (x_seq m) x) atTop (𝓝 0)) :
    ∃ μ ∈ invariantProbMeasures T,
      IsQuasiGenericPoint n T x μ ∧
      Tendsto μ_seq atTop (𝓝 μ) ∧
      ((∀ m, μ_seq m ∈ ergodicProbMeasures T) → μ ∈ ergodicProbMeasures T) := by
  have hn_pos : ∀ᶠ k in atTop, 0 < n k := (hqg 0).eventually_pos
  have hcauchy : ∀ f : C(X, ℝ), CauchySeq (fun m ↦ ∫ y, f y ∂(μ_seq m : Measure X)) := by
    intro f; rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨C, hC0, hC⟩ := exists_const_bound_continuousMap f (by positivity : 0 < ε / 8)
    let η : ℝ := ε / (8 * (C + 1))
    have hη : 0 < η := by positivity
    have hCη : C * η < ε / 8 := by
      calc C * η < (C + 1) * (ε / (8 * (C + 1))) := mul_lt_mul_of_pos_right (by linarith) hη
        _ = ε / 8 := by field_simp [show C + 1 ≠ 0 by positivity]
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hconv η hη
    refine ⟨M₀, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hd_bd : ∀ m ≥ M₀, C * orbitBesicovitchDistAlong n T (x_seq m) x ≤ ε / 8 := fun m hm ↦ by
      have hlt := hM₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (orbitBesicovitchDistAlong_nonneg _ _ _ _)] at hlt
      exact (mul_le_mul_of_nonneg_left hlt.le hC0).trans hCη.le
    have hev₁ := eventually_abs_avg_sub_le_orbitBesicovitchDistAlong n T hn_pos f hC0 hC
      (x_seq m₁) x hη
    have hev₂ := eventually_abs_avg_sub_le_orbitBesicovitchDistAlong n T hn_pos f hC0 hC
      (x_seq m₂) x hη
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hqg m₁ f) (ε / 12) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hqg m₂ f) (ε / 12) (by positivity)
    obtain ⟨k, ⟨⟨hk1, hk2⟩, hkK₁⟩, hkK₂⟩ :=
      (((hev₁.and hev₂).and (eventually_ge_atTop K₁)).and (eventually_ge_atTop K₂)).exists
    have hq₁ := hK₁ k hkK₁; have hq₂ := hK₂ k hkK₂
    rw [Real.dist_eq] at hq₁ hq₂ ⊢
    let a₁ := (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] (x_seq m₁))
    let a₂ := (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] (x_seq m₂))
    let ax := (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] x)
    let I₁ := ∫ y, f y ∂(μ_seq m₁ : Measure X); let I₂ := ∫ y, f y ∂(μ_seq m₂ : Measure X)
    change |a₁ - ax| ≤ _ at hk1; change |a₂ - ax| ≤ _ at hk2
    change |a₁ - I₁| < _ at hq₁; change |a₂ - I₂| < _ at hq₂; change |I₁ - I₂| < ε
    have htri : |I₁ - I₂| ≤ |a₁ - I₁| + |a₁ - ax| + |a₂ - ax| + |a₂ - I₂| := by
      calc |I₁ - I₂| = |(I₁ - a₁) + (a₁ - ax) + (ax - a₂) + (a₂ - I₂)| := by ring_nf
        _ ≤ |I₁ - a₁| + |a₁ - ax| + |ax - a₂| + |a₂ - I₂| := by
            linarith [abs_add_le ((I₁ - a₁) + (a₁ - ax) + (ax - a₂)) (a₂ - I₂),
              abs_add_le ((I₁ - a₁) + (a₁ - ax)) (ax - a₂), abs_add_le (I₁ - a₁) (a₁ - ax)]
        _ = |a₁ - I₁| + |a₁ - ax| + |a₂ - ax| + |a₂ - I₂| := by
            rw [abs_sub_comm I₁ a₁, abs_sub_comm ax a₂]
    linarith [hd_bd m₁ hm₁, hd_bd m₂ hm₂,
      mul_add C (orbitBesicovitchDistAlong n T (x_seq m₁) x) η,
      mul_add C (orbitBesicovitchDistAlong n T (x_seq m₂) x) η]
  obtain ⟨μ, hμ_mem, φ, hφ_mono, hφ_lim⟩ :=
    isSeqCompact_of_isCompact_probabilityMeasure (isCompact_invariantProbMeasures hT) hμ_inv
  have hμ_tendsto : Tendsto μ_seq atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy g.toContinuousMap)
    exact (tendsto_nhds_unique (hl.comp hφ_mono.tendsto_atTop)
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim g)) ▸ hl
  have hx_qg : IsQuasiGenericPoint n T x μ := by
    intro f; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨C, hC0, hC⟩ := exists_const_bound_continuousMap f (by positivity : 0 < ε / 4)
    let η : ℝ := ε / (8 * (C + 1)); have hη : 0 < η := by positivity
    have hCη : C * η < ε / 8 := by
      calc C * η < (C + 1) * (ε / (8 * (C + 1))) := mul_lt_mul_of_pos_right (by linarith) hη
        _ = ε / 8 := by field_simp [show C + 1 ≠ 0 by positivity]
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hconv η hη
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_tendsto
        (BoundedContinuousFunction.mkOfCompact f)) (ε / 4) (by positivity)
    let m := max M₁ M₂
    have hdm : C * orbitBesicovitchDistAlong n T (x_seq m) x ≤ ε / 8 := by
      have hlt := hM₁ m (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (orbitBesicovitchDistAlong_nonneg _ _ _ _)] at hlt
      exact (mul_le_mul_of_nonneg_left hlt.le hC0).trans hCη.le
    have him : |∫ y, f y ∂(μ_seq m : Measure X) - ∫ y, f y ∂(μ : Measure X)| < ε / 4 := by
      simpa [Real.dist_eq] using hM₂ m (le_max_right _ _)
    have hev := eventually_abs_avg_sub_le_orbitBesicovitchDistAlong n T hn_pos f hC0 hC
      (x_seq m) x hη
    have hqm := (hqg m f).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hev.and hqm)
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨hk_ev, hk_qm⟩ := hK k hk; rw [Real.dist_eq] at hk_qm ⊢
    let am := (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] (x_seq m))
    let ax := (n k : ℝ)⁻¹ * ∑ j ∈ Finset.range (n k), f (T^[j] x)
    let Im := ∫ y, f y ∂(μ_seq m : Measure X); let Iμ := ∫ y, f y ∂(μ : Measure X)
    change |am - ax| ≤ _ at hk_ev; change |am - Im| < _ at hk_qm; change |ax - Iμ| < ε
    have htri : |ax - Iμ| ≤ |am - ax| + |am - Im| + |Im - Iμ| := by
      calc |ax - Iμ| = |(ax - am) + (am - Im) + (Im - Iμ)| := by ring_nf
        _ ≤ |ax - am| + |am - Im| + |Im - Iμ| := by
            linarith [abs_add_le ((ax - am) + (am - Im)) (Im - Iμ), abs_add_le (ax - am) (am - Im)]
        _ = |am - ax| + |am - Im| + |Im - Iμ| := by rw [abs_sub_comm ax am]
    linarith [mul_add C (orbitBesicovitchDistAlong n T (x_seq m) x) η]
  refine ⟨μ, hμ_mem, hx_qg, hμ_tendsto, fun hμ_erg ↦ ?_⟩
  by_cases hn_top : Tendsto n atTop atTop
  · exact ergodic_of_tendsto_joiningDist_zero hT hμ_erg hμ_mem
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
        (fun _ ↦ joiningDist_nonneg _ _ _) fun m ↦
          joiningDist_le_orbitBesicovitchDistAlong_of_isQuasiGenericPoint hT hn_top (hqg m) hx_qg)
  · rw [Filter.tendsto_atTop_atTop] at hn_top; push Not at hn_top
    obtain ⟨B, hB⟩ := hn_top
    have hfreqIco : ∃ᶠ k in atTop, n k ∈ Finset.Ico 1 B :=
      ((Filter.frequently_atTop.mpr hB).and_eventually hn_pos).mono fun _ ⟨hkB, hk0⟩ ↦
        Finset.mem_Ico.mpr ⟨hk0, hkB⟩
    obtain ⟨N, hNIco, hfreqN⟩ := exists_frequently_eq_of_frequently_mem_finset hfreqIco
    have hμ_eq : μ = occupationProbMeasure (fun j ↦ T^[j] x) (N - 1) :=
      eq_of_tendsto_of_frequently_eq
        (isQuasiGenericPoint_iff_tendsto_occupationProbMeasure.mp hx_qg).2
        (hfreqN.mono fun _ hk ↦ by rw [hk])
    have hμ_meas : (μ : Measure X) = occupationMeasure (fun j ↦ T^[j] x) N := by
      rw [hμ_eq, coe_occupationProbMeasure, Nat.sub_add_cancel (Finset.mem_Ico.mp hNIco).1]
    rw [mem_ergodicProbMeasures_iff]
    refine Ergodic.of_preimage_eq hμ_mem fun E hE hpre ↦ ?_
    have horb : ∀ j : ℕ, T^[j] x ∈ E ↔ x ∈ E := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ← Set.mem_preimage, hpre, ih]
    rw [eventuallyEmptyOrUniv_iff']
    by_cases hxE : x ∈ E
    · exact Or.inr (ae_eq_univ.mpr
        (hμ_meas ▸ occupationMeasure_compl_eq_zero hE (fun j ↦ (horb j).mpr hxE) N))
    · refine Or.inl (ae_eq_empty.mpr ?_)
      have h0 := occupationMeasure_compl_eq_zero hE.compl (fun j hj ↦ hxE ((horb j).mp hj)) N
      rwa [compl_compl, ← hμ_meas] at h0

end QuasiGenericLimit

/-! ### 7. BCKO Joining-to-Quasi-Generic Realization -/

section BCKORealization

private lemma ae_generic_and_orbitBesicovitchDist_eq_of_ergodic_joining
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ ν : ProbabilityMeasure X} {ρ : Measure (X × X)}
    (hJoin : IsJoining T T (μ : Measure X) (ν : Measure X) ρ)
    (hErg : Ergodic (Prod.map T T) ρ) :
    ∀ᵐ p ∂ρ, IsGenericPoint T p.1 μ ∧ IsGenericPoint T p.2 ν ∧
      orbitBesicovitchDist T p.2 p.1 = ∫ w, dist w.1 w.2 ∂ρ := by
  let ρP : ProbabilityMeasure (X × X) := ⟨ρ, hJoin.isProbabilityMeasure⟩
  filter_upwards [ae_isGenericPoint_of_ergodic (X := X × X) (μ := ρP) hErg] with p hp
  have hcoord : ∀ {γ : ProbabilityMeasure X} {π : X × X → X} (hπ : Continuous π),
      ρ.map π = γ → (∀ j, π ((Prod.map T T)^[j] p) = T^[j] (π p)) →
      IsGenericPoint T (π p) γ := fun {γ π} hπ hmap horb ↦ by
    rw [isGenericPoint_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    let G : (X × X) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact (g.toContinuousMap.comp ⟨π, hπ⟩)
    have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (isGenericPoint_iff.mp hp) G
    have hrhs : ∫ w, G w ∂(ρP : Measure (X × X)) = ∫ u, g u ∂(γ : Measure X) := by
      rw [← hmap, integral_map hπ.measurable.aemeasurable g.continuous.aestronglyMeasurable]; rfl
    rw [hrhs] at hlim; refine hlim.congr fun N ↦ ?_
    rw [coe_occupationProbMeasure, coe_occupationProbMeasure,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ G.continuous.stronglyMeasurable,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ g.continuous.stronglyMeasurable]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change g (π ((Prod.map T T)^[j] p)) = g (T^[j] (π p)); rw [horb j]
  refine ⟨hcoord continuous_fst hJoin.map_fst (fun j ↦ by rw [prodMap_iterate]),
    hcoord continuous_snd hJoin.map_snd (fun j ↦ by rw [prodMap_iterate]), ?_⟩
  let dF : (X × X) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun w : X × X ↦ dist w.2 w.1, continuous_snd.dist continuous_fst⟩
  have hd_lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (isGenericPoint_iff.mp hp) dF
  rw [show ∫ w, dF w ∂(ρP : Measure (X × X)) = ∫ w, dist w.1 w.2 ∂ρ from
    integral_congr_ae (Eventually.of_forall fun w ↦ dist_comm w.2 w.1)] at hd_lim
  have hd_conv : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range (N + 1), dist (T^[j] p.2) (T^[j] p.1)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ w, dist w.1 w.2 ∂ρ)) := hd_lim.congr fun N ↦ by
    rw [coe_occupationProbMeasure,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ dF.continuous.stronglyMeasurable,
      div_eq_inv_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change dist ((Prod.map T T)^[j] p).2 ((Prod.map T T)^[j] p).1 = _; rw [prodMap_iterate]
  rw [← orbitBesicovitchDistAlong_add_one, orbitBesicovitchDistAlong_def, besicovitchDistAlong_def]
  exact (hd_conv.congr fun N ↦ by norm_cast).limsup_eq

/-- **Pairwise BCKO generic-point realization**: for any `μ, ν ∈ ergodicProbMeasures T` on a
compact metric space with continuous `T`, there exist `x ∈ genericPoints T μ` and
`y ∈ genericPoints T ν` with `orbitBesicovitchDist T x y = joiningDist T μ ν`. -/
theorem exists_isGenericPoint_orbitBesicovitchDist_eq_joiningDist
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ ν : ProbabilityMeasure X}
    (hμ : μ ∈ ergodicProbMeasures T) (hν : ν ∈ ergodicProbMeasures T) :
    ∃ x ∈ genericPoints T μ, ∃ y ∈ genericPoints T ν,
      orbitBesicovitchDist T x y = joiningDist T (μ : Measure X) (ν : Measure X) := by
  obtain ⟨ρ, hρ_ext, hρ_eq⟩ := exists_extremePoint_joinings_integral_dist_eq hT
    hμ.toMeasurePreserving hν.toMeasurePreserving
  have hρ_join := mem_joinings_iff.mp hρ_ext.1
  have _ : IsProbabilityMeasure ρ := hρ_join.isProbabilityMeasure
  obtain ⟨⟨x, y⟩, hx, hy, hd⟩ := (ae_generic_and_orbitBesicovitchDist_eq_of_ergodic_joining hρ_join
    (ergodic_prodMap_of_mem_extremePoints_joinings hμ hν hρ_ext)).exists
  exact ⟨x, hx, y, hy, (orbitBesicovitchDist_comm T x y).trans (hd.trans hρ_eq)⟩

/-- **Sequential BCKO generic-point realization**: if `(μ_seq m)` are `T`-ergodic Borel
probability measures converging in `joiningDist` to `μ ∈ invariantProbMeasures T`, then
`μ ∈ ergodicProbMeasures T` and there exist `x_seq` and `x` generic for `μ_seq m` and `μ` with
`orbitBesicovitchDist T (x_seq m) x = joiningDist T (μ_seq m) μ` for every `m`. -/
theorem exists_seq_isGenericPoint_orbitBesicovitchDist_eq_joiningDist
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ_seq : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X}
    (hμ_erg : ∀ m, μ_seq m ∈ ergodicProbMeasures T)
    (hμ : μ ∈ invariantProbMeasures T)
    (hconv : Tendsto (fun m ↦ joiningDist T (μ_seq m : Measure X) (μ : Measure X)) atTop (𝓝 0)) :
    μ ∈ ergodicProbMeasures T ∧
      ∃ (x_seq : ℕ → X) (x : X),
        (∀ m, x_seq m ∈ genericPoints T (μ_seq m)) ∧
        x ∈ genericPoints T μ ∧
        ∀ m, orbitBesicovitchDist T (x_seq m) x =
          joiningDist T (μ_seq m : Measure X) (μ : Measure X) := by
  have hμ_erg0 : μ ∈ ergodicProbMeasures T :=
    ergodic_of_tendsto_joiningDist_zero hT hμ_erg hμ hconv
  obtain ⟨x₀, -⟩ :=
    (Eventually.of_forall fun _ : X ↦ True.intro : ∀ᵐ _ ∂(μ : Measure X), True).exists
  have hex_lam : ∀ m : ℕ, ∃ lam : Measure (X × X),
      lam ∈ (joinings T T (μ : Measure X) (μ_seq m : Measure X)).extremePoints ℝ≥0∞ ∧
      ∫ w, dist w.1 w.2 ∂lam = joiningDist T (μ_seq m : Measure X) (μ : Measure X) := fun m ↦ by
    obtain ⟨lam, hlam_ext, hlam_eq⟩ := exists_extremePoint_joinings_integral_dist_eq hT
      hμ_erg0.toMeasurePreserving (hμ_erg m).toMeasurePreserving
    exact ⟨lam, hlam_ext, hlam_eq.trans (joiningDist_symm hT.measurable _ _)⟩
  choose lam hlam_ext hlam_dist using hex_lam
  have hlam_join : ∀ m, IsJoining T T (μ : Measure X) (μ_seq m : Measure X) (lam m) :=
    fun m ↦ mem_joinings_iff.mp (hlam_ext m).1
  have hlam_erg : ∀ m, Ergodic (Prod.map T T) (lam m) :=
    fun m ↦ ergodic_prodMap_of_mem_extremePoints_joinings hμ_erg0 (hμ_erg m) (hlam_ext m)
  have hglue : ∀ M : ℕ, ∃ γ : Measure (X × (Fin M → X)),
      γ.fst = (μ : Measure X) ∧
      ∀ i : Fin M, γ.map (Prod.map id (Function.eval i)) = lam i.val := fun M ↦
    Measure.exists_glue_pi_of_fst_eq (ν := (μ : Measure X)) (π := fun i : Fin M ↦ lam i.val)
      fun i ↦ by rw [Measure.fst, (hlam_join i.val).map_fst]
  choose γ hγ_fst hγ_proj using hglue
  have hγ_prob : ∀ M : ℕ, IsProbabilityMeasure (γ M) :=
    fun M ↦ ⟨by rw [← Measure.fst_univ, hγ_fst M, measure_univ]⟩
  let pad (M : ℕ) : X × (Fin M → X) → X × (ℕ → X) :=
    fun p ↦ (p.1, fun m ↦ if h : m < M then p.2 ⟨m, h⟩ else x₀)
  have hpad_cont : ∀ M : ℕ, Continuous (pad M) := fun M ↦
    continuous_fst.prodMk (continuous_pi fun m ↦ by
      by_cases h : m < M <;> simp only [h, ↓reduceDIte]
      · exact (continuous_apply (⟨m, h⟩ : Fin M)).comp continuous_snd
      · exact continuous_const)
  let Θ : ℕ → ProbabilityMeasure (X × (ℕ → X)) := fun M ↦ ⟨(γ M).map (pad M), ⟨by
    rw [Measure.map_apply (hpad_cont M).measurable .univ, preimage_univ, (hγ_prob M).measure_univ]⟩⟩
  obtain ⟨Γ, ψ, hψ_mono, hΘ_lim⟩ := CompactSpace.tendsto_subseq Θ
  let projPair (m : ℕ) : X × (ℕ → X) → X × X := fun q ↦ (q.1, q.2 m)
  have hproj_cont : ∀ m : ℕ, Continuous (projPair m) := fun m ↦
    continuous_fst.prodMk ((continuous_apply m).comp continuous_snd)
  have hΓ_proj : ∀ m : ℕ, (Γ : Measure (X × (ℕ → X))).map (projPair m) = lam m := fun m ↦ by
    let lamP : ProbabilityMeasure (X × X) := ⟨lam m, (hlam_join m).isProbabilityMeasure⟩
    refine prob_map_eq_of_forall_continuous_integral_eq (hproj_cont m) Γ lamP fun F ↦ ?_
    have ht1 : Tendsto (fun k ↦ ∫ q, F (projPair m q) ∂(Θ (ψ k) : Measure (X × (ℕ → X)))) atTop
        (𝓝 (∫ q, F (projPair m q) ∂(Γ : Measure (X × (ℕ → X))))) :=
      (ProbabilityMeasure.continuous_integral_of_compactSpace
        (F.comp ⟨projPair m, hproj_cont m⟩)).tendsto Γ |>.comp hΘ_lim
    have ht2 : Tendsto (fun k ↦ ∫ q, F (projPair m q) ∂(Θ (ψ k) : Measure (X × (ℕ → X)))) atTop
        (𝓝 (∫ w, F w ∂(lamP : Measure (X × X)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hψ_mono.tendsto_atTop.eventually (eventually_gt_atTop m)] with k hk
      have hmap_eq : (Θ (ψ k) : Measure (X × (ℕ → X))).map (projPair m) = lam m := by
        change ((γ (ψ k)).map (pad (ψ k))).map (projPair m) = lam m
        rw [Measure.map_map (hproj_cont m).measurable (hpad_cont (ψ k)).measurable]
        have hcomp : projPair m ∘ pad (ψ k) = Prod.map id (Function.eval ⟨m, hk⟩) := by
          ext ⟨u, f⟩ <;> simp [projPair, pad, hk]
        rw [hcomp, hγ_proj (ψ k) ⟨m, hk⟩]
      change ∫ w, F w ∂(lam m) = ∫ q, F (projPair m q) ∂(Θ (ψ k) : Measure (X × (ℕ → X)))
      rw [← hmap_eq, integral_map (hproj_cont m).measurable.aemeasurable
        F.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique ht1 ht2
  have hae_each : ∀ m : ℕ, ∀ᵐ q ∂(Γ : Measure (X × (ℕ → X))),
      IsGenericPoint T q.1 μ ∧ IsGenericPoint T (q.2 m) (μ_seq m) ∧
        orbitBesicovitchDist T (q.2 m) q.1 =
          joiningDist T (μ_seq m : Measure X) (μ : Measure X) := fun m ↦ by
    have hae_m := ae_generic_and_orbitBesicovitchDist_eq_of_ergodic_joining
      (hlam_join m) (hlam_erg m)
    rw [hlam_dist m, ← hΓ_proj m] at hae_m
    exact ae_of_ae_map (hproj_cont m).measurable.aemeasurable hae_m
  obtain ⟨⟨x, x_seq⟩, hq⟩ := (ae_all_iff.mpr hae_each).exists
  exact ⟨hμ_erg0, x_seq, x, fun m ↦ (hq m).2.1, (hq 0).1, fun m ↦ (hq m).2.2⟩

/-- **Babel–Can–Kwietniak–Oprocha realization theorem**: if `(μ_seq m)`
are `T`-ergodic Borel probability measures on a compact metric space converging in `joiningDist`
to `μ ∈ invariantProbMeasures T`, then there exist `(x_seq m)`, `x`, and a strictly increasing
sequence `n : ℕ → ℕ` of positive integers such that each `x_seq m` is quasi-generic along `n` for
`μ_seq m`, `x` is quasi-generic along `n` for `μ`, and
`orbitBesicovitchDistAlong n T (x_seq m) x → 0` as `m → ∞`. -/
theorem exists_quasiGenericPoint_tendsto_orbitBesicovitchDistAlong_of_tendsto_joiningDist
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ_seq : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X}
    (hμ_erg : ∀ m, μ_seq m ∈ ergodicProbMeasures T)
    (hμ : μ ∈ invariantProbMeasures T)
    (hconv : Tendsto (fun m ↦ joiningDist T (μ_seq m : Measure X) (μ : Measure X)) atTop (𝓝 0)) :
    ∃ (x_seq : ℕ → X) (x : X) (n : ℕ → ℕ),
      StrictMono n ∧ (∀ k, 0 < n k) ∧
      (∀ m, IsQuasiGenericPoint n T (x_seq m) (μ_seq m)) ∧
      IsQuasiGenericPoint n T x μ ∧
      Tendsto (fun m ↦ orbitBesicovitchDistAlong n T (x_seq m) x) atTop (𝓝 0) := by
  obtain ⟨_, x_seq, x, hx_seq, hx, hdist⟩ :=
    exists_seq_isGenericPoint_orbitBesicovitchDist_eq_joiningDist hT hμ_erg hμ hconv
  refine ⟨x_seq, x, fun k ↦ k + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1, Nat.succ_pos,
    fun m ↦ isQuasiGenericPoint_add_one_iff.mpr (hx_seq m),
    isQuasiGenericPoint_add_one_iff.mpr hx,
    hconv.congr fun m ↦ by rw [orbitBesicovitchDistAlong_add_one, hdist m]⟩

end BCKORealization

/-! ### 8. Concrete `[Nontrivial]` Witnesses on `Bool` -/

section Witnesses

private lemma bool_not_iterate_ne (j : ℕ) : Bool.not^[j] false ≠ Bool.not^[j] true := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact fun h ↦ ih (Bool.not_inj h)

/-- **Concrete `[Nontrivial]` witnesses on `Bool` for quasi-genericity and subsequence
Besicovitch pseudometrics**. -/
theorem exists_nontrivial_quasiGeneric_witnesses :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    ∃ (δ₀ δ₁ ν : ProbabilityMeasure Bool),
      (δ₀ : Measure Bool) = Measure.dirac false ∧ (δ₁ : Measure Bool) = Measure.dirac true ∧
      (ν : Measure Bool) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) ∧
      IsQuasiGenericPoint (fun _ ↦ 1) Bool.not false δ₀ ∧ δ₀ ∉ invariantProbMeasures Bool.not ∧
      ν ∈ ergodicProbMeasures Bool.not ∧
      false ∈ genericPoints Bool.not ν ∧ true ∈ genericPoints Bool.not ν ∧
      joiningDist Bool.not (ν : Measure Bool) (ν : Measure Bool) = 0 ∧
      orbitBesicovitchDistAlong (fun k ↦ k + 1) Bool.not false true = 1 ∧
      orbitBesicovitchDensityDistAlong (fun k ↦ k + 1) Bool.not false true = 1 ∧
      δ₀ ∈ ergodicProbMeasures id ∧ δ₁ ∈ ergodicProbMeasures id ∧ δ₀ ≠ δ₁ ∧
      false ∈ genericPoints id δ₀ ∧ true ∈ genericPoints id δ₁ ∧
      orbitBesicovitchDistAlong (fun k ↦ k + 1) id false true = 1 ∧
      joiningDist id (δ₀ : Measure Bool) (δ₁ : Measure Bool) = 1 := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let δb (b : Bool) : ProbabilityMeasure Bool :=
    ⟨Measure.dirac b, Measure.dirac.isProbabilityMeasure⟩
  let δ₀ : ProbabilityMeasure Bool := δb false; let δ₁ : ProbabilityMeasure Bool := δb true
  obtain ⟨ν, hν_coe, hfalse_gen, _⟩ := isGenericPoint_bool_not_witness
  have hδ₀_qg1 : IsQuasiGenericPoint (fun _ ↦ 1) Bool.not false δ₀ := fun f ↦ by simp [δ₀, δb]
  have hδ₀_not_inv : δ₀ ∉ invariantProbMeasures Bool.not := fun hinv ↦ by
    have h1 := hinv.measure_preimage (MeasurableSet.singleton true).nullMeasurableSet
    have hpre : Bool.not ⁻¹' ({true} : Set Bool) = {false} := by ext b; cases b <;> simp
    simp [δ₀, δb, hpre] at h1
  have hν_inv : MeasurePreserving Bool.not (ν : Measure Bool) (ν : Measure Bool) := by
    refine ⟨measurable_of_finite Bool.not, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_finite Bool.not) (MeasurableSet.of_discrete (s := s)),
      hν_coe]
    have hind : ∀ b : Bool, (Bool.not ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) b = s.indicator 1 (!b) :=
      fun b ↦ by by_cases hb : (!b) ∈ s <;> simp [hb]
    simp only [smul_apply, add_apply, Measure.dirac_apply, hind, Bool.not_false, Bool.not_true]
    rw [add_comm]
  have hν_erg : ν ∈ ergodicProbMeasures Bool.not := by
    rw [mem_ergodicProbMeasures_iff]
    refine Ergodic.of_preimage_eq hν_inv fun E _ hpre ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases hf : false ∈ E
    · have ht : true ∈ E := by
        have hm : Bool.not true ∈ E := by simpa using hf
        rwa [← Set.mem_preimage, hpre] at hm
      exact Or.inr (ae_eq_univ.mpr (by rw [show Eᶜ = ∅ by ext b; cases b <;> simp [hf, ht]]; simp))
    · have ht : true ∉ E := fun ht' ↦ hf (by
        have hm : true ∈ Bool.not ⁻¹' E := by rwa [hpre]
        simpa using hm)
      exact Or.inl (ae_eq_empty.mpr (by rw [show E = ∅ by ext b; cases b <;> simp [hf, ht]]; simp))
  have htrue_gen : true ∈ genericPoints Bool.not ν := by
    rw [mem_genericPoints_iff]
    by_contra hnot
    have hae := ae_isGenericPoint_of_ergodic (X := Bool) (μ := ν) hν_erg
    have hsub : ({true} : Set Bool) ⊆ {b : Bool | ¬ IsGenericPoint Bool.not b ν} :=
      fun b hb ↦ (Set.mem_singleton_iff.mp hb) ▸ hnot
    have h0 : (ν : Measure Bool) {true} = 0 := measure_mono_null hsub (mem_ae_iff.mp hae)
    rw [hν_coe] at h0; simp at h0
  have hdist_not_one : ∀ j : ℕ, dist (Bool.not^[j] false) (Bool.not^[j] true) = 1 := fun j ↦ by
    change (if Bool.not^[j] false = Bool.not^[j] true then (0 : ℝ) else 1) = 1
    simp [bool_not_iterate_ne j]
  have horb_not : orbitBesicovitchDistAlong (fun k ↦ k + 1) Bool.not false true = 1 := by
    rw [orbitBesicovitchDistAlong_def, besicovitchDistAlong_def]
    exact (tendsto_const_nhds.congr fun k ↦ by
      simp [hdist_not_one, Nat.cast_add_one_ne_zero]).limsup_eq
  have hdens_not : orbitBesicovitchDensityDistAlong (fun k ↦ k + 1) Bool.not false true = 1 :=
    le_antisymm (orbitBesicovitchDensityDistAlong_le_one _ _ _ _)
      (le_csInf (densitySetAlong_nonempty _ _ _) fun r ⟨_, hrd⟩ ↦ by
        by_contra hlt; push Not at hlt
        have huniv : {j : ℕ | r ≤ dist (Bool.not^[j] false) (Bool.not^[j] true)} = Set.univ := by
          ext j; simp [hdist_not_one j, hlt.le]
        rw [huniv, upperDensityAlong_univ (Eventually.of_forall Nat.succ_pos)] at hrd
        linarith)
  have hdirac_erg : ∀ b : Bool, δb b ∈ ergodicProbMeasures id := fun b ↦ by
    rw [mem_ergodicProbMeasures_iff]
    refine Ergodic.of_preimage_eq (MeasurePreserving.id _) fun E _ _ ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases hb : b ∈ E
    · exact Or.inr (ae_eq_univ.mpr (by simp [δb, hb]))
    · exact Or.inl (ae_eq_empty.mpr (by simp [δb, hb]))
  have hdirac_gen : ∀ b : Bool, b ∈ genericPoints id (δb b) := fun b ↦ by
    rw [mem_genericPoints_iff, ← isQuasiGenericPoint_add_one_iff, isQuasiGenericPoint_iff]
    exact fun f ↦ tendsto_const_nhds.congr fun k ↦ by simp [δb, Nat.cast_add_one_ne_zero]
  have horb_id : orbitBesicovitchDistAlong (fun k ↦ k + 1) id false true = 1 := by
    rw [orbitBesicovitchDistAlong_def, besicovitchDistAlong_def]
    have hd01 : dist false true = (1 : ℝ) := by
      change (if false = true then (0 : ℝ) else 1) = 1; simp
    exact (tendsto_const_nhds.congr fun k ↦ by simp [hd01, Nat.cast_add_one_ne_zero]).limsup_eq
  have hδ_ne : δ₀ ≠ δ₁ := fun h ↦ by
    have h1 := congrArg (fun μ : ProbabilityMeasure Bool ↦ (μ : Measure Bool) {false}) h
    simp [δ₀, δ₁, δb] at h1
  exact ⟨δ₀, δ₁, ν, rfl, rfl, hν_coe, hδ₀_qg1, hδ₀_not_inv, hν_erg, hfalse_gen, htrue_gen,
    joiningDist_self hν_inv, horb_not, hdens_not, hdirac_erg false, hdirac_erg true, hδ_ne,
    hdirac_gen false, hdirac_gen true, horb_id, joiningDist_bool_dirac_witness.1⟩

end Witnesses

end Dynamics

end
