module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.NumericalAnalysis.OptimalRecovery.ChebyshevCenter

/-!
# Chebyshev Centers, Chebyshev Radii, and Optimal Recovery in Hilbert Spaces

Pointwise Chebyshev radii, Chebyshev radii, and unique Chebyshev centers of nonempty bounded
subsets of real Hilbert spaces (without finite-dimensionality restrictions), together with the
worst-case and mean-square optimal recovery framework over orthogonal observation subspaces,
observation slices, Chebyshev recovery maps, and null-space diameter benchmarks.

## Main declarations

- `InnerProductSpace.chebyshevPointRadius`, `InnerProductSpace.chebyshevRadius`,
  `InnerProductSpace.existsUnique_chebyshevCenter`, `InnerProductSpace.chebyshevCenter`,
  `InnerProductSpace.lipschitzWith_one_chebyshevPointRadius`,
  `InnerProductSpace.chebyshevPointRadius_midpoint_sq_add_quarter_norm_sub_sq_le`,
  `InnerProductSpace.half_diam_le_chebyshevRadius`, `InnerProductSpace.chebyshevRadius_le_diam`,
  `InnerProductSpace.chebyshevCenter_eq_of_symmetric`,
  `InnerProductSpace.chebyshevCenter_closedBall`, `InnerProductSpace.chebyshevRadius_closedBall`.
- `OptimalRecovery.worstCaseError`, `OptimalRecovery.meanSquareError`,
  `OptimalRecovery.meanSquareError_le_worstCaseError_sq`,
  `OptimalRecovery.optimalWorstCaseError`,
  `OptimalRecovery.bddAbove_worstCaseError_of_isBounded_image`,
  `OptimalRecovery.bddAbove_worstCaseError_of_continuousLinearMap`.
- `OptimalRecovery.observationSlice`, `OptimalRecovery.mem_observationSlice_iff`,
  `OptimalRecovery.chebyshevRecovery`,
  `OptimalRecovery.worstCaseError_chebyshevRecovery_observationSlice_eq`,
  `OptimalRecovery.optimalWorstCaseError_observationSlice_eq`,
  `OptimalRecovery.worstCaseError_chebyshevRecovery_eq_optimalWorstCaseError`,
  `OptimalRecovery.optimalWorstCaseError_eq_sSup_chebyshevRadius`.
- `OptimalRecovery.nullDiameter`, `OptimalRecovery.nullDiameter_eq_sSup_orthogonal_sub`,
  `OptimalRecovery.half_nullDiameter_le_optimalWorstCaseError`,
  `OptimalRecovery.optimalWorstCaseError_le_nullDiameter`,
  `OptimalRecovery.injOn_starProjection_iff_nullDiameter_eq_zero`.
- `OptimalRecovery.twoPointSlice`, `OptimalRecovery.horizontalLine`,
  `OptimalRecovery.chebyshevCenter_twoPointSlice_notMem`,
  `OptimalRecovery.twoPointSlice_benchmark`.

## References

* Olga Mula, *Inverse Problems: A Deterministic Approach using Physics-Based Reduced Models*,
  arXiv:2203.07769 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace RealInnerProductSpace Pointwise NNReal Topology

namespace InnerProductSpace

/-! ### 1. Pointwise Chebyshev Radius and Chebyshev Radius (via `ChebyshevCenter`) -/

section Normed

variable {V : Type*} [NormedAddCommGroup V]

/-- The worst-case distance $\sup_{u \in S} \|u - v\|$ from a candidate center $v \in V$ to a set
$S \subseteq V$, factored through `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity`. -/
@[expose] noncomputable def chebyshevPointRadius (S : Set V) (v : V) : ℝ :=
  (NumericalAnalysis.OptimalRecovery.chebyshevEccentricity S v).toReal

/-- Unfolded definition of `InnerProductSpace.chebyshevPointRadius`. -/
theorem chebyshevPointRadius_def (S : Set V) (v : V) :
    chebyshevPointRadius S v = sSup ((fun u ↦ ‖u - v‖) '' S) := by
  rw [chebyshevPointRadius]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · by_cases hbdd : BddAbove ((fun u ↦ ‖u - v‖) '' S)
    · have hS_bdd : Bornology.IsBounded S := by
        obtain ⟨R, hR⟩ := hbdd
        refine (Metric.isBounded_closedBall (x := v) (r := R)).subset fun u hu ↦ ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hR ⟨u, hu, rfl⟩
      have htop : NumericalAnalysis.OptimalRecovery.chebyshevEccentricity S v ≠ ⊤ :=
        (NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_lt_top_of_isBounded
          hS_bdd v).ne
      refine le_antisymm ?_ ?_
      · obtain ⟨u₀, hu₀⟩ := hne
        have hs_nonneg : 0 ≤ sSup ((fun u ↦ ‖u - v‖) '' S) :=
          (norm_nonneg _).trans (le_csSup hbdd ⟨u₀, hu₀, rfl⟩)
        have hecc : NumericalAnalysis.OptimalRecovery.chebyshevEccentricity S v ≤
            ENNReal.ofReal (sSup ((fun u ↦ ‖u - v‖) '' S)) := by
          refine iSup₂_le fun u hu ↦ ?_
          rw [edist_dist, dist_eq_norm, norm_sub_rev]
          exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨u, hu, rfl⟩)
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hecc).trans_eq
          (ENNReal.toReal_ofReal hs_nonneg)
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        dsimp only
        rw [← norm_sub_rev v u, ← dist_eq_norm, dist_edist]
        exact ENNReal.toReal_mono htop
          (NumericalAnalysis.OptimalRecovery.edist_le_chebyshevEccentricity hu v)
    · have htop : NumericalAnalysis.OptimalRecovery.chebyshevEccentricity S v = ⊤ := by
        by_contra hne_top
        refine hbdd ⟨(NumericalAnalysis.OptimalRecovery.chebyshevEccentricity S v).toReal, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        dsimp only
        rw [← norm_sub_rev v u, ← dist_eq_norm, dist_edist]
        exact ENNReal.toReal_mono hne_top
          (NumericalAnalysis.OptimalRecovery.edist_le_chebyshevEccentricity hu v)
      rw [htop, ENNReal.toReal_top, Real.sSup_of_not_bddAbove hbdd]

/-- The pointwise Chebyshev radius is always nonnegative. -/
theorem chebyshevPointRadius_nonneg (S : Set V) (v : V) :
    0 ≤ chebyshevPointRadius S v :=
  ENNReal.toReal_nonneg

@[simp, grind =] theorem chebyshevPointRadius_empty (v : V) :
    chebyshevPointRadius (∅ : Set V) v = 0 := by
  simp [chebyshevPointRadius]

@[simp, grind =] theorem chebyshevPointRadius_singleton (u v : V) :
    chebyshevPointRadius ({u} : Set V) v = ‖u - v‖ := by
  rw [chebyshevPointRadius, NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_singleton,
    ← dist_edist, dist_eq_norm, norm_sub_rev]

/-- Every element of a bounded set $S$ lies within `chebyshevPointRadius S v` of $v$. -/
theorem norm_sub_le_chebyshevPointRadius {S : Set V} (hbdd : Bornology.IsBounded S)
    {u : V} (hu : u ∈ S) (v : V) :
    ‖u - v‖ ≤ chebyshevPointRadius S v := by
  rw [chebyshevPointRadius, ← norm_sub_rev v u, ← dist_eq_norm, dist_edist]
  exact ENNReal.toReal_mono
    (NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_lt_top_of_isBounded hbdd v).ne
    (NumericalAnalysis.OptimalRecovery.edist_le_chebyshevEccentricity hu v)

/-- For a nonempty bounded set $S$, `chebyshevPointRadius S v ≤ r` holds if and only if every
$u \in S$ satisfies $\|u - v\| \le r$. -/
theorem chebyshevPointRadius_le_iff {S : Set V} (hne : S.Nonempty)
    (hbdd : Bornology.IsBounded S) {v : V} {r : ℝ} :
    chebyshevPointRadius S v ≤ r ↔ ∀ u ∈ S, ‖u - v‖ ≤ r := by
  refine ⟨fun h u hu ↦ (norm_sub_le_chebyshevPointRadius hbdd hu v).trans h, fun h ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := hne
  have hr : 0 ≤ r := (norm_nonneg _).trans (h u₀ hu₀)
  have hecc : NumericalAnalysis.OptimalRecovery.chebyshevEccentricity S v ≤ ENNReal.ofReal r := by
    refine iSup₂_le fun u hu ↦ ?_
    rw [edist_dist, dist_eq_norm, norm_sub_rev]
    exact ENNReal.ofReal_le_ofReal (h u hu)
  rw [chebyshevPointRadius]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hecc).trans_eq (ENNReal.toReal_ofReal hr)

/-- For a nonempty bounded set $S$, `chebyshevPointRadius S` is $1$-Lipschitz on $V$. -/
theorem lipschitzWith_one_chebyshevPointRadius {S : Set V} (_hne : S.Nonempty)
    (hbdd : Bornology.IsBounded S) :
    LipschitzWith 1 (chebyshevPointRadius S) :=
  NumericalAnalysis.OptimalRecovery.lipschitzWith_toReal_chebyshevEccentricity hbdd

/-- For a nonempty bounded set $S$, `chebyshevPointRadius S` is continuous on $V$. -/
theorem continuous_chebyshevPointRadius {S : Set V} (hne : S.Nonempty)
    (hbdd : Bornology.IsBounded S) :
    Continuous (chebyshevPointRadius S) :=
  (lipschitzWith_one_chebyshevPointRadius hne hbdd).continuous

/-- The Chebyshev radius of $S \subseteq V$, factored through
`NumericalAnalysis.OptimalRecovery.chebyshevRadius`. -/
@[expose] noncomputable def chebyshevRadius (S : Set V) : ℝ :=
  NumericalAnalysis.OptimalRecovery.chebyshevRadius S

/-- Unfolded definition of `InnerProductSpace.chebyshevRadius`. -/
theorem chebyshevRadius_def (S : Set V) :
    chebyshevRadius S =
      have := Classical.propDecidable S.Nonempty
      if S.Nonempty then sInf (Set.range (chebyshevPointRadius S)) else 0 := by
  classical
  by_cases hne : S.Nonempty
  · rw [ite_eq_left hne, chebyshevRadius]
    by_cases hbdd : Bornology.IsBounded S
    · have htop : NumericalAnalysis.OptimalRecovery.chebyshevERadius S ≠ ⊤ :=
        (NumericalAnalysis.OptimalRecovery.chebyshevERadius_lt_top_of_isBounded hbdd).ne
      have hb_range : BddBelow (Set.range (chebyshevPointRadius S)) :=
        ⟨0, by rintro _ ⟨v, rfl⟩; exact chebyshevPointRadius_nonneg S v⟩
      refine le_antisymm ?_ ?_
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨v, rfl⟩
        rw [NumericalAnalysis.OptimalRecovery.chebyshevRadius_def, chebyshevPointRadius]
        exact ENNReal.toReal_mono
          (NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_lt_top_of_isBounded
            hbdd v).ne
          (NumericalAnalysis.OptimalRecovery.chebyshevERadius_le_chebyshevEccentricity S v)
      · set s := sInf (Set.range (chebyshevPointRadius S))
        have hs_nonneg : 0 ≤ s := le_csInf (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦
          hv ▸ chebyshevPointRadius_nonneg S v
        have hle : ENNReal.ofReal s ≤ NumericalAnalysis.OptimalRecovery.chebyshevERadius S := by
          refine le_iInf fun v ↦ ?_
          have hvt :=
            (NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_lt_top_of_isBounded
              hbdd v).ne
          rw [← ENNReal.ofReal_toReal hvt]
          exact ENNReal.ofReal_le_ofReal (csInf_le hb_range (Set.mem_range_self v))
        rw [NumericalAnalysis.OptimalRecovery.chebyshevRadius_def]
        exact (ENNReal.toReal_mono htop hle).trans_eq' (ENNReal.toReal_ofReal hs_nonneg)
    · have hall_top : ∀ v : V,
          NumericalAnalysis.OptimalRecovery.chebyshevEccentricity S v = ⊤ := fun v ↦ by
        by_contra hne_top
        refine hbdd ((Metric.isBounded_closedBall (x := v)
          (r := (NumericalAnalysis.OptimalRecovery.chebyshevEccentricity S v).toReal)).subset
          fun u hu ↦ ?_)
        rw [Metric.mem_closedBall, dist_comm, dist_edist]
        exact ENNReal.toReal_mono hne_top
          (NumericalAnalysis.OptimalRecovery.edist_le_chebyshevEccentricity hu v)
      have herad_top : NumericalAnalysis.OptimalRecovery.chebyshevERadius S = ⊤ := by
        rw [NumericalAnalysis.OptimalRecovery.chebyshevERadius_def]
        simp [hall_top]
      have hrange_zero : Set.range (chebyshevPointRadius S) = {0} := by
        ext r
        simp [chebyshevPointRadius, hall_top, eq_comm]
      rw [NumericalAnalysis.OptimalRecovery.chebyshevRadius_def, herad_top, ENNReal.toReal_top,
        hrange_zero, csInf_singleton]
  · rw [ite_eq_right hne, Set.not_nonempty_iff_eq_empty.mp hne, chebyshevRadius,
      NumericalAnalysis.OptimalRecovery.chebyshevRadius_empty]

@[simp, grind =] theorem chebyshevRadius_empty : chebyshevRadius (∅ : Set V) = 0 :=
  NumericalAnalysis.OptimalRecovery.chebyshevRadius_empty

/-- The Chebyshev radius of any set is nonnegative. -/
theorem chebyshevRadius_nonneg (S : Set V) : 0 ≤ chebyshevRadius S :=
  NumericalAnalysis.OptimalRecovery.chebyshevRadius_nonneg S

/-- For a nonempty set $S$, the Chebyshev radius is bounded above by the pointwise radius at any
candidate center $v \in V$. -/
theorem chebyshevRadius_le_chebyshevPointRadius {S : Set V} (hne : S.Nonempty) (v : V) :
    chebyshevRadius S ≤ chebyshevPointRadius S v := by
  classical
  rw [chebyshevRadius_def, ite_eq_left hne]
  exact csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact chebyshevPointRadius_nonneg S w⟩
    (Set.mem_range_self v)

@[simp, grind =] theorem chebyshevRadius_singleton (u : V) :
    chebyshevRadius ({u} : Set V) = 0 :=
  NumericalAnalysis.OptimalRecovery.chebyshevRadius_singleton u

/-- Half the metric diameter of a bounded set $S$ is a lower bound for its Chebyshev radius. -/
theorem half_diam_le_chebyshevRadius {S : Set V} (hbdd : Bornology.IsBounded S) :
    (1 / 2 : ℝ) * Metric.diam S ≤ chebyshevRadius S := by
  rw [chebyshevRadius]
  linarith [NumericalAnalysis.OptimalRecovery.diam_le_two_mul_chebyshevRadius hbdd]

/-- The Chebyshev radius of a bounded set $S$ is at most its metric diameter. -/
theorem chebyshevRadius_le_diam {S : Set V} (hbdd : Bornology.IsBounded S) :
    chebyshevRadius S ≤ Metric.diam S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact NumericalAnalysis.OptimalRecovery.chebyshevRadius_le_diam hne hbdd

end Normed

/-! ### 2. Midpoint Parallelogram Bound and Unique Chebyshev Center -/

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Midpoint parallelogram inequality for `chebyshevPointRadius`: in a real inner product space,
$R(\tfrac{1}{2}(v + w))^2 + \tfrac{1}{4}\|v - w\|^2 \le \tfrac{1}{2}(R(v)^2 + R(w)^2)$ for any
nonempty bounded set $S \subseteq V$. -/
theorem chebyshevPointRadius_midpoint_sq_add_quarter_norm_sub_sq_le {S : Set V}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) (v w : V) :
    (chebyshevPointRadius S ((2 : ℝ)⁻¹ • (v + w))) ^ 2 + ‖v - w‖ ^ 2 / 4 ≤
      ((chebyshevPointRadius S v) ^ 2 + (chebyshevPointRadius S w) ^ 2) / 2 :=
  NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_toReal_midpoint_sq_le hne hbdd v w

/-- Every nonempty bounded subset $S$ of a real Hilbert space $V$ admits a unique Chebyshev center
attaining `chebyshevRadius S`. -/
theorem existsUnique_chebyshevCenter [CompleteSpace V] {S : Set V}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    ∃! c : V, chebyshevPointRadius S c = chebyshevRadius S := by
  have hiff : ∀ c : V,
      chebyshevPointRadius S c = chebyshevRadius S ↔
        NumericalAnalysis.OptimalRecovery.IsChebyshevCenter S c := fun c ↦ by
    rw [NumericalAnalysis.OptimalRecovery.isChebyshevCenter_def, chebyshevPointRadius,
      chebyshevRadius, NumericalAnalysis.OptimalRecovery.chebyshevRadius_def]
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg ENNReal.toReal h⟩
    rw [← ENNReal.ofReal_toReal
        (NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_lt_top_of_isBounded
          hbdd c).ne,
      ← ENNReal.ofReal_toReal
        (NumericalAnalysis.OptimalRecovery.chebyshevERadius_lt_top_of_isBounded hbdd).ne,
      h]
  obtain ⟨c, hc, huniq⟩ :=
    NumericalAnalysis.OptimalRecovery.existsUnique_isChebyshevCenter hne hbdd
  exact ⟨c, (hiff c).mpr hc, fun c' hc' ↦ huniq c' ((hiff c').mp hc')⟩

/-- The Chebyshev center of a subset $S$ of a real Hilbert space $V$, factored through
`NumericalAnalysis.OptimalRecovery.chebyshevCenter`. -/
@[expose] noncomputable def chebyshevCenter [CompleteSpace V] (S : Set V) : V :=
  NumericalAnalysis.OptimalRecovery.chebyshevCenter S

/-- Unfolded definition of `InnerProductSpace.chebyshevCenter`. -/
theorem chebyshevCenter_def [CompleteSpace V] (S : Set V) :
    chebyshevCenter S =
      have := Classical.propDecidable (S.Nonempty ∧ Bornology.IsBounded S)
      if h : S.Nonempty ∧ Bornology.IsBounded S then
        (existsUnique_chebyshevCenter h.1 h.2).choose
      else 0 := by
  classical
  by_cases h : S.Nonempty ∧ Bornology.IsBounded S
  · rw [chebyshevCenter, NumericalAnalysis.OptimalRecovery.chebyshevCenter_def, dite_eq_left h,
      dite_eq_left h]
    have hc1 :=
      (NumericalAnalysis.OptimalRecovery.existsUnique_isChebyshevCenter h.1 h.2).choose_spec.1
    have hpt1 : chebyshevPointRadius S
        ((NumericalAnalysis.OptimalRecovery.existsUnique_isChebyshevCenter h.1 h.2).choose) =
        chebyshevRadius S := by
      rw [chebyshevPointRadius, chebyshevRadius,
        NumericalAnalysis.OptimalRecovery.chebyshevRadius_def]
      exact congrArg ENNReal.toReal hc1
    exact (existsUnique_chebyshevCenter h.1 h.2).choose_spec.2 _ hpt1
  · rw [chebyshevCenter, NumericalAnalysis.OptimalRecovery.chebyshevCenter_def, dite_eq_right h,
      dite_eq_right h]

/-- The Chebyshev center of a nonempty bounded set $S$ attains `chebyshevRadius S`. -/
theorem chebyshevPointRadius_chebyshevCenter [CompleteSpace V] {S : Set V}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    chebyshevPointRadius S (chebyshevCenter S) = chebyshevRadius S := by
  rw [chebyshevPointRadius, chebyshevRadius, chebyshevCenter,
    NumericalAnalysis.OptimalRecovery.chebyshevRadius_def]
  exact congrArg ENNReal.toReal
    (NumericalAnalysis.OptimalRecovery.isChebyshevCenter_chebyshevCenter hne hbdd)

/-- Every bounded subset $S$ of a real Hilbert space is contained in the closed ball centered at
`chebyshevCenter S` of radius `chebyshevRadius S`. -/
theorem subset_closedBall_chebyshevCenter [CompleteSpace V] {S : Set V}
    (hbdd : Bornology.IsBounded S) :
    S ⊆ Metric.closedBall (chebyshevCenter S) (chebyshevRadius S) :=
  NumericalAnalysis.OptimalRecovery.subset_closedBall_chebyshevCenter hbdd

/-- Any point $c \in V$ whose pointwise Chebyshev radius on a nonempty bounded set $S$ is at most
`chebyshevRadius S` coincides with `chebyshevCenter S`. -/
theorem eq_chebyshevCenter_of_chebyshevPointRadius_le [CompleteSpace V] {S : Set V}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) {c : V}
    (hc : chebyshevPointRadius S c ≤ chebyshevRadius S) :
    c = chebyshevCenter S := by
  have hc' : NumericalAnalysis.OptimalRecovery.IsChebyshevCenter S c := by
    rw [NumericalAnalysis.OptimalRecovery.isChebyshevCenter_iff_real hbdd]
    intro a ha
    rw [dist_eq_norm, norm_sub_rev]
    exact (norm_sub_le_chebyshevPointRadius hbdd ha c).trans hc
  exact NumericalAnalysis.OptimalRecovery.eq_chebyshevCenter_of_isChebyshevCenter hne hbdd hc'

@[simp, grind =] theorem chebyshevCenter_empty [CompleteSpace V] :
    chebyshevCenter (∅ : Set V) = 0 :=
  NumericalAnalysis.OptimalRecovery.chebyshevCenter_empty

@[simp, grind =] theorem chebyshevCenter_singleton [CompleteSpace V] (u : V) :
    chebyshevCenter ({u} : Set V) = u :=
  NumericalAnalysis.OptimalRecovery.chebyshevCenter_singleton u

/-- If a nonempty bounded set $S \subseteq V$ is centrally symmetric about $c_0 \in V$ in the sense
that $2 c_0 - u \in S$ for all $u \in S$, then `chebyshevCenter S = c₀`. -/
theorem chebyshevCenter_eq_of_symmetric [CompleteSpace V] {S : Set V} {c₀ : V}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S)
    (hsym : ∀ u ∈ S, (2 : ℝ) • c₀ - u ∈ S) :
    chebyshevCenter S = c₀ :=
  NumericalAnalysis.OptimalRecovery.chebyshevCenter_eq_of_symmetric hne hbdd hsym

/-- The Chebyshev center of any closed ball $\overline{B}(c_0, r)$ with $r \ge 0$ in a real
Hilbert space $V$ is its geometric center $c_0$. -/
@[simp, grind =] theorem chebyshevCenter_closedBall [CompleteSpace V] (c₀ : V) {r : ℝ}
    (hr : 0 ≤ r) :
    chebyshevCenter (Metric.closedBall c₀ r) = c₀ :=
  NumericalAnalysis.OptimalRecovery.chebyshevCenter_closedBall c₀ hr

/-- In any nontrivial real inner product space $V$, the Chebyshev radius of the closed ball
$\overline{B}(c_0, r)$ with $r \ge 0$ equals $r$. -/
theorem chebyshevRadius_closedBall [Nontrivial V] (c₀ : V) {r : ℝ} (hr : 0 ≤ r) :
    chebyshevRadius (Metric.closedBall c₀ r) = r :=
  NumericalAnalysis.OptimalRecovery.chebyshevRadius_closedBall c₀ hr

end InnerProduct

end InnerProductSpace

namespace OptimalRecovery

/-! ### 3. Worst-Case Error, Mean-Square Error, and Optimal Worst-Case Error -/

section Benchmarks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The worst-case recovery error $\sup_{u \in M} \|u - A(P_W u)\|$ of a recovery mapping
$A : W \to V$ over a model class $M \subseteq V$ from orthogonal observations in $W$. -/
@[expose] noncomputable def worstCaseError (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (A : W → V) (M : Set V) : ℝ :=
  sSup ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M)

/-- Unfolded definition of `OptimalRecovery.worstCaseError`. -/
theorem worstCaseError_def (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (A : W → V) (M : Set V) :
    worstCaseError W A M =
      sSup ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M) := rfl

/-- The worst-case recovery error is always nonnegative. -/
theorem worstCaseError_nonneg (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (A : W → V) (M : Set V) :
    0 ≤ worstCaseError W A M := by
  rw [worstCaseError_def]; apply Real.sSup_nonneg; rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

@[simp, grind =] theorem worstCaseError_empty (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (A : W → V) :
    worstCaseError W A (∅ : Set V) = 0 := by simp [worstCaseError_def]

/-- Pointwise recovery error bound at any $u \in M$ when the recovery errors on $M$ are bounded
above. -/
theorem norm_sub_le_worstCaseError (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (A : W → V) {M : Set V}
    (hbdd : BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M))
    {u : V} (hu : u ∈ M) :
    ‖u - A (W.orthogonalProjectionOnto u)‖ ≤ worstCaseError W A M := by
  rw [worstCaseError_def]; exact le_csSup hbdd (Set.mem_image_of_mem _ hu)

/-- Characterization of `worstCaseError W A M ≤ r` on a nonempty model class $M$ with bounded
recovery errors. -/
theorem worstCaseError_le_iff (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (A : W → V) {M : Set V} (hne : M.Nonempty)
    (hbdd : BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M)) {r : ℝ} :
    worstCaseError W A M ≤ r ↔ ∀ u ∈ M, ‖u - A (W.orthogonalProjectionOnto u)‖ ≤ r := by
  rw [worstCaseError_def, csSup_le_iff hbdd (hne.image _), Set.forall_mem_image]

/-- The mean-square recovery error $\int_V \|u - A(P_W u)\|^2 \, \mathrm{d}p(u)$ with respect to a
measure $p$ on $V$. -/
@[expose] noncomputable def meanSquareError [MeasurableSpace V] (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (A : W → V) (p : MeasureTheory.Measure V) : ℝ :=
  ∫ u, ‖u - A (W.orthogonalProjectionOnto u)‖ ^ 2 ∂p

/-- Unfolded definition of `OptimalRecovery.meanSquareError`. -/
theorem meanSquareError_def [MeasurableSpace V] (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (A : W → V) (p : MeasureTheory.Measure V) :
    meanSquareError W A p = ∫ u, ‖u - A (W.orthogonalProjectionOnto u)‖ ^ 2 ∂p := rfl

/-- The mean-square recovery error is always nonnegative. -/
theorem meanSquareError_nonneg [MeasurableSpace V] (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (A : W → V) (p : MeasureTheory.Measure V) :
    0 ≤ meanSquareError W A p := by
  rw [meanSquareError_def]; exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- For any probability measure $p$ concentrated on $M$ ($p(M^{\mathsf{c}}) = 0$), the mean-square
error of $A$ is bounded above by `(worstCaseError W A M) ^ 2`. -/
theorem meanSquareError_le_worstCaseError_sq [MeasurableSpace V] (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (A : W → V) {M : Set V} (p : MeasureTheory.Measure V)
    [MeasureTheory.IsProbabilityMeasure p] (hpM : p Mᶜ = 0)
    (hbdd : BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M)) :
    meanSquareError W A p ≤ (worstCaseError W A M) ^ 2 := by
  rw [meanSquareError_def]
  by_cases hint : MeasureTheory.Integrable
      (fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖ ^ 2) p
  · have hae : ∀ᵐ u ∂p,
        ‖u - A (W.orthogonalProjectionOnto u)‖ ^ 2 ≤ (worstCaseError W A M) ^ 2 :=
      (MeasureTheory.ae_iff.mpr hpM).mono fun u hu ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_worstCaseError W A hbdd hu) 2
    simpa using MeasureTheory.integral_mono_ae hint (MeasureTheory.integrable_const _) hae
  · rw [MeasureTheory.integral_undef hint]; exact sq_nonneg _

/-- The optimal worst-case recovery error over all mappings $A : W \to V$ whose pointwise errors
on $M$ are bounded above. -/
@[expose] noncomputable def optimalWorstCaseError (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (M : Set V) : ℝ :=
  sInf ((fun A : W → V ↦ worstCaseError W A M) ''
    { A : W → V | BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M) })

/-- Unfolded definition of `OptimalRecovery.optimalWorstCaseError`. -/
theorem optimalWorstCaseError_def (W : Submodule ℝ V) [W.HasOrthogonalProjection] (M : Set V) :
    optimalWorstCaseError W M =
      sInf ((fun A : W → V ↦ worstCaseError W A M) ''
        { A : W → V | BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M) }) := rfl

private lemma bddBelow_image_worstCaseError (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (M : Set V) :
    BddBelow ((fun A : W → V ↦ worstCaseError W A M) ''
      { A : W → V | BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M) }) := by
  refine ⟨0, ?_⟩; rintro _ ⟨A, _, rfl⟩; exact worstCaseError_nonneg W A M

/-- The optimal worst-case recovery error is always nonnegative. -/
theorem optimalWorstCaseError_nonneg (W : Submodule ℝ V) [W.HasOrthogonalProjection] (M : Set V) :
    0 ≤ optimalWorstCaseError W M := by
  rw [optimalWorstCaseError_def]; apply Real.sInf_nonneg; rintro _ ⟨A, _, rfl⟩
  exact worstCaseError_nonneg W A M

/-- The optimal worst-case error is bounded above by the worst-case error of any recovery mapping
$A : W \to V$ with bounded recovery errors on $M$. -/
theorem optimalWorstCaseError_le_worstCaseError (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (A : W → V) {M : Set V}
    (hbdd : BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M)) :
    optimalWorstCaseError W M ≤ worstCaseError W A M := by
  rw [optimalWorstCaseError_def]
  exact csInf_le (bddBelow_image_worstCaseError W M) ⟨A, hbdd, rfl⟩

@[simp, grind =] theorem optimalWorstCaseError_empty (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] :
    optimalWorstCaseError W (∅ : Set V) = 0 := by
  refine le_antisymm ?_ (optimalWorstCaseError_nonneg W ∅)
  simpa using optimalWorstCaseError_le_worstCaseError W (fun _ ↦ (0 : V)) (M := ∅) (by simp)

/-- Any mapping $A : W \to V$ sending the projected model class $P_W(M)$ to a bounded subset of $V$
has bounded pointwise recovery errors on a bounded model class $M$. -/
theorem bddAbove_worstCaseError_of_isBounded_image (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    {A : W → V} {M : Set V} (hbddM : Bornology.IsBounded M)
    (hbddA : Bornology.IsBounded (A '' (W.orthogonalProjectionOnto '' M))) :
    BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M) := by
  obtain ⟨RM, hRM⟩ := hbddM.exists_norm_le
  obtain ⟨RA, hRA⟩ := hbddA.exists_norm_le
  refine ⟨RM + RA, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hAu : A (W.orthogonalProjectionOnto u) ∈ A '' (W.orthogonalProjectionOnto '' M) :=
    Set.mem_image_of_mem A (Set.mem_image_of_mem _ hu)
  exact (norm_sub_le _ _).trans (add_le_add (hRM u hu) (hRA _ hAu))

/-- Every continuous linear recovery operator $A : W \toL[\mathbb{R}] V$ has bounded pointwise
recovery errors on any bounded model class $M \subseteq V$. -/
theorem bddAbove_worstCaseError_of_continuousLinearMap (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (A : W →L[ℝ] V) {M : Set V} (hbddM : Bornology.IsBounded M) :
    BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M) :=
  bddAbove_worstCaseError_of_isBounded_image W hbddM
    (A.lipschitzWith.isBounded_image
      (W.lipschitzWith_orthogonalProjectionOnto.isBounded_image hbddM))

/-! ### 4. Observation Slices and Chebyshev Recovery -/

/-- The observation slice $M_w = M \cap (w + W^\perp)$ consisting of all elements of $M$ sharing
the orthogonal projection $w \in W$. -/
@[expose] noncomputable def observationSlice (W : Submodule ℝ V) (M : Set V) (w : W) : Set V :=
  M ∩ ((w : V) +ᵥ (Wᗮ : Set V))

/-- Unfolded definition of `OptimalRecovery.observationSlice`. -/
theorem observationSlice_def (W : Submodule ℝ V) (M : Set V) (w : W) :
    observationSlice W M w = M ∩ ((w : V) +ᵥ (Wᗮ : Set V)) := rfl

/-- An element $u \in V$ belongs to `observationSlice W M w` if and only if $u \in M$ and its
orthogonal projection onto $W$ equals $w$. -/
@[simp, grind =] theorem mem_observationSlice_iff (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (M : Set V) (w : W) (u : V) :
    u ∈ observationSlice W M w ↔ u ∈ M ∧ W.starProjection u = w := by
  rw [observationSlice_def, Set.mem_inter_iff, Set.mem_vadd_set]
  refine and_congr_right fun _ ↦ ⟨?_, fun hproj ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact Submodule.eq_starProjection_of_mem_orthogonal' w.property hz rfl
  · refine ⟨u - (w : V), ?_, add_sub_cancel _ _⟩
    rw [← hproj]; exact Submodule.sub_starProjection_mem_orthogonal u

private lemma orthogonalProjectionOnto_eq_of_mem_observationSlice {W : Submodule ℝ V}
    [W.HasOrthogonalProjection] {M : Set V} {w : W} {u : V}
    (hu : u ∈ observationSlice W M w) :
    W.orthogonalProjectionOnto u = w := by
  ext; simpa using (mem_observationSlice_iff W M w u).mp hu |>.2

private lemma mem_observationSlice_orthogonalProjectionOnto {W : Submodule ℝ V}
    [W.HasOrthogonalProjection] {M : Set V} {u : V} (hu : u ∈ M) :
    u ∈ observationSlice W M (W.orthogonalProjectionOnto u) := by
  rw [mem_observationSlice_iff]; exact ⟨hu, rfl⟩

/-- An observation slice `observationSlice W M w` is nonempty if and only if $w$ belongs to the
projected model class $P_W(M)$. -/
theorem observationSlice_nonempty_iff (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (M : Set V) (w : W) :
    (observationSlice W M w).Nonempty ↔ (w : V) ∈ W.starProjection '' M := by
  simp only [Set.Nonempty, mem_observationSlice_iff, Set.mem_image]

/-- Every observation slice of a bounded model class $M$ is bounded. -/
theorem isBounded_observationSlice (W : Submodule ℝ V)
    {M : Set V} (hbdd : Bornology.IsBounded M) (w : W) :
    Bornology.IsBounded (observationSlice W M w) :=
  hbdd.subset Set.inter_subset_left

private lemma worstCaseError_observationSlice_eq_chebyshevPointRadius (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (A : W → V) (M : Set V) (w : W) :
    worstCaseError W A (observationSlice W M w) =
      InnerProductSpace.chebyshevPointRadius (observationSlice W M w) (A w) := by
  rw [worstCaseError_def, InnerProductSpace.chebyshevPointRadius_def]
  congr 1
  exact Set.image_congr fun u hu ↦ by rw [orthogonalProjectionOnto_eq_of_mem_observationSlice hu]

/-- The Chebyshev center recovery mapping $w \mapsto c(M_w)$, sending each observation $w \in W$
to the Chebyshev center of the corresponding slice `observationSlice W M w`. -/
@[expose] noncomputable def chebyshevRecovery [CompleteSpace V] (W : Submodule ℝ V)
    (M : Set V) (w : W) : V :=
  NumericalAnalysis.OptimalRecovery.chebyshevCenter (observationSlice W M w)

/-- Unfolded definition of `OptimalRecovery.chebyshevRecovery`. -/
theorem chebyshevRecovery_def [CompleteSpace V] (W : Submodule ℝ V) (M : Set V) :
    chebyshevRecovery W M =
      fun w ↦ InnerProductSpace.chebyshevCenter (observationSlice W M w) := rfl

/-- Pointwise evaluation of `OptimalRecovery.chebyshevRecovery`. -/
@[simp, grind =] theorem chebyshevRecovery_apply [CompleteSpace V] (W : Submodule ℝ V)
    (M : Set V) (w : W) :
    chebyshevRecovery W M w = InnerProductSpace.chebyshevCenter (observationSlice W M w) := rfl

/-- On any nonempty slice `observationSlice W M w` of a bounded model class $M$, the worst-case
error of `chebyshevRecovery W M` equals the Chebyshev radius of the slice. -/
theorem worstCaseError_chebyshevRecovery_observationSlice_eq [CompleteSpace V]
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M)
    {w : W} (hw : (observationSlice W M w).Nonempty) :
    worstCaseError W (chebyshevRecovery W M) (observationSlice W M w) =
      InnerProductSpace.chebyshevRadius (observationSlice W M w) := by
  rw [worstCaseError_observationSlice_eq_chebyshevPointRadius, chebyshevRecovery_apply]
  exact InnerProductSpace.chebyshevPointRadius_chebyshevCenter hw
    (isBounded_observationSlice W hbdd w)

/-- On any nonempty slice `observationSlice W M w` of a bounded model class $M$, the optimal
worst-case recovery error equals the Chebyshev radius of the slice. -/
theorem optimalWorstCaseError_observationSlice_eq (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M)
    {w : W} (hw : (observationSlice W M w).Nonempty) :
    optimalWorstCaseError W (observationSlice W M w) =
      InnerProductSpace.chebyshevRadius (observationSlice W M w) := by
  classical
  have hslice_bdd := isBounded_observationSlice W hbdd w
  have himg : ((fun A : W → V ↦ worstCaseError W A (observationSlice W M w)) ''
      { A : W → V | BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) ''
        observationSlice W M w) }) =
      Set.range (InnerProductSpace.chebyshevPointRadius (observationSlice W M w)) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, _, rfl⟩
      exact ⟨A w, (worstCaseError_observationSlice_eq_chebyshevPointRadius W A M w).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨fun _ ↦ v, ?_, worstCaseError_observationSlice_eq_chebyshevPointRadius W _ M w⟩
      exact bddAbove_worstCaseError_of_isBounded_image W hslice_bdd
        ((Bornology.isBounded_singleton (x := v)).subset (by rintro _ ⟨_, _, rfl⟩; rfl))
  rw [optimalWorstCaseError_def, himg, InnerProductSpace.chebyshevRadius_def, ite_eq_left hw]

private lemma bddAbove_range_chebyshevRadius_observationSlice (W : Submodule ℝ V)
    {M : Set V} (hbdd : Bornology.IsBounded M) :
    BddAbove (Set.range fun w : W ↦
      InnerProductSpace.chebyshevRadius (observationSlice W M w)) := by
  refine ⟨Metric.diam M, ?_⟩; rintro _ ⟨w, rfl⟩
  exact (InnerProductSpace.chebyshevRadius_le_diam (isBounded_observationSlice W hbdd w)).trans
    (Metric.diam_mono Set.inter_subset_left hbdd)

private lemma norm_sub_chebyshevRecovery_le_chebyshevRadius [CompleteSpace V] (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M) {u : V} (hu : u ∈ M) :
    ‖u - chebyshevRecovery W M (W.orthogonalProjectionOnto u)‖ ≤
      InnerProductSpace.chebyshevRadius (observationSlice W M (W.orthogonalProjectionOnto u)) := by
  set w : W := W.orthogonalProjectionOnto u
  have hu_slice := mem_observationSlice_orthogonalProjectionOnto (W := W) hu
  have hslice_bdd := isBounded_observationSlice W hbdd w
  exact (InnerProductSpace.norm_sub_le_chebyshevPointRadius hslice_bdd hu_slice _).trans_eq
    (InnerProductSpace.chebyshevPointRadius_chebyshevCenter ⟨u, hu_slice⟩ hslice_bdd)

private lemma bddAbove_chebyshevRecovery [CompleteSpace V] (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M) :
    BddAbove ((fun u ↦ ‖u - chebyshevRecovery W M (W.orthogonalProjectionOnto u)‖) '' M) := by
  refine ⟨Metric.diam M, ?_⟩; rintro _ ⟨u, hu, rfl⟩
  exact (norm_sub_chebyshevRecovery_le_chebyshevRadius W hbdd hu).trans
    ((InnerProductSpace.chebyshevRadius_le_diam (isBounded_observationSlice W hbdd _)).trans
      (Metric.diam_mono Set.inter_subset_left hbdd))

/-- For any bounded model class $M \subseteq V$, the optimal worst-case recovery error equals the
supremum of the Chebyshev radii of all observation slices `observationSlice W M w`. -/
theorem optimalWorstCaseError_eq_sSup_chebyshevRadius (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M) :
    optimalWorstCaseError W M =
      sSup (Set.range fun w : W ↦
        InnerProductSpace.chebyshevRadius (observationSlice W M w)) := by
  classical
  let S : ℝ := sSup (Set.range fun w : W ↦
    InnerProductSpace.chebyshevRadius (observationSlice W M w))
  rcases Set.eq_empty_or_nonempty M with rfl | hne
  · rw [optimalWorstCaseError_empty]
    refine (le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_).symm
    · rintro _ ⟨w, rfl⟩; dsimp only
      rw [show observationSlice W (∅ : Set V) w = ∅ by simp [observationSlice_def],
        InnerProductSpace.chebyshevRadius_empty]
    · apply Real.sSup_nonneg; rintro _ ⟨_, rfl⟩; exact InnerProductSpace.chebyshevRadius_nonneg _
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hchoose : ∀ w : W, (observationSlice W M w).Nonempty →
          ∃ v : V, InnerProductSpace.chebyshevPointRadius (observationSlice W M w) v <
            InnerProductSpace.chebyshevRadius (observationSlice W M w) + ε / 2 := by
        intro w hw
        have hlt : sInf (Set.range
            (InnerProductSpace.chebyshevPointRadius (observationSlice W M w))) <
            InnerProductSpace.chebyshevRadius (observationSlice W M w) + ε / 2 := by
          rw [InnerProductSpace.chebyshevRadius_def, ite_eq_left hw]; linarith
        obtain ⟨_, ⟨v, rfl⟩, hv⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
        exact ⟨v, hv⟩
      let Aε : W → V := fun w ↦
        if hw : (observationSlice W M w).Nonempty then (hchoose w hw).choose else 0
      have hAε_bound : ∀ u ∈ M, ‖u - Aε (W.orthogonalProjectionOnto u)‖ ≤ S + ε / 2 := by
        intro u hu
        set w : W := W.orthogonalProjectionOnto u
        have hu_slice := mem_observationSlice_orthogonalProjectionOnto (W := W) hu
        have hw : (observationSlice W M w).Nonempty := ⟨u, hu_slice⟩
        have hle_pt := InnerProductSpace.norm_sub_le_chebyshevPointRadius
          (isBounded_observationSlice W hbdd w) hu_slice (Aε w)
        have hlt_pt : InnerProductSpace.chebyshevPointRadius (observationSlice W M w) (Aε w) <
            InnerProductSpace.chebyshevRadius (observationSlice W M w) + ε / 2 := by
          rw [show Aε w = (hchoose w hw).choose from dite_eq_left hw]
          exact (hchoose w hw).choose_spec
        linarith [le_csSup (bddAbove_range_chebyshevRadius_observationSlice W hbdd)
          (Set.mem_range_self w)]
      have hAε_bdd : BddAbove ((fun u ↦ ‖u - Aε (W.orthogonalProjectionOnto u)‖) '' M) :=
        ⟨S + ε / 2, by rintro _ ⟨u, hu, rfl⟩; exact hAε_bound u hu⟩
      linarith [optimalWorstCaseError_le_worstCaseError W Aε hAε_bdd,
        (worstCaseError_le_iff W Aε hne hAε_bdd).mpr hAε_bound]
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨w, rfl⟩; dsimp only
      by_cases hw : (observationSlice W M w).Nonempty
      · rw [optimalWorstCaseError_def]
        refine le_csInf ⟨worstCaseError W (0 : W →L[ℝ] V) M, 0,
          bddAbove_worstCaseError_of_continuousLinearMap W 0 hbdd, rfl⟩ ?_
        rintro _ ⟨A, hA_bdd, rfl⟩
        have hslice_le : worstCaseError W A (observationSlice W M w) ≤ worstCaseError W A M := by
          rw [worstCaseError_le_iff W A hw (hA_bdd.mono (Set.image_mono Set.inter_subset_left))]
          exact fun u hu ↦ norm_sub_le_worstCaseError W A hA_bdd hu.1
        rw [worstCaseError_observationSlice_eq_chebyshevPointRadius] at hslice_le
        exact (InnerProductSpace.chebyshevRadius_le_chebyshevPointRadius hw (A w)).trans hslice_le
      · rw [Set.not_nonempty_iff_eq_empty.mp hw, InnerProductSpace.chebyshevRadius_empty]
        exact optimalWorstCaseError_nonneg W M

/-- Chebyshev center recovery achieves the global optimal worst-case recovery error on any bounded
model class $M \subseteq V$ in a real Hilbert space $V$. -/
theorem worstCaseError_chebyshevRecovery_eq_optimalWorstCaseError [CompleteSpace V]
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M) :
    worstCaseError W (chebyshevRecovery W M) M = optimalWorstCaseError W M := by
  refine le_antisymm ?_
    (optimalWorstCaseError_le_worstCaseError W (chebyshevRecovery W M)
      (bddAbove_chebyshevRecovery W hbdd))
  rw [optimalWorstCaseError_eq_sSup_chebyshevRadius W hbdd]
  by_cases hne : M.Nonempty
  · rw [worstCaseError_le_iff W (chebyshevRecovery W M) hne (bddAbove_chebyshevRecovery W hbdd)]
    exact fun u hu ↦ (norm_sub_chebyshevRecovery_le_chebyshevRadius W hbdd hu).trans
      (le_csSup (bddAbove_range_chebyshevRadius_observationSlice W hbdd) (Set.mem_range_self _))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, worstCaseError_empty]
    apply Real.sSup_nonneg; rintro _ ⟨_, rfl⟩; exact InnerProductSpace.chebyshevRadius_nonneg _

/-! ### 5. Null-Space Diameter Benchmark and Injectivity Characterization -/

/-- The null-space slice diameter $\sup_{w \in W} \mathrm{diam}(M_w)$ of a model class
$M \subseteq V$ with respect to observations in $W$. -/
@[expose] noncomputable def nullDiameter (W : Submodule ℝ V) (M : Set V) : ℝ :=
  sSup (Set.range fun w : W ↦ Metric.diam (observationSlice W M w))

/-- Unfolded definition of `OptimalRecovery.nullDiameter`. -/
theorem nullDiameter_def (W : Submodule ℝ V) (M : Set V) :
    nullDiameter W M = sSup (Set.range fun w : W ↦ Metric.diam (observationSlice W M w)) := rfl

private lemma bddAbove_range_diam_observationSlice (W : Submodule ℝ V)
    {M : Set V} (hbdd : Bornology.IsBounded M) :
    BddAbove (Set.range fun w : W ↦ Metric.diam (observationSlice W M w)) := by
  refine ⟨Metric.diam M, ?_⟩; rintro _ ⟨_, rfl⟩; exact Metric.diam_mono Set.inter_subset_left hbdd

/-- The null-space diameter is always nonnegative. -/
theorem nullDiameter_nonneg (W : Submodule ℝ V) (M : Set V) :
    0 ≤ nullDiameter W M := by
  rw [nullDiameter_def]; apply Real.sSup_nonneg; rintro _ ⟨_, rfl⟩; exact Metric.diam_nonneg

@[simp, grind =] theorem nullDiameter_empty (W : Submodule ℝ V) :
    nullDiameter W (∅ : Set V) = 0 := by
  refine le_antisymm ?_ (nullDiameter_nonneg W ∅)
  rw [nullDiameter_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨w, rfl⟩; dsimp only
  rw [show observationSlice W (∅ : Set V) w = ∅ by simp [observationSlice_def], Metric.diam_empty]

/-- For a bounded model class $M \subseteq V$, `nullDiameter W M` equals the supremum of $\|u - v\|$
over all pairs $u, v \in M$ whose difference lies in the orthogonal complement $W^\perp$. -/
theorem nullDiameter_eq_sSup_orthogonal_sub (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    {M : Set V} (hbdd : Bornology.IsBounded M) :
    nullDiameter W M = sSup { r : ℝ | ∃ u ∈ M, ∃ v ∈ M, u - v ∈ Wᗮ ∧ ‖u - v‖ = r } := by
  rcases Set.eq_empty_or_nonempty M with rfl | ⟨u₀, hu₀⟩
  · rw [nullDiameter_empty]
    have hD_empty : { r : ℝ | ∃ u ∈ (∅ : Set V), ∃ v ∈ (∅ : Set V), u - v ∈ Wᗮ ∧ ‖u - v‖ = r } =
        ∅ := by ext; simp
    rw [hD_empty, Real.sSup_empty]
  · set D : Set ℝ := { r : ℝ | ∃ u ∈ M, ∃ v ∈ M, u - v ∈ Wᗮ ∧ ‖u - v‖ = r }
    have hD_ne : D.Nonempty := ⟨0, u₀, hu₀, u₀, hu₀, by simp⟩
    have hD_bdd : BddAbove D := by
      refine ⟨Metric.diam M, ?_⟩
      rintro r ⟨u, hu, v, hv, _, rfl⟩
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hbdd hu hv
    have hD_nonneg : 0 ≤ sSup D := by
      apply Real.sSup_nonneg; rintro _ ⟨u, _, v, _, _, rfl⟩; exact norm_nonneg (u - v)
    refine le_antisymm ?_ ?_
    · rw [nullDiameter_def]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨w, rfl⟩
      refine Metric.diam_le_of_forall_dist_le hD_nonneg fun u hu v hv ↦ ?_
      obtain ⟨huM, huP⟩ := (mem_observationSlice_iff W M w u).mp hu
      obtain ⟨hvM, hvP⟩ := (mem_observationSlice_iff W M w v).mp hv
      have huv_orth : u - v ∈ Wᗮ := by
        rw [← W.starProjection_apply_eq_zero_iff, map_sub, huP, hvP, sub_self]
      rw [dist_eq_norm]
      exact le_csSup hD_bdd ⟨u, huM, v, hvM, huv_orth, rfl⟩
    · refine csSup_le hD_ne ?_
      rintro r ⟨u, huM, v, hvM, huv_orth, rfl⟩
      set w : W := W.orthogonalProjectionOnto u
      have hu_slice := mem_observationSlice_orthogonalProjectionOnto (W := W) huM
      have hv_slice : v ∈ observationSlice W M w := by
        rw [mem_observationSlice_iff]
        refine ⟨hvM, ?_⟩
        have hzero := W.starProjection_apply_eq_zero_iff.mpr huv_orth
        rw [map_sub, sub_eq_zero] at hzero
        exact hzero.symm
      calc
        ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
        _ ≤ Metric.diam (observationSlice W M w) :=
          Metric.dist_le_diam_of_mem (isBounded_observationSlice W hbdd w) hu_slice hv_slice
        _ ≤ nullDiameter W M := by
          rw [nullDiameter_def]
          exact le_csSup (bddAbove_range_diam_observationSlice W hbdd) (Set.mem_range_self w)

/-- Two-sided benchmark lower bound: half the null-space slice diameter is at most the optimal
worst-case recovery error on any bounded model class $M \subseteq V$. -/
theorem half_nullDiameter_le_optimalWorstCaseError (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M) :
    (1 / 2 : ℝ) * nullDiameter W M ≤ optimalWorstCaseError W M := by
  rw [optimalWorstCaseError_eq_sSup_chebyshevRadius W hbdd]
  have hdiam_le : nullDiameter W M ≤
      2 * sSup (Set.range fun w : W ↦
        InnerProductSpace.chebyshevRadius (observationSlice W M w)) := by
    rw [nullDiameter_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    have hhalf := InnerProductSpace.half_diam_le_chebyshevRadius
      (isBounded_observationSlice W hbdd w)
    have hle_sup := le_csSup (bddAbove_range_chebyshevRadius_observationSlice W hbdd)
      (Set.mem_range_self w)
    linarith
  linarith

/-- Two-sided benchmark upper bound: the optimal worst-case recovery error on any bounded model
class $M \subseteq V$ is at most `nullDiameter W M`. -/
theorem optimalWorstCaseError_le_nullDiameter (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M) :
    optimalWorstCaseError W M ≤ nullDiameter W M := by
  rw [optimalWorstCaseError_eq_sSup_chebyshevRadius W hbdd, nullDiameter_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨w, rfl⟩
  exact (InnerProductSpace.chebyshevRadius_le_diam (isBounded_observationSlice W hbdd w)).trans
    (le_csSup (bddAbove_range_diam_observationSlice W hbdd) (Set.mem_range_self w))

/-- On a bounded model class $M \subseteq V$, the orthogonal projection onto $W$ is injective on
$M$ if and only if `nullDiameter W M = 0`. -/
theorem injOn_starProjection_iff_nullDiameter_eq_zero (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {M : Set V} (hbdd : Bornology.IsBounded M) :
    Set.InjOn W.starProjection M ↔ nullDiameter W M = 0 := by
  constructor
  · intro hinj
    refine le_antisymm ?_ (nullDiameter_nonneg W M)
    rw [nullDiameter_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩; dsimp only
    have hsub : (observationSlice W M w).Subsingleton := fun u hu v hv ↦
      hinj ((mem_observationSlice_iff W M w u).mp hu).1
        ((mem_observationSlice_iff W M w v).mp hv).1
        (((mem_observationSlice_iff W M w u).mp hu).2.trans
          ((mem_observationSlice_iff W M w v).mp hv).2.symm)
    rw [Metric.diam_subsingleton hsub]
  · intro hzero u hu v hv hproj
    set w : W := W.orthogonalProjectionOnto u
    have hu_slice := mem_observationSlice_orthogonalProjectionOnto (W := W) hu
    have hv_slice : v ∈ observationSlice W M w := by
      rw [mem_observationSlice_iff]; exact ⟨hv, hproj.symm⟩
    have hdist_le : dist u v ≤ nullDiameter W M := by
      refine (Metric.dist_le_diam_of_mem (isBounded_observationSlice W hbdd w)
        hu_slice hv_slice).trans ?_
      rw [nullDiameter_def]
      exact le_csSup (bddAbove_range_diam_observationSlice W hbdd) (Set.mem_range_self w)
    exact dist_le_zero.mp (hzero ▸ hdist_le)

end Benchmarks

/-! ### 6. Concrete Non-Degenerate Benchmark Witness in `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitness

/-- The horizontal coordinate line $\mathbb{R} e_0 \subseteq \mathbb{R}^2$. -/
@[expose] noncomputable def horizontalLine : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Unfolded definition of `OptimalRecovery.horizontalLine`. -/
theorem horizontalLine_def :
    horizontalLine = (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := rfl

/-- The disconnected two-point vertical slice $\{(0, -1), (0, 1)\} \subseteq \mathbb{R}^2$. -/
@[expose] noncomputable def twoPointSlice : Set (EuclideanSpace ℝ (Fin 2)) :=
  {-EuclideanSpace.single (1 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}

/-- Unfolded definition of `OptimalRecovery.twoPointSlice`. -/
theorem twoPointSlice_def :
    twoPointSlice =
      {-EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} := rfl

private lemma nonempty_twoPointSlice : twoPointSlice.Nonempty := by
  rw [twoPointSlice_def]; exact Set.insert_nonempty _ _

private lemma isBounded_twoPointSlice : Bornology.IsBounded twoPointSlice := by
  rw [twoPointSlice_def]; exact Bornology.isBounded_singleton.insert _

private lemma chebyshevCenter_twoPointSlice_eq_zero :
    InnerProductSpace.chebyshevCenter twoPointSlice = 0 := by
  refine InnerProductSpace.chebyshevCenter_eq_of_symmetric nonempty_twoPointSlice
    isBounded_twoPointSlice fun u hu ↦ ?_
  rw [twoPointSlice_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl | rfl <;> simp

/-- For the disconnected non-convex model class `twoPointSlice` $= \{(0, -1), (0, 1)\}$ in
$\mathbb{R}^2$, the unique Chebyshev center is $(0, 0) \notin \text{`twoPointSlice`}$. -/
theorem chebyshevCenter_twoPointSlice_notMem :
    InnerProductSpace.chebyshevCenter twoPointSlice = 0 ∧
      InnerProductSpace.chebyshevCenter twoPointSlice ∉ twoPointSlice := by
  refine ⟨chebyshevCenter_twoPointSlice_eq_zero, ?_⟩
  rw [chebyshevCenter_twoPointSlice_eq_zero, twoPointSlice_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rintro (h | h) <;>
    { have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp at h1 }

/-- Complete concrete benchmark verification on `twoPointSlice` over `horizontalLine` in
`EuclideanSpace ℝ (Fin 2)`: `chebyshevRadius = 1`, `chebyshevRecovery` at $0$ is $0 \notin M$,
`optimalWorstCaseError = 1`, and `nullDiameter = 2` (attaining the sharp factor $1/2$). -/
theorem twoPointSlice_benchmark :
    InnerProductSpace.chebyshevRadius twoPointSlice = 1 ∧
      chebyshevRecovery horizontalLine twoPointSlice 0 = 0 ∧
      optimalWorstCaseError horizontalLine twoPointSlice = 1 ∧
      nullDiameter horizontalLine twoPointSlice = 2 := by
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hrad : InnerProductSpace.chebyshevRadius twoPointSlice = 1 := by
    rw [← InnerProductSpace.chebyshevPointRadius_chebyshevCenter nonempty_twoPointSlice
      isBounded_twoPointSlice, chebyshevCenter_twoPointSlice_eq_zero]
    refine le_antisymm ?_ ?_
    · rw [InnerProductSpace.chebyshevPointRadius_le_iff nonempty_twoPointSlice
        isBounded_twoPointSlice]
      intro u hu
      rw [twoPointSlice_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl <;> simp [e₁, he₁_norm]
    · have hmem : e₁ ∈ twoPointSlice := by simp [twoPointSlice_def, e₁]
      simpa [he₁_norm] using InnerProductSpace.norm_sub_le_chebyshevPointRadius
        isBounded_twoPointSlice hmem 0
  have he₁_orth : e₁ ∈ horizontalLineᗮ := by
    rw [horizontalLine_def, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e₁, EuclideanSpace.inner_single_left]
  have hproj_zero : ∀ u ∈ twoPointSlice, horizontalLine.starProjection u = 0 := by
    intro u hu
    rw [horizontalLine.starProjection_apply_eq_zero_iff]
    rw [twoPointSlice_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact horizontalLineᗮ.neg_mem he₁_orth
    · exact he₁_orth
  have hslice_zero : observationSlice horizontalLine twoPointSlice 0 = twoPointSlice := by
    ext u
    rw [mem_observationSlice_iff, Submodule.coe_zero, and_iff_left_of_imp]
    exact hproj_zero u
  have hrec : chebyshevRecovery horizontalLine twoPointSlice 0 = 0 := by
    rw [chebyshevRecovery_apply, hslice_zero, chebyshevCenter_twoPointSlice_eq_zero]
  have hslice_other : ∀ w : horizontalLine, w ≠ 0 →
      observationSlice horizontalLine twoPointSlice w = ∅ := by
    intro w hw; ext u
    simp only [mem_observationSlice_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hu hproj ↦ hw (Subtype.ext (hproj.symm.trans (hproj_zero u hu)))
  have hopt : optimalWorstCaseError horizontalLine twoPointSlice = 1 := by
    rw [optimalWorstCaseError_eq_sSup_chebyshevRadius horizontalLine isBounded_twoPointSlice]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨w, rfl⟩; dsimp only
      by_cases hw : w = 0
      · rw [hw, hslice_zero, hrad]
      · rw [hslice_other w hw, InnerProductSpace.chebyshevRadius_empty]; norm_num
    · have hle := le_csSup
        (bddAbove_range_chebyshevRadius_observationSlice horizontalLine isBounded_twoPointSlice)
        (Set.mem_range_self (0 : horizontalLine))
      rwa [hslice_zero, hrad] at hle
  have hnull : nullDiameter horizontalLine twoPointSlice = 2 := by
    have hd : dist (-e₁) e₁ = 2 := by
      rw [dist_eq_norm, show -e₁ - e₁ = (-2 : ℝ) • e₁ by rw [neg_smul, two_smul]; abel,
        norm_smul, he₁_norm]; norm_num
    have hupper := half_nullDiameter_le_optimalWorstCaseError horizontalLine isBounded_twoPointSlice
    have hlower : 2 ≤ nullDiameter horizontalLine twoPointSlice := by
      calc
        (2 : ℝ) = dist (-e₁) e₁ := hd.symm
        _ ≤ Metric.diam (observationSlice horizontalLine twoPointSlice 0) := by
          rw [hslice_zero]
          exact Metric.dist_le_diam_of_mem isBounded_twoPointSlice
            (by simp [twoPointSlice_def, e₁]) (by simp [twoPointSlice_def, e₁])
        _ ≤ nullDiameter horizontalLine twoPointSlice := by
          rw [nullDiameter_def]
          exact le_csSup
            (bddAbove_range_diam_observationSlice horizontalLine isBounded_twoPointSlice)
            (Set.mem_range_self (0 : horizontalLine))
    linarith
  exact ⟨hrad, hrec, hopt, hnull⟩

end ConcreteWitness

end OptimalRecovery
