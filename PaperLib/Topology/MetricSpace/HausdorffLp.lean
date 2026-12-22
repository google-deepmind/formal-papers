module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Directed Hausdorff Distance and $\ell^r$-Hausdorff Metrics

This module develops the metric-space theory of the directed Hausdorff distance
`Metric.directedHausdorffDist`, coordinate-norm helpers for two-dimensional `PiLp r` vectors
`WithLp.toLp r ![a, b]`, and the family of $\ell^r$-Hausdorff distances `Metric.lpHausdorffDist`
for $1 \le r \le \infty$, unifying the Pompeiu--Hausdorff metric ($r = \infty$) and the
Pompeiu--Eggleston metric ($r = 1$).

To avoid any typeclass diamond with Mathlib's `MetricSpace` on `TopologicalSpace.NonemptyCompacts`,
`Metric.lpHausdorffDist` is defined directly on `Set X` as a real-valued function whose metric
axioms hold on nonempty compact sets.

## Main declarations

- `Metric.directedHausdorffDist`, `Metric.directedHausdorffDist_def`,
  `Metric.directedHausdorffDist_nonneg`, `Metric.directedHausdorffDist_empty_left`,
  `Metric.directedHausdorffDist_empty_right`, `Metric.directedHausdorffDist_closure_right`:
  directed Hausdorff distance $\sup_{x \in C} \mathrm{dist}(x, D)$ and its basic identities.
- `Metric.infDist_le_directedHausdorffDist`, `Metric.directedHausdorffDist_le_iff`,
  `Metric.exists_mem_infDist_eq_directedHausdorffDist`, `Metric.directedHausdorffDist_mono_left`,
  `Metric.directedHausdorffDist_antitone_right`, `Metric.directedHausdorffDist_image_isometry`:
  order, monotonicity, attainment, and isometry invariance for `Metric.directedHausdorffDist`.
- `Metric.directedHausdorffDist_self`, `Metric.directedHausdorffDist_eq_zero_iff_subset`,
  `Metric.eq_of_directedHausdorffDist_eq_zero`, `Metric.directedHausdorffDist_triangle`,
  `Metric.max_directedHausdorffDist_eq_hausdorffDist`: quasimetric axioms for
  `Metric.directedHausdorffDist` and bridge to `Metric.hausdorffDist`.
- `Metric.norm_toLp_pair_nonneg`, `Metric.norm_toLp_pair_swap`, `Metric.norm_toLp_pair_zero`,
  `Metric.norm_toLp_pair_top`, `Metric.norm_toLp_pair_one`, `Metric.norm_toLp_pair_two`,
  `Metric.norm_toLp_pair_eq_rpow`, `Metric.norm_toLp_pair_eq_zero_iff`,
  `Metric.norm_toLp_pair_smul`, `Metric.norm_toLp_pair_smul_of_nonneg`,
  `Metric.norm_toLp_pair_add_le`, `Metric.norm_toLp_pair_mono`: reusable coordinate-norm API for
  `WithLp.toLp r ![a, b]` in `PiLp r (fun _ : Fin 2 ↦ ℝ)`.
- `Metric.lpHausdorffDist`, `Metric.lpHausdorffDist_def`, `Metric.lpHausdorffDist_nonneg`,
  `Metric.lpHausdorffDist_self`, `Metric.lpHausdorffDist_comm`,
  `Metric.lpHausdorffDist_eq_zero_iff`, `Metric.lpHausdorffDist_triangle`,
  `Metric.lpHausdorffDist_top_eq_hausdorffDist`, `Metric.lpHausdorffDist_one_eq_add`,
  `Metric.lpHausdorffDist_two_eq_sqrt`, `Metric.hausdorffDist_le_lpHausdorffDist`,
  `Metric.lpHausdorffDist_le_norm_pair_one_mul_hausdorffDist`,
  `Metric.lpHausdorffDist_image_isometry`: $\ell^r$-Hausdorff distance, metric axioms on nonempty
  compact sets, specializations ($r = \infty, 1, 2$), and comparison with `Metric.hausdorffDist`.
- `Metric.directedHausdorffDist_Icc_zero_one_zero_two`,
  `Metric.directedHausdorffDist_Icc_zero_two_zero_one`,
  `Metric.directedHausdorffDist_Icc_zero_one_zero_two_ne`,
  `Metric.lpHausdorffDist_top_Icc_zero_one_zero_two`,
  `Metric.lpHausdorffDist_one_Icc_zero_one_zero_two`,
  `Metric.lpHausdorffDist_top_Icc_zero_one_self`: concrete `[Nontrivial]` asymmetry and evaluation
  witnesses on `ℝ`.

## References

* Sushovan Majhi, Jeffrey Vitter, Carola Wenk, *Approximating Gromov-Hausdorff Distance in
  Euclidean Space*, arXiv:1912.13008 (2019) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped ENNReal

namespace Metric

/-! ### Directed Hausdorff Distance -/

section DirectedHausdorff

variable {X : Type*} [PseudoMetricSpace X]

/-- The directed Hausdorff distance from `C` to `D` in a pseudometric space, defined as
`sSup ((fun x ↦ infDist x D) '' C)`. When `C = ∅` or `D = ∅`, this evaluates to the totalized
default `0`. -/
@[expose]
noncomputable def directedHausdorffDist (C D : Set X) : ℝ :=
  sSup ((fun x ↦ infDist x D) '' C)

/-- Unfolding lemma for `Metric.directedHausdorffDist`. -/
theorem directedHausdorffDist_def (C D : Set X) :
    directedHausdorffDist C D = sSup ((fun x ↦ infDist x D) '' C) :=
  rfl

/-- The directed Hausdorff distance between any two sets is nonnegative. -/
theorem directedHausdorffDist_nonneg {C D : Set X} : 0 ≤ directedHausdorffDist C D :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ infDist_nonneg

/-- The directed Hausdorff distance from the empty set vanishes. -/
@[simp]
theorem directedHausdorffDist_empty_left (D : Set X) : directedHausdorffDist ∅ D = 0 := by
  simp [directedHausdorffDist_def]

/-- Under Mathlib's totalized `infDist x ∅ = 0` convention, the directed Hausdorff distance to the
empty set vanishes. -/
@[simp]
theorem directedHausdorffDist_empty_right (C : Set X) : directedHausdorffDist C ∅ = 0 := by
  refine le_antisymm ?_ directedHausdorffDist_nonneg
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  · refine csSup_le (hCne.image _) ?_
    rintro _ ⟨x, _, rfl⟩
    simp

/-- Replacing the target set by its closure does not change `Metric.directedHausdorffDist`. -/
@[simp]
theorem directedHausdorffDist_closure_right (C D : Set X) :
    directedHausdorffDist C (closure D) = directedHausdorffDist C D := by
  simp [directedHausdorffDist_def, infDist_closure]

/-- On a compact set `C`, the point-to-set distance `infDist x D` for `x ∈ C` is bounded above by
`directedHausdorffDist C D`. -/
theorem infDist_le_directedHausdorffDist {C D : Set X} (hC : IsCompact C) {x : X} (hx : x ∈ C) :
    infDist x D ≤ directedHausdorffDist C D :=
  le_csSup (hC.image (continuous_infDist_pt D)).bddAbove ⟨x, hx, rfl⟩

/-- On a nonempty compact set `C`, `directedHausdorffDist C D ≤ c` holds if and only if
`infDist x D ≤ c` for every `x ∈ C`. -/
theorem directedHausdorffDist_le_iff {C D : Set X} (hC : IsCompact C) (hCne : C.Nonempty)
    {c : ℝ} : directedHausdorffDist C D ≤ c ↔ ∀ x ∈ C, infDist x D ≤ c := by
  rw [directedHausdorffDist_def,
    csSup_le_iff (hC.image (continuous_infDist_pt D)).bddAbove (hCne.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- On a nonempty compact set `C`, the directed Hausdorff distance `directedHausdorffDist C D` is
attained at some point `x ∈ C`. -/
theorem exists_mem_infDist_eq_directedHausdorffDist {C D : Set X} (hC : IsCompact C)
    (hCne : C.Nonempty) : ∃ x ∈ C, infDist x D = directedHausdorffDist C D := by
  obtain ⟨x, hx, hmax⟩ := hC.exists_isMaxOn hCne (continuous_infDist_pt D).continuousOn
  refine ⟨x, hx, le_antisymm (infDist_le_directedHausdorffDist hC hx) ?_⟩
  exact (directedHausdorffDist_le_iff hC hCne).mpr fun y hy ↦ hmax hy

private lemma bddAbove_image_infDist {C D : Set X} (hC : Bornology.IsBounded C)
    (hD : D.Nonempty) : BddAbove ((fun x ↦ infDist x D) '' C) := by
  obtain ⟨y₀, hy₀⟩ := hD
  obtain ⟨R, hR⟩ := hC.subset_closedBall y₀
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (infDist_le_dist_of_mem hy₀).trans (mem_closedBall.mp (hR hx))

/-- Left-hand monotonicity of `Metric.directedHausdorffDist`: if `C₁ ⊆ C₂` and `C₂` is bounded,
then `directedHausdorffDist C₁ D ≤ directedHausdorffDist C₂ D`. -/
theorem directedHausdorffDist_mono_left {C₁ C₂ D : Set X} (hC₂ : Bornology.IsBounded C₂)
    (hsub : C₁ ⊆ C₂) : directedHausdorffDist C₁ D ≤ directedHausdorffDist C₂ D := by
  rcases C₁.eq_empty_or_nonempty with rfl | hC₁ne
  · simpa using directedHausdorffDist_nonneg
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp
  exact csSup_le_csSup (bddAbove_image_infDist hC₂ hDne) (hC₁ne.image _) (image_mono hsub)

/-- Right-hand antitonicity of `Metric.directedHausdorffDist`: if `C` is bounded and `D₁ ⊆ D₂`
with `D₁` nonempty, then `directedHausdorffDist C D₂ ≤ directedHausdorffDist C D₁`. -/
theorem directedHausdorffDist_antitone_right {C D₁ D₂ : Set X} (hC : Bornology.IsBounded C)
    (hD₁ : D₁.Nonempty) (hsub : D₁ ⊆ D₂) :
    directedHausdorffDist C D₂ ≤ directedHausdorffDist C D₁ := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  refine csSup_le (hCne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (infDist_le_infDist_of_subset hsub hD₁).trans
    (le_csSup (bddAbove_image_infDist hC hD₁) ⟨x, hx, rfl⟩)

/-- The directed Hausdorff distance from any set `C` to itself vanishes. -/
@[simp]
theorem directedHausdorffDist_self (C : Set X) : directedHausdorffDist C C = 0 := by
  refine le_antisymm ?_ directedHausdorffDist_nonneg
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  · rw [directedHausdorffDist_def]
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (infDist_zero_of_mem hx).le

/-- For a compact set `C` and a nonempty closed set `D`, `directedHausdorffDist C D = 0` holds if
and only if `C ⊆ D`. -/
theorem directedHausdorffDist_eq_zero_iff_subset {C D : Set X} (hC : IsCompact C)
    (hD : IsClosed D) (hDne : D.Nonempty) : directedHausdorffDist C D = 0 ↔ C ⊆ D := by
  constructor
  · intro h0 x hx
    rw [hD.mem_iff_infDist_zero hDne]
    exact le_antisymm ((infDist_le_directedHausdorffDist hC hx).trans h0.le) infDist_nonneg
  · intro hsub
    refine le_antisymm ?_ directedHausdorffDist_nonneg
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · simp
    · exact (directedHausdorffDist_le_iff hC hCne).mpr fun x hx ↦
        (infDist_zero_of_mem (hsub hx)).le

/-- Directed triangle inequality for `Metric.directedHausdorffDist` when `C` is compact and the
intermediate set `E` is nonempty and compact. -/
theorem directedHausdorffDist_triangle {C D E : Set X} (hC : IsCompact C) (hE : IsCompact E)
    (hEne : E.Nonempty) :
    directedHausdorffDist C D ≤ directedHausdorffDist C E + directedHausdorffDist E D := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp only [directedHausdorffDist_empty_left, zero_add]
    exact directedHausdorffDist_nonneg
  · rw [directedHausdorffDist_le_iff hC hCne]
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hE.exists_infDist_eq_dist hEne x
    calc
      infDist x D ≤ infDist k D + dist x k := infDist_le_infDist_add_dist
      _ = infDist x E + infDist k D := by rw [← hxk, add_comm]
      _ ≤ directedHausdorffDist C E + directedHausdorffDist E D :=
          add_le_add (infDist_le_directedHausdorffDist hC hx)
            (infDist_le_directedHausdorffDist hE hk)

/-- On nonempty compact sets `C` and `D`, the maximum of the two directed Hausdorff distances
coincides with Mathlib's `Metric.hausdorffDist C D`. -/
theorem max_directedHausdorffDist_eq_hausdorffDist {C D : Set X} (hC : IsCompact C)
    (hCne : C.Nonempty) (hD : IsCompact D) (hDne : D.Nonempty) :
    max (directedHausdorffDist C D) (directedHausdorffDist D C) = hausdorffDist C D := by
  have hfin : hausdorffEDist C D ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hCne hDne hC.isBounded hD.isBounded
  have hfin' : hausdorffEDist D C ≠ ⊤ := by rwa [hausdorffEDist_comm]
  refine le_antisymm ?_ ?_
  · refine max_le ?_ ?_
    · rw [directedHausdorffDist_le_iff hC hCne]
      exact fun x hx ↦ infDist_le_hausdorffDist_of_mem hx hfin
    · rw [directedHausdorffDist_le_iff hD hDne, hausdorffDist_comm]
      exact fun x hx ↦ infDist_le_hausdorffDist_of_mem hx hfin'
  · refine hausdorffDist_le_of_infDist (le_max_of_le_left directedHausdorffDist_nonneg) ?_ ?_
    · exact fun x hx ↦ (infDist_le_directedHausdorffDist hC hx).trans (le_max_left _ _)
    · exact fun x hx ↦ (infDist_le_directedHausdorffDist hD hx).trans (le_max_right _ _)

end DirectedHausdorff

section DirectedHausdorffMetric

variable {X : Type*} [MetricSpace X]

/-- Point separation for `Metric.directedHausdorffDist` on nonempty compact sets in a metric
space: if both directed Hausdorff distances vanish, then the sets coincide. -/
theorem eq_of_directedHausdorffDist_eq_zero {C D : Set X} (hC : IsCompact C) (hCne : C.Nonempty)
    (hD : IsCompact D) (hDne : D.Nonempty) (hCD : directedHausdorffDist C D = 0)
    (hDC : directedHausdorffDist D C = 0) : C = D :=
  Subset.antisymm
    ((directedHausdorffDist_eq_zero_iff_subset hC hD.isClosed hDne).mp hCD)
    ((directedHausdorffDist_eq_zero_iff_subset hD hC.isClosed hCne).mp hDC)

end DirectedHausdorffMetric

section DirectedHausdorffIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Invariance of `Metric.directedHausdorffDist` under isometries. -/
theorem directedHausdorffDist_image_isometry {f : X → Y} (hf : Isometry f) (C D : Set X) :
    directedHausdorffDist (f '' C) (f '' D) = directedHausdorffDist C D := by
  simp only [directedHausdorffDist_def, Set.image_image, infDist_image hf]

end DirectedHausdorffIsometry

/-! ### Coordinate-Norm Helpers on `PiLp r (fun _ : Fin 2 ↦ ℝ)` -/

section PiLpPairNorm

/-- Nonnegativity of `‖WithLp.toLp r ![a, b]‖` for every exponent `r : ℝ≥0∞`. -/
theorem norm_toLp_pair_nonneg {r : ℝ≥0∞} (a b : ℝ) : 0 ≤ ‖WithLp.toLp r ![a, b]‖ := by
  rcases r.trichotomy with rfl | rfl | hr
  · rw [PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum hr]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Coordinate symmetry `‖WithLp.toLp r ![a, b]‖ = ‖WithLp.toLp r ![b, a]‖` for every exponent
`r : ℝ≥0∞`. -/
theorem norm_toLp_pair_swap {r : ℝ≥0∞} (a b : ℝ) :
    ‖WithLp.toLp r ![a, b]‖ = ‖WithLp.toLp r ![b, a]‖ := by
  rcases r.trichotomy with rfl | rfl | hr
  · rw [PiLp.norm_eq_card, PiLp.norm_eq_card]
    congr 1
    refine Finset.card_bij (fun i _ ↦ Equiv.swap (0 : Fin 2) 1 i) ?_ ?_ ?_
    · intro i hi
      fin_cases i <;> simpa using hi
    · intro i _ j _ h
      exact (Equiv.swap (0 : Fin 2) 1).injective h
    · intro j hj
      refine ⟨Equiv.swap (0 : Fin 2) 1 j, ?_, ?_⟩
      · fin_cases j <;> simpa using hj
      · simp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact (Equiv.swap (0 : Fin 2) 1).iSup_congr fun i ↦ by fin_cases i <;> simp
  · rw [PiLp.norm_eq_sum hr, PiLp.norm_eq_sum hr]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]

/-- Vanishing of `‖WithLp.toLp r ![0, 0]‖` for every exponent `r : ℝ≥0∞`. -/
theorem norm_toLp_pair_zero (r : ℝ≥0∞) : ‖WithLp.toLp r ![(0 : ℝ), 0]‖ = 0 := by
  rcases r.trichotomy with rfl | rfl | hr
  · simp [PiLp.norm_eq_card]
  · rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  · rw [PiLp.norm_eq_sum hr]
    simp [hr.ne', Real.zero_rpow]

/-- Exact evaluation of `‖WithLp.toLp ⊤ ![a, b]‖` as `max |a| |b|`. -/
theorem norm_toLp_pair_top (a b : ℝ) : ‖WithLp.toLp ⊤ ![a, b]‖ = max |a| |b| := by
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
  · fin_cases i <;> simp [Real.norm_eq_abs]
  · exact le_trans (by simp [Real.norm_eq_abs])
      (le_ciSup (Finite.bddAbove_range _) (0 : Fin 2))
  · exact le_trans (by simp [Real.norm_eq_abs])
      (le_ciSup (Finite.bddAbove_range _) (1 : Fin 2))

/-- Exact evaluation of `‖WithLp.toLp 1 ![a, b]‖` as `|a| + |b|`. -/
theorem norm_toLp_pair_one (a b : ℝ) : ‖WithLp.toLp 1 ![a, b]‖ = |a| + |b| := by
  rw [PiLp.norm_eq_of_L1]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

/-- Exact evaluation of `‖WithLp.toLp 2 ![a, b]‖` as `√(a ^ 2 + b ^ 2)`. -/
theorem norm_toLp_pair_two (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ = √(a ^ 2 + b ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Power-sum formula for `‖WithLp.toLp r ![a, b]‖` at finite positive exponents `r ≠ ⊤` with
`0 < r.toReal`. -/
theorem norm_toLp_pair_eq_rpow {r : ℝ≥0∞} (hr : 0 < r.toReal) (a b : ℝ) :
    ‖WithLp.toLp r ![a, b]‖ = (|a| ^ r.toReal + |b| ^ r.toReal) ^ (1 / r.toReal) := by
  rw [PiLp.norm_eq_sum hr]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

/-- Point separation for `‖WithLp.toLp r ![a, b]‖` when `1 ≤ r`. -/
theorem norm_toLp_pair_eq_zero_iff {r : ℝ≥0∞} [Fact (1 ≤ r)] {a b : ℝ} :
    ‖WithLp.toLp r ![a, b]‖ = 0 ↔ a = 0 ∧ b = 0 := by
  rw [norm_eq_zero, PiLp.ext_iff, Fin.forall_fin_two]
  simp

/-- Absolute homogeneity of `‖WithLp.toLp r ![a, b]‖` when `1 ≤ r`. -/
theorem norm_toLp_pair_smul {r : ℝ≥0∞} [Fact (1 ≤ r)] (c a b : ℝ) :
    ‖WithLp.toLp r ![c * a, c * b]‖ = |c| * ‖WithLp.toLp r ![a, b]‖ := by
  have hvec : (WithLp.toLp r ![c * a, c * b] : PiLp r (fun _ : Fin 2 ↦ ℝ)) =
      c • (WithLp.toLp r ![a, b] : PiLp r (fun _ : Fin 2 ↦ ℝ)) := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]
  rw [hvec, norm_smul, Real.norm_eq_abs]

/-- Positive homogeneity of `‖WithLp.toLp r ![a, b]‖` for nonnegative scalars when `1 ≤ r`. -/
theorem norm_toLp_pair_smul_of_nonneg {r : ℝ≥0∞} [Fact (1 ≤ r)] {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    ‖WithLp.toLp r ![c * a, c * b]‖ = c * ‖WithLp.toLp r ![a, b]‖ := by
  rw [norm_toLp_pair_smul, abs_of_nonneg hc]

/-- Triangle inequality (subadditivity) for `‖WithLp.toLp r ![a, b]‖` when `1 ≤ r`. -/
theorem norm_toLp_pair_add_le {r : ℝ≥0∞} [Fact (1 ≤ r)] (a₁ a₂ b₁ b₂ : ℝ) :
    ‖WithLp.toLp r ![a₁ + a₂, b₁ + b₂]‖ ≤
      ‖WithLp.toLp r ![a₁, b₁]‖ + ‖WithLp.toLp r ![a₂, b₂]‖ := by
  have hvec : (WithLp.toLp r ![a₁ + a₂, b₁ + b₂] : PiLp r (fun _ : Fin 2 ↦ ℝ)) =
      (WithLp.toLp r ![a₁, b₁] : PiLp r (fun _ : Fin 2 ↦ ℝ)) +
        (WithLp.toLp r ![a₂, b₂] : PiLp r (fun _ : Fin 2 ↦ ℝ)) := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply]
  rw [hvec]
  exact norm_add_le _ _

/-- Coordinatewise isotonicity of `‖WithLp.toLp r ![a, b]‖` on the nonnegative quadrant
`[0, ∞) × [0, ∞)` when `1 ≤ r`. -/
theorem norm_toLp_pair_mono {r : ℝ≥0∞} [Fact (1 ≤ r)] {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁)
    (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    ‖WithLp.toLp r ![a₁, b₁]‖ ≤ ‖WithLp.toLp r ![a₂, b₂]‖ := by
  rcases r.dichotomy with rfl | hr'
  · rw [norm_toLp_pair_top, norm_toLp_pair_top, abs_of_nonneg ha₁,
      abs_of_nonneg (ha₁.trans ha), abs_of_nonneg hb₁, abs_of_nonneg (hb₁.trans hb)]
    exact max_le_max ha hb
  · have hr0 : 0 < r.toReal := zero_lt_one.trans_le hr'
    rw [norm_toLp_pair_eq_rpow hr0, norm_toLp_pair_eq_rpow hr0, abs_of_nonneg ha₁,
      abs_of_nonneg (ha₁.trans ha), abs_of_nonneg hb₁, abs_of_nonneg (hb₁.trans hb)]
    gcongr

end PiLpPairNorm

/-! ### $\ell^r$-Hausdorff Distance -/

section LpHausdorff

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\ell^r$-Hausdorff distance between subsets `C, D : Set X`, defined canonically via
Mathlib's `PiLp r (fun _ : Fin 2 ↦ ℝ)` as the $\ell^r$-norm of the pair of directed Hausdorff
distances `(directedHausdorffDist C D, directedHausdorffDist D C)`. -/
@[expose]
noncomputable def lpHausdorffDist (r : ℝ≥0∞) (C D : Set X) : ℝ :=
  ‖WithLp.toLp r ![directedHausdorffDist C D, directedHausdorffDist D C]‖

/-- Unfolding lemma for `Metric.lpHausdorffDist`. -/
theorem lpHausdorffDist_def (r : ℝ≥0∞) (C D : Set X) :
    lpHausdorffDist r C D =
      ‖WithLp.toLp r ![directedHausdorffDist C D, directedHausdorffDist D C]‖ :=
  rfl

/-- Nonnegativity of `Metric.lpHausdorffDist` for every exponent `r : ℝ≥0∞`. -/
theorem lpHausdorffDist_nonneg (r : ℝ≥0∞) (C D : Set X) : 0 ≤ lpHausdorffDist r C D :=
  norm_toLp_pair_nonneg _ _

/-- Symmetry of `Metric.lpHausdorffDist` for every exponent `r : ℝ≥0∞`. -/
theorem lpHausdorffDist_comm (r : ℝ≥0∞) (C D : Set X) :
    lpHausdorffDist r C D = lpHausdorffDist r D C :=
  norm_toLp_pair_swap _ _

/-- Self-distance vanishes for `Metric.lpHausdorffDist` for every exponent `r : ℝ≥0∞`. -/
@[simp]
theorem lpHausdorffDist_self (r : ℝ≥0∞) (C : Set X) : lpHausdorffDist r C C = 0 := by
  simp [lpHausdorffDist_def, norm_toLp_pair_zero]

/-- Triangle inequality for `Metric.lpHausdorffDist` when `1 ≤ r`, `C` and `D` are compact, and
`E` is nonempty and compact. -/
theorem lpHausdorffDist_triangle {r : ℝ≥0∞} [Fact (1 ≤ r)] {C D E : Set X} (hC : IsCompact C)
    (hD : IsCompact D) (hE : IsCompact E) (hEne : E.Nonempty) :
    lpHausdorffDist r C D ≤ lpHausdorffDist r C E + lpHausdorffDist r E D :=
  calc
    lpHausdorffDist r C D
        = ‖WithLp.toLp r ![directedHausdorffDist C D, directedHausdorffDist D C]‖ := rfl
    _ ≤ ‖WithLp.toLp r ![directedHausdorffDist C E + directedHausdorffDist E D,
          directedHausdorffDist D E + directedHausdorffDist E C]‖ :=
        norm_toLp_pair_mono directedHausdorffDist_nonneg
          (directedHausdorffDist_triangle hC hE hEne) directedHausdorffDist_nonneg
          (directedHausdorffDist_triangle hD hE hEne)
    _ = ‖WithLp.toLp r ![directedHausdorffDist C E + directedHausdorffDist E D,
          directedHausdorffDist E C + directedHausdorffDist D E]‖ := by
        rw [add_comm (directedHausdorffDist D E) (directedHausdorffDist E C)]
    _ ≤ ‖WithLp.toLp r ![directedHausdorffDist C E, directedHausdorffDist E C]‖ +
          ‖WithLp.toLp r ![directedHausdorffDist E D, directedHausdorffDist D E]‖ :=
        norm_toLp_pair_add_le _ _ _ _
    _ = lpHausdorffDist r C E + lpHausdorffDist r E D := rfl

/-- For `r = ⊤` and nonempty compact sets `C` and `D`, `Metric.lpHausdorffDist ⊤ C D` coincides
with Mathlib's `Metric.hausdorffDist C D`. -/
theorem lpHausdorffDist_top_eq_hausdorffDist {C D : Set X} (hC : IsCompact C)
    (hCne : C.Nonempty) (hD : IsCompact D) (hDne : D.Nonempty) :
    lpHausdorffDist ⊤ C D = hausdorffDist C D := by
  rw [lpHausdorffDist_def, norm_toLp_pair_top, abs_of_nonneg directedHausdorffDist_nonneg,
    abs_of_nonneg directedHausdorffDist_nonneg,
    max_directedHausdorffDist_eq_hausdorffDist hC hCne hD hDne]

/-- For `r = 1`, `Metric.lpHausdorffDist 1 C D` equals the Pompeiu--Eggleston sum
`directedHausdorffDist C D + directedHausdorffDist D C`. -/
theorem lpHausdorffDist_one_eq_add (C D : Set X) :
    lpHausdorffDist 1 C D = directedHausdorffDist C D + directedHausdorffDist D C := by
  rw [lpHausdorffDist_def, norm_toLp_pair_one, abs_of_nonneg directedHausdorffDist_nonneg,
    abs_of_nonneg directedHausdorffDist_nonneg]

/-- For `r = 2`, `Metric.lpHausdorffDist 2 C D` equals the Euclidean root-sum-of-squares of the
two directed Hausdorff distances. -/
theorem lpHausdorffDist_two_eq_sqrt (C D : Set X) :
    lpHausdorffDist 2 C D = √(directedHausdorffDist C D ^ 2 + directedHausdorffDist D C ^ 2) := by
  rw [lpHausdorffDist_def, norm_toLp_pair_two]

/-- Lower comparison with the standard Pompeiu--Hausdorff distance: for `1 ≤ r` and nonempty
compact sets `C` and `D`, `hausdorffDist C D ≤ lpHausdorffDist r C D`. -/
theorem hausdorffDist_le_lpHausdorffDist {r : ℝ≥0∞} [Fact (1 ≤ r)] {C D : Set X}
    (hC : IsCompact C) (hCne : C.Nonempty) (hD : IsCompact D) (hDne : D.Nonempty) :
    hausdorffDist C D ≤ lpHausdorffDist r C D := by
  rw [← max_directedHausdorffDist_eq_hausdorffDist hC hCne hD hDne]
  refine max_le ?_ ?_
  · have h0 := PiLp.norm_apply_le (WithLp.toLp r
      ![directedHausdorffDist C D, directedHausdorffDist D C]) 0
    simpa [lpHausdorffDist_def, Real.norm_eq_abs,
      abs_of_nonneg directedHausdorffDist_nonneg] using h0
  · have h1 := PiLp.norm_apply_le (WithLp.toLp r
      ![directedHausdorffDist C D, directedHausdorffDist D C]) 1
    simpa [lpHausdorffDist_def, Real.norm_eq_abs,
      abs_of_nonneg directedHausdorffDist_nonneg] using h1

/-- Upper comparison with the standard Pompeiu--Hausdorff distance: for `1 ≤ r` and nonempty
compact sets `C` and `D`,
`lpHausdorffDist r C D ≤ ‖WithLp.toLp r ![(1 : ℝ), 1]‖ * hausdorffDist C D`. -/
theorem lpHausdorffDist_le_norm_pair_one_mul_hausdorffDist {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {C D : Set X} (hC : IsCompact C) (hCne : C.Nonempty) (hD : IsCompact D) (hDne : D.Nonempty) :
    lpHausdorffDist r C D ≤ ‖WithLp.toLp r ![(1 : ℝ), 1]‖ * hausdorffDist C D := by
  rw [← max_directedHausdorffDist_eq_hausdorffDist hC hCne hD hDne]
  set m := max (directedHausdorffDist C D) (directedHausdorffDist D C)
  have hm : 0 ≤ m := le_max_of_le_left directedHausdorffDist_nonneg
  have hdiag : ‖WithLp.toLp r ![m, m]‖ = ‖WithLp.toLp r ![(1 : ℝ), 1]‖ * m := by
    simpa [mul_one, mul_comm] using norm_toLp_pair_smul_of_nonneg (r := r) hm (1 : ℝ) 1
  rw [← hdiag]
  exact norm_toLp_pair_mono directedHausdorffDist_nonneg (le_max_left _ _)
    directedHausdorffDist_nonneg (le_max_right _ _)

end LpHausdorff

section LpHausdorffMetric

variable {X : Type*} [MetricSpace X]

/-- Point separation for `Metric.lpHausdorffDist` on nonempty compact subsets of a metric space
for every exponent `1 ≤ r`. -/
theorem lpHausdorffDist_eq_zero_iff {r : ℝ≥0∞} [Fact (1 ≤ r)] {C D : Set X} (hC : IsCompact C)
    (hCne : C.Nonempty) (hD : IsCompact D) (hDne : D.Nonempty) :
    lpHausdorffDist r C D = 0 ↔ C = D := by
  rw [lpHausdorffDist_def, norm_toLp_pair_eq_zero_iff]
  exact ⟨fun ⟨hCD, hDC⟩ ↦ eq_of_directedHausdorffDist_eq_zero hC hCne hD hDne hCD hDC,
    fun h ↦ by subst h; simp⟩

end LpHausdorffMetric

section LpHausdorffIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Invariance of `Metric.lpHausdorffDist` under isometries. -/
theorem lpHausdorffDist_image_isometry {f : X → Y} (hf : Isometry f) (r : ℝ≥0∞)
    (C D : Set X) : lpHausdorffDist r (f '' C) (f '' D) = lpHausdorffDist r C D := by
  simp only [lpHausdorffDist_def, directedHausdorffDist_image_isometry hf]

end LpHausdorffIsometry

/-! ### Concrete `[Nontrivial]` Witnesses on `ℝ` -/

section Witnesses

private theorem infDist_Icc_of_le {a b x : ℝ} (hab : a ≤ b) (hbx : b ≤ x) :
    infDist x (Set.Icc a b) = x - b := by
  refine le_antisymm ?_ ?_
  · exact (infDist_le_dist_of_mem (s := Set.Icc a b) (y := b) ⟨hab, le_rfl⟩).trans_eq
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbx)])
  · refine (le_infDist (s := Set.Icc a b) ⟨b, hab, le_rfl⟩).mpr fun y hy ↦ ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hbx))]
    linarith [hy.2]

/-- Directed Hausdorff distance from `[0, 1]` to `[0, 2]` in `ℝ` vanishes because
`[0, 1] ⊆ [0, 2]`. -/
theorem directedHausdorffDist_Icc_zero_one_zero_two :
    directedHausdorffDist (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) = 0 := by
  rw [directedHausdorffDist_eq_zero_iff_subset isCompact_Icc isClosed_Icc
    ⟨0, by norm_num, by norm_num⟩]
  exact Set.Icc_subset_Icc le_rfl (by norm_num)

/-- Directed Hausdorff distance from `[0, 2]` to `[0, 1]` in `ℝ` equals `1`. -/
theorem directedHausdorffDist_Icc_zero_two_zero_one :
    directedHausdorffDist (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [directedHausdorffDist_le_iff isCompact_Icc ⟨0, by norm_num, by norm_num⟩]
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (infDist_zero_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hx.1, hx1⟩).le.trans zero_le_one
    · rw [infDist_Icc_of_le (by norm_num) hx1.le]
      linarith [hx.2]
  · have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hge : (1 : ℝ) ≤ infDist (2 : ℝ) (Set.Icc (0 : ℝ) 1) := by
      rw [infDist_Icc_of_le (by norm_num) (by norm_num)]
      norm_num
    exact hge.trans (infDist_le_directedHausdorffDist isCompact_Icc h2)

/-- Asymmetry witness on `ℝ`:
`directedHausdorffDist [0, 1] [0, 2] ≠ directedHausdorffDist [0, 2] [0, 1]`. -/
theorem directedHausdorffDist_Icc_zero_one_zero_two_ne :
    directedHausdorffDist (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) ≠
      directedHausdorffDist (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 1) := by
  rw [directedHausdorffDist_Icc_zero_one_zero_two, directedHausdorffDist_Icc_zero_two_zero_one]
  norm_num

/-- Exact evaluation of `Metric.lpHausdorffDist ⊤ [0, 1] [0, 2]` on `ℝ`. -/
theorem lpHausdorffDist_top_Icc_zero_one_zero_two :
    lpHausdorffDist ⊤ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) = 1 := by
  rw [lpHausdorffDist_def, directedHausdorffDist_Icc_zero_one_zero_two,
    directedHausdorffDist_Icc_zero_two_zero_one, norm_toLp_pair_top]
  norm_num

/-- Exact evaluation of `Metric.lpHausdorffDist 1 [0, 1] [0, 2]` on `ℝ`. -/
theorem lpHausdorffDist_one_Icc_zero_one_zero_two :
    lpHausdorffDist 1 (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) = 1 := by
  rw [lpHausdorffDist_one_eq_add, directedHausdorffDist_Icc_zero_one_zero_two,
    directedHausdorffDist_Icc_zero_two_zero_one]
  norm_num

/-- Self-distance evaluation `Metric.lpHausdorffDist ⊤ [0, 1] [0, 1] = 0` on `ℝ`. -/
theorem lpHausdorffDist_top_Icc_zero_one_self :
    lpHausdorffDist ⊤ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) = 0 :=
  lpHausdorffDist_self ⊤ _

/- Separation witness across exponents `r = 1`, `r = 2`, and `r = ⊤` on `ℝ`: for `C = [0, 1]` and
`D' = [1, 3]`, both directed Hausdorff distances are strictly positive (`1` and `2`), yielding
`lpHausdorffDist 1 C D' = 3`, `lpHausdorffDist 2 C D' = √5`, and `lpHausdorffDist ⊤ C D' = 2`, so in
particular `lpHausdorffDist 1 C D' ≠ lpHausdorffDist ⊤ C D'`. -/
example :
    directedHausdorffDist (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 3) = 1 ∧
      directedHausdorffDist (Set.Icc (1 : ℝ) 3) (Set.Icc (0 : ℝ) 1) = 2 ∧
      lpHausdorffDist 1 (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 3) = 3 ∧
      lpHausdorffDist 2 (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 3) = √5 ∧
      lpHausdorffDist ⊤ (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 3) = 2 ∧
      lpHausdorffDist 1 (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 3) ≠
        lpHausdorffDist ⊤ (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 3) := by
  have hCE : directedHausdorffDist (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 3) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [directedHausdorffDist_le_iff isCompact_Icc ⟨0, by norm_num, by norm_num⟩]
      intro x hx
      refine (infDist_le_dist_of_mem (s := Set.Icc (1 : ℝ) 3) (y := (1 : ℝ))
        ⟨le_rfl, by norm_num⟩).trans ?_
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
      linarith [hx.1]
    · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      have hge : (1 : ℝ) ≤ infDist (0 : ℝ) (Set.Icc (1 : ℝ) 3) := by
        refine (le_infDist (s := Set.Icc (1 : ℝ) 3) ⟨1, le_rfl, by norm_num⟩).mpr fun y hy ↦ ?_
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]
        linarith [hy.1]
      exact hge.trans (infDist_le_directedHausdorffDist isCompact_Icc h0)
  have hEC : directedHausdorffDist (Set.Icc (1 : ℝ) 3) (Set.Icc (0 : ℝ) 1) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [directedHausdorffDist_le_iff isCompact_Icc ⟨1, le_rfl, by norm_num⟩]
      intro x hx
      rw [infDist_Icc_of_le (by norm_num) hx.1]
      linarith [hx.2]
    · have h3 : (3 : ℝ) ∈ Set.Icc (1 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
      have hge : (2 : ℝ) ≤ infDist (3 : ℝ) (Set.Icc (0 : ℝ) 1) := by
        rw [infDist_Icc_of_le (by norm_num) (by norm_num)]
        norm_num
      exact hge.trans (infDist_le_directedHausdorffDist isCompact_Icc h3)
  refine ⟨hCE, hEC, ?_, ?_, ?_, ?_⟩
  · rw [lpHausdorffDist_one_eq_add, hCE, hEC]
    norm_num
  · rw [lpHausdorffDist_two_eq_sqrt, hCE, hEC]
    norm_num
  · rw [lpHausdorffDist_def, hCE, hEC, norm_toLp_pair_top]
    norm_num
  · rw [lpHausdorffDist_one_eq_add, lpHausdorffDist_def, hCE, hEC, norm_toLp_pair_top]
    norm_num

/- Empty-target boundary obstruction on `ℝ`: under the totalized `infDist · ∅ = 0` convention,
`directedHausdorffDist [0, 1] ∅ = 0` even though `[0, 1]` is not contained in `∅`, showing why
`D.Nonempty` is necessary in `Metric.directedHausdorffDist_eq_zero_iff_subset`. -/
example :
    directedHausdorffDist (Set.Icc (0 : ℝ) 1) (∅ : Set ℝ) = 0 ∧
      ¬ Set.Icc (0 : ℝ) 1 ⊆ (∅ : Set ℝ) := by
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ directedHausdorffDist_nonneg
    rw [directedHausdorffDist_le_iff isCompact_Icc ⟨0, by norm_num, by norm_num⟩]
    simp
  · intro h
    exact h ⟨le_rfl, zero_le_one⟩

end Witnesses

end Metric

end
