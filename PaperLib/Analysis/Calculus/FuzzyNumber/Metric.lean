module

public import PaperLib.Analysis.Calculus.FuzzyNumber.Arithmetic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Supremum Hausdorff Metric on Fuzzy Numbers

This module equips `PaperLib.FuzzyNumber` with the supremum Hausdorff metric
`dist X Y = sSup (X.levelDist Y '' Set.Icc 0 1)` and proves its core metric, homogeneity,
Lipschitz, and specialization properties under standard Lean axioms:

1. **Hausdorff distance of compact real intervals** (`PaperLib.Metric.hausdorffDist_Icc_Icc`):
   exact endpoint-difference formula `max |a₁ - a₂| |b₁ - b₂|` for nonempty closed bounded
   intervals `Set.Icc a₁ b₁` and `Set.Icc a₂ b₂`.
2. **Levelwise distance and metric space structure** (`PaperLib.FuzzyNumber.levelDist`,
   `PaperLib.FuzzyNumber.instDist`, `PaperLib.FuzzyNumber.instMetricSpace`): uniform boundedness
   via `0`-level endpoints, identification with
   `Metric.hausdorffDist (X.levelSet α) (Y.levelSet α)`, and the
   `MetricSpace PaperLib.FuzzyNumber` instance.
3. **Homogeneity and Lipschitz bounds** (`PaperLib.FuzzyNumber.dist_smul`,
   `PaperLib.FuzzyNumber.dist_neg_neg`, `PaperLib.FuzzyNumber.dist_add_add_le`,
   `PaperLib.FuzzyNumber.dist_sub_sub_le`): positive-homogeneous scaling
   `dist (c • X) (c • Y) = |c| * dist X Y` across all `c : ℝ` and `1`-Lipschitz stability of
   Minkowski addition and fuzzy subtraction.
4. **Specializations and witnesses** (`PaperLib.FuzzyNumber.dist_crisp`,
   `PaperLib.FuzzyNumber.dist_triangular`, `PaperLib.FuzzyNumber.triangular_sub_self_ne_zero`,
   `PaperLib.FuzzyNumber.exists_dist_ge`): isometric embedding of `(ℝ, |·|)` via
   `PaperLib.FuzzyNumber.crisp`, closed-form metric on `PaperLib.FuzzyNumber.triangular`,
   non-cancellation of fuzzy self-subtraction, and unboundedness of `PaperLib.FuzzyNumber`.

## Main definitions

- `PaperLib.FuzzyNumber.levelDist`, `PaperLib.FuzzyNumber.instDist`: levelwise endpoint distance
  and supremum Hausdorff distance on `PaperLib.FuzzyNumber`.

## Main results

- `PaperLib.Metric.hausdorffDist_Icc_Icc`.
- `PaperLib.FuzzyNumber.levelDist_eq_hausdorffDist`,
  `PaperLib.FuzzyNumber.levelDist_le_zero_max`, `PaperLib.FuzzyNumber.bddAbove_levelDist_image`,
  `PaperLib.FuzzyNumber.dist_eq_sSup_hausdorffDist`, `PaperLib.FuzzyNumber.dist_le_iff`,
  `PaperLib.FuzzyNumber.instMetricSpace`.
- `PaperLib.FuzzyNumber.dist_smul`, `PaperLib.FuzzyNumber.dist_neg_neg`,
  `PaperLib.FuzzyNumber.dist_add_add_le`, `PaperLib.FuzzyNumber.dist_sub_sub_le`,
  `PaperLib.FuzzyNumber.dist_crisp`, `PaperLib.FuzzyNumber.dist_triangular`,
  `PaperLib.FuzzyNumber.triangular_sub_self_ne_zero`, `PaperLib.FuzzyNumber.exists_dist_ge`,
  `PaperLib.FuzzyNumber.continuous_crisp`, `PaperLib.FuzzyNumber.continuous_lower`,
  `PaperLib.FuzzyNumber.continuous_upper`, `PaperLib.FuzzyNumber.dist_sum_le_sum_dist`,
  `PaperLib.FuzzyNumber.dist_smul_left_of_nonneg`, `PaperLib.FuzzyNumber.dist_smul_le_of_nonneg`.

## References

- M. L. Puri and D. A. Ralescu, *Differentials of fuzzy functions*, J. Math. Anal. Appl. 91 (1983),
  552–558, doi:10.1016/0022-247X(83)90169-5.
- P. Diamond and P. Kloeden, *Metric Spaces of Fuzzy Sets: Theory and Applications*, World
  Scientific, 1994, doi:10.1142/2326.
* Hıfsı Altınok, Damla Yağdıran, *Lacunary statistical convergence of order beta in difference
  sequences of fuzzy numbers*, arXiv:1509.04529 (2015) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Metric

open _root_.Metric

/-- The Hausdorff distance in `ℝ` between two nonempty compact real intervals `Set.Icc a₁ b₁` and
`Set.Icc a₂ b₂` equals `max |a₁ - a₂| |b₁ - b₂|`. -/
theorem hausdorffDist_Icc_Icc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) = max |a₁ - a₂| |b₁ - b₂| := by
  have hne₁ : (Set.Icc a₁ b₁).Nonempty := Set.nonempty_Icc.mpr h₁
  have hne₂ : (Set.Icc a₂ b₂).Nonempty := Set.nonempty_Icc.mpr h₂
  have hfin : hausdorffEDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hne₁ hne₂
      (isBounded_Icc a₁ b₁) (isBounded_Icc a₂ b₂)
  have hr0 : 0 ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_of_le_left (abs_nonneg _)
  have hclamp : ∀ {c₁ d₁ c₂ d₂ x : ℝ}, c₁ ≤ x → x ≤ d₁ → c₂ ≤ d₂ →
      ∃ y ∈ Set.Icc c₂ d₂, dist x y ≤ max |c₁ - c₂| |d₁ - d₂| := by
    intro c₁ d₁ c₂ d₂ x hcx hxd hcd
    refine ⟨min d₂ (max c₂ x), ⟨le_min hcd (le_max_left _ _), min_le_left _ _⟩, ?_⟩
    rw [Real.dist_eq]
    rcases lt_or_ge x c₂ with hxc | hcx2
    · rw [max_eq_left hxc.le, min_eq_right hcd, abs_of_nonpos (sub_nonpos.mpr hxc.le), neg_sub]
      exact (by linarith : c₂ - x ≤ c₂ - c₁).trans
        ((le_abs_self (c₂ - c₁)).trans (by rw [abs_sub_comm]; exact le_max_left _ _))
    · rcases le_or_gt x d₂ with hxd2 | hdx2
      · rw [max_eq_right hcx2, min_eq_right hxd2, sub_self, abs_zero]
        exact le_max_of_le_left (abs_nonneg _)
      · rw [max_eq_right (hcd.trans hdx2.le), min_eq_left hdx2.le,
          abs_of_nonneg (sub_nonneg.mpr hdx2.le)]
        exact (by linarith : x - d₂ ≤ d₁ - d₂).trans ((le_abs_self _).trans (le_max_right _ _))
  refine le_antisymm (hausdorffDist_le_of_mem_dist hr0 ?_ ?_) ?_
  · intro x hx
    exact hclamp hx.1 hx.2 h₂
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hclamp hy.1 hy.2 h₁
    rw [max_comm |a₂ - a₁| |b₂ - b₁|, abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁, max_comm] at hxy
    exact ⟨x, hx, by simpa only [dist_comm] using hxy⟩
  · have ha₁ : a₂ - a₁ ≤ hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
      refine (le_infDist hne₂ |>.mpr fun y hy ↦ ?_).trans
        (infDist_le_hausdorffDist_of_mem ⟨le_rfl, h₁⟩ hfin)
      rw [Real.dist_eq]
      exact (by linarith [hy.1] : a₂ - a₁ ≤ y - a₁).trans
        (abs_sub_comm a₁ y ▸ le_abs_self (y - a₁))
    have ha₂ : a₁ - a₂ ≤ hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
      rw [hausdorffDist_comm]
      refine (le_infDist hne₁ |>.mpr fun x hx ↦ ?_).trans
        (infDist_le_hausdorffDist_of_mem ⟨le_rfl, h₂⟩ (by rwa [hausdorffEDist_comm]))
      rw [Real.dist_eq]
      exact (by linarith [hx.1] : a₁ - a₂ ≤ x - a₂).trans
        (abs_sub_comm a₂ x ▸ le_abs_self (x - a₂))
    have hb₁ : b₁ - b₂ ≤ hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
      refine (le_infDist hne₂ |>.mpr fun y hy ↦ ?_).trans
        (infDist_le_hausdorffDist_of_mem ⟨h₁, le_rfl⟩ hfin)
      rw [Real.dist_eq]
      exact (by linarith [hy.2] : b₁ - b₂ ≤ b₁ - y).trans (le_abs_self _)
    have hb₂ : b₂ - b₁ ≤ hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
      rw [hausdorffDist_comm]
      refine (le_infDist hne₁ |>.mpr fun x hx ↦ ?_).trans
        (infDist_le_hausdorffDist_of_mem ⟨h₂, le_rfl⟩ (by rwa [hausdorffEDist_comm]))
      rw [Real.dist_eq]
      exact (by linarith [hx.2] : b₂ - b₁ ≤ b₂ - x).trans (le_abs_self _)
    exact max_le (abs_le.mpr ⟨by linarith, ha₂⟩) (abs_le.mpr ⟨by linarith, hb₁⟩)

end PaperLib.Metric

namespace PaperLib

namespace FuzzyNumber

/-- The levelwise endpoint distance `max |X.lower α - Y.lower α| |X.upper α - Y.upper α|`
between two fuzzy numbers at level `α : ℝ`. -/
noncomputable def levelDist (X Y : FuzzyNumber) (α : ℝ) : ℝ :=
  max |X.lower α - Y.lower α| |X.upper α - Y.upper α|

/-- Definitional unfolding of `FuzzyNumber.levelDist`. -/
lemma levelDist_def (X Y : FuzzyNumber) (α : ℝ) :
    X.levelDist Y α = max |X.lower α - Y.lower α| |X.upper α - Y.upper α| := by rw [levelDist]

/-- `FuzzyNumber.levelDist` is always nonnegative. -/
lemma levelDist_nonneg (X Y : FuzzyNumber) (α : ℝ) : 0 ≤ X.levelDist Y α :=
  le_max_of_le_left (abs_nonneg _)

/-- For `α ≤ 1`, `X.levelDist Y α` equals the Hausdorff distance between `X.levelSet α` and
`Y.levelSet α`. -/
theorem levelDist_eq_hausdorffDist (X Y : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) :
    X.levelDist Y α = _root_.Metric.hausdorffDist (X.levelSet α) (Y.levelSet α) := by
  rw [X.levelSet_eq_Icc hα, Y.levelSet_eq_Icc hα,
    PaperLib.Metric.hausdorffDist_Icc_Icc (X.lower_le_upper hα) (Y.lower_le_upper hα),
    levelDist_def]

/-- Explicit `α = 0` four-corner upper bound on `X.levelDist Y α` for `α ∈ Set.Icc 0 1`. -/
theorem levelDist_le_zero_max (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    X.levelDist Y α ≤
      max (max |X.lower 0 - Y.lower 0| |X.lower 0 - Y.upper 0|)
        (max |X.upper 0 - Y.lower 0| |X.upper 0 - Y.upper 0|) := by
  have hx1 := X.lower_zero_le_lower hα.2
  have hx2 := X.upper_le_upper_zero hα.2
  have hy1 := Y.lower_zero_le_lower hα.2
  have hy2 := Y.upper_le_upper_zero hα.2
  have hxy := X.lower_le_upper hα.2
  have hyy := Y.lower_le_upper hα.2
  let M :=
    max (max |X.lower 0 - Y.lower 0| |X.lower 0 - Y.upper 0|)
      (max |X.upper 0 - Y.lower 0| |X.upper 0 - Y.upper 0|)
  have hbound : ∀ {a b : ℝ}, X.lower 0 ≤ a → a ≤ X.upper 0 → Y.lower 0 ≤ b → b ≤ Y.upper 0 →
      |a - b| ≤ M := by
    intro a b ha1 ha2 hb1 hb2
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : Y.upper 0 - X.lower 0 ≤ |X.lower 0 - Y.upper 0| :=
        abs_sub_comm (X.lower 0) (Y.upper 0) ▸ le_abs_self (Y.upper 0 - X.lower 0)
      have h2 : |X.lower 0 - Y.upper 0| ≤ M :=
        (le_max_right _ _).trans (le_max_left _ _)
      linarith
    · have h1 : X.upper 0 - Y.lower 0 ≤ |X.upper 0 - Y.lower 0| := le_abs_self _
      have h2 : |X.upper 0 - Y.lower 0| ≤ M :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
  rw [levelDist_def]
  exact max_le
    (hbound hx1 (hxy.trans hx2) hy1 (hyy.trans hy2))
    (hbound (hx1.trans hxy) hx2 (hy1.trans hyy) hy2)

/-- The image of `Set.Icc 0 1` under `X.levelDist Y` is bounded above in `ℝ`. -/
theorem bddAbove_levelDist_image (X Y : FuzzyNumber) :
    BddAbove (X.levelDist Y '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨max (max |X.lower 0 - Y.lower 0| |X.lower 0 - Y.upper 0|)
    (max |X.upper 0 - Y.lower 0| |X.upper 0 - Y.upper 0|), ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  exact X.levelDist_le_zero_max Y hα

/-- The supremum Hausdorff distance `dist X Y = sSup (X.levelDist Y '' Set.Icc 0 1)` on
`FuzzyNumber`. -/
noncomputable instance instDist : Dist FuzzyNumber where
  dist X Y := sSup (X.levelDist Y '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `dist` on `FuzzyNumber`. -/
lemma dist_def (X Y : FuzzyNumber) :
    dist X Y = sSup (X.levelDist Y '' Set.Icc (0 : ℝ) 1) := rfl

/-- The distance `dist X Y` equals the supremum of `Metric.hausdorffDist (X.levelSet α)
(Y.levelSet α)` over `α ∈ Set.Icc 0 1`. -/
theorem dist_eq_sSup_hausdorffDist (X Y : FuzzyNumber) :
    dist X Y =
      sSup ((fun α ↦ _root_.Metric.hausdorffDist (X.levelSet α) (Y.levelSet α)) ''
        Set.Icc (0 : ℝ) 1) := by
  rw [dist_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  exact ⟨fun ⟨α, hα, h⟩ ↦ ⟨α, hα, (X.levelDist_eq_hausdorffDist Y hα.2).symm.trans h⟩,
    fun ⟨α, hα, h⟩ ↦ ⟨α, hα, (X.levelDist_eq_hausdorffDist Y hα.2).trans h⟩⟩

/-- For every `α ∈ Set.Icc 0 1`, `X.levelDist Y α ≤ dist X Y`. -/
lemma levelDist_le_dist (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    X.levelDist Y α ≤ dist X Y :=
  le_csSup (X.bddAbove_levelDist_image Y) ⟨α, hα, rfl⟩

/-- `dist X Y ≤ r` if and only if `X.levelDist Y α ≤ r` for all `α ∈ Set.Icc 0 1`. -/
theorem dist_le_iff {X Y : FuzzyNumber} {r : ℝ} :
    dist X Y ≤ r ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, X.levelDist Y α ≤ r :=
  ⟨fun h α hα ↦ (X.levelDist_le_dist Y hα).trans h,
    fun h ↦ csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
      (by rintro _ ⟨α, hα, rfl⟩; exact h α hα)⟩

/-- Metric space structure on `FuzzyNumber` induced by the supremum Hausdorff distance. -/
noncomputable instance instMetricSpace : MetricSpace FuzzyNumber where
  dist := dist
  dist_self X := le_antisymm
    (dist_le_iff.mpr fun α _ ↦ by simp [levelDist_def])
    ((X.levelDist_nonneg X 0).trans (X.levelDist_le_dist X ⟨le_rfl, zero_le_one⟩))
  dist_comm X Y := by
    simp only [dist_def]
    congr 1
    ext r
    simp only [Set.mem_image, levelDist_def, abs_sub_comm]
  dist_triangle X Y Z := by
    refine dist_le_iff.mpr fun α hα ↦ max_le ?_ ?_
    · exact (abs_sub_le (X.lower α) (Y.lower α) (Z.lower α)).trans
        (add_le_add ((le_max_left _ _).trans (X.levelDist_le_dist Y hα))
          ((le_max_left _ _).trans (Y.levelDist_le_dist Z hα)))
    · exact (abs_sub_le (X.upper α) (Y.upper α) (Z.upper α)).trans
        (add_le_add ((le_max_right _ _).trans (X.levelDist_le_dist Y hα))
          ((le_max_right _ _).trans (Y.levelDist_le_dist Z hα)))
  eq_of_dist_eq_zero {X Y} h := ext_bounds fun α hα ↦ by
    have hle : X.levelDist Y α ≤ 0 := h ▸ X.levelDist_le_dist Y hα
    rw [levelDist_def, max_le_iff] at hle
    exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hle.1), sub_eq_zero.mp (abs_nonpos_iff.mp hle.2)⟩

private lemma levelDist_smul (c : ℝ) (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (c • X).levelDist (c • Y) α = |c| * X.levelDist Y α := by
  rw [levelDist_def, levelDist_def, mul_max_of_nonneg _ _ (abs_nonneg c)]
  rcases le_total 0 c with hc | hc
  · rw [lower_smul_of_nonneg hc X hα, lower_smul_of_nonneg hc Y hα,
      upper_smul_of_nonneg hc X hα, upper_smul_of_nonneg hc Y hα,
      ← mul_sub, ← mul_sub, abs_mul, abs_mul]
  · rw [lower_smul_of_nonpos hc X hα, lower_smul_of_nonpos hc Y hα,
      upper_smul_of_nonpos hc X hα, upper_smul_of_nonpos hc Y hα,
      ← mul_sub, ← mul_sub, abs_mul, abs_mul, max_comm]

/-- Positive-homogeneous scaling law: `dist (c • X) (c • Y) = |c| * dist X Y` for all `c : ℝ`. -/
theorem dist_smul (c : ℝ) (X Y : FuzzyNumber) : dist (c • X) (c • Y) = |c| * dist X Y := by
  refine le_antisymm ?_ ?_
  · refine dist_le_iff.mpr fun α hα ↦ ?_
    rw [levelDist_smul c X Y hα]
    exact mul_le_mul_of_nonneg_left (X.levelDist_le_dist Y hα) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      rw [abs_zero, zero_mul]
      exact dist_nonneg
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, dist_le_iff]
      intro α hα
      rw [le_div_iff₀' hpos, ← levelDist_smul c X Y hα]
      exact (c • X).levelDist_le_dist (c • Y) hα

/-- Negation is an isometry on `FuzzyNumber`: `dist (-X) (-Y) = dist X Y`. -/
theorem dist_neg_neg (X Y : FuzzyNumber) : dist (-X) (-Y) = dist X Y := by
  rw [neg_eq_neg_one_smul, neg_eq_neg_one_smul, dist_smul, abs_neg, abs_one, one_mul]

/-- Minkowski addition is `1`-Lipschitz in each argument:
`dist (X₁ + Y₁) (X₂ + Y₂) ≤ dist X₁ X₂ + dist Y₁ Y₂`. -/
theorem dist_add_add_le (X₁ Y₁ X₂ Y₂ : FuzzyNumber) :
    dist (X₁ + Y₁) (X₂ + Y₂) ≤ dist X₁ X₂ + dist Y₁ Y₂ := by
  refine dist_le_iff.mpr fun α hα ↦ max_le ?_ ?_
  · rw [lower_add X₁ Y₁ hα, lower_add X₂ Y₂ hα, _root_.add_sub_add_comm]
    exact (abs_add_le _ _).trans
      (add_le_add ((le_max_left _ _).trans (X₁.levelDist_le_dist X₂ hα))
        ((le_max_left _ _).trans (Y₁.levelDist_le_dist Y₂ hα)))
  · rw [upper_add X₁ Y₁ hα, upper_add X₂ Y₂ hα, _root_.add_sub_add_comm]
    exact (abs_add_le _ _).trans
      (add_le_add ((le_max_right _ _).trans (X₁.levelDist_le_dist X₂ hα))
        ((le_max_right _ _).trans (Y₁.levelDist_le_dist Y₂ hα)))

/-- Fuzzy subtraction is `1`-Lipschitz in each argument:
`dist (X₁ - Y₁) (X₂ - Y₂) ≤ dist X₁ X₂ + dist Y₁ Y₂`. -/
theorem dist_sub_sub_le (X₁ Y₁ X₂ Y₂ : FuzzyNumber) :
    dist (X₁ - Y₁) (X₂ - Y₂) ≤ dist X₁ X₂ + dist Y₁ Y₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (dist_add_add_le X₁ (-Y₁) X₂ (-Y₂)).trans_eq (by rw [dist_neg_neg])

/-- The crisp embedding `FuzzyNumber.crisp` is an isometric embedding of `(ℝ, |·|)`:
`dist (crisp r) (crisp s) = |r - s|`. -/
@[simp]
theorem dist_crisp (r s : ℝ) : dist (crisp r) (crisp s) = |r - s| := by
  refine le_antisymm ?_ ?_
  · refine dist_le_iff.mpr fun α hα ↦ ?_
    simp [levelDist_def, hα]
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hle := (crisp r).levelDist_le_dist (crisp s) h0
    simpa [levelDist_def, h0] using hle

/-- Closed-form supremum Hausdorff distance between two triangular fuzzy numbers:
`dist (triangular a₁ b₁ c₁ h₁ h₂) (triangular a₂ b₂ c₂ h₃ h₄)` equals
`max (max |a₁ - a₂| |b₁ - b₂|) |c₁ - c₂|`. -/
theorem dist_triangular (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : b₁ ≤ c₁)
    (h₃ : a₂ ≤ b₂) (h₄ : b₂ ≤ c₂) :
    dist (triangular a₁ b₁ c₁ h₁ h₂) (triangular a₂ b₂ c₂ h₃ h₄) =
      max (max |a₁ - a₂| |b₁ - b₂|) |c₁ - c₂| := by
  let T₁ := triangular a₁ b₁ c₁ h₁ h₂
  let T₂ := triangular a₂ b₂ c₂ h₃ h₄
  let M := max (max |a₁ - a₂| |b₁ - b₂|) |c₁ - c₂|
  refine le_antisymm ?_ ?_
  · refine dist_le_iff.mpr fun α hα ↦ max_le ?_ ?_
    · have hdiff : T₁.lower α - T₂.lower α = (1 - α) * (a₁ - a₂) + α * (b₁ - b₂) := by
        simp only [T₁, T₂, lower_triangular, hα]
        ring
      rw [hdiff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα.2), abs_of_nonneg hα.1]
      have ha : |a₁ - a₂| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hb : |b₁ - b₂| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      nlinarith [hα.1, sub_nonneg.mpr hα.2]
    · have hdiff : T₁.upper α - T₂.upper α = (1 - α) * (c₁ - c₂) + α * (b₁ - b₂) := by
        simp only [T₁, T₂, upper_triangular, hα]
        ring
      rw [hdiff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα.2), abs_of_nonneg hα.1]
      have hb : |b₁ - b₂| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hc : |c₁ - c₂| ≤ M := le_max_right _ _
      nlinarith [hα.1, sub_nonneg.mpr hα.2]
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hdist0 : T₁.levelDist T₂ 0 ≤ dist T₁ T₂ := T₁.levelDist_le_dist T₂ h0
    have hdist1 : T₁.levelDist T₂ 1 ≤ dist T₁ T₂ := T₁.levelDist_le_dist T₂ h1
    simp only [T₁, T₂, levelDist_def, lower_triangular, upper_triangular, h0, h1, zero_mul,
      add_zero, sub_zero, one_mul, add_sub_cancel, sub_sub_cancel, max_self,
      max_le_iff] at hdist0 hdist1
    exact max_le (max_le hdist0.1 hdist1) hdist0.2

/-- Non-cancellation witness: `triangular 0 1 2 - triangular 0 1 2 ≠ 0`. -/
theorem triangular_sub_self_ne_zero :
    triangular 0 1 2 (by norm_num) (by norm_num) -
      triangular 0 1 2 (by norm_num) (by norm_num) ≠ 0 := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlow := congrArg (fun X : FuzzyNumber ↦ X.lower 0) h
  norm_num [lower_sub, lower_triangular, upper_triangular, lower_zero, h0] at hlow

/-- Unboundedness witness: for every `X : FuzzyNumber` and `R : ℝ`, there exists `Y : FuzzyNumber`
at distance at least `R` from `X`. -/
theorem exists_dist_ge (X : FuzzyNumber) (R : ℝ) : ∃ Y : FuzzyNumber, R ≤ dist Y X := by
  refine ⟨crisp (X.lower 0 + max R 0), ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  calc
    R ≤ max R 0 := le_max_left R 0
    _ = |(X.lower 0 + max R 0) - X.lower 0| := by
      rw [add_sub_cancel_left, abs_of_nonneg (le_max_right R 0)]
    _ ≤ (crisp (X.lower 0 + max R 0)).levelDist X 0 := by
      rw [levelDist_def, lower_crisp _ h0]
      exact le_max_left _ _
    _ ≤ dist (crisp (X.lower 0 + max R 0)) X :=
      (crisp (X.lower 0 + max R 0)).levelDist_le_dist X h0

/-- Pointwise lower-endpoint distance bound: `|X.lower α - Y.lower α| ≤ dist X Y` for
`α ∈ Set.Icc 0 1`. -/
lemma abs_lower_sub_le_dist (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    |X.lower α - Y.lower α| ≤ dist X Y :=
  (le_max_left _ _).trans (X.levelDist_le_dist Y hα)

/-- Pointwise upper-endpoint distance bound: `|X.upper α - Y.upper α| ≤ dist X Y` for
`α ∈ Set.Icc 0 1`. -/
lemma abs_upper_sub_le_dist (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    |X.upper α - Y.upper α| ≤ dist X Y :=
  (le_max_right _ _).trans (X.levelDist_le_dist Y hα)

/-- Continuity of the isometric crisp embedding `FuzzyNumber.crisp : ℝ → FuzzyNumber`. -/
theorem continuous_crisp : Continuous crisp :=
  _root_.Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε, hε, fun y hy ↦ by rwa [dist_crisp, ← Real.dist_eq]⟩

/-- Continuity of the lower endpoint evaluation `X ↦ X.lower α` for `α ∈ Set.Icc 0 1`. -/
theorem continuous_lower {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Continuous fun X : FuzzyNumber ↦ X.lower α :=
  _root_.Metric.continuous_iff.mpr fun X ε hε ↦
    ⟨ε, hε, fun Y hY ↦ by
      rw [Real.dist_eq]
      exact (abs_lower_sub_le_dist Y X hα).trans_lt hY⟩

/-- Continuity of the upper endpoint evaluation `X ↦ X.upper α` for `α ∈ Set.Icc 0 1`. -/
theorem continuous_upper {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Continuous fun X : FuzzyNumber ↦ X.upper α :=
  _root_.Metric.continuous_iff.mpr fun X ε hε ↦
    ⟨ε, hε, fun Y hY ↦ by
      rw [Real.dist_eq]
      exact (abs_upper_sub_le_dist Y X hα).trans_lt hY⟩

/-- Subadditivity of `dist` over finite sums in `FuzzyNumber`. -/
theorem dist_sum_le_sum_dist {ι : Type*} (s : Finset ι) (f g : ι → FuzzyNumber) :
    dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (dist_add_add_le (f a) (∑ i ∈ s, f i) (g a) (∑ i ∈ s, g i)).trans
      (add_le_add_right ih _)

/-- Scalar-difference bound for nonnegative scalars:
`dist (a • X) (b • X) ≤ |a - b| * dist X 0` when `0 ≤ a` and `0 ≤ b`. -/
theorem dist_smul_left_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X : FuzzyNumber) :
    dist (a • X) (b • X) ≤ |a - b| * dist X 0 := by
  refine dist_le_iff.mpr fun α hα ↦ max_le ?_ ?_
  · rw [lower_smul_of_nonneg ha X hα, lower_smul_of_nonneg hb X hα, ← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [lower_zero hα, sub_zero] using abs_lower_sub_le_dist X 0 hα
  · rw [upper_smul_of_nonneg ha X hα, upper_smul_of_nonneg hb X hα, ← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [upper_zero hα, sub_zero] using abs_upper_sub_le_dist X 0 hα

/-- Joint scalar-and-vector Lipschitz estimate for nonnegative scalars:
`dist (a • X) (b • Y) ≤ |a - b| * dist X 0 + b * dist X Y` when `0 ≤ a` and `0 ≤ b`. -/
theorem dist_smul_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : FuzzyNumber) :
    dist (a • X) (b • Y) ≤ |a - b| * dist X 0 + b * dist X Y := by
  calc
    dist (a • X) (b • Y) ≤ dist (a • X) (b • X) + dist (b • X) (b • Y) :=
      dist_triangle (a • X) (b • X) (b • Y)
    _ ≤ |a - b| * dist X 0 + b * dist X Y := by
      refine add_le_add (dist_smul_left_of_nonneg ha hb X) ?_
      rw [dist_smul, abs_of_nonneg hb]

end FuzzyNumber

end PaperLib
