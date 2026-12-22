module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure

/-!
# Continued-Fraction Cylinder Measure Bounds and Kraaikamp–Iosifescu Ratios

Reusable measure-theoretic and algebraic infrastructure for fundamental continued-fraction cylinders
over `ℝ`, extending `PaperLib.Algebra.ContinuedFractions.Cylinders` and
`PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure`:

1. **Gauss measure of intervals and cylinders & Lebesgue–Gauss comparison**:
   Exact evaluation of `gaussMeasure` and `gaussMeasure.real` on intervals `Icc`, `Ico`, `Ioc`,
   `Ioo` inside `[0, 1]` and on `cylinder a n`, strict positivity
   `0 < gaussMeasure.real (cylinder a n)` and `0 < gaussMeasure (cylinder a n)`, finiteness,
   sharp Lebesgue–Gauss comparison bounds
   `(1 / (2 * Real.log 2)) * μ(S) ≤ gaussMeasure.real S ≤ (1 / Real.log 2) * μ(S)`, and countable
   child-cylinder splitting (`HasSum` over `ℕ+` for `gaussMeasure`, `gaussMeasure.real`, and
   `(volume ·).toReal`).
2. **Kraaikamp–Iosifescu ratio identity & cylinder product bounds**:
   Exact child-to-parent Lebesgue measure ratio
   `|I_{n+1}(a, i)| / |I_n(a)| = (s + 1) / ((s + i) * (s + i + 1))` with
   `s = q_{n-1} / q_n = [0; a_n, …, a_1] ∈ [0, 1]`, two-sided digit-product bounds for
   `(volume (cylinder a k)).toReal`, and Lebesgue measure and half-open interval superset bounds
   for contiguous finite sibling unions `⋃ i ∈ Finset.Icc l r, I_{k+1}(a, i)`.

## Main declarations

- **Gauss measure & Lebesgue–Gauss comparison**: `GenContFract.gaussMeasure_Icc`,
  `GenContFract.gaussMeasure_Ioc`, `GenContFract.gaussMeasure_Ico`, `GenContFract.gaussMeasure_Ioo`,
  `GenContFract.gaussMeasure_real_Ico`, `GenContFract.gaussMeasure_real_Ioo`,
  `GenContFract.cylinderLeft_nonneg`, `GenContFract.cylinderRight_le_one`,
  `GenContFract.gaussMeasure_cylinder`, `GenContFract.gaussMeasure_real_cylinder`,
  `GenContFract.gaussMeasure_closedCylinder`, `GenContFract.gaussMeasure_real_closedCylinder`,
  `GenContFract.gaussMeasure_real_cylinder_pos`, `GenContFract.gaussMeasure_cylinder_pos`,
  `GenContFract.gaussMeasure_cylinder_ne_top`,
  `GenContFract.one_div_two_mul_log_two_mul_le_gaussMeasure_real_Icc`,
  `GenContFract.gaussMeasure_real_Icc_le_one_div_log_two_mul`,
  `GenContFract.one_div_two_mul_log_two_mul_le_gaussMeasure_real_Ico`,
  `GenContFract.gaussMeasure_real_Ico_le_one_div_log_two_mul`,
  `GenContFract.one_div_two_mul_log_two_mul_le_gaussMeasure_real_Ioc`,
  `GenContFract.gaussMeasure_real_Ioc_le_one_div_log_two_mul`,
  `GenContFract.one_div_two_mul_log_two_mul_le_gaussMeasure_real_Ioo`,
  `GenContFract.gaussMeasure_real_Ioo_le_one_div_log_two_mul`,
  `GenContFract.one_div_two_mul_log_two_mul_le_gaussMeasure_real_cylinder`,
  `GenContFract.gaussMeasure_real_cylinder_le_one_div_log_two_mul`,
  `GenContFract.hasSum_gaussMeasure_cylinder_update`,
  `GenContFract.hasSum_gaussMeasure_real_cylinder_update`,
  `GenContFract.hasSum_toReal_volume_cylinder_update`.
- **Kraaikamp–Iosifescu ratios & product bounds**:
  `GenContFract.cfDenPrev_div_cfDenSeq_eq_finEvalList`,
  `GenContFract.toReal_volume_cylinder_succ_div_eq_reverse`,
  `GenContFract.toReal_volume_cylinder_succ_div_eq_finEvalList`,
  `GenContFract.prod_le_toReal_volume_cylinder`,
  `GenContFract.toReal_volume_cylinder_le_prod`,
  `GenContFract.exists_interval_superset_biUnion_cylinder_Icc`,
  `GenContFract.exists_Icc_superset_biUnion_cylinder_Icc`,
  `GenContFract.toReal_volume_biUnion_cylinder_Icc_le`,
  `GenContFract.not_exists_Ico_superset_biUnion_cylinder_Icc_of_zero_one`.

## References

* Satyadev Nandakumar, Akhil S, Prateek Vishnoi, *Effective Continued Fraction Dimension versus
  Effective Hausdorff Dimension of Reals*, arXiv:2308.07594 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GenContFract

/-! ### 1. Gauss Measure of Cylinders, Lebesgue–Gauss Comparison, and Countable Splitting -/

section GaussCylinderMeasure

/-- Gauss measure of a closed subinterval `[a, b] ⊆ [0, 1]`. -/
theorem gaussMeasure_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure (Icc a b) = ENNReal.ofReal (gaussCDF b - gaussCDF a) := by
  rw [gaussMeasure_def, gaussCDF_def, gaussCDF_def]
  exact genGaussMeasure_Icc zero_lt_one ha hab hb

/-- Gauss measure of a left-open subinterval `(a, b] ⊆ [0, 1]`. -/
theorem gaussMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure (Ioc a b) = ENNReal.ofReal (gaussCDF b - gaussCDF a) := by
  rw [gaussMeasure_def, gaussCDF_def, gaussCDF_def]
  exact genGaussMeasure_Ioc zero_lt_one ha hab hb

/-- Gauss measure of a right-open subinterval `[a, b) ⊆ [0, 1]`. -/
theorem gaussMeasure_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure (Ico a b) = ENNReal.ofReal (gaussCDF b - gaussCDF a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hunion : Ico a b ∪ {b} = Icc a b := Ico_union_right hlt.le
    have hdisj : Disjoint (Ico a b) {b} := disjoint_singleton_right.mpr right_notMem_Ico
    have hm := measure_union (μ := gaussMeasure) hdisj (measurableSet_singleton b)
    rw [hunion, gaussMeasure_singleton, add_zero] at hm
    rw [← hm, gaussMeasure_Icc ha hlt.le hb]

/-- Gauss measure of an open subinterval `(a, b) ⊆ [0, 1]`. -/
theorem gaussMeasure_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure (Ioo a b) = ENNReal.ofReal (gaussCDF b - gaussCDF a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hunion : Ioo a b ∪ {a} = Ico a b := by
      ext x
      simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ico]
      refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩) (fun h ↦ ⟨h.ge, h.symm ▸ hlt⟩), ?_⟩
      rintro ⟨h1, h2⟩
      exact h1.eq_or_lt.elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl ⟨h, h2⟩)
    have hdisj : Disjoint (Ioo a b) {a} := disjoint_singleton_right.mpr left_notMem_Ioo
    have hm := measure_union (μ := gaussMeasure) hdisj (measurableSet_singleton a)
    rw [hunion, gaussMeasure_singleton, add_zero] at hm
    rw [← hm, gaussMeasure_Ico ha hlt.le hb]

/-- Real-valued Gauss measure of a right-open subinterval `[a, b) ⊆ [0, 1]`. -/
theorem gaussMeasure_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ico a b) = gaussCDF b - gaussCDF a := by
  rw [measureReal_def, gaussMeasure_Ico ha hab hb, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (strictMonoOn_gaussCDF_Ici.monotoneOn ha (ha.trans hab) hab)

/-- Real-valued Gauss measure of an open subinterval `(a, b) ⊆ [0, 1]`. -/
theorem gaussMeasure_real_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ioo a b) = gaussCDF b - gaussCDF a := by
  rw [measureReal_def, gaussMeasure_Ioo ha hab hb, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (strictMonoOn_gaussCDF_Ici.monotoneOn ha (ha.trans hab) hab)

/-- Left endpoint of `cylinder a n` is nonnegative whenever `1 ≤ a j` for `1 ≤ j ≤ n`. -/
theorem cylinderLeft_nonneg {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    0 ≤ cylinderLeft a n := by
  have hsub := closedCylinder_subset_Icc_zero_one ha
  rw [closedCylinder_def] at hsub
  exact (hsub (left_mem_Icc.mpr (cylinderLeft_le_cylinderRight ha))).1

/-- Right endpoint of `cylinder a n` is at most `1` whenever `1 ≤ a j` for `1 ≤ j ≤ n`. -/
theorem cylinderRight_le_one {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cylinderRight a n ≤ 1 := by
  have hsub := closedCylinder_subset_Icc_zero_one ha
  rw [closedCylinder_def] at hsub
  exact (hsub (right_mem_Icc.mpr (cylinderLeft_le_cylinderRight ha))).2

/-- Exact `ENNReal` Gauss measure of a fundamental cylinder `cylinder a n`. -/
theorem gaussMeasure_cylinder {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    gaussMeasure (cylinder a n) =
      ENNReal.ofReal (gaussCDF (cylinderRight a n) - gaussCDF (cylinderLeft a n)) := by
  rw [cylinder_def]
  split_ifs
  · exact gaussMeasure_Ico (cylinderLeft_nonneg ha) (cylinderLeft_le_cylinderRight ha)
      (cylinderRight_le_one ha)
  · exact gaussMeasure_Ioc (cylinderLeft_nonneg ha) (cylinderLeft_le_cylinderRight ha)
      (cylinderRight_le_one ha)

/-- Exact real-valued Gauss measure of a fundamental cylinder `cylinder a n`. -/
theorem gaussMeasure_real_cylinder {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    gaussMeasure.real (cylinder a n) =
      gaussCDF (cylinderRight a n) - gaussCDF (cylinderLeft a n) := by
  rw [cylinder_def]
  split_ifs
  · exact gaussMeasure_real_Ico (cylinderLeft_nonneg ha) (cylinderLeft_le_cylinderRight ha)
      (cylinderRight_le_one ha)
  · exact gaussMeasure_real_Ioc (cylinderLeft_nonneg ha) (cylinderLeft_le_cylinderRight ha)
      (cylinderRight_le_one ha)

/-- Exact `ENNReal` Gauss measure of `closedCylinder a n`. -/
theorem gaussMeasure_closedCylinder {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    gaussMeasure (closedCylinder a n) =
      ENNReal.ofReal (gaussCDF (cylinderRight a n) - gaussCDF (cylinderLeft a n)) := by
  rw [closedCylinder_def]
  exact gaussMeasure_Icc (cylinderLeft_nonneg ha) (cylinderLeft_le_cylinderRight ha)
    (cylinderRight_le_one ha)

/-- Exact real-valued Gauss measure of `closedCylinder a n`. -/
theorem gaussMeasure_real_closedCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    gaussMeasure.real (closedCylinder a n) =
      gaussCDF (cylinderRight a n) - gaussCDF (cylinderLeft a n) := by
  rw [closedCylinder_def]
  exact gaussMeasure_real_Icc (cylinderLeft_nonneg ha) (cylinderLeft_le_cylinderRight ha)
    (cylinderRight_le_one ha)

/-- Strict positivity of `gaussMeasure.real (cylinder a n)` for every valid word. -/
theorem gaussMeasure_real_cylinder_pos {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : 0 < gaussMeasure.real (cylinder a n) := by
  rw [gaussMeasure_real_cylinder ha, sub_pos]
  exact strictMonoOn_gaussCDF_Ici (cylinderLeft_nonneg ha)
    ((cylinderLeft_nonneg ha).trans (cylinderLeft_le_cylinderRight ha))
    (cylinderLeft_lt_cylinderRight ha)

/-- Strict positivity of `gaussMeasure (cylinder a n)` for every valid word. -/
theorem gaussMeasure_cylinder_pos {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : 0 < gaussMeasure (cylinder a n) := by
  rw [gaussMeasure_cylinder ha, ENNReal.ofReal_pos, ← gaussMeasure_real_cylinder ha]
  exact gaussMeasure_real_cylinder_pos ha

/-- Finiteness of `gaussMeasure (cylinder a n)` for every word `a` and order `n`. -/
theorem gaussMeasure_cylinder_ne_top (a : ℕ → ℕ) (n : ℕ) :
    gaussMeasure (cylinder a n) ≠ ⊤ :=
  measure_ne_top gaussMeasure (cylinder a n)

private lemma gaussCDF_sub_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (1 / (2 * Real.log 2)) * (b - a) ≤ gaussCDF b - gaussCDF a ∧
      gaussCDF b - gaussCDF a ≤ (1 / Real.log 2) * (b - a) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1a : (0 : ℝ) < 1 + a := by linarith
  have h1b : (0 : ℝ) < 1 + b := by linarith
  have hdiv : 0 < (1 + b) / (1 + a) := div_pos h1b h1a
  rw [gaussCDF_eq, gaussCDF_eq, ← sub_div, ← Real.log_div h1b.ne' h1a.ne']
  refine ⟨?_, ?_⟩
  · have h1 := Real.one_sub_inv_le_log_of_pos hdiv
    rw [inv_div] at h1
    have h2 : (b - a) / 2 ≤ 1 - (1 + a) / (1 + b) := by
      rw [one_sub_div h1b.ne', add_sub_add_left_eq_sub]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) h1b (by linarith)
    rw [le_div_iff₀ hlog2]
    calc (1 / (2 * Real.log 2)) * (b - a) * Real.log 2
        = (b - a) / 2 := by field_simp [hlog2.ne']
      _ ≤ Real.log ((1 + b) / (1 + a)) := h2.trans h1
  · have h3 := Real.log_le_sub_one_of_pos hdiv
    have h4 : (1 + b) / (1 + a) - 1 ≤ b - a := by
      rw [div_sub_one h1a.ne', add_sub_add_left_eq_sub]
      exact div_le_self (sub_nonneg.mpr hab) (by linarith)
    rw [div_le_iff₀ hlog2]
    calc Real.log ((1 + b) / (1 + a)) ≤ b - a := h3.trans h4
      _ = (1 / Real.log 2) * (b - a) * Real.log 2 := by field_simp [hlog2.ne']

/-- Lebesgue–Gauss lower comparison bound on closed intervals `[a, b] ⊆ [0, 1]`. -/
theorem one_div_two_mul_log_two_mul_le_gaussMeasure_real_Icc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (1 / (2 * Real.log 2)) * (b - a) ≤ gaussMeasure.real (Icc a b) := by
  rw [gaussMeasure_real_Icc ha hab hb]
  exact (gaussCDF_sub_bounds ha hab hb).1

/-- Lebesgue–Gauss upper comparison bound on closed intervals `[a, b] ⊆ [0, 1]`. -/
theorem gaussMeasure_real_Icc_le_one_div_log_two_mul {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Icc a b) ≤ (1 / Real.log 2) * (b - a) := by
  rw [gaussMeasure_real_Icc ha hab hb]
  exact (gaussCDF_sub_bounds ha hab hb).2

/-- Lebesgue–Gauss lower comparison bound on half-open intervals `[a, b) ⊆ [0, 1]`. -/
theorem one_div_two_mul_log_two_mul_le_gaussMeasure_real_Ico {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (1 / (2 * Real.log 2)) * (b - a) ≤ gaussMeasure.real (Ico a b) := by
  rw [gaussMeasure_real_Ico ha hab hb]
  exact (gaussCDF_sub_bounds ha hab hb).1

/-- Lebesgue–Gauss upper comparison bound on half-open intervals `[a, b) ⊆ [0, 1]`. -/
theorem gaussMeasure_real_Ico_le_one_div_log_two_mul {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ico a b) ≤ (1 / Real.log 2) * (b - a) := by
  rw [gaussMeasure_real_Ico ha hab hb]
  exact (gaussCDF_sub_bounds ha hab hb).2

/-- Lebesgue–Gauss lower comparison bound on half-open intervals `(a, b] ⊆ [0, 1]`. -/
theorem one_div_two_mul_log_two_mul_le_gaussMeasure_real_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (1 / (2 * Real.log 2)) * (b - a) ≤ gaussMeasure.real (Ioc a b) := by
  rw [gaussMeasure_real_Ioc ha hab hb]
  exact (gaussCDF_sub_bounds ha hab hb).1

/-- Lebesgue–Gauss upper comparison bound on half-open intervals `(a, b] ⊆ [0, 1]`. -/
theorem gaussMeasure_real_Ioc_le_one_div_log_two_mul {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ioc a b) ≤ (1 / Real.log 2) * (b - a) := by
  rw [gaussMeasure_real_Ioc ha hab hb]
  exact (gaussCDF_sub_bounds ha hab hb).2

/-- Lebesgue–Gauss lower comparison bound on open intervals `(a, b) ⊆ [0, 1]`. -/
theorem one_div_two_mul_log_two_mul_le_gaussMeasure_real_Ioo {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (1 / (2 * Real.log 2)) * (b - a) ≤ gaussMeasure.real (Ioo a b) := by
  rw [gaussMeasure_real_Ioo ha hab hb]
  exact (gaussCDF_sub_bounds ha hab hb).1

/-- Lebesgue–Gauss upper comparison bound on open intervals `(a, b) ⊆ [0, 1]`. -/
theorem gaussMeasure_real_Ioo_le_one_div_log_two_mul {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ioo a b) ≤ (1 / Real.log 2) * (b - a) := by
  rw [gaussMeasure_real_Ioo ha hab hb]
  exact (gaussCDF_sub_bounds ha hab hb).2

/-- Lebesgue–Gauss lower comparison bound on fundamental cylinders `cylinder a n`. -/
theorem one_div_two_mul_log_two_mul_le_gaussMeasure_real_cylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    (1 / (2 * Real.log 2)) * (volume (cylinder a n)).toReal ≤ gaussMeasure.real (cylinder a n) := by
  rw [gaussMeasure_real_cylinder ha, toReal_volume_cylinder ha, ← cylinderRight_sub_cylinderLeft ha]
  exact (gaussCDF_sub_bounds (cylinderLeft_nonneg ha) (cylinderLeft_le_cylinderRight ha)
    (cylinderRight_le_one ha)).1

/-- Lebesgue–Gauss upper comparison bound on fundamental cylinders `cylinder a n`. -/
theorem gaussMeasure_real_cylinder_le_one_div_log_two_mul {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    gaussMeasure.real (cylinder a n) ≤ (1 / Real.log 2) * (volume (cylinder a n)).toReal := by
  rw [gaussMeasure_real_cylinder ha, toReal_volume_cylinder ha, ← cylinderRight_sub_cylinderLeft ha]
  exact (gaussCDF_sub_bounds (cylinderLeft_nonneg ha) (cylinderLeft_le_cylinderRight ha)
    (cylinderRight_le_one ha)).2

private lemma iUnion_pnat_cylinder_update (a : ℕ → ℕ) (n : ℕ) :
    (⋃ m : ℕ+, cylinder (Function.update a (n + 1) m.val) (n + 1)) = cylinderTailUnion a n 1 := by
  ext x
  simp only [mem_iUnion, cylinderTailUnion_def, exists_prop]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m.val, m.property, hm⟩, fun ⟨m, hm1, hm⟩ ↦ ⟨⟨m, hm1⟩, hm⟩⟩

private lemma pairwise_disjoint_pnat_cylinder_update {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    Pairwise (Disjoint on fun m : ℕ+ ↦ cylinder (Function.update a (n + 1) m.val) (n + 1)) :=
  fun m₁ m₂ hne ↦ pairwise_disjoint_cylinder_update ha m₁.property m₂.property
    (fun h ↦ hne (PNat.coe_injective h))

private lemma gaussMeasure_cylinderTailUnion_one {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    gaussMeasure (cylinderTailUnion a n 1) = gaussMeasure (cylinder a n) := by
  rcases Nat.even_or_odd n with he | ho
  · rw [cylinderTailUnion_of_even ha he le_rfl, Nat.cast_one, div_one]
    have hL : 0 ≤ cylinderParamEval a n 0 := by
      simpa [cylinderLeft_def, he] using cylinderLeft_nonneg ha
    have hR : cylinderParamEval a n 1 ≤ 1 := by
      simpa [cylinderRight_def, he] using cylinderRight_le_one ha
    have hlt : cylinderParamEval a n 0 < cylinderParamEval a n 1 := by
      simpa [cylinderLeft_def, cylinderRight_def, he] using cylinderLeft_lt_cylinderRight ha
    rw [gaussMeasure_Ioc hL hlt.le hR, gaussMeasure_cylinder ha]
    simp [cylinderLeft_def, cylinderRight_def, he]
  · rw [cylinderTailUnion_of_odd ha ho le_rfl, Nat.cast_one, div_one]
    have hL : 0 ≤ cylinderParamEval a n 1 := by
      simpa [cylinderLeft_def, Nat.not_even_iff_odd.mpr ho] using cylinderLeft_nonneg ha
    have hR : cylinderParamEval a n 0 ≤ 1 := by
      simpa [cylinderRight_def, Nat.not_even_iff_odd.mpr ho] using cylinderRight_le_one ha
    have hlt : cylinderParamEval a n 1 < cylinderParamEval a n 0 := by
      simpa [cylinderLeft_def, cylinderRight_def, Nat.not_even_iff_odd.mpr ho] using
        cylinderLeft_lt_cylinderRight ha
    rw [gaussMeasure_Ico hL hlt.le hR, gaussMeasure_cylinder ha]
    simp [cylinderLeft_def, cylinderRight_def, Nat.not_even_iff_odd.mpr ho]

private lemma hasSum_toReal_of_hasSum_ennreal {ι : Type*} {f : ι → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (hsum : HasSum f a) : HasSum (fun i ↦ (f i).toReal) a.toReal := by
  have htsum_ne : ∑' i, f i ≠ ⊤ := hsum.tsum_eq.symm ▸ ha
  have h_summable : Summable fun i ↦ (f i).toReal := ENNReal.summable_toReal htsum_ne
  have h_eq : ∑' i, (f i).toReal = a.toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun i ↦ ne_top_of_le_ne_top htsum_ne (le_tsum f i)),
      hsum.tsum_eq]
  exact h_eq ▸ h_summable.hasSum

/-- Countable child-cylinder splitting for `ENNReal` Gauss measure over `ℕ+`. -/
theorem hasSum_gaussMeasure_cylinder_update {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    HasSum (fun m : ℕ+ ↦ gaussMeasure (cylinder (Function.update a (n + 1) m.val) (n + 1)))
      (gaussMeasure (cylinder a n)) := by
  have htsum :
      gaussMeasure (cylinder a n) =
        ∑' m : ℕ+, gaussMeasure (cylinder (Function.update a (n + 1) m.val) (n + 1)) := by
    rw [← gaussMeasure_cylinderTailUnion_one ha, ← iUnion_pnat_cylinder_update,
      measure_iUnion (pairwise_disjoint_pnat_cylinder_update ha)
        fun _ ↦ measurableSet_cylinder _ _]
  exact htsum ▸ CompleteLattice.summable.hasSum

/-- Countable child-cylinder splitting for real-valued Gauss measure over `ℕ+`. -/
theorem hasSum_gaussMeasure_real_cylinder_update {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    HasSum (fun m : ℕ+ ↦ gaussMeasure.real (cylinder (Function.update a (n + 1) m.val) (n + 1)))
      (gaussMeasure.real (cylinder a n)) :=
  hasSum_toReal_of_hasSum_ennreal (gaussMeasure_cylinder_ne_top a n)
    (hasSum_gaussMeasure_cylinder_update ha)

/-- Countable child-cylinder splitting for real-valued Lebesgue measure over `ℕ+`. -/
theorem hasSum_toReal_volume_cylinder_update {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    HasSum
      (fun m : ℕ+ ↦ (volume (cylinder (Function.update a (n + 1) m.val) (n + 1))).toReal)
      (volume (cylinder a n)).toReal := by
  have htsum :
      volume (cylinder a n) =
        ∑' m : ℕ+, volume (cylinder (Function.update a (n + 1) m.val) (n + 1)) := by
    rw [← volume_cylinderTailUnion_one ha, ← iUnion_pnat_cylinder_update,
      measure_iUnion (pairwise_disjoint_pnat_cylinder_update ha)
        fun _ ↦ measurableSet_cylinder _ _]
  have hne : volume (cylinder a n) ≠ ⊤ := by
    rw [volume_cylinder ha]
    exact ENNReal.ofReal_ne_top
  exact hasSum_toReal_of_hasSum_ennreal hne (htsum ▸ CompleteLattice.summable.hasSum)

end GaussCylinderMeasure

/-! ### 2. Kraaikamp–Iosifescu Ratio Identity and Cylinder Product Bounds -/

section KraaikampIosifescuBounds

/-- Galois reversal identity for the inverse denominator ratio
`q_{n-1} / q_n = [0; a_n, a_{n-1}, …, a_1]` when `1 ≤ n`. -/
theorem cfDenPrev_div_cfDenSeq_eq_finEvalList {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    (cfDenPrev a n : ℝ) / cfDenSeq a n =
      finEvalList 0 ((List.range n).map fun i ↦ a (n - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hgal := cfDenSeq_div_prev_eq_finEvalList (a := a) (n := m + 1) (by omega) ha
  rw [Nat.add_sub_cancel] at hgal
  rw [cfDenPrev_succ, ← inv_div, hgal, List.range_succ_eq_map, List.map_cons,
    Nat.sub_zero, finEvalList_cons, Int.cast_zero, zero_add, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  omega

/-- Kraaikamp–Iosifescu child-to-parent Lebesgue measure ratio identity:
`(volume (cylinder (Function.update a (n + 1) i) (n + 1))).toReal / (volume (cylinder a n)).toReal`
`= (s + 1) / ((s + i) * (s + i + 1))` where `s = q_{n-1} / q_n ∈ [0, 1]`. -/
theorem toReal_volume_cylinder_succ_div_eq_reverse {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {i : ℕ} (hi : 1 ≤ i) :
    let s : ℝ := (cfDenPrev a n : ℝ) / cfDenSeq a n
    (volume (cylinder (Function.update a (n + 1) i) (n + 1))).toReal /
        (volume (cylinder a n)).toReal =
      (s + 1) / ((s + i) * (s + i + 1)) ∧
    0 ≤ s ∧ s ≤ 1 := by
  intro s
  let a' : ℕ → ℕ := Function.update a (n + 1) i
  have ha' : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a' j := fun j hj1 hjn1 ↦ by
    by_cases hjn : j = n + 1
    · subst hjn
      simpa [a'] using hi
    · simpa [a', hjn] using ha j hj1 (by omega)
  have hcongr : ∀ j, 1 ≤ j → j ≤ n → a' j = a j := fun j _ hjn ↦
    Function.update_of_ne (by omega) i a
  have hq_eq : cfDenSeq a' n = cfDenSeq a n := cfDenSeq_congr hcongr
  have hqp_eq : cfDenPrev a' n = cfDenPrev a n :=
    cfDenPrev_congr fun j hj1 hjn ↦ hcongr j hj1 hjn.le
  have hcyl_eq : cylinder a' n = cylinder a n := cylinder_congr hcongr
  have hdiv := toReal_volume_cylinder_succ_div ha'
  rw [hq_eq, hqp_eq, hcyl_eq] at hdiv
  simp only [a', Function.update_self] at hdiv
  have hq_pos : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp_nn : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hqp_eq_mul : (cfDenPrev a n : ℝ) = s * cfDenSeq a n := by
    dsimp only [s]
    exact (div_mul_cancel₀ _ hq_pos.ne').symm
  refine ⟨?_, div_nonneg hqp_nn hq_pos.le,
    (div_le_one hq_pos).mpr (Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha))⟩
  rw [hdiv, hqp_eq_mul]
  have hs_nn : 0 ≤ s := div_nonneg hqp_nn hq_pos.le
  have hden1 : (i : ℝ) * (cfDenSeq a n : ℝ) + s * cfDenSeq a n ≠ 0 := by positivity
  have hden2 : ((i : ℝ) + 1) * (cfDenSeq a n : ℝ) + s * cfDenSeq a n ≠ 0 := by positivity
  have hden3 : (s + i) * (s + i + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Kraaikamp–Iosifescu ratio identity for `1 ≤ n` with `s` expressed via `finEvalList`
as `[0; a_n, a_{n-1}, …, a_1]`. -/
theorem toReal_volume_cylinder_succ_div_eq_finEvalList {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {i : ℕ} (hi : 1 ≤ i) :
    let s : ℝ := finEvalList 0 ((List.range n).map fun j ↦ a (n - j))
    (volume (cylinder (Function.update a (n + 1) i) (n + 1))).toReal /
        (volume (cylinder a n)).toReal =
      (s + 1) / ((s + i) * (s + i + 1)) ∧
    0 ≤ s ∧ s ≤ 1 := by
  simpa only [cfDenPrev_div_cfDenSeq_eq_finEvalList hn ha] using
    toReal_volume_cylinder_succ_div_eq_reverse ha hi

/-- Product lower bound on the Lebesgue measure of a fundamental cylinder of order `k`. -/
theorem prod_le_toReal_volume_cylinder {a : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) :
    ∏ j ∈ Finset.range k, (1 : ℝ) / (((a (j + 1) : ℝ) + 1) * ((a (j + 1) : ℝ) + 2)) ≤
      (volume (cylinder a k)).toReal := by
  induction k with
  | zero =>
    simp [cylinder_zero]
  | succ k ih =>
    have hak : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j hj1 hjk ↦ ha j hj1 (by omega)
    have hak1 : 1 ≤ a (k + 1) := ha (k + 1) (by omega) le_rfl
    obtain ⟨hratio, hs0, hs1⟩ := toReal_volume_cylinder_succ_div_eq_reverse hak hak1
    rw [Function.update_eq_self] at hratio
    have hvol_pos : 0 < (volume (cylinder a k)).toReal := by
      rw [toReal_volume_cylinder hak]
      have hq : (0 : ℝ) < cfDenSeq a k := Nat.cast_pos.mpr (cfDenSeq_pos hak)
      have hqp : (0 : ℝ) ≤ cfDenPrev a k := Nat.cast_nonneg _
      positivity
    have hi_pos : (0 : ℝ) < a (k + 1) := Nat.cast_pos.mpr hak1
    have hstep :
        (1 : ℝ) / (((a (k + 1) : ℝ) + 1) * ((a (k + 1) : ℝ) + 2)) ≤
          ((cfDenPrev a k : ℝ) / cfDenSeq a k + 1) /
            (((cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1)) *
              ((cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1) + 1)) := by
      have h1 :
          (1 : ℝ) / (((a (k + 1) : ℝ) + 1) * ((a (k + 1) : ℝ) + 2)) ≤
            ((cfDenPrev a k : ℝ) / cfDenSeq a k + 1) /
              (((a (k + 1) : ℝ) + 1) * ((a (k + 1) : ℝ) + 2)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 :
          ((cfDenPrev a k : ℝ) / cfDenSeq a k + 1) /
              (((a (k + 1) : ℝ) + 1) * ((a (k + 1) : ℝ) + 2)) ≤
            ((cfDenPrev a k : ℝ) / cfDenSeq a k + 1) /
              (((cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1)) *
                ((cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1) + 1)) := by
        refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
        have ha_le : (cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1) ≤ (a (k + 1) : ℝ) + 1 := by
          linarith
        have hb_le :
            (cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1) + 1 ≤ (a (k + 1) : ℝ) + 2 := by
          linarith
        exact mul_le_mul ha_le hb_le (by positivity) (by positivity)
      exact h1.trans h2
    rw [Finset.prod_range_succ, mul_comm]
    calc
      (1 : ℝ) / (((a (k + 1) : ℝ) + 1) * ((a (k + 1) : ℝ) + 2)) *
          ∏ j ∈ Finset.range k, (1 : ℝ) / (((a (j + 1) : ℝ) + 1) * ((a (j + 1) : ℝ) + 2))
        ≤ ((volume (cylinder a (k + 1))).toReal / (volume (cylinder a k)).toReal) *
            (volume (cylinder a k)).toReal :=
          mul_le_mul (hratio ▸ hstep) (ih hak) (by positivity) (by positivity)
      _ = (volume (cylinder a (k + 1))).toReal := div_mul_cancel₀ _ hvol_pos.ne'

/-- Product upper bound on the Lebesgue measure of a fundamental cylinder of order `k`. -/
theorem toReal_volume_cylinder_le_prod {a : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) :
    (volume (cylinder a k)).toReal ≤
      ∏ j ∈ Finset.range k, (2 : ℝ) / ((a (j + 1) : ℝ) * ((a (j + 1) : ℝ) + 1)) := by
  induction k with
  | zero =>
    simp [cylinder_zero]
  | succ k ih =>
    have hak : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j hj1 hjk ↦ ha j hj1 (by omega)
    have hak1 : 1 ≤ a (k + 1) := ha (k + 1) (by omega) le_rfl
    obtain ⟨hratio, hs0, hs1⟩ := toReal_volume_cylinder_succ_div_eq_reverse hak hak1
    rw [Function.update_eq_self] at hratio
    have hvol_pos : 0 < (volume (cylinder a k)).toReal := by
      rw [toReal_volume_cylinder hak]
      have hq : (0 : ℝ) < cfDenSeq a k := Nat.cast_pos.mpr (cfDenSeq_pos hak)
      have hqp : (0 : ℝ) ≤ cfDenPrev a k := Nat.cast_nonneg _
      positivity
    have hi_pos : (0 : ℝ) < a (k + 1) := Nat.cast_pos.mpr hak1
    have hstep :
        ((cfDenPrev a k : ℝ) / cfDenSeq a k + 1) /
            (((cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1)) *
              ((cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1) + 1)) ≤
          (2 : ℝ) / ((a (k + 1) : ℝ) * ((a (k + 1) : ℝ) + 1)) := by
      have h1 :
          ((cfDenPrev a k : ℝ) / cfDenSeq a k + 1) /
              (((cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1)) *
                ((cfDenPrev a k : ℝ) / cfDenSeq a k + a (k + 1) + 1)) ≤
            ((cfDenPrev a k : ℝ) / cfDenSeq a k + 1) /
              ((a (k + 1) : ℝ) * ((a (k + 1) : ℝ) + 1)) := by
        refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h2 :
          ((cfDenPrev a k : ℝ) / cfDenSeq a k + 1) /
              ((a (k + 1) : ℝ) * ((a (k + 1) : ℝ) + 1)) ≤
            (2 : ℝ) / ((a (k + 1) : ℝ) * ((a (k + 1) : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact h1.trans h2
    rw [Finset.prod_range_succ, mul_comm]
    calc
      (volume (cylinder a (k + 1))).toReal
        = ((volume (cylinder a (k + 1))).toReal / (volume (cylinder a k)).toReal) *
            (volume (cylinder a k)).toReal := (div_mul_cancel₀ _ hvol_pos.ne').symm
      _ ≤ (2 : ℝ) / ((a (k + 1) : ℝ) * ((a (k + 1) : ℝ) + 1)) *
            ∏ j ∈ Finset.range k, (2 : ℝ) / ((a (j + 1) : ℝ) * ((a (j + 1) : ℝ) + 1)) :=
          mul_le_mul (hratio ▸ hstep) (ih hak) ENNReal.toReal_nonneg (by positivity)

private lemma toReal_volume_cylinderTailUnion_le_prod {a : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {l : ℕ} (hl : 1 ≤ l) :
    (volume (cylinderTailUnion a k l)).toReal ≤
      (2 / ((l : ℝ) + 1)) *
        ∏ j ∈ Finset.range k, (2 : ℝ) / ((a (j + 1) : ℝ) * ((a (j + 1) : ℝ) + 1)) := by
  rw [toReal_volume_cylinderTailUnion_eq_mul ha hl]
  exact mul_le_mul (tail_ratio_bounds ha hl).2 (toReal_volume_cylinder_le_prod k ha)
    ENNReal.toReal_nonneg (by positivity)

/-- Sharp half-open interval cover `Set.Ico u v ⊆ [0, 1)` for a contiguous finite union of child
cylinders `⋃ i ∈ Finset.Icc l r, cylinder (Function.update a (k + 1) i) (k + 1)` whenever
`1 ≤ k ∨ 2 ≤ l` (excluding only `k = 0, l = 1`, where `1` lies in the union). -/
theorem exists_interval_superset_biUnion_cylinder_Icc {a : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {l r : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r)
    (hkl : 1 ≤ k ∨ 2 ≤ l) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
      (⋃ i ∈ Finset.Icc l r, cylinder (Function.update a (k + 1) i) (k + 1)) ⊆ Set.Ico u v ∧
      v - u ≤ (2 / (l : ℝ)) *
        ∏ j ∈ Finset.range k, (2 : ℝ) / ((a (j + 1) : ℝ) * ((a (j + 1) : ℝ) + 1)) := by
  set U : Set ℝ := ⋃ i ∈ Finset.Icc l r, cylinder (Function.update a (k + 1) i) (k + 1)
  set P : ℝ := ∏ j ∈ Finset.range k, (2 : ℝ) / ((a (j + 1) : ℝ) * ((a (j + 1) : ℝ) + 1))
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hr1 : 1 ≤ r := hl.trans hlr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hlr_real : (l : ℝ) ≤ r := Nat.cast_le.mpr hlr
  have hP_pos : 0 < P := Finset.prod_pos fun j hj ↦ by
    have hj1 : 1 ≤ a (j + 1) := ha (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)
    positivity
  have hupdate : ∀ m : ℕ, 1 ≤ m →
      ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ Function.update a (k + 1) m j := fun m hm j hj1 hjk ↦ by
    by_cases hj : j = k + 1
    · subst hj
      simpa using hm
    · simpa [hj] using ha j hj1 (by omega)
  have heval_update : ∀ m : ℕ, 1 ≤ m →
      cylinderParamEval (Function.update a (k + 1) m) (k + 1) 0 =
        cylinderParamEval a k (1 / (m : ℝ)) ∧
      cylinderParamEval (Function.update a (k + 1) m) (k + 1) 1 =
        cylinderParamEval a k (1 / ((m : ℝ) + 1)) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h1 : cylinderParamEval (Function.update a (k + 1) m) (k + 1) 0 =
        cylinderParamEval a k (gaussBranch (m : ℝ) 0) := by
      rw [cylinderParamEval_succ _ k (by simpa using hm_pos)]
      simp only [Function.update_self]
      exact cylinderParamEval_congr (fun j _ hj ↦ Function.update_of_ne (by omega) m a) _
    have h2 : cylinderParamEval (Function.update a (k + 1) m) (k + 1) 1 =
        cylinderParamEval a k (gaussBranch (m : ℝ) 1) := by
      rw [cylinderParamEval_succ _ k (by positivity)]
      simp only [Function.update_self]
      exact cylinderParamEval_congr (fun j _ hj ↦ Function.update_of_ne (by omega) m a) _
    rw [gaussBranch_zero_right, ← one_div] at h1
    rw [gaussBranch_eq_inv, ← one_div] at h2
    exact ⟨h1, h2⟩
  rcases Nat.even_or_odd k with he | ho
  · have hk1_odd : Odd (k + 1) := he.add_odd odd_one
    set u : ℝ := cylinderParamEval a k (1 / ((r : ℝ) + 1))
    set w : ℝ := cylinderParamEval a k (1 / (l : ℝ))
    have hmono := strictMonoOn_cylinderParamEval_of_even ha he
    have hu0 : 0 ≤ u := by
      have hsub := closedCylinder_subset_Icc_zero_one (hupdate r hr1)
      rw [closedCylinder_def] at hsub
      have hL : cylinderLeft (Function.update a (k + 1) r) (k + 1) = u := by
        rw [cylinderLeft_of_odd _ hk1_odd]
        simpa [u, cylinderParamEval_at_one] using (heval_update r hr1).2
      rw [← hL]
      exact (hsub (left_mem_Icc.mpr (cylinderLeft_le_cylinderRight (hupdate r hr1)))).1
    have huw : u < w := hmono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
      (one_div_lt_one_div_of_lt hl_pos (by linarith))
    have hU_sub : U ⊆ Set.Ioc u w := by
      intro x hx
      simp only [U, mem_iUnion, Finset.mem_Icc, exists_prop] at hx
      rcases hx with ⟨i, ⟨hli, hir⟩, hxi⟩
      have hi1 : 1 ≤ i := hl.trans hli
      rw [cylinder_def] at hxi
      simp only [Nat.not_even_iff_odd.mpr hk1_odd, ↓reduceIte] at hxi
      have hL : cylinderLeft (Function.update a (k + 1) i) (k + 1) =
          cylinderParamEval a k (1 / ((i : ℝ) + 1)) := by
        rw [cylinderLeft_of_odd _ hk1_odd]
        simpa [cylinderParamEval_at_one] using (heval_update i hi1).2
      have hR : cylinderRight (Function.update a (k + 1) i) (k + 1) =
          cylinderParamEval a k (1 / (i : ℝ)) := by
        rw [cylinderRight_of_odd _ hk1_odd]
        simpa [cylinderParamEval_at_zero] using (heval_update i hi1).1
      rw [hL, hR] at hxi
      have hle_u : u ≤ cylinderParamEval a k (1 / ((i : ℝ) + 1)) :=
        hmono.monotoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hir 1))
      have hle_w : cylinderParamEval a k (1 / (i : ℝ)) ≤ w :=
        hmono.monotoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
          (one_div_le_one_div_of_le hl_pos (Nat.cast_le.mpr hli))
      exact ⟨lt_of_le_of_lt hle_u hxi.1, hxi.2.trans hle_w⟩
    have hIoc_sub : Set.Ioc u w ⊆ cylinderTailUnion a k l := by
      rw [cylinderTailUnion_of_even ha he hl]
      exact Ioc_subset_Ioc_left
        (hmono.monotoneOn le_rfl (mem_Ici.mpr (by positivity)) (by positivity))
    have hwu_le : w - u ≤ (2 / ((l : ℝ) + 1)) * P := by
      have htail_ne : volume (cylinderTailUnion a k l) ≠ ⊤ := by
        rw [volume_cylinderTailUnion ha hl]
        exact ENNReal.ofReal_ne_top
      have hvol : (volume (Set.Ioc u w)).toReal ≤ (volume (cylinderTailUnion a k l)).toReal :=
        ENNReal.toReal_mono htail_ne (measure_mono hIoc_sub)
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huw.le)] at hvol
      exact hvol.trans (toReal_volume_cylinderTailUnion_le_prod k ha hl)
    have hw_lt : w < 1 := by
      by_cases hk1 : 1 ≤ k
      · have hk2 : 2 ≤ k + 1 := by omega
        have hsub := closedCylinder_subset_Ioo_zero_one_of_two_le hk2 (hupdate l hl)
        rw [closedCylinder_def] at hsub
        have hR : cylinderRight (Function.update a (k + 1) l) (k + 1) = w := by
          rw [cylinderRight_of_odd _ hk1_odd]
          simpa [w, cylinderParamEval_at_zero] using (heval_update l hl).1
        rw [← hR]
        exact (hsub (right_mem_Icc.mpr (cylinderLeft_le_cylinderRight (hupdate l hl)))).2
      · have hk0 : k = 0 := by omega
        have hl2 : 2 ≤ l := by omega
        subst hk0
        dsimp only [w]
        rw [cylinderParamEval_zero, div_lt_one hl_pos]
        exact_mod_cast (by omega : 1 < l)
    let δ : ℝ := min ((1 - w) / 2) ((2 / ((l : ℝ) * ((l : ℝ) + 1))) * P)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    refine ⟨u, w + δ, hu0, huw.trans (lt_add_of_pos_right w hδ_pos), ?_, ?_, ?_⟩
    · have hδ1 : δ ≤ (1 - w) / 2 := min_le_left _ _
      linarith
    · exact hU_sub.trans fun x hx ↦ ⟨hx.1.le, lt_of_le_of_lt hx.2 (lt_add_of_pos_right w hδ_pos)⟩
    · have hδ2 : δ ≤ (2 / ((l : ℝ) * ((l : ℝ) + 1))) * P := min_le_right _ _
      calc (w + δ) - u = (w - u) + δ := by ring
        _ ≤ (2 / ((l : ℝ) + 1)) * P + (2 / ((l : ℝ) * ((l : ℝ) + 1))) * P :=
            add_le_add hwu_le hδ2
        _ = (2 / (l : ℝ)) * P := by
            field_simp [hl_pos.ne', (by positivity : (l : ℝ) + 1 ≠ 0)]
  · have hk1_even : Even (k + 1) := ho.add_odd odd_one
    set u : ℝ := cylinderParamEval a k (1 / (l : ℝ))
    set v : ℝ := cylinderParamEval a k (1 / ((r : ℝ) + 1))
    have hanti := strictAntiOn_cylinderParamEval_of_odd ha ho
    have hu0 : 0 ≤ u := by
      have hsub := closedCylinder_subset_Icc_zero_one (hupdate l hl)
      rw [closedCylinder_def] at hsub
      have hL : cylinderLeft (Function.update a (k + 1) l) (k + 1) = u := by
        rw [cylinderLeft_of_even _ hk1_even]
        simpa [u, cylinderParamEval_at_zero] using (heval_update l hl).1
      rw [← hL]
      exact (hsub (left_mem_Icc.mpr (cylinderLeft_le_cylinderRight (hupdate l hl)))).1
    have hv1 : v ≤ 1 := by
      have hsub := closedCylinder_subset_Icc_zero_one (hupdate r hr1)
      rw [closedCylinder_def] at hsub
      have hR : cylinderRight (Function.update a (k + 1) r) (k + 1) = v := by
        rw [cylinderRight_of_even _ hk1_even]
        simpa [v, cylinderParamEval_at_one] using (heval_update r hr1).2
      rw [← hR]
      exact (hsub (right_mem_Icc.mpr (cylinderLeft_le_cylinderRight (hupdate r hr1)))).2
    have huv : u < v := hanti (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
      (one_div_lt_one_div_of_lt hl_pos (by linarith))
    have hU_sub : U ⊆ Set.Ico u v := by
      intro x hx
      simp only [U, mem_iUnion, Finset.mem_Icc, exists_prop] at hx
      rcases hx with ⟨i, ⟨hli, hir⟩, hxi⟩
      have hi1 : 1 ≤ i := hl.trans hli
      rw [cylinder_def] at hxi
      simp only [hk1_even, ↓reduceIte] at hxi
      have hL : cylinderLeft (Function.update a (k + 1) i) (k + 1) =
          cylinderParamEval a k (1 / (i : ℝ)) := by
        rw [cylinderLeft_of_even _ hk1_even]
        simpa [cylinderParamEval_at_zero] using (heval_update i hi1).1
      have hR : cylinderRight (Function.update a (k + 1) i) (k + 1) =
          cylinderParamEval a k (1 / ((i : ℝ) + 1)) := by
        rw [cylinderRight_of_even _ hk1_even]
        simpa [cylinderParamEval_at_one] using (heval_update i hi1).2
      rw [hL, hR] at hxi
      have hle_u : u ≤ cylinderParamEval a k (1 / (i : ℝ)) :=
        hanti.antitoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
          (one_div_le_one_div_of_le hl_pos (Nat.cast_le.mpr hli))
      have hle_v : cylinderParamEval a k (1 / ((i : ℝ) + 1)) ≤ v :=
        hanti.antitoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hir 1))
      exact ⟨hle_u.trans hxi.1, lt_of_lt_of_le hxi.2 hle_v⟩
    have hIco_sub : Set.Ico u v ⊆ cylinderTailUnion a k l := by
      rw [cylinderTailUnion_of_odd ha ho hl]
      exact Ico_subset_Ico_right
        (hanti.antitoneOn le_rfl (mem_Ici.mpr (by positivity)) (by positivity))
    have hvu_le : v - u ≤ (2 / (l : ℝ)) * P := by
      have htail_ne : volume (cylinderTailUnion a k l) ≠ ⊤ := by
        rw [volume_cylinderTailUnion ha hl]
        exact ENNReal.ofReal_ne_top
      have hvol : (volume (Set.Ico u v)).toReal ≤ (volume (cylinderTailUnion a k l)).toReal :=
        ENNReal.toReal_mono htail_ne (measure_mono hIco_sub)
      rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le)] at hvol
      have h2 : (2 : ℝ) / ((l : ℝ) + 1) ≤ 2 / (l : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hl_pos (by linarith)
      exact hvol.trans ((toReal_volume_cylinderTailUnion_le_prod k ha hl).trans
        (mul_le_mul_of_nonneg_right h2 hP_pos.le))
    exact ⟨u, v, hu0, huv, hv1, hU_sub, hvu_le⟩

/-- Unconditional closed interval superset `Set.Icc u v ⊆ [0, 1]` for a contiguous finite union
of child cylinders `⋃ i ∈ Finset.Icc l r, cylinder (Function.update a (k + 1) i) (k + 1)`. -/
theorem exists_Icc_superset_biUnion_cylinder_Icc {a : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {l r : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
      (⋃ i ∈ Finset.Icc l r, cylinder (Function.update a (k + 1) i) (k + 1)) ⊆ Set.Icc u v ∧
      v - u ≤ (2 / (l : ℝ)) *
        ∏ j ∈ Finset.range k, (2 : ℝ) / ((a (j + 1) : ℝ) * ((a (j + 1) : ℝ) + 1)) := by
  by_cases hkl : 1 ≤ k ∨ 2 ≤ l
  · obtain ⟨u, v, hu0, huv, hv1, hsub, hlen⟩ :=
      exists_interval_superset_biUnion_cylinder_Icc k ha hl hlr hkl
    exact ⟨u, v, hu0, huv, hv1, hsub.trans Ico_subset_Icc_self, hlen⟩
  · have hk0 : k = 0 := by omega
    have hl1 : l = 1 := by omega
    subst hk0 hl1
    refine ⟨1 / ((r : ℝ) + 1), 1, by positivity, ?_, le_rfl, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < r + 1)
    · intro x hx
      simp only [mem_iUnion, Finset.mem_Icc, exists_prop] at hx
      rcases hx with ⟨i, ⟨h1i, hir⟩, hxi⟩
      rw [zero_add, cylinder_one, Function.update_self] at hxi
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr h1i
      have h1 : 1 / ((r : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hir 1)
      have h2 : 1 / (i : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast h1i) hi_pos.le
      exact ⟨h1.trans hxi.1.le, hxi.2.trans h2⟩
    · simp only [Nat.cast_one, Finset.range_zero, Finset.prod_empty, mul_one]
      have hpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
      linarith

/-- Lebesgue measure upper bound for a contiguous finite union of child cylinders
`⋃ i ∈ Finset.Icc l r, cylinder (Function.update a (k + 1) i) (k + 1)`. -/
theorem toReal_volume_biUnion_cylinder_Icc_le {a : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {l r : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    (volume (⋃ i ∈ Finset.Icc l r, cylinder (Function.update a (k + 1) i) (k + 1))).toReal ≤
      (2 / (l : ℝ)) *
        ∏ j ∈ Finset.range k, (2 : ℝ) / ((a (j + 1) : ℝ) * ((a (j + 1) : ℝ) + 1)) := by
  obtain ⟨u, v, _, huv, _, hsub, hlen⟩ := exists_Icc_superset_biUnion_cylinder_Icc k ha hl hlr
  have hvol :
      (volume (⋃ i ∈ Finset.Icc l r, cylinder (Function.update a (k + 1) i) (k + 1))).toReal ≤
        (volume (Set.Icc u v)).toReal :=
    ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le)] at hvol
  exact hvol.trans hlen

/-- Sharpness witness: when `k = 0` and `l = 1` (`1 ≤ r`), the point `1` lies in
`⋃ i ∈ Finset.Icc 1 r, cylinder (Function.update a 1 i) 1`, so no half-open interval `Set.Ico u v`
with `v ≤ 1` can contain the union. -/
theorem not_exists_Ico_superset_biUnion_cylinder_Icc_of_zero_one (a : ℕ → ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    ¬ ∃ u v : ℝ, v ≤ 1 ∧
      (⋃ i ∈ Finset.Icc 1 r, cylinder (Function.update a 1 i) 1) ⊆ Set.Ico u v := by
  rintro ⟨u, v, hv1, hsub⟩
  have h1_mem : (1 : ℝ) ∈ ⋃ i ∈ Finset.Icc 1 r, cylinder (Function.update a 1 i) 1 := by
    refine mem_iUnion₂.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩, ?_⟩
    rw [cylinder_one, Function.update_self]
    norm_num
  have h1_lt : (1 : ℝ) < v := (hsub h1_mem).2
  linarith

end KraaikampIosifescuBounds

end GenContFract
