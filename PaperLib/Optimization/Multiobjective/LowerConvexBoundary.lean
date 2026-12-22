module

public import PaperLib.Optimization.Multiobjective.BiobjectiveGeometry

/-!
# Piecewise-Linear Lower Convex Boundary and Weighted-Sum Classification

This module builds the lower convex boundary geometry for sorted finite extreme supported
nondominated sets `e : Fin r → Fin 2 → ℝ` in `Fin 2 → ℝ`:

- **Weighted-sum monotonicity and minimizer classification**: strict antitonicity to the left of a
  slope (`weighted_sum_strictAnti_left`), strict monotonicity to the right
  (`weighted_sum_strictMono_right`), and full characterization of positive weighted-sum minimizers
  as either a unique extreme point or a closed edge (`weighted_sum_minimizer_classification`).
- **Piecewise-linear lower convex boundary `lowerBoundarySet`**: definition, singleton and
  segment-union characterizations, convex hull containment, decomposition into corners and disjoint
  open edges, lower-hull chord-normal optimality (`isMinOn_chordNormal_convexHull_add_nonneg`), and
  projection onto `lowerBoundarySet` (`exists_mem_lowerBoundarySet_le_of_mem_convexHull`).
- **Chord-slope dominance and disjointness**: coordinate injectivity along `lowerBoundarySet`,
  left/right/facet chord-slope comparisons (`edgeSlope_gt_of_mem_lowerBoundarySet_left`,
  `edgeSlope_lt_of_mem_lowerBoundarySet_right`, `edgeSlope_eq_of_mem_lowerBoundarySet_segment`), and
  open-edge disjointness.
- **Concrete planar witnesses and sharpness**: worked four-point sorted slope witness and sharpness
  of strict improvement in dichotomic splitting.

## Main declarations

- `Multiobjective.weighted_sum_strictAnti_left`, `Multiobjective.weighted_sum_strictMono_right`,
  `Multiobjective.weighted_sum_minimizer_classification`.
- `Multiobjective.lowerBoundarySet`, `Multiobjective.lowerBoundarySet_def`,
  `Multiobjective.lowerBoundarySet_one`, `Multiobjective.mem_lowerBoundarySet_iff_of_two_le`,
  `Multiobjective.mem_lowerBoundarySet_self`, `Multiobjective.lowerBoundarySet_subset_convexHull`,
  `Multiobjective.lowerBoundarySet_eq_range_union_openSegment`.
- `Multiobjective.isMinOn_chordNormal_convexHull_add_nonneg`,
  `Multiobjective.exists_mem_lowerBoundarySet_le_of_mem_convexHull`,
  `Multiobjective.mem_segment_of_mem_lowerBoundarySet_between`,
  `Multiobjective.fst_bounds_of_mem_lowerBoundarySet`, `Multiobjective.lowerBoundarySet_fst_inj`,
  `Multiobjective.edgeSlope_gt_of_mem_lowerBoundarySet_left`,
  `Multiobjective.edgeSlope_lt_of_mem_lowerBoundarySet_right`,
  `Multiobjective.edgeSlope_eq_of_mem_lowerBoundarySet_segment`.
- `Multiobjective.fst_bounds_of_mem_openSegment`, `Multiobjective.disjoint_range_openSegment`,
  `Multiobjective.disjoint_openSegment_of_ne`, `Multiobjective.esnFourPointSet_sorted_witness`,
  `Multiobjective.lowerBoundarySet_twoPoint_sharpness_witness`.

## References

* Fabian Chlumsky-Harttmann, Marie Schmidt, Anita Schöbel, *Approaches for Biobjective Integer
  Linear Robust Optimization*, arXiv:2311.01883 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Multiobjective

open scoped Pointwise

/-! ### Weighted-sum monotonicity and minimizer classification -/

section WeightedSumClassification

private lemma exists_rep_of_mem_hull {Y : Set (Fin 2 → ℝ)} {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d})
    {y : Fin 2 → ℝ} (hy : y ∈ Y) :
    ∃ (α : Fin r → ℝ) (d : Fin 2 → ℝ),
      (∀ k, 0 ≤ α k) ∧ ∑ k, α k = 1 ∧ 0 ≤ d ∧ ∑ k, α k • e k + d = y := by
  obtain ⟨u, hu, d, hd, rfl⟩ := hHull hy
  rw [← he_range] at hu
  obtain ⟨α, hα₀, hα₁, rfl⟩ := mem_convexHull_range_iff_exists_fin.mp hu
  exact ⟨α, d, hα₀, hα₁, hd, rfl⟩

/-- For positive weights `lam` with `lam 0 / lam 1 ≤ edgeSlope (e j) (e (j + 1))` along a sorted
subset `e` of `extremeSupportedNondominatedSet Y`, the weighted objective `∑ i, lam i * e k i` is
strictly decreasing in `k` over `0 ≤ k ≤ j`. -/
theorem weighted_sum_strictAnti_left {Y : Set (Fin 2 → ℝ)} {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {lam : Fin 2 → ℝ} (hlam1 : 0 < lam 1)
    {j : ℕ} (hj : j + 1 < r)
    (hslope : lam 0 / lam 1 ≤ edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)) :
    ∀ {a b : ℕ} (hb : b ≤ j) (hab : a < b),
      ∑ i, lam i * e ⟨b, by omega⟩ i < ∑ i, lam i * e ⟨a, by omega⟩ i := by
  intro a b
  induction b generalizing a with
  | zero => intro _ hab; omega
  | succ m ih =>
    intro hm hab
    have hstep_slope : lam 0 / lam 1 < edgeSlope (e ⟨m, by omega⟩) (e ⟨m + 1, by omega⟩) :=
      lt_of_le_of_lt hslope (edgeSlope_strictAnti he_sub he_mono (show m < j by omega) hj)
    have hpos : 0 < lam 1 * (e ⟨m + 1, by omega⟩ 0 - e ⟨m, by omega⟩ 0) :=
      mul_pos hlam1 (sub_pos.mpr (he_mono (show (⟨m, by omega⟩ : Fin r) < ⟨m + 1, by omega⟩ from
        Nat.lt_succ_self m)))
    have hdiff : ∑ i, lam i * e ⟨m + 1, by omega⟩ i - ∑ i, lam i * e ⟨m, by omega⟩ i < 0 := by
      rw [weighted_diff_eq_slope_diff e lam (by omega) hlam1.ne'
        (he_mono (show (⟨m, by omega⟩ : Fin r) < ⟨m + 1, by omega⟩ from Nat.lt_succ_self m)).ne']
      exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hstep_slope)
    have hstep : ∑ i, lam i * e ⟨m + 1, by omega⟩ i < ∑ i, lam i * e ⟨m, by omega⟩ i :=
      sub_neg.mp hdiff
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with h_eq | hlt
    · subst h_eq
      exact hstep
    · exact hstep.trans (ih (by omega) hlt)

/-- For positive weights `lam` with `edgeSlope (e j) (e (j + 1)) ≤ lam 0 / lam 1` along a sorted
subset `e` of `extremeSupportedNondominatedSet Y`, the weighted objective `∑ i, lam i * e k i` is
strictly increasing in `k` over `j + 1 ≤ k < r`. -/
theorem weighted_sum_strictMono_right {Y : Set (Fin 2 → ℝ)} {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {lam : Fin 2 → ℝ} (hlam1 : 0 < lam 1)
    {j : ℕ} (hj : j + 1 < r)
    (hslope : edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ≤ lam 0 / lam 1) :
    ∀ {a b : ℕ} (_ha : j + 1 ≤ a) (hb : b < r) (hab : a < b),
      ∑ i, lam i * e ⟨a, by omega⟩ i < ∑ i, lam i * e ⟨b, hb⟩ i := by
  intro a b
  induction b generalizing a with
  | zero => intro _ _ hab; omega
  | succ m ih =>
    intro ha hm hab
    have hstep_slope : edgeSlope (e ⟨m, by omega⟩) (e ⟨m + 1, hm⟩) < lam 0 / lam 1 :=
      lt_of_lt_of_le (edgeSlope_strictAnti he_sub he_mono (show j < m by omega) hm) hslope
    have hpos : 0 < lam 1 * (e ⟨m + 1, hm⟩ 0 - e ⟨m, by omega⟩ 0) :=
      mul_pos hlam1 (sub_pos.mpr (he_mono (show (⟨m, by omega⟩ : Fin r) < ⟨m + 1, hm⟩ from
        Nat.lt_succ_self m)))
    have hdiff : 0 < ∑ i, lam i * e ⟨m + 1, hm⟩ i - ∑ i, lam i * e ⟨m, by omega⟩ i := by
      rw [weighted_diff_eq_slope_diff e lam hm hlam1.ne'
        (he_mono (show (⟨m, by omega⟩ : Fin r) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)).ne']
      exact mul_pos hpos (sub_pos.mpr hstep_slope)
    have hstep : ∑ i, lam i * e ⟨m, by omega⟩ i < ∑ i, lam i * e ⟨m + 1, hm⟩ i :=
      sub_pos.mp hdiff
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with h_eq | hlt
    · subst h_eq
      exact hstep
    · exact (ih ha (by omega) hlt).trans hstep

/-- **Weighted-sum minimizer classification**: for any strictly positive `lam : Fin 2 → ℝ`,
`∑ i, lam i * z i` attains its minimum on `Y` at some `e kStar` in `Set.range e`. Moreover:
1. If `lam 0 / lam 1` equals none of the edge slopes, `e kStar` is the unique minimizer over `Y`.
2. If `lam 0 / lam 1 = edgeSlope (e ⟨j, _⟩) (e ⟨j + 1, _⟩)`, then `e ⟨j, _⟩` and `e ⟨j + 1, _⟩`
both minimize `∑ i, lam i * z i` over `Y`, and every minimizer `y ∈ Y` lies in
`segment ℝ (e ⟨j, _⟩) (e ⟨j + 1, _⟩)`. -/
theorem weighted_sum_minimizer_classification {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 0 < r)
    {e : Fin r → Fin 2 → ℝ} (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d})
    {lam : Fin 2 → ℝ} (hlam : ∀ i, 0 < lam i) :
    (∃ kStar : Fin r, IsMinOn (fun z ↦ ∑ i, lam i * z i) Y (e kStar)) ∧
    ((∀ (j : ℕ) (hj : j + 1 < r),
        lam 0 / lam 1 ≠ edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)) →
      ∃ kStar : Fin r, IsMinOn (fun z ↦ ∑ i, lam i * z i) Y (e kStar) ∧
        ∀ y ∈ Y, ∑ i, lam i * y i ≤ ∑ i, lam i * e kStar i → y = e kStar) ∧
    (∀ (j : ℕ) (hj : j + 1 < r),
      lam 0 / lam 1 = edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) →
        IsMinOn (fun z ↦ ∑ i, lam i * z i) Y (e ⟨j, by omega⟩) ∧
        IsMinOn (fun z ↦ ∑ i, lam i * z i) Y (e ⟨j + 1, hj⟩) ∧
        ∀ y ∈ Y, ∑ i, lam i * y i ≤ ∑ i, lam i * e ⟨j, by omega⟩ i →
          y ∈ segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)) := by
  have he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y := he_range.subset
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let φ : Fin r → ℝ := fun k ↦ ∑ i, lam i * e k i
  obtain ⟨kMin, -, hkMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin r)) φ
    Finset.univ_nonempty
  have hmin_of_fin : ∀ kStar : Fin r, (∀ k : Fin r, φ kStar ≤ φ k) →
      IsMinOn (fun z ↦ ∑ i, lam i * z i) Y (e kStar) := by
    intro kStar hkStar y hy
    obtain ⟨α, d, hα₀, hα₁, hd, rfl⟩ := exists_rep_of_mem_hull he_range hHull hy
    have hd_nn : 0 ≤ ∑ i, lam i * d i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i).le (hd i)
    calc ∑ i, lam i * e kStar i
        = ∑ k : Fin r, α k * φ kStar := by rw [← Finset.sum_mul, hα₁, one_mul]
      _ ≤ ∑ k : Fin r, α k * φ k := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hkStar k) (hα₀ k)
      _ = ∑ i, lam i * (∑ k : Fin r, α k • e k) i := by
          simp only [φ, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ i, lam i * (∑ k : Fin r, α k • e k + d) i := by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          linarith
  have hkMin_Y : IsMinOn (fun z ↦ ∑ i, lam i * z i) Y (e kMin) :=
    hmin_of_fin kMin fun k ↦ hkMin k (Finset.mem_univ k)
  have hlam1_pos : 0 < lam 1 := hlam 1
  have hstrict_of_unique : ∀ kStar : Fin r, (∀ k : Fin r, k ≠ kStar → φ kStar < φ k) →
      ∀ y ∈ Y, ∑ i, lam i * y i ≤ φ kStar → y = e kStar := by
    intro kStar huniq y hy hle
    obtain ⟨α, d, hα₀, hα₁, hd, rfl⟩ := exists_rep_of_mem_hull he_range hHull hy
    have hsum_id : ∑ k : Fin r, α k * (φ k - φ kStar) + ∑ i, lam i * d i =
        ∑ i, lam i * (∑ k : Fin r, α k • e k + d) i - φ kStar := by
      have h1 : ∑ i, lam i * (∑ k : Fin r, α k • e k + d) i =
          ∑ k : Fin r, α k * φ k + ∑ i, lam i * d i := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, φ, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ k : Fin r, α k * (φ k - φ kStar) = ∑ k : Fin r, α k * φ k - φ kStar := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα₁, one_mul]
      linarith
    have hterm_nn : ∀ k : Fin r, 0 ≤ α k * (φ k - φ kStar) := fun k ↦ by
      by_cases hk : k = kStar
      · subst hk; simp
      · exact mul_nonneg (hα₀ k) (sub_nonneg.mpr (huniq k hk).le)
    have hd_nn : ∀ i : Fin 2, 0 ≤ lam i * d i := fun i ↦ mul_nonneg (hlam i).le (hd i)
    have hsum_nonneg_d : 0 ≤ ∑ i, lam i * d i := Finset.sum_nonneg fun i _ ↦ hd_nn i
    have hsum_nonneg_t : 0 ≤ ∑ k : Fin r, α k * (φ k - φ kStar) :=
      Finset.sum_nonneg fun k _ ↦ hterm_nn k
    have hd_zero : ∀ i : Fin 2, d i = 0 := fun i ↦ by
      have hi0 : lam i * d i = 0 := le_antisymm
        (by linarith [Finset.single_le_sum (fun m _ ↦ hd_nn m) (Finset.mem_univ i)])
        (hd_nn i)
      exact (mul_eq_zero.mp hi0).resolve_left (hlam i).ne'
    have hα_zero : ∀ k : Fin r, k ≠ kStar → α k = 0 := fun k hk ↦ by
      have hk0 : α k * (φ k - φ kStar) = 0 := le_antisymm
        (by linarith [Finset.single_le_sum (fun m _ ↦ hterm_nn m) (Finset.mem_univ k)])
        (hterm_nn k)
      exact (mul_eq_zero.mp hk0).resolve_right (sub_pos.mpr (huniq k hk)).ne'
    have hα_one : α kStar = 1 := by
      rw [← hα₁, Finset.sum_eq_single kStar (fun k _ hk ↦ hα_zero k hk)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hdeq : d = 0 := funext hd_zero
    rw [hdeq, add_zero, Finset.sum_eq_single kStar (fun k _ hk ↦ by rw [hα_zero k hk, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ _) h), hα_one, one_smul]
  have htwo_min_contra : ∀ (a b : ℕ) (hb : b < r) (hab : a < b), φ ⟨a, by omega⟩ = φ ⟨b, hb⟩ →
      (∀ (j : ℕ) (hj : j + 1 < r),
        lam 0 / lam 1 ≠ edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)) →
      (∀ k : Fin r, φ ⟨a, by omega⟩ ≤ φ k) → (∀ k : Fin r, φ ⟨b, hb⟩ ≤ φ k) → False := by
    intro a b hb hab heq hne hmin_a hmin_b
    have ha1 : a + 1 < r := by omega
    have hb1_lt : b - 1 + 1 < r := by omega
    have hdiff_r : 0 ≤ φ ⟨a + 1, ha1⟩ - φ ⟨a, by omega⟩ :=
      sub_nonneg.mpr (hmin_a ⟨a + 1, ha1⟩)
    have hdiff_l : φ ⟨(b - 1) + 1, hb1_lt⟩ - φ ⟨b - 1, by omega⟩ ≤ 0 := by
      have hb_eq : (⟨(b - 1) + 1, hb1_lt⟩ : Fin r) = ⟨b, hb⟩ := Fin.ext (by dsimp; omega)
      rw [hb_eq]
      exact sub_nonpos.mpr (hmin_b ⟨b - 1, by omega⟩)
    rw [weighted_diff_eq_slope_diff e lam ha1 hlam1_pos.ne'
      (he_mono (show (⟨a, by omega⟩ : Fin r) < ⟨a + 1, ha1⟩ from Nat.lt_succ_self a)).ne']
      at hdiff_r
    rw [weighted_diff_eq_slope_diff e lam hb1_lt hlam1_pos.ne'
      (he_mono (show (⟨b - 1, by omega⟩ : Fin r) < ⟨(b - 1) + 1, hb1_lt⟩ from
        Nat.lt_succ_self (b - 1))).ne'] at hdiff_l
    have hpos1 : 0 < lam 1 * (e ⟨a + 1, ha1⟩ 0 - e ⟨a, by omega⟩ 0) :=
      mul_pos hlam1_pos (sub_pos.mpr (he_mono (show (⟨a, by omega⟩ : Fin r) < ⟨a + 1, ha1⟩ from
        Nat.lt_succ_self a)))
    have hpos2 : 0 < lam 1 * (e ⟨(b - 1) + 1, hb1_lt⟩ 0 - e ⟨b - 1, by omega⟩ 0) :=
      mul_pos hlam1_pos (sub_pos.mpr (he_mono (show (⟨b - 1, by omega⟩ : Fin r) <
        ⟨(b - 1) + 1, hb1_lt⟩ from Nat.lt_succ_self (b - 1))))
    have hs1 : edgeSlope (e ⟨a, by omega⟩) (e ⟨a + 1, ha1⟩) ≤ lam 0 / lam 1 :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff_r hpos1)
    have hs2 : lam 0 / lam 1 ≤
        edgeSlope (e ⟨b - 1, by omega⟩) (e ⟨(b - 1) + 1, hb1_lt⟩) :=
      sub_nonpos.mp (nonpos_of_mul_nonpos_right hdiff_l hpos2)
    rcases eq_or_lt_of_le (show a ≤ b - 1 by omega) with h_eq | h_lt
    · have hba1 : (⟨b - 1, by omega⟩ : Fin r) = ⟨a, by omega⟩ := Fin.ext h_eq.symm
      have hba2 : (⟨(b - 1) + 1, hb1_lt⟩ : Fin r) = ⟨a + 1, ha1⟩ := Fin.ext (by dsimp; omega)
      simp only [hba1, hba2] at hs2
      exact hne a ha1 (le_antisymm hs2 hs1)
    · have hs_lt := edgeSlope_strictAnti he_sub he_mono h_lt hb1_lt
      linarith
  refine ⟨⟨kMin, hkMin_Y⟩, ?_, ?_⟩
  · intro hne
    refine ⟨kMin, hkMin_Y, hstrict_of_unique kMin fun k hk ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hk_eq : φ k = φ kMin := le_antisymm hnot (hkMin k (Finset.mem_univ k))
    rcases lt_or_gt_of_ne (fun h ↦ hk (Fin.ext h)) with hlt | hgt
    · exact htwo_min_contra k.val kMin.val kMin.isLt hlt hk_eq hne
        (fun m ↦ hk_eq.symm ▸ hkMin m (Finset.mem_univ m))
        (fun m ↦ hkMin m (Finset.mem_univ m))
    · exact htwo_min_contra kMin.val k.val k.isLt hgt hk_eq.symm hne
        (fun m ↦ hkMin m (Finset.mem_univ m))
        (fun m ↦ hk_eq ▸ hkMin m (Finset.mem_univ m))
  · intro j hj hrho
    let j0 : Fin r := ⟨j, by omega⟩
    let j1 : Fin r := ⟨j + 1, hj⟩
    have h_eq : φ j1 = φ j0 := by
      have hd := weighted_diff_eq_slope_diff e lam hj hlam1_pos.ne'
        (he_mono (show j0 < j1 from Nat.lt_succ_self j)).ne'
      rw [hrho, sub_self, mul_zero] at hd
      exact sub_eq_zero.mp hd
    have h_all : ∀ k : Fin r, φ j0 ≤ φ k ∧ (k ≠ j0 → k ≠ j1 → φ j0 < φ k) := fun k ↦ by
      by_cases hkj : k.val ≤ j
      · rcases eq_or_lt_of_le hkj with h_eq0 | hlt
        · have hk_eq : k = j0 := Fin.ext h_eq0
          rw [hk_eq]
          exact ⟨le_rfl, fun hne0 _ ↦ absurd rfl hne0⟩
        · have hlt' := weighted_sum_strictAnti_left he_sub he_mono hlam1_pos hj hrho.le
            (show j ≤ j from le_rfl) hlt
          exact ⟨hlt'.le, fun _ _ ↦ hlt'⟩
      · have hkj1 : j + 1 ≤ k.val := by omega
        rcases eq_or_lt_of_le hkj1 with h_eq1 | hlt
        · have hk_eq : k = j1 := Fin.ext h_eq1.symm
          rw [hk_eq, h_eq]
          exact ⟨le_rfl, fun _ hne1 ↦ absurd rfl hne1⟩
        · have hlt' := weighted_sum_strictMono_right he_sub he_mono hlam1_pos hj hrho.ge
            (show j + 1 ≤ j + 1 from le_rfl) k.isLt hlt
          rw [← h_eq]
          exact ⟨hlt'.le, fun _ _ ↦ hlt'⟩
    refine ⟨hmin_of_fin j0 (fun k ↦ (h_all k).1),
      hmin_of_fin j1 (fun k ↦ h_eq.le.trans (h_all k).1), fun y hy hle ↦ ?_⟩
    obtain ⟨α, d, hα₀, hα₁, hd, rfl⟩ := exists_rep_of_mem_hull he_range hHull hy
    have hsum_id : ∑ k : Fin r, α k * (φ k - φ j0) + ∑ i, lam i * d i =
        ∑ i, lam i * (∑ k : Fin r, α k • e k + d) i - φ j0 := by
      have h1 : ∑ i, lam i * (∑ k : Fin r, α k • e k + d) i =
          ∑ k : Fin r, α k * φ k + ∑ i, lam i * d i := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, φ, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ k : Fin r, α k * (φ k - φ j0) = ∑ k : Fin r, α k * φ k - φ j0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα₁, one_mul]
      linarith
    have hterm_nn : ∀ k : Fin r, 0 ≤ α k * (φ k - φ j0) := fun k ↦
      mul_nonneg (hα₀ k) (sub_nonneg.mpr (h_all k).1)
    have hd_nn : ∀ i : Fin 2, 0 ≤ lam i * d i := fun i ↦ mul_nonneg (hlam i).le (hd i)
    have hsum_nonneg_d : 0 ≤ ∑ i, lam i * d i := Finset.sum_nonneg fun i _ ↦ hd_nn i
    have hsum_nonneg_t : 0 ≤ ∑ k : Fin r, α k * (φ k - φ j0) :=
      Finset.sum_nonneg fun k _ ↦ hterm_nn k
    have hd_zero : ∀ i : Fin 2, d i = 0 := fun i ↦ by
      have hi0 : lam i * d i = 0 := le_antisymm
        (by linarith [Finset.single_le_sum (fun m _ ↦ hd_nn m) (Finset.mem_univ i)])
        (hd_nn i)
      exact (mul_eq_zero.mp hi0).resolve_left (hlam i).ne'
    have hα_zero : ∀ k : Fin r, k ≠ j0 → k ≠ j1 → α k = 0 := fun k hk0 hk1 ↦ by
      have hkt : α k * (φ k - φ j0) = 0 := le_antisymm
        (by linarith [Finset.single_le_sum (fun m _ ↦ hterm_nn m) (Finset.mem_univ k)])
        (hterm_nn k)
      exact (mul_eq_zero.mp hkt).resolve_right (sub_pos.mpr ((h_all k).2 hk0 hk1)).ne'
    have hdeq : d = 0 := funext hd_zero
    have hj01_ne : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
    have hsum_pair : ∑ k : Fin r, α k • e k = α j0 • e j0 + α j1 • e j1 := by
      have heq_s : ∑ k : Fin r, α k • e k = ∑ k ∈ ({j0, j1} : Finset (Fin r)), α k • e k := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hα_zero k hk.1 hk.2, zero_smul]
      rw [heq_s, Finset.sum_pair hj01_ne]
    have hα_sum2 : α j0 + α j1 = 1 := by
      have heq_s : ∑ k : Fin r, α k = ∑ k ∈ ({j0, j1} : Finset (Fin r)), α k := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hα_zero k hk.1 hk.2
      rw [heq_s, Finset.sum_pair hj01_ne] at hα₁
      exact hα₁
    rw [hdeq, add_zero, hsum_pair, segment_eq_image]
    refine ⟨α j1, ⟨hα₀ j1, by linarith [hα₀ j0]⟩, ?_⟩
    have hsub : 1 - α j1 = α j0 := by linarith
    dsimp only
    rw [hsub]

end WeightedSumClassification

/-! ### Piecewise-linear lower boundary and chord-slope comparisons -/

section LowerBoundary

/-- Piecewise-linear lower convex boundary determined by a sorted family `e : Fin r → Fin 2 → ℝ`:
the singleton `{e 0}` when `r = 1`, and the union of closed segments
`⋃ j : Fin (r - 1), segment ℝ (e ⟨j.1, _⟩) (e ⟨j.1 + 1, _⟩)` when `2 ≤ r`. -/
@[expose] def lowerBoundarySet {r : ℕ} (e : Fin r → Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  (⋃ j : Fin (r - 1), segment ℝ (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩)) ∪
    if hr : r = 1 then {e ⟨0, hr ▸ Nat.one_pos⟩} else ∅

/-- Definitional equality for `Multiobjective.lowerBoundarySet`. -/
theorem lowerBoundarySet_def {r : ℕ} (e : Fin r → Fin 2 → ℝ) :
    lowerBoundarySet e =
      (⋃ j : Fin (r - 1), segment ℝ (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩)) ∪
        if hr : r = 1 then {e ⟨0, hr ▸ Nat.one_pos⟩} else ∅ := rfl

/-- When `r = 1`, `lowerBoundarySet e = {e 0}`. -/
@[simp]
theorem lowerBoundarySet_one (e : Fin 1 → Fin 2 → ℝ) : lowerBoundarySet e = {e 0} := by
  simp [lowerBoundarySet_def]

/-- When `2 ≤ r`, `lowerBoundarySet e` is the union of consecutive segments
`segment ℝ (e j) (e (j + 1))`. -/
theorem mem_lowerBoundarySet_iff_of_two_le {r : ℕ} (hr : 2 ≤ r) {e : Fin r → Fin 2 → ℝ}
    {y : Fin 2 → ℝ} :
    y ∈ lowerBoundarySet e ↔
      ∃ j : ℕ, ∃ hj : j + 1 < r, y ∈ segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) := by
  have hr1 : r ≠ 1 := by omega
  simp only [lowerBoundarySet_def, hr1, ↓reduceDIte, Set.union_empty, Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, by omega, hj⟩, fun ⟨j, hj, hmem⟩ ↦ ⟨⟨j, by omega⟩, hmem⟩⟩

/-- Every corner `e k` belongs to `lowerBoundarySet e`. -/
theorem mem_lowerBoundarySet_self {r : ℕ} (e : Fin r → Fin 2 → ℝ) (k : Fin r) :
    e k ∈ lowerBoundarySet e := by
  by_cases hr1 : r = 1
  · subst hr1
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    simp
  · have hr2 : 2 ≤ r := by have := k.isLt; omega
    rw [mem_lowerBoundarySet_iff_of_two_le hr2]
    by_cases hk : k.val + 1 < r
    · exact ⟨k.val, hk, left_mem_segment ℝ _ _⟩
    · have hk_eq : k = ⟨(r - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      exact ⟨r - 2, by omega, right_mem_segment ℝ _ _⟩

/-- Every point of `lowerBoundarySet e` lies in `convexHull ℝ (Set.range e)`. -/
theorem lowerBoundarySet_subset_convexHull {r : ℕ} (e : Fin r → Fin 2 → ℝ) :
    lowerBoundarySet e ⊆ convexHull ℝ (Set.range e) := by
  by_cases hr0 : r = 0
  · subst hr0
    intro y hy
    simp [lowerBoundarySet_def] at hy
  · by_cases hr1 : r = 1
    · subst hr1
      intro y hy
      rw [lowerBoundarySet_one, Set.mem_singleton_iff] at hy
      subst hy
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · have hr2 : 2 ≤ r := by omega
      intro y hy
      rw [mem_lowerBoundarySet_iff_of_two_le hr2] at hy
      obtain ⟨j, hj, hy_seg⟩ := hy
      have hseg : segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ⊆ convexHull ℝ (Set.range e) :=
        segment_subset_convexHull ⟨⟨j, by omega⟩, rfl⟩ ⟨⟨j + 1, hj⟩, rfl⟩
      exact hseg hy_seg

/-- Decomposition of `lowerBoundarySet e` into `Set.range e` and the union of open edge segments
when `2 ≤ r`. -/
theorem lowerBoundarySet_eq_range_union_openSegment {r : ℕ} (hr : 2 ≤ r) (e : Fin r → Fin 2 → ℝ) :
    lowerBoundarySet e = Set.range e ∪
      ⋃ j : Fin (r - 1), openSegment ℝ (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩) := by
  ext y
  rw [mem_lowerBoundarySet_iff_of_two_le hr]
  simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj, hy⟩
    rw [segment_eq_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inl ⟨⟨j, by omega⟩, by simp⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact Or.inl ⟨⟨j + 1, hj⟩, by simp⟩
      · refine Or.inr ⟨⟨j, by omega⟩, ?_⟩
        rw [openSegment_eq_image]
        exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · rintro (⟨k, rfl⟩ | ⟨j, hy⟩)
    · rw [← mem_lowerBoundarySet_iff_of_two_le hr]
      exact mem_lowerBoundarySet_self e k
    · exact ⟨j.val, by omega, openSegment_subset_segment _ _ _ hy⟩

/-- Every point `w` of `lowerBoundarySet e` (for sorted ESN `e` with `2 ≤ r`) minimizes the
strictly positive functional `chordNormal (e j) (e (j+1))` over `convexHull ℝ (Set.range e) +
{d | 0 ≤ d}` when `w ∈ segment ℝ (e j) (e (j+1))`. -/
theorem isMinOn_chordNormal_convexHull_add_nonneg {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d})
    {j : ℕ} (hj : j + 1 < r) {w : Fin 2 → ℝ}
    (hw : w ∈ segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)) :
    (∀ i, 0 < chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) i) ∧
    IsMinOn (fun z ↦ ∑ i, chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) i * z i)
      (convexHull ℝ (Set.range e) + {d : Fin 2 → ℝ | 0 ≤ d}) w := by
  have he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y := he_range.subset
  have he_pf : ∀ k, e k ∈ paretoFrontSet Y := fun k ↦
    extremeSupportedNondominatedSet_subset_paretoFrontSet Y (he_sub ⟨k, rfl⟩)
  have he_anti : StrictAnti (fun k ↦ e k 1) := strictAnti_snd_of_strictMono_fst he_pf he_mono
  let lam := chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)
  have h0 : e ⟨j, by omega⟩ 0 < e ⟨j + 1, hj⟩ 0 :=
    he_mono (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
  have h1 : e ⟨j + 1, hj⟩ 1 < e ⟨j, by omega⟩ 1 :=
    he_anti (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
  have hlam : ∀ i, 0 < lam i := chordNormal_pos h0 h1
  have hclass := (weighted_sum_minimizer_classification (by omega) he_range he_mono hHull hlam).2.2
    j hj (chordNormal_ratio_eq_edgeSlope _ _).symm
  have hw_dot : ∑ i, lam i * w i = ∑ i, lam i * e ⟨j, by omega⟩ i := by
    rw [segment_eq_image] at hw
    obtain ⟨t, -, rfl⟩ := hw
    exact chordNormal_dot_convex_comb (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) t
  refine ⟨hlam, ?_⟩
  rintro z ⟨u, hu, d, hd, rfl⟩
  dsimp only [Set.mem_ofPred_eq]
  change ∑ i, lam i * w i ≤ ∑ i, lam i * (u + d) i
  rw [hw_dot]
  obtain ⟨α, hα₀, hα₁, rfl⟩ := mem_convexHull_range_iff_exists_fin.mp hu
  have hd_nn : 0 ≤ ∑ i, lam i * d i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i).le (hd i)
  have he_le : ∀ k : Fin r, ∑ i, lam i * e ⟨j, by omega⟩ i ≤ ∑ i, lam i * e k i := fun k ↦
    hclass.1 (extremeSupportedNondominatedSet_subset Y (he_sub ⟨k, rfl⟩))
  calc ∑ i, lam i * e ⟨j, by omega⟩ i
      = ∑ k : Fin r, α k * (∑ i, lam i * e ⟨j, by omega⟩ i) := by
        rw [← Finset.sum_mul, hα₁, one_mul]
    _ ≤ ∑ k : Fin r, α k * (∑ i, lam i * e k i) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (he_le k) (hα₀ k)
    _ = ∑ i, lam i * (∑ k : Fin r, α k • e k) i := by
        simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ i, lam i * (∑ k : Fin r, α k • e k + d) i := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        linarith

/-- Any `u ∈ convexHull ℝ (Set.range e)` is weakly dominated by some point `w ∈ lowerBoundarySet e`
having the same first coordinate `w 0 = u 0` (when `e` is sorted ESN with `1 ≤ r`). -/
theorem exists_mem_lowerBoundarySet_le_of_mem_convexHull {Y : Set (Fin 2 → ℝ)} {r : ℕ}
    (hr : 0 < r) {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d})
    {u : Fin 2 → ℝ} (hu : u ∈ convexHull ℝ (Set.range e)) :
    ∃ w ∈ lowerBoundarySet e, w ≤ u ∧ w 0 = u 0 := by
  obtain ⟨α, hα₀, hα₁, rfl⟩ := mem_convexHull_range_iff_exists_fin.mp hu
  by_cases hr1 : r = 1
  · subst hr1
    have hα0 : α 0 = 1 := by simpa using hα₁
    refine ⟨e 0, mem_lowerBoundarySet_self e 0, ?_, ?_⟩ <;> simp [hα0]
  · have hr2 : 2 ≤ r := by omega
    have hu0_ge : e ⟨0, hr⟩ 0 ≤ (∑ k : Fin r, α k • e k) 0 := by
      calc e ⟨0, hr⟩ 0 = ∑ k : Fin r, α k * e ⟨0, hr⟩ 0 := by rw [← Finset.sum_mul, hα₁, one_mul]
        _ ≤ ∑ k : Fin r, α k * e k 0 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (he_mono.monotone (Nat.zero_le k.val)) (hα₀ k)
        _ = (∑ k : Fin r, α k • e k) 0 := by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hu0_le : (∑ k : Fin r, α k • e k) 0 ≤ e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 0 := by
      calc (∑ k : Fin r, α k • e k) 0 = ∑ k : Fin r, α k * e k 0 := by
            simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ ≤ ∑ k : Fin r, α k * e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 0 :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (he_mono.monotone (Nat.le_pred_of_lt k.isLt)) (hα₀ k)
        _ = e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 0 := by rw [← Finset.sum_mul, hα₁, one_mul]
    let u₀ : ℝ := (∑ k : Fin r, α k • e k) 0
    let S : Finset (Fin r) := Finset.univ.filter fun k : Fin r ↦ e k 0 ≤ u₀
    have hS_ne : S.Nonempty := ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_ge⟩⟩
    let k₀ : Fin r := S.max' hS_ne
    have hk₀_le : e k₀ 0 ≤ u₀ := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have hj_aux : ∃ (j : ℕ) (hj : j + 1 < r), e ⟨j, by omega⟩ 0 ≤ u₀ ∧ u₀ ≤ e ⟨j + 1, hj⟩ 0 := by
      by_cases hk_last : k₀.val + 1 < r
      · refine ⟨k₀.val, hk_last, hk₀_le, ?_⟩
        by_contra hnot; push Not at hnot
        have hmem : (⟨k₀.val + 1, hk_last⟩ : Fin r) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.le⟩
        have hle : (⟨k₀.val + 1, hk_last⟩ : Fin r) ≤ k₀ := Finset.le_max' S _ hmem
        have : k₀.val + 1 ≤ k₀.val := hle
        omega
      · have hk_eq : k₀ = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        have hu0_eq : u₀ = e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 0 :=
          le_antisymm hu0_le (hk_eq ▸ hk₀_le)
        have heq : (⟨(r - 2) + 1, by omega⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ :=
          Fin.ext (by dsimp; omega)
        refine ⟨r - 2, by omega, ?_, ?_⟩
        · rw [hu0_eq]
          exact (he_mono (show (⟨r - 2, by omega⟩ : Fin r) <
            ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ from by exact Fin.mk_lt_mk.mpr (by omega))).le
        · rw [heq]
          exact hu0_eq.le
    obtain ⟨j, hj, hle_j, hle_j1⟩ := hj_aux
    let j0 : Fin r := ⟨j, by omega⟩
    let j1 : Fin r := ⟨j + 1, hj⟩
    have hj01 : e j0 0 < e j1 0 := he_mono (show j0 < j1 from Nat.lt_succ_self j)
    let t : ℝ := (u₀ - e j0 0) / (e j1 0 - e j0 0)
    have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle_j) (sub_pos.mpr hj01).le
    have ht_le_one : t ≤ 1 := (div_le_one (sub_pos.mpr hj01)).mpr (by linarith)
    let w : Fin 2 → ℝ := (1 - t) • e j0 + t • e j1
    have hw_seg : w ∈ segment ℝ (e j0) (e j1) := by
      rw [segment_eq_image]
      exact ⟨t, ⟨ht_nonneg, ht_le_one⟩, rfl⟩
    have hw_mem : w ∈ lowerBoundarySet e :=
      (mem_lowerBoundarySet_iff_of_two_le hr2).mpr ⟨j, hj, hw_seg⟩
    have hw0 : w 0 = u₀ := by
      simp only [w, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [(sub_pos.mpr hj01).ne']
      ring
    obtain ⟨hlam, hmin⟩ :=
      isMinOn_chordNormal_convexHull_add_nonneg hr2 he_range he_mono hHull hj hw_seg
    have hle_sum : ∑ i, chordNormal (e j0) (e j1) i * w i ≤
        ∑ i, chordNormal (e j0) (e j1) i * (∑ k : Fin r, α k • e k) i := by
      simpa using hmin ⟨∑ k : Fin r, α k • e k, hu, 0, fun _ ↦ le_rfl, add_zero _⟩
    have hw1 : w 1 ≤ (∑ k : Fin r, α k • e k) 1 := by
      simp only [Fin.sum_univ_two] at hle_sum
      have hw0' : w 0 = (∑ k : Fin r, α k • e k) 0 := hw0
      rw [hw0'] at hle_sum
      have hlam1 : 0 < chordNormal (e j0) (e j1) 1 := hlam 1
      nlinarith
    exact ⟨w, hw_mem, fun i ↦ by fin_cases i <;> [exact hw0.le; exact hw1], hw0⟩

private lemma fst_bounds_of_mem_segment {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_mono : StrictMono (fun k ↦ e k 0)) {k : ℕ} (hk : k + 1 < r) {y : Fin 2 → ℝ}
    (hy : y ∈ segment ℝ (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩)) :
    e ⟨k, by omega⟩ 0 ≤ y 0 ∧ y 0 ≤ e ⟨k + 1, hk⟩ 0 := by
  rw [segment_eq_image] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have hle : e ⟨k, by omega⟩ 0 ≤ e ⟨k + 1, hk⟩ 0 :=
    (he_mono (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)).le
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma seg_fst_inj {r : ℕ} {e : Fin r → Fin 2 → ℝ} (he_mono : StrictMono (fun k ↦ e k 0))
    {k : ℕ} (hk : k + 1 < r) {u v : Fin 2 → ℝ}
    (hu : u ∈ segment ℝ (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩))
    (hv : v ∈ segment ℝ (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩)) (h0 : u 0 = v 0) : u = v := by
  rw [segment_eq_image] at hu hv
  obtain ⟨s, -, rfl⟩ := hu
  obtain ⟨t, -, rfl⟩ := hv
  have hlt : e ⟨k, by omega⟩ 0 < e ⟨k + 1, hk⟩ 0 :=
    he_mono (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  have hst : s = t := by nlinarith
  subst hst; rfl

/-- Any point of `lowerBoundarySet e` whose first coordinate lies in `[e j 0, e (j+1) 0]`
belongs to `segment ℝ (e j) (e (j+1))`. -/
theorem mem_segment_of_mem_lowerBoundarySet_between {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 1 < r)
    {y : Fin 2 → ℝ} (hy : y ∈ lowerBoundarySet e) (hle0 : e ⟨j, by omega⟩ 0 ≤ y 0)
    (hle1 : y 0 ≤ e ⟨j + 1, hj⟩ 0) :
    y ∈ segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) := by
  obtain ⟨k, hk, hyk⟩ := (mem_lowerBoundarySet_iff_of_two_le hr).mp hy
  obtain ⟨hkl, hkr⟩ := fst_bounds_of_mem_segment he_mono hk hyk
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · have h_end : e ⟨k + 1, hk⟩ 0 ≤ e ⟨j, by omega⟩ 0 :=
      he_mono.monotone (show (⟨k + 1, hk⟩ : Fin r) ≤ ⟨j, by omega⟩ from
        by exact Fin.mk_le_mk.mpr hlt)
    have h0_eq : y 0 = e ⟨k + 1, hk⟩ 0 := le_antisymm hkr (h_end.trans hle0)
    have hkj : k + 1 = j := by
      have h_eq' : e ⟨k + 1, hk⟩ 0 = e ⟨j, by omega⟩ 0 := le_antisymm h_end (h0_eq ▸ hle0)
      exact congrArg Fin.val (he_mono.injective h_eq')
    have hy_eq : y = e ⟨k + 1, hk⟩ := seg_fst_inj he_mono hk hyk (right_mem_segment ℝ _ _) h0_eq
    rw [hy_eq]
    convert left_mem_segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) using 2
    exact Fin.ext hkj
  · exact hyk
  · have h_end : e ⟨j + 1, hj⟩ 0 ≤ e ⟨k, by omega⟩ 0 :=
      he_mono.monotone (show (⟨j + 1, hj⟩ : Fin r) ≤ ⟨k, by omega⟩ from
        by exact Fin.mk_le_mk.mpr hgt)
    have h0_eq : y 0 = e ⟨k, by omega⟩ 0 := le_antisymm (hle1.trans h_end) hkl
    have hjk : j + 1 = k := by
      have h_eq' : e ⟨j + 1, hj⟩ 0 = e ⟨k, by omega⟩ 0 := le_antisymm h_end (h0_eq ▸ hle1)
      exact congrArg Fin.val (he_mono.injective h_eq')
    have hy_eq : y = e ⟨k, by omega⟩ := seg_fst_inj he_mono hk hyk (left_mem_segment ℝ _ _) h0_eq
    rw [hy_eq]
    convert right_mem_segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) using 2
    exact Fin.ext hjk.symm

/-- First-coordinate bounds for any point on `lowerBoundarySet e`. -/
theorem fst_bounds_of_mem_lowerBoundarySet {r : ℕ} (hr : 0 < r) {e : Fin r → Fin 2 → ℝ}
    (he_mono : StrictMono (fun k ↦ e k 0)) {y : Fin 2 → ℝ} (hy : y ∈ lowerBoundarySet e) :
    e ⟨0, hr⟩ 0 ≤ y 0 ∧ y 0 ≤ e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 0 := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [lowerBoundarySet_one, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨le_rfl, le_rfl⟩
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨k, hk, hyk⟩ := (mem_lowerBoundarySet_iff_of_two_le hr2).mp hy
    obtain ⟨hkl, hkr⟩ := fst_bounds_of_mem_segment he_mono hk hyk
    exact ⟨(he_mono.monotone (Nat.zero_le k)).trans hkl,
      hkr.trans (he_mono.monotone (by exact Fin.mk_le_mk.mpr (by omega)))⟩

/-- Points of `lowerBoundarySet e` are uniquely determined by their first coordinate. -/
theorem lowerBoundarySet_fst_inj {r : ℕ} (hr : 0 < r) {e : Fin r → Fin 2 → ℝ}
    (he_mono : StrictMono (fun k ↦ e k 0)) {y z : Fin 2 → ℝ} (hy : y ∈ lowerBoundarySet e)
    (hz : z ∈ lowerBoundarySet e) (h0 : y 0 = z 0) : y = z := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [lowerBoundarySet_one, Set.mem_singleton_iff] at hy hz
    exact hy.trans hz.symm
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨k, hk, hyk⟩ := (mem_lowerBoundarySet_iff_of_two_le hr2).mp hy
    obtain ⟨hkl, hkr⟩ := fst_bounds_of_mem_segment he_mono hk hyk
    have hzk : z ∈ segment ℝ (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩) :=
      mem_segment_of_mem_lowerBoundarySet_between hr2 he_mono hk hz (h0 ▸ hkl) (h0 ▸ hkr)
    exact seg_fst_inj he_mono hk hyk hzk h0

private lemma chordNormal_lt_of_mem_lowerBoundarySet_lt {Y : Set (Fin 2 → ℝ)} {r : ℕ}
    (hr : 2 ≤ r) {e : Fin r → Fin 2 → ℝ}
    (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 1 < r) {yl yr : Fin 2 → ℝ}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e)
    (h0 : yl 0 < yr 0) (hyl_j : yl 0 < e ⟨j, by omega⟩ 0)
    (hyr_j : yr 0 ≤ e ⟨j + 1, hj⟩ 0) :
    ∑ i, chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) i * yr i <
      ∑ i, chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) i * yl i := by
  let lam := chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)
  let φ : Fin r → ℝ := fun k ↦ ∑ i, lam i * e k i
  have hlam1 : 0 < lam 1 := sub_pos.mpr
    (he_mono (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j))
  have hslope_le : lam 0 / lam 1 ≤ edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) :=
    (chordNormal_ratio_eq_edgeSlope _ _).le
  have h_anti := fun {a b : ℕ} (hb : b ≤ j) (hab : a < b) ↦
    weighted_sum_strictAnti_left he_sub he_mono hlam1 hj hslope_le hb hab
  obtain ⟨kl, hkl_lt, hyl_seg⟩ := (mem_lowerBoundarySet_iff_of_two_le hr).mp hyl
  have hkl_j : kl < j := by
    by_contra hnot; push Not at hnot
    have hge := (fst_bounds_of_mem_segment he_mono hkl_lt hyl_seg).1
    have hj_kl : e ⟨j, by omega⟩ 0 ≤ e ⟨kl, by omega⟩ 0 :=
      he_mono.monotone (by exact Fin.mk_le_mk.mpr hnot)
    linarith
  have hyl_seg' := hyl_seg
  rw [segment_eq_image] at hyl_seg'
  obtain ⟨sl, hsl, hsl_eq⟩ := hyl_seg'
  have hstep_l : φ ⟨kl + 1, hkl_lt⟩ < φ ⟨kl, by omega⟩ :=
    h_anti hkl_j (Nat.lt_succ_self kl)
  have hφ_yl : ∑ i, lam i * yl i = (1 - sl) * φ ⟨kl, by omega⟩ + sl * φ ⟨kl + 1, hkl_lt⟩ := by
    rw [← hsl_eq]
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hle_yl : φ ⟨kl + 1, hkl_lt⟩ ≤ ∑ i, lam i * yl i := by
    rw [hφ_yl]; nlinarith [hsl.1, hsl.2]
  have hlt_j_of_lt : φ ⟨j, by omega⟩ < ∑ i, lam i * yl i := by
    rcases eq_or_lt_of_le (show kl + 1 ≤ j by omega) with h_eq | h_lt
    · have hj_eq : (⟨j, by omega⟩ : Fin r) = ⟨kl + 1, hkl_lt⟩ := Fin.ext h_eq.symm
      have hsl_lt : sl < 1 := by
        by_contra hnot; push Not at hnot
        have hsl1 : sl = 1 := le_antisymm hsl.2 hnot
        have hyl_eq : yl 0 = e ⟨j, by omega⟩ 0 := by
          rw [← hsl_eq, hsl1]; simp [hj_eq]
        linarith
      rw [hj_eq, hφ_yl]
      nlinarith [sub_pos.mpr hsl_lt]
    · exact (h_anti le_rfl h_lt).trans_le hle_yl
  by_cases hyr_lt : yr 0 < e ⟨j, by omega⟩ 0
  · obtain ⟨kr, hkr_lt, hyr_seg⟩ := (mem_lowerBoundarySet_iff_of_two_le hr).mp hyr
    have hkr_j : kr < j := by
      by_contra hnot; push Not at hnot
      have hge := (fst_bounds_of_mem_segment he_mono hkr_lt hyr_seg).1
      have hj_kr : e ⟨j, by omega⟩ 0 ≤ e ⟨kr, by omega⟩ 0 :=
        he_mono.monotone (by exact Fin.mk_le_mk.mpr hnot)
      linarith
    have hkl_kr : kl ≤ kr := by
      by_contra hnot; push Not at hnot
      have h1 := (fst_bounds_of_mem_segment he_mono hkl_lt hyl_seg).1
      have h2 := (fst_bounds_of_mem_segment he_mono hkr_lt hyr_seg).2
      have h_ord : e ⟨kr + 1, hkr_lt⟩ 0 ≤ e ⟨kl, by omega⟩ 0 :=
        he_mono.monotone (by exact Fin.mk_le_mk.mpr hnot)
      linarith
    have hyr_seg' := hyr_seg
    rw [segment_eq_image] at hyr_seg'
    obtain ⟨sr, hsr, hsr_eq⟩ := hyr_seg'
    have hφ_yr : ∑ i, lam i * yr i = (1 - sr) * φ ⟨kr, by omega⟩ + sr * φ ⟨kr + 1, hkr_lt⟩ := by
      rw [← hsr_eq]
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      ring
    rcases eq_or_lt_of_le hkl_kr with rfl | h_strict
    · have hk01 : e ⟨kl, by omega⟩ 0 < e ⟨kl + 1, hkl_lt⟩ 0 :=
        he_mono (show (⟨kl, by omega⟩ : Fin r) < ⟨kl + 1, hkl_lt⟩ from Nat.lt_succ_self kl)
      have hsr_gt : sl < sr := by
        have h0' : ((1 - sl) • e ⟨kl, by omega⟩ + sl • e ⟨kl + 1, hkl_lt⟩) 0 <
            ((1 - sr) • e ⟨kl, by omega⟩ + sr • e ⟨kl + 1, hkl_lt⟩) 0 := by
          dsimp only at hsl_eq hsr_eq
          rw [hsl_eq, hsr_eq]
          exact h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0'
        nlinarith
      rw [hφ_yr, hφ_yl]
      nlinarith
    · have hstep_r : φ ⟨kr + 1, hkr_lt⟩ < φ ⟨kr, by omega⟩ := h_anti hkr_j (Nat.lt_succ_self kr)
      have hyr_le_φ : ∑ i, lam i * yr i ≤ φ ⟨kr, by omega⟩ := by
        rw [hφ_yr]; nlinarith [hsr.1, hsr.2]
      have hmid_le : φ ⟨kr, by omega⟩ ≤ φ ⟨kl + 1, hkl_lt⟩ := by
        rcases eq_or_lt_of_le (show kl + 1 ≤ kr by omega) with h_eq | h_lt
        · exact le_of_eq (congrArg φ (Fin.ext h_eq.symm))
        · exact (h_anti (by omega) h_lt).le
      rcases lt_or_eq_of_le ((hyr_le_φ.trans hmid_le).trans hle_yl) with h_strict' | heq
      · exact h_strict'
      · exfalso
        have hsl1 : sl = 1 := by
          by_contra hne1
          have hsl_lt : sl < 1 := lt_of_le_of_ne hsl.2 hne1
          have hlt_u : φ ⟨kl + 1, hkl_lt⟩ < ∑ i, lam i * yl i := by
            rw [hφ_yl]; nlinarith [sub_pos.mpr hsl_lt]
          linarith
        have hsr0 : sr = 0 := by
          by_contra hne0
          have hsr_pos : 0 < sr := lt_of_le_of_ne hsr.1 (Ne.symm hne0)
          have hlt_v : ∑ i, lam i * yr i < φ ⟨kr, by omega⟩ := by
            rw [hφ_yr]; nlinarith [hsr_pos]
          linarith
        have hkr_eq : kr = kl + 1 := by
          by_contra hne_idx
          have hlt_m : φ ⟨kr, by omega⟩ < φ ⟨kl + 1, hkl_lt⟩ :=
            h_anti (by omega) (lt_of_le_of_ne (by omega) (Ne.symm hne_idx))
          linarith
        have hfin : (⟨kr, by omega⟩ : Fin r) = ⟨kl + 1, hkl_lt⟩ := Fin.ext hkr_eq
        have hyl0 : yl 0 = e ⟨kl + 1, hkl_lt⟩ 0 := by rw [← hsl_eq, hsl1]; simp
        have hyr0 : yr 0 = e ⟨kl + 1, hkl_lt⟩ 0 := by
          rw [← hsr_eq, hsr0]; simp [hfin]
        linarith
  · have hyr_ge : e ⟨j, by omega⟩ 0 ≤ yr 0 := not_lt.mp hyr_lt
    have hyr_seg : yr ∈ segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) :=
      mem_segment_of_mem_lowerBoundarySet_between hr he_mono hj hyr hyr_ge hyr_j
    rw [segment_eq_image] at hyr_seg
    obtain ⟨tr, -, rfl⟩ := hyr_seg
    dsimp only [lam, φ] at hlt_j_of_lt
    rw [chordNormal_dot_convex_comb]
    exact hlt_j_of_lt

private lemma chordNormal_lt_of_mem_lowerBoundarySet_gt {Y : Set (Fin 2 → ℝ)} {r : ℕ}
    (hr : 2 ≤ r) {e : Fin r → Fin 2 → ℝ}
    (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 1 < r) {yl yr : Fin 2 → ℝ}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e)
    (h0 : yl 0 < yr 0) (hyl_j : e ⟨j, by omega⟩ 0 ≤ yl 0)
    (hyr_j : e ⟨j + 1, hj⟩ 0 < yr 0) :
    ∑ i, chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) i * yl i <
      ∑ i, chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) i * yr i := by
  let lam := chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)
  let φ : Fin r → ℝ := fun k ↦ ∑ i, lam i * e k i
  have hlam1 : 0 < lam 1 := sub_pos.mpr
    (he_mono (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j))
  have hslope_ge : edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ≤ lam 0 / lam 1 :=
    (chordNormal_ratio_eq_edgeSlope _ _).ge
  have h_mono := fun {a b : ℕ} (ha : j + 1 ≤ a) (hb : b < r) (hab : a < b) ↦
    weighted_sum_strictMono_right he_sub he_mono hlam1 hj hslope_ge ha hb hab
  obtain ⟨kr, hkr_lt, hyr_seg⟩ := (mem_lowerBoundarySet_iff_of_two_le hr).mp hyr
  have hj_kr : j + 1 ≤ kr := by
    by_contra hnot; push Not at hnot
    have hle := (fst_bounds_of_mem_segment he_mono hkr_lt hyr_seg).2
    have hkr_j : e ⟨kr + 1, hkr_lt⟩ 0 ≤ e ⟨j + 1, hj⟩ 0 :=
      he_mono.monotone (by exact Fin.mk_le_mk.mpr (by omega))
    linarith
  have hyr_seg' := hyr_seg
  rw [segment_eq_image] at hyr_seg'
  obtain ⟨sr, hsr, hsr_eq⟩ := hyr_seg'
  have hstep_r : φ ⟨kr, by omega⟩ < φ ⟨kr + 1, hkr_lt⟩ :=
    h_mono hj_kr hkr_lt (Nat.lt_succ_self kr)
  have hφ_yr : ∑ i, lam i * yr i = (1 - sr) * φ ⟨kr, by omega⟩ + sr * φ ⟨kr + 1, hkr_lt⟩ := by
    rw [← hsr_eq]
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hle_yr : φ ⟨kr, by omega⟩ ≤ ∑ i, lam i * yr i := by
    rw [hφ_yr]; nlinarith [hsr.1, hsr.2]
  have hlt_j1_of_gt : φ ⟨j + 1, hj⟩ < ∑ i, lam i * yr i := by
    rcases eq_or_lt_of_le hj_kr with h_eq | h_lt
    · have hj1_eq : (⟨j + 1, hj⟩ : Fin r) = ⟨kr, by omega⟩ := Fin.ext h_eq
      have hsr_pos : 0 < sr := by
        by_contra hnot; push Not at hnot
        have hsr0 : sr = 0 := le_antisymm hnot hsr.1
        have hyr_eq : yr 0 = e ⟨j + 1, hj⟩ 0 := by
          rw [← hsr_eq, hsr0]; simp [hj1_eq]
        linarith
      rw [hj1_eq, hφ_yr]
      nlinarith [hsr_pos]
    · exact (h_mono le_rfl (by omega) h_lt).trans_le hle_yr
  by_cases hyl_gt : e ⟨j + 1, hj⟩ 0 < yl 0
  · obtain ⟨kl, hkl_lt, hyl_seg⟩ := (mem_lowerBoundarySet_iff_of_two_le hr).mp hyl
    have hj_kl : j + 1 ≤ kl := by
      by_contra hnot; push Not at hnot
      have hle := (fst_bounds_of_mem_segment he_mono hkl_lt hyl_seg).2
      have hkl_j : e ⟨kl + 1, hkl_lt⟩ 0 ≤ e ⟨j + 1, hj⟩ 0 :=
        he_mono.monotone (by exact Fin.mk_le_mk.mpr (by omega))
      linarith
    have hkl_kr : kl ≤ kr := by
      by_contra hnot; push Not at hnot
      have h1 := (fst_bounds_of_mem_segment he_mono hkl_lt hyl_seg).1
      have h2 := (fst_bounds_of_mem_segment he_mono hkr_lt hyr_seg).2
      have h_ord : e ⟨kr + 1, hkr_lt⟩ 0 ≤ e ⟨kl, by omega⟩ 0 :=
        he_mono.monotone (by exact Fin.mk_le_mk.mpr hnot)
      linarith
    have hyl_seg' := hyl_seg
    rw [segment_eq_image] at hyl_seg'
    obtain ⟨sl, hsl, hsl_eq⟩ := hyl_seg'
    have hφ_yl : ∑ i, lam i * yl i = (1 - sl) * φ ⟨kl, by omega⟩ + sl * φ ⟨kl + 1, hkl_lt⟩ := by
      rw [← hsl_eq]
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      ring
    rcases eq_or_lt_of_le hkl_kr with rfl | h_strict
    · have hk01 : e ⟨kl, by omega⟩ 0 < e ⟨kl + 1, hkl_lt⟩ 0 :=
        he_mono (show (⟨kl, by omega⟩ : Fin r) < ⟨kl + 1, hkl_lt⟩ from Nat.lt_succ_self kl)
      have hsr_gt : sl < sr := by
        have h0' : ((1 - sl) • e ⟨kl, by omega⟩ + sl • e ⟨kl + 1, hkl_lt⟩) 0 <
            ((1 - sr) • e ⟨kl, by omega⟩ + sr • e ⟨kl + 1, hkl_lt⟩) 0 := by
          dsimp only at hsl_eq hsr_eq
          rw [hsl_eq, hsr_eq]
          exact h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0'
        nlinarith
      have hstep_l : φ ⟨kl, by omega⟩ < φ ⟨kl + 1, hkl_lt⟩ :=
        h_mono hj_kl hkl_lt (Nat.lt_succ_self kl)
      rw [hφ_yl, hφ_yr]
      nlinarith
    · have hstep_l : φ ⟨kl, by omega⟩ < φ ⟨kl + 1, hkl_lt⟩ :=
        h_mono hj_kl hkl_lt (Nat.lt_succ_self kl)
      have hyl_le_φ : ∑ i, lam i * yl i ≤ φ ⟨kl + 1, hkl_lt⟩ := by
        rw [hφ_yl]; nlinarith [hsl.1, hsl.2]
      have hmid_le : φ ⟨kl + 1, hkl_lt⟩ ≤ φ ⟨kr, by omega⟩ := by
        rcases eq_or_lt_of_le (show kl + 1 ≤ kr by omega) with h_eq | h_lt
        · exact le_of_eq (congrArg φ (Fin.ext h_eq))
        · exact (h_mono (by omega) (by omega) h_lt).le
      rcases lt_or_eq_of_le ((hyl_le_φ.trans hmid_le).trans hle_yr) with h_strict' | heq
      · exact h_strict'
      · exfalso
        have hsl1 : sl = 1 := by
          by_contra hne1
          have hsl_lt : sl < 1 := lt_of_le_of_ne hsl.2 hne1
          have hlt_u : ∑ i, lam i * yl i < φ ⟨kl + 1, hkl_lt⟩ := by
            rw [hφ_yl]; nlinarith [sub_pos.mpr hsl_lt]
          linarith
        have hsr0 : sr = 0 := by
          by_contra hne0
          have hsr_pos : 0 < sr := lt_of_le_of_ne hsr.1 (Ne.symm hne0)
          have hlt_v : φ ⟨kr, by omega⟩ < ∑ i, lam i * yr i := by
            rw [hφ_yr]; nlinarith [hsr_pos]
          linarith
        have hkr_eq : kr = kl + 1 := by
          by_contra hne_idx
          have hlt_m : φ ⟨kl + 1, hkl_lt⟩ < φ ⟨kr, by omega⟩ :=
            h_mono (by omega) (by omega) (lt_of_le_of_ne (by omega) (Ne.symm hne_idx))
          linarith
        have hfin : (⟨kr, by omega⟩ : Fin r) = ⟨kl + 1, hkl_lt⟩ := Fin.ext hkr_eq
        have hyl0 : yl 0 = e ⟨kl + 1, hkl_lt⟩ 0 := by rw [← hsl_eq, hsl1]; simp
        have hyr0 : yr 0 = e ⟨kl + 1, hkl_lt⟩ 0 := by
          rw [← hsr_eq, hsr0]; simp [hfin]
        linarith
  · have hyl_le : yl 0 ≤ e ⟨j + 1, hj⟩ 0 := not_lt.mp hyl_gt
    have hyl_seg : yl ∈ segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) :=
      mem_segment_of_mem_lowerBoundarySet_between hr he_mono hj hyl hyl_j hyl_le
    rw [segment_eq_image] at hyl_seg
    obtain ⟨tl, -, rfl⟩ := hyl_seg
    dsimp only [lam, φ] at hlt_j1_of_gt
    rw [chordNormal_dot_convex_comb, chordNormal_dot_eq]
    exact hlt_j1_of_gt

/-- **Left chord-slope domination**: if `yl, yr ∈ lowerBoundarySet e` (`2 ≤ r`) satisfy
`yl 0 < yr 0`, `yl 0 < e j 0`, and `yr 0 ≤ e (j + 1) 0`, then
`edgeSlope (e j) (e (j + 1)) < edgeSlope yl yr`. -/
theorem edgeSlope_gt_of_mem_lowerBoundarySet_left {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 1 < r) {yl yr : Fin 2 → ℝ}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e) (h0 : yl 0 < yr 0)
    (hyl_j : yl 0 < e ⟨j, by omega⟩ 0) (hyr_j : yr 0 ≤ e ⟨j + 1, hj⟩ 0) :
    edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) < edgeSlope yl yr := by
  have hj01 : e ⟨j, by omega⟩ 0 < e ⟨j + 1, hj⟩ 0 :=
    he_mono (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
  exact (edgeSlope_lt_iff_chordNormal_dot_lt hj01 h0).mpr
    (chordNormal_lt_of_mem_lowerBoundarySet_lt hr he_sub he_mono hj hyl hyr h0 hyl_j hyr_j)

/-- **Right chord-slope domination**: if `yl, yr ∈ lowerBoundarySet e` (`2 ≤ r`) satisfy
`yl 0 < yr 0`, `e j 0 ≤ yl 0`, and `e (j + 1) 0 < yr 0`, then
`edgeSlope yl yr < edgeSlope (e j) (e (j + 1))`. -/
theorem edgeSlope_lt_of_mem_lowerBoundarySet_right {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 1 < r) {yl yr : Fin 2 → ℝ}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e) (h0 : yl 0 < yr 0)
    (hyl_j : e ⟨j, by omega⟩ 0 ≤ yl 0) (hyr_j : e ⟨j + 1, hj⟩ 0 < yr 0) :
    edgeSlope yl yr < edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) := by
  have hj01 : e ⟨j, by omega⟩ 0 < e ⟨j + 1, hj⟩ 0 :=
    he_mono (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
  exact (edgeSlope_gt_iff_chordNormal_dot_lt hj01 h0).mpr
    (chordNormal_lt_of_mem_lowerBoundarySet_gt hr he_sub he_mono hj hyl hyr h0 hyl_j hyr_j)

/-- **Facet chord-slope equality**: if `yl, yr ∈ lowerBoundarySet e` (`2 ≤ r`) satisfy
`yl 0 < yr 0` and both lie in `[e j 0, e (j + 1) 0]`, then both belong to
`segment ℝ (e j) (e (j + 1))` and `edgeSlope yl yr = edgeSlope (e j) (e (j + 1))`. -/
theorem edgeSlope_eq_of_mem_lowerBoundarySet_segment {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 1 < r)
    {yl yr : Fin 2 → ℝ} (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e)
    (h0 : yl 0 < yr 0) (hyl_j : e ⟨j, by omega⟩ 0 ≤ yl 0)
    (hyr_j : yr 0 ≤ e ⟨j + 1, hj⟩ 0) :
    yl ∈ segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ∧
      yr ∈ segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ∧
      edgeSlope yl yr = edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) := by
  have hyl_seg := mem_segment_of_mem_lowerBoundarySet_between hr he_mono hj hyl hyl_j
    (h0.le.trans hyr_j)
  have hyr_seg := mem_segment_of_mem_lowerBoundarySet_between hr he_mono hj hyr
    (hyl_j.trans h0.le) hyr_j
  have hyl_seg' := hyl_seg
  have hyr_seg' := hyr_seg
  rw [segment_eq_image] at hyl_seg' hyr_seg'
  obtain ⟨tl, -, rfl⟩ := hyl_seg'
  obtain ⟨tr, -, rfl⟩ := hyr_seg'
  have hj01 : e ⟨j, by omega⟩ 0 < e ⟨j + 1, hj⟩ 0 :=
    he_mono (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
  refine ⟨hyl_seg, hyr_seg, (edgeSlope_eq_iff_chordNormal_dot_eq hj01 h0).mpr ?_⟩
  rw [chordNormal_dot_convex_comb, chordNormal_dot_convex_comb]

/-- First-coordinate bounds for any point on `openSegment ℝ (e j) (e (j + 1))`. -/
theorem fst_bounds_of_mem_openSegment {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 1 < r) {y : Fin 2 → ℝ}
    (hy : y ∈ openSegment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)) :
    e ⟨j, by omega⟩ 0 < y 0 ∧ y 0 < e ⟨j + 1, hj⟩ 0 := by
  rw [openSegment_eq_image] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have hj01 : e ⟨j, by omega⟩ 0 < e ⟨j + 1, hj⟩ 0 :=
    he_mono (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

/-- Every open edge `openSegment ℝ (e j) (e (j + 1))` is disjoint from `Set.range e`. -/
theorem disjoint_range_openSegment {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 1 < r) :
    Disjoint (Set.range e) (openSegment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k, rfl⟩ hy
  obtain ⟨h0, h1⟩ := fst_bounds_of_mem_openSegment he_mono hj hy
  by_cases hkj : k.val ≤ j
  · have := he_mono.monotone (show k ≤ ⟨j, by omega⟩ from by exact Fin.mk_le_mk.mpr hkj)
    linarith
  · have := he_mono.monotone (show (⟨j + 1, hj⟩ : Fin r) ≤ k from
      by exact Fin.mk_le_mk.mpr (by omega))
    linarith

/-- Distinct open edges `openSegment ℝ (e i) (e (i + 1))` and `openSegment ℝ (e j) (e (j + 1))`
are disjoint whenever `i ≠ j`. -/
theorem disjoint_openSegment_of_ne {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_mono : StrictMono (fun k ↦ e k 0)) {i j : ℕ} (hi : i + 1 < r) (hj : j + 1 < r)
    (hne : i ≠ j) :
    Disjoint (openSegment ℝ (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩))
      (openSegment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)) := by
  rw [Set.disjoint_left]
  intro y hyi hyj
  obtain ⟨hi0, hi1⟩ := fst_bounds_of_mem_openSegment he_mono hi hyi
  obtain ⟨hj0, hj1⟩ := fst_bounds_of_mem_openSegment he_mono hj hyj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h_ord : e ⟨i + 1, hi⟩ 0 ≤ e ⟨j, by omega⟩ 0 :=
      he_mono.monotone (show (⟨i + 1, hi⟩ : Fin r) ≤ ⟨j, by omega⟩ from
        by exact Fin.mk_le_mk.mpr hlt)
    linarith
  · have h_ord : e ⟨j + 1, hj⟩ 0 ≤ e ⟨i, by omega⟩ 0 :=
      he_mono.monotone (show (⟨j + 1, hj⟩ : Fin r) ≤ ⟨i, by omega⟩ from
        by exact Fin.mk_le_mk.mpr hgt)
    linarith

end LowerBoundary

/-! ### Concrete planar witnesses and sharpness -/

section Witnesses

/-- Positive planar witness on `esnFourPointSet = {(0,4), (1,2), (2,1), (4,0)}`:
explicit sorted enumeration `![![0, 4], ![1, 2], ![2, 1], ![4, 0]]`, strictly decreasing edge
slopes `2 > 1 > 1 / 2`, and midpoint `![3 / 2, 3 / 2]` strictly in `openSegment` of edge `1`
with equal left/right chord slope `1`. -/
theorem esnFourPointSet_sorted_witness :
    let e : Fin 4 → Fin 2 → ℝ := ![![0, 4], ![1, 2], ![2, 1], ![4, 0]]
    Set.range e = extremeSupportedNondominatedSet esnFourPointSet ∧
      StrictMono (fun k ↦ e k 0) ∧
      edgeSlope (e 1) (e 2) < edgeSlope (e 0) (e 1) ∧
      edgeSlope (e 2) (e 3) < edgeSlope (e 1) (e 2) ∧
      (![(3 / 2 : ℝ), 3 / 2] ∈ openSegment ℝ (e 1) (e 2)) ∧
      edgeSlope (e 1) ![3 / 2, 3 / 2] = edgeSlope ![3 / 2, 3 / 2] (e 2) := by
  intro e
  have hrange : Set.range e = extremeSupportedNondominatedSet esnFourPointSet := by
    rw [extremeSupportedNondominatedSet_esnFourPointSet_eq]
    ext y
    simp only [Set.mem_range, mem_esnFourPointSet_iff, e]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hmono : StrictMono (fun k ↦ e k 0) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num [e]
  have hs12 : edgeSlope (e 1) (e 2) < edgeSlope (e 0) (e 1) := by norm_num [e, edgeSlope_apply]
  have hs23 : edgeSlope (e 2) (e 3) < edgeSlope (e 1) (e 2) := by norm_num [e, edgeSlope_apply]
  have hmid : (![(3 / 2 : ℝ), 3 / 2] : Fin 2 → ℝ) ∈ openSegment ℝ (e 1) (e 2) := by
    rw [openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i; fin_cases i <;> norm_num [e]
  have hslope_eq : edgeSlope (e 1) ![3 / 2, 3 / 2] = edgeSlope ![3 / 2, 3 / 2] (e 2) := by
    norm_num [e, edgeSlope_apply]
  exact ⟨hrange, hmono, hs12, hs23, hmid, hslope_eq⟩

/-- Sharpness witness showing strict improvement in `strict_split_between_of_isMinOn` is needed
to exclude chord endpoints: on the two-point Pareto set `{![0, 2], ![2, 0]}` with `chordNormal =
![2, 2]`, `![0, 2]` minimizes `∑ i, ![2, 2] i * z i` without strict improvement and fails
`yl 0 < yStar 0`. -/
theorem lowerBoundarySet_twoPoint_sharpness_witness :
    let Y : Set (Fin 2 → ℝ) := {![0, 2], ![2, 0]}
    let yl : Fin 2 → ℝ := ![0, 2]
    let yr : Fin 2 → ℝ := ![2, 0]
    yl ∈ paretoFrontSet Y ∧ yr ∈ paretoFrontSet Y ∧ yl 0 < yr 0 ∧ yr 1 < yl 1 ∧
      IsMinOn (fun z ↦ ∑ i, chordNormal yl yr i * z i) Y yl ∧ ¬ yl 0 < yl 0 := by
  intro Y yl yr
  have hyl : yl ∈ paretoFrontSet Y := by
    refine ⟨Set.mem_insert _ _, ?_⟩
    rintro z (rfl | rfl) hlt
    · exact lt_irrefl _ hlt
    · have h0 := hlt.le 0; norm_num [yl] at h0
  have hyr : yr ∈ paretoFrontSet Y := by
    refine ⟨Set.mem_insert_of_mem _ rfl, ?_⟩
    rintro z (rfl | rfl) hlt
    · have h1 := hlt.le 1; norm_num [yr] at h1
    · exact lt_irrefl _ hlt
  have hmin : IsMinOn (fun z ↦ ∑ i, chordNormal yl yr i * z i) Y yl := by
    rintro z (rfl | rfl)
    · exact le_rfl
    · simp only [Fin.sum_univ_two, chordNormal_zero, chordNormal_one]
      norm_num [yl, yr]
  exact ⟨hyl, hyr, by norm_num [yl, yr], by norm_num [yl, yr], hmin, lt_irrefl _⟩

end Witnesses

end Multiobjective
