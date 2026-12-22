module

public import PaperLib.Optimization.Multiobjective.ExtremeSupported

/-!
# Planar Pareto Ordering, Chord Slopes, and Sorted Extreme Frontier

This module develops the foundational planar geometry for biobjective dichotomic search on
objective images `Y : Set (Fin 2 → ℝ)`:

- **Opposite Pareto coordinate ordering**: strict first-coordinate vs reverse second-coordinate
  order on `paretoFrontSet Y`, coordinate injectivity, and Pareto trichotomy.
- **Chord normal weights and edge slopes**: `chordNormal yl yr` (`![yl 1 - yr 1, yr 0 - yl 0]`)
  and `edgeSlope u v` (`(u 1 - v 1) / (v 0 - u 0)`), equality at endpoints, strict positivity, and
  equivalence between slope comparisons and `chordNormal` inner-product comparisons.
- **Strict interiority of dichotomic split points**: any positively weighted minimizer strictly
  improving on a supported Pareto chord lies in `supportedNondominatedSet Y` and strictly inside
  the open coordinate box `(yl 0, yr 0) × (yr 1, yl 1)`.
- **Sorted finite Pareto enumerations and edge slopes**:
  `exists_strictMono_enum_of_subset_paretoFrontSet`, `sortedESN`, finite convex-hull
  representation `mem_convexHull_range_iff_exists_fin`, lexicographic boundary uniqueness
  (`isLexMinLeft_e_zero`, `isLexMinRight_e_last`), strictly decreasing edge slopes along sorted
  extreme supported points (`edgeSlope_strictAnti`), and consecutive weighted-sum difference
  identity (`weighted_diff_eq_slope_diff`).

## Main declarations

- `Multiobjective.pareto_lt_fst_iff_gt_snd`, `Multiobjective.pareto_fst_inj`,
  `Multiobjective.pareto_snd_inj`, `Multiobjective.pareto_trichotomy`.
- `Multiobjective.chordNormal`, `Multiobjective.edgeSlope`,
  `Multiobjective.edgeSlope_lt_iff_chordNormal_dot_lt`,
  `Multiobjective.strict_split_between_of_isMinOn`.
- `Multiobjective.exists_strictMono_enum_of_subset_paretoFrontSet`,
  `Multiobjective.sortedESN`, `Multiobjective.sortedESN_range`,
  `Multiobjective.sortedESN_strictMono_fst`, `Multiobjective.sortedESN_strictAnti_snd`,
  `Multiobjective.mem_convexHull_range_iff_exists_fin`, `Multiobjective.isLexMinLeft_e_zero`,
  `Multiobjective.isLexMinRight_e_last`, `Multiobjective.edgeSlope_step_lt`,
  `Multiobjective.edgeSlope_strictAnti`, `Multiobjective.weighted_diff_eq_slope_diff`.

## References

* Fabian Chlumsky-Harttmann, Marie Schmidt, Anita Schöbel, *Approaches for Biobjective Integer
  Linear Robust Optimization*, arXiv:2311.01883 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Multiobjective

open scoped Pointwise

/-! ### Planar Pareto opposite coordinate ordering -/

section PlanarParetoOrder

/-- For any two points `u, v ∈ paretoFrontSet Y` in `Fin 2 → ℝ`, `u 0 < v 0` implies `v 1 < u 1`. -/
theorem pareto_lt_snd_of_lt_fst {Y : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : u ∈ paretoFrontSet Y) (hv : v ∈ paretoFrontSet Y) (h0 : u 0 < v 0) : v 1 < u 1 := by
  by_contra hle; push Not at hle
  have hlt : u < v := Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> [exact h0.le; exact hle], 0, h0⟩
  exact hv.2 u hu.1 hlt

/-- For any two points `u, v ∈ paretoFrontSet Y` in `Fin 2 → ℝ`, `v 1 < u 1` implies `u 0 < v 0`. -/
theorem pareto_lt_fst_of_gt_snd {Y : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : u ∈ paretoFrontSet Y) (hv : v ∈ paretoFrontSet Y) (h1 : v 1 < u 1) : u 0 < v 0 := by
  by_contra hle; push Not at hle
  have hlt : v < u := Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> [exact hle; exact h1.le], 1, h1⟩
  exact hu.2 v hv.1 hlt

/-- Opposite coordinate ordering on `paretoFrontSet Y ⊆ Fin 2 → ℝ`: `u 0 < v 0 ↔ v 1 < u 1`. -/
theorem pareto_lt_fst_iff_gt_snd {Y : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : u ∈ paretoFrontSet Y) (hv : v ∈ paretoFrontSet Y) : u 0 < v 0 ↔ v 1 < u 1 :=
  ⟨pareto_lt_snd_of_lt_fst hu hv, pareto_lt_fst_of_gt_snd hu hv⟩

/-- Injectivity of the first coordinate on `paretoFrontSet Y ⊆ Fin 2 → ℝ`. -/
theorem pareto_fst_inj {Y : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : u ∈ paretoFrontSet Y) (hv : v ∈ paretoFrontSet Y) (h0 : u 0 = v 0) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · rcases lt_trichotomy (u 1) (v 1) with hlt | heq | hgt
    · exact absurd (pareto_lt_fst_of_gt_snd hv hu hlt) (by linarith)
    · exact heq
    · exact absurd (pareto_lt_fst_of_gt_snd hu hv hgt) (by linarith)

/-- Injectivity of the second coordinate on `paretoFrontSet Y ⊆ Fin 2 → ℝ`. -/
theorem pareto_snd_inj {Y : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : u ∈ paretoFrontSet Y) (hv : v ∈ paretoFrontSet Y) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · rcases lt_trichotomy (u 0) (v 0) with hlt | heq | hgt
    · exact absurd (pareto_lt_snd_of_lt_fst hu hv hlt) (by linarith)
    · exact heq
    · exact absurd (pareto_lt_snd_of_lt_fst hv hu hgt) (by linarith)
  · exact h1

/-- Weak opposite coordinate ordering on `paretoFrontSet Y ⊆ Fin 2 → ℝ`: `u 0 ≤ v 0 ↔ v 1 ≤ u 1`. -/
theorem pareto_le_fst_iff_ge_snd {Y : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : u ∈ paretoFrontSet Y) (hv : v ∈ paretoFrontSet Y) : u 0 ≤ v 0 ↔ v 1 ≤ u 1 := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [pareto_fst_inj hu hv heq]
    · exact (pareto_lt_snd_of_lt_fst hu hv hlt).le
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [pareto_snd_inj hu hv heq.symm]
    · exact (pareto_lt_fst_of_gt_snd hu hv hlt).le

/-- Trichotomy on `paretoFrontSet Y ⊆ Fin 2 → ℝ`. -/
theorem pareto_trichotomy {Y : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : u ∈ paretoFrontSet Y) (hv : v ∈ paretoFrontSet Y) :
    (u 0 < v 0 ∧ v 1 < u 1) ∨ u = v ∨ (v 0 < u 0 ∧ u 1 < v 1) := by
  rcases lt_trichotomy (u 0) (v 0) with hlt | heq | hgt
  · exact Or.inl ⟨hlt, pareto_lt_snd_of_lt_fst hu hv hlt⟩
  · exact Or.inr (Or.inl (pareto_fst_inj hu hv heq))
  · exact Or.inr (Or.inr ⟨hgt, pareto_lt_snd_of_lt_fst hv hu hgt⟩)

end PlanarParetoOrder

/-! ### Chord normal weights and edge slopes -/

section ChordAndSlope

/-- Outward normal weight vector `![yl 1 - yr 1, yr 0 - yl 0]` orthogonal to the chord from
`yl` to `yr` in `Fin 2 → ℝ`. -/
@[expose] def chordNormal (yl yr : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![yl 1 - yr 1, yr 0 - yl 0]

/-- Definitional equality for `Multiobjective.chordNormal`. -/
theorem chordNormal_def (yl yr : Fin 2 → ℝ) :
    chordNormal yl yr = ![yl 1 - yr 1, yr 0 - yl 0] := rfl

/-- First coordinate of `Multiobjective.chordNormal`. -/
@[simp, grind =]
theorem chordNormal_zero (yl yr : Fin 2 → ℝ) : chordNormal yl yr 0 = yl 1 - yr 1 := rfl

/-- Second coordinate of `Multiobjective.chordNormal`. -/
@[simp, grind =]
theorem chordNormal_one (yl yr : Fin 2 → ℝ) : chordNormal yl yr 1 = yr 0 - yl 0 := rfl

/-- Entrywise evaluation of `Multiobjective.chordNormal`. -/
theorem chordNormal_apply (yl yr : Fin 2 → ℝ) (i : Fin 2) :
    chordNormal yl yr i = ![yl 1 - yr 1, yr 0 - yl 0] i := rfl

/-- Strict positivity of both coordinates of `chordNormal yl yr` when `yl 0 < yr 0` and
`yr 1 < yl 1`. -/
theorem chordNormal_pos {yl yr : Fin 2 → ℝ} (h0 : yl 0 < yr 0) (h1 : yr 1 < yl 1) :
    ∀ i, 0 < chordNormal yl yr i := by
  intro i
  fin_cases i
  · exact sub_pos.mpr h1
  · exact sub_pos.mpr h0

/-- Weighted sum of `yl` under `chordNormal yl yr`. -/
theorem chordNormal_dot_left (yl yr : Fin 2 → ℝ) :
    ∑ i, chordNormal yl yr i * yl i = yr 0 * yl 1 - yl 0 * yr 1 := by
  simp only [Fin.sum_univ_two, chordNormal_zero, chordNormal_one]
  ring

/-- Weighted sum of `yr` under `chordNormal yl yr`. -/
theorem chordNormal_dot_right (yl yr : Fin 2 → ℝ) :
    ∑ i, chordNormal yl yr i * yr i = yr 0 * yl 1 - yl 0 * yr 1 := by
  simp only [Fin.sum_univ_two, chordNormal_zero, chordNormal_one]
  ring

/-- Exact equality of `chordNormal yl yr` weighted sums at the two chord endpoints `yl` and
`yr`. -/
theorem chordNormal_dot_eq (yl yr : Fin 2 → ℝ) :
    ∑ i, chordNormal yl yr i * yl i = ∑ i, chordNormal yl yr i * yr i :=
  (chordNormal_dot_left yl yr).trans (chordNormal_dot_right yl yr).symm

/-- Any convex combination `(1 - t) • yl + t • yr` has the same `chordNormal yl yr` weighted sum
as `yl`. -/
theorem chordNormal_dot_convex_comb (yl yr : Fin 2 → ℝ) (t : ℝ) :
    ∑ i, chordNormal yl yr i * ((1 - t) • yl + t • yr) i = ∑ i, chordNormal yl yr i * yl i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, chordNormal_zero,
    chordNormal_one]
  ring

/-- Negative chord slope `(u 1 - v 1) / (v 0 - u 0)` from `u` to `v` in `Fin 2 → ℝ`. -/
@[expose] noncomputable def edgeSlope (u v : Fin 2 → ℝ) : ℝ :=
  (u 1 - v 1) / (v 0 - u 0)

/-- Definitional equality for `Multiobjective.edgeSlope`. -/
theorem edgeSlope_def (u v : Fin 2 → ℝ) : edgeSlope u v = (u 1 - v 1) / (v 0 - u 0) := rfl

/-- Evaluation lemma for `Multiobjective.edgeSlope`. -/
@[simp, grind =]
theorem edgeSlope_apply (u v : Fin 2 → ℝ) : edgeSlope u v = (u 1 - v 1) / (v 0 - u 0) := rfl

/-- Strict positivity of `edgeSlope u v` when `u 0 < v 0` and `v 1 < u 1`. -/
theorem edgeSlope_pos {u v : Fin 2 → ℝ} (h0 : u 0 < v 0) (h1 : v 1 < u 1) : 0 < edgeSlope u v :=
  div_pos (sub_pos.mpr h1) (sub_pos.mpr h0)

/-- Weight ratio `(chordNormal u v 0) / (chordNormal u v 1)` equals `edgeSlope u v`. -/
theorem chordNormal_ratio_eq_edgeSlope (u v : Fin 2 → ℝ) :
    chordNormal u v 0 / chordNormal u v 1 = edgeSlope u v := rfl

/-- For chords with `yl 0 < yr 0` and `u 0 < v 0`, `edgeSlope yl yr < edgeSlope u v` holds if and
only if `chordNormal yl yr` strictly decreases from `u` to `v`. -/
theorem edgeSlope_lt_iff_chordNormal_dot_lt {yl yr u v : Fin 2 → ℝ}
    (hy0 : yl 0 < yr 0) (huv0 : u 0 < v 0) :
    edgeSlope yl yr < edgeSlope u v ↔
      ∑ i, chordNormal yl yr i * v i < ∑ i, chordNormal yl yr i * u i := by
  simp only [edgeSlope_apply, Fin.sum_univ_two, chordNormal_zero, chordNormal_one]
  have hy_pos : 0 < yr 0 - yl 0 := sub_pos.mpr hy0
  have huv_pos : 0 < v 0 - u 0 := sub_pos.mpr huv0
  rw [div_lt_div_iff₀ hy_pos huv_pos]
  constructor <;> intro h <;> linarith

/-- Symmetric chord-slope comparison: `edgeSlope u v < edgeSlope yl yr` iff `chordNormal yl yr`
strictly increases from `u` to `v`. -/
theorem edgeSlope_gt_iff_chordNormal_dot_lt {yl yr u v : Fin 2 → ℝ}
    (hy0 : yl 0 < yr 0) (huv0 : u 0 < v 0) :
    edgeSlope u v < edgeSlope yl yr ↔
      ∑ i, chordNormal yl yr i * u i < ∑ i, chordNormal yl yr i * v i := by
  simp only [edgeSlope_apply, Fin.sum_univ_two, chordNormal_zero, chordNormal_one]
  have hy_pos : 0 < yr 0 - yl 0 := sub_pos.mpr hy0
  have huv_pos : 0 < v 0 - u 0 := sub_pos.mpr huv0
  rw [div_lt_div_iff₀ huv_pos hy_pos]
  constructor <;> intro h <;> linarith

/-- Equal chord-slope characterization in terms of `chordNormal yl yr`. -/
theorem edgeSlope_eq_iff_chordNormal_dot_eq {yl yr u v : Fin 2 → ℝ}
    (hy0 : yl 0 < yr 0) (huv0 : u 0 < v 0) :
    edgeSlope u v = edgeSlope yl yr ↔
      ∑ i, chordNormal yl yr i * u i = ∑ i, chordNormal yl yr i * v i := by
  simp only [edgeSlope_apply, Fin.sum_univ_two, chordNormal_zero, chordNormal_one]
  have hy_ne : yr 0 - yl 0 ≠ 0 := (sub_pos.mpr hy0).ne'
  have huv_ne : v 0 - u 0 ≠ 0 := (sub_pos.mpr huv0).ne'
  rw [div_eq_div_iff huv_ne hy_ne]
  constructor <;> intro h <;> linarith

end ChordAndSlope

/-! ### Strict interiority of dichotomic split points -/

section StrictSplitInteriority

/-- **Strict interiority of dichotomic split points**: given `yl, yr ∈ paretoFrontSet Y` with
`yl 0 < yr 0`, `yr 1 < yl 1`, and nonzero nonnegative supporting weights `μl, μr` minimizing over
`Y` at `yl` and `yr`, any minimizer `yStar ∈ Y` of `∑ i, chordNormal yl yr i * z i` with strict
improvement `∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i` belongs to
`supportedNondominatedSet Y` and lies strictly inside `(yl 0, yr 0) × (yr 1, yl 1)`. -/
theorem strict_split_between_of_isMinOn {Y : Set (Fin 2 → ℝ)} {yl yr yStar μl μr : Fin 2 → ℝ}
    (hyl : yl ∈ paretoFrontSet Y) (hyr : yr ∈ paretoFrontSet Y)
    (h0 : yl 0 < yr 0) (h1 : yr 1 < yl 1)
    (hμl0 : ∀ i, 0 ≤ μl i) (hμl_ne : μl ≠ 0) (hμl_min : IsMinOn (fun z ↦ ∑ i, μl i * z i) Y yl)
    (hμr0 : ∀ i, 0 ≤ μr i) (hμr_ne : μr ≠ 0) (hμr_min : IsMinOn (fun z ↦ ∑ i, μr i * z i) Y yr)
    (hyStar_mem : yStar ∈ Y)
    (hyStar_min : IsMinOn (fun z ↦ ∑ i, chordNormal yl yr i * z i) Y yStar)
    (hstrict : ∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i) :
    yStar ∈ supportedNondominatedSet Y ∧
      (yl 0 < yStar 0 ∧ yStar 0 < yr 0) ∧ (yr 1 < yStar 1 ∧ yStar 1 < yl 1) := by
  have hlam_pos : ∀ i, 0 < chordNormal yl yr i := chordNormal_pos h0 h1
  have hyStar_sn : yStar ∈ supportedNondominatedSet Y :=
    isSupportedNondominated_of_isMinOn_weighted hyStar_mem hlam_pos hyStar_min
  have hyStar_pf : yStar ∈ paretoFrontSet Y := hyStar_sn.mem_paretoFrontSet
  have hΔ0 : 0 < yr 0 - yl 0 := sub_pos.mpr h0
  have hΔ1 : 0 < yl 1 - yr 1 := sub_pos.mpr h1
  have hdot_lt_l :
      (yl 1 - yr 1) * (yStar 0 - yl 0) + (yr 0 - yl 0) * (yStar 1 - yl 1) < 0 := by
    simp only [Fin.sum_univ_two, chordNormal_zero, chordNormal_one] at hstrict
    linarith
  have hdot_lt_r :
      (yl 1 - yr 1) * (yStar 0 - yr 0) + (yr 0 - yl 0) * (yStar 1 - yr 1) < 0 := by
    rw [chordNormal_dot_eq yl yr] at hstrict
    simp only [Fin.sum_univ_two, chordNormal_zero, chordNormal_one] at hstrict
    linarith
  have hl_fst : yl 0 < yStar 0 := by
    have hμl_r : 0 ≤ μl 0 * (yr 0 - yl 0) - μl 1 * (yl 1 - yr 1) := by
      have h : ∑ i, μl i * yl i ≤ ∑ i, μl i * yr i := hμl_min hyr.1
      simp only [Fin.sum_univ_two] at h
      linarith
    have hμl_s : 0 ≤ μl 0 * (yStar 0 - yl 0) + μl 1 * (yStar 1 - yl 1) := by
      have h : ∑ i, μl i * yl i ≤ ∑ i, μl i * yStar i := hμl_min hyStar_mem
      simp only [Fin.sum_univ_two] at h
      linarith
    rcases eq_or_lt_of_le (hμl0 1) with hbl0 | hbl_pos
    · have hal_pos : 0 < μl 0 := by
        rcases eq_or_lt_of_le (hμl0 0) with hal0 | hal_pos
        · exfalso; apply hμl_ne; ext i; fin_cases i <;> [exact hal0.symm; exact hbl0.symm]
        · exact hal_pos
      rw [← hbl0, zero_mul, add_zero] at hμl_s
      have hle : yl 0 ≤ yStar 0 := by
        have h0' : 0 ≤ yStar 0 - yl 0 := (mul_nonneg_iff_of_pos_left hal_pos).mp hμl_s
        linarith
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hy_lt : yStar 1 < yl 1 := by
          rw [← heq, sub_self, mul_zero, zero_add] at hdot_lt_l
          nlinarith
        have hlt_pareto : yStar < yl :=
          Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> [exact heq.ge; exact hy_lt.le], 1, hy_lt⟩
        exact hyl.2 yStar hyStar_mem hlt_pareto
      · exact hlt
    · have hid : (μl 0 * (yr 0 - yl 0) - μl 1 * (yl 1 - yr 1)) * (yStar 0 - yl 0) =
          (yr 0 - yl 0) * (μl 0 * (yStar 0 - yl 0) + μl 1 * (yStar 1 - yl 1)) -
            μl 1 * ((yl 1 - yr 1) * (yStar 0 - yl 0) + (yr 0 - yl 0) * (yStar 1 - yl 1)) := by
        ring
      have hpos_prod : 0 < (μl 0 * (yr 0 - yl 0) - μl 1 * (yl 1 - yr 1)) * (yStar 0 - yl 0) := by
        rw [hid]
        have hterm1 : 0 ≤ (yr 0 - yl 0) * (μl 0 * (yStar 0 - yl 0) + μl 1 * (yStar 1 - yl 1)) :=
          mul_nonneg hΔ0.le hμl_s
        have hterm2 : 0 < -(μl 1 * ((yl 1 - yr 1) * (yStar 0 - yl 0) +
            (yr 0 - yl 0) * (yStar 1 - yl 1))) :=
          neg_pos.mpr (mul_neg_of_pos_of_neg hbl_pos hdot_lt_l)
        linarith
      by_contra hnot; push Not at hnot
      have hle0 : (μl 0 * (yr 0 - yl 0) - μl 1 * (yl 1 - yr 1)) * (yStar 0 - yl 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hμl_r (sub_nonpos.mpr hnot)
      linarith
  have hr_snd : yr 1 < yStar 1 := by
    have hμr_l : 0 ≤ μr 1 * (yl 1 - yr 1) - μr 0 * (yr 0 - yl 0) := by
      have h : ∑ i, μr i * yr i ≤ ∑ i, μr i * yl i := hμr_min hyl.1
      simp only [Fin.sum_univ_two] at h
      linarith
    have hμr_s : 0 ≤ μr 0 * (yStar 0 - yr 0) + μr 1 * (yStar 1 - yr 1) := by
      have h : ∑ i, μr i * yr i ≤ ∑ i, μr i * yStar i := hμr_min hyStar_mem
      simp only [Fin.sum_univ_two] at h
      linarith
    rcases eq_or_lt_of_le (hμr0 0) with har0 | har_pos
    · have hbr_pos : 0 < μr 1 := by
        rcases eq_or_lt_of_le (hμr0 1) with hbr0 | hbr_pos
        · exfalso; apply hμr_ne; ext i; fin_cases i <;> [exact har0.symm; exact hbr0.symm]
        · exact hbr_pos
      rw [← har0, zero_mul, zero_add] at hμr_s
      have hle : yr 1 ≤ yStar 1 := by
        have h0' : 0 ≤ yStar 1 - yr 1 := (mul_nonneg_iff_of_pos_left hbr_pos).mp hμr_s
        linarith
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hy_lt : yStar 0 < yr 0 := by
          rw [← heq, sub_self, mul_zero, add_zero] at hdot_lt_r
          nlinarith
        have hlt_pareto : yStar < yr :=
          Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> [exact hy_lt.le; exact heq.symm.le], 0, hy_lt⟩
        exact hyr.2 yStar hyStar_mem hlt_pareto
      · exact hlt
    · have hid : (μr 1 * (yl 1 - yr 1) - μr 0 * (yr 0 - yl 0)) * (yStar 1 - yr 1) =
          (yl 1 - yr 1) * (μr 0 * (yStar 0 - yr 0) + μr 1 * (yStar 1 - yr 1)) -
            μr 0 * ((yl 1 - yr 1) * (yStar 0 - yr 0) + (yr 0 - yl 0) * (yStar 1 - yr 1)) := by
        ring
      have hpos_prod : 0 < (μr 1 * (yl 1 - yr 1) - μr 0 * (yr 0 - yl 0)) * (yStar 1 - yr 1) := by
        rw [hid]
        have hterm1 : 0 ≤ (yl 1 - yr 1) * (μr 0 * (yStar 0 - yr 0) + μr 1 * (yStar 1 - yr 1)) :=
          mul_nonneg hΔ1.le hμr_s
        have hterm2 : 0 < -(μr 0 * ((yl 1 - yr 1) * (yStar 0 - yr 0) +
            (yr 0 - yl 0) * (yStar 1 - yr 1))) :=
          neg_pos.mpr (mul_neg_of_pos_of_neg har_pos hdot_lt_r)
        linarith
      by_contra hnot; push Not at hnot
      have hle0 : (μr 1 * (yl 1 - yr 1) - μr 0 * (yr 0 - yl 0)) * (yStar 1 - yr 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hμr_l (sub_nonpos.mpr hnot)
      linarith
  exact ⟨hyStar_sn,
    ⟨hl_fst, pareto_lt_fst_of_gt_snd hyStar_pf hyr hr_snd⟩,
    ⟨hr_snd, pareto_lt_snd_of_lt_fst hyl hyStar_pf hl_fst⟩⟩

end StrictSplitInteriority

/-! ### Sorted Pareto enumerations, boundary points, and edge slopes -/

section SortedFrontierAndSlopes

/-- Any finite subset `F ⊆ paretoFrontSet Y ⊆ Fin 2 → ℝ` admits an enumeration
`e : Fin F.ncard → Fin 2 → ℝ` with `Set.range e = F`, strictly increasing in coordinate `0`,
and strictly decreasing in coordinate `1`. -/
theorem exists_strictMono_enum_of_subset_paretoFrontSet {Y F : Set (Fin 2 → ℝ)}
    (hF_fin : F.Finite) (hF_sub : F ⊆ paretoFrontSet Y) :
    ∃ e : Fin F.ncard → Fin 2 → ℝ,
      Set.range e = F ∧ StrictMono (fun k ↦ e k 0) ∧ StrictAnti (fun k ↦ e k 1) := by
  classical
  let S : Finset (Fin 2 → ℝ) := hF_fin.toFinset
  let S₀ : Finset ℝ := S.image fun y : Fin 2 → ℝ ↦ y 0
  have hinj : Set.InjOn (fun y : Fin 2 → ℝ ↦ y 0) S := fun u hu v hv heq ↦
    pareto_fst_inj (hF_sub (hF_fin.mem_toFinset.mp hu))
      (hF_sub (hF_fin.mem_toFinset.mp hv)) heq
  have hcard : S₀.card = F.ncard := by
    rw [Finset.card_image_of_injOn hinj, Set.ncard_eq_toFinset_card F hF_fin]
  let iso : Fin S₀.card ≃o S₀ := S₀.orderIsoOfFin rfl
  have hex : ∀ x : S₀, ∃ y ∈ S, y 0 = x.val := fun x ↦ by
    obtain ⟨y, hyS, hy0⟩ := Finset.mem_image.mp x.property
    exact ⟨y, hyS, hy0⟩
  let e : Fin F.ncard → Fin 2 → ℝ := fun k ↦
    Classical.choose (hex (iso (Fin.cast hcard.symm k)))
  have he_mem (k : Fin F.ncard) : e k ∈ F :=
    hF_fin.mem_toFinset.mp (Classical.choose_spec (hex (iso (Fin.cast hcard.symm k)))).1
  have he_fst (k : Fin F.ncard) : e k 0 = (iso (Fin.cast hcard.symm k)).val :=
    (Classical.choose_spec (hex (iso (Fin.cast hcard.symm k)))).2
  have he_mono : StrictMono (fun k ↦ e k 0) := by
    intro a b hab
    dsimp only
    rw [he_fst a, he_fst b]
    exact iso.strictMono (show Fin.cast hcard.symm a < Fin.cast hcard.symm b from hab)
  have he_anti : StrictAnti (fun k ↦ e k 1) := fun a b hab ↦
    pareto_lt_snd_of_lt_fst (hF_sub (he_mem a)) (hF_sub (he_mem b)) (he_mono hab)
  refine ⟨e, ?_, he_mono, he_anti⟩
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨k, rfl⟩
    exact he_mem k
  · have hyS : y ∈ S := hF_fin.mem_toFinset.mpr hy
    have hy0 : y 0 ∈ S₀ := Finset.mem_image_of_mem (fun z : Fin 2 → ℝ ↦ z 0) hyS
    obtain ⟨j, hj⟩ := iso.surjective ⟨y 0, hy0⟩
    refine ⟨Fin.cast hcard j, ?_⟩
    have hj' : e (Fin.cast hcard j) 0 = y 0 := by
      rw [he_fst, Fin.cast_cast, Fin.cast_eq_self, hj]
    exact pareto_fst_inj (hF_sub (he_mem _)) (hF_sub hy) hj'

/-- Canonical sorted enumeration `Fin (extremeSupportedNondominatedSet Y).ncard → Fin 2 → ℝ`
of a finite extreme supported nondominated set in `Fin 2 → ℝ`, ordered by strictly increasing
first coordinate. -/
@[expose] noncomputable def sortedESN (Y : Set (Fin 2 → ℝ)) :
    Fin (extremeSupportedNondominatedSet Y).ncard → Fin 2 → ℝ :=
  @dite _ (extremeSupportedNondominatedSet Y).Finite (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_strictMono_enum_of_subset_paretoFrontSet h
      (extremeSupportedNondominatedSet_subset_paretoFrontSet Y)))
    (fun _ _ ↦ 0)

/-- Definitional equality for `Multiobjective.sortedESN` when
`(extremeSupportedNondominatedSet Y).Finite`. -/
theorem sortedESN_def {Y : Set (Fin 2 → ℝ)}
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite) :
    sortedESN Y =
      Classical.choose (exists_strictMono_enum_of_subset_paretoFrontSet hESN_fin
        (extremeSupportedNondominatedSet_subset_paretoFrontSet Y)) := by
  rw [sortedESN]
  split_ifs
  rfl

/-- The range of `sortedESN Y` equals `extremeSupportedNondominatedSet Y`. -/
theorem sortedESN_range {Y : Set (Fin 2 → ℝ)}
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite) :
    Set.range (sortedESN Y) = extremeSupportedNondominatedSet Y := by
  rw [sortedESN_def hESN_fin]
  exact (Classical.choose_spec (exists_strictMono_enum_of_subset_paretoFrontSet hESN_fin
    (extremeSupportedNondominatedSet_subset_paretoFrontSet Y))).1

/-- `sortedESN Y` is strictly increasing in its first coordinate. -/
theorem sortedESN_strictMono_fst {Y : Set (Fin 2 → ℝ)}
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite) :
    StrictMono (fun k ↦ sortedESN Y k 0) := by
  rw [sortedESN_def hESN_fin]
  exact (Classical.choose_spec (exists_strictMono_enum_of_subset_paretoFrontSet hESN_fin
    (extremeSupportedNondominatedSet_subset_paretoFrontSet Y))).2.1

/-- `sortedESN Y` is strictly decreasing in its second coordinate. -/
theorem sortedESN_strictAnti_snd {Y : Set (Fin 2 → ℝ)}
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite) :
    StrictAnti (fun k ↦ sortedESN Y k 1) := by
  rw [sortedESN_def hESN_fin]
  exact (Classical.choose_spec (exists_strictMono_enum_of_subset_paretoFrontSet hESN_fin
    (extremeSupportedNondominatedSet_subset_paretoFrontSet Y))).2.2

/-- Strictly first-coordinate ordered elements of `paretoFrontSet Y` are strictly decreasing in
their second coordinate. -/
theorem strictAnti_snd_of_strictMono_fst {Y : Set (Fin 2 → ℝ)} {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_pf : ∀ k, e k ∈ paretoFrontSet Y) (he_mono : StrictMono (fun k ↦ e k 0)) :
    StrictAnti (fun k ↦ e k 1) :=
  fun _ _ hab ↦ pareto_lt_snd_of_lt_fst (he_pf _) (he_pf _) (he_mono hab)

/-- Characterization of `u ∈ convexHull ℝ (Set.range e)` by nonnegative convex combination weights
on `Fin r`. -/
theorem mem_convexHull_range_iff_exists_fin {E : Type*} [AddCommGroup E]
    [Module ℝ E] {r : ℕ} {e : Fin r → E} {u : E} :
    u ∈ convexHull ℝ (Set.range e) ↔
      ∃ α : Fin r → ℝ, (∀ k, 0 ≤ α k) ∧ ∑ k, α k = 1 ∧ ∑ k, α k • e k = u := by
  classical
  constructor
  · intro hu
    rw [mem_convexHull_iff_exists_fintype] at hu
    obtain ⟨κ, _, w, z, hw₀, hw₁, hz, rfl⟩ := hu
    choose idx hidx using fun i ↦ hz i
    let α : Fin r → ℝ := fun k ↦ ∑ i : κ, if idx i = k then w i else 0
    refine ⟨α, fun k ↦ Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw₀ i; exact le_rfl],
      ?_, ?_⟩
    · calc ∑ k : Fin r, α k
          = ∑ i : κ, ∑ k : Fin r, (if idx i = k then w i else 0) := Finset.sum_comm
        _ = ∑ i : κ, w i := Finset.sum_congr rfl fun i _ ↦ by simp
        _ = 1 := hw₁
    · calc ∑ k : Fin r, α k • e k
          = ∑ k : Fin r, ∑ i : κ, (if idx i = k then w i else 0) • e k := by
            simp only [α, Finset.sum_smul]
        _ = ∑ i : κ, ∑ k : Fin r, (if idx i = k then w i • e k else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ i : κ, w i • e (idx i) := Finset.sum_congr rfl fun i _ ↦ by simp
        _ = ∑ i : κ, w i • z i := Finset.sum_congr rfl fun i _ ↦ by rw [hidx i]
  · rintro ⟨α, hα₀, hα₁, rfl⟩
    exact mem_convexHull_of_exists_fintype α e hα₀ hα₁ (fun k ↦ ⟨k, rfl⟩) rfl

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

/-- **Unique `(0, 1)`-lexicographic minimum**: under `Set.range e = ESN` (ordered by `0`-coord)
and lower-convex-hull containment, `e ⟨0, hr⟩` minimizes `z 0` over `Y`, minimizes `z 1` over
`{z ∈ Y | z 0 ≤ e ⟨0, hr⟩ 0}`, and is the unique point in `Y` attaining both bounds. -/
theorem isLexMinLeft_e_zero {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 0 < r) {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d}) :
    let e₀ := e ⟨0, hr⟩
    e₀ ∈ Y ∧ (∀ y ∈ Y, e₀ 0 ≤ y 0) ∧
      (∀ y ∈ Y, y 0 ≤ e₀ 0 → e₀ 1 ≤ y 1 ∧ (y 1 ≤ e₀ 1 → y = e₀)) := by
  intro e₀
  have he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y := he_range.subset
  have he₀_mem : e₀ ∈ Y :=
    extremeSupportedNondominatedSet_subset Y (he_sub ⟨⟨0, hr⟩, rfl⟩)
  refine ⟨he₀_mem, fun y hy ↦ ?_, fun y hy hy0 ↦ ?_⟩
  · obtain ⟨α, d, hα₀, hα₁, hd, rfl⟩ := exists_rep_of_mem_hull he_range hHull hy
    have hd0_nn : 0 ≤ d 0 := hd 0
    calc e₀ 0 = ∑ k : Fin r, α k * e₀ 0 := by rw [← Finset.sum_mul, hα₁, one_mul]
      _ ≤ ∑ k : Fin r, α k * e k 0 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (he_mono.monotone (Nat.zero_le k.val)) (hα₀ k)
      _ ≤ (∑ k : Fin r, α k • e k + d) 0 := by
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          linarith
  · obtain ⟨α, d, hα₀, hα₁, hd, rfl⟩ := exists_rep_of_mem_hull he_range hHull hy
    have hd0_nn : 0 ≤ d 0 := hd 0
    have hd1_nn : 0 ≤ d 1 := hd 1
    have hsum0 : ∑ k : Fin r, α k * (e k 0 - e₀ 0) + d 0 ≤ 0 := by
      have h1 : ∑ k : Fin r, α k * e k 0 + d 0 ≤ e₀ 0 := by
        simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hy0
      have h2 : ∑ k : Fin r, α k * (e k 0 - e₀ 0) = ∑ k : Fin r, α k * e k 0 - e₀ 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα₁, one_mul]
      linarith
    have hterm_nn : ∀ k : Fin r, 0 ≤ α k * (e k 0 - e₀ 0) := fun k ↦
      mul_nonneg (hα₀ k) (sub_nonneg.mpr (he_mono.monotone (Nat.zero_le k.val)))
    have hα_zero : ∀ k : Fin r, k ≠ ⟨0, hr⟩ → α k = 0 := fun k hk ↦ by
      have hlt : e₀ 0 < e k 0 :=
        he_mono (lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le k.val)) fun h ↦ hk h.symm)
      have hk0 : α k * (e k 0 - e₀ 0) = 0 := le_antisymm
        (by linarith [Finset.single_le_sum (fun m _ ↦ hterm_nn m) (Finset.mem_univ k)])
        (hterm_nn k)
      rcases mul_eq_zero.mp hk0 with h | h
      · exact h
      · linarith [hlt]
    have hα0_one : α ⟨0, hr⟩ = 1 := by
      rw [← hα₁, Finset.sum_eq_single ⟨0, hr⟩ (fun k _ hk ↦ hα_zero k hk)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hd0_zero : d 0 = 0 := by
      have hsum_z : ∑ k : Fin r, α k * (e k 0 - e₀ 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : k = ⟨0, hr⟩
          · subst hk; simp [e₀]
          · simp [hα_zero k hk]
      linarith
    have hcomb : ∑ k : Fin r, α k • e k = e₀ := by
      rw [Finset.sum_eq_single ⟨0, hr⟩ (fun k _ hk ↦ by rw [hα_zero k hk, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h), hα0_one, one_smul]
    have hy_eq : ∑ k : Fin r, α k • e k + d = e₀ + d := by rw [hcomb]
    refine ⟨by rw [hy_eq]; simp [hd1_nn], fun hy1 ↦ ?_⟩
    rw [hy_eq] at hy1 ⊢
    have hd1 : d 1 = 0 := le_antisymm (by simpa using hy1) hd1_nn
    ext i; fin_cases i <;> simp [hd0_zero, hd1]

/-- **Unique `(1, 0)`-lexicographic minimum**: under `Set.range e = ESN` (ordered by `0`-coord)
and lower-convex-hull containment, `e ⟨r - 1, _⟩` minimizes `z 1` over `Y`, minimizes `z 0` over
`{z ∈ Y | z 1 ≤ e ⟨r - 1, _⟩ 1}`, and is the unique point in `Y` attaining both bounds. -/
theorem isLexMinRight_e_last {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 0 < r) {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d}) :
    let eR := e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    eR ∈ Y ∧ (∀ y ∈ Y, eR 1 ≤ y 1) ∧
      (∀ y ∈ Y, y 1 ≤ eR 1 → eR 0 ≤ y 0 ∧ (y 0 ≤ eR 0 → y = eR)) := by
  intro eR
  have he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y := he_range.subset
  have he_pf : ∀ k, e k ∈ paretoFrontSet Y := fun k ↦
    extremeSupportedNondominatedSet_subset_paretoFrontSet Y (he_sub ⟨k, rfl⟩)
  have he_anti : StrictAnti (fun k ↦ e k 1) := strictAnti_snd_of_strictMono_fst he_pf he_mono
  have heR_mem : eR ∈ Y :=
    extremeSupportedNondominatedSet_subset Y (he_sub ⟨⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, rfl⟩)
  have hle_last : ∀ k : Fin r, k.val ≤ r - 1 := fun k ↦ Nat.le_pred_of_lt k.isLt
  refine ⟨heR_mem, fun y hy ↦ ?_, fun y hy hy1 ↦ ?_⟩
  · obtain ⟨α, d, hα₀, hα₁, hd, rfl⟩ := exists_rep_of_mem_hull he_range hHull hy
    have hd1_nn : 0 ≤ d 1 := hd 1
    calc eR 1 = ∑ k : Fin r, α k * eR 1 := by rw [← Finset.sum_mul, hα₁, one_mul]
      _ ≤ ∑ k : Fin r, α k * e k 1 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (he_anti.antitone (hle_last k)) (hα₀ k)
      _ ≤ (∑ k : Fin r, α k • e k + d) 1 := by
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          linarith
  · obtain ⟨α, d, hα₀, hα₁, hd, rfl⟩ := exists_rep_of_mem_hull he_range hHull hy
    have hd0_nn : 0 ≤ d 0 := hd 0
    have hd1_nn : 0 ≤ d 1 := hd 1
    have hsum1 : ∑ k : Fin r, α k * (e k 1 - eR 1) + d 1 ≤ 0 := by
      have h1 : ∑ k : Fin r, α k * e k 1 + d 1 ≤ eR 1 := by
        simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hy1
      have h2 : ∑ k : Fin r, α k * (e k 1 - eR 1) = ∑ k : Fin r, α k * e k 1 - eR 1 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα₁, one_mul]
      linarith
    have hterm_nn : ∀ k : Fin r, 0 ≤ α k * (e k 1 - eR 1) := fun k ↦
      mul_nonneg (hα₀ k) (sub_nonneg.mpr (he_anti.antitone (hle_last k)))
    have hα_zero : ∀ k : Fin r, k ≠ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ → α k = 0 := fun k hk ↦ by
      have hlt : eR 1 < e k 1 :=
        he_anti (lt_of_le_of_ne (Fin.mk_le_mk.mpr (hle_last k)) hk)
      have hk0 : α k * (e k 1 - eR 1) = 0 := le_antisymm
        (by linarith [Finset.single_le_sum (fun m _ ↦ hterm_nn m) (Finset.mem_univ k)])
        (hterm_nn k)
      rcases mul_eq_zero.mp hk0 with h | h
      · exact h
      · linarith [hlt]
    have hαR_one : α ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 1 := by
      rw [← hα₁, Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
        (fun k _ hk ↦ hα_zero k hk) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hd1_zero : d 1 = 0 := by
      have hsum_z : ∑ k : Fin r, α k * (e k 1 - eR 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : k = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
          · subst hk; simp [eR]
          · simp [hα_zero k hk]
      linarith
    have hcomb : ∑ k : Fin r, α k • e k = eR := by
      rw [Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
        (fun k _ hk ↦ by rw [hα_zero k hk, zero_smul]) (fun h ↦ absurd (Finset.mem_univ _) h),
        hαR_one, one_smul]
    have hy_eq : ∑ k : Fin r, α k • e k + d = eR + d := by rw [hcomb]
    refine ⟨by rw [hy_eq]; simp [hd0_nn], fun hy0 ↦ ?_⟩
    rw [hy_eq] at hy0 ⊢
    have hd0 : d 0 = 0 := le_antisymm (by simpa using hy0) hd0_nn
    ext i; fin_cases i <;> simp [hd0, hd1_zero]

/-- **Strictly decreasing edge slopes**: for consecutive points along a sorted enumeration
`e : Fin r → Fin 2 → ℝ` of `extremeSupportedNondominatedSet Y`,
`edgeSlope (e ⟨j + 1, _⟩) (e ⟨j + 2, _⟩) < edgeSlope (e ⟨j, _⟩) (e ⟨j + 1, _⟩)`. -/
theorem edgeSlope_step_lt {Y : Set (Fin 2 → ℝ)} {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {j : ℕ} (hj : j + 2 < r) :
    edgeSlope (e ⟨j + 1, by omega⟩) (e ⟨j + 2, hj⟩) <
      edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, by omega⟩) := by
  let j0 : Fin r := ⟨j, by omega⟩
  let j1 : Fin r := ⟨j + 1, by omega⟩
  let j2 : Fin r := ⟨j + 2, hj⟩
  have he_pf : ∀ k, e k ∈ paretoFrontSet Y := fun k ↦
    extremeSupportedNondominatedSet_subset_paretoFrontSet Y (he_sub ⟨k, rfl⟩)
  have h01 : e j0 0 < e j1 0 := he_mono (show j0 < j1 by exact Nat.lt_succ_self j)
  have h12 : e j1 0 < e j2 0 := he_mono (show j1 < j2 by exact Nat.lt_succ_self (j + 1))
  have h02 : e j0 0 < e j2 0 := h01.trans h12
  let t : ℝ := (e j1 0 - e j0 0) / (e j2 0 - e j0 0)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr h01) (sub_pos.mpr h02)
  have h1t_eq : 1 - t = (e j2 0 - e j1 0) / (e j2 0 - e j0 0) := by
    dsimp [t]; field_simp [(sub_pos.mpr h02).ne']; ring
  have h1t_pos : 0 < 1 - t := by rw [h1t_eq]; exact div_pos (sub_pos.mpr h12) (sub_pos.mpr h02)
  have hcomb_0 : (1 - t) * e j0 0 + t * e j2 0 = e j1 0 := by
    dsimp [t]; field_simp [(sub_pos.mpr h02).ne']; ring
  have hj1_esn : IsExtremeSupportedNondominated Y (e j1) := he_sub ⟨j1, rfl⟩
  have hu_seg : ((1 - t) • e j0 + t • e j2) ∈ segment ℝ (e j0) (e j2) := by
    rw [segment_eq_image]
    exact ⟨t, ⟨ht_pos.le, by linarith⟩, rfl⟩
  have hu_mem : ((1 - t) • e j0 + t • e j2) ∈ convexHull ℝ (paretoFrontSet Y \ {e j1}) := by
    refine segment_subset_convexHull ?_ ?_ hu_seg
    · refine ⟨he_pf j0, fun h ↦ ?_⟩
      have h0eq : e j0 0 = e j1 0 := congrFun h 0
      linarith
    · refine ⟨he_pf j2, fun h ↦ ?_⟩
      have h0eq : e j2 0 = e j1 0 := congrFun h 0
      linarith
  have hnot_le : ¬ ((1 - t) • e j0 + t • e j2) ≤ e j1 :=
    hj1_esn.not_le_convexHull hu_mem
  have hcomb_1 : e j1 1 < (1 - t) * e j0 1 + t * e j2 1 := by
    by_contra hle; push Not at hle
    exact hnot_le fun i ↦ by fin_cases i <;> [exact hcomb_0.le; exact hle]
  have hmul : (1 - t) * (e j0 1 - e j1 1) > t * (e j1 1 - e j2 1) := by linarith
  have hstep : (e j2 0 - e j1 0) * (e j0 1 - e j1 1) > (e j1 0 - e j0 0) * (e j1 1 - e j2 1) := by
    rw [h1t_eq] at hmul
    dsimp [t] at hmul
    have hdiv := (div_lt_div_iff_of_pos_right (sub_pos.mpr h02)).mp (by
      simpa only [div_mul_eq_mul_div] using hmul)
    linarith
  rw [edgeSlope_apply, edgeSlope_apply, div_lt_div_iff₀ (sub_pos.mpr h12) (sub_pos.mpr h01)]
  linarith

/-- Global strict antitonicity of edge slopes along `e`: if `i < j` (`j + 1 < r`), then
`edgeSlope (e ⟨j, _⟩) (e ⟨j + 1, _⟩) < edgeSlope (e ⟨i, _⟩) (e ⟨i + 1, _⟩)`. -/
theorem edgeSlope_strictAnti {Y : Set (Fin 2 → ℝ)} {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {i j : ℕ} (hij : i < j) (hj : j + 1 < r) :
    edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) <
      edgeSlope (e ⟨i, by omega⟩) (e ⟨i + 1, by omega⟩) := by
  induction j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact edgeSlope_step_lt he_sub he_mono hj
    · exact (edgeSlope_step_lt he_sub he_mono hj).trans (ih hlt (by omega))

/-- Consecutive weighted-sum difference identity along `e` for any `lam : Fin 2 → ℝ` with
`lam 1 ≠ 0` and distinct first coordinates `e ⟨k + 1, hk⟩ 0 ≠ e ⟨k, _⟩ 0`. -/
theorem weighted_diff_eq_slope_diff {r : ℕ} (e : Fin r → Fin 2 → ℝ) (lam : Fin 2 → ℝ)
    {k : ℕ} (hk : k + 1 < r) (hlam1 : lam 1 ≠ 0)
    (hxne : e ⟨k + 1, hk⟩ 0 ≠ e ⟨k, by omega⟩ 0) :
    ∑ i, lam i * e ⟨k + 1, hk⟩ i - ∑ i, lam i * e ⟨k, by omega⟩ i =
      lam 1 * (e ⟨k + 1, hk⟩ 0 - e ⟨k, by omega⟩ 0) *
        (lam 0 / lam 1 - edgeSlope (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩)) := by
  have hdx : e ⟨k + 1, hk⟩ 0 - e ⟨k, by omega⟩ 0 ≠ 0 := sub_ne_zero.mpr hxne
  simp only [Fin.sum_univ_two, edgeSlope_apply]
  field_simp [hlam1, hdx]
  ring

end SortedFrontierAndSlopes

end Multiobjective
